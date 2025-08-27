// server_aggregator_multi.js (FIXED - no duplicate declarations)
// Multi-config aggregator with physical limits (clamp), metrics, and cost panel.
// - Config A: 3 IoTs on wall
// - Config B: 5 IoTs on wall
// - Config C: 5 IoTs (3 wall + 2 interior / "chão")
// Aggregator computes trilateration per config and streams a single SSE to the phone.
// Includes rolling metrics (P50, P90, effectiveness %) and cost per config.
// Port fallback: tries 8081, 8082, ... if needed.
//
// Run: node server_aggregator_multi.js

const http = require('http');
const url = require('url');
const fs = require('fs');
const path = require('path');

// ---------- CONFIG & COSTS ----------
let PORT = parseInt(process.env.PORT || '8081', 10);

const yard = { width: 40, height: 30 }; // meters

// Costs (R$)
const COSTS = {
  anchor: 180,     // per gateway/anchor (IoT na parede/chão)
  aggregator: 220, // IoT agregador
  beaconMoto: 80,  // por moto (beacon BLE)
};
const NUM_MOTOS = 3;

// Anchor configurations
const CONFIGS = [
  {
    key: 'A',
    label: '3 IoTs na parede',
    gateways: [
      { id: 'G1', x: 5,  y: 0  },
      { id: 'G2', x: 35, y: 0  },
      { id: 'G3', x: 40, y: 20 },
    ],
  },
  {
    key: 'B',
    label: '5 IoTs na parede',
    gateways: [
      { id: 'G1', x: 5,  y: 0  },
      { id: 'G2', x: 35, y: 0  },
      { id: 'G3', x: 40, y: 15 },
      { id: 'G4', x: 35, y: 30 },
      { id: 'G5', x: 5,  y: 30 },
    ],
  },
  {
    key: 'C',
    label: '5 IoTs (misto: parede + chão)',
    gateways: [
      { id: 'G1', x: 5,  y: 0  },   // parede
      { id: 'G2', x: 35, y: 0  },   // parede
      { id: 'G3', x: 40, y: 25 },   // parede
      { id: 'G4', x: 20, y: 10 },   // chão/interior
      { id: 'G5', x: 12, y: 20 },   // chão/interior
    ],
  },
];

// Motos (beacons)
let beacons = [
  { id: 'ESP_M1', x: 12, y:  8, zone: 'A1' },
  { id: 'ESP_M2', x: 26, y: 18, zone: 'B1' },
  { id: 'ESP_M3', x: 18, y: 24, zone: 'C1' },
];

// Radio model
const radio = { txPower: -59, n: 2.2, noiseStd: 2.0, minDist: 0.5 };

// Rolling metrics (per config)
const MAX_SAMPLES = 300;
const metrics = new Map(); // key -> { errors: number[], p50, p90, eff }

// Persistence
const DATA_DIR = path.join(__dirname, 'data');
const HIST_FILE = path.join(DATA_DIR, 'history.ndjson');
try { fs.mkdirSync(DATA_DIR, { recursive: true }); } catch(e) {}
function persist(obj){ try { fs.appendFileSync(HIST_FILE, JSON.stringify(obj)+'\n'); } catch(e){} }

// ---------- UTILS ----------
function gaussian(std=2.0){ let u=0,v=0; while(u===0) u=Math.random(); while(v===0) v=Math.random(); const z=Math.sqrt(-2*Math.log(u))*Math.cos(2*Math.PI*v); return z*std; }
function distance(ax,ay,bx,by){ const dx=ax-bx, dy=ay-by; return Math.sqrt(dx*dx+dy*dy); }
function clamp(v, min, max){ return Math.max(min, Math.min(max, v)); }
function distToRssi(dist){ const d=Math.max(dist, radio.minDist); return radio.txPower - 10*radio.n*Math.log10(d) + gaussian(radio.noiseStd); }
function rssiToDistance(rssi){ const exp=(radio.txPower - rssi)/(10*radio.n); return Math.max(Math.pow(10, exp), radio.minDist); }

function solveLeastSquares2D(A,b){ let a11=0,a12=0,a22=0,b1=0,b2=0; for(let i=0;i<A.length;i++){ const ai1=A[i][0], ai2=A[i][1]; a11+=ai1*ai1; a12+=ai1*ai2; a22+=ai2*ai2; b1+=ai1*b[i]; b2+=ai2*b[i]; } const det=a11*a22 - a12*a12; if (Math.abs(det)<1e-6) return null; const inv11=a22/det, inv12=-a12/det, inv22=a11/det; const x1=inv11*b1 + inv12*b2; const x2=inv12*b1 + inv22*b2; return [x1,x2]; }
function trilaterate(anchors){
  if(!anchors || anchors.length<3) return null;
  const a0=anchors[0]; const A=[], b=[];
  for(let i=1;i<anchors.length;i++){ const ai=anchors[i]; A.push([2*(ai.x-a0.x), 2*(ai.y-a0.y)]); b.push((a0.d*a0.d - ai.d*ai.d) - (a0.x*a0.x - ai.x*ai.x) - (a0.y*a0.y - ai.y*ai.y)); }
  const sol=solveLeastSquares2D(A,b); if(!sol) return null; return { x: sol[0], y: sol[1] };
}
const smooth = new Map();
function smoothEstimate(id,key,x,y,alpha=0.25){ const mk=key+':'+id; const prev=smooth.get(mk); if(!prev){ smooth.set(mk,{x,y}); return {x,y}; } const sx=prev.x+alpha*(x-prev.x); const sy=prev.y+alpha*(y-prev.y); smooth.set(mk,{x:sx,y:sy}); return {x:sx,y:sy}; }

function quantile(arr, q){ if(arr.length===0) return null; const a=[...arr].sort((x,y)=>x-y); const idx=(a.length-1)*q; const lo=Math.floor(idx), hi=Math.ceil(idx); if(lo===hi) return a[lo]; return a[lo] + (a[hi]-a[lo])*(idx-lo); }

function updateMetrics(key, errs){
  if(!metrics.has(key)) metrics.set(key, { errors: [] });
  const m = metrics.get(key);
  for(const e of errs){ m.errors.push(e); }
  if (m.errors.length > MAX_SAMPLES) m.errors.splice(0, m.errors.length - MAX_SAMPLES);
  const arr = m.errors;
  const p50 = quantile(arr, 0.50);
  const p90 = quantile(arr, 0.90);
  const eff = (arr.length>0) ? (arr.filter(x=>x<=5).length / arr.length) : null; // % frames <= 5m
  m.p50 = p50; m.p90 = p90; m.eff = eff;
  return m;
}

function costForConfig(cfg){
  const anchorsCost = cfg.gateways.length * COSTS.anchor;
  const aggCost = COSTS.aggregator;
  const motosCost = NUM_MOTOS * COSTS.beaconMoto;
  const total = anchorsCost + aggCost + motosCost;
  return { anchors: anchorsCost, aggregator: aggCost, motos: motosCost, total };
}

// ---------- AGGREGATOR ----------
function computeForConfig(cfg){
  const motos=[]; const errs=[];
  for(const b of beacons){
    // RSSI from each gateway
    const fromGateways = cfg.gateways.map(g=>{
      const dist = distance(b.x,b.y,g.x,g.y);
      const rssi = Math.round(distToRssi(dist));
      return { gatewayId:g.id, rssi, d: rssiToDistance(rssi) };
    });
    // Trilaterate
    const anchors = fromGateways.map((r,idx)=>({ x: cfg.gateways[idx].x, y: cfg.gateways[idx].y, d: r.d }));
    let est=null, err=null;
    if (anchors.length>=3){
      est = trilaterate(anchors);
      if (est){
        // physical limits: clamp to yard
        est.x = clamp(est.x, 0, yard.width);
        est.y = clamp(est.y, 0, yard.height);
        // smoothing per config+id
        est = smoothEstimate(b.id, cfg.key, est.x, est.y, 0.25);
        err = distance(b.x,b.y, est.x, est.y);
        errs.push(err);
      }
    }
    motos.push({ id:b.id, true:{x:b.x,y:b.y}, est, err, zone:b.zone, gateways: fromGateways });
  }
  const m = updateMetrics(cfg.key, errs);
  const cost = costForConfig(cfg);
  return { key: cfg.key, label: cfg.label, gateways: cfg.gateways, motos, metrics: m, cost };
}

function buildFrame(){
  const results = CONFIGS.map(cfg => computeForConfig(cfg));
  return { t: Date.now(), yard, configs: results };
}

// ---------- SSE (single instance) ----------
const sseClients = new Set();
function sse(obj){ const data = `data: ${JSON.stringify(obj)}\n\n`; for(const res of sseClients) res.write(data); }

// ---------- VIEWER HTML ----------
const indexHtml = `
<!doctype html>
<html lang="pt-br">
<head>
<meta charset="utf-8" />
<title>Agregador Multi-Config (com limites físicos, métricas e custos)</title>
<meta name="viewport" content="width=device-width, initial-scale=1" />
<style>
:root { --bg:#0b0e13; --card:#121821; --grid:#1b2532; --txt:#e6eef7; --mut:#9fb1c5; --est:#ffd166; --true:#06d6a0; --anchor:#ef476f; }
body { margin:0; font-family: ui-sans-serif, system-ui, -apple-system, Segoe UI, Roboto, Arial; color:var(--txt); background:#0b0e13; }
header { padding:14px 18px; border-bottom:1px solid #1c2735; background:#101622; display:flex; gap:10px; align-items:center; justify-content:space-between; }
header h1 { font-size:15px; margin:0; color:#d6e3f1; }
.wrap { display:grid; grid-template-columns: 1fr 420px; gap:16px; padding:16px; }
.panel { background:#121821; border:1px solid #1b2636; border-radius:12px; }
#canvasWrap { padding:12px; }
canvas { width:100%; height:100%; display:block; background:
  linear-gradient(180deg, rgba(255,255,255,0.02), rgba(255,255,255,0)),
  repeating-linear-gradient(#0000 0 39px, var(--grid) 40px 40px);
  border-radius:10px; }
.side { padding:10px 12px; }
.row { display:flex; align-items:center; justify-content:space-between; padding:8px 8px; border-bottom:1px dashed #223245; }
.row:last-child { border-bottom:none; }
.tag { font-size:12px; color:#9fb1c5; }
.pill { padding:2px 8px; border-radius:999px; font-size:12px; background:#101722; border:1px solid #223245; color:#cfe0f5; }
.legend { display:flex; gap:12px; padding:8px 10px; border-bottom:1px solid #1b2636; flex-wrap:wrap; }
.legend .dot { width:10px; height:10px; border-radius:999px; display:inline-block; margin-right:6px; }
.btns { display:flex; gap:8px; flex-wrap:wrap; }
button { background:#0f1625; border:1px solid #24344a; color:#d5e4f6; padding:6px 10px; border-radius:8px; cursor:pointer; }
button:hover { filter:brightness(1.1); }
.small { font-size:12px; color:#a9bbcf; }
.tbl { width:100%; border-collapse: collapse; }
.tbl td, .tbl th { padding:6px 8px; border-bottom:1px solid #1b2636; font-size:13px; text-align:left; }
.tbl th { color:#cfe0f5; font-weight:600; }
</style>
</head>
<body>
<header>
  <h1>Agregador Multi-Config — limites físicos + métricas + custo</h1>
  <div class="btns">
    <button onclick="sel('A')">Ver A: 3 na parede</button>
    <button onclick="sel('B')">Ver B: 5 na parede</button>
    <button onclick="sel('C')">Ver C: 5 misto</button>
    <button onclick="move()">Mover M1</button>
    <button onclick="reset()">Reset</button>
  </div>
</header>
<div class="wrap">
  <div id="canvasWrap" class="panel">
    <canvas id="map" width="1020" height="720"></canvas>
  </div>
  <div class="panel side">
    <div class="legend">
      <div><span class="dot" style="background:var(--anchor)"></span>Âncoras</div>
      <div><span class="dot" style="background:var(--true)"></span>Real</div>
      <div><span class="dot" style="background:var(--est)"></span>Estimado (clamp no pátio)</div>
    </div>
    <div style="padding:8px 10px;">
      <div class="small">Eficácia = % de frames com erro ≤ 5 m (amostra rolante).</div>
      <table class="tbl" id="metrics">
        <thead><tr><th>Config</th><th>P50 (m)</th><th>P90 (m)</th><th>Eficácia</th><th>Custo</th></tr></thead>
        <tbody></tbody>
      </table>
    </div>
    <div id="list"></div>
  </div>
</div>
<script>
let selected='A';
function sel(k){ selected=k; if(window._lastFrame) render(window._lastFrame); }

const canvas=document.getElementById('map'); const ctx=canvas.getContext('2d');
let yard={width:40,height:30};
function computeScale(){ const pad=40; const sx=(canvas.width-2*pad)/yard.width; const sy=(canvas.height-2*pad)/yard.height; return {scale:Math.min(sx,sy), pad}; }
function toPx(p){ const {scale,pad}=computeScale(); return {x: pad + p.x*scale, y: pad + p.y*scale }; }
function drawGrid(){ const {scale,pad}=computeScale(); ctx.clearRect(0,0,canvas.width,canvas.height); ctx.strokeStyle='#203045'; ctx.lineWidth=2; ctx.strokeRect(pad,pad, yard.width*scale, yard.height*scale); }
function drawAnchors(anchors){ ctx.fillStyle='#ef476f'; ctx.strokeStyle='#fff'; ctx.lineWidth=1; for(const g of anchors){ const p=toPx(g); const s=10; ctx.fillRect(p.x-s/2,p.y-s/2,s,s); ctx.strokeRect(p.x-s/2,p.y-s/2,s,s); ctx.fillStyle='rgba(255,255,255,.7)'; ctx.font='12px ui-sans-serif'; ctx.fillText(g.id, p.x+8, p.y-6); ctx.fillStyle='#ef476f'; } }
function drawTrue(p){ const q=toPx(p); ctx.fillStyle='#06d6a0'; ctx.beginPath(); ctx.arc(q.x,q.y,6,0,Math.PI*2); ctx.fill(); }
function drawEst(p){ if(!p) return; const q=toPx(p); ctx.fillStyle='#ffd166'; ctx.beginPath(); ctx.arc(q.x,q.y,6,0,Math.PI*2); ctx.fill(); }
function drawLink(t,e){ if(!e) return; const p1=toPx(t), p2=toPx(e); ctx.strokeStyle='rgba(255,255,255,.25)'; ctx.setLineDash([4,4]); ctx.beginPath(); ctx.moveTo(p1.x,p1.y); ctx.lineTo(p2.x,p2.y); ctx.stroke(); ctx.setLineDash([]); }

function fmtMoney(v){ return 'R$ '+v.toLocaleString('pt-BR', {maximumFractionDigits:0}); }
function fmtPerc(p){ if(p==null) return '—'; return Math.round(p*100)+'%'; }
function fmtNum(x){ return (x==null)? '—' : x.toFixed(2); }

function render(frame){
  window._lastFrame = frame;
  yard = frame.yard;
  const cfgs = frame.configs;
  drawGrid();
  const current = cfgs.find(c=>c.key===selected) || cfgs[0];
  drawAnchors(current.gateways);
  // draw motos for selected config
  const list = document.getElementById('list');
  list.innerHTML = current.motos.map(m=>{
    const err=(m.err!=null)? (m.err.toFixed(2)+' m'):'—';
    const g=m.gateways.map(x=>x.gatewayId+': '+x.rssi+' dBm').join(' • ');
    drawLink(m.true, m.est); drawTrue(m.true); drawEst(m.est);
    return '<div class="row"><div><div><strong>'+m.id+'</strong></div><div class="tag">'+g+'</div></div><div class="pill">'+err+'</div></div>';
  }).join('');

  // metrics table (all configs)
  const tb = document.querySelector('#metrics tbody');
  tb.innerHTML = cfgs.map(c=>{
    const cost = c.cost;
    return '<tr>'+
      '<td><strong>'+c.key+'</strong> — '+c.label+'</td>'+
      '<td>'+fmtNum(c.metrics.p50)+'</td>'+
      '<td>'+fmtNum(c.metrics.p90)+'</td>'+
      '<td>'+fmtPerc(c.metrics.eff)+'</td>'+
      '<td>'+fmtMoney(cost.total)+'</td>'+
    '</tr>';
  }).join('');
}

function move(){ fetch('/control/move',{method:'POST'}); }
function reset(){ fetch('/control/reset',{method:'POST'}); }

const es=new EventSource('/events');
es.onmessage=(e)=>{ try{ const msg=JSON.parse(e.data); if(msg.type==='frame') render(msg.data); }catch(e){} };
</script>
</body>
</html>
`;

// ---------- HTTP SERVER ----------
// (reusing sseClients and sse() defined above)

function createServer(){
  const server = http.createServer((req,res)=>{
    const parsed=url.parse(req.url,true);
    res.setHeader('Access-Control-Allow-Origin','*');
    res.setHeader('Access-Control-Allow-Methods','GET,POST,OPTIONS');
    res.setHeader('Access-Control-Allow-Headers','Content-Type');
    if (req.method==='OPTIONS'){ res.writeHead(204); return res.end(); }

    if (parsed.pathname==='/events'){
      res.writeHead(200, {'Content-Type':'text/event-stream','Cache-Control':'no-cache','Connection':'keep-alive'});
      res.write(`event: hello\ndata: ${JSON.stringify({yard})}\n\n`);
      sseClients.add(res); req.on('close', ()=>sseClients.delete(res)); return;
    }
    if (parsed.pathname==='/api/history'){
      res.writeHead(200, {'Content-Type':'text/plain; charset=utf-8'});
      try { return res.end(fs.readFileSync(HIST_FILE,'utf-8')); } catch(e){ return res.end(''); }
    }
    if (parsed.pathname==='/control/move' && req.method==='POST'){
      const b=beacons.find(x=>x.id==='ESP_M1'); if (b){ const t=Date.now()/1000; b.x=12+4*Math.cos(t); b.y=8+4*Math.sin(t); }
      res.writeHead(200, {'Content-Type':'application/json'}); return res.end(JSON.stringify({ok:true}));
    }
    if (parsed.pathname==='/control/reset' && req.method==='POST'){
      beacons=[ {id:'ESP_M1', x:12, y:8, zone:'A1'}, {id:'ESP_M2', x:26, y:18, zone:'B1'}, {id:'ESP_M3', x:18, y:24, zone:'C1'} ];
      res.writeHead(200, {'Content-Type':'application/json'}); return res.end(JSON.stringify({ok:true}));
    }
    if (parsed.pathname==='/' || parsed.pathname==='/index.html'){
      res.writeHead(200, {'Content-Type':'text/html; charset=utf-8'});
      return res.end(indexHtml);
    }
    res.writeHead(404); res.end('not found');
  });
  return server;
}

function start(port, attempts=10){
  const server = createServer();
  server.on('error', (e)=>{
    if (e && e.code==='EADDRINUSE' && attempts>0){
      console.log(`⚠️ Porta ${port} em uso. Tentando ${port+1}...`);
      start(port+1, attempts-1);
    } else {
      console.error('Server error:', e);
      process.exit(1);
    }
  });
  server.listen(port, ()=>{
    PORT=port;
    console.log(`✅ Aggregator multi online: http://localhost:${PORT}`);
    setInterval(()=>{ const frame=buildFrame(); sse({type:'frame', data:frame}); persist(frame); }, 650);
  });
}
start(PORT);
