const cv=document.getElementById('c'),ctx=cv.getContext('2d');
const RM=matchMedia('(prefers-reduced-motion: reduce)').matches;
let W=0,H=0,S=1,CX=0,DT=0,dpr=1;
function resize(){dpr=Math.min(devicePixelRatio||1,2);W=cv.clientWidth;H=cv.clientHeight;cv.width=W*dpr;cv.height=H*dpr;S=Math.min(W,H*0.95)/10;CX=W/2;DT=(H-8.1*S)/2+3.4*S;}
const ro=new ResizeObserver(resize);ro.observe(cv);resize();

let INK='#2b2724',COF='#7a5236';
function readColors(){const cs=getComputedStyle(document.documentElement);INK=cs.getPropertyValue('--ink').trim()||INK;COF=cs.getPropertyValue('--cof').trim()||COF;}
readColors();

const cl=(v,a=0,b=1)=>v<a?a:v>b?b:v;
const hs=n=>{const x=Math.sin(n*12.9898+78.233)*43758.5453;return (x-Math.floor(x))*2-1};

/* ---------- sketchy drawing ---------- */
let boil=0,amp=1;
function dense(p,closed){const o=[],n=p.length,m=closed?n:n-1;for(let i=0;i<m;i++){const a=p[i],b=p[(i+1)%n];const L=Math.hypot(b[0]-a[0],b[1]-a[1]);const k=Math.max(1,Math.ceil(L/(S*0.32)));for(let j=0;j<k;j++){const t=j/k;o.push([a[0]+(b[0]-a[0])*t,a[1]+(b[1]-a[1])*t]);}}if(!closed)o.push(p[n-1]);return o;}
function line(p,o={}){
  const {closed=false,seed=1,lw=1.7,a=1,col=INK,j=1}=o;
  if(p.length<2)return;
  const d=dense(p,closed);
  for(let pass=0;pass<2;pass++){
    const sd=seed*13.7+pass*101.3+boil*7.31,A=amp*j*(pass?1.5:1);
    const q=d.map((pt,i)=>[pt[0]+hs(sd+i*3.17)*A,pt[1]+hs(sd+i*5.91+17)*A]);
    if(closed)q.push(q[0]);
    ctx.beginPath();ctx.moveTo(q[0][0],q[0][1]);
    for(let i=1;i<q.length-1;i++){ctx.quadraticCurveTo(q[i][0],q[i][1],(q[i][0]+q[i+1][0])/2,(q[i][1]+q[i+1][1])/2);}
    ctx.lineTo(q[q.length-1][0],q[q.length-1][1]);
    ctx.strokeStyle=col;ctx.globalAlpha=GA*a*(pass?0.32:0.92);ctx.lineWidth=lw*(pass?0.6:1);ctx.stroke();
  }
  ctx.globalAlpha=1;
}
function fill(p,col,a){ctx.beginPath();ctx.moveTo(p[0][0],p[0][1]);for(let i=1;i<p.length;i++)ctx.lineTo(p[i][0],p[i][1]);ctx.closePath();ctx.fillStyle=col;ctx.globalAlpha=GA*a;ctx.fill();ctx.globalAlpha=1;}
const bz=(p0,p1,p2,p3,n=14)=>{const o=[];for(let i=0;i<=n;i++){const t=i/n,u=1-t;o.push([u*u*u*p0[0]+3*u*u*t*p1[0]+3*u*t*t*p2[0]+t*t*t*p3[0],u*u*u*p0[1]+3*u*u*t*p1[1]+3*u*t*t*p2[1]+t*t*t*p3[1]]);}return o;};
const ci=(x,y,r,n=16)=>Array.from({length:n},(_,i)=>{const a=i/n*Math.PI*2;return[x+Math.cos(a)*r,y+Math.sin(a)*r]});
let GA=1;

/* ---------- state ---------- */
const BLOOM=0.16,MAIN=1.0,TOT=BLOOM+MAIN,WAIT=30;
let stage=0,st=0,clock=0,focus=0.55,tilt=0,tiltT=0,kx=0,kxT=0,kx0=0,holding=false,keyHold=false,px0=0,py0=0,lpx=0,lpy=0,lpt=0,pv=0,idle=0;
let restless=0,water=0,poured=0,drained=0,cupLv=0,dome=0,sipDrop=0,dropAcc=0,lastPlink=0,flow=0,fade=0,sipped=0,haad=0,ori=null;
let drops=[],parts=[],bubs=[];
const SP=Array.from({length:24},(_,i)=>[hs(i*3.1+1),(hs(i*7.7+2)+1)/2]);

const halfAt=y=>1.7*S+(0.5*S-1.7*S)*cl((y-DT)/(2*S));
const bedY0=()=>DT+2*S*0.62;
function bedAt(x){const y0=bedY0(),h=halfAt(y0),u=cl((x-CX)/h,-1,1);return y0-dome*(1-u*u);}
const waterY=()=>bedY0()-dome*0.6-water*2*S*0.42;
const CT=()=>DT+2*S+0.35*S;
function pivot(){return[CX+2.9*S+kx,DT-2.15*S];}
function tipPos(){const [x,y]=pivot(),a=-tilt*0.75,lx=-2.9*S,ly=-0.9*S;return[x+lx*Math.cos(a)-ly*Math.sin(a),y+lx*Math.sin(a)+ly*Math.cos(a)];}

/* ---------- audio ---------- */
let AC=null,M,rvIn,NB,birdBus,chatBus,ambBus,pourG,pourF,silent=false,birdOn=false;
function ensureAudio(){
  if(AC){if(AC.state==='suspended')AC.resume().catch(()=>{});return;}
  try{AC=new (window.AudioContext||window.webkitAudioContext)();}catch(e){AC=null;return;}
  M=AC.createGain();M.gain.value=0.9;M.connect(AC.destination);
  const sr=AC.sampleRate;
  const ir=AC.createBuffer(2,sr*2.6,sr);for(let c=0;c<2;c++){const d=ir.getChannelData(c);for(let i=0;i<d.length;i++)d[i]=(Math.random()*2-1)*Math.pow(1-i/d.length,3.2);}
  const rv=AC.createConvolver();rv.buffer=ir;rvIn=AC.createGain();rvIn.gain.value=0.3;rvIn.connect(rv);rv.connect(M);
  NB=AC.createBuffer(1,sr*2,sr);{const d=NB.getChannelData(0);for(let i=0;i<d.length;i++)d[i]=Math.random()*2-1;}
  const bus=v=>{const g=AC.createGain();g.gain.value=v;g.connect(M);g.connect(rvIn);return g;};
  birdBus=bus(0);chatBus=bus(0);ambBus=bus(0);
  // room tone
  {const s=noise(),f=AC.createBiquadFilter();f.type='lowpass';f.frequency.value=420;const g=AC.createGain();g.gain.value=0.05;s.connect(f).connect(g).connect(ambBus);}
  // pour
  {const s=noise();pourF=AC.createBiquadFilter();pourF.type='bandpass';pourF.frequency.value=1100;pourF.Q.value=1.3;pourG=AC.createGain();pourG.gain.value=0;s.connect(pourF).connect(pourG);pourG.connect(M);pourG.connect(rvIn);}
  for(let i=0;i<4;i++)voice(i);
  birds();clinks();
}
function noise(){const s=AC.createBufferSource();s.buffer=NB;s.loop=true;s.start(0,Math.random()*1.9);return s;}
function panner(p){if(AC.createStereoPanner){const n=AC.createStereoPanner();n.pan.value=p;return n;}return AC.createGain();}
function voice(i){
  const src=noise(),osc=AC.createOscillator();osc.type='sawtooth';
  const og=AC.createGain();og.gain.value=0.1;const ng=AC.createGain();ng.gain.value=0.45;const mix=AC.createGain();
  osc.connect(og).connect(mix);src.connect(ng).connect(mix);
  const f1=AC.createBiquadFilter(),f2=AC.createBiquadFilter();f1.type=f2.type='bandpass';f1.Q.value=6;f2.Q.value=7;
  const env=AC.createGain();env.gain.value=0;mix.connect(f1);mix.connect(f2);f1.connect(env);f2.connect(env);
  const pn=panner([-.7,.5,-.25,.8][i]);env.connect(pn).connect(chatBus);osc.start();
  const base=[118,205,150,240][i];
  const step=()=>{const t=AC.currentTime,talk=Math.random()<0.78;
    f1.frequency.setTargetAtTime(300+Math.random()*650,t,0.03);f2.frequency.setTargetAtTime(950+Math.random()*1500,t,0.03);
    osc.frequency.setTargetAtTime(base*(0.85+Math.random()*0.4),t,0.05);
    env.gain.setTargetAtTime(talk?0.25+Math.random()*0.55:0,t,0.025);
    setTimeout(step,90+Math.random()*170+(Math.random()<0.09?700:0));};
  step();
}
function clinks(){if(AC&&!silent&&chatBus.gain.value>0.06){const t=AC.currentTime+0.02,pn=panner(Math.random()*1.4-0.7);pn.connect(chatBus);[2900,4350,6100].forEach((f,k)=>{const o=AC.createOscillator(),g=AC.createGain();o.frequency.value=f*(1+Math.random()*0.02);g.gain.setValueAtTime(0.0001,t);g.gain.exponentialRampToValueAtTime(0.05/(k+1),t+0.004);g.gain.exponentialRampToValueAtTime(0.0001,t+0.35);o.connect(g).connect(pn);o.start(t);o.stop(t+0.4);});}setTimeout(clinks,2500+Math.random()*6000);}
function chirp(t,f,d,g,pn){const o=AC.createOscillator(),e=AC.createGain();o.frequency.setValueAtTime(f,t);o.frequency.exponentialRampToValueAtTime(f*1.5,t+d*0.45);o.frequency.exponentialRampToValueAtTime(f*0.95,t+d);e.gain.setValueAtTime(0.0001,t);e.gain.exponentialRampToValueAtTime(g,t+0.008);e.gain.exponentialRampToValueAtTime(0.0001,t+d);o.connect(e).connect(pn);o.start(t);o.stop(t+d+0.03);}
function phrase(t){const pn=panner(Math.random()*1.6-0.8);pn.connect(birdBus);const b=2200+Math.random()*1800,k=Math.random();
  if(k<0.45){const n=2+(Math.random()*4|0);for(let i=0;i<n;i++)chirp(t+i*(0.14+Math.random()*0.06),b*(1+hs(i+b)*0.08),0.09,0.12,pn);}
  else if(k<0.75){const n=6+(Math.random()*7|0);for(let i=0;i<n;i++)chirp(t+i*0.045,b*1.2,0.035,0.07,pn);}
  else{chirp(t,b*0.7,0.22,0.1,pn);chirp(t+0.32,b*0.92,0.18,0.08,pn);}}
function birds(){if(AC&&birdOn&&!silent)phrase(AC.currentTime+0.05);setTimeout(birds,(700+Math.random()*2800)*(1.5-focus*0.7));}
function bowl(v=0.2,f=196){if(!AC)return;const t=AC.currentTime+0.02;[[1,1,9],[2.71,.45,6],[5.15,.2,4],[8.2,.1,2.5]].forEach(([r,a,d])=>{[0,0.9].forEach(dd=>{const o=AC.createOscillator(),g=AC.createGain();o.frequency.value=f*r+dd;g.gain.setValueAtTime(0.0001,t);g.gain.exponentialRampToValueAtTime(v*a*0.5,t+0.012);g.gain.exponentialRampToValueAtTime(0.0001,t+d);o.connect(g);g.connect(M);g.connect(rvIn);o.start(t);o.stop(t+d+0.1);});});}
function plink(){if(!AC||silent||clock-lastPlink<0.05)return;lastPlink=clock;const t=AC.currentTime,f=650+cupLv*950+Math.random()*90,o=AC.createOscillator(),g=AC.createGain();o.frequency.setValueAtTime(f,t);o.frequency.exponentialRampToValueAtTime(f*0.6,t+0.08);g.gain.setValueAtTime(0.0001,t);g.gain.exponentialRampToValueAtTime(0.045,t+0.004);g.gain.exponentialRampToValueAtTime(0.0001,t+0.12);o.connect(g);g.connect(M);g.connect(rvIn);o.start(t);o.stop(t+0.15);}
function hush(){if(!AC)return;silent=true;const t=AC.currentTime;[birdBus,chatBus,ambBus,pourG].forEach(b=>b.gain.setTargetAtTime(0,t,0.12));}
function slurp(){if(!AC)return;const t=AC.currentTime+0.01,s=noise(),f=AC.createBiquadFilter();f.type='bandpass';f.Q.value=2.4;f.frequency.setValueAtTime(600,t);f.frequency.exponentialRampToValueAtTime(2700,t+0.55);f.frequency.exponentialRampToValueAtTime(1500,t+0.8);
  const am=AC.createGain();am.gain.value=0.6;const lfo=AC.createOscillator();lfo.frequency.value=27;const lg=AC.createGain();lg.gain.value=0.4;lfo.connect(lg).connect(am.gain);lfo.start(t);lfo.stop(t+1);
  const e=AC.createGain();e.gain.setValueAtTime(0.0001,t);e.gain.exponentialRampToValueAtTime(0.55,t+0.06);e.gain.setValueAtTime(0.5,t+0.6);e.gain.exponentialRampToValueAtTime(0.0001,t+0.85);
  s.connect(f).connect(am).connect(e);e.connect(M);e.connect(rvIn);setTimeout(()=>{try{s.stop()}catch(_){}},1200);
  const o=AC.createOscillator(),g=AC.createGain(),t2=t+1.05;o.frequency.setValueAtTime(210,t2);o.frequency.exponentialRampToValueAtTime(120,t2+0.09);g.gain.setValueAtTime(0.0001,t2);g.gain.exponentialRampToValueAtTime(0.18,t2+0.01);g.gain.exponentialRampToValueAtTime(0.0001,t2+0.12);o.connect(g).connect(M);o.start(t2);o.stop(t2+0.15);}
function haa(){if(!AC)return;const t=AC.currentTime+0.01,s=noise(),o=AC.createOscillator();o.type='sawtooth';o.frequency.setValueAtTime(150,t);o.frequency.exponentialRampToValueAtTime(105,t+1);
  const og=AC.createGain();og.gain.setValueAtTime(0.03,t);og.gain.exponentialRampToValueAtTime(0.0001,t+0.5);const mix=AC.createGain();s.connect(mix);o.connect(og).connect(mix);
  const f1=AC.createBiquadFilter(),f2=AC.createBiquadFilter();f1.type=f2.type='bandpass';f1.Q.value=3;f2.Q.value=4;f1.frequency.setValueAtTime(780,t);f1.frequency.linearRampToValueAtTime(620,t+1.1);f2.frequency.setValueAtTime(1250,t);f2.frequency.linearRampToValueAtTime(1050,t+1.1);
  const e=AC.createGain();e.gain.setValueAtTime(0.0001,t);e.gain.exponentialRampToValueAtTime(0.32,t+0.14);e.gain.exponentialRampToValueAtTime(0.0001,t+1.25);
  mix.connect(f1);mix.connect(f2);f1.connect(e);f2.connect(e);e.connect(M);e.connect(rvIn);o.start(t);o.stop(t+1.3);setTimeout(()=>{try{s.stop()}catch(_){}},1500);}
function wake(){if(!AC)return;silent=false;const t=AC.currentTime;ambBus.gain.setTargetAtTime(1,t,1.5);birdBus.gain.setTargetAtTime(0.35,t,2);}

/* ---------- flow ---------- */
function begin(){stage=1;st=0;water=poured=drained=cupLv=dome=sipDrop=restless=0;sipped=haad=0;drops=[];parts=[];bubs=[];birdOn=true;silent=false;if(AC){const t=AC.currentTime;ambBus.gain.setTargetAtTime(1,t,1);}bowl(0.2);}

try{addEventListener('deviceorientation',e=>{if(e.gamma!=null)ori=e.gamma;});}catch(_){}
function down(x,y){ensureAudio();
  try{if(window.DeviceOrientationEvent&&DeviceOrientationEvent.requestPermission)DeviceOrientationEvent.requestPermission().catch(()=>{});}catch(_){}
  if(stage===0)begin();else if(stage===6&&st>2.5)begin();
  holding=true;idle=0;px0=x;py0=y;kx0=kxT;lpx=x;lpy=y;lpt=performance.now();}
cv.addEventListener('pointerdown',e=>{try{cv.setPointerCapture(e.pointerId)}catch(_){}down(e.clientX,e.clientY);cv.focus({preventScroll:true});});
cv.addEventListener('pointermove',e=>{const n=performance.now(),dt=Math.max(8,n-lpt),d=Math.hypot(e.clientX-lpx,e.clientY-lpy);pv=pv*0.75+(d/S/dt*1000)*0.25;lpx=e.clientX;lpy=e.clientY;lpt=n;
  if(holding){tiltT=cl(0.45+(e.clientY-py0)/(2.6*S));kxT=cl(kx0+(e.clientX-px0)*0.7,-1.3*S,1.3*S);}});
const up=()=>{holding=false;tiltT=0;};
cv.addEventListener('pointerup',up);cv.addEventListener('pointercancel',up);
cv.addEventListener('keydown',e=>{if(e.code==='Space'||e.code==='Enter'){e.preventDefault();if(!keyHold){keyHold=true;down(0,0);holding=false;}tiltT=0.62;}
  else if(e.code==='ArrowLeft'){kxT=cl(kxT-0.25*S,-1.3*S,1.3*S);pv+=1;}else if(e.code==='ArrowRight'){kxT=cl(kxT+0.25*S,-1.3*S,1.3*S);pv+=1;}
  else if(e.code==='ArrowDown'){tiltT=cl(tiltT+0.08);}else if(e.code==='ArrowUp'){tiltT=cl(tiltT-0.08);}});
cv.addEventListener('keyup',e=>{if(e.code==='Space'||e.code==='Enter'){keyHold=false;tiltT=0;}});

function update(dt){
  st+=dt;clock+=dt;idle+=dt;
  const pouring=holding||keyHold,canPour=stage===1||stage===3;
  let tt=0;
  if(pouring){tt=tiltT;if(ori!=null&&holding)tt=Math.max(tt,cl((-ori-6)/38));}
  if(!canPour)tt=stage===2&&pouring?Math.min(tt,0.1):0;
  const pt=tilt;tilt+=(tt-tilt)*Math.min(1,dt*4);kx+=(kxT-kx)*Math.min(1,dt*5);
  const tv=Math.abs(tilt-pt)/dt;
  flow=canPour?cl((tilt-0.28)/0.55,0,1.4):0;
  pv*=Math.pow(0.08,dt);

  // focus
  let un=cl((pv-2.5)/7)+cl((tv-1.1)/3,0,0.6);
  if(flow>1.02)un+=0.55;
  const [tx]=tipPos(),ly=water>0.01?waterY():bedAt(tx);
  const wall=flow>0.02&&Math.abs(tx-CX)>halfAt(ly)*0.93;
  if(wall)un+=0.6;
  if(stage===2&&pouring)un+=0.45;if(stage===3)un+=restless*0.4;
  if(water>0.97)un+=0.5;
  if(stage>0){const ft=1-cl(un);focus+=(ft-focus)*Math.min(1,dt*(ft<focus?2.4:0.33));}

  // water
  if(flow>0){const a=Math.min(flow,1.2)*0.085*dt;poured+=a;water+=a;
    if(Math.random()<dt*(6+flow*10))bubs.push({x:cl(tx,CX-halfAt(ly)*0.9,CX+halfAt(ly)*0.9)+hs(clock*9)*S*0.25,y:0,r:0,l:0,f:1});
    if(wall||flow>1.02||(stage===3&&Math.random()<dt*restless*30))for(let i=0;i<2;i++)parts.push({x:wall?cl(tx,CX-halfAt(DT+0.4*S),CX+halfAt(DT+0.4*S)):tx,y:wall?DT+0.4*S:ly,vx:hs(clock*31+i)*S*2.5,vy:-S*(1.5+Math.random()*2),l:0.5});}
  if(stage===3&&flow>0)restless=Math.max(0,restless-dt*0.05);
  if(water>1){water=1;}
  const dr=Math.min(water,water*(stage===2?0.05:0.14)*dt+(water>0?0.004*dt:0));water-=dr;drained+=dr;
  dropAcc+=dr*60;while(dropAcc>1){dropAcc--;drops.push({x:CX+hs(clock*13+drops.length)*S*0.05,y:DT+2*S+0.2*S,vy:S*0.5});}
  cupLv=cl(drained/TOT)*0.86-sipDrop;

  if(stage===1&&poured>=BLOOM){stage=2;st=0;bowl(0.14,220);}
  if(stage===2){if(pouring)restless=cl(restless+dt*0.35);restless=cl(restless+cl((pv-2)/8)*dt*0.3);
    if(pouring&&Math.random()<dt*8){const h=halfAt(bedY0())*0.7;parts.push({x:CX+hs(clock*23)*h,y:bedY0()-dome,vx:hs(clock*29)*S*1.5,vy:-S*(1+Math.random()*1.5),l:0.4});}
    const r=cl(st/7);dome=S*0.32*(r*r*(3-2*r))*(1-0.35*cl((st-7)/23))+Math.sin(st*1.3)*S*0.012+Math.sin(st*11)*S*0.06*restless;
    if(Math.random()<dt*2.5){const h=halfAt(bedY0())*0.8;bubs.push({x:CX+hs(clock*17)*h,y:0,r:0,l:0,f:0});}
    if(st>=WAIT){stage=3;st=0;bowl(0.16,196);}}
  else if(stage>=3)dome+=(S*0.1-dome)*Math.min(1,dt*0.5);
  if(stage===3&&poured>=TOT){stage=4;st=0;}
  if(stage===4&&water<0.006&&drops.length===0&&st>1){stage=5;st=0;hush();}
  if(stage===5){if(st>=2.3&&!sipped){sipped=1;slurp();}if(sipped)sipDrop+=(0.14-sipDrop)*Math.min(1,dt*3);if(st>=3.6&&!haad){haad=1;haa();}if(st>=6){stage=6;st=0;wake();}}

  fade+=((stage>=5?1:0)-fade)*Math.min(1,dt*0.9);

  // particles
  const cs=CT()+2.3*S-cupLv*2.3*S*0.95;
  for(const d of drops){d.vy+=S*22*dt;d.y+=d.vy*dt;if(d.y>=cs){d.dead=1;plink();}}drops=drops.filter(d=>!d.dead);
  for(const p of parts){p.vy+=S*18*dt;p.x+=p.vx*dt;p.y+=p.vy*dt;p.l-=dt;}parts=parts.filter(p=>p.l>0);
  for(const b of bubs){b.l+=dt;b.r=S*0.07*Math.sin(Math.min(1,b.l)*Math.PI);}bubs=bubs.filter(b=>b.l<1);

  // audio mix
  if(AC&&!silent&&stage>0&&stage<5){const t=AC.currentTime;
    birdBus.gain.setTargetAtTime(birdOn?0.08+0.8*Math.pow(focus,1.5):0,t,0.35);
    chatBus.gain.setTargetAtTime(0.65*Math.pow(1-focus,1.5),t,0.4);
    pourG.gain.setTargetAtTime(Math.min(flow,1.3)*0.26*(0.85+0.3*Math.random()),t,0.04);
    pourF.frequency.setTargetAtTime(650+water*1000+Math.random()*350,t,0.05);}
}

/* ---------- draw ---------- */
function draw(){
  ctx.setTransform(dpr,0,0,dpr,0,0);ctx.clearRect(0,0,W,H);ctx.lineCap='round';ctx.lineJoin='round';
  amp=S*0.022*(1+3.4*(1-focus));
  const ct=CT(),cb=ct+2.3*S;
  GA=1;
  // cup
  const lvY=cb-cl(cupLv,0,1)*2.3*S*0.95;
  if(cupLv>0.004){const hb=1.2*S-S*0.08,hl=1.2*S+(0.2*S)*((cb-lvY)/(2.3*S))-S*0.08;
    const wave=k=>Math.sin(clock*2+k*3)*S*0.02;
    const top=Array.from({length:9},(_,i)=>[CX-hl+i/8*2*hl,lvY+wave(i)]);
    fill([[CX-hb,cb-S*0.06],...top,[CX+hb,cb-S*0.06]],COF,0.55);
    line(top,{col:COF,seed:41,lw:1.4,a:0.9});}
  line([[CX-1.4*S,ct],[CX-1.2*S,cb],[CX+1.2*S,cb],[CX+1.4*S,ct]],{seed:3});
  line(bz([CX+1.36*S,ct+0.45*S],[CX+2.15*S,ct+0.3*S],[CX+2.15*S,ct+1.55*S],[CX+1.27*S,ct+1.45*S]),{seed:4});
  for(const d of drops)line(ci(d.x,d.y,S*0.035,6),{closed:true,col:COF,lw:1.2,seed:d.x,j:0.3});
  // steam
  if(stage>=5){const a=cl((stage===6?st+2:st-1.5)/2.5)*0.7;
    for(let k=0;k<3;k++){const ox=CX+(k-1)*0.45*S,pts=[];for(let i=0;i<=10;i++){const y=ct-0.25*S-i*0.13*S;pts.push([ox+Math.sin(i*0.7+clock*1.4+k*2)*S*0.13*(i/10+0.3),y]);}line(pts,{a:a*(0.6+0.2*k),lw:1.2,seed:70+k});}}

  GA=1-fade;if(GA<0.01)return hint();
  // dripper
  const db=DT+2*S,y0=bedY0(),h0=halfAt(y0);
  const bed=Array.from({length:13},(_,i)=>{const x=CX-h0+i/12*2*h0;return[x,bedAt(x)];});
  fill([...bed,[CX+0.5*S,db],[CX-0.5*S,db]],COF,0.22);
  for(const [u,v] of SP){const y=y0+v*(db-y0)*0.9+S*0.05,x=CX+u*halfAt(y)*0.8;ctx.globalAlpha=GA*0.5;ctx.fillStyle=COF;ctx.fillRect(x+hs(u*99+boil)*amp*0.3,y,1.6,1.6);}
  ctx.globalAlpha=1;
  line(bed,{col:COF,seed:21,lw:1.5});
  if(water>0.004){const wy=waterY(),hw=halfAt(wy)-S*0.04;const wl=Array.from({length:11},(_,i)=>[CX-hw+i/10*2*hw,wy+Math.sin(clock*5+i*1.7)*S*0.025*(flow+0.25+restless*2)]);
    fill([...wl,...bed.slice().reverse()],COF,0.12);line(wl,{col:COF,seed:22,lw:1.2,a:0.7});}
  for(const b of bubs){const by=b.f&&water>0.01?waterY():bedAt(b.x);if(b.r>0.5)line(ci(b.x,by-b.r*0.6,b.r,7),{closed:true,col:COF,lw:1,a:0.7,seed:b.x,j:0.25});}
  line([[CX-1.95*S,DT],[CX+1.95*S,DT]],{seed:5});
  line([[CX-1.7*S,DT],[CX-0.5*S,db],[CX+0.5*S,db],[CX+1.7*S,DT]],{seed:6});
  line([[CX-0.85*S,db],[CX+0.85*S,db],[CX+0.85*S,db+0.17*S],[CX-0.85*S,db+0.17*S]],{closed:true,seed:7,lw:1.4});
  [-0.55,0,0.55].forEach((r,i)=>line([[CX+r*1.7*S*0.8,DT+0.2*S],[CX+r*0.5*S*0.9,db-0.15*S]],{seed:8+i,lw:1,a:0.35}));
  // stream
  const [tx,ty]=tipPos();
  if(flow>0.01){let lx=tx,ly=water>0.01?waterY():bedAt(tx);const hw=halfAt(ly);if(Math.abs(tx-CX)>hw*0.93){lx=cl(tx,CX-halfAt(DT+0.4*S),CX+halfAt(DT+0.4*S));ly=DT+0.4*S;}
    const n=8,pts=Array.from({length:n+1},(_,i)=>{const t=i/n;return[tx+(lx-tx)*t*t+Math.sin(clock*18+i)*S*0.012*(1+flow),ty+(ly-ty)*t];});
    line(pts,{lw:0.8+Math.min(flow,1.3)*2.4,a:0.75,seed:clock*3,j:0.5});}
  for(const p of parts)line([[p.x,p.y],[p.x-p.vx*0.03,p.y-p.vy*0.03]],{lw:1.2,a:p.l*1.6,seed:p.x,j:0.3});
  // kettle
  const [pxk,pyk]=pivot();ctx.save();ctx.translate(pxk,pyk);ctx.rotate(-tilt*0.75+(stage===2&&(holding||keyHold)?Math.sin(clock*40)*0.04*(0.5+restless):0));
  const s=S;
  line([...bz([-0.7*s,-0.8*s],[-1.0*s,-0.2*s],[-1.25*s,0.5*s],[-1.1*s,0.9*s]),[1.1*s,0.9*s],...bz([1.1*s,0.9*s],[1.25*s,0.5*s],[1.0*s,-0.2*s],[0.7*s,-0.8*s])],{closed:true,seed:11});
  line(bz([-0.62*s,-0.86*s],[-0.3*s,-1.02*s],[0.3*s,-1.02*s],[0.62*s,-0.86*s]),{seed:12,lw:1.4});
  line(ci(0,-1.14*s,0.12*s,9),{closed:true,seed:13,lw:1.4});
  line(bz([1.0*s,-0.55*s],[1.95*s,-0.95*s],[2.05*s,0.55*s],[1.16*s,0.62*s]),{seed:14});
  line([...bz([-1.12*s,0.58*s],[-2.15*s,0.72*s],[-1.95*s,-0.95*s],[-2.78*s,-0.98*s]),[-2.95*s,-0.84*s]],{seed:15});
  line([...bz([-1.06*s,0.34*s],[-1.95*s,0.46*s],[-1.82*s,-1.12*s],[-2.74*s,-1.13*s]),[-2.97*s,-0.94*s]],{seed:16,lw:1.4});
  ctx.restore();
  GA=1;hint();
}
function hint(){
  const show=(stage===0)||((stage===1||stage===3)&&!holding&&!keyHold&&idle>2.5&&st>1.5)||(stage===6&&st>2.5);
  if(!show)return;
  const p=0.5+0.5*Math.sin(clock*1.6);
  if(stage===6){line(ci(CX,CT()+1.15*S,1.9*S*(1+p*0.04),20),{closed:true,a:0.18+0.14*p,lw:1.2,seed:90});return;}
  const [x,y]=pivot();line(ci(x,y,1.75*S*(1+p*0.05),20),{closed:true,a:0.16+0.16*p,lw:1.2,seed:91});
}

let last=performance.now(),bt=0,ct2=0;
function frame(n){const dt=Math.min(0.05,(n-last)/1000);last=n;
  bt+=dt;ct2+=dt;if(!RM&&bt>0.11){boil++;bt=0;}if(ct2>1){readColors();ct2=0;}
  update(dt);draw();requestAnimationFrame(frame);}
requestAnimationFrame(frame);
