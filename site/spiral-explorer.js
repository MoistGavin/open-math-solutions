// A401675. Integer coordinates in the basis 1, 1+ω.
export const largestIndex = 10000000000;
export const sceneMax = 468;  // twelve rings
export function radius(n) {
  if (!Number.isSafeInteger(n) || n < 0 || n > largestIndex) throw new RangeError('Invalid spiral index');
  let r = Math.floor(Math.sqrt(n / 3));
  if (3*r*(r+1) < n) r++;
  return r;
}
export function point(n) {
  if (n===0) return [0,0];
  const r=radius(n), j=n-3*r*(r-1)-1, t=j%r+1;
  switch (Math.floor(j/r)) {
    case 0: return [r,t-r];
    case 1: return [r-t,t];
    case 2: return [-t,r];
    case 3: return [-r,r-t];
    case 4: return [t-r,-t];
    case 5: return [t,-r];
  }
}
export function gap([a,b],[x,y]) {
  let u=Math.abs(a-x), v=Math.abs(b-y);
  while (v) [u,v]=[v,u%v];
  return u;
}
export function sight(n,m) {
  if (!Number.isInteger(m) || m<0 || m>=n) throw new RangeError('Choose an earlier point');
  const [x,y]=point(n), [a,b]=point(m), g=gap([x,y],[a,b]), dx=a-x, dy=b-y;
  return {g,dx,dy,first:g===1?null:[x+dx/g,y+dy/g]};
}

function sieve(N) {
  const mu=new Int8Array(N+1).fill(1), composite=new Uint8Array(N+1);
  mu[0]=0;
  for(let p=2;p<=N;p++) if(!composite[p]) {
    for(let i=p;i<=N;i+=p) {composite[i]=1; mu[i]*=-1;}
    for(let i=p*p;i<=N;i+=p*p) mu[i]=0;
  }
  return mu;
}
let mu=sieve(128);
// Count the earlier points with both coordinates congruent to the observer.
// The six pairs of adjacent forms give the side parameters (ring,position).
function sameClass(d,r,J,forms) {
  let count=Number(forms[0]%d===0 && forms[2]%d===0);
  for (let k=0;k<6;k++) {
    const a=forms[k], b=forms[k+1], u=((-a%d)+d)%d, v=((-b%d)+d)%d;
    const c=Math.floor((r-1+u)/d);
    count+=c*(c-1)/2+(u<=v?c:0);
    if ((r-a)%d===0) count+=Math.floor((Math.min(r,Math.max(0,J-k*r))+v)/d);
  }
  return count;
}
export function exact(n) {
  const r=radius(n), J=n-3*r*(r-1)-1, [x,y]=point(n);
  const forms=[x,x+y,y,-x,-x-y,-y,x];
  if (2*r>=mu.length) mu=sieve(2*r);
  let value=0;
  // The sum of the unsigned counts is at most 2*n + 18*r*(1+log(2*r))
  // + 26*r for n>0. All integer intermediates fit in 53 bits.
  for(let d=1;d<=2*r;d++) if(mu[d]) value+=mu[d]*sameClass(d,r,J,forms);
  return value;
}

function interactive() {
  const $=id=>document.getElementById(id), board=$('sky'), ns='http://www.w3.org/2000/svg';
  const fmt=n=>n.toLocaleString('en-US'), pct=(a,n)=>n?(100*a/n).toFixed(6)+'%':'—';
  const params=new URL(location.href).searchParams;
  function parameter(key,initial,lo,hi) {
    const s=params.get(key);
    return s && /^\d+$/.test(s) && +s>=lo && +s<=hi ? +s : initial;
  }
  let n=parameter('n',40,1,sceneMax), m=parameter('m',0,0,n-1), large=parameter('index',10000000000,0,largestIndex);
  const points=Array.from({length:sceneMax+1},(_,i)=>point(i));
  const which=new Map(points.map((p,i)=>[p.toString(),i]));
  function share() {
    const url=new URL(location.href);
    url.search=new URLSearchParams({n,m,index:large}).toString();
    url.hash='explore';
    $('share').href=url.href;
    url.hash='calculate';
    $('big-share').href=url.href;
  }
  function draw() {
    const r=radius(n), [x,y]=points[n], scale=210/(r+0.55);
    const xy=([i,j])=>[240+(i+j/2)*scale,216-j*Math.sqrt(3)/2*scale];
    const pos=points.slice(0,n+1).map(xy), end=pos[n], target=pos[m];
    const {g,dx,dy,first}=sight(n,m);
    const blocker=first===null?null:which.get(first.toString());
    const blue='#1453a0', red='#b44415', gold='#fbba38', green='#00735f';
    const add=(tag,attrs={},label)=> {
      const a=document.createElementNS(ns,tag);
      for (const [k,v] of Object.entries(attrs)) a.setAttribute(k,v);
      if(label)a.textContent=label;
      board.append(a);
      return a;
    };
    const dot=(p,k,fill,stroke='none',width=0)=>add('circle',{cx:p[0],cy:p[1],r:k,fill,stroke,'stroke-width':width});
    const line=(p,q,color,dashed)=>add('line',{x1:p[0],y1:p[1],x2:q[0],y2:q[1],stroke:color,
      'stroke-width':Math.min(4.5,scale*.12),'stroke-linecap':'round','stroke-dasharray':dashed?'6 6':'none'});
    board.replaceChildren();
    add('title',{},'From P('+n+') toward P('+m+'). '+(g===1?'Clear view.':'Blocked by P('+blocker+').'));
    const k=Math.min(12,scale*.19);
    const ring=[[r,0],[0,r],[-r,r],[-r,0],[0,-r],[r,-r]].map(xy);
    add('polygon',{points:ring.join(' '),fill:'#f5f9ff',stroke:'#c1d4eb','stroke-dasharray':'4 4','stroke-width':1.5});
    if ($('trace-path').checked) add('polyline',{points:pos.join(' '),fill:'none',stroke:'#a6bfdb','stroke-width':Math.min(2.3,scale*.08),'stroke-linejoin':'round'});
    if (g>1) {
      line(end,xy(first),red,false);
      line(xy(first),target,red,true);
    } else line(end,target,green,false);
    let visible=0;
    for(let j=0;j<n;j++) {
      const seen=gap(points[j],points[n])===1;
      if (seen) visible++;
      if (j===m) dot(pos[j],k*1.83,'none','#142f54',Math.min(3,k*.44));
      if (j===blocker) dot(pos[j],k*1.54,gold,'#8b4300',1.1);
      dot(pos[j],k,seen?blue:'#fff',seen?'white':'#718499',seen?k*.13:k*.39);
    }
    dot(end,k*1.6,red,'white',1.5);
    dot(end,k*.5,'white');
    if ($('labels').checked && r<=5) pos.forEach((p,i)=>{
      if(i===n)return;
      add('text',{x:p[0],y:p[1]+.35*k,'text-anchor':'middle','font-size':k*1.04,'font-weight':650,
        fill:gap(points[i],points[n])===1?'#fff':'#273d5f'},String(i));
    });
    $('labels').disabled=r>5;
    pos.slice(0,n).forEach((p,i)=>{
      const hit=dot(p,Math.min(32,scale*.49),'transparent');
      hit.setAttribute('data-i',i);
      const title=document.createElementNS(ns,'title');
      title.textContent='P('+i+') · '+(gap(points[i],points[n])===1?'visible':'hidden');
      hit.append(title);
    });
    $('visible-count').textContent=fmt(visible)+' of '+fmt(n);
    $('fraction').textContent=pct(visible,n)+' visible';
    $('level').textContent='Ring '+r+' · P('+n+') at ('+x+', '+y+')';
    $('line-title').textContent='P('+n+') → P('+m+')';
    $('line-result').textContent=g===1?'Clear line of sight':'Blocked by P('+blocker+')';
    $('obstacle').textContent='The coordinate changes are '+dx+' and '+dy+'. Their gcd is '+g+'. '+
      (g===1?'There is no lattice point in between.':'The first point in the way lies 1/'+g+' of the way along the segment, at ('+first.join(', ')+').');
    $('eye').value=$('eye-slider').value=n;
    $('aim').value=m; $('aim').max=n-1;
    $('previous').disabled=n===1; $('next').disabled=n===sceneMax;
    for(const b of document.querySelectorAll('[data-n]')) b.setAttribute('aria-pressed',String(n===+b.dataset.n&&m===+b.dataset.m));
    share();
  }
  function move(i,j=m) {
    n=Math.min(sceneMax,Math.max(1,Math.round(i)));
    m=Math.min(n-1,Math.max(0,Math.round(j)));
    draw();
  }
  for(const id of ['eye','aim']) $(id).addEventListener('change',()=>{
    const value=$(id).valueAsNumber;
    if(!Number.isFinite(value)) {draw();return;}
    if(id==='eye') move(value); else move(n,value);
  });
  $('previous').onclick=()=>move(n-1);
  $('next').onclick=()=>move(n+1);
  $('eye-slider').oninput=e=>move(+e.target.value);
  $('trace-path').onchange=$('labels').onchange=draw;
  for(const b of document.querySelectorAll('[data-n]')) b.onclick=()=>move(+b.dataset.n,+b.dataset.m);
  board.addEventListener('click',event=>{
    const idx=event.target.getAttribute('data-i');
    if(idx!==null) move(n,+idx);
  });
  function calculate(i) {
    large=i;
    const value=exact(i);
    $('big-index').value=i;
    $('large-value').textContent=fmt(value);
    $('large-ratio').textContent=i?pct(value,i)+' visible':'No earlier points';
    $('number-divisors').textContent=fmt(2*radius(i));
    for(const b of document.querySelectorAll('[data-large]')) b.setAttribute('aria-pressed',String(i===+b.dataset.large));
    share();
  }
  $('big-query').onsubmit=e=>{
    e.preventDefault();
    const value=$('big-index').valueAsNumber;
    if(Number.isInteger(value)&&value>=0&&value<=largestIndex) calculate(value);
  };
  for(const b of document.querySelectorAll('[data-large]')) b.onclick=()=>calculate(+b.dataset.large);
  draw(); calculate(large);
}
if(typeof document!=='undefined')interactive();
