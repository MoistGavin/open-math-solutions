// Exact integer lookup for A403092. No table or remote queries.
// n is a BigInt. Only the two normalized ratios are rounded for display.
const min=(a,b)=>a<b?a:b;
const max=(a,b)=>a>b?a:b;
const jump=(r,d)=>r===0n?[d-1n,d-1n]:[r-1n,d+1n];
export function anchor(s,q,d) {
  const r=2n*q+2n-d;
  return (2n*d**3n+3n*d*d+32n*q*q+192n*q-
    3n*(d%2n)-12n*r*(r+1n)-194n*d-288n*s-536n)/24n;
}
export function generation(n) {
  if(n<71n)throw new RangeError('The first generation starts at term 71.');
  let s=0n, q=7n;
  while(anchor(s+1n,2n*q,2n*q+1n)+2n<=n){s++;q*=2n;}
  let lo=max(9n,q+1n), hi=2n*q+3n;
  while(lo+1n<hi) {
    const m=(lo+hi)/2n;
    if(anchor(s,q,m)+2n<=n)lo=m;
    else hi=m;
  }
  return {q,d:lo,z:anchor(s,q,lo),r:2n*q+2n-lo};
}
function start(n) {
  let value=3n, run=0n, best=0n;
  const history=new Set([value]);
  for(let i=2n;i<=n;i++) {
    const unit=history.has(i-5n)?history.has(i):history.has(i-2n);
    value+=unit?1n:2n;
    run=unit?run+1n:0n;
    best=max(best,run);
    history.add(value);
  }
  return {value,best};
}
export function lookup(n) {
  if(n<1n)throw new RangeError('Term numbers start at 1.');
  if(n<71n)return start(n).value;
  const {d,z,r}=generation(n);
  const w=z+(d+1n)**2n/4n+r-8n;
  let k=n-z-2n;
  const [a,b]=jump(r,d);
  if(k<a+4n)return w+1n+k;
  const x=w+a+5n;
  k-=a+4n;
  // m fully crossed spacings account for m(b-m) present integers.
  let lo=0n, hi=(b-8n)/2n+1n;
  while(lo+1n<hi) {
    const m=(lo+hi)/2n;
    if(m*(b-m)<=k)lo=m;
    else hi=m;
  }
  const j=b-2n*lo, u=k-lo*(b-lo);
  let correction=0n;
  if(j===8n)correction=BigInt(u>=3n);
  if(j===9n)correction=BigInt(u>=4n)+BigInt(u>=7n);
  return x+1n+k+lo+correction;
}
export function longest(n) {
  if(n<0n)throw new RangeError('The number of gaps cannot be negative.');
  if(n<70n)return start(n+1n).best;
  const {q,d,z,r}=generation(n+1n);
  const best=max(q===7n?10n:q+4n,d-2n);
  const k=n-z-1n;
  const [a,b]=jump(r,d);
  return max(best,max(min(k,a+3n),min(max(0n,k-a-4n),b-2n)));
}
export function sampleRounds(count) {
  let z=69, r=7, d=9;
  return Array.from({length:count},()=>{
    const lengths=[r+5];
    for(let k=d;k>=10;k-=2)lengths.push(k);
    if(d%2)lengths.push(5);
    lengths.push(4,3);
    const holes=[z];
    for(const length of lengths)holes.push(holes.at(-1)+length);
    const result={z,r,d,lengths,holes};
    z=holes.at(-1);
    [r,d]=r?[r-1,d+1]:[d-1,d-1];
    return result;
  });
}
export function readIndex(s) {
  const value=(s??'').trim();
  if(!/^\d{1,61}$/.test(value))return null;
  const n=BigInt(value);
  return n>=1n&&n<=10n**60n?n:null;
}
function interactive() {
  const el=id=>document.getElementById(id), fmt=n=>n.toLocaleString('en-US');
  const params=new URLSearchParams(location.search);
  let n=readIndex(params.get('n'))??10000000n;
  const rounds=sampleRounds(10);
  let i=Number(params.get('round'));
  if(!Number.isInteger(i)||i<0||i>=rounds.length)i=0;
  const input=el('index');
  const share=()=>el('share').href='?n='+n+'&round='+i+'#explore';
  function update() {
    const a=lookup(n), best=longest(n), excess=a-n;
    input.value=n.toString();
    input.setCustomValidity('');
    el('term').textContent=fmt(a);
    el('excess').textContent=fmt(excess);
    el('run').textContent=fmt(best);
    el('excess-ratio').textContent=(Number(excess)/Math.cbrt(Number(n)**2)).toFixed(6);
    el('run-ratio').textContent=(Number(best)/Math.cbrt(Number(n))).toFixed(6);
    for(const b of document.querySelectorAll('[data-n]'))
      b.setAttribute('aria-pressed',String(b.dataset.n===String(n)));
    share();
  }
  input.addEventListener('input',()=>input.setCustomValidity(''));
  el('query').addEventListener('submit',e=>{
    e.preventDefault();
    const v=readIndex(input.value);
    if(v===null) {
      input.setCustomValidity('Use a whole number from 1 to 10 to the power of 60, with no separators.');
      input.reportValidity();
    } else { n=v;update(); }
  });
  for(const b of document.querySelectorAll('[data-n]')) {
    b.addEventListener('click',()=>{n=BigInt(b.dataset.n);update();});
  }
  function draw() {
    const {z,r,d,lengths,holes}=rounds[i];
    el('where').textContent='Generation '+(i+1)+' of '+rounds.length;
    el('range').textContent=z+' to '+holes.at(-1);
    el('spacings').textContent=lengths.join(', ');
    el('older').disabled=i===0;
    el('newer').disabled=i===rounds.length-1;
    const dots=[];
    for(let x=z;x<=holes.at(-1);x++) {
      const elem=document.createElement('span');
      elem.textContent=x;
      const missing=holes.includes(x);
      elem.className=missing?'hole':'';
      elem.title=x+(missing?' is skipped':' is in the sequence');
      dots.push(elem);
    }
    el('strip').replaceChildren(...dots);
    el('skips').textContent='Omitted integers: '+holes.join(', ')+'.';
    const label='r = '+r+' and d = '+d+'. ';
    el('behavior').textContent=label+(r===0?
      'The first spacing has reached 5. On the next step it merges with the following spacing.':
      i===8?'After the merger the first spacing has grown from 5 to 20.':
      'The first spacing contracts from '+(r+5)+' to '+(r+4)+' in the next generation.');
    share();
  }
  el('older').addEventListener('click',()=>{if(i>0){i--;draw();}});
  el('newer').addEventListener('click',()=>{if(i<rounds.length-1){i++;draw();}});
  el('merge').addEventListener('click',()=>{i=7;draw();});
  draw();
  update();
}
if(typeof document!=='undefined')interactive();
