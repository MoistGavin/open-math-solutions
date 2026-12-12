// Four small independent experiments accompanying the formal proofs.
const ps=[];
for(let x=2;ps.length<400;x++)if(ps.every(p=>x%p!==0))ps.push(x);
export function arrangement(m) {
  const ring=Array.from({length:m},(_,i)=>ps[i%2===0?i/2:m-(i+1)/2]);
  const line=[ps[m],...ring];
  function edge(a){
    const i=a.slice(1).map((v,k)=>v*a[k]);
    const best=Math.max(...i), k=i.indexOf(best);
    return {best,left:a[k],right:a[k+1]};
  }
  return {ring,line,circle:edge([...ring,ring[0]]),path:edge(line)};
}
export function support(n) {
  if(n<4)return {sum:0};
  for(let s=1;s<ps.length;s++)for(let a=0;2*a<s;a++) {
    const b=s-a;
    if(ps[a]*ps[b]>n)return {sum:s,a,b,p:ps[a],q:ps[b]};
  }
  throw Error('Outside table');
}
export function animalCounts(d,last) {
  const p=Array.from({length:d+1},()=>[]),a=[1n],b=[];
  for(let n=0;n<last;n++) {
    p[1].push(n===0?1n:a[n-1]);
    for(let j=2;j<=d;j++) {
      let t=0n;
      for(let i=0;i<=n;i++)t+=p[j-1][i]*p[1][n-i];
      p[j].push(t);
    }
    let step=0n;
    for(let j=1;j<=d;j+=2)step+=p[j][n];
    b.push(step);
    a.push(a.reduce((s,x,i)=>s+x*b[n-i],0n));
  }
  return a;
}
export function prefix(word) {
  const t=[0,0,0],rows=[];
  let fail=0;
  for(const c of word) {
    const k='abc'.indexOf(c);
    if(k<0)return null;
    t[k]++;
    const ok=(!t[0]||t[0]>=Math.max(t[1],t[2]))&&(!t[1]||t[1]>=t[2]);
    rows.push([...t,ok]);
    if(!ok&&!fail)fail=rows.length;
  }
  return {rows,fail,all:t.every(x=>x>0)};
}
export function wordCounts(last) {
  const v=[0n];
  let layer=new Map([['0,0,0',1n]]);
  for(let i=1;i<=last;i++) {
    const out=new Map();
    let total=0n;
    for(const [key,ways] of layer)for(let j=0;j<3;j++) {
      const next=key.split(',').map(Number);
      next[j]++;
      const [a,b,c]=next;
      if((a&&a<Math.max(b,c))||(b&&b<c))continue;
      const k=next.join(',');
      out.set(k,(out.get(k)||0n)+ways);
      if(a*b*c)total+=ways;
    }
    v.push(total);layer=out;
  }
  return v;
}
// Reverse breadth-first search from all four aligned positions.
// State uses the six faces in the order east, west, north, south, up, down.
const ref='EWNSUD',delta=[[1,0],[-1,0],[0,1],[0,-1]];
const rolls=[[4,5,2,3,1,0],[5,4,2,3,0,1],[0,1,4,5,3,2],[0,1,5,4,2,3]];
function rotate(r,m) {
  const p=rolls[(m%4)^1];
  if(m<4)return [...r].map(a=>ref[p[ref.indexOf(a)]]).join('');
  return p.map(i=>r[i]).join('');
}
const key=(x,y,r)=>[x,y,r].join(',');
let table;
export function diceTable() {
  if(table)return table;
  const queue=delta.map(([x,y])=>[x,y,ref]),next=new Map(),spins=new Set();
  for(const v of queue)next.set(key(...v),[]);
  for(let j=0;j<queue.length;j++) {
    const [x,y,r]=queue[j],path=next.get(key(x,y,r));
    spins.add(r);
    if(path.length===25)continue;
    for(let m=0;m<8;m++) {
      const [dx,dy]=delta[m%4],a=x-dx,b=y-dy;
      if(!a&&!b)continue;
      const s=rotate(r,m),k=key(a,b,s);
      if(!next.has(k)) {
        next.set(k,[m^1,...path]);
        queue.push([a,b,s]);
      }
    }
  }
  const orientations=new Map([...spins].map(s=>[s[0]+s[2]+s[4],s]));
  table={orientations,route:(x,y,t)=>next.get(key(x,y,orientations.get(t)))};
  return table;
}
function mount(){
  const $=id=>document.getElementById(id);
  const show=(k,v)=>{$(k).textContent=v;};
  const kind=$('experiment').dataset.kind;
  const read=id=>Number($(id).value);
  function setup(id,options){
    for(const k of options)$(id).add(new Option(String(k),String(k)));
  }
  if(kind==='dice') {
    const {orientations}=diceTable();
    setup('orientation',[...orientations.keys()].sort());
    $('orientation').value='ESD';
  }
  const words=kind==='ternary'?wordCounts(32):[];
  function run() {
    if(kind==='primes') {
      const m=read('size'),{ring,line,circle,path}=arrangement(m);
      show('size-show',m);
      show('ring-order',ring.join(' → ')+' → 2');
      show('line-order',line.join(' → '));
      for(const [id,t] of [['ring-max',circle],['line-max',path]])show(id,t.left+' × '+t.right+' = '+t.best);
      show('answer',circle.best===path.best?'Equal at '+circle.best:'Different by '+(path.best-circle.best));
      const input=$('bound');
      if(!input.value||!input.validity.valid){show('pair','Enter a whole number from 4 to 1,000,000.');return;}
      const n=read('bound'),{a,b,p,q,sum}=support(n);
      show('pair',p+' × '+q+' = '+p*q+' > '+n+'. The least index sum is '+a+' + '+b+' = '+sum+'. The partition value is '+Math.floor(Math.sqrt(4*(n-3)/3))+'.');
    } else if(kind==='animals') {
      const n=read('order'),d=read('d'),a=animalCounts(d,n);
      show('order-show',n+1);
      show('animal-count',a[n].toLocaleString('en-US'));
      show('equation','P² = 1 + x + xP^'+(d+2));
      show('child',(d+1)/2+' choices for the second site');
      const row=animalCounts(d,5);
      show('small-counts',row.map(String).join(' · '));
    } else if(kind==='ternary') {
      const w=$('word').value.toLowerCase(),v=prefix(w);
      $('letters').replaceChildren();
      if(!v||w.length>32){show('answer','Use up to 32 letters a, b or c.');show('ways','');return;}
      for(const [i,c] of [...w].entries()){
        const span=document.createElement('span');
        span.textContent=c;
        if(!v.rows[i][3])span.className='bad';
        span.title='Prefix '+(i+1)+' · '+v.rows[i].slice(0,3).join(', ');
        $('letters').append(span);
      }
      show('answer',v.fail?'First failure at letter '+v.fail:v.all?'Valid word':'Use all three letters');
      show('ways',words[w.length].toLocaleString('en-US')+' valid words of length '+w.length);
    } else if(kind==='dice') {
      const x=read('east'),y=read('north'),t=$('orientation').value;
      show('dx',x);show('dy',y);
      const path=diceTable().route(x,y,t);
      show('answer',!x&&!y?'Overlapping dice':path===undefined?'Impossible':path.length===0?'Already aligned':path.length===1?'1 roll':path.length+' rolls');
      show('turns',!x&&!y?'Separate the dice first.':!path?'The separation and rotation have the wrong parity.':!path.length?'The dice already match on neighboring squares.':path.map(m=>['1 east','1 west','1 north','1 south','2 west','2 east','2 south','2 north'][m]).join(' → '));
      show('excess',path?'Extra rolls beyond the distance minimum · '+(path.length+1-Math.abs(x)-Math.abs(y)):'');
    }
  }
  for(const b of document.querySelectorAll('[data-word]'))b.onclick=()=>{$('word').value=b.dataset.word;run();};
  $('explore').addEventListener('input',run);
  $('explore').addEventListener('change',run);
  run();
}
if(typeof document!=='undefined')mount();
