// Forced transitive translations in two dimensions.
// A point is the proposed translation vector, not a state of the system.
const same=([x,y],[u,v])=>x===u&&y===v;
const onLine=([x,y],[u,v])=>x*v===y*u;
const name=([x,y])=>'('+x+', '+y+')';
const zero=([x,y])=>x===0&&y===0;
function gcd(x,y) {
  let a=Math.abs(x),b=Math.abs(y);
  while(b) [a,b]=[b,a%b];
  return a;
}
function factors(n) {
  const list=[];
  for(let p=2;p*p<=n;p++) if(n%p===0) {
    list.push(p);while(n%p===0)n/=p;
  }
  if(n>1)list.push(n);
  return list;
}
// Normalize one coefficient of a nonzero form to 1. This lists
// each one-dimensional kernel over the field of p elements once.
export function coverage(required,p) {
  const forms=[[0,1],...Array.from({length:p},(_,i)=>[1,i])];
  const open=forms.filter(([a,b])=>required.every(([x,y])=>(a*x+b*y)%p!==0));
  return {p,covered:forms.length-open.length,total:forms.length,separating:open[0]??null};
}
export function closure(required) {
  const singleton=required.some(zero), cache=new Map();
  function testPrime(p) {
    if(!cache.has(p))cache.set(p,coverage(required,p));
    return cache.get(p);
  }
  return v=>{
    if (singleton) return {forced:true,reason:'singleton'};
    if (zero(v)) return {forced:false,reason:'zero'};
    const parallel=required.find(w=>onLine(v,w));
    if (!parallel) return {forced:false,reason:'line'};
    const primes=factors(gcd(...v)).map(testPrime);
    const miss=primes.find(a=>a.separating!==null);
    return {forced:!miss,reason:miss?'prime':(primes.length?'covered':'primitive'),miss,primes,parallel};
  };
}
export const presets=[
  {yes:[[1,0],[0,1]], no:[[2,0]]},
  {yes:[[1,0],[0,1],[1,1]], no:[[2,0]]},
  {yes:[[1,0],[0,1],[1,1]], no:[[3,0],[0,3],[3,3]]},
  {yes:[[0,0]], no:[[2,1]]},
];
const side=5;
function pack(vectors) {return vectors.map(p=>p.join(',')).join('_');}
export function unpack(s) {
  if(s===null||s.length>850)return null;
  if(s==='')return [];
  const a=s.split('_');
  if(a.length>121||a.some(v=>!/^(-?[0-5]),(-?[0-5])$/.test(v)))return null;
  const vectors=a.map(v=>v.split(',').map(Number));
  if(new Set(vectors.map(v=>v.join(','))).size!==vectors.length)return null;
  return vectors;
}
function form([a,b]) {
  if(!a)return 'y';
  if(!b)return 'x';
  return b===1?'x + y':'x + '+b+'y';
}
function explanation(v,t) {
  if(t.reason==='singleton')return 'The zero move does nothing. For it to connect every pair of open sets the system must be a singleton. Then all moves work.';
  if(t.reason==='zero')return 'The origin is optional unless you require it. A system with two distinct configurations can exclude the zero move.';
  if(t.reason==='line')return 'No required move lies on the line through the origin and '+name(v)+'. We may exclude that whole line.';
  const start='It lies on the line of '+name(t.parallel)+'. ';
  if(t.reason==='primitive')return start+'Its coordinates are coprime, so no prime can block it.';
  if(t.reason==='prime')return start+'Modulo '+t.miss.p+', the form '+form(t.miss.separating)+
    ' is nonzero on every required move and zero here. Its kernel can be excluded.';
  return start+'For each common prime divisor of its coordinates, every possible kernel meets a required point. Excluding this move would also exclude a required one.';
}
function interactive() {
  const $=id=>document.getElementById(id), grid=$('move-grid'), items=[];
  const params=new URL(location.href).searchParams;
  let yes=unpack(params.get('required')), no=unpack(params.get('forbidden')), pick=unpack(params.get('point'));
  if(!yes||!no||yes.some(u=>no.some(v=>same(u,v)))) {
    yes=presets[1].yes;no=presets[1].no;
  }
  let selected=pick?.length===1?pick[0]:(no[0]||yes[0]||[0,0]),mode='yes';
  function choose(v) {
    selected=v;
    if(mode==='inspect'){draw();return;}
    const before=mode==='yes'?yes:no;
    yes=yes.filter(x=>!same(x,v)); no=no.filter(x=>!same(x,v));
    if(mode!=='erase'&&!before.some(x=>same(x,v))) {
      if(mode==='yes')yes=[...yes,v];else no=[...no,v];
    }
    draw();
  }
  const loc=([x,y])=>(side-y)*(2*side+1)+x+side;
  for(let y=side;y>=-side;y--) for(let x=-side;x<=side;x++) {
    const v=[x,y],el=document.createElement('button');
    el.type='button';el.className='move';
    if(x===0)el.classList.add('vertical');
    if(y===0)el.classList.add('horizontal');
    if(!x&&!y)el.classList.add('origin');
    el.addEventListener('click',()=>choose(v));
    el.addEventListener('keydown',e=>{
      const step={ArrowUp:[0,1],ArrowDown:[0,-1],ArrowLeft:[-1,0],ArrowRight:[1,0]}[e.key];
      if(!step)return;
      e.preventDefault();
      const w=[x+step[0],y+step[1]];
      if(w.some(c=>Math.abs(c)>side))return;
      selected=w;draw();items[loc(w)].el.focus();
    });
    grid.append(el);items.push({v,el});
  }
  function draw() {
    const evaluate=closure(yes), conflicts=no.filter(v=>evaluate(v).forced);
    let count=0;
    for(const {el,v} of items) {
      const forced=evaluate(v).forced, y=yes.some(w=>same(w,v)), n=no.some(w=>same(w,v));
      const state=y?'required':n?(forced?'conflict':'forbidden'):forced?'forced':'optional';
      if(forced&&!y)count++;
      el.dataset.state=state;
      el.setAttribute('aria-label',name(v)+' · '+state);
      el.title=name(v)+' · '+state;
      el.setAttribute('aria-pressed',String(y||n));
      el.tabIndex=same(v,selected)?0:-1;
      el.classList.toggle('picked',same(v,selected));
    }
    $('compatibility').textContent=conflicts.length?'Impossible':'Compatible';
    $('compatibility').classList.toggle('no',conflicts.length>0);
    $('conflicts').textContent=conflicts.length?
      (conflicts.length===1?name(conflicts[0])+' is both forced and forbidden.':
       conflicts.length+' forbidden moves are forced, including '+name(conflicts[0])+'.'):
      'A single binary subshift can satisfy all these choices.';
    $('grid-count').textContent=yes.length+' required · '+no.length+' forbidden · '+count+' more forced in view';
    const test=evaluate(selected);
    $('chosen-move').textContent=name(selected)+' · '+(test.forced?'Forced':'Can be excluded');
    $('move-why').textContent=explanation(selected,test);
    const chips=$('kernel-counts');
    chips.replaceChildren();
    for(const p of [2,3,5]) {
      const {covered,total}=coverage(yes,p);
      const row=document.createElement('div');
      const title=document.createElement('span'),value=document.createElement('b'),strip=document.createElement('div');
      title.textContent='Mod '+p;value.textContent=covered+' / '+total;
      for(let i=0;i<total;i++) {
        const item=document.createElement('i');
        if(i<covered)item.className='inked';
        strip.append(item);
      }
      row.append(title,strip,value);chips.append(row);
    }
    for(const el of document.querySelectorAll('[data-mode]'))el.setAttribute('aria-pressed',String(el.dataset.mode===mode));
    for(const el of document.querySelectorAll('[data-preset]')) {
      const data=presets[Number(el.dataset.preset)];
      el.setAttribute('aria-pressed',String(pack(data.yes)===pack(yes)&&pack(data.no)===pack(no)));
    }
    const url=new URL(location.href);
    url.search=new URLSearchParams({required:pack(yes),forbidden:pack(no),point:pack([selected])}).toString();
    url.hash='explore';$('share').href=url.href;
  }
  for(const b of document.querySelectorAll('[data-mode]'))b.onclick=()=>{mode=b.dataset.mode;draw();};
  for(const b of document.querySelectorAll('[data-preset]'))b.onclick=()=>{
    const a=presets[Number(b.dataset.preset)];
    yes=a.yes;no=a.no;selected=no[0];mode='yes';draw();
  };
  $('clear-grid').onclick=()=>{yes=[];no=[];mode='yes';selected=[0,0];draw();};
  draw();
}
if(typeof document!=='undefined')interactive();
