// Multiplication by a series with constant coefficient 1 preserves the gcd
// through every fixed index. Only the pentagonal exponents can change it.
export function gcd(x,y) {
  while (y) [x,y]=[y,x%y];
  return x<0n ? -x : x;
}
export function content(r) {
  let x=24*r, y=1;
  for (const p of [2,3]) while (x%p===0) {x/=p; y*=p;}
  return BigInt(y);
}
export function trace(r) {
  const final=content(r), steps=[];
  let g=0n;
  // The differences are values of a polynomial of degree 2r. The 2r+1
  // consecutive arguments -r,…,r (including zero) determine its fixed divisor.
  for (let j=1;j<=r;j++) {
    for (const k of [-j,j]) {
      const n=k*(3*k+1)/2;
      const base=Math.abs(6*k+1);
      const diff=BigInt(base)**BigInt(2*r)-1n;
      const next=gcd(g,diff);
      if (next!==g) steps.push({n,base,g:next,old:g});
      g=next;
      if (g===final) return steps;
    }
  }
  throw Error('The finite computation and theorem disagree');
}
function interactive() {
  const el=id=>document.getElementById(id);
  const fmt=x=>x.toLocaleString('en-US');
  const params=new URLSearchParams(location.search);
  const bounded=(name,fallback,max)=>{
    const x=Number(params.get(name));
    return Number.isInteger(x)&&x>=1&&x<=max?x:fallback;
  };
  let r=bounded('r',6,100), n=bounded('n',6,15050), steps, limit;
  const exponent=el('exponent'), slider=el('index'), milestones=el('milestones');
  for (let j=1;j<=100;j++) exponent.add(new Option(2*j,j));
  const compact=x=>x>999999999999n?String(x).length+' digits':fmt(x);
  function update() {
    const final=content(r);
    const i=steps.findLastIndex(s=>s.n<=n), current=steps[i], next=steps[i+1];
    const common=current.g, extra=common/final;
    el('n').textContent=fmt(n);
    slider.value=n;
    el('now').textContent=compact(common);
    el('exact').textContent=fmt(final);
    el('math').textContent='24 × '+r+' = '+fmt(24*r)+'. '+(24*r===Number(final)?'Only factors 2 and 3 occur.':'Removing the other prime factors gives '+fmt(final)+'.');
    el('excess').textContent=extra===1n?'Exact gcd reached':'Extra factor of '+compact(extra);
    el('why').textContent=next?
      'At index '+fmt(next.n)+', the base '+next.base+' cuts the gcd down to '+fmt(next.g)+'.':
      'The prefix reaches the proven gcd at index '+fmt(current.n)+'. Every later coefficient is a multiple of '+fmt(final)+'.';
    el('calculation').textContent=current.old?
      'gcd('+fmt(current.old)+', '+current.base+'^'+2*r+' − 1) = '+fmt(common):
      current.base+'^'+2*r+' − 1 = '+fmt(common);
    el('trigger').textContent='Arithmetic at index '+fmt(current.n);
    el('back').disabled=n===1;
    el('ahead').disabled=n===limit;
    el('share').href='?r='+r+'&n='+n+'#explore';
    [...milestones.children].forEach((b,j)=>{
      b.setAttribute('aria-pressed',String(j===i));
      b.classList.toggle('past',j<i);
    });
    for (const button of document.querySelectorAll('[data-exp]')) {
      button.setAttribute('aria-pressed',String(Number(button.dataset.exp)===r*2));
    }
  }
  function reset(initial) {
    steps=trace(r);
    limit=Math.max(12, Math.ceil(steps[steps.length-1].n*1.08),initial);
    n=initial;
    exponent.value=r;
    slider.max=limit;
    el('end').textContent=fmt(limit);
    milestones.replaceChildren();
    for (const s of steps) {
      const b=document.createElement('button');
      const label=document.createElement('span'), value=document.createElement('strong');
      b.type='button';
      label.textContent='n = '+fmt(s.n);
      value.textContent=compact(s.g);
      b.append(label,value);
      b.addEventListener('click',()=>{n=s.n;update();});
      milestones.append(b);
    }
    update();
  }
  for (const b of document.querySelectorAll('[data-exp]')) {
    b.addEventListener('click',()=>{r=Number(b.dataset.exp)/2;reset(Number(b.dataset.index));});
  }
  exponent.addEventListener('change',()=>{r=Number(exponent.value);reset(2);});
  slider.addEventListener('input',()=>{n=Number(slider.value);update();});
  el('back').addEventListener('click',()=>{n=Math.max(1,n-1);update();});
  el('ahead').addEventListener('click',()=>{n=Math.min(limit,n+1);update();});
  reset(n);
}
if (typeof document!=='undefined') interactive();
