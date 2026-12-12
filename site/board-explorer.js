// The factors are small enough for exact integer arithmetic for 1 ≤ n ≤ 10.
// A position in the product is a mixed-radix integer, starting at zero.
export function widths(n) {
  return Array.from({length:n}, (_,s) => Math.min(2*s+1,2*n-1-2*s));
}

export function total(n) {
  return widths(n).reduce((t,m) => t*m*(m+1), 1);
}

export function decode(n, rank) {
  return widths(n).map(m => {
    const size = m*(m+1), digit = rank % size;
    rank = Math.floor(rank/size);
    return [Math.floor(digit/(m+1)), digit%(m+1)];
  });
}

export function encode(code) {
  const ms = widths(code.length);
  return code.reduceRight((t,[a,b],s) => (t*ms[s]+a)*(ms[s]+1)+b, 0);
}

export function slots(a,b) {
  return a < b ? [2*a,2*b-1] : [2*a+1,2*b];
}

export function construct(code) {
  const w = 2*code.length, holes = new Set(), pairs = [];
  const cell = (k,x) => [x+Math.max(k-w,0), x+Math.max(w-k,0)];
  function pair(i,x,j,y,block) {
    pairs.push({p:cell(i,x),q:cell(j,y),block,grid:i!==j});
    if (i !== j) {
      holes.add(i*w+x);
      holes.add(j*w+y);
    }
  }
  code.forEach(([a,b],s) => {
    const k = 4*s+2, [u,v] = slots(a,b);
    pair(k-1,k<=w ? u-u%2 : u+u%2,k,u,s);
    pair(k,v,k+1,k<w ? v+v%2 : v-v%2,s);
  });
  for (let k=1;k<2*w;k++) {
    for (let x=0;x<Math.min(k,2*w-k);) {
      if (holes.has(k*w+x)) x++;
      else {
        pair(k,x,k,x+1,k%4===0 ? -1 : Math.floor(k/4));
        x+=2;
      }
    }
  }
  return pairs;
}

function interactive() {
  const el = id => document.getElementById(id);
  const format = x => x.toLocaleString('en-US');
  const params = new URLSearchParams(location.search);
  const bounded = (name, fallback, max) => {
    const val = Number(params.get(name));
    return Number.isSafeInteger(val) && val >= 1 && val <= max ? val : fallback;
  };
  let n = bounded('n',3,10), block = bounded('block',Math.ceil(n/2),n)-1;
  let rank = bounded('match',n===3?15:1,total(n))-1;
  let code = decode(n,rank);
  const fig = el('board'), choose = el('choose'), picker = el('blocks');
  const svg = (name,attrs) => {
    const node = document.createElementNS('http://www.w3.org/2000/svg',name);
    for (const [k,v] of Object.entries(attrs)) node.setAttribute(k,v);
    fig.append(node);
  };
  function renderBoard() {
    const w = 2*n, pairs = construct(code), first = 4*block+1;
    fig.replaceChildren();
    fig.setAttribute('viewBox',[-.6,-.6,w+.2,w+.2].join(' '));
    fig.setAttribute('aria-label',w+' by '+w+' board, '+2*n*(n-1)+' diagonals and '+2*n+' grid edges. Triple '+(block+1)+' is highlighted.');
    for (let y=0;y<w;y++) for (let x=0;x<w;x++) {
      const k = w+x-y;
      svg('rect',{x:x-.493,y:y-.493,width:.986,height:.986,rx:.08,
        fill:k===first+1?'#ffe1bc':k===first||k===first+2?'#fff0dc':(x+y)%2?'#e8eef6':'#f3f6fb'});
    }
    for (const {p:[x,y],q:[u,v],grid,block:s} of pairs) {
      const focus = s===block;
      const color = grid ? focus?'#ba4508':'#124891' : focus?'#684929':'#8195b1';
      svg('line',{x1:x,y1:y,x2:u,y2:v,stroke:color,'stroke-width':grid ? .23 : .11,'stroke-linecap':'round'});
      for (const [cx,cy] of [[x,y],[u,v]]) svg('circle',{cx,cy,r:grid ? .18 : .125,fill:color});
    }
  }
  function update() {
    const m = widths(n)[block], [a,b] = code[block], [u,v] = slots(a,b);
    el('which').value = n;
    el('position').max = total(n);
    el('position').value = rank+1;
    el('outof').textContent = 'of '+format(total(n));
    el('diag-total').textContent = 2*n*(n-1);
    el('grid-total').textContent = 2*n;
    el('ways').textContent = format(total(n));
    el('factors').textContent = widths(n).map(x=>x*(x+1)).join(' × ')+' = '+(n%2?(n-1)+'! × '+(n+1)+'!':'('+n+'!)²');
    el('triple').textContent = 'Lines '+(4*block+1)+'–'+(4*block+3)+' · '+m*(m+1)+' choices';
    el('pairing').textContent = 'Choice ('+a+', '+b+') uses middle slots '+u+' and '+v+'.';
    el('share').href = '?n='+n+'&match='+(rank+1)+'&block='+(block+1)+'#explore';
    [...picker.children].forEach((x,i)=>x.setAttribute('aria-pressed',String(i===block)));
    [...choose.children].forEach((x,i)=>x.setAttribute('aria-pressed',String(i===a*(m+1)+b)));
    renderBoard();
  }
  function buttons(container, count, name, run) {
    container.replaceChildren();
    for (let i=0;i<count;i++) {
      const b=document.createElement('button');
      b.type='button';
      b.textContent = name(i);
      b.addEventListener('click',()=>run(i));
      container.append(b);
    }
  }
  function select() {
    const m=widths(n)[block];
    choose.style.setProperty('--cols', m+1);
    const coord = i => [Math.floor(i/(m+1)), i%(m+1)];
    buttons(choose,m*(m+1),i=>m<6 ? coord(i).join(',') : String(i+1),i=>{
      code[block]=coord(i);
      rank=encode(code);
      update();
    });
    [...choose.children].forEach((x,i)=>{
      const tag = 'Choice '+coord(i).join(', ')+' for slots '+slots(...coord(i)).join(' and ');
      x.setAttribute('aria-label',tag);
      x.title=tag;
    });
    update();
  }
  function setup() {
    buttons(picker,n,i=>String(i+1),i=>{block=i;select();});
    select();
  }
  function jump(k) {
    rank=((k % total(n))+total(n))%total(n);
    code=decode(n,rank);
    update();
  }
  el('which').addEventListener('change',e=>{
    n=Number(e.target.value);
    block=Math.ceil(n/2)-1;
    rank=Math.floor(total(n)*.32);
    code=decode(n,rank);
    setup();
  });
  el('prev').addEventListener('click',()=>jump(rank-1));
  el('next').addEventListener('click',()=>jump(rank+1));
  el('mix').addEventListener('click',()=>jump(rank+1+Math.floor(Math.random()*(total(n)-1))));
  function typed() {
    const k=el('position').valueAsNumber;
    if (Number.isSafeInteger(k) && k>0 && k<=total(n)) jump(k-1);
    else el('position').value = rank+1;
  }
  el('position').addEventListener('change',typed);
  el('position').addEventListener('keydown',e=>{if(e.key==='Enter') typed();});
  setup();
}
if (typeof document !== 'undefined') interactive();
