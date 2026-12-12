// Exact finite sums and polynomial recurrences for A137644 and A137637.
export function choose(n,k) {
  if (k<0 || k>n) return 0n;
  const length=Math.min(k,n-k);
  let r=1n;
  for(let i=1;i<=length;i++) r=r*BigInt(n+1-i)/BigInt(i);
  return r;
}
export function parts(kind,n,parameter) {
  return Array.from({length:n+1},(_,k)=>{
    const m=kind==='A'?n+k:2*k+parameter;
    const w=kind==='A'?BigInt(parameter)**BigInt(k):1n;
    const left=choose(m,k), right=choose(m,n-k);
    return {m,k,w,left,right,value:left*right*w};
  });
}
const sum=list=>list.reduce((a,b)=>a+b,0n);
export function direct(kind,n,parameter) {
  return sum(parts(kind,n,parameter).map(t=>t.value));
}
export function coefficients(kind,index,parameter,original=false) {
  const n=BigInt(index), v=BigInt(parameter);
  if(original) {
    if (parameter!==(kind==='A'?1:2)) throw new RangeError('The original recurrence is for the original parameter');
    if(kind==='A')return [45n*n*(n-1n),-2n*(157n*n-66n)*(n-1n),12n*(-3n*n*n+21n*n-26n),
      -2n*(14n*n+3n)*(n-2n),-4n*(2n*n-5n)*(n-3n)];
    return [-(n+2n)*(73n*n-24n),2n*(70n*n*n+184n*n+211n),1113n*n*n+126n*n+604n,
      4n*(456n*n*n-525n*n+122n),4n*(310n*n*n-696n*n+291n),2n*(79n*n-63n)*(2n*n-5n)];
  }
  if (kind==='A') {
    const square=n*n, cube=square*n;
    return [
      -n*(n-1n)*(v+4n)*((54n+16n*v)*n-(87n+26n*v)),
      (n-1n)*(546n-1368n*n+648n*square + (1032n-2688n*n+1272n*square)*v
        +(434n-1136n*n+536n*square)*v*v+(52n-136n*n+64n*square)*v*v*v),
      942n-2676n*n+2340n*square-648n*cube+(-282n+936n*n-864n*square+240n*cube)*v
        +(-172n+520n*n-464n*square+128n*cube)*v*v,
      (n-2n)*(2n*n-3n)*((108n*n-66n)+(32n*n-20n)*v)
    ];
  }
  if (v===2n) {
    const square=n*n, cube=square*n, fourth=cube*n;
    return [-(n+2n)*(cube-6n*square+15n*n-6n),
      3n*fourth-15n*cube+29n*square+23n*n+32n,
      12n*fourth-54n*cube+86n*square+92n*n+4n,
      12n*fourth-54n*cube+102n*square+2n*n-46n,
      2n*(2n*n-3n)*(cube-3n*square+6n*n+4n)];
  }
  const t=2n*n+v, m=n*(n+v), square=t*t, cube=square*t;
  return [-(t-1n)*m,2n*(cube-1n)-6n*t*m,6n*cube-12n*square+10n*t+8n-9n*(t+1n)*m,
    6n*cube-36n*square+38n*t+52n,4n*cube-32n*square+44n*t+68n,(t+1n)*(t-4n)*(t-7n)];
}
export function recurrence(kind,limit,parameter,original=false) {
  const order=coefficients(kind,0,parameter,original).length-1;
  const values=[];
  for(let i=0;i<=limit;i++) {
    if(i<order) {
      values.push(direct(kind,i,parameter));
      continue;
    }
    const c=coefficients(kind,i,parameter,original);
    const numerator=-sum(c.slice(1).map((x,j)=>x*values[i-j-1]));
    if (c[0]===0n || numerator%c[0]!==0n) throw new Error('Invalid recurrence coefficient');
    values.push(numerator/c[0]);
  }
  return values;
}

function interactive() {
  const $=id=>document.getElementById(id), fmt=n=>n.toLocaleString('en-US');
  const params=new URL(location.href).searchParams;
  function read(key,lo,hi,defaultValue) {
    const k=params.get(key);
    return k&&/^\d+$/.test(k)&&+k>=lo&&+k<=hi?+k:defaultValue;
  }
  let kind=params.get('sum')==='B'?'B':'A';
  let n=read('n',3,60,3), v=read('p',0,12,kind==='A'?1:2), k=read('k',0,n,-1);
  const ns='http://www.w3.org/2000/svg';
  for(let i=0;i<=12;i++) $('parameter').add(new Option(i,i));
  function render() {
    const isA=kind==='A', canonical=v===(isA?1:2);
    const order=coefficients(kind,0,v).length-1;
    n=Math.max(n,order);
    $('term-index').min=order; $('term-index').value=n;
    $('back-term').disabled=n===order; $('next-term').disabled=n===60;
    $('param-name').textContent=isA?'Weight v':'Row d';
    $('parameter').value=v;
    $('which-a').setAttribute('aria-pressed',String(isA));
    $('which-b').setAttribute('aria-pressed',String(!isA));
    $('restore').disabled=canonical;
    $('term-formula').textContent=isA?'vᵏ × C(n+k, k) × C(n+k, n−k)':'C(2k+d, k) × C(2k+d, n−k)';
    $('sequence-name').textContent=canonical?(isA?'A137644':'A137637'):(isA?'Weighted sum':'A137634, row '+v);
    const summands=parts(kind,n,v), values=recurrence(kind,n,v);
    const total=sum(summands.map(x=>x.value));
    const maximum=summands.reduce((a,b)=>b.value>a.value?b:a);
    if (k<0||k>n) k=maximum.k;
    const svg=$('bars');
    svg.replaceChildren();
    const element=(tag,attributes,label)=>{
      const s=document.createElementNS(ns,tag);
      for(const [attr,val] of Object.entries(attributes))s.setAttribute(attr,val);
      if(label!==undefined)s.textContent=label;
      svg.append(s);return s;
    };
    const stride=504/(n+1);
    element('path',{d:'M 8 192 H 512',stroke:'#7795bd','stroke-width':1.5});
    for (const t of summands) {
      const height=Number(t.value*166000n/maximum.value)/1000, left=8+stride*t.k;
      const width=Math.max(2,Math.min(70,stride*.79));
      const selected=t.k===k, h=t.value>0n?Math.max(.9,height):0;
      element('rect',{x:left+(stride-width)/2,y:192-h,width,height:h,
        rx:Math.min(4,width/4),fill:selected?'#b24609':'#1c579f'});
      if(selected) element('path',{d:'M '+(left+.5*stride-5)+' '+(183-h)+' h10 l-5 6 Z',fill:'#b24609'});
      if(n<=12 || t.k===k || (t.k===0 && k>n*.1) || (t.k===n && k<n*.9))
        element('text',{x:left+stride*.5,y:217,'text-anchor':'middle',fill:selected?'#923706':'#334d70',
          'font-size':17,'font-weight':selected?750:500},String(t.k));
      const mark=element('rect',{x:left,y:0,width:stride,height:224,fill:'transparent','data-k':t.k});
      const title=document.createElementNS(ns,'title');
      title.textContent='k = '+t.k+' · '+fmt(t.value);mark.append(title);
    }
    svg.setAttribute('aria-label','Contributions for k from 0 to '+n+'. The largest term is at k = '+maximum.k+'.');
    const active=summands[k];
    $('factor-term').textContent='k = '+k;
    $('term-slider').max=n; $('term-slider').value=k;
    $('factor-values').textContent=(isA?fmt(active.w)+' × ':'')+fmt(active.left)+' × '+fmt(active.right)+' = '+fmt(active.value);
    $('portion').textContent=(Number((active.value*10000n+total/2n)/total)/100).toFixed(2)+'% of the total';
    $('order').textContent=order;
    $('result-direct').textContent=fmt(total);
    $('result-direct').classList.toggle('long',total>999999999999n);
    $('term-label').textContent=kind+'('+n+')';
    const original=canonical&&n>order?recurrence(kind,n,v,true)[n]:null;
    $('verify').textContent=values[n]===total && (original===null||original===total)?
      (original!==null?'All three calculations agree.':'The recurrence and direct sum agree.'):'Disagreement. Check the inputs.';
    $('method-count').textContent=canonical?(n>order?'The proposed recurrence also gives this result using '+(order+1)+' earlier terms.':
      'The proposed recurrence begins at index '+(order+1)+'.'):(isA?'The weighted proof works for any rational weight. The calculator uses nonnegative integers.':
      'The five-term history works in every row of the array. Row 2 needs just four.');
    const coefficientsNow=coefficients(kind,n,v);
    const list=$('weights');
    list.replaceChildren();
    for(let i=1;i<=order;i++) {
      const row=document.createElement('div'), label=document.createElement('span'), val=document.createElement('b');
      label.textContent=kind+'('+(n-i)+')';
      val.textContent=fmt(coefficientsNow[i])+' × '+fmt(values[n-i]);
      row.append(label,val);list.append(row);
    }
    $('divide').textContent=fmt(-coefficientsNow[0]);
    const url=new URL(location.href);
    url.search=new URLSearchParams({sum:kind,n,p:v,k});url.hash='explore';
    $('share').href=url.href;
  }
  function reset(newKind) {
    kind=newKind; v=kind==='A'?1:2; k=-1; render();
  }
  $('which-a').onclick=()=>reset('A');
  $('which-b').onclick=()=>reset('B');
  $('restore').onclick=()=>reset(kind);
  $('parameter').onchange=e=>{v=+e.target.value;k=-1;render();};
  $('term-index').onchange=e=>{const i=e.target.valueAsNumber;if(Number.isInteger(i))n=Math.max(3,Math.min(60,i));k=-1;render();};
  $('back-term').onclick=()=>{n--;k=-1;render();};
  $('next-term').onclick=()=>{n++;k=-1;render();};
  $('term-slider').oninput=e=>{k=+e.target.value;render();};
  $('bars').onclick=e=>{
    const t=e.target.getAttribute('data-k');
    if(t!==null){k=+t;render();}
  };
  render();
}
if(typeof document!=='undefined')interactive();
