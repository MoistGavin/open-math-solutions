// Three representative lower atoms from the original graph programs.
export const roots=[
  {word:'ABAC',k:1,label:'4H · hexagonal',number:'A403005'},
  {word:'ABCACB',k:0,label:'6H · hexagonal',number:'A403066'},
  {word:'ABCACB',k:1,label:'6H · cubic by hexagonal',number:'A403291'}
];
const letter=(word,k)=>word.charCodeAt(((k%word.length)+word.length)%word.length)-65;
const step=(word,k,direction)=>(letter(word,k+direction)-letter(word,k)+3)%3===1?1:-1;
function mix({word,k},length,direction) {
  const period=BigInt(word.length), cycles=length/period, tail=length%period;
  let plus=0n;
  for(let j=0;j<word.length;j++) {
    if(step(word,k+direction*j,direction)===1)
      plus+=cycles+BigInt(BigInt(j)<tail);
  }
  return plus*(length-plus);
}
export function shell(root,n) {
  if(n<0n)throw new RangeError('Distance cannot be negative.');
  const m=n/2n, odd=n%2n;
  const base=n===0n?1n:10n*m*m+2n+odd*(10n*m+2n);
  const up=mix(root,m,1), down=mix(root,m+odd,-1);
  return {base,up,down,total:base+up+down};
}
// Enumerate every vertex within the radius, recording the distance of first
// discovery. This calculation is independent of the shell formula above.
export function cluster(root,n) {
  const {word,k}=root, nodes=[], edges=[], id=new Map(), counts=Array(n+1).fill(0);
  function add(j,x,y,upper,distance) {
    const key=[j,x,y,upper].join();
    if(!id.has(key)) {
      id.set(key,nodes.length);
      counts[distance]++;
      // Use unit bond length, so that the angle between any two bonds
      // leaving a given atom has cosine -1/3.
      nodes.push({j,x,y,upper,distance,
        point:[Math.sqrt(8/27)*(x+y/2),Math.sqrt(2/9)*y,(j-k)*4/3+Number(upper)]});
    }
    return id.get(key);
  }
  add(k,0,0,false,0);
  for(let i=0;i<nodes.length;i++) {
    const {j,x,y,upper,distance}=nodes[i];
    if(distance===n)continue;
    const direction=upper?1:-1, s=step(word,j,direction);
    const link=(b,u,v)=>{
      const h=add(b,u,v,!upper,distance+1);
      if(h>i)edges.push([i,h]);
    };
    link(j,x,y);
    for(const [a,b] of [[1,1],[-2,1],[1,-2]])link(j+direction,x+s*a,y+s*b);
  }
  return {nodes,edges,counts};
}
function scene(canvas,group,n,angle,tilt) {
  const c=canvas.getContext('2d'), rad=Math.PI/180;
  c.setTransform(2,0,0,2,0,0);
  c.clearRect(0,0,500,450);
  const co=Math.cos(angle*rad), si=Math.sin(angle*rad);
  const u=Math.cos(tilt*rad), v=Math.sin(tilt*rad);
  const maxDist=Math.max(1,...group.nodes.map(a=>Math.hypot(...a.point)));
  const zoom=205/maxDist, radius=Math.min(15,zoom*.151);
  const points=group.nodes.map(({point:[x,y,z],distance})=>{
    const a=co*x-si*y, b=si*x+co*y;
    return {x:250+a*zoom,y:225+(v*b-u*z)*zoom,depth:(u*b+v*z)/maxDist,distance};
  });
  c.lineCap='round';
  const shapes=points.map(p=>({p,depth:p.depth}));
  for(const [i,j] of group.edges) {
    const a=points[i], b=points[j];
    shapes.push({a,b,depth:(a.depth+b.depth)/2-.002});
  }
  shapes.sort((a,b)=>a.depth-b.depth);
  for(const {a,b,p,depth} of shapes) {
    if(!p) {
      c.beginPath();
      c.moveTo(a.x,a.y);
      c.lineTo(b.x,b.y);
      c.lineWidth=radius*.38;
      c.strokeStyle='rgba(87,119,159,'+(.48+depth*.2)+')';
      c.stroke();
      continue;
    }
    const core=p.distance===0, outer=p.distance===n;
    const r=radius*(core?1.27:outer?1:.80)*(1+p.depth*.105);
    const g=c.createRadialGradient(p.x-r*.34,p.y-r*.38,r*.08,p.x,p.y,r);
    g.addColorStop(0,core?'#ffcf92':outer?'#78bdfa':'#e3eaf2');
    g.addColorStop(.5,core?'#df6515':outer?'#2166bc':'#a7bcd4');
    g.addColorStop(1,core?'#953704':outer?'#0a377c':'#6c88ab');
    c.fillStyle=g;
    c.beginPath();
    c.arc(p.x,p.y,r,0,Math.PI*2);
    c.fill();
    c.strokeStyle='#fff';
    c.lineWidth=1.25;
    c.stroke();
  }
}
function interactive() {
  const el=id=>document.getElementById(id), fmt=n=>n.toLocaleString('en-US');
  const canvas=el('crystal'), range=el('radius'), degrees=el('angle');
  const params=new URLSearchParams(location.search);
  const choice=roots.findIndex(o=>o.number===params.get('root'));
  let selected=choice===-1?1:choice, group, tilt=18;
  const distance=Number(params.get('d')??3);
  let n=Number.isInteger(distance)&&distance>=0&&distance<=8?distance:3;
  let angle=Number(params.get('angle')??23);
  if(!Number.isInteger(angle)||angle<0||angle>359)angle=23;
  const tiltArg=Number(params.get('tilt')??18);
  if(Number.isInteger(tiltArg)&&Math.abs(tiltArg)<=80)tilt=tiltArg;
  const big=el('far');
  function read(s){return /^\d{1,31}$/.test(s)&&BigInt(s)<=10n**30n?BigInt(s):null;}
  let far=read(params.get('far')??'')??100n;
  function share() {
    el('share').href='?root='+roots[selected].number+'&d='+n+'&angle='+angle+'&tilt='+tilt+'&far='+far+'#explore';
  }
  function paint() {
    scene(canvas,group,n,angle,tilt);
    degrees.value=angle;
    el('elevation').value=tilt;
    share();
  }
  function update() {
    const root=roots[selected], result=shell(root,BigInt(n));
    group=cluster(root,n);
    if(BigInt(group.counts[n])!==result.total)throw new Error('Graph and formula disagree.');
    el('shell-total').textContent=fmt(result.total)+(n===0?' atom':' atoms');
    el('how').textContent=[result.base,result.up,result.down].map(fmt).join(' + ')+' = '+fmt(result.total);
    canvas.setAttribute('aria-label',root.label+', '+result.total+' at distance '+n+'. '+group.nodes.length+' atoms in the whole cluster.');
    el('which-site').textContent=root.number+' · '+root.word;
    el('distance').textContent=n;
    el('closer').disabled=n===0;
    el('further').disabled=n===8;
    range.value=n;
    el('cluster-size').textContent=fmt(group.nodes.length)+' including all nearer atoms';
    roots.forEach((r,i)=>{
      const b=el('site-'+i);
      b.setAttribute('aria-pressed',String(i===selected));
      b.lastElementChild.textContent=fmt(shell(r,BigInt(n)).total);
    });
    paint();
  }
  function table() {
    big.value=String(far);
    big.setCustomValidity('');
    el('chosen-distance').textContent=fmt(far);
    roots.forEach((r,i)=>el('sum-'+i).textContent=fmt(shell(r,far).total));
    share();
  }
  roots.forEach((_,i)=>el('site-'+i).addEventListener('click',()=>{selected=i;update();}));
  range.addEventListener('input',()=>{n=Number(range.value);update();});
  el('closer').addEventListener('click',()=>{n=Math.max(0,n-1);update();});
  el('further').addEventListener('click',()=>{n=Math.min(8,n+1);update();});
  degrees.addEventListener('input',()=>{angle=Number(degrees.value);paint();});
  el('elevation').addEventListener('input',()=>{tilt=Number(el('elevation').value);paint();});
  el('reset-view').addEventListener('click',()=>{angle=23;tilt=18;paint();});
  let drag;
  canvas.addEventListener('pointerdown',e=>{
    canvas.setPointerCapture(e.pointerId);
    drag={id:e.pointerId,x:e.clientX,y:e.clientY,angle,tilt};
  });
  canvas.addEventListener('pointermove',e=>{
    if(drag?.id!==e.pointerId)return;
    angle=((Math.round(drag.angle+e.clientX-drag.x)%360)+360)%360;
    tilt=Math.max(-80,Math.min(80,Math.round(drag.tilt+e.clientY-drag.y)));
    paint();
  });
  canvas.addEventListener('lostpointercapture',()=>{drag=null;});
  big.addEventListener('input',()=>big.setCustomValidity(''));
  el('count-query').addEventListener('submit',e=>{
    e.preventDefault();
    const value=read(big.value.trim());
    if(value===null){
      big.setCustomValidity('Enter an integer from 0 through 10 to the power of 30, with no separators.');
      big.reportValidity();
    } else {far=value;table();}
  });
  update();
  table();
}
if(typeof document!=='undefined')interactive();
