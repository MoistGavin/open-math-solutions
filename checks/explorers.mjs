// Run with Node 22.7 or newer. No packages required.
import assert from 'node:assert/strict';
import {construct, encode, decode, total} from '../site/board-explorer.js';
import {trace, gcd, content} from '../site/series-explorer.js';
function fact(n) {return n<=1?1:n*fact(n-1);}
function checkBoard(n,r) {
  const code=decode(n,r), pairs=construct(code), seen=new Set();
  assert.equal(encode(code),r);
  let d=0;
  for(const {p:[x,y],q:[u,v]} of pairs) {
    assert.ok((u===x+1&&v===y)||(u===x&&v===y-1)||(u===x+1&&v===y+1));
    if (x!==u&&y!==v) d++;
    for (const [a,b] of [[x,y],[u,v]]) {
      assert.ok(a>=0&&a<2*n&&b>=0&&b<2*n);
      assert.ok(!seen.has(a*2*n+b));
      seen.add(a*2*n+b);
    }
  }
  assert.equal(seen.size,4*n*n);
  assert.equal(d,2*n*(n-1));
}
let boards=0;
for(let n=1;n<=10;n++) {
  assert.equal(total(n), n%2 ? fact(n-1)*fact(n+1) : fact(n)**2);
  const k=Math.min(20000,total(n));
  for(let j=0;j<k;j++) {
    checkBoard(n,Number(BigInt(j)*BigInt(total(n)-1)/BigInt(k-1)));
    boards++;
  }
}
console.log('Validated '+boards+' board ranks across all displayed sizes.');
let checked=0;
for(let r=1;r<=100;r++) {
  const steps=trace(r), last=steps.at(-1).n, support=[];
  for (let k=-r;k<=r;k++) {
    const n=k*(3*k+1)/2;
    if (n>0&&n<=last) support.push([n,k%2===0?1n:-1n,BigInt(6*k+1)**BigInt(2*r)]);
  }
  const a=[1n];
  let g=0n;
  for(let j=1;j<=last;j++){
    let t=0n;
    for(const [n,s,w] of support) if(n<=j)t+=s*((n===j?w:0n)-a[j-n]);
    a.push(t);
    g=gcd(g,t);
    assert.equal(g,steps.findLast(s=>s.n<=j).g);
    checked++;
  }
  assert.equal(g,content(r));
}
console.log('Compared '+checked+' running gcds to direct series division for every displayed power.');
assert.deepEqual(trace(6).map(s=>[s.n,s.g]),[[1,244140624n],[2,1872n],[7,144n]]);
assert.deepEqual(trace(39).slice(1).map(s=>[s.n,s.g]),[[2,5688n],[260,72n]]);

import {matrix, permanent, preset, parseOrder, minimum} from '../site/permanent-explorer.js';
import {lookup, longest, readIndex, sampleRounds, generation} from '../site/hiccup-explorer.js';
function* permutations(unused,prefix=[]) {
  if(!unused.length)yield prefix;
  for(const v of unused)yield*permutations(unused.filter(x=>x!==v),[...prefix,v]);
}
// The direct matrix algorithm in the explorer must match the recurrence.
function sumRows(a) {
  const p=[1n];
  for(let n=1;n<a.length;n++) {
    let t=0n, power=1n;
    for(let i=1;i<=n;i++) {
      t+=power*BigInt(a[i])*p[n-i];
      power*=BigInt(a[0]);
    }
    p.push(t);
  }
  return p.at(-1);
}
let assignments=0;
for(let n=0;n<=7;n++) {
  let best=0, next=0;
  const low=minimum(n);
  for(const a of permutations(preset(n))) {
    const value=permanent(matrix(a));
    assert.equal(value,sumRows(a));
    assert.ok(value>=low);
    if(value===low)best++;
    else if(n>=2) {
      const gap=value-low;
      assert.ok(gap>=(n===2?4n:3n));
      if(gap===(n===2?4n:3n))next++;
    }
    assignments++;
  }
  assert.equal(best,n===2?4:1);
  if(n>=2)assert.ok(next>0);
}
for(let n=2;n<=9;n++) {
  assert.equal(permanent(matrix(preset(n))),minimum(n));
  assert.equal(permanent(matrix(preset(n,true))),minimum(n)+(n===2?4n:3n));
  assert.deepEqual(parseOrder(String(preset(n))),preset(n));
}
assert.deepEqual(parseOrder('1,2,2'),preset(5,true));
console.log('Checked '+assignments+' matrix assignments and all offered presets.');
// Use the original recurrence for independent term and run comparisons.
const count=10000000, seen=new Uint8Array(2*count+10);
let v=3, run=0, longestSeen=0, queries=0;
seen[3]=1;
for(let t=1;t<=count;t++) {
  const before=v, k=t+1;
  if(seen[k-5]?seen[k]:seen[k-2]){v++;run++;}
  else {v+=2;run=0;}
  seen[v]=1;
  longestSeen=Math.max(longestSeen,run);
  if(t<=300000 || t%107===0 || t===count || run===0) {
    assert.equal(lookup(BigInt(t)),BigInt(before));
    assert.equal(longest(BigInt(t)),BigInt(longestSeen));
    queries++;
  }
}
for(const {z,r,d,holes} of sampleRounds(400)) {
  assert.ok(holes.at(-1)<=v);
  for(let j=z;j<=holes.at(-1);j++)assert.equal(seen[j]===0,holes.includes(j));
  const state=generation(BigInt(z+2));
  assert.equal(state.z,BigInt(z));
  assert.equal(state.d,BigInt(d));
  assert.equal(state.r,BigInt(r));
}
assert.equal(lookup(10n**18n),1000001310369410492n);
assert.equal(longest(10n**18n),2289424n);
assert.equal(lookup(10n**60n),1000000000000000000013103706971044483035582660480281921194619n);
assert.equal(longest(10n**60n),228942848510666373558n);
for(const s of ['0','1.2','3e4','16a','1'.repeat(61),'-4','',null])assert.equal(readIndex(s),null);
assert.equal(readIndex('1'+'0'.repeat(60)),10n**60n);
console.log('Compared '+queries+' term and run pairs to the recursion through 10 million gaps and checked 400 complete generations.');

import {cluster,roots,shell} from '../site/diamond-explorer.js';
import {createHash} from 'node:crypto';
const sequenceDigests=[
  [52,'07db7b6e399d0773680a7da148a17fc43171103141b8be08fc3339ade1297eef'],
  [51,'1d98ff09f9f02339cf49c1d5d86209fc8bac535da42731092b5a8b9aab84c7a8'],
  [51,'8f177edc7c5b1ba4ee866a1403ec74ea5352623e28aef2d8ddd8c416ed48f43e']
];
for(const [i,root] of roots.entries()) {
  const [size,hash]=sequenceDigests[i];
  const values=Array.from({length:size},(_,k)=>shell(root,BigInt(k)).total);
  assert.equal(createHash('sha256').update(values.join(',')).digest('hex'),hash);
  const {counts,nodes,edges}=cluster(root,16);
  counts.forEach((v,k)=>assert.equal(BigInt(v),values[k]));
  const neighbors=nodes.map(()=>[]);
  for(const [a,b] of edges) {
    const delta=nodes[a].point.map((v,j)=>v-nodes[b].point[j]);
    assert.ok(Math.abs(Math.hypot(...delta)-1)<1e-10);
    assert.equal(Math.abs(nodes[a].distance-nodes[b].distance),1);
    neighbors[a].push(delta);
    neighbors[b].push(delta.map(v=>-v));
  }
  for(const [j,ns] of neighbors.entries()) {
    if(nodes[j].distance<16)assert.equal(ns.length,4);
    for(const a of ns)for(const b of ns)if(a!==b) {
      const dot=a.reduce((x,v,k)=>x+v*b[k],0);
      assert.ok(Math.abs(dot+1/3)<1e-10);
    }
  }
  const b=BigInt(root.word.length/2);
  for(let power=0n;power<=30n;power++){
    const k=10n**power;
    assert.equal(shell(root,k+4n*b).total-shell(root,k).total,21n*b*(k+2n*b));
  }
}
console.log('Confirmed 154 diamond counts, all bond lengths, angles, and distances through 16, and large-index shifts through 10^30.');

import {point, radius, sight, gap as spiralGap, exact as spiralCount, sceneMax, largestIndex} from '../site/spiral-explorer.js';
const sequence=[], previous=new Set();
let lines=0;
for (let n=0;n<=10000;n++) {
  const p=point(n), [x,y]=p, r=radius(n);
  assert.ok(!previous.has(String(p)));
  assert.equal(Math.max(Math.abs(x),Math.abs(y),Math.abs(x+y)),r);
  const a=spiralCount(n);
  sequence.push(a);
  if (n<=sceneMax) {
    let visible=0;
    for(let m=0;m<n;m++) {
      lines++;
      const {g,first}=sight(n,m);
      if (first===null) visible++;
      else {
        assert.ok(previous.has(String(first)));
        assert.equal(spiralGap(first,p),1);
        assert.equal(spiralGap(first,point(m)),g-1);
      }
    }
    assert.equal(visible,a);
  }
  previous.add(String(p));
}
assert.equal(createHash('sha256').update(sequence.join(',')).digest('hex'),'28d891395370cd1538ba21ca6742b9ff5604f0054835a33be60e0eefd968c6e7');
for (const [n,a] of [[1e6,608146],[1e8,60796177],[1e10,6079278325]]) assert.equal(spiralCount(n),a);
for (let r=1;3*r*(r+1)<largestIndex;r++) {
  const end=3*r*(r+1);
  assert.equal(radius(end),r);
  assert.equal(radius(end+1),r+1);
  assert.deepEqual(point(end),[r,-r]);
  assert.deepEqual(point(end+1),[r+1,-r]);
}
for (const bad of [-1,1.5,NaN,largestIndex+1]) assert.throws(()=>spiralCount(bad),RangeError);
assert.throws(()=>sight(10,10),RangeError);
console.log('Spiral matched 10,001 published terms, '+lines+' lines of sight and three large examples.');

import {parts as binomialParts,direct as binomialSum,recurrence as binomialSequence} from '../site/binomial-explorer.js';
let familyTests=0;
for(const kind of ['A','B']) {
  const param=kind==='A'?1:2;
  const n=kind==='A'?500:1000;
  const hash=kind==='A'?'87a7f2a5f55c0f4f5102ee84ffa121f3c558b72f86c5dbd33f7ea963e69b682c':'53e10b51b0619d4342b57a732569c7bde2de61bb40eda39c24e4256ee661f74a';
  const shorter=binomialSequence(kind,n,param);
  assert.deepEqual(shorter,binomialSequence(kind,n,param,true));
  assert.equal(createHash('sha256').update(shorter.join(',')).digest('hex'),hash);
  for(let v=0;v<=12;v++) {
    const predicted=binomialSequence(kind,60,v);
    for (let i=0;i<=60;i++) {
      assert.equal(predicted[i],binomialSum(kind,i,v));
      assert.ok(binomialParts(kind,i,v).some(t=>t.value>0n));
      familyTests++;
    }
  }
}
assert.deepEqual(binomialParts('A',3,1).map(t=>t.value),[1n,24n,50n,20n]);
console.log('Both recurrence orders matched 1,502 table values and '+familyTests+' family cases matched direct sums.');

import {closure as forcedMoves, coverage, unpack, presets as moveCases} from '../site/translations-explorer.js';
{
  const box=[[0,0],[1,0],[0,1],[1,1],[1,-1],[1,2],[-2,-1],[2,0],[-3,0],[4,4],[0,6],[3,6],[0,-2],[3,-3]];
  const masks=[];
  for(let mask=0;mask<(1<<box.length);mask++) {
    const test=forcedMoves(box.filter((_,i)=>mask>>i&1));
    const forced=box.reduce((v,w,j)=>v+(test(w).forced?1<<j:0),0);
    assert.equal(forced&mask,mask);
    masks.push(forced.toString(16));
  }
  // Independent incidence-matrix enumeration in checks/translations.py.
  assert.equal(createHash('sha256').update(masks.join(',')).digest('hex'),'ac6cae2eb2a13788163c59bed00e00a167a3c2425e82ea6a5f7ad038cb7b6a37');
  assert.deepEqual(moveCases.map(({yes,no})=>no.some(v=>forcedMoves(yes)(v).forced)),[false,true,false,true]);
  assert.deepEqual(coverage([[2,2]],2),{p:2,covered:3,total:3,separating:null});
  assert.deepEqual(coverage(moveCases[1].yes,3).separating,[1,1]);
  assert.deepEqual(unpack('-5,-5_1,5'),[[-5,-5],[1,5]]);
  for(const s of ['5,5_5,5','6,0','1,-0_1,0','[1,2]','1,2_']) assert.equal(unpack(s),null);
  console.log('Checked the decisions for all 16,384 planar input masks and every translation preset.');
}

import {arrangement, support, animalCounts, prefix, wordCounts, diceTable} from '../site/proof-examples.js';
{
  function digest(data){return createHash('sha256').update(data.join(',')).digest('hex');}
  const spins=['ENU','DWN','DES','SDE','SUW','WSU','WND','ESD','NDW','NUE','UWS','UEN','DSW','DNE','SWD','SEU','WDS','WUN','EDN','EUS','NWU','NED','USE','UNW'];
  const dice=diceTable(),dist=[];
  assert.equal(dice.orientations.size,24);
  const rolls=[[4,5,2,3,1,0],[5,4,2,3,0,1],[0,1,4,5,3,2],[0,1,5,4,2,3]];
  for(let x=-10;x<=10;x++)for(let y=-10;y<=10;y++)for(const t of spins) {
    const path=dice.route(x,y,t);
    dist.push(path?.length??-1);
    if(!path)continue;
    let dx=x,dy=y,faces=['EWNSUD',dice.orientations.get(t)];
    for(const m of path) {
      const i=Number(m>=4),d=i?(m%4)^1:m;
      faces[i]=rolls[d].map(z=>faces[i][z]).join('');
      dx-=[1,-1,0,0][m%4];dy-=[0,0,1,-1][m%4];
      assert.ok(dx||dy);
    }
    assert.equal(faces[0],faces[1]);
    assert.equal(Math.abs(dx)+Math.abs(dy),1);
  }
  assert.equal(digest(dist),'957a5f87dcdb86e729cbb98b6a0fc391623b1b72ea86ec14bfb72b22cec8438b');
  assert.equal(digest([1,...animalCounts(3,529)]),'6af084a2debe8f932bfecba758cb764b98c956ccd7c4be3ba8a122422c4b6d20');
  assert.equal(digest([1,...animalCounts(5,499)]),'af3821dc04e1865695030db1c473084c8c0afcf88a214f225dfb6d9f1920eb6d');
  assert.equal(digest(wordCounts(32)),'eaee2ef6d177643951813b15d34f718c28fe538c25f3d5ef86ba7b20bb189ac8');
  assert.equal(prefix('accb').fail,3);
  assert.equal(prefix('cba').fail,0);
  assert.equal(prefix('ab').all,false);
  for(let m=2;m<=32;m++) {
    const {path,circle}=arrangement(m);
    assert.equal(circle.best===path.best,m===3||m>=5);
    assert.equal(support(path.best).sum,m+1);
    assert.equal(support(path.best-1).sum,m);
  }
  assert.equal(support(30).sum,5);
  assert.equal(support(1000000).sum,335);
  console.log('Checked both prime formulas, all word lengths, 1,032 animal coefficients and every shortest dice route in the sample square.');
}
