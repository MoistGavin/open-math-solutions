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
