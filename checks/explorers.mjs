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
