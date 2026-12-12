// Coordinates of an assignment are [subdiagonal, first row ...].
// Compute directly from row and column choices, independently of the formula.
export function matrix(order) {
  return Array.from({length:order.length-1},(_,i) =>
    order.slice(1).map((_,j)=>order[j+1-i]??0));
}
export function permanent(rows) {
  const end=1<<rows.length;
  let dp=Array(end).fill(0n);
  dp[0]=1n;
  for (const row of rows) {
    const next=Array(end).fill(0n);
    for (let mask=0;mask<end;mask++) if (dp[mask]) {
      for (let j=0;j<row.length;j++) {
        if (row[j] && !(mask&(1<<j))) next[mask|(1<<j)]+=dp[mask]*BigInt(row[j]);
      }
    }
    dp=next;
  }
  return dp[end-1];
}
export function minimum(n) {
  const a=[1n,1n,7n,24n];
  for (let j=4;j<=n;j++) a.push(4n*a[j-1]-2n*a[j-2]);
  return a[n];
}
export function preset(n,second=false) {
  const order=Array.from({length:n+1},(_,i)=>i+1);
  if(n===1 || second) [order[n-1],order[n]]=[order[n],order[n-1]];
  return order;
}
export function parseOrder(str) {
  const a=(str??'').split(',').map(Number);
  return a.length>=3 && a.length<=10 &&
    a.every(x=>Number.isInteger(x) && x>=1 && x<=a.length) && new Set(a).size===a.length
    ? a : preset(5,true);
}
function interactive() {
  const el=id=>document.getElementById(id);
  const format=x=>x.toLocaleString('en-US');
  const size=el('order'), board=el('matrix'), chips=el('labels');
  let order=parseOrder(new URLSearchParams(location.search).get('labels'));
  let n=order.length-1, picked=-1;
  function highlight() {
    [...chips.children].forEach((b,i)=>b.setAttribute('aria-pressed',String(i===picked)));
    for (const cell of board.querySelectorAll('td'))
      cell.classList.toggle('picked',picked>=0&&Number(cell.dataset.i)===picked);
    el('instruction').textContent=picked<0?'Select two labels to swap their diagonals.':
      'Selected '+order[picked]+'. Choose another label, or select it again to cancel.';
  }
  function update() {
    picked=-1;
    size.value=n;
    const rows=matrix(order), value=permanent(rows), low=minimum(n), next=low+BigInt(n===2?4:3);
    board.replaceChildren();
    board.style.setProperty('--n',n);
    rows.forEach((row,i)=>{
      const tr=board.insertRow();
      row.forEach((x,j)=>{
        const cell=tr.insertCell(), k=j+1-i;
        cell.textContent=x;
        cell.dataset.i=k;
        if(k===0)cell.className='sub';
        else if(k<0)cell.className='zero';
        else if(x!==k+1)cell.className='changed';
      });
    });
    if(chips.children.length!==order.length) {
      chips.replaceChildren();
      order.forEach((_,i)=>{
        const button=document.createElement('button');
        button.type='button';
        button.addEventListener('click',()=>{
          if(picked<0 || picked===i) {
            picked=picked===i?-1:i;
            highlight();
          } else {
            [order[i],order[picked]]=[order[picked],order[i]];
            update();
          }
        });
        chips.append(button);
      });
    }
    [...chips.children].forEach((b,i)=>{
      b.textContent=order[i];
      b.setAttribute('aria-label',(i===0?'Subdiagonal':'First row, column '+i)+', label '+order[i]);
    });
    highlight();
    el('permanent').textContent=format(value);
    el('minimum').textContent=format(low);
    el('next').textContent=format(next);
    el('difference').textContent=value===low?(n===2?'One of four minimizers':'The unique minimizer'):
      value===next?'Second distinct value · +'+format(next-low):'Above the minimum by '+format(value-low);
    el('explain').textContent=n===2?'Order 2 is exceptional. Four assignments give 7 and two give 11.':
      'At order '+n+', no assignment gives '+format(low+1n)+' or '+format(low+2n)+'. Swapping the last two labels of the increasing row gives '+format(next)+'.';
    el('share').href='?labels='+order.join(',')+'#explore';
  }
  size.addEventListener('change',()=>{n=Number(size.value);order=preset(n,true);update();});
  el('best').addEventListener('click',()=>{order=preset(n);update();});
  el('second').addEventListener('click',()=>{order=preset(n,true);update();});
  el('mix').addEventListener('click',()=>{
    const old=order.join(',');
    for(let i=n;i>0;i--) {
      const j=Math.floor(Math.random()*(i+1));
      [order[i],order[j]]=[order[j],order[i]];
    }
    if(order.join(',')===old)[order[0],order[1]]=[order[1],order[0]];
    update();
  });
  update();
}
if(typeof document!=='undefined')interactive();
