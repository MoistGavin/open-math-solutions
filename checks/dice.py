"""Check 24 orientations and all 5,280 compatible cells by reverse BFS.

Run python3 checks/dice.py. No Lean execution or third-party packages needed.
"""
from collections import deque
from pathlib import Path
from hashlib import sha256
import re

# Face labels are east, west, north, south, top, bottom in that order.
back = [(4,5,2,3,1,0), (5,4,2,3,0,1), (0,1,4,5,3,2), (0,1,5,4,2,3)]
steps = [(1,0), (-1,0), (0,1), (0,-1)]
unit = tuple(range(6))


def compose(a,b):
    return tuple(a[i] for i in b)


def rotate(r,m):
    # First moves forward or second moves backwards in this direction.
    old = back[(m%4)^1]
    return compose(old,r) if m<4 else compose(r,old)


def compute():
    spins={unit}
    for _ in range(8):
        spins.update({rotate(s,m) for s in spins for m in range(4)})
    assert len(spins)==24
    queue=deque((x,y,unit) for x,y in steps)
    dist={s:0 for s in queue}
    # Outward BFS is valid since the opposite roll reverses any legal roll.
    # No coordinate walls. All candidates at each shorter depth are visited.
    while queue:
        x,y,r=key=queue.popleft()
        if dist[key] >= 25:
            continue
        for m in range(8):
            dx,dy=steps[m%4]
            a,b=x-dx,y-dy
            if (a,b)==(0,0):
                continue
            nxt=a,b,rotate(r,m)
            if nxt not in dist:
                dist[nxt]=dist[key]+1
                queue.append(nxt)
    return spins,dist


def main():
    file=Path(__file__).resolve().parents[1]/'lean'/'MSE5158194.lean'
    lean=file.read_text()
    block=lean.split('def act (r : Spin)',1)[1].split('def updateCode',1)[0]
    order=[tuple(map(int,row.split())) for row in re.findall(r'=> faces ([0-5 ]+)',block)]
    spins,dist=compute()
    assert len(order)==24 and set(order)==spins
    cells=[]
    for k in range(21):
        section=lean.split(f'def rowMask{k} (y',1)[1].split('\ndef ',1)[0]
        row=[int(z) for z in re.findall(r'=> (\d+)',section)]
        assert len(row)==21
        cells.append(row)
    verified=0
    outcomes=[]
    for x in range(-10,11):
        for y in range(-10,11):
            for j,r in enumerate(order):
                n=dist.get((x,y,r),-1)
                outcomes.append(n)
                d=abs(x)+abs(y)
                if d==0 or (d+(j>=12))%2==0:
                    assert n==-1
                else:
                    k=(cells[x+10][y+10]>>(2*j)) & 3
                    assert n==d-1+2*k,(x,y,j,n,k)
                    verified+=1
    assert verified==5280
    print(f'Checked {verified} reachable cells against unrestricted shortest paths.')
    print('Distance table',sha256(','.join(map(str,outcomes)).encode()).hexdigest())
    text=(file.parents[1]/'notes'/'dice.md').read_text()
    total=0
    for triple,rolls in re.findall(r'\b([EWNSUD]{3}) \| (Already aligned|[EWNS]+) \|',text):
        labels=unit
        x,y=0,0
        for code in ('' if rolls=='Already aligned' else rolls):
            turn='EWNS'.index(code)
            labels=compose(labels,back[turn])
            dx,dy=steps[turn]
            x+=dx
            y+=dy
            assert (x,y)!=(1,0)
        assert abs(x-1)+abs(y)==1
        assert ''.join('EWNSUD'[labels[i]] for i in (0,2,4))==triple,(triple,rolls)
        total+=1
    assert total==12
    print('Checked all twelve routes in the hand solution.')


if __name__=='__main__':
    main()
