"""Build portable HTML with no third-party scripts or network dependencies."""
import hashlib
from datetime import date
from html import escape
from records import entries, root, repo, host

www=root/'site'
here=root/'web'
def src(name):
    return name+'?v='+hashlib.sha256((www/name).read_bytes()).hexdigest()[:16]
def page(path, title, text, body, script=''):
    js = f'<script type="module" src="{src(script)}"></script>' if script else ''
    current = ' aria-current="page"' if path=='solutions.html' else ''
    content = f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<meta name="color-scheme" content="light">
<meta name="description" content="{escape(text)}">
<title>{escape(title)} · Gavin Lewis</title>
<link rel="canonical" href="{host}{path}">
<link rel="stylesheet" href="{src('solutions.css')}">
{js}
</head>
<body>
<a class="skip" href="#main">Skip to content</a>
<header><div class="wrap top">
<a class="brand" href="/"><span aria-hidden="true">∴</span>Gavin Lewis</a>
<nav aria-label="Main navigation"><a href="/#findings">Research tracker</a><a href="solutions.html"{current}>Interactive proofs</a><a href="{repo}">GitHub ↗</a></nav>
</div></header>
<main id="main" class="wrap">
{body}
</main>
<footer><div class="wrap split"><a class="brand" href="/">Gavin Lewis · Math research</a><a href="{repo}/issues">Corrections and earlier references ↗</a></div></footer>
</body>
</html>"""
    (www/path).write_bytes(('\n'.join(s.rstrip() for s in content.splitlines())+'\n').encode())

def resources(e):
    other = ''.join(f'<a href="{o["path"]}">{o["short"]} →</a>' for o in entries if o!=e)
    return f"""<aside class="resources" id="files" aria-label="Sources and checks">
<h2>Proof files</h2>
<a href="{e['lean']}">Final Lean theorem ↗</a>
<a href="{e['audit']}">Axioms and statement ↗</a>
<a href="{e['zip']}">Download proof project (.zip)</a>
<a href="{e['notes']}">Mathematical note ↗</a>
<a href="{e['check']}">Independent Python check ↗</a>
{''.join('<a href="'+e['tree']+path+'">'+label+' ↗</a>' for label,path in e['more'])}
<p>Lean 4.33.1 · Mathlib 4.33.1. The project includes its dependencies’ revisions. Run <code>lake exe cache get</code> and then <code>./verify.sh</code> from its root.</p>
<span class="other">Original question{'s' if len(e['references'])>1 else ''}</span>
{question_links(e)}
<a href="{e['original']}">{e['extra']} ↗</a>
<p>{e['attribution']} {e['credit']}</p>
<p>Developed with OpenAI Codex. The kernel checks the stated theorem. Historical priority and peer review are separate questions.</p>
<span class="other">More proofs</span>{other}
</aside>"""

def build(e):
    name=e['slug']
    intro=f"""<div class="intro">
<div class="byline">{question_links(e)}<span>{e['field']}</span><time datetime="{e['date']}">{date.fromisoformat(e['date']).strftime('%d %B %Y')}</time><span class="verified">Lean checked</span></div>
<h1>{e['title']}</h1>
<p class="dek">{e['summary']}</p>
<div class="actions"><a class="action" href="#explore">{e['button']} ↓</a><a href="#proof">Read the proof</a><a href="#files">Source files</a></div>
</div>
<noscript><p>Turn on JavaScript to use the interactive example. <a href="#proof">The proof is available below.</a></p><style>#explore,.far-box{{display:none}}</style></noscript>
"""
    part=(here/(name+'.html')).read_text()
    sizes=''.join(f'<option value="{n}">{2*n} × {2*n}</option>' for n in range(1,11))
    part=part.replace('@SIZES@',sizes).replace('@RESOURCES@',resources(e))
    page(e['path'],e['title'],e['summary'],intro+part,e['script'])

def grid_plate():
    # One 6 x 6 matching. The local choices are (0,0), (1,3), (0,0).
    holes=set()
    result=[]
    def cell(k,x):
        return (x+max(0,k-6), x+max(0,6-k))
    def pair(p,q,color):
        holes.update((p,q))
        a,b=p
        c,d=q
        result.append(f'<path d="M{a} {b}L{c} {d}" stroke="{color}" stroke-width=".15" stroke-linecap="round"/>')
        for x,y in (p,q):
            result.append(f'<circle cx="{x}" cy="{y}" r=".145" fill="{color}"/>')
    for k,u,v in [(2,1,0),(6,2,5),(10,1,0)]:
        color='#b44609' if k==6 else '#154ba3'
        pair(cell(k-1,u-u%2 if k<=6 else u+u%2),cell(k,u),color)
        pair(cell(k,v),cell(k+1,v+v%2 if k<6 else v-v%2),color)
    for k in range(1,12):
        for x in range(min(k,12-k)):
            p=cell(k,x)
            if p not in holes:
                pair(p,cell(k,x+1),'#627b9f')
    assert holes=={(x,y) for x in range(6) for y in range(6)}
    return '<div class="plate" aria-hidden="true"><svg viewBox="-.45 -.45 5.9 5.9">'+''.join(result)+'</svg></div>'

def matrix_plate():
    values = [2,3,5,4, 1,2,3,5, 0,1,2,3, 0,0,1,2]
    classes = {0:'zero', 1:'sub', 4:'changed', 5:'changed'}
    body = ''.join(f'<span class="{classes.get(v,"")}">{v}</span>' for v in values)
    return '<div class="plate" aria-hidden="true"><div class="grid-numbers">'+body+'</div></div>'

def holes_plate():
    rows = [[12,5,4,3],[11,10,4,3],[10,11,5,4,3],[9,12,10,4,3],[8,13,11,5,4,3]]
    shapes=[]
    for i,gaps in enumerate(rows):
        y=25+40*i
        holes={sum(gaps[:j]) for j in range(1+len(gaps))}
        w=300/sum(gaps)
        shapes.append(f'<line x1="0" y1="{y}" x2="300" y2="{y}"/>')
        for j in range(sum(gaps)+1):
            r,c=(8,'missing') if j in holes else (2.6,'')
            shapes.append(f'<circle cx="{j*w:.2f}" cy="{y}" r="{r}" class="{c}"/>')
    return '<div class="plate holes" aria-hidden="true"><svg viewBox="-10 0 320 210">'+''.join(shapes)+'</svg></div>'

def crystal_plate():
    # An orthographic projection of two shells about the 6H hexagonal site.
    import math
    def project(p):
        x,y,z=p
        return (x*.92-y*.392, (x*.392+y*.92)*.39-z*.92)
    root=(0,0,0)
    dots=[(root,'#b44708',.16)]
    lines=[]
    def join(p,q,color,r):
        x,y=project(p)
        u,v=project(q)
        lines.append(f'<path d="M{x:.3f} {y:.3f}L{u:.3f} {v:.3f}" stroke="#6e8ca8" stroke-width=".053"/>')
        dots.append((q,color,r))
    upper=(0,0,1)
    join(root,upper,'#97adc5',.14)
    base=[(math.sqrt(8)/3*math.cos(i*math.pi/3),math.sqrt(8)/3*math.sin(i*math.pi/3)) for i in (0,2,4)]
    for x,y in base:
        join(upper,(x,y,4/3),'#154ba3',.122)
        below=(x,y,-1/3)
        join(root,below,'#97adc5',.14)
        join(below,(x,y,-4/3),'#154ba3',.122)
        for u,v in base:
            if (u,v)!=(x,y):
                join(below,(x-u,y-v,0),'#154ba3',.122)
    for p,c,r in dots:
        x,y=project(p)
        lines.append(f'<circle cx="{x:.3f}" cy="{y:.3f}" r="{r}" fill="{c}" stroke="white" stroke-width=".016"/>')
    return '<div class="plate crystal" aria-hidden="true"><svg viewBox="-1.95 -1.95 3.9 3.9">'+''.join(lines)+'</svg></div>'

def binomial_plate():
    out=[]
    # The four contributions to A(3) at weight one.
    for i,val in enumerate([1,24,50,20]):
        h=val*2.5
        x=10+54*i
        color='#b24609' if i==2 else '#19549d'
        out.append(f'<rect x="{x}" y="{166-h}" width="40" height="{h}" rx="3" fill="{color}"/>')
        out.append(f'<text x="{x+20}" y="{155-h}" fill="{color}" text-anchor="middle" font-size="19">{val}</text>')
    return '<div class="plate" aria-hidden="true"><svg viewBox="0 0 222 190">'+''.join(out)+'</svg></div>'

def spiral_plate():
    from math import gcd,sqrt
    # View from P(40) looking back at P(0) through the first three rings.
    points=[(0,0)]
    for r in range(1,5):
        for i in range(6):
            for t in range(1,r+1):
                points.append([(r,t-r),(r-t,t),(-t,r),(-r,r-t),(t-r,-t),(t,-r)][i])
    points=points[:41]
    xy=[(24*(x+y/2),-12*sqrt(3)*y) for x,y in points]
    path=' '.join(f'{x:.1f},{y:.1f}' for x,y in xy)
    out=[f'<polyline points="{path}" stroke="#aac3df" fill="none" stroke-width="1.6"/>',
         '<path d="M 96,0 H0" stroke="#b44415" stroke-dasharray="6 4" stroke-width="2"/>']
    for (x,y),(u,v) in zip(points,xy):
        visible=gcd(4-x,y)==1
        fill,stroke=('#1453a0','white') if visible else ('white','#718499')
        if x==3 and y==0:
            out.append('<circle cx="72" cy="0" r="9.2" fill="#fbba38"/>')
        if (x,y)==(4,0):
            out.append('<circle cx="96" cy="0" r="8.4" fill="#b44415"/>')
            continue
        out.append(f'<circle cx="{u:.1f}" cy="{v:.1f}" r="5" fill="{fill}" stroke="{stroke}" stroke-width="1.5"/>')
    return '<div class="plate" aria-hidden="true"><svg viewBox="-92 -82 206 164">'+''.join(out)+'</svg></div>'

def puzzle_plate(kind):
    from math import sin,cos,pi
    out=[]
    def dot(x,y,r,c):
        out.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{c}"/>')
    def line(x,y,X,Y,c='#9cb4d2',w=2):
        out.append(f'<line x1="{x:.2f}" y1="{y:.2f}" x2="{X:.2f}" y2="{Y:.2f}" stroke="{c}" stroke-width="{w}"/>')
    def label(x,y,t,c):
        out.append(f'<text text-anchor="middle" x="{x:.2f}" y="{y:.2f}" font-size="20" fill="{c}">{t}</text>')
    blue,green,red='#154ba3','#007354','#b6450f'
    if kind=='primes':
        corners=[(110+74*sin(i*2*pi/5),96-74*cos(i*2*pi/5)) for i in range(5)]
        for i,p in enumerate(corners):
            line(*p,*corners[(i+1)%5],red if i==3 else '#91add3',5)
        for (x,y),n in zip(corners,[2,11,3,7,5]):
            dot(x,y,18,blue)
            label(x,y+7,n,'white')
    elif kind=='translations':
        line(10,96,210,96)
        line(110,5,110,187)
        for i in range(-4,5):
            for j in range(-4,5):
                x,y=110+21*i,96-21*j
                if (i,j) in [(1,0),(0,1),(1,1)]:
                    out.append(f'<rect x="{x-6}" y="{y-6}" width="12" height="12" rx="2" fill="{green}"/>')
                elif (i,j)==(2,0):
                    line(x-6,y-6,x+6,y+6,red,4)
                    line(x+6,y-6,x-6,y+6,red,4)
                elif (i==0 or j==0 or i==j) and max(abs(i),abs(j)) in (1,2,4):
                    dot(x,y,5,blue)
                else:
                    dot(x,y,2,'#90a6c3')
    elif kind=='dice':
        for x,y,pips in [(18,34,[(-1,-1),(0,0),(1,1)]),(118,77,[(-1,-1),(-1,1),(1,-1),(1,1)])]:
            out.append(f'<rect x="{x}" y="{y}" width="84" height="84" rx="14" stroke="{blue}" fill="white" stroke-width="3"/>')
            for u,v in pips:
                dot(x+42+21*u,y+42+21*v,7,blue)
    elif kind=='animals':
        line(174,6,174,186,red,3)
        rows=[[0],[1,3],[0,4],[1,3,7],[2,6,8]]
        for h,row in enumerate(rows):
            for r in row:
                x,y=174-r*17,172-38*h
                if h:
                    for parent in rows[h-1]:
                        if abs(r-parent)<=3:
                            line(x,y,174-parent*17,y+38)
        for h,row in enumerate(rows):
            for r in row:
                dot(174-r*17,172-38*h,8,green if not h else blue)
    else:
        for i,row in enumerate(['c','cb','cba','cbaa','cbaab','cbaabc']):
            for j,k in enumerate(row):
                x,y=110+(j-(len(row)-1)/2)*31,21+30*i
                dot(x,y,13,{'a':blue,'b':red,'c':green}[k])
                label(x,y+5,k,'white')
    return '<div class="plate" aria-hidden="true"><svg viewBox="0 0 220 192">'+''.join(out)+'</svg></div>'

def question_links(e):
    return ''.join(f'<a href="{escape(url)}">{escape(label)} ↗</a>' for label,url in e['references'])

def index():
    plates={'binomial':binomial_plate(),'a401675':spiral_plate(),'a403080':grid_plate(), 'a403329':matrix_plate(), 'a403092':holes_plate(), 'diamond':crystal_plate(),
      'a403338':'<div class="plate dark" aria-hidden="true"><div><span>1,872 &nbsp;÷&nbsp; 13</span><strong>144</strong><span>2⁴ × 3²</span></div></div>'}
    plates.update({k:puzzle_plate(k) for k in ['primes','translations','animals','dice','ternary']})
    title='Interactive proofs'
    desc='Explore a mathematical question, try your own examples and follow the proof. Each article links the original problem, the complete Lean source and a separate computational check.'
    body=f"""<div class="intro">
<div class="byline"><span>Gavin Lewis · Math research</span><span class="verified">{len(entries)} articles · {sum(len(e['references']) for e in entries)} source entries</span></div>
<h1>{title}</h1>
<p class="dek">{desc}</p></div>
<div class="archive">"""
    for e in entries:
        body+=f"""
<article class="entry">
<section>
<div class="type">{question_links(e)}<span>{e['field']}</span></div>
<h2>{e['heading']}</h2>
<p>{e['summary']}</p>
<div class="actions"><a class="action" href="{e['path']}">{e['button']} →</a><a href="{e['path']}#proof">Proof</a><a href="{e['lean']}">Lean source ↗</a></div>
</section>
{plates.get(e['slug'],'')}
</article>"""
    body+=f"""
<div class="reader">
<h2>Supplementary proofs</h2>
<p><a href="{repo}/tree/81360f5a3fa7f170b7503078c6be916e377a27f7/supplements/A403164Companion">Fixed points and 3-cycles ↗</a> · For the permutations in <a href="https://oeis.org/A403164">A403164</a>, the probability of no fixed points tends to 13/41 at even sizes and 3/10 at odd sizes. The joint distribution builds on the same counting problem as <a href="https://github.com/BBBOYRE/oeis-lean-proofs/tree/7ee52867d635dba5fd353c647720a2553eb3d89f">BBBOYRE’s earlier total count and 3-cycle analysis</a>.</p>
<p><a href="{repo}/tree/81360f5a3fa7f170b7503078c6be916e377a27f7/supplements/NecklaceMirrors">Mirrors of binary necklaces ↗</a> · Fix the number of beads of each color and the number of color changes. How many primitive necklaces have a mirror axis through beads, and how many have one through gaps? This is a separate counting study.</p>
<p class="fine">Both supplements have complete Lean projects and independent numerical checks. Each has its own verification instructions. We make no priority claim for these studies.</p>
<h2>How to check a result</h2>
<p>Each article links the original question, a pinned copy of the Lean source and a separate numerical check. The <a href="{repo}">public repository</a> includes instructions to replay every proof in Lean’s kernel.</p>
<p class="fine">These proofs were developed with OpenAI Codex. Searches for existing solutions and pending submissions are documented in the notes. We welcome earlier references and corrections.</p>
</div></div>"""
    page('solutions.html',title,desc,body)
if __name__=='__main__':
    for entry in entries:
        build(entry)
    index()
