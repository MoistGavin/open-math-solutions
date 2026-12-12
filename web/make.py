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
<nav aria-label="Main navigation"><a href="/#findings">Research tracker</a><a href="solutions.html"{current}>Sequence proofs</a><a href="{repo}">GitHub ↗</a></nav>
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
<p>Lean 4.33.1 · Mathlib 4.33.1. The project includes its dependencies’ revisions. Run <code>lake exe cache get</code> and then <code>./verify.sh</code> from its root.</p>
<span class="other">Original question</span>
<a href="{e['source']}">OEIS {e['question']} ↗</a>
<a href="{e['original']}">{e['extra']} ↗</a>
<p>{e['author']} submitted the sequence. {e['credit']}</p>
<p>Developed with OpenAI Codex. The kernel checks the stated theorem. Historical priority and peer review are separate questions.</p>
<span class="other">More proofs</span>{other}
</aside>"""

def build(e):
    name=e['slug']
    intro=f"""<div class="intro">
<div class="byline"><a href="{e['source']}">OEIS {e['question']} ↗</a><span>{e['field']}</span><time datetime="{e['date']}">{date.fromisoformat(e['date']).strftime('%d %B %Y')}</time><span class="verified">Lean checked</span></div>
<h1>{e['title']}</h1>
<p class="dek">{e['summary']}</p>
<div class="actions"><a class="action" href="#explore">{e['button']} ↓</a><a href="#proof">Read the proof</a><a href="#files">Source files</a></div>
</div>
<noscript><p>Turn on JavaScript to use the interactive example. <a href="#proof">The proof is available below.</a></p><style>#explore{{display:none}}</style></noscript>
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

def index():
    plates={'a403080':grid_plate(),
      'a403338':'<div class="plate dark" aria-hidden="true"><div><span>1,872 &nbsp;÷&nbsp; 13</span><strong>144</strong><span>2⁴ × 3²</span></div></div>'}
    title='Sequence proofs'
    desc='Solutions, generalizations and independent verifications for questions in the On-Line Encyclopedia of Integer Sequences. Explore the examples, follow each argument and run the checks yourself.'
    body=f"""<div class="intro">
<div class="byline"><span>Gavin Lewis · Math research</span><span class="verified">{len(entries)} complete proofs</span></div>
<h1>{title}</h1>
<p class="dek">{desc}</p></div>
<div class="archive">"""
    for e in entries:
        body+=f"""
<article class="entry">
<section>
<div class="type"><a href="{e['source']}">OEIS {e['question']} ↗</a><span>{e['field']}</span></div>
<h2>{e['heading']}</h2>
<p>{e['summary']}</p>
<div class="actions"><a class="action" href="{e['path']}">{e['button']} →</a><a href="{e['path']}#proof">Proof</a><a href="{e['lean']}">Lean source ↗</a></div>
</section>
{plates.get(e['slug'],'')}
</article>"""
    body+=f"""
<div class="reader">
<h2>How to check a result</h2>
<p>Each article links the original question, a pinned copy of the Lean source and a separate numerical check. The <a href="{repo}">public repository</a> includes instructions to replay every proof in Lean’s kernel.</p>
<p class="fine">These proofs were developed with OpenAI Codex. Searches for existing solutions and pending submissions are documented in the notes. We welcome earlier references and corrections.</p>
</div></div>"""
    page('solutions.html',title,desc,body)
if __name__=='__main__':
    for entry in entries:
        build(entry)
    index()
