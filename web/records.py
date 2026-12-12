"""Public metadata shared by the article generator and the existing research tracker."""
from pathlib import Path
root = Path(__file__).resolve().parents[1]
repo = 'https://github.com/MoistGavin/open-math-solutions'
host = 'https://math.gavinlewis.us/'
revision = 'f4c35d15569f6f9070e38af2a4f7b07151dc8ea9'

entries = [
    dict(slug='a403080', question='A403080', field='Independent verification', status='Independent Lean verification', script='board-explorer.js',
         title='How many grid matchings use the most diagonals?',
         heading='Counting matchings with the most diagonal pairs',
         summary='A 6 × 6 grid has 48 ways to pair every cell while using the most possible diagonal pairs. Explore an independent verification of the factorial formula previously proved by Vankadari and Neon, and by Ihle.',
         tracker='How many perfect matchings use the most diagonal edges? · A403080',
         tracker_summary='On a 2n × 2n grid the count is (n!)² for even n and (n−1)!(n+1)! for odd n. This independently verifies the result previously proved by Vankadari and Neon, and by Ihle.',
         intro='Choose a board and move through all its best matchings.',
         button='Explore the grid', module='SquareGrid', note='diagonal-matchings', numerical='square.py',
         author='Dawid Ryłko', credit='The original note gives the upper bound. The factorial count was conjectured from the first eleven rows.',
         original='https://dawidrylko.github.io/lattice-dimers/notes/triangular-lattice/rectangles-by-diagonal-pieces.html',
         extra='Ryłko’s original note', short='Counting grid matchings',
         simple=('Pair every square with a neighbor. How many ways can you use the most slanted pairs?',
                 ['On a 6 × 6 board you can use 12 slanted pairs. Exactly 48 arrangements get there.',
                  'The board splits into three independent groups with 2, 12 and 2 choices. Multiplying gives 48.']),
         college=('The matchings at the maximum are a Cartesian product of small rectangles of choices.',
                  ['Odd-length diagonals each require one outgoing endpoint. At equality the even-length diagonals force the odd lines into adjacent pairs.',
                   'A middle line of length 2m contributes m(m+1) choices. Reading the factors inward from the two ends gives (2⌊n/2⌋)! × (2⌈n/2⌉)!.']),
         normal=['The graph has horizontal, vertical and down-right edges. Each matching has 2n² edges, at least 2n of them horizontal or vertical.',
                 'The Lean proof starts with sets of edges in row and column coordinates, proves the maximum is attained and counts the matchings at that maximum. It includes the empty board.']),
    dict(slug='a403338', question='A403338', field='All-exponent extension', status='Lean proof · generalization', script='series-explorer.js',
         title='Why the common divisor is exactly 144',
         heading='The exact gcd of a weighted pentagonal series',
         summary='The first six nonconstant coefficients share a divisor of 1,872. At the seventh it drops to 144. Earlier work settled this example. Here we prove the exact formula for every positive even exponent.',
         tracker='What is the exact gcd for every even exponent? · A403338',
         tracker_summary='Earlier work proved the answer 144 at exponent 12 and divisibility in general. The proof here gives the exact gcd for every positive even exponent 2r. Keep just the factors 2 and 3 of 24r, with multiplicity.',
         intro='Change the exponent or add coefficients one by one.',
         button='Explore the gcd', module='PentagonalContent', note='pentagonal', numerical='pentagonal.py',
         author='Karan Sharma', credit='The sequence recorded divisibility by 144 through index 10,000. The proof uses the generating function directly.',
         original='https://doi.org/10.1017/S0017089502001076', extra='Ramanujan series background', short='Why 144 survives',
         simple=('What is the biggest number that divides every term after the first 1?',
                 ['It is 144. A run of six terms can trick you into choosing 1,872 instead. The seventh term breaks that pattern.',
                  'Try the power 78. An extra factor hangs on for 259 terms, then disappears.']),
         college=('For the quotient with weights (6k+1)²ʳ, the exact coefficient gcd is 2^(3+v₂(r)) × 3^(1+v₃(r)).',
                  ['Euler’s pentagonal product is a unit in the ring of integer power series. Subtract the constant coefficient and multiply by this unit to reduce the gcd to that of (6k+1)²ʳ − 1.',
                   'Every prime above 3 is excluded by a suitable k. Lifting the exponent gives the valuations at 2 and 3, with equality at k = −1.']),
         normal=['The proof identifies all common divisors of the positive-index coefficients. It constructs the integer series, proves uniqueness, and verifies the infinite product and two-sided sum in Lean.',
                 'Direct series division agrees with all 10,001 values in the public table, including the initial 1.']),
]
entries.sort(key=lambda item: item['slug']=='a403080')
for entry in entries:
    entry.setdefault('revision',revision)
    entry.setdefault('date','2026-12-12')
    entry['path']=entry['slug']+'.html'
    entry['url']=host+entry['path']
    entry['source']='https://oeis.org/'+entry['question']
    entry['tree']=repo+'/blob/'+entry['revision']+'/'
    entry['lean']=entry['tree']+'lean/'+entry['module']+'.lean'
    entry['audit']=entry['tree']+'checks/'+entry['module']+'.txt'
    entry['notes']=entry['tree']+'notes/'+entry['note']+'.md'
    entry['check']=entry['tree']+'checks/'+entry['numerical']
    entry['zip']=repo+'/archive/'+entry['revision']+'.zip'

def record(e):
    return dict(id=e['slug'],title=e['tracker'],date=e['date'],project='sequences',
                status=e.get('status','Complete Lean proof'),summary=e['tracker_summary'],
                links=[[e['button'],e['url']],['Proof and derivation',e['notes']],['Lean theorem',e['lean']],['Axiom check',e['audit']],
                       ['Original question',e['source']]],
                explanations=dict(
                  simple=dict(summary=e['simple'][0],detail=e['simple'][1]),
                  college=dict(summary=e['college'][0],detail=e['college'][1]),
                  normal=dict(detail=e['normal'])))
