"""Public metadata shared by the article generator and the existing research tracker."""
from pathlib import Path
root = Path(__file__).resolve().parents[1]
repo = 'https://github.com/MoistGavin/open-math-solutions'
host = 'https://math.gavinlewis.us/'
revision = 'f4c35d15569f6f9070e38af2a4f7b07151dc8ea9'

entries = [
    dict(slug='a403092', question='A403092', revision='a3da9c229e98fbc617ff5f68e3844c458ddff85d',
         field='Integer sequences', script='hiccup-explorer.js',
         title='How long can the sequence go without a hiccup?',
         heading='Two growth laws for a hiccup sequence',
         summary='A rule that looks back at earlier terms decides whether to skip a number. We prove how often it skips and how long a run can last. Jump to any term up to 10⁶⁰ without generating its predecessors.',
         tracker='How long can a hiccup sequence run without skipping? · A403092',
         tracker_summary='For Cloitre’s sequence, the excess a(n) − n grows like ∛(9/4) n^(2/3) and the longest run of unit gaps like ∛12 n^(1/3). Lean also verifies exact direct lookup of both quantities at every index.',
         button='Find a term', module='HiccupGrowth', note='hiccup', numerical='hiccup.py',
         author='Benoît Cloitre', credit='The entry reports both growth exponents from experiments through ten million gaps.',
         original='https://arxiv.org/pdf/2612.07657#page=29', extra='Example 20 of the original paper', short='Hiccup growth',
         more=[('Direct lookup and derivation','notes/hiccup_fast.md'),('Lean term calculation','lean/HiccupLookup.lean'),
               ('Lean run calculation','lean/HiccupLongest.lean'),('Python calculator','checks/hiccup_fast.py')],
         simple=('How many times can the sequence take a step of one before it skips a number?',
                 ['Start at 3. Every step adds one or two. A step of two leaves a missing number.',
                  'In the first ten million steps, the longest uninterrupted run of ones lasts 488 steps. The pattern of missing numbers predicts the record for any number of steps.']),
         college=('The omitted integers have an exact spacing rule with two integer parameters.',
                  ['Ordinary transitions shorten the initial spacing by one. When it reaches five it merges with the next spacing.',
                   'For the controlling parameter d, the index is asymptotic to d³/12, the excess to d²/4 and the longest run to d. Taking ratios gives the two leading constants.']),
         normal=['Lean builds the sequence from the original membership tests and proves both limits. A separate executable proof gives exact values at every index.',
                 'Cloitre, Fokkink, Joshi and Rust announced unbounded runs. The precise growth laws and the calculation are the results presented here.']),
    dict(slug='a403329', question='A403329', revision='43f1365cbebaca7802b6a04f3f44e92bcebff454',
         field='Matrix theory', script='permanent-explorer.js',
         title='Why the next permanent is always three larger',
         heading='The smallest permanent and the gap of three',
         summary='In a 5 × 5 matrix, one arrangement gives 280. No arrangement gives 281 or 282. We prove the minimum in every size and explain why the same gap of three persists from order 3 onward.',
         tracker='Which arrangement minimizes the permanent? · A403329',
         tracker_summary='The minimum satisfies m(n) = 4m(n−1) − 2m(n−2) from order 4. From order 3 there is one minimizing assignment, and the next distinct value is exactly three larger.',
         button='Swap the labels', module='HessenbergMinimum', note='minimum-permanent', numerical='minimum.py',
         author='Stefano Spezia', credit='Fatih Sik proposed the recurrence for the minimum. The note credits the earlier computations and work on the maximum.',
         original='https://oeis.org/history?seq=A403329', extra='Proposed recurrence and history', short='The gap of three',
         more=[('Uniqueness and second value','lean/HessenbergSecond.lean'),('Second value audit','checks/HessenbergSecond.txt')],
         simple=('What is the smallest sum of products you can make by moving numbers between the diagonals?',
                 ['Use 1 just below the diagonal. Write 2, 3, 4 and so on across the top.',
                  'Starting at size 3, switching just the last two numbers makes the total rise by three. No switch or rearrangement can raise it by only one or two.']),
         college=('Expand the permanent into a convolution with weights b^(i−1) aᵢ, where b is the subdiagonal.',
                  ['Monotonicity reduces the choice of b to 1 or 2. An exact comparison and the rearrangement inequality sort the remaining row.',
                   'The first candidate wins from order 3. Strict separation of its multipliers gives a gap of at least 3, realized by swapping the last two entries.']),
         normal=['The labels 1 through n+1 occupy the subdiagonal and first row of an upper Hessenberg–Toeplitz matrix. Lean starts at the definition of the permanent and checks all orders, including 0 and 1.',
                 'Independent enumeration covers all 46,233 assignments through order 7. Earlier computations reach order 21.']),
    dict(slug='diamond', question='A403005', related=['A403066','A403291'], revision='a3da9c229e98fbc617ff5f68e3844c458ddff85d',
         field='Graph theory', script='diamond-explorer.js',
         title='How many atoms are exactly n bonds away?',
         heading='Counting neighbors in stacked diamond',
         summary='At distance three, two sites in the same crystal see 24 and 25 atoms. One formula explains the difference and proves three empirical predictions for layered diamond, including the full generating functions.',
         tracker='How many atoms are exactly n bonds away? · A403005, A403066, A403291',
         tracker_summary='A direct graph-distance count works for every stacking, even one that never repeats. It proves two recurrences and a generating function for all the specified sites in the 4H and 6H networks.',
         button='Explore the layers', module='DiamondResults', note='diamond', numerical='diamond.py',
         author='James Baker', credit='The three entries give the conjectured formulas and graph-search programs. The earlier Barlow formula accounts for the even distances.',
         original='https://neilsloane.com/doc/Me220.pdf#page=20', extra='Conway and Sloane, §4', short='Diamond layers',
         more=[('General counting theorem','lean/DiamondCoordination.lean'),('Formal generating functions','lean/DiamondSeries.lean')],
         simple=('Start at one atom. How many different atoms do you reach for the first time in exactly three moves?',
                 ['Each atom has four neighbors. At the third move, several routes can reach the same atom.',
                  'The order of the layers decides which routes meet. In a six-layer repeat, one starting site sees 24 atoms at distance three and another sees 25.']),
         college=('In each direction count the two kinds of layer transitions in a prefix and multiply their counts.',
                  ['The correction to the quadratic count is the sum of these products. At odd distances, count one extra transition on the side of the oblique bonds.',
                   'In a balanced repeat of length 2b the result satisfies a(n+4b) − a(n) = 21b(n+2b) for n ≥ 1. Second differences give the recurrences.']),
         normal=['The proof checks which bonds occur on the occupied triangular layers, counts reachable points in each slice and removes every point accessible by a shorter walk.',
                 'The final statements cover both orientations and every atom of each named type. Independent breadth-first searches match all 154 published terms.']),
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
    entry.setdefault('related',[])
    entry.setdefault('more',[])
    entry.setdefault('status','Complete Lean proof')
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
                       ['Original question',e['source']]]+[[k,'https://oeis.org/'+k] for k in e['related']],
                explanations=dict(
                  simple=dict(summary=e['simple'][0],detail=e['simple'][1]),
                  college=dict(summary=e['college'][0],detail=e['college'][1]),
                  normal=dict(detail=e['normal'])))
