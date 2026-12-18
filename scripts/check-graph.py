"""Reconcile route names, theorem signatures and proof dependencies."""
from pathlib import Path
import csv
import sys

root = Path(__file__).resolve().parents[1]
docs = root / 'docs' / 'PoissonPolygons'
graph = Path(sys.argv[1]) if len(sys.argv) > 1 else docs / 'ProofGraph.tsv'


def fields(s):
    return set() if s == '-' else set(s.split())


edges = {}
with graph.open() as f:
    rows = csv.reader(f, delimiter='\t')
    next(rows)
    for name, signature, value in rows:
        if name in edges:
            raise ValueError(f'duplicate graph key {name}')
        edges[name] = fields(signature), fields(value)
missing = set().union(*(s | v for s, v in edges.values())) - edges.keys()
if missing:
    raise ValueError(f'incomplete graph {missing}')


def closure(start, values=True):
    seen = set()
    todo = list(start)
    while todo:
        n = todo.pop()
        if n in seen:
            continue
        seen.add(n)
        s, v = edges[n]
        todo.extend((s | v if values else s) - seen)
    return seen


route_ids = [line.split('\t')[0] for line in (docs / 'paper_routes.tsv').read_text().splitlines()
             if line and not line.startswith('#')]
routes = list(csv.DictReader((docs / 'Routes.tsv').read_text().splitlines(), delimiter='\t'))
if [r['route'] for r in routes] != route_ids:
    raise ValueError('Route identifier or order mismatch')
for r in routes:
    if r['status'] not in ('U', 'C', 'P', 'L'):
        raise ValueError(r)
    for x in fields(r['declarations']):
        if not any(n.endswith('.' + x) for n in edges):
            raise ValueError(f'Missing {x} on route {r["route"]}')
print(f'{len(edges)} distinct project names and {len(routes)} manuscript routes checked')

body = 'PoissonPolygons.Body.'
pardon = 'PoissonPolygons.Pardon.'
ty = 'PoissonPolygons.TY.'
poisson = {pardon+'Section9', ty+'Theorem21Remark22'}
binomial = {pardon+s for s in ('Section9Full', 'Equation14', 'Moment2012', 'Equation39')}
binomial.add(ty+'Theorem21Remark22')
registered = poisson | binomial | {pardon+s for s in
    ('Equation14Sharp', 'Equation67', 'Proposition41', 'Equation52', 'StandardPosition',
     'Lemma36', 'Lemma37', 'Lemma73', 'Lemma74')} | {ty+'Wasserstein21Remark22'}
for short in ('unit_berry_esseen', 'uniform_berry_esseen', 'uniform_berry_esseen_realization',
              'remark4_1_poisson', 'corollary1_2', 'binomial_realization', 'binomial_sample'):
    n = body + short
    expected = binomial if short.startswith(('binomial', 'corollary')) else poisson
    sig, proof = edges[n]
    # Expand the definitions occurring anywhere in the signature.
    found = closure(sig) & registered
    reached = closure(proof)
    if found != expected or not expected <= reached or body+'section9' in reached:
        raise ValueError(f'{n} has signature interfaces {found}, absent from proof {expected-reached}')
    print(f'{short} signature and proof agree on {sorted(found)}')
