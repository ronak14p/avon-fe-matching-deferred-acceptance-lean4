"""Independent finite checks. Python 3.10+ standard library, no sampling."""
from itertools import permutations, product
from pathlib import Path
from functools import lru_cache
from collections import Counter

ROOT = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("assertions must be enabled")


def lists(n, complete=False):
    return tuple(p for k in range(n if complete else 0, n+1)
                 for p in permutations(range(n), k))


@lru_cache(None)
def ranks(p, n):
    return tuple(len(p)-p.index(i) if i in p else 0 for i in range(n)) + (0,)


def scores(p, n):
    return tuple(ranks(a, n) for a in p)


@lru_cache(None)
def layouts(n, quotas):
    return tuple(x for x in product(range(-1, len(quotas)), repeat=n)
                 if all(x.count(s) <= q for s, q in enumerate(quotas)))


def outcomes(a, b, quota):
    for x in layouts(len(a), quota):
        if any(s != -1 and not (a[i][s] and b[s][i]) for i, s in enumerate(x)):
            continue
        u = tuple(row[s] for row, s in zip(a, x))
        v = tuple(tuple(sorted((row[i] for i, t in enumerate(x) if t == s),
                               reverse=True)) + (0,)*(quota[s]-x.count(s))
                  for s, row in enumerate(b))
        blocks = {(i, s) for i in range(len(a)) for s in range(len(b))
                  if a[i][s] > u[i] and quota[s] and b[s][i] > v[s][-1]}
        yield x, u, v, blocks


def da(p, b, quota):
    # Ordinary proposal queue, including offers immediately rejected.
    queue = list(range(len(p)))
    pending = [list(reversed(row)) for row in p]
    held = [[] for _ in b]
    while queue:
        i = queue.pop()
        if not pending[i]:
            continue
        s = pending[i].pop()
        if not b[s][i]:
            queue.append(i)
            continue
        held[s].append(i)
        if len(held[s]) > quota[s]:
            j = min(held[s], key=b[s].__getitem__)
            held[s].remove(j)
            queue.append(j)
    return tuple(next((s for s, row in enumerate(held) if i in row), -1)
                 for i in range(len(p)))


def check(n, quota, complete):
    h = len(quota)
    ps, rs = lists(h, complete), lists(n, complete)
    hist, trials, ws, lies, coal = Counter(), 0, 0, 0, 0
    for r in product(rs, repeat=h):
        b = scores(r, n)
        stable, actual = {}, {}
        for p in product(ps, repeat=n):
            a = scores(p, h)
            table = list(outcomes(a, b, quota))
            trials += len(table)
            st = [(x, u, v) for x, u, v, blocks in table if not blocks]
            assert st
            hist[len(st)] += 1
            best = da(p, b, quota)
            actual[p] = best
            stable[p] = [x for x, _, _ in st]
            U, V = next((u, v) for x, u, v in st if x == best)
            # Check against the strict seat expansion, including internal order.
            if max(quota) > 1:
                seats = tuple(s for s, c in enumerate(quota) for _ in range(c))
                clone = tuple(tuple(t for s in row for t, o in enumerate(seats)
                                    if o == s) for row in p)
                lifted = da(clone, tuple(b[o] for o in seats), (1,)*len(seats))
                assert best == tuple(seats[t] if t != -1 else -1 for t in lifted)
            pay = {u for _, u, _ in st}
            for x, u, v in st:
                assert all((l > 0) == (t > 0) and l <= t for l, t in zip(u, U))
                for s in range(h):
                    assert all((l > 0) == (t > 0) and l >= t
                               for l, t in zip(v[s], V[s]))
                    if 0 in V[s]:
                        assert v[s] == V[s]
                for _, w, _ in st:
                    for op in (min, max):
                        assert tuple(map(op, u, w)) in pay
            for x, u, _, blocks in table:
                winners = {i for i in range(n) if u[i] > U[i]}
                if winners:
                    ws += 1
                    target = {x[i] for i in winners}
                    assert any(i not in winners and s in target for i, s in blocks)
        for p, x in actual.items():
            a = scores(p, h)
            for i in range(n):
                for report in ps:
                    if report == p[i]:
                        continue
                    d = p[:i]+(report,)+p[i+1:]
                    for y in stable[d]:
                        lies += 1
                        assert a[i][y[i]] <= a[i][x[i]]
            if n == 2:
                for d, choices in stable.items():
                    if all(l != t for l, t in zip(d, p)):
                        for y in choices:
                            coal += 1
                            assert any(row[j] <= row[k] for row, j, k in zip(a, y, x))
    print(f"n={n}, quotas={quota}, complete={complete}: profiles={sum(hist.values())}, "
          f"stable-count histogram={sorted(hist.items())}, IR={trials}, "
          f"improvement cases={ws}, unilateral tests={lies}, joint tests={coal}")
    assert sum(hist.values()) == len(ps)**n * len(rs)**h


def chain(n):
    p = ((0, 1),) + tuple((i, 0) + ((i+1,) if i < n else ()) for i in range(1,n+1))
    r = (tuple(range(1, n+1))+(0,),) + tuple((i-1, i) for i in range(1,n+1))
    b, a, q = scores(r, n+1), scores(p, n+1), (1,)*(n+1)
    assert da(p,b,q) == tuple(range(n+1))
    reports = lists(n+1) if n <= 5 else tuple((i,) for i in range(1,n+1))
    points = set()
    for report in reports:
        y = da(p,(ranks(report, n+1),)+b[1:],q)
        if 0 not in y or y[0] == 0:
            continue
        k = y.index(0)
        assert y == tuple(range(1,k+1))+(0,)+tuple(range(k+1,n+1))
        v = [0]*(n+1)
        for i,s in enumerate(y):
            v[s] = b[s][i]
        gap = {(i,s) for i in range(n+1) for s in p[i]
               if a[i][s] > a[i][y[i]] and b[s][i] > v[s]}
        assert gap == {(i,0) for i in range(1,k)}
        points.add((v[0]-1,len(gap)))
    assert points == {(i,n-i) for i in range(1,n+1)}
    return points, len(reports)


def figures(data):
    out = [r'\begin{tikzpicture}[x=.43cm,y=.32cm,font=\footnotesize]']
    for j,n in enumerate((4,8,12)):
        out.append(r'\begin{scope}[xshift='+str(48*j)+'mm]')
        out.append(r'\draw[rule,->] (0,0)--(9.5,0) node[right,ink] {$g$};')
        out.append(r'\draw[rule,->] (0,0)--(0,10) node[above,ink] {$B$};')
        out.append(r'\node[ink] at (6,9) {$n='+str(n)+'$};')
        out.append(r'\draw[sea!55,thick] (0,8)--(8,0);')
        out.append(r'\draw[sea,thick,fill=white] (0,8) circle (2pt);')
        out.append(r'\node[left] at (0,8) {'+str(n)+'};')
        out.append(r'\node[below] at (8,0) {'+str(n)+'};')
        for g, b in sorted(data[n]):
            out.append(fr'\fill[clay] ({8*g/n:.5f},{8*b/n:.5f}) circle (2.5pt);')
        out.append(r'\end{scope}')
    out.append(r'\end{tikzpicture}')
    (ROOT/'frontier.tex').write_text('\n'.join(out)+'\n', encoding='utf8')
    k, n = 4, 6
    out = [r'\begin{tikzpicture}[x=1.86cm,y=1cm, font=\small]']
    for i in range(n+1):
        out += [fr'\node (a{i}) at ({i},2) {{$p_{i}$}};',
                fr'\node (b{i}) at ({i},0) {{$s_{i}$}};']
    for i in range(n+1):
        s = i+1 if i < k else (0 if i == k else i)
        if i <= k:
            out.append(fr'\draw[rule,densely dotted] (a{i})--(b{i});')
        out.append(fr'\draw[sea,very thick] (a{i})--(b{s});')
    for i in range(1,k):
        out.append(fr'\draw[clay,dashed,thick] (a{i})--(b0);')
    out.append(r'\end{tikzpicture}')
    (ROOT/'cascade.tex').write_text('\n'.join(out)+'\n', encoding='utf8')


if __name__ == '__main__':
    check(2,(1,1),False)
    check(3,(1,1,1),True)
    check(3,(2,1),False)
    data, count = {}, 0
    for n in range(1,65):
        data[n], q = chain(n)
        count += q
    figures(data)
    print(f"Chain n=1..64: {count} reports, {sum(map(len,data.values()))} positive-gain points")
    print("PASS: exact enumeration and deterministic TikZ regeneration")
