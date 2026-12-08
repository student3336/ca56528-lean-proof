#!/usr/bin/env python3
from itertools import product

def step(b):
    n = len(b)
    return tuple((56528 >> (8*b[(i-1)%n]+4*b[i]+2*b[(i+1)%n]+b[(i+2)%n]))&1
                 for i in range(n))

def orbit_formula(initial, max_t):
    n = len(initial)
    positions = [i for i, v in enumerate(initial) if v]
    p = len(positions)
    g = [r-l-1 for l, r in zip(positions, positions[1:]+[positions[0]+n])] if p else []
    cutoff = 0
    if any(x >= 2 for x in g):
        for i, x in enumerate(g):
            if x == 1:
                cutoff = max(cutoff, next(k for k in range(1,p) if g[(i-k)%p] >= 2))
    for t in range(max_t+1):
        out = [0]*n
        for i, a in enumerate(positions):
            d = 0
            for k in range(t):
                v = g[(i+k)%p]
                if v >= 2:
                    break
                d += v == 1
            out[(a+d)%n] = 1
        yield tuple(out), cutoff

if __name__ == '__main__':
    states = evaluations = 0
    for n in range(1,13):
        for initial in product((0,1), repeat=n):
            states += 1
            seen = {}
            actual = initial
            first_repeat = True
            for t,(expected,cutoff) in enumerate(orbit_formula(initial,2*n+1)):
                assert expected == actual, (n, initial, t, expected, actual)
                evaluations += 1
                if actual in seen:
                    if first_repeat:
                        first_repeat = False
                        assert seen[actual] == cutoff, (n,initial,seen[actual],cutoff)
                else:
                    seen[actual] = t
                actual = step(actual)
    print(f'{states:,} initial configurations; {evaluations:,} time-state checks passed.')
