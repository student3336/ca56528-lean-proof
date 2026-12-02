"""Independent bit-rule simulation (optional; not used by Lean)."""
from itertools import product

def step(bits):
    n = len(bits)
    return tuple((56528 >> (8*bits[(i-1)%n] + 4*bits[i]
                            + 2*bits[(i+1)%n] + bits[(i+2)%n])) & 1
                 for i in range(n))

def measured(bits):
    seen = {}
    while bits not in seen:
        seen[bits] = len(seen)
        bits = step(bits)
    return seen[bits], len(seen) - seen[bits]

seen = 0
for n in range(1, 14):
    worst_by_count = [-1] * (n+1)
    for b in product(range(2), repeat=n):
        t, period = measured(b)
        p = sum(b)
        worst_by_count[p] = max(worst_by_count[p], t)
        if any(not (b[i] or b[(i+1)%n]) for i in range(n)):
            assert period == 1
        seen += 1
    assert worst_by_count == [p-1 if p >= 2 and n-p >= 3 else 0
                              for p in range(n+1)]
    assert max(worst_by_count) == max(0,n-4)
print(f"Independent diagnostic passed: {seen:,} periodic configurations (N=1..13).")
