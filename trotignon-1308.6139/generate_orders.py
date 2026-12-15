"""Regenerate OrdersCert0–2 with Python 3.10+.

Use the directory containing OrdersCheck.lean as the working directory.
The three certificates are overwritten. Run check_orders.sh to verify them.
"""
from functools import lru_cache

def edge(q, j):
    """Adjacency of role q to the future field j, in column order."""
    i = q % 8
    if q >= 24:
        return (i, j - 1) in [(0, 1), (0, 2), (2, 3)]
    if j < 5:
        return i in [[0, 1, 5, 6] + [4] * (q < 16) + [7] * (q >= 8), [6, 7] + [1] * (q >= 16) + [2] * (q < 8), [2, 3, 4, 7] + [5] * (q >= 8) + [6] * (q < 16), [4, 5] + [0] * (q < 8) + [3] * (q >= 16)][j - 1]
    b, r = divmod(j - 5, 8)
    high = i >= 4
    same = i // 2 % 2 == r // 2 % 2
    if high != (r >= 4):
        return same if b == 0 or not high else not same
    if b == 0:
        return high != (same and i != r)
    return high != (b <= 2 and same and (i % 2 != high) and (r % 2 == high) or (q < 8 and b in (2, 4) and (not same) and (i % 2 == high) and (r % 2 != high)))

def slot(q):
    return 1 + q - 24 if q >= 24 else 5 + q % 8

def future(q):
    if q < 24:
        return [*range(1, 5), *range(slot(q) + 1, 13 if q >= 16 else 45)]
    return range(slot(q) + 1, 5)

def allowed(t, c, d, e):
    a, b = sorted([c, d])
    if t == 2:
        return c == 5 or (c != d and e == (b - a in (1, 4)))
    if t == 0:
        return (a, b) != ((0, 1) if e else (2, 3))
    return (a, b) not in ([(0, 3), (1, 2)] if e else [(0, 1), (2, 3)])

@lru_cache(None)
def mask(t, q, c):
    return sum((1 << 5 * j + d for j in future(q) for d in range(4 + (t == 2)) if allowed(t, c, d, edge(q, j)))) + 31

def advance(s, last):
    """Promote a column, duplicating fields for the unbounded interior."""
    a = s % 2 ** 25
    if last:
        return a | (s >> 105) % 2 ** 40 << 25
    return a | (s >> 65) % 2 ** 40 << 25 | s >> 145 << 65 | s // 2 ** 145 << 145

def succ(t, q, s):
    for c in range(6 if t == 2 else 4):
        if c == 5 or s >> 5 * slot(q) + c & 1:
            yield (c, s & mask(t, q, c) | (1 << c if c < 5 else 0))

def reduce(S):
    """Keep only inclusion-maximal states. Every other state has a more permissive witness."""
    A = []
    for s in sorted(S, key=int.bit_count, reverse=True):
        if not any((s & r == s for r in A)):
            A.append(s)
    return set(A)

def solve(t):
    """S[8] closes under all interior columns. S[16] then starts the last column."""
    S = [set() for _ in range(29)]
    S[0] = {sum(((31 if t == 2 else 15) << 5 * j for j in range(1, 45)))}

    def steps(start, end):
        for q in range(start, end):
            if q == 24:
                assert all((s & 15 != 15 or (t == 2 and s & 31 != 31) for s in S[q]))
            S[q + 1] = reduce({u for s in S[q] for c, u in succ(t, q, s)})
    steps(0, 8)
    while True:
        prev = S[8]
        S[8] = reduce({advance(s, False) for s in (S[8] if not S[16] else S[16])} | (prev if S[16] else set()))
        if S[16] and prev == S[8]:
            break
        steps(8, 16)
        print(t, [len(s) for s in S], flush=True)
    P = reduce({u for q in [7, 15] for s in S[q] for c, u in succ(t, q, s)})
    S[16] = reduce({advance(s, True) for s in P})
    steps(16, 28)
    assert all((s & 15 != 15 or (t == 2 and s & 31 != 31) for s in S[28]))
    print(t, [len(s) for s in S], sum(map(len, S)), flush=True)
    return S

def pack(xs, w):
    return sum((x << i * w for i, x in enumerate(xs)))

def defs():
    f = open('OrdersCheck.lean').read()
    rows = [sum((1 << j for j in future(q) if edge(q, j))) for q in range(28)]
    row = '(' + hex(pack(rows, 45)) + ' >>> (45*q)) % 2^45'
    rel = '(' + hex(pack([sum((1 << d for d in range(4 + (t == 2)) if allowed(t, c, d, e))) for t in range(3) for c in range(6) for e in range(2)], 5)) + ' >>> (5*(12*t+2*c+e.toNat))) % 2^5'
    assert row in f and rel in f, 'The edge or relation table differs from OrdersCheck.lean'

def write(t):
    """Pack states and successor indices into natural numbers for kernel reduction."""
    S = [sorted(x) for x in solve(t)]
    with open(f'OrdersCert{t}.lean', 'w') as f:

        def emit(*args):
            print(*args, file=f)
        emit('import OrdersCheck\nnamespace Orders\nset_option maxHeartbeats 0\nset_option maxRecDepth 4096')
        for q, states in enumerate(S):
            H = [0] * (12 * len(states))
            if q != 28:
                for i, s in enumerate(states):
                    for c, v in succ(t, q, s):
                        for b in range(2 if q in [7, 15] else 1):
                            r, u = (16 if b else 8, advance(v, b)) if q in [7, 15] else (q + 1, v)
                            H[12 * i + 2 * c + b] = next((j for j, w in enumerate(S[r]) if u & w == u))
            emit(f'def block{t}_{q} : Block := ⟨{len(states)}, {hex(pack(states, 225))}, {hex(pack([mask(t, q, c) for c in range(6)], 225))}, {hex(pack(H, 10))}⟩')
        emit(f'def data{t} : Data')
        for q in range(29):
            emit(f'  | {q} => block{t}_{q}')
        emit(f'  | _ => block{t}_0')
        emit(f'theorem init{t} : initial {t} data{t} := by decide +kernel')
        for q in range(29):
            emit(f'theorem valid{t}_{q} : valid {t} data{t} {q} := by decide +kernel')
        emit(f'theorem all{t} (q : Nat) (hq : q < 29) : valid {t} data{t} q := by')
        emit('  have h : ' + ' ∨ '.join((f'q = {q}' for q in range(29))) + ' := by omega')
        emit('  rcases h with ' + ' | '.join(['rfl'] * 29))
        for q in range(29):
            emit(f'  · exact valid{t}_{q}')
        emit('end Orders')

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use Python with assertions enabled')
    defs()
    for problem in range(3):
        write(problem)
