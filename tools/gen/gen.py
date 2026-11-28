#!/usr/bin/env python3
"""gen.py: write a Lean proof for an 8-vertex "one NOT gate saves nothing" unit.

Usage: gen.py <unit json from .pnp> <out.lean> [--engine L_meta_26157.lean] [--wit witness.txt]

Method (engine by Tianhao Wang, L_meta_26157 on upstream main): a gate-elimination tree over the
basis {AND, OR, a AND NOT b} gives a lower bound B for the normalized edge function; leaves are
3-variable projections checked exhaustively by the kernel (chk). A monotone witness with at most
B + 1 gates closes the statement via savesNothing.
"""
import json, os, re, sys, itertools, functools, random

N = 8
ALL = range(1 << N)

def edges_from_statement(st):
    m = re.search(r'\(\[([0-9, ]+)\] : List ℕ\)', st)
    xs = [int(t) for t in m.group(1).split(',')]
    return list(zip(xs[0::2], xs[1::2])), m.group(1)

def table_of(E):
    t = 0
    for r in ALL:
        if any((r >> u) & 1 and (r >> v) & 1 for u, v in E): t |= 1 << r
    return t

def ev(g, x): return (g >> x) & 1

def upd(x, p, b): return (x | (1 << p)) if b else (x & ~(1 << p))

def restr(p, b, g):
    z = ev(g, upd(0, p, b)); out = 0
    for x in ALL:
        if ev(g, upd(x, p, b)) ^ z: out |= 1 << x
    return out

def norm(g):
    z = ev(g, 0); out = 0
    for x in ALL:
        if ev(g, x) ^ z: out |= 1 << x
    return out

def dep_point(p, g):
    for x in ALL:
        if ev(g, upd(x, p, False)) != ev(g, upd(x, p, True)): return x
    return None

def nz_point(g):
    for x in ALL:
        if ev(g, x): return x
    return None

# ---- leaf bounds: exact min size over {and, or, sub} from [0, v0, v1, v2] on 8 points ----
FULL3 = 255
VARS3 = [170, 204, 240]
@functools.lru_cache(None)
def min3_all():
    # BFS over reachable sets is expensive; instead iterative deepening per target using sets of tables.
    # Compute min size for every 8-bit table via DFS with memo of (frozenset) up to depth 6.
    best = {0: 0, 170: 0, 204: 0, 240: 0}
    frontier = [frozenset([0, 170, 204, 240])]
    seen = set(frontier)
    for depth in range(1, 7):
        nxt = []
        for S in frontier:
            L = list(S)
            for a in L:
                for b in L:
                    for c in (a & b, a | b, a & (FULL3 ^ b)):
                        if c in S: continue
                        if c not in best: best[c] = depth
                        T = S | {c}
                        if T not in seen and depth < 6:
                            seen.add(T); nxt.append(T)
        frontier = nxt
        if len(best) == 256: break
    return best

def ev3_point(v, j):
    x = 0
    for k in range(3):
        if (j >> k) & 1: x |= 1 << v[k]
    return x

def leaf_options(g):
    best = min3_all()
    res = []
    for v in itertools.permutations(range(N), 3):
        if not (v[0] < v[1] < v[2]): continue
        T = 0
        for j in range(8):
            if ev(g, ev3_point(v, j)): T |= 1 << j
        m = best.get(T)
        if m is None: m = 7  # unknown >= 7; treat as 7 (chk will confirm)
        if m >= 1: res.append((m, v, T))
    return res

@functools.lru_cache(None)
def best(g):
    """returns (bound, plan) maximizing the bound"""
    if g == 0: return (0, ('zero',))
    opts = []
    lo = leaf_options(g)
    if lo:
        m, v, T = max(lo)
        opts.append((m, ('leaf', v, T, m)))
    for p in range(N):
        dp = dep_point(p, g)
        if dp is None: continue
        r0, r1 = restr(p, False, g), restr(p, True, g)
        for b, r in ((False, r0), (True, r1)):
            if r != 0:
                opts.append((1 + best(r)[0], ('e1', p, b, dp)))
        if r0 != 0 and r1 != 0:
            opts.append((2 + min(best(r0)[0], best(r1)[0]), ('e2', p, dp)))
    if not opts: return (0, ('triv',))
    return max(opts, key=lambda t: t[0])

# ---- monotone witness ----
def eval_circ(gates, out, x):
    w = [(x >> i) & 1 for i in range(N)]
    for op, a, b in gates: w.append(w[a] & w[b] if op == 'and' else w[a] | w[b])
    return w[out] if out < len(w) else 0

def star_circuit(E):
    best_c = None
    for k in range(1, N + 1):
        for Tv in itertools.combinations(range(N), k):
            if all(u in Tv or v in Tv for u, v in E): best_c = Tv; break
        if best_c: break
    g = []
    def add(op, a, b): g.append((op, a, b)); return N + len(g) - 1
    rem = list(E); terms = []
    for t in best_c:
        nb = [v if u == t else u for u, v in rem if t in (u, v)]
        rem = [(u, v) for u, v in rem if t not in (u, v)]
        if not nb: continue
        w = nb[0]
        for y in nb[1:]: w = add('or', w, y)
        terms.append(add('and', t, w))
    o = terms[0]
    for t in terms[1:]: o = add('or', o, t)
    return g, o

def load_wit(path):
    L = open(path).read().split('\n'); G, o = map(int, L[0].split())
    g = []
    for l in L[1:1 + G]:
        op, a, b = map(int, l.split()); g.append(('and' if op == 0 else 'or', a, b))
    return g, o

def find_wit(E, W, wo, target, seeds=8, secs=120):
    import subprocess, tempfile, shutil
    here = os.path.dirname(os.path.abspath(__file__))
    d = tempfile.mkdtemp(dir=os.environ.get('TMPDIR'))
    st = os.path.join(d, 'star.txt')
    open(st, 'w').write('%d %d\n' % (len(W), wo) + ''.join('%d %d %d\n' % (0 if a == 'and' else 1, b, c) for a, b, c in W))
    env = dict(os.environ, EDGES=','.join('%d:%d' % e for e in E), TARGET=str(target))
    ps = [subprocess.Popen(['timeout', str(secs), os.path.join(here, 'wit'), st, str(s), d, '50000000000', str(len(W) + 4)],
                           env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL) for s in range(1, seeds + 1)]
    import time
    t0 = time.time(); found = None
    while time.time() - t0 < secs + 5:
        sols = sorted((int(f.split('_')[1]), f) for f in os.listdir(d) if f.startswith('sol_'))
        if sols and sols[0][0] <= target: found = os.path.join(d, sols[0][1]); break
        if all(p.poll() is not None for p in ps): break
        time.sleep(0.5)
    for p in ps:
        if p.poll() is None: p.kill()
    if not found:
        sols = sorted((int(f.split('_')[1]), f) for f in os.listdir(d) if f.startswith('sol_'))
        if sols and sols[0][0] <= target: found = os.path.join(d, sols[0][1])
    if not found:
        shutil.rmtree(d, ignore_errors=True)
        return W, wo
    g, o = load_wit(found)
    shutil.rmtree(d, ignore_errors=True)
    return g, o

# ---- Lean text ----
def bignum(v):
    """Nat expression without numerals over 16 hex digits."""
    chunks = []
    while v:
        chunks.append(v & ((1 << 64) - 1)); v >>= 64
    if not chunks: return '0'
    e = '0x%x' % chunks[-1]
    for c in reversed(chunks[:-1]):
        e = 'Nat.lor (Nat.shiftLeft (%s) 64) 0x%x' % (e, c)
    return e

def gen(unit_json, out_path, engine_path, wit_path=None):
    d = json.load(open(unit_json)); g = d['gap']
    mod = g['module']; name = mod.split('.')[-1]; stmt = g['statement']
    E, elist = edges_from_statement(stmt)
    T = table_of(E)
    B, _ = best(norm(T))
    if wit_path: W, wo = load_wit(wit_path)
    else:
        W, wo = star_circuit(E)
        if len(W) > B + 1: W, wo = find_wit(E, W, wo, B + 1)
    assert all(eval_circ(W, wo, x) == ev(T, x) for x in ALL), 'witness wrong'
    if len(W) > B + 1:
        print('NEED witness <= %d gates (have %d); elimination bound %d' % (B + 1, len(W), B), file=sys.stderr)
        sys.exit(3)
    eng = open(engine_path).read().split('\n')
    i0 = next(i for i, l in enumerate(eng) if l.startswith('namespace '))
    i1 = next(i for i, l in enumerate(eng) if l.startswith('def F0 '))
    body = eng[i0 + 1:i1]
    out = ['import Mathlib', 'import PEqualNP.Defs', '',
           '-- Engine (gate elimination over AND, OR, AND-NOT with kernel-checked leaves) from',
           '-- PEqualNP.Outside.L_meta_26157 by Tianhao Wang (upstream main); per-graph part from our generator.',
           '', 'namespace %s' % mod] + body
    out.append('def F0 : BF 8 := fun x : Fin 8 → Bool => decide (∃ i < ([%s] : List ℕ).length / 2, (List.ofFn x).getD (([%s] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([%s] : List ℕ).getD (2 * i + 1) 0) false = true)' % (elist, elist, elist))
    out.append('')
    out.append('def F1tab : ℕ := %s' % bignum(T))
    out.append('')
    out.append('def F1 : BF 8 := fun x => Nat.testBit F1tab (encodeFin x)')
    out.append('')
    out.append('theorem F01 : F0 = F1 := funext (all_pts (fun x => F0 x = F1 x) (by decide +kernel))')
    out.append('')
    # leaf check lemmas
    cks = {}
    nodes = []
    def expr(path):
        e = '(norm F1)'
        for p, b in path:
            e = '(restr (%d : Fin 8) %s %s)' % (p, 'true' if b else 'false', e)
        return e
    def emit(gfun, path):
        bnd, plan = best(gfun)
        ex = expr(path)
        nid = None
        if plan[0] in ('triv', 'zero'):
            nid = len(nodes) + 1
            nodes.append('theorem nd%d : ∀ k : ℕ, BR %s k (bank0 8) → 0 ≤ k := fun k _ => Nat.zero_le k' % (nid, ex))
            return nid, 0
        if plan[0] == 'leaf':
            _, v, TT, m = plan
            cks[(TT, m - 1)] = True
            nid = len(nodes) + 1
            nodes.append('theorem nd%d : ∀ k : ℕ, BR %s k (bank0 8) → %d + 1 ≤ k :=\n  leaf_lb 8 255 (ev3 %d %d %d) _ %d %d [0, 170, 204, 240] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ck_%d_%d' % (nid, ex, m - 1, v[0], v[1], v[2], TT, m - 1, TT, m - 1))
            return nid, bnd
        if plan[0] == 'e1':
            _, p, b, dp = plan
            r = restr(p, b, gfun)
            cid, cb = emit(r, [(p, b)] + path)
            nid = len(nodes) + 1
            nodes.append('theorem nd%d : ∀ k : ℕ, BR %s k (bank0 8) → %d ≤ k := by\n  intro k h\n  obtain ⟨k\', rfl, h\'⟩ := elim1 (%d : Fin 8) %s %s (ne_f0 _ (pt %d) (by decide +kernel)) (dep_of (%d : Fin 8) _ (pt %d) (by decide +kernel)) k (bank0 8) (clean_bank0 _) h\n  have := nd%d k\' h\'; omega' % (nid, ex, bnd, p, 'true' if b else 'false', ex, nz_point(r), p, dp, cid))
            return nid, bnd
        if plan[0] == 'e2':
            _, p, dp = plan
            r0, r1 = restr(p, False, gfun), restr(p, True, gfun)
            c0, _ = emit(r0, [(p, False)] + path)
            c1, _ = emit(r1, [(p, True)] + path)
            nid = len(nodes) + 1
            nodes.append('theorem nd%d : ∀ k : ℕ, BR %s k (bank0 8) → %d ≤ k := by\n  intro k h\n  obtain ⟨k\', rfl, h\' | h\'⟩ := elim2 (%d : Fin 8) %s (ne_f0 _ (pt %d) (by decide +kernel)) (ne_f0 _ (pt %d) (by decide +kernel)) (dep_of (%d : Fin 8) _ (pt %d) (by decide +kernel)) k (bank0 8) (clean_bank0 _) h\n  · have := nd%d k\' h\'; omega\n  · have := nd%d k\' h\'; omega' % (nid, ex, bnd, p, ex, nz_point(r0), nz_point(r1), p, dp, c0, c1))
            return nid, bnd
        raise ValueError(plan)
    rid, rb = emit(norm(T), [])
    for (TT, m) in sorted(cks):
        out.append('theorem ck_%d_%d : chk 255 %d %d [0, 170, 204, 240] [] = false := by decide +kernel' % (TT, m, TT, m))
        out.append('')
    for nd in nodes:
        out.append(nd); out.append('')
    out.append('theorem root : ∀ k : ℕ, BR (norm F0) k (bank0 8) → %d ≤ k := by\n  intro k h; rw [F01] at h; exact nd%d k h' % (B, rid))
    out.append('')
    gl = ', '.join('⟨GateOp.%s, [%d, %d]⟩' % (op, a, b) for op, a, b in W)
    out.append('def Wg : List Gate := [%s]' % gl)
    out.append('')
    out.append('theorem hWe : ∀ x : Fin 8 → Bool, Circuit.eval ⟨Wg, %d⟩ (List.ofFn x) = F0 x := by\n  rw [F01]; exact all_pts (fun x => Circuit.eval ⟨Wg, %d⟩ (List.ofFn x) = F1 x) (by decide +kernel)' % (wo, wo))
    out.append('')
    out.append('end %s' % mod)
    out.append('')
    out.append('theorem %s : (%s) :=\n  %s.savesNothing %s.F0 %d %s.root %s.Wg %d (by decide +kernel) (by decide +kernel) %s.hWe' % (mod, stmt, mod, mod, B, mod, mod, wo, mod))
    open(out_path, 'w').write('\n'.join(out) + '\n')
    print('ok bound', B, 'witness', len(W), 'nodes', len(nodes), file=sys.stderr)

if __name__ == '__main__':
    a = sys.argv[1:]
    eng = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'engine_26157.lean')
    wit = None
    if '--engine' in a: i = a.index('--engine'); eng = a[i + 1]; del a[i:i + 2]
    if '--wit' in a: i = a.index('--wit'); wit = a[i + 1]; del a[i:i + 2]
    gen(a[0], a[1], eng, wit)
