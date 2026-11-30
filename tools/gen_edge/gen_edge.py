#!/usr/bin/env python3
"""gen_edge.py: write a Lean proof that a monotone fan-in-2 circuit of at most N gates computes
the edge function of a listed graph (statement form: HasCircuitSize V (fun x : Fin V → Bool =>
(x a && x b) || ...) N).

Usage: gen_edge.py <statement.txt | unit.json> <out.lean> <Module.Name> [--engine L_meta_17124.lean]

Proof method (engine of upstream L_meta_17124): each wire's monotone DNF is computed in Lean by
symbolicRun, proved sound once (circuitMatches), and the kernel decides that the witness's term
family equals the graph's edge family; a final simp turns it into the statement's OR-of-ANDs.
Circuit: star cover from a minimum vertex cover T (|E| + |T| - 1 gates), shared balanced ORs.
"""
import json, os, re, sys

MONO_RE = re.compile(r'∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.Monotone2 C ∧ C\.size ≤ (\d+) ∧ '
    r'\(∀ x : Fin (\d+) → Bool, \(C\.eval \(List\.ofFn x\) = true ↔ ∃ u v : Fin (\d+), \(u\.val, v\.val\) ∈ '
    r'\((\[[0-9(), ]*\]) : List \(ℕ × ℕ\)\) ∧ x u = true ∧ x v = true\)\)', re.S)

def parse_any(stmt):
    m = MONO_RE.search(stmt)
    if m:
        N, n, n2, lst = int(m.group(1)), int(m.group(2)), int(m.group(3)), m.group(4)
        assert n == n2
        E = [(int(a), int(b)) for a, b in re.findall(r'\((\d+), (\d+)\)', lst)]
        assert all(a < n and b < n and a != b for a, b in E)
        return 'mono', n, E, N, lst
    form, n, E, N, lst = parse_any(stmt)
    return 'hcs', n, E, N, None

def parse(stmt):
    m = re.search(r'HasCircuitSize (\d+) \(fun x : Fin (\d+) → Bool => (.*)\) (\d+)\s*$', stmt.strip(), re.S)
    if not m: raise SystemExit('statement not in the expected HasCircuitSize edge-function form')
    n, body, N = int(m.group(1)), m.group(3), int(m.group(4))
    terms = re.findall(r'\(x (\d+) && x (\d+)\)', body)
    E = [(int(a), int(b)) for a, b in terms]
    rebuilt = ' || '.join('(x %d && x %d)' % e for e in E)
    if rebuilt != body.strip(): raise SystemExit('body is not a plain OR of (x a && x b) terms')
    return n, E, N

def min_vertex_cover(n, E):
    adj = {v: set() for v in range(n)}
    for a, b in E: adj[a].add(b); adj[b].add(a)
    best = [set(range(n))]
    def lb(edges):
        # greedy maximal matching size is a lower bound
        used = set(); k = 0
        for a, b in edges:
            if a not in used and b not in used: used |= {a, b}; k += 1
        return k
    def rec(edges, cur):
        if len(cur) >= len(best[0]): return
        if not edges:
            best[0] = set(cur); return
        if len(cur) + lb(edges) >= len(best[0]): return
        deg = {}
        for a, b in edges: deg[a] = deg.get(a, 0) + 1; deg[b] = deg.get(b, 0) + 1
        v = max(deg, key=lambda u: deg[u])
        # branch 1: take v
        rec([e for e in edges if v not in e], cur | {v})
        # branch 2: take all neighbours of v
        nb = {b if a == v else a for a, b in edges if v in (a, b)}
        rec([e for e in edges if not (e[0] in nb or e[1] in nb)], cur | nb)
    rec(list(E), set())
    return sorted(best[0])

def star_circuit(n, E, T):
    gates = []
    def add(op, a, b): gates.append((op, a, b)); return n + len(gates) - 1
    def tree(op, ws):
        ws = list(ws)
        while len(ws) > 1:
            nxt = [add(op, ws[i], ws[i + 1]) for i in range(0, len(ws) - 1, 2)]
            if len(ws) % 2: nxt.append(ws[-1])
            ws = nxt
        return ws[0]
    rem = list(E); pieces = []
    for t in sorted(T, key=lambda v: -sum(1 for e in E if v in e)):
        nb = [b if a == t else a for a, b in rem if t in (a, b)]
        rem = [e for e in rem if t not in e]
        if nb: pieces.append(add('and', t, tree('or', nb)))
    assert not rem
    out = tree('or', pieces)
    return gates, out


def greedy_vc(edges):
    rem = list(edges); T = set()
    while rem:
        deg = {}
        for a, b in rem: deg[a] = deg.get(a, 0) + 1; deg[b] = deg.get(b, 0) + 1
        v = max(deg, key=lambda u: deg[u]); T.add(v); rem = [e for e in rem if v not in e]
    return T

def biclique_plan(n, E):
    """Greedy: pick complete bipartite pieces A x B (A, B disjoint, every pair an edge) while they lower
    the cost estimate sum(|A|+|B|) + |rest| + vc(rest); the rest is star-covered."""
    adj = {v: set() for v in range(n)}
    for a, b in E: adj[a].add(b); adj[b].add(a)
    key = lambda e: (min(e), max(e))
    rem = {key(e) for e in E}; pieces = []
    def est(r): return len(r) + len(greedy_vc(r))
    while True:
        base = est(rem); best = None
        for u in range(n):
            for w in range(u + 1, n):
                B = (adj[u] & adj[w]) - {u, w}
                if len(B) < 2: continue
                A = {u, w}
                for z in range(n):
                    if z not in A and z not in B and B <= adj[z] and len(B & adj[z]) >= 2: A.add(z)
                cov = {key((a, b)) for a in A for b in B}
                r2 = rem - cov
                if len(r2) == len(rem): continue
                c = len(A) + len(B) + est(r2)
                if c < base and (best is None or c < best[0]): best = (c, frozenset(A), frozenset(B), r2)
        if not best: break
        pieces.append((sorted(best[1]), sorted(best[2]))); rem = best[3]
    return pieces, sorted(rem)

def plan_circuit(n, E):
    gates = []
    def add(op, a, b): gates.append((op, a, b)); return n + len(gates) - 1
    def tree(op, ws):
        ws = list(ws)
        while len(ws) > 1:
            nxt = [add(op, ws[i], ws[i + 1]) for i in range(0, len(ws) - 1, 2)]
            if len(ws) % 2: nxt.append(ws[-1])
            ws = nxt
        return ws[0]
    pieces, rest = biclique_plan(n, E)
    T = min_vertex_cover(n, rest) if rest else []
    outs = []
    for A, B in pieces: outs.append(add('and', tree('or', A), tree('or', B)))
    for t in sorted(T, key=lambda v: -sum(1 for e in rest if v in e)):
        nb = [b if a == t else a for a, b in rest if t in (a, b)]
        rest = [e for e in rest if t not in e]
        if nb: outs.append(add('and', t, tree('or', nb)))
    return gates, tree('or', outs)

def check(n, E, gates, out):
    # symbolic DNF check, the same thing the kernel decides
    terms = [[frozenset([i])] for i in range(n)]
    for op, a, b in gates:
        if op == 'or': terms.append(terms[a] + terms[b])
        else: terms.append([x | y for x in terms[a] for y in terms[b]])
    return set(terms[out]) == {frozenset(e) for e in E}

def emit(n, E, N, gates, out, mod, engine, stmt):
    src = open(engine).read().split('\n')
    i0 = next(i for i, l in enumerate(src) if l.startswith('namespace '))
    i1 = next(i for i, l in enumerate(src) if l.startswith('def witness'))
    body = src[i0 + 1:i1]
    terms = '[' + ','.join('[%d,%d]' % e for e in E) + ']'
    gl = ','.join('⟨.%s, [%d, %d]⟩' % g for g in gates)
    L = ['import PEqualNP.Defs', '',
         '-- Proof engine (symbolic DNF by reflection) from PEqualNP.Outside.L_meta_17124 on upstream main;',
         '-- the circuit (vertex-cover star construction) and the tables come from our generator.',
         '', 'namespace %s' % mod] + body
    L += ['def witness : Circuit :=', '  ⟨[%s], %d⟩' % (gl, out), '',
          'def expected : Terms %d := %s' % (n, terms), '',
          'set_option maxRecDepth 8000 in',
          'theorem permitted : ∀ g ∈ witness.gates, g.op = .and ∨ g.op = .or := by',
          '  simp [witness]', '',
          'set_option maxRecDepth 12000 in', 'set_option maxHeartbeats 18000000 in',
          'theorem termsMatch : pureFamily (circuitTerms %d witness) = pureFamily expected := by' % n,
          '  decide +kernel', '',
          'theorem correctness (x : Fin %d → Bool) :' % n,
          '    witness.eval (List.ofFn x) = observe x expected :=',
          '  (circuitMatches witness x permitted).symm.trans',
          '    (observe_same x (circuitTerms %d witness) expected termsMatch)' % n, '',
          'end %s' % mod, '',
          'open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity %s in' % mod,
          'set_option maxRecDepth 12000 in',
          'theorem %s : %s := by' % (mod, stmt.strip()),
          '  refine ⟨witness, ?_, by decide, ?_⟩',
          '  · simp [witness, FanInTwo]',
          '  · intro x',
          '    rw [correctness]',
          '    simp only [observe, expected, List.any_cons, List.any_nil, List.all_cons, List.all_nil,',
          '      Bool.and_true, Bool.or_false, Bool.and_assoc, Bool.or_assoc]', '']
    return '\n'.join(L)

def emit_mono(n, E, N, gates, out, mod, engine, stmt, lst):
    src = open(engine).read().split('\n')
    i0 = next(i for i, l in enumerate(src) if l.startswith('namespace '))
    i1 = next(i for i, l in enumerate(src) if l.startswith('def witness'))
    body = src[i0 + 1:i1]
    gl = ','.join('⟨.%s, [%d, %d]⟩' % g for g in gates)
    L = ['import PEqualNP.Defs', '',
         '-- Proof engine (symbolic DNF by reflection) from PEqualNP.Outside.L_meta_17124 on upstream main;',
         '-- the circuit (complete bipartite pieces plus a vertex-cover star cover) comes from our generator.',
         '', 'namespace %s' % mod] + body
    L += ['def edgeList : List (ℕ × ℕ) := %s' % lst, '',
          'def edgeTerms (L : List (ℕ × ℕ)) : Terms %d :=' % n,
          '  L.map (fun p => [Fin.ofNat %d p.1, Fin.ofNat %d p.2])' % (n, n), '',
          'theorem edge_iff (L : List (ℕ × ℕ)) (hL : ∀ p ∈ L, p.1 < %d ∧ p.2 < %d) (x : Fin %d → Bool) :' % (n, n, n),
          '    observe x (edgeTerms L) = true ↔',
          '      ∃ u v : Fin %d, (u.val, v.val) ∈ L ∧ x u = true ∧ x v = true := by' % n,
          '  simp only [observe, edgeTerms, List.any_map, List.any_eq_true, Function.comp_apply,',
          '    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]',
          '  constructor',
          '  · rintro ⟨p, hp, h1, h2⟩',
          '    obtain ⟨b1, b2⟩ := hL p hp',
          '    refine ⟨Fin.ofNat %d p.1, Fin.ofNat %d p.2, ?_, h1, h2⟩' % (n, n),
          '    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2]',
          '    exact hp',
          '  · rintro ⟨u, v, hp, h1, h2⟩',
          '    refine ⟨(u.val, v.val), hp, ?_, ?_⟩',
          '    · simpa [Fin.ofNat, Nat.mod_eq_of_lt u.isLt] using h1',
          '    · simpa [Fin.ofNat, Nat.mod_eq_of_lt v.isLt] using h2', '',
          'theorem edgeList_lt : ∀ p ∈ edgeList, p.1 < %d ∧ p.2 < %d := by decide' % (n, n), '',
          'def witness : Circuit :=', '  ⟨[%s], %d⟩' % (gl, out), '',
          'def isMono (g : Gate) : Bool :=',
          '  (match g.op with | .and => true | .or => true | _ => false) && decide (g.inputs.length ≤ 2)', '',
          'set_option maxRecDepth 8000 in',
          'theorem mono_ok : witness.gates.all isMono = true := by decide', '',
          'theorem witness_mono : Monotone2 witness := by',
          '  intro g hg',
          '  have h := List.all_eq_true.mp mono_ok g hg',
          '  unfold isMono at h',
          '  rw [Bool.and_eq_true] at h',
          '  refine ⟨?_, of_decide_eq_true h.2⟩',
          '  have h1 := h.1',
          '  cases hop : g.op <;> rw [hop] at h1 <;> simp_all', '',
          'set_option maxRecDepth 8000 in',
          'theorem permitted : ∀ g ∈ witness.gates, g.op = .and ∨ g.op = .or := by',
          '  intro g hg',
          '  have := (witness_mono g hg).1',
          '  simpa using this', '',
          'set_option maxRecDepth 12000 in', 'set_option maxHeartbeats 18000000 in',
          'theorem termsMatch : pureFamily (circuitTerms %d witness) = pureFamily (edgeTerms edgeList) := by' % n,
          '  decide +kernel', '',
          'end %s' % mod, '',
          'open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity %s in' % mod,
          'set_option maxRecDepth 12000 in',
          'theorem %s : %s := by' % (mod, stmt.strip()),
          '  refine ⟨witness, witness_mono, by decide, fun x => ?_⟩',
          '  rw [← circuitMatches witness x permitted, observe_same x _ _ termsMatch]',
          '  exact edge_iff edgeList edgeList_lt x', '']
    return '\n'.join(L)

def main():
    a = sys.argv[1:]
    here = os.path.dirname(os.path.abspath(__file__))
    eng = os.path.join(here, '..', '..', 'lean', 'PEqualNP', 'Outside', 'L_meta_17124.lean')
    if not os.path.exists(eng): eng = os.path.join(here, 'engine_17124.lean')
    if '--engine' in a: i = a.index('--engine'); eng = a[i + 1]; del a[i:i + 2]
    inp, outp, mod = a
    if inp.endswith('.json'):
        g = json.load(open(inp))['gap']; stmt = g['statement']
    else:
        stmt = open(inp).read()
    form, n, E, N, lst = parse_any(stmt)
    T = min_vertex_cover(n, E)
    gates, out = star_circuit(n, E, T)
    g2, o2 = plan_circuit(n, E)
    if len(g2) < len(gates) and check(n, E, g2, o2): gates, out = g2, o2
    assert check(n, E, gates, out), 'circuit DNF does not match the edge family'
    print('vertices %d edges %d cover %d gates %d budget %d' % (n, len(E), len(T), len(gates), N), file=sys.stderr)
    if len(gates) > N:
        print('over budget', file=sys.stderr); sys.exit(3)
    if form == 'mono': open(outp, 'w').write(emit_mono(n, E, N, gates, out, mod, eng, stmt, lst))
    else: open(outp, 'w').write(emit(n, E, N, gates, out, mod, eng, stmt))

if __name__ == '__main__':
    main()
