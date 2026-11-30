#!/usr/bin/env python3
"""gen_rep.py: proofs for PEqualNP.Represents.Represents units (a circuit that is right on every input
with exactly one row wire and one column wire on; inputs 0..n-1 are rows, n..n+m-1 are columns).

Forms parsed (statement kept verbatim):
 (A) ∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack W C ∧ C.size ≤ k ∧
       Represents (fun (i : Fin n) (j : Fin m) => Nat.testBit MASK (S * i.val + j.val)) C
 (B) ∃ C : Circuit, Monotone2 C ∧ C.size ≤ k ∧ C.output < W + C.size ∧ ∃ j : ℕ, j < W + C.size ∧
       Represents (fun u v : Fin n => (MASK : ℕ).testBit (S * u.val + v.val)) C ∧
       Represents (fun u v : Fin n => !((MASK : ℕ).testBit (S * u.val + v.val))) { C with output := j }

Usage: gen_rep.py <unit.json | statement.txt> <out.lean> <Module.Name> [--secs S] [--solver kissat|cadical]
Exit 3: no circuit with at most k gates found within the time limit.
"""
import itertools, json, os, re, subprocess, sys, tempfile

RE_A = re.compile(r'∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.FanInTwo C ∧ '
                  r'PEqualNP\.MetaComplexity\.NestedCover\.ReadsBack (\d+) C ∧ C\.size ≤ (\d+) ∧ '
                  r'PEqualNP\.Represents\.Represents \(fun \(i : Fin (\d+)\) \(j : Fin (\d+)\) => '
                  r'Nat\.testBit (\d+) \((\d+) \* i\.val \+ j\.val\)\) C')
RE_B = re.compile(r'∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.Monotone2 C ∧ '
                  r'C\.size ≤ (\d+) ∧ C\.output < (\d+) \+ C\.size ∧ ∃ j : ℕ, j < (\d+) \+ C\.size ∧ '
                  r'PEqualNP\.Represents\.Represents \(fun u v : Fin (\d+) => \((\d+) : ℕ\)\.testBit \((\d+) \* u\.val \+ v\.val\)\) C ∧ '
                  r'PEqualNP\.Represents\.Represents \(fun u v : Fin (\d+) => !\(\((\d+) : ℕ\)\.testBit \((\d+) \* u\.val \+ v\.val\)\)\) '
                  r'\{ C with output := j \}')

def parse(stmt):
    m = RE_A.search(stmt)
    if m:
        W, k, n, mm, mask, S = map(int, m.groups())
        assert W == n + mm, 'ReadsBack width is not rows + columns'
        return dict(form='A', n=n, m=mm, k=k, mask=mask, S=S)
    m = RE_B.search(stmt)
    if m:
        k, W1, W2, n, mask, S, n2, mask2, S2 = map(int, m.groups())
        assert n == n2 and mask == mask2 and S == S2 and W1 == W2 == 2 * n
        return dict(form='B', n=n, m=n, k=k, mask=mask, S=S)
    raise SystemExit('statement matches neither Represents form')

def solve(p, secs, solver, nf=False, k=None):
    n, m, mask, S = p['n'], p['m'], p['mask'], p['S']
    k = p['k'] if k is None else k
    NI = n + m; mono = p['form'] == 'B'
    pts = [(u, v) for u in range(n) for v in range(m)]
    A = {(u, v): bool((mask >> (S * u + v)) & 1) for u, v in pts}
    inval = lambda w, pt: (w == pt[0]) or (w == n + pt[1])
    nv = [0]; cl = []
    def var(): nv[0] += 1; return nv[0]
    def onehot(vs):
        cl.append(list(vs))
        for a, b in itertools.combinations(vs, 2): cl.append([-a, -b])
    X = {(g, pt): var() for g in range(k) for pt in pts}
    def lit(w, pt, pos=True):
        if w < NI:
            v = inval(w, pt); return 'T' if v == pos else 'F'
        x = X[(w - NI, pt)]; return x if pos else -x
    def add(c):
        o = []
        for t in c:
            if t == 'T': return
            if t == 'F': continue
            o.append(t)
        cl.append(o)
    S1, S2, OP = [], [], []
    for g in range(k):
        w = NI + g
        s1 = [var() for _ in range(w)]; s2 = [var() for _ in range(w)]
        a, o, ng = var(), var(), var()
        S1.append(s1); S2.append(s2); OP.append((a, o, ng))
        onehot([a, o, ng]); onehot(s1); onehot(s2)
        if mono: cl.append([-ng])
        for j in range(w):
            for kk in range(w):
                if kk <= j: cl.append([-s1[j], -s2[kk], ng])
                if kk != j: cl.append([-s1[j], -s2[kk], -ng])
        for pt in pts:
            Aa, Bb, y = var(), var(), X[(g, pt)]
            for j in range(w):
                add([-s1[j], -Aa, lit(j, pt)]); add([-s1[j], Aa, lit(j, pt, False)])
                add([-s2[j], -Bb, lit(j, pt)]); add([-s2[j], Bb, lit(j, pt, False)])
            cl.extend([[-a, -y, Aa], [-a, -y, Bb], [-a, y, -Aa, -Bb], [-o, -y, Aa, Bb], [-o, y, -Aa], [-o, y, -Bb],
                       [-ng, -y, -Aa], [-ng, y, Aa]])
    outs = [('out', False)] + ([('neg', True)] if mono else [])
    SEL = {}
    for name, neg in outs:
        sv = [var() for _ in range(NI + k)]; onehot(sv); SEL[name] = sv
        for pt in pts:
            want = A[pt] != neg
            for w in range(NI + k): add([-sv[w], lit(w, pt, want)])
    if nf and k > 0:
        # normal form: every gate but the last is read by a later gate or an output; the last gate is an output
        for g in range(k):
            w = NI + g
            readers = [S1[h][w] for h in range(g + 1, k)] + [S2[h][w] for h in range(g + 1, k)] + [SEL[nm][w] for nm, _ in outs]
            cl.append(readers if g < k - 1 else [SEL[nm][w] for nm, _ in outs])
        # adjacent independent gates (not the last pair) keep their first inputs in order
        for g in range(k - 2):
            w = NI + g
            for j in range(NI + g):
                for j2 in range(j):
                    cl.append([S1[g + 1][w], S2[g + 1][w], -S1[g][j], -S1[g + 1][j2]])
    d = tempfile.mkdtemp(dir=os.environ.get('TMPDIR'))
    cnf = os.path.join(d, 'f.cnf'); outf = os.path.join(d, 'f.out')
    with open(cnf, 'w') as f:
        f.write('p cnf %d %d\n' % (nv[0], len(cl)))
        for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
    with open(outf, 'w') as fo:
        r = subprocess.run(['timeout', str(secs), solver, '-q', cnf], stdout=fo, stderr=subprocess.DEVNULL)
    asg = set()
    for l in open(outf):
        if l.startswith('v'): asg.update(int(x) for x in l.split()[1:] if int(x) > 0)
    subprocess.run(['rm', '-rf', d])
    if r.returncode != 10: return None
    pick = lambda vs: next(i for i, v in enumerate(vs) if v in asg)
    gates = []
    for g in range(k):
        a, o, ng = OP[g]; s1, s2 = pick(S1[g]), pick(S2[g])
        gates.append(('not', s1) if ng in asg else ('and' if a in asg else 'or', s1, s2))
    res = {name: pick(SEL[name]) for name, _ in outs}
    # check on every one-hot point
    for pt in pts:
        w = [int(inval(i, pt)) for i in range(NI)]
        for gt in gates:
            if gt[0] == 'not': w.append(1 - w[gt[1]])
            elif gt[0] == 'and': w.append(w[gt[1]] & w[gt[2]])
            else: w.append(w[gt[1]] | w[gt[2]])
        assert bool(w[res['out']]) == A[pt]
        if mono: assert bool(w[res['neg']]) == (not A[pt])
    return gates, res

def emit(p, gates, res, mod, stmt):
    def gtxt(g):
        if g[0] == 'not': return '⟨.not, [%d]⟩' % g[1]
        return '⟨.%s, [%d, %d]⟩' % g
    gl = ', '.join(gtxt(g) for g in gates)
    mono = p['form'] == 'B'
    L = ['import PEqualNP.Defs', '',
         '-- Circuit found by SAT on the one-hot row/column inputs (our generator); checked by decide.', '',
         'namespace %s' % mod,
         'open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity', '',
         'def witness : Circuit := ⟨[%s], %d⟩' % (gl, res['out']), '']
    if mono:
        L += ['def okGate (g : Gate) : Bool :=',
              '  (match g.op with | .and => true | .or => true | _ => false) && decide (g.inputs.length ≤ 2)', '',
              'theorem gates_ok : witness.gates.all okGate = true := by decide', '',
              'theorem witness_ok : Monotone2 witness := by']
    else:
        L += ['def okGate (g : Gate) : Bool :=',
              '  (match g.op with | .and => true | .or => true | .not => true | _ => false) && decide (g.inputs.length ≤ 2)', '',
              'theorem gates_ok : witness.gates.all okGate = true := by decide', '',
              'theorem witness_ok : FanInTwo witness := by']
    L += ['  intro g hg',
          '  have h := List.all_eq_true.mp gates_ok g hg',
          '  unfold okGate at h',
          '  rw [Bool.and_eq_true] at h',
          '  refine ⟨?_, of_decide_eq_true h.2⟩',
          '  have h1 := h.1',
          '  cases hop : g.op <;> rw [hop] at h1 <;> simp_all', '',
          'end %s' % mod, '',
          'open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity %s in' % mod,
          'theorem %s : %s := by' % (mod, stmt.strip())]
    if mono:
        L += ['  refine ⟨witness, witness_ok, by decide, by decide, %d, by decide, ?_, ?_⟩' % res['neg'],
              '  · decide +kernel', '  · decide +kernel', '']
    else:
        L += ['  refine ⟨witness, witness_ok, ?_, by decide, ?_⟩',
              '  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide',
              '  · decide +kernel', '']
    return '\n'.join(L)

def main():
    a = sys.argv[1:]
    secs = 600; solver = 'kissat'
    if '--secs' in a: i = a.index('--secs'); secs = int(a[i + 1]); del a[i:i + 2]
    if '--solver' in a: i = a.index('--solver'); solver = a[i + 1]; del a[i:i + 2]
    inp, outp, mod = a
    stmt = json.load(open(inp))['gap']['statement'] if inp.endswith('.json') else open(inp).read()
    p = parse(stmt)
    res = solve(p, max(10, secs // 4), solver)
    kk = p['k']
    while res is None and kk >= max(1, p['k'] - 2):
        res = solve(p, max(10, secs // 4), solver, nf=True, k=kk); kk -= 1
    if res is None:
        print('no circuit with %d gates found in %d s' % (p['k'], secs), file=sys.stderr); sys.exit(3)
    gates, outs = res
    open(outp, 'w').write(emit(p, gates, outs, mod, stmt))
    print('form %s rows %d cols %d budget %d gates %d (%d NOT) outputs %s' % (
        p['form'], p['n'], p['m'], p['k'], len(gates), sum(g[0] == 'not' for g in gates), outs), file=sys.stderr)

if __name__ == '__main__':
    main()
