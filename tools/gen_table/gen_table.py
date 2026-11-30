#!/usr/bin/env python3
"""gen_table.py: proofs for "the n-input function F has an AND/OR/NOT circuit of fan-in two with at
most k gates" units, statement form  PEqualNP.MetaComplexity.HasCircuitSize n F k  (any F).

Usage: gen_table.py <unit.json | statement.txt> <out.lean> <Module.Name> [--secs S] [--solver kissat|cadical]

1. The truth table of F is computed by Lean itself (a local helper file with #eval, never submitted),
   so F may be written in any form (table numeral, arithmetic, OR of ANDs ...).
2. SAT exact synthesis for k gates in the HasCircuitSize model: gates AND/OR of two earlier wires or
   NOT of one; wires 0..n-1 are the inputs; the output may be any wire (unused gates allowed).
3. The Lean file keeps the statement verbatim; the proof gives the circuit, a Boolean fan-in check
   (decide plus soundness), the size by decide, and correctness by decide over all 2^n inputs.
Exit 3: no circuit found within the time limit.
"""
import json, os, re, subprocess, sys, tempfile, itertools

REPO = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
if not os.path.isdir(os.path.join(REPO, 'lean')): REPO = os.path.expanduser('~/pequalnp-proofs')
LEAN_ENV = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ.get('PATH', ''))

def split_statement(stmt):
    s = stmt.strip()
    while s.startswith('(') and s.endswith(')') and balanced(s[1:-1]): s = s[1:-1].strip()
    m = re.match(r'PEqualNP\.MetaComplexity\.HasCircuitSize (\d+) ', s)
    if not m or s[m.end()] != '(':
        raise SystemExit('statement is not of the form HasCircuitSize n (F) k')
    i = m.end(); d = 0
    for j in range(i, len(s)):
        d += s[j] == '('; d -= s[j] == ')'
        if d == 0: break
    F, rest = s[i:j + 1], s[j + 1:].strip()
    if not re.fullmatch(r'\d+', rest):
        raise SystemExit('statement is not a plain existence claim HasCircuitSize n (F) k')
    return int(m.group(1)), F, int(rest)

def balanced(t):
    d = 0
    for c in t:
        d += c == '('; d -= c == ')'
        if d < 0: return False
    return d == 0

def truth_table(n, F):
    d = tempfile.mkdtemp(dir=os.path.join(REPO, 'lean'))
    p = os.path.join(d, 'TT.lean')
    open(p, 'w').write('import Mathlib\nimport PEqualNP.Defs\n\ndef ttF : (Fin %d → Bool) → Bool := %s\n\n'
                       '#eval String.ofList ((List.range (2 ^ %d)).map (fun m => if ttF (fun i => m.testBit i.val) then \'1\' else \'0\'))\n' % (n, F, n))
    r = subprocess.run(['lake', 'env', 'lean', p], cwd=os.path.join(REPO, 'lean'), env=LEAN_ENV,
                       capture_output=True, text=True, timeout=1800)
    subprocess.run(['rm', '-rf', d])
    m = re.search(r'"([01]+)"', r.stdout)
    if not m: raise SystemExit('could not evaluate F:\n' + r.stdout[-2000:] + r.stderr[-2000:])
    bits = [c == '1' for c in m.group(1)]
    assert len(bits) == 1 << n
    return bits

def encode(n, k, tt, path):
    R = range(1 << n); nv = [0]; cl = []
    def var(): nv[0] += 1; return nv[0]
    X = {(g, r): var() for g in range(k) for r in R}
    def lit(w, r, pos=True):
        if w < n:
            v = bool((r >> w) & 1); return 'T' if v == pos else 'F'
        x = X[(w - n, r)]; return x if pos else -x
    def add(c):
        o = []
        for t in c:
            if t == 'T': return
            if t == 'F': continue
            o.append(t)
        cl.append(o)
    def onehot(vs):
        cl.append(list(vs))
        for a, b in itertools.combinations(vs, 2): cl.append([-a, -b])
    S1, S2, OP = [], [], []
    for g in range(k):
        w = n + g
        s1 = [var() for _ in range(w)]; s2 = [var() for _ in range(w)]; a, o, ng = var(), var(), var()
        S1.append(s1); S2.append(s2); OP.append((a, o, ng))
        onehot([a, o, ng]); onehot(s1); onehot(s2)
        for j in range(w):
            for kk in range(w):
                if kk <= j: cl.append([-s1[j], -s2[kk], ng])
                if kk != j: cl.append([-s1[j], -s2[kk], -ng])
        for r in R:
            A, B, y = var(), var(), X[(g, r)]
            for j in range(w):
                add([-s1[j], -A, lit(j, r)]); add([-s1[j], A, lit(j, r, False)])
                add([-s2[j], -B, lit(j, r)]); add([-s2[j], B, lit(j, r, False)])
            cl.extend([[-a, -y, A], [-a, -y, B], [-a, y, -A, -B], [-o, -y, A, B], [-o, y, -A], [-o, y, -B],
                       [-ng, -y, -A], [-ng, y, A]])
    SO = [var() for _ in range(n + k)]; onehot(SO)
    for r in R:
        for w in range(n + k): add([-SO[w], lit(w, r, tt[r])])
    with open(path, 'w') as f:
        f.write('p cnf %d %d\n' % (nv[0], len(cl)))
        for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
    return S1, S2, OP, SO

def solve(n, k, tt, secs, solver):
    d = tempfile.mkdtemp(dir=os.environ.get('TMPDIR'))
    cnf = os.path.join(d, 'f.cnf'); out = os.path.join(d, 'f.out')
    S1, S2, OP, SO = encode(n, k, tt, cnf)
    with open(out, 'w') as fo:
        r = subprocess.run(['timeout', str(secs), solver, '-q', cnf], stdout=fo, stderr=subprocess.DEVNULL)
    asg = set()
    for l in open(out):
        if l.startswith('v'): asg.update(int(x) for x in l.split()[1:] if int(x) > 0)
    subprocess.run(['rm', '-rf', d])
    if r.returncode != 10: return None
    pick = lambda vs: next(i for i, v in enumerate(vs) if v in asg)
    gates = []
    for g in range(k):
        a, o, ng = OP[g]; s1, s2 = pick(S1[g]), pick(S2[g])
        gates.append(('not', s1) if ng in asg else ('and' if a in asg else 'or', s1, s2))
    return gates, pick(SO)

def evaluate(n, gates, out, r):
    w = [(r >> i) & 1 for i in range(n)]
    for g in gates:
        if g[0] == 'not': w.append(1 - w[g[1]])
        elif g[0] == 'and': w.append(w[g[1]] & w[g[2]])
        else: w.append(w[g[1]] | w[g[2]])
    return w[out] if out < len(w) else 0

def emit(n, k, gates, out, mod, stmt):
    def gtxt(g):
        if g[0] == 'not': return '⟨.not, [%d]⟩' % g[1]
        return '⟨.%s, [%d, %d]⟩' % g
    gl = ', '.join(gtxt(g) for g in gates)
    return '\n'.join([
        'import PEqualNP.Defs', '',
        '-- Circuit found by SAT exact synthesis (our generator); checked by decide over all inputs.', '',
        'namespace %s' % mod,
        'open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity', '',
        'def witness : Circuit := ⟨[%s], %d⟩' % (gl, out), '',
        'def okGate (g : Gate) : Bool :=',
        '  (match g.op with | .and => true | .or => true | .not => true | _ => false) && decide (g.inputs.length ≤ 2)', '',
        'theorem gates_ok : witness.gates.all okGate = true := by decide', '',
        'theorem witness_fan : FanInTwo witness := by',
        '  intro g hg',
        '  have h := List.all_eq_true.mp gates_ok g hg',
        '  unfold okGate at h',
        '  rw [Bool.and_eq_true] at h',
        '  refine ⟨?_, of_decide_eq_true h.2⟩',
        '  have h1 := h.1',
        '  cases hop : g.op <;> rw [hop] at h1 <;> simp_all', '',
        'end %s' % mod, '',
        'open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity %s in' % mod,
        'theorem %s : %s := by' % (mod, stmt.strip()),
        '  refine ⟨witness, witness_fan, by decide, ?_⟩',
        '  intro x',
        '  revert x',
        '  decide +kernel', ''])

def main():
    a = sys.argv[1:]
    secs = 600; solver = 'kissat'
    if '--secs' in a: i = a.index('--secs'); secs = int(a[i + 1]); del a[i:i + 2]
    if '--solver' in a: i = a.index('--solver'); solver = a[i + 1]; del a[i:i + 2]
    inp, outp, mod = a
    stmt = json.load(open(inp))['gap']['statement'] if inp.endswith('.json') else open(inp).read()
    n, F, k = split_statement(stmt)
    tt = truth_table(n, F)
    res = solve(n, k, tt, secs, solver)
    if res is None:
        print('no circuit with %d gates found in %d s' % (k, secs), file=sys.stderr); sys.exit(3)
    gates, out = res
    assert all(evaluate(n, gates, out, r) == tt[r] for r in range(1 << n)), 'decoded circuit is wrong'
    open(outp, 'w').write(emit(n, k, gates, out, mod, stmt))
    print('n %d budget %d gates %d (%d NOT) out %d' % (n, k, len(gates), sum(g[0] == 'not' for g in gates), out), file=sys.stderr)

if __name__ == '__main__':
    main()
