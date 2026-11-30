gen_rep.py: proofs for PEqualNP.Represents.Represents units (circuit right on every input with exactly
one row wire and one column wire on; rows are inputs 0..n-1, columns n..n+m-1). Statement kept verbatim.
Forms:
 (A) ∃ C, FanInTwo C ∧ NestedCover.ReadsBack W C ∧ C.size ≤ k ∧ Represents (fun (i : Fin n) (j : Fin m) => Nat.testBit MASK (S * i.val + j.val)) C
 (B) ∃ C, Monotone2 C ∧ C.size ≤ k ∧ C.output < W + C.size ∧ ∃ j : ℕ, j < W + C.size ∧ Represents (... MASK ...) C ∧ Represents (fun u v => !(...)) { C with output := j }

Run from the repo root:
  python3 tools/gen_rep/gen_rep.py .pnp/<unit>.json lean/PEqualNP/Outside/<file>.lean PEqualNP.Outside.<module> [--secs 600] [--solver kissat|cadical]
Exit 3: no circuit of at most k gates found within --secs.

SAT over the n*m one-hot points only. Time split: a quarter for the plain encoding, then normal-form
encodings (every gate read later or an output, last gate an output, adjacent independent gates
ordered) at sizes k, k-1, k-2. Proof: Boolean gate check (decide + soundness) for FanInTwo or
Monotone2, ReadsBack and sizes by decide, Represents by decide +kernel.

Measured (lake env lean -j3, nice 19): form A 5x5, 10 gates: 1.5 s, 3.0 GB; form B 4x4, 17 gates:
1.5 s, 3.0 GB; both exit 0. SAT frontier on the m011 examples: L-meta-70398 (A, budget 9): 10 gates
in 4 s, 9 not found in 20 min; L-clb-163 (B, budget 15): 17 gates in about 80 s, 15 not found in 20 min.
