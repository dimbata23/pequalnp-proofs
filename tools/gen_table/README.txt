gen_table.py: proofs for units "the n-input function F has an AND/OR/NOT circuit of fan-in two with
at most k gates", statement form  PEqualNP.MetaComplexity.HasCircuitSize n (F) k  (plain existence;
statements with an extra lower-bound conjunct are rejected).

Run from the repo root (after tools/pnp.sh next wrote .pnp/<unit>.json):
  python3 tools/gen_table/gen_table.py .pnp/<unit>.json lean/PEqualNP/Outside/<file>.lean PEqualNP.Outside.<module> [--secs 600] [--solver kissat|cadical]
  tools/pnp.sh check <unit> && tools/pnp.sh submit <unit>
Exit 3: the SAT solver found no circuit of k gates within --secs.

How: the truth table of F is computed by Lean itself (a temporary helper file under lean/, removed
after use, never submitted), so F may be written in any form. SAT exact synthesis in the HasCircuitSize
model (AND/OR of two earlier wires, NOT of one; output any wire; k gates, unused gates allowed).
The proof: the circuit, a Boolean fan-in check (decide plus soundness), size by decide, correctness by
decide +kernel over all 2^n inputs. Statement kept verbatim.

Measured (lake env lean -j3, nice 19): accepted L_meta_9921 statement (6 inputs, 14 gates, 3 NOT):
1.8 s, 3.1 GB peak; synthetic 7 inputs, 8 gates: 1.9 s, 3.2 GB peak. SAT time grows fast with k:
measured end to end (truth table + SAT, one core): 2.5 s for 7 inputs at k = 8, 45 s for
6 inputs at k = 14; harder tables or larger k can take much longer (use --secs).
