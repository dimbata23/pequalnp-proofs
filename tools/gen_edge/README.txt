gen_edge.py: proofs for "An AND/OR circuit of fan-in at most two with at most N gates computes the
edge function of the listed graph" units, statement form
  PEqualNP.MetaComplexity.HasCircuitSize V (fun x : Fin V → Bool => (x a && x b) || ...) N

Run (from the repo root, after tools/pnp.sh next has written .pnp/<unit>.json):
  python3 tools/gen_edge/gen_edge.py .pnp/<unit>.json lean/PEqualNP/Outside/<file>.lean PEqualNP.Outside.<module>
  tools/pnp.sh check <unit> && tools/pnp.sh submit <unit>
Exit 3 = the construction is over the budget N (no file written).

Proof: engine of upstream L_meta_17124 (symbolic DNF by reflection, kernel decides the term family).
Circuit: greedy complete-bipartite pieces plus a star cover of the rest from an exact minimum vertex
cover; gates = sum(|A|+|B|) - 1. Measured with `lake env lean` (single process, nice 19):
9 vertices / 12 edges: 24 s, 2.9 GB peak; 42 vertices / 104 edges (118 gates): 9 s, 4.2 GB peak.
