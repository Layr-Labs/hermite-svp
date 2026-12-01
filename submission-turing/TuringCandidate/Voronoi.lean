import TuringCandidate.VoronoiLemma
import TuringCandidate.VoronoiSlicer
import TuringCandidate.Tables

/-!
# Correctness of the abstract algorithm (umbrella file)

* `TuringCandidate.VoronoiLemma`: `voronoi_lemma`, `stepAt_norm_le`, `stage_spec`.
* `TuringCandidate.VoronoiSlicer`: `slicer_spec`, `slicer_min`.
* `TuringCandidate.Tables`: `newTable_tower`, `newTable_base`, `tableUpTo_isTable`,
  `tableUpTo_length`, `algoVec_shortest`.
-/

-- Axiom audit (each prints `[propext, Classical.choice, Quot.sound]`):
-- #print axioms HermiteSVP.Candidate.algoVec_shortest
-- #print axioms HermiteSVP.Candidate.slicer_spec
-- #print axioms HermiteSVP.Candidate.stage_spec
-- #print axioms HermiteSVP.Candidate.tableUpTo_isTable
