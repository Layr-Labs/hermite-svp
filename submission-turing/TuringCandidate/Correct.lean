import TuringCandidate.Voronoi
import TuringCandidate.Encoding

/-!
# The abstract algorithm meets the challenge's lattice guarantee

With `J ≥ 8 ℓ²`, where `ℓ` is the length of the encoded input, the vector
`algoVec (colsOf B) J` is a shortest nonzero vector of the column lattice of
`B`, and therefore a `ShortVector` by Minkowski's theorem.
-/

namespace HermiteSVP.Candidate

/-- The tower height the machine uses: `8 ℓ²`. -/
def towerHeight {n : ℕ} (B : HermiteSVP.Basis n) : ℕ :=
  8 * (HermiteSVP.encodeInput B).length ^ 2

theorem algoVec_shortVector {n : ℕ} (hn : 0 < n) (B : HermiteSVP.Basis n) (hdet : B.det ≠ 0)
    (J : ℕ) (hJ : 8 * (HermiteSVP.encodeInput B).length ^ 2 ≤ J) :
    HermiteSVP.ShortVector B (algoVec (colsOf B) J) := by
  obtain ⟨hmem, hne, hmin⟩ :=
    algoVec_shortest (cols := colsOf B) (J := J) hn (indep_colsOf B hdet) (far_colsOf B hdet J hJ)
  exact shortVector_of_shortest hn B hdet _ hmem hne hmin

/-- The vector the submitted program is designed to output. -/
def answer {n : ℕ} (B : HermiteSVP.Basis n) : HermiteSVP.Vector n :=
  algoVec (colsOf B) (towerHeight B)

theorem answer_shortVector {n : ℕ} (hn : 0 < n) (B : HermiteSVP.Basis n) (hdet : B.det ≠ 0) :
    HermiteSVP.ShortVector B (answer B) :=
  algoVec_shortVector hn B hdet _ le_rfl

end HermiteSVP.Candidate
