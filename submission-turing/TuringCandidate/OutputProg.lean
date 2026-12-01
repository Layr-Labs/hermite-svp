import TuringCandidate.OutputFind
import TuringCandidate.OutputWrite
import TuringCandidate.Tables

/-!
# Selection and output: `outputS`

The last phase of the program: `findShortest` locates the first shortest entry of the final
table and `writeOutput` emits its canonical encoding.
-/

namespace HermiteSVP.Candidate

open Stmt HermiteSVP

set_option linter.unusedVariables false in
/-- Selection and output together. The proof gives the sharper bound
`V.length * (n * (40 * Nat.size X + 78) + 39) + n * (24 * Nat.size X + 35) + 20`.
(`hn` is not needed.) -/
theorem outputS_spec {n : ℕ} (hn : 0 < n) (V : List (Vec n)) (hV : V ≠ [])
    (X : ℕ) (hX : ∀ v ∈ V, ∀ i, (v i).natAbs ≤ X)
    (s : LState) (hc : Consts s n) (ht : TableState s V) :
    ∃ s' t, Exec procedures outputS s s' t ∧
      s'.out = s.out ++ (HermiteSVP.encodeOutput (shortest V)).map symBool ∧
      t ≤ 2000 * (n + 1) * (V.length + 1) * (Nat.size X + 2) := by
  change Run _ _ _
  unfold outputS
  rw [Run.seq_iff]
  refine (findShortest_spec V hV X hX s hc ht).mono ?_
  rintro s₁ t₁ ⟨hfr, ⟨e, he, hVe, hbp⟩, ht₁⟩
  obtain ⟨hz, h1, h2, hnn⟩ := hc
  have hc₁ : Consts s₁ n :=
    ⟨(hfr.get_eq (by decide)).trans hz, (hfr.get_eq (by decide)).trans h1,
      (hfr.get_eq (by decide)).trans h2, (hfr.get_eq (by decide)).trans hnn⟩
  have htab₁ : ∀ i : Fin n, s₁.mem R.tab (s₁.get R.bp + 2 * i) = shortest V i := by
    intro i
    rw [hfr.mem_eq (by decide), hbp, ← hVe, ← ht.2.2 e he i]
    congr 1
    ring
  have hX₁ : ∀ i, (shortest V i).natAbs ≤ X := hX _ (shortest_spec hV).1
  refine (writeOutput_spec (shortest V) X hX₁ s₁ hc₁ htab₁).mono ?_
  rintro s₂ t₂ ⟨ho, ht₂⟩
  refine ⟨by rw [ho, hfr.out_eq], ?_⟩
  refine (Nat.add_le_add ht₁ ht₂).trans ?_
  generalize V.length = b
  generalize Nat.size X = c
  have hsplit : 2000 * (n + 1) * (b + 1) * (c + 2) =
      b * (n * (40 * c + 78) + 39) + 11 + (n * (24 * c + 35) + 9) +
        (1960 * n * b * c + 3922 * n * b + 1976 * n * c + 3965 * n + 2000 * b * c + 3961 * b +
          2000 * c + 3980) := by ring
  rw [hsplit]
  exact Nat.le_add_right _ _

-- #print axioms outputS_spec
-- 'HermiteSVP.Candidate.outputS_spec' depends on axioms: [propext, Classical.choice, Quot.sound]

end HermiteSVP.Candidate
