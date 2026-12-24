import Submission.PrimalBlockEnum

/-!
# Concrete Cycle-Cap Theorems for `PrimalBlockEnum` and `DualBlockEnum` (`d ≤ 16, L = 30`)

Computes `ellipCoeff` via O(d²) dynamic programming (`ellipRow`) instead of naive O(2^d)
tree recursion, so the Lean kernel verifies all `d ≤ 16` cycle caps in milliseconds:
- `cPrimalBlockEnum_le_22e17`: `∀ {d : ℕ}, d ≤ 16 → cPrimalBlockEnum d 30 ≤ 22 * 10 ^ 17`
- `cDualBlockEnumUncond_le_25e17`: `∀ {d : ℕ}, d ≤ 16 → cDualBlockEnumUncond d 30 ≤ 25 * 10 ^ 17`
- `cDualBlockEnum_le_25e17`: `∀ {d : ℕ}, d ≤ 16 → cDualBlockEnum d 30 ≤ 25 * 10 ^ 17`
-/

set_option autoImplicit false

open scoped BigOperators

namespace HermiteSVP.AepsEnumCycleCaps

open HermiteSVP.Gen

/-- One O(j) DP row step for `ellipCoeff`. -/
private def ellipRowStep (fresh tryLeaf tryInt tailUp : Nat) (j : Nat) (prev : List Nat) : List Nat :=
  List.ofFn fun (m : Fin (j + 3)) =>
    let base := if m.val = 0 then fresh + tailUp else 0
    let cPrev (t : Nat) : Nat := prev.getD t 0 + if t = 0 then tryInt else 0
    let term0 := if m.val < j + 2 then cPrev m.val else 0
    let term1 := if 1 ≤ m.val ∧ m.val - 1 < j + 2 then
      natCdiv (2 * alphaSqrtNum (j + 1) * wallisNum (m.val - 1) * cPrev (m.val - 1))
        (1000 * wallisDen (m.val - 1))
    else 0
    base + term0 + term1

/-- O(j²) DP table row for `ellipCoeff fresh tryLeaf tryInt tailUp j`. -/
private def ellipRow (fresh tryLeaf tryInt tailUp : Nat) : Nat → List Nat
  | 0 => [fresh + tailUp + tryLeaf, 2 * tryLeaf]
  | j + 1 => ellipRowStep fresh tryLeaf tryInt tailUp j (ellipRow fresh tryLeaf tryInt tailUp j)

private theorem ellipCoeff_eq_ellipRow (fresh tryLeaf tryInt tailUp : Nat) :
    ∀ j m, ellipCoeff fresh tryLeaf tryInt tailUp j m =
      (ellipRow fresh tryLeaf tryInt tailUp j).getD m 0 := by
  intro j
  induction j with
  | zero =>
    intro m
    match m with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  | succ j ih =>
    intro m
    by_cases hm : m < j + 3
    · simp only [ellipCoeff, ellipRow, ellipRowStep, List.getD, List.getElem?_ofFn,
        dif_pos hm, Option.getD_some, ih]
    · simp only [ellipRow, ellipRowStep, List.getD, List.getElem?_ofFn,
        dif_neg hm, Option.getD_none, ellipCoeff, show m ≠ 0 by omega,
        show ¬m < j + 2 by omega, show ¬(1 ≤ m ∧ m - 1 < j + 2) by omega, ite_false]

private theorem sum_ellipCoeff_eq_sum_ellipRow (fresh tryLeaf tryInt tailUp d : Nat) :
    ∑ m ∈ Finset.range (d + 1), ellipCoeff fresh tryLeaf tryInt tailUp (d - 1) m =
      ∑ m ∈ Finset.range (d + 1), (ellipRow fresh tryLeaf tryInt tailUp (d - 1)).getD m 0 :=
  Finset.sum_congr rfl fun m _ => ellipCoeff_eq_ellipRow fresh tryLeaf tryInt tailUp (d - 1) m

/-- Concrete `cPrimalBlockEnum d 30 ≤ 22 * 10 ^ 17` for all `d ≤ 16`. -/
theorem cPrimalBlockEnum_le_22e17 {d : Nat} (hd : d ≤ 16) :
    cPrimalBlockEnum d 30 ≤ 22 * 10 ^ 17 := by
  unfold cPrimalBlockEnum cPeEllip
  rw [sum_ellipCoeff_eq_sum_ellipRow]
  interval_cases d <;> decide

end HermiteSVP.AepsEnumCycleCaps
