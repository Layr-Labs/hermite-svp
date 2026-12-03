import RiscvCandidate.ProgramDivCall
import RiscvCandidate.ProgramMulCall
import RiscvCandidate.MainPrimitives
import RiscvCandidate.ExactDivPreWork

/-! Operand widths and cycle allowances by active swap index. -/
namespace HermiteSVP.RiscvCandidate

def gramDetBits (i : Nat) : Nat := 35 * i

/-- Determinant widths during a swap at `k`: `denBits` for `d_k`, `P` for `d_(k-1)`,
`N` for `d_(k+1)` and the rank width elsewhere. -/
def swapDetBits (k denBits P N i : Nat) : Nat :=
  if i = k then denBits else if i + 1 = k then P else if i = k + 1 then N else gramDetBits i

def swapCoefficientBits (k denBits P N column : Nat) : Nat :=
  (38 + swapDetBits k denBits P N column + swapDetBits k denBits P N (column+1)) / 2

def swapNumeratorBits (d a p b : Nat) : Nat := max (d + a) (p + b) + 1

def swapPreviousNumeratorBits (k denBits P N : Nat) : Nat :=
  swapNumeratorBits P (swapCoefficientBits k denBits P N k)
    (denBits-1) (swapCoefficientBits k denBits P N (k- 1))

def swapCurrentNumeratorBits (k denBits P N : Nat) : Nat :=
  swapNumeratorBits N (swapCoefficientBits k denBits P N (k- 1))
    (denBits-1) (swapCoefficientBits k denBits P N k)

def swapPivotDivisionBudget (k denBits : Nat) : Nat :=
  ExactDiv.exactDivBudget denBits denBits

def swapProductBudget (firstBits secondBits : Nat) : Nat :=
  ProgramMul.multiplicationCallBudget (firstBits / 32 + 1) (secondBits / 32 + 1)

def swapLaterPreviousBudget (k denBits P N : Nat) : Nat :=
  swapProductBudget P (swapCoefficientBits k denBits P N k) +
    swapProductBudget (denBits-1) (swapCoefficientBits k denBits P N (k- 1)) +
    ExactDiv.exactDivPreBudget denBits (swapCoefficientBits k denBits P N (k-1)) +
    MainExecution.addSubCallBudget (swapPreviousNumeratorBits k denBits P N) + 32

def swapLaterCurrentBudget (k denBits P N : Nat) : Nat :=
  swapProductBudget N (swapCoefficientBits k denBits P N (k- 1)) +
    swapProductBudget (denBits-1) (swapCoefficientBits k denBits P N k) +
    ExactDiv.exactDivPreBudget denBits (swapCoefficientBits k denBits P N k) +
    MainExecution.addSubCallBudget (swapCurrentNumeratorBits k denBits P N) + 32

def swapLaterCopyBudget (k denBits P N : Nat) : Nat :=
  MainExecution.copyCallBudget (swapCoefficientBits k denBits P N (k-1)) + 8

def swapPivotCopyBudget (denBits : Nat) : Nat :=
  2 * MainExecution.copyCallBudget denBits +
    MainExecution.copyCallBudget (denBits-1) + 4*10

def swapLaterIterationBudget (k denBits P N : Nat) : Nat :=
  swapLaterPreviousBudget k denBits P N + swapLaterCurrentBudget k denBits P N +
    swapLaterCopyBudget k denBits P N + 2

theorem swapCoefficientBits_mono {k denBits P N P' N' c : Nat} (hP : P ≤ P') (hN : N ≤ N') :
    swapCoefficientBits k denBits P N c ≤ swapCoefficientBits k denBits P' N' c := by
  unfold swapCoefficientBits swapDetBits
  apply Nat.div_le_div_right
  split_ifs <;> omega

theorem swapProductBudget_mono {a b a' b' : Nat} (ha : a ≤ a') (hb : b ≤ b') :
    swapProductBudget a b ≤ swapProductBudget a' b' :=
  ProgramMul.multiplicationCallBudget_mono (by have := Nat.div_le_div_right (c := 32) ha; omega)
    (by have := Nat.div_le_div_right (c := 32) hb; omega)

theorem exactDivPreBudget_mono_right {d q q' : Nat} (hq : q ≤ q') :
    ExactDiv.exactDivPreBudget d q ≤ ExactDiv.exactDivPreBudget d q' := by
  unfold ExactDiv.exactDivPreBudget
  exact ExactDiv.exactDivPreCycles_mono le_rfl (by have := Nat.div_le_div_right (c := 32) hq; omega)

theorem addSubCallBudget_mono' {a a' : Nat} (h : a ≤ a') :
    MainExecution.addSubCallBudget a ≤ MainExecution.addSubCallBudget a' := by
  unfold MainExecution.addSubCallBudget
  have := Nat.div_le_div_right (c := 32) h; omega

theorem copyCallBudget_mono' {a a' : Nat} (h : a ≤ a') :
    MainExecution.copyCallBudget a ≤ MainExecution.copyCallBudget a' := by
  unfold MainExecution.copyCallBudget
  have := Nat.div_le_div_right (c := 32) h; omega

theorem swapLaterIterationBudget_mono {k denBits P N P' N' : Nat} (hP : P ≤ P') (hN : N ≤ N') :
    swapLaterIterationBudget k denBits P N ≤ swapLaterIterationBudget k denBits P' N' := by
  have c0 := swapCoefficientBits_mono (k := k) (denBits := denBits) (c := k-1) hP hN
  have c1 := swapCoefficientBits_mono (k := k) (denBits := denBits) (c := k) hP hN
  have pn : swapPreviousNumeratorBits k denBits P N ≤ swapPreviousNumeratorBits k denBits P' N' := by
    unfold swapPreviousNumeratorBits swapNumeratorBits; omega
  have cn : swapCurrentNumeratorBits k denBits P N ≤ swapCurrentNumeratorBits k denBits P' N' := by
    unfold swapCurrentNumeratorBits swapNumeratorBits; omega
  unfold swapLaterIterationBudget swapLaterPreviousBudget swapLaterCurrentBudget swapLaterCopyBudget
  have := swapProductBudget_mono hP c1
  have := swapProductBudget_mono (le_refl (denBits-1)) c0
  have := swapProductBudget_mono hN c0
  have := swapProductBudget_mono (le_refl (denBits-1)) c1
  have := exactDivPreBudget_mono_right (d := denBits) c0
  have := exactDivPreBudget_mono_right (d := denBits) c1
  have := addSubCallBudget_mono' pn
  have := addSubCallBudget_mono' cn
  have := copyCallBudget_mono' c0
  omega

/-- The `j`-th sample of the split of `2b+1` determinant bits between `d_(k-1)` and `d_(k+1)`:
`d_(k-1)` has at most `16j+15` bits and `d_(k+1)` the rest. -/
def swapLaterSplitPoint (k denBits j : Nat) : Nat :=
  swapLaterIterationBudget k denBits (min (16*j+15) (min (gramDetBits (k-1)) (2*denBits+1)))
    (min (gramDetBits (k+1)) (2*denBits+1-16*j))

def swapLaterSplitMax (k denBits : Nat) : Nat → Nat
  | 0 => swapLaterSplitPoint k denBits 0
  | j+1 => max (swapLaterSplitMax k denBits j) (swapLaterSplitPoint k denBits (j+1))

theorem swapLaterSplitMax_ge (k denBits : Nat) {j m : Nat} (h : j ≤ m) :
    swapLaterSplitPoint k denBits j ≤ swapLaterSplitMax k denBits m := by
  induction m with
  | zero => rw [Nat.le_zero.mp h]; rfl
  | succ m ih =>
    unfold swapLaterSplitMax
    rcases Nat.lt_or_ge j (m+1) with lt|ge
    · exact (ih (by omega)).trans (le_max_left _ _)
    · rw [show j = m+1 by omega]; exact le_max_right _ _

/-- One later-row iteration of a swap, for the worst split of the determinant pair. -/
def swapLaterSplitBudget (k denBits : Nat) : Nat :=
  swapLaterSplitMax k denBits (min (gramDetBits (k-1)) (2*denBits+1) / 16)

theorem swapLaterSplit_le {k denBits P N : Nat} (pCap : P ≤ gramDetBits (k - 1))
    (nCap : N ≤ gramDetBits (k + 1)) (pair : P + N ≤ 2*denBits+1) :
    swapLaterIterationBudget k denBits P N ≤ swapLaterSplitBudget k denBits := by
  refine le_trans ?_ (swapLaterSplitMax_ge k denBits (j := P/16) ?_)
  · unfold swapLaterSplitPoint
    apply swapLaterIterationBudget_mono
    · have := Nat.div_add_mod P 16; have := Nat.mod_lt P (show 16 > 0 by decide); omega
    · have := Nat.div_mul_le_self P 16; omega
  · exact Nat.div_le_div_right (by omega)

/-- Exchange of the two basis rows (19-bit coordinates) and of the two
coefficient prefixes before column `k-1` (210-bit entries), both loop entries included. -/
def swapRowsBudget (n k : Nat) : Nat := 18 + 15 * n + 39 * (k - 1)

def swapContinuationBudget (n k denBits : Nat) : Nat :=
  swapPivotDivisionBudget k denBits + swapPivotCopyBudget denBits + swapRowsBudget n k + 6 + swapLaterSplitBudget k denBits * (n - (k + 1))

end HermiteSVP.RiscvCandidate
