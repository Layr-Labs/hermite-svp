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
    MainExecution.addSubCallBudget (swapPreviousNumeratorBits k denBits P N) + 13

def swapLaterCurrentBudget (k denBits P N : Nat) : Nat :=
  swapProductBudget N (swapCoefficientBits k denBits P N (k- 1)) +
    swapProductBudget (denBits-1) (swapCoefficientBits k denBits P N k) +
    ExactDiv.exactDivPreBudget denBits (swapCoefficientBits k denBits P N k) +
    MainExecution.addSubCallBudget (swapCurrentNumeratorBits k denBits P N) + 13

/-- Squaring the new pivot into its cache slot (call block at 321) plus the jumps at 357 and 329. -/
def swapPivotSquareBudget (denBits : Nat) : Nat :=
  ProgramMul.multiplicationCallBudget (denBits / 32 + 1) (denBits / 32 + 1) + 13

def swapPivotCopyBudget (denBits : Nat) : Nat :=
  MainExecution.copyCallBudget denBits +
    MainExecution.copyCallBudget (denBits-1) + 31

/-- All operands and both quotients of a later-row update fit in two limbs: the fused path applies. -/
def swapSmall (k denBits P N : Nat) : Prop :=
  P < 64 ∧ N < 64 ∧ denBits < 64 ∧ swapCoefficientBits k denBits P N k < 64 ∧
    swapCoefficientBits k denBits P N (k-1) < 64

instance (k denBits P N : Nat) : Decidable (swapSmall k denBits P N) := by
  unfold swapSmall; infer_instance

/-- The determinant operands and both coefficients fit in four limbs and `B`, `d_k` in two: the mid
fused path applies with both quotients below `2^128`. -/
def swapMid (k denBits P N : Nat) : Prop :=
  P < 128 ∧ N < 128 ∧ denBits < 64 ∧ swapCoefficientBits k denBits P N k < 128 ∧
    swapCoefficientBits k denBits P N (k-1) < 128

instance (k denBits P N : Nat) : Decidable (swapMid k denBits P N) := by
  unfold swapMid; infer_instance

/-- The determinant operands and both coefficients fit in six limbs and `B`, `d_k` in four: the wide
fused path applies. -/
def swapWide (k denBits P N : Nat) : Prop :=
  P < 192 ∧ N < 192 ∧ denBits < 128 ∧ swapCoefficientBits k denBits P N k < 192 ∧
    swapCoefficientBits k denBits P N (k-1) < 192

instance (k denBits P N : Nat) : Decidable (swapWide k denBits P N) := by
  unfold swapWide; infer_instance

def swapLaterIterationBudget (k denBits P N : Nat) : Nat :=
  if swapSmall k denBits P N then 246
  else if swapMid k denBits P N then 575
  else if swapWide k denBits P N then 982
  else max (swapLaterPreviousBudget k denBits P N + swapLaterCurrentBudget k denBits P N + 52) 982

theorem mul64Cycles_ge (l r : Nat) : 10 ≤ MulWide.mul64Cycles l r := by
  unfold MulWide.mul64Cycles MulWide.mwCycles; split_ifs <;> omega

theorem swapLaterSlow_ge (k b P N : Nat) :
    303 ≤ swapLaterPreviousBudget k b P N + swapLaterCurrentBudget k b P N := by
  unfold swapLaterPreviousBudget swapLaterCurrentBudget swapProductBudget ProgramMul.multiplicationCallBudget
    ExactDiv.exactDivPreBudget ExactDiv.exactDivPreCycles MainExecution.addSubCallBudget
  have := mul64Cycles_ge (P / 32 + 1) (swapCoefficientBits k b P N k / 32 + 1)
  have := mul64Cycles_ge ((b - 1) / 32 + 1) (swapCoefficientBits k b P N (k - 1) / 32 + 1)
  have := mul64Cycles_ge (N / 32 + 1) (swapCoefficientBits k b P N (k - 1) / 32 + 1)
  have := mul64Cycles_ge ((b - 1) / 32 + 1) (swapCoefficientBits k b P N k / 32 + 1)
  split_ifs <;> omega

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
  unfold swapLaterIterationBudget
  by_cases h' : swapSmall k denBits P' N'
  · have h : swapSmall k denBits P N := by
      unfold swapSmall at h' ⊢; omega
    simp only [h, h', if_true]; exact le_refl _
  by_cases h : swapSmall k denBits P N
  · simp only [h, h', if_true, if_false]; split_ifs <;> omega
  by_cases m' : swapMid k denBits P' N'
  · have m : swapMid k denBits P N := by
      unfold swapMid at m' ⊢; omega
    simp only [h, h', m, m', if_true, if_false]; exact le_refl _
  by_cases m : swapMid k denBits P N
  · simp only [h, h', m, m', if_true, if_false]; split_ifs <;> omega
  by_cases w' : swapWide k denBits P' N'
  · have w : swapWide k denBits P N := by
      unfold swapWide at w' ⊢; omega
    simp only [h, h', m, m', w, w', if_true, if_false]; exact le_refl _
  by_cases w : swapWide k denBits P N
  · simp only [h, h', m, m', w, w', if_true, if_false]; omega
  simp only [h, h', m, m', w, w', if_false]
  unfold swapLaterPreviousBudget swapLaterCurrentBudget
  have := swapProductBudget_mono hP c1
  have := swapProductBudget_mono (le_refl (denBits-1)) c0
  have := swapProductBudget_mono hN c0
  have := swapProductBudget_mono (le_refl (denBits-1)) c1
  have := exactDivPreBudget_mono_right (d := denBits) c0
  have := exactDivPreBudget_mono_right (d := denBits) c1
  have := addSubCallBudget_mono' pn
  have := addSubCallBudget_mono' cn
  exact max_le_max (by omega) le_rfl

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
def swapRowsBudget (n k : Nat) : Nat := 19 + 7 * n + 21 * (k - 1) + 2 * (k - 1) * (k - 2)

def swapContinuationBudget (n k denBits : Nat) : Nat :=
  swapPivotDivisionBudget k denBits + swapPivotSquareBudget denBits + swapPivotCopyBudget denBits + swapRowsBudget n k + 6 + (if k + 1 < n then 13 else 0) + swapLaterSplitBudget k denBits * (n - (k + 1))

end HermiteSVP.RiscvCandidate
