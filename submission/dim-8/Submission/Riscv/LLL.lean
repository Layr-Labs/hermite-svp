import Submission.Riscv.LLLSwap

/-!
# Full Verification of Fast Native `dim-8` Exact-Integer `(5/6)`-LLL (PC 0..256)

Verifies:
1. Exact per-step & potential cycle accounting (`srStepCyc`, `srLoopCyc`, `stepCyc`, `lllPotCyc`)
   proving `lllPotCyc k 1 maxSwapsFor ≤ 2_235_000_000` for all `k ≤ 8`.
2. Size-reduction loop (`sr_b_loop`, unified `sr_l_loop` for `l = 0..j`, `sr_j_step`, `sr_loop_aux`, PC 13..62).
3. `(5/6)`-Lovász check (`lovasz_check_spec`, PC 62..113) preserving `T0 = dnext*dprev + lam^2`
   for the `O(k)` incremental swap update (`lll_swap_and_update_spec`, PC 114..239).
4. Outer LLL loop (`lll_outer_step`, `lll_loop_spec`, PC 11..245) using per-index swap tracking
   `sw t ≤ maxSwapsFor t = 149 * t`.
5. Entry initialization (`PC 0..10`), output writeback (`PC 245..256 → PC_exact_svp = 593`),
   and end-to-end deterministic theorem `lll_to_exact_svp` within `2_255_000_000` cycles!
-/

namespace HermiteSVP.LLL.Main

open HermiteSVP HermiteSVP.Riscv RiscvZkvm.Rv64 HermiteSVP.LLL.Code HermiteSVP.LLL.RiscvCore
open HermiteSVP.LLL.Math HermiteSVP.LLL.BigInt HermiteSVP.LLL.Bareiss
open scoped BigOperators

/-! ## 0. Exact Per-Index Cycle Potential Accounting -/

/-- Exact cycle bound for one `(m, j)` size-reduction step (`PC 13..61`). -/
def srStepCyc (m j : Nat) : Nat :=
  let E := 21 + 20 * (m - 1) + (m - 1 - j)
  rdivCycles (ceilDiv64 (39 * (j + 1) + E + 2)) (ceilDiv64 (39 * (j + 1) + 1)) +
    200 + (j + 1) * 1400

/-- Exact cycle bound for remaining `cnt` size-reduction steps (`j = cnt-1 .. 0`, `PC 13..62`). -/
def srLoopCyc (m cnt : Nat) : Nat :=
  (∑ j ∈ Finset.range cnt, srStepCyc m j) + 1

/-- Exact cycle bound for one outer LLL step (size reduction + Lovász check + branch overhead). -/
def stepCyc (m : Nat) : Nat :=
  srLoopCyc m m + 7200

/-- Exact remaining-work potential at index `m` with per-index remaining swap budget `rem : Nat → Nat`. -/
def lllPotCyc (k m : Nat) (rem : Nat → Nat) : Nat :=
  (∑ j ∈ Finset.Ico m k, stepCyc j) +
  ∑ j ∈ Finset.Ico 1 k, rem j * (swapCyc k j + stepCyc j + if 2 ≤ j then stepCyc (j - 1) else 0)

lemma srLoopCyc_zero (m : Nat) : srLoopCyc m 0 = 1 := by
  simp [srLoopCyc]

lemma srLoopCyc_succ (m cnt : Nat) :
    srLoopCyc m (cnt + 1) = srStepCyc m cnt + srLoopCyc m cnt := by
  simp only [srLoopCyc, Finset.sum_range_succ]; omega

lemma lllPotCyc_advance {k m : Nat} (hmk : m < k) (rem : Nat → Nat) :
    lllPotCyc k m rem = stepCyc m + lllPotCyc k (m + 1) rem := by
  unfold lllPotCyc
  rw [Finset.sum_eq_sum_Ico_succ_bot hmk]
  omega

lemma lllPotCyc_swap {k m : Nat} (hm1 : 1 ≤ m) (hmk : m < k) (rem : Nat → Nat) (hrem : 1 ≤ rem m) :
    let rem' : Nat → Nat := fun t => if t = m then rem m - 1 else rem t
    let m' : Nat := if m = 1 then 1 else m - 1
    lllPotCyc k m rem = stepCyc m + swapCyc k m + lllPotCyc k m' rem' := by
  intro rem' m'
  unfold lllPotCyc
  have h1 : (∑ j ∈ Finset.Ico m' k, stepCyc j) =
      (if 2 ≤ m then stepCyc (m - 1) else 0) + ∑ j ∈ Finset.Ico m k, stepCyc j := by
    by_cases hm_eq : m = 1
    · simp only [m', hm_eq, ite_true, show ¬ (2 ≤ 1) by decide, ite_false, Nat.zero_add]
    · have hm2 : 2 ≤ m := by omega
      simp only [m', hm_eq, ite_false, hm2, ite_true]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : m - 1 < k), Nat.sub_add_cancel hm1]
  have hmem : m ∈ Finset.Ico 1 k := Finset.mem_Ico.mpr ⟨hm1, hmk⟩
  have h2 : (∑ j ∈ Finset.Ico 1 k, rem j * (swapCyc k j + stepCyc j + if 2 ≤ j then stepCyc (j - 1) else 0)) =
      (swapCyc k m + stepCyc m + if 2 ≤ m then stepCyc (m - 1) else 0) +
      (∑ j ∈ Finset.Ico 1 k, rem' j * (swapCyc k j + stepCyc j + if 2 ≤ j then stepCyc (j - 1) else 0)) := by
    rw [← Finset.add_sum_erase _ _ hmem,
        ← Finset.add_sum_erase (Finset.Ico 1 k)
          (fun j => rem' j * (swapCyc k j + stepCyc j + if 2 ≤ j then stepCyc (j - 1) else 0)) hmem]
    have hrest : (∑ j ∈ (Finset.Ico 1 k).erase m,
          rem j * (swapCyc k j + stepCyc j + if 2 ≤ j then stepCyc (j - 1) else 0)) =
        ∑ j ∈ (Finset.Ico 1 k).erase m,
          rem' j * (swapCyc k j + stepCyc j + if 2 ≤ j then stepCyc (j - 1) else 0) := by
      apply Finset.sum_congr rfl; intro j hj
      have hne : j ≠ m := (Finset.mem_erase.mp hj).1
      simp [rem', hne]
    rw [hrest]
    have hhead : rem m * (swapCyc k m + stepCyc m + if 2 ≤ m then stepCyc (m - 1) else 0) =
        (swapCyc k m + stepCyc m + if 2 ≤ m then stepCyc (m - 1) else 0) +
        rem' m * (swapCyc k m + stepCyc m + if 2 ≤ m then stepCyc (m - 1) else 0) := by
      simp only [rem', ite_true]
      have hsub : rem m = (rem m - 1) + 1 := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega
  omega

lemma lllPotCyc_init_le {k : Nat} (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    lllPotCyc k 1 maxSwapsFor ≤ 2235000000 := by
  interval_cases k <;> decide

/-! ## Helper Lemmas -/

private lemma fits9_neg_of_two_abs_add_pos {a d : Int} (hd : 0 < d) (h : Fits9 (2 * |a| + d)) :
    Fits9 (-a) := by
  have habs : |a| < (2 : Int) ^ 575 := by
    have h1 : |a| ≤ 2 * |a| := le_mul_of_one_le_left (abs_nonneg a) (by norm_num)
    have h2 : 2 * |a| < 2 * |a| + d := lt_add_of_pos_right _ hd
    exact lt_of_le_of_lt h1 (lt_trans h2 h.2)
  exact fits9_of_abs_lt (by rwa [abs_neg])

private lemma abs_mu_le_half_iff {k : Nat} (B : Basis k) (hdet : B.det ≠ 0)
    {i j : Fin k} (hji : j.val < i.val) :
    2 * |bareissFinal B i j| ≤ gramDet B (j.val + 1) ↔ |mu B i j| ≤ 1 / 2 := by
  have hlam : (bareissFinal B i j : ℝ) = (gramDet B (j.val + 1) : ℝ) * mu B i j := by
    rw [bareissFinal_lower B hji.le, bareissInt_mu B hdet i j]
  have hdpos : (0 : ℝ) < (gramDet B (j.val + 1) : ℝ) := by
    exact_mod_cast gramDet_pos B hdet (by omega)
  constructor
  · intro h
    have hR : (2 : ℝ) * |(bareissFinal B i j : ℝ)| ≤ (gramDet B (j.val + 1) : ℝ) := by
      exact_mod_cast h
    rw [hlam, abs_mul, abs_of_pos hdpos] at hR
    nlinarith
  · intro h
    have hR : (2 : ℝ) * |(bareissFinal B i j : ℝ)| ≤ (gramDet B (j.val + 1) : ℝ) := by
      rw [hlam, abs_mul, abs_of_pos hdpos]; nlinarith
    exact_mod_cast hR

private lemma bareissFinal_swapCols_prefix {k : Nat} (B : Basis k) {m : Nat} (hm1 : 1 ≤ m) (hmk : m < k)
    {i j : Fin k} (hi : i.val < m - 1) (hj : j.val ≤ i.val) :
    let m1 : Fin k := ⟨m - 1, by omega⟩
    let m2 : Fin k := ⟨m, hmk⟩
    bareissFinal (swapCols B m1 m2) i j = bareissFinal B i j := by
  intro m1 m2
  rw [bareissFinal_lower _ hj, bareissFinal_lower _ hj]
  simp only [bareissInt, show j.val ≤ k by omega, dite_true]
  congr 1; ext r c
  simp only [borderedGram, swapCols]
  apply Finset.sum_congr rfl; intro t _
  have hcol : ∀ x : Fin k, x.val < m - 1 →
      (if x = m1 then B t m2 else if x = m2 then B t m1 else B t x) = B t x := by
    intro x hx
    have h1 : x ≠ m1 := fun h => by subst h; dsimp [m1] at hx; omega
    have h2 : x ≠ m2 := fun h => by subst h; dsimp [m2] at hx; omega
    simp [h1, h2]
  have hr : (if hr : r.val < j.val then (⟨r.val, by omega⟩ : Fin k) else i).val < m - 1 := by
    split
    · dsimp only; omega
    · omega
  have hc : (if hc : c.val < j.val then (⟨c.val, by omega⟩ : Fin k) else j).val < m - 1 := by
    split
    · dsimp only; omega
    · omega
  rw [hcol _ hr, hcol _ hc]

private lemma gramDet_swapCols_prefix {k : Nat} (B : Basis k) {m : Nat} (hm1 : 1 ≤ m) (hmk : m < k)
    {t : Nat} (ht : t ≤ m - 1) :
    let m1 : Fin k := ⟨m - 1, by omega⟩
    let m2 : Fin k := ⟨m, hmk⟩
    gramDet (swapCols B m1 m2) t = gramDet B t := by
  intro m1 m2
  simp only [gramDet, show t ≤ k by omega, dite_true]
  congr 1; ext r c
  simp only [gramMatrix, swapCols]
  apply Finset.sum_congr rfl; intro u _
  have hcol : ∀ x : Fin k, x.val < m - 1 →
      (if x = m1 then B u m2 else if x = m2 then B u m1 else B u x) = B u x := by
    intro x hx
    have h1 : x ≠ m1 := fun h => by subst h; dsimp [m1] at hx; omega
    have h2 : x ≠ m2 := fun h => by subst h; dsimp [m2] at hx; omega
    simp [h1, h2]
  rw [hcol ⟨r.val, by omega⟩ (by dsimp; omega), hcol ⟨c.val, by omega⟩ (by dsimp; omega)]

/-! ## 1. Size-Reduction Sub-Loops (`sr_b_loop`, `sr_l_loop`, `sr_j_step`, `sr_loop_aux`) -/

/-- One row update in `sr_b_loop` (PC 26..40): `B[r, m] := B[r, m] - q * B[r, j]` mod `2^64`. -/
private lemma sr_b_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} {m j r : Nat} {q : Int}
    (hjm : j < m) (hmk : m < k) (hr : r < k)
    {s : State}
    (hB_r : s.getMem (BitVec.ofNat 64 (bAddr k r m)) = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨m, hmk⟩))
    (hB_j : s.getMem (BitVec.ofNat 64 (bAddr k r j)) = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨j, by omega⟩))
    (hpc : s.pc = pcAddr 26)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8))
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 m)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 j)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 r)
    (hs8 : s.getReg .x24 = BitVec.ofInt 64 q) :
    ∃ t : State,
      RunsLe regions s t 17 ∧
      t.pc = pcAddr 26 ∧
      RegsEqOutside [.x5, .x6, .x7, .x10, .x22, .x28] s t ∧
      MemEqOnScratch env s t ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 (bAddr k r m) → t.getMem a = s.getMem a) ∧
      t.getMem (BitVec.ofNat 64 (bAddr k r m)) =
        BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨m, hmk⟩ - q * B ⟨r, hr⟩ ⟨j, by omega⟩) ∧
      t.getReg .x22 = BitVec.ofNat 64 (r + 1) := by
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb := env.scratch_base_eq
  have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_26
    (by rw [hs6, hs1]; exact bge_lt_false (by omega) (by omega) hr)
  set s1 := s.setPC (pcAddr 27)
  have h1 := step_MUL (regions := regions) (s := s1) (by decide) rfl decode_27
  set s2 := (s1.setReg .x5 (s1.getReg .x22 * s1.getReg .x9)).setPC (pcAddr 28)
  have h2 := step_SLLI (regions := regions) (s := s2) (by decide) rfl decode_28
  set s3 := (s2.setReg .x5 (s2.getReg .x5 <<< (3 : Nat))).setPC (pcAddr 29)
  have h3 := step_ADD (regions := regions) (s := s3) (by decide) rfl decode_29
  set s4 := (s3.setReg .x5 (s3.getReg .x18 + s3.getReg .x5)).setPC (pcAddr 30)
  have h4 := step_SLLI (regions := regions) (s := s4) (by decide) rfl decode_30
  set s5 := (s4.setReg .x6 (s4.getReg .x21 <<< (3 : Nat))).setPC (pcAddr 31)
  have h5 := step_ADD (regions := regions) (s := s5) (by decide) rfl decode_31
  set s6 := (s5.setReg .x6 (s5.getReg .x5 + s5.getReg .x6)).setPC (pcAddr 32)
  have h6 := step_SLLI (regions := regions) (s := s6) (by decide) rfl decode_32
  set s7 := (s6.setReg .x7 (s6.getReg .x20 <<< (3 : Nat))).setPC (pcAddr 33)
  have h7 := step_ADD (regions := regions) (s := s7) (by decide) rfl decode_33
  set s8 := (s7.setReg .x7 (s7.getReg .x5 + s7.getReg .x7)).setPC (pcAddr 34)
  have hs8_x6 : s8.getReg .x6 = BitVec.ofNat 64 (bAddr k r j) := by
    simp only [s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true,
      hs1, hs2, hs5, hs6]
    exact bAddr_calc hk8 hr (by omega)
  have hs8_x7 : s8.getReg .x7 = BitVec.ofNat 64 (bAddr k r m) := by
    simp only [s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true,
      hs1, hs2, hs4, hs6]
    exact bAddr_calc hk8 hr hmk
  have hidxJ : r * k + j < k * k := by
    have h1' : (r + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    have h2' : r * k + k = (r + 1) * k := by rw [Nat.succ_mul]
    omega
  have hidxM : r * k + m < k * k := by
    have h1' : (r + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    have h2' : r * k + k = (r + 1) * k := by rw [Nat.succ_mul]
    omega
  have hk2 : k * k ≤ 64 := Nat.mul_le_mul hk8 hk8
  have haccJ := env.b_access hr (by omega : j < k) false
  have haccMr := env.b_access hr hmk false
  have haccMw := env.b_access hr hmk true
  have haddrJ : s8.getReg .x6 + signExtend12 0 = BitVec.ofNat 64 (bAddr k r j) := by
    rw [hs8_x6]; exact addr_add_zero (bAddr k r j) (by unfold bAddr DIMENSION_INPUT_BASE; omega)
  have h8 := step_LD (regions := regions) (s := s8) (by decide) rfl decode_34
    (by rw [haddrJ]; exact haccJ.2.1) (by rw [haddrJ]; exact haccJ.2.2.1) (by rw [haddrJ]; exact haccJ.2.2.2)
  set s9 := (s8.setReg .x28 (s8.getMem (s8.getReg .x6 + signExtend12 0))).setPC (pcAddr 35)
  have haddrM9 : s9.getReg .x7 + signExtend12 0 = BitVec.ofNat 64 (bAddr k r m) := by
    simp only [s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs8_x7]
    exact addr_add_zero (bAddr k r m) (by unfold bAddr DIMENSION_INPUT_BASE; omega)
  have h9 := step_LD (regions := regions) (s := s9) (by decide) rfl decode_35
    (by rw [haddrM9]; exact haccMr.2.1) (by rw [haddrM9]; exact haccMr.2.2.1) (by rw [haddrM9]; exact haccMr.2.2.2)
  set s10 := (s9.setReg .x10 (s9.getMem (s9.getReg .x7 + signExtend12 0))).setPC (pcAddr 36)
  have h10 := step_MUL (regions := regions) (s := s10) (by decide) rfl decode_36
  set s11 := (s10.setReg .x28 (s10.getReg .x24 * s10.getReg .x28)).setPC (pcAddr 37)
  have h11 := step_SUB (regions := regions) (s := s11) (by decide) rfl decode_37
  set s12 := (s11.setReg .x10 (s11.getReg .x10 - s11.getReg .x28)).setPC (pcAddr 38)
  have haddrM12 : s12.getReg .x7 + signExtend12 0 = BitVec.ofNat 64 (bAddr k r m) := by
    simp only [s12, s11, s10, s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs8_x7]
    exact addr_add_zero (bAddr k r m) (by unfold bAddr DIMENSION_INPUT_BASE; omega)
  have h12 := step_SD (regions := regions) (s := s12) (by decide) rfl decode_38
    (by rw [haddrM12]; exact haccMw.2.1) (by rw [haddrM12]; exact haccMw.2.2.1) (by rw [haddrM12]; exact haccMw.2.2.2)
  set s13 := (s12.setMem (s12.getReg .x7 + signExtend12 0) (s12.getReg .x10)).setPC (pcAddr 39)
  have h13 := step_ADDI (regions := regions) (s := s13) (by decide) rfl decode_39
  set s14 := (s13.setReg .x22 (s13.getReg .x22 + signExtend12 1)).setPC (pcAddr 40)
  have h14 := step_JAL (regions := regions) (s := s14) (target := 26) (by decide) (by decide) rfl decode_40 (by decide)
  set t := (s14.setReg .x0 (pcAddr 41)).setPC (pcAddr 26)
  have ht_eq : t = s14.setPC (pcAddr 26) := rfl
  have hreg : RegsEqOutside [.x5, .x6, .x7, .x10, .x22, .x28] s t := by
    intro reg hreg
    have h5' : reg ≠ .x5 := fun h => hreg (by subst h; decide)
    have h6' : reg ≠ .x6 := fun h => hreg (by subst h; decide)
    have h7' : reg ≠ .x7 := fun h => hreg (by subst h; decide)
    have h10' : reg ≠ .x10 := fun h => hreg (by subst h; decide)
    have h22' : reg ≠ .x22 := fun h => hreg (by subst h; decide)
    have h28' : reg ≠ .x28 := fun h => hreg (by subst h; decide)
    simp only [ht_eq, getReg_setPC, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
      getReg_setMem, getReg_setReg_ne _ _ h22', getReg_setReg_ne _ _ h10', getReg_setReg_ne _ _ h28',
      getReg_setReg_ne _ _ h7', getReg_setReg_ne _ _ h6', getReg_setReg_ne _ _ h5']
  have hmem_ne : ∀ a : Word, a ≠ BitVec.ofNat 64 (bAddr k r m) → t.getMem a = s.getMem a := by
    intro a hne
    rw [ht_eq, getMem_setPC]
    simp only [s14, s13, getMem_setPC, getMem_setReg]
    rw [haddrM12, getMem_setMem_ne _ _ hne]
    simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
  have hmem_scr : MemEqOnScratch env s t := by
    intro a ha
    apply hmem_ne
    intro heq
    have hnat : a.toNat = bAddr k r m := by rw [heq]; exact haccMw.1
    unfold bAddr at hnat; omega
  have hmem_eq : t.getMem (BitVec.ofNat 64 (bAddr k r m)) =
      BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨m, hmk⟩ - q * B ⟨r, hr⟩ ⟨j, by omega⟩) := by
    rw [ht_eq, getMem_setPC]
    simp only [s14, s13, getMem_setPC, getMem_setReg]
    rw [haddrM12, getMem_setMem_self]
    have h10_28 : s10.getReg .x28 = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨j, by omega⟩) := by
      simp only [s10, s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, haddrJ]
      simp only [s8, s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
      exact hB_j
    have h10_24 : s10.getReg .x24 = BitVec.ofInt 64 q := by
      simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs8]
    have h10_10 : s10.getReg .x10 = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨m, hmk⟩) := by
      simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, haddrM9]
      simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
      exact hB_r
    simp only [s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, h10_28, h10_24, h10_10]
    rw [sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_mul]; exact BitVec.sub_eq_add_neg _ _
  have ht_x22 : t.getReg .x22 = BitVec.ofNat 64 (r + 1) := by
    simp only [ht_eq, getReg_setPC, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
      getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs6]
    exact bv_add_one (by omega)
  have hruns := (((((((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).trans h11).trans h12).trans h13).trans h14
  exact ⟨t, hruns.weaken (by omega), rfl, hreg, hmem_scr, hmem_ne, hmem_eq, ht_x22⟩

/-- Full `sr_b_loop` (PC 26..41): replaces column `m` with `b_m - q * b_j` in memory. -/
private lemma sr_b_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} {m j : Nat} {q : Int} (hjm : j < m) (hmk : m < k) :
    ∀ (rem : Nat), rem ≤ k → ∀ (s : State),
      (∀ (r c : Fin k), s.getMem (BitVec.ofNat 64 (bAddr k r.val c.val)) =
        BitVec.ofInt 64 (if r.val < k - rem then sizeReduceCol B ⟨m, hmk⟩ ⟨j, by omega⟩ q r c else B r c)) →
      s.pc = pcAddr 26 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) →
      s.getReg .x20 = BitVec.ofNat 64 m →
      s.getReg .x21 = BitVec.ofNat 64 j →
      s.getReg .x22 = BitVec.ofNat 64 (k - rem) →
      s.getReg .x24 = BitVec.ofInt 64 q →
      ∃ t : State,
        RunsLe regions s t (17 * rem + 1) ∧
        t.pc = pcAddr 41 ∧
        RegsEqOutside [.x5, .x6, .x7, .x10, .x22, .x28] s t ∧
        MemEqOnScratch env s t ∧
        HoldsBasis t (sizeReduceCol B ⟨m, hmk⟩ ⟨j, by omega⟩ q) := by
  intro rem
  induction rem with
  | zero =>
    intro _ s hB hpc hs1 _ _ _ hs6 _
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 41) (by decide) (by decide) hpc decode_26 (by decide)
      (by rw [hs6, hs1]; simp only [Nat.sub_zero]; exact bge_ge_true (by omega) (by omega) le_rfl)
    refine ⟨s.setPC (pcAddr 41), h0.weaken (by omega), rfl,
      (RegsEqOutside.refl _ _).setPC_right, MemEqOnScratch.refl env s, ?_⟩
    intro r c; have h1 := hB r c; simp only [Nat.sub_zero, r.isLt, ite_true] at h1; exact h1
  | succ rem' ih =>
    intro hrem s hB hpc hs1 hs2 hs4 hs5 hs6 hs8
    set r := k - (rem' + 1)
    have hr : r < k := by omega
    have hBr : s.getMem (BitVec.ofNat 64 (bAddr k r m)) = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨m, hmk⟩) := by
      have h1 := hB ⟨r, hr⟩ ⟨m, hmk⟩; simp only [show ¬ (r < r) by omega, ite_false] at h1; exact h1
    have hBj : s.getMem (BitVec.ofNat 64 (bAddr k r j)) = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨j, by omega⟩) := by
      have h1 := hB ⟨r, hr⟩ ⟨j, by omega⟩; simp only [show ¬ (r < r) by omega, ite_false] at h1; exact h1
    obtain ⟨s1, hstep, hpc1, hreg1, hscr1, hne1, heq1, hx22_1⟩ :=
      sr_b_step env hjm hmk hr hBr hBj hpc hs1 hs2 hs4 hs5 hs6 hs8
    have hB1 : ∀ (r' c' : Fin k), s1.getMem (BitVec.ofNat 64 (bAddr k r'.val c'.val)) =
        BitVec.ofInt 64 (if r'.val < k - rem' then sizeReduceCol B ⟨m, hmk⟩ ⟨j, by omega⟩ q r' c' else B r' c') := by
      intro r' c'
      by_cases hrc : r'.val = r ∧ c'.val = m
      · have hre : r' = ⟨r, hr⟩ := Fin.ext hrc.1; have hce : c' = ⟨m, hmk⟩ := Fin.ext hrc.2
        rw [hre, hce, heq1, if_pos (by omega)]; simp [sizeReduceCol]
      · have haddr_ne : BitVec.ofNat 64 (bAddr k r'.val c'.val) ≠ BitVec.ofNat 64 (bAddr k r m) := by
          have ha1 := (env.b_access r'.isLt c'.isLt false).1
          have ha2 := (env.b_access hr hmk false).1
          apply word_ne_of_toNat_ne; unfold bAddr; rw [ha1, ha2]
          have hne_idx : r'.val * k + c'.val ≠ r * k + m := by
            intro heq
            have hdiv1 : (r'.val * k + c'.val) / k = r'.val := by
              rw [Nat.mul_comm, Nat.mul_add_div env.hk0, Nat.div_eq_of_lt c'.isLt, Nat.add_zero]
            have hdiv2 : (r * k + m) / k = r := by
              rw [Nat.mul_comm, Nat.mul_add_div env.hk0, Nat.div_eq_of_lt hmk, Nat.add_zero]
            have hr_eq : r'.val = r := by rw [← hdiv1, heq, hdiv2]
            have hc_eq : c'.val = m := by rw [hr_eq] at heq; omega
            exact hrc ⟨hr_eq, hc_eq⟩
          omega
        rw [hne1 _ haddr_ne, hB r' c']
        by_cases hlt : r'.val < r
        · rw [if_pos hlt, if_pos (by omega)]
        · by_cases heq : r'.val = r
          · rw [if_neg hlt, if_pos (by omega)]
            have hcm : c' ≠ ⟨m, hmk⟩ := fun hc => hrc ⟨heq, congrArg Fin.val hc⟩
            simp [sizeReduceCol, hcm]
          · rw [if_neg hlt, if_neg (by omega)]
    have hx22_1' : s1.getReg .x22 = BitVec.ofNat 64 (k - rem') := by
      rw [hx22_1]; exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨t, hrest, hpc_t, hreg_t, hscr_t, hBt⟩ :=
      ih (by omega) s1 hB1 hpc1 (by rw [hreg1 .x9 (by decide), hs1])
        (by rw [hreg1 .x18 (by decide), hs2]) (by rw [hreg1 .x20 (by decide), hs4])
        (by rw [hreg1 .x21 (by decide), hs5]) hx22_1' (by rw [hreg1 .x24 (by decide), hs8])
    exact ⟨t, (hstep.trans hrest).weaken (by omega), hpc_t, hreg1.trans hreg_t, hscr1.trans hscr_t, hBt⟩

/-- One step of unified `sr_l_loop` (PC 42..59): for `0 ≤ l ≤ j`, updates `M[m, l] := M[m, l] - T0 * M[j, l]`. -/
private lemma sr_l_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {m j l : Nat} {q v_jl v_ml : Int}
    (hlj : l ≤ j) (hjm : j < m) (hmk : m < k)
    (hf_mul : Fits9 (q * v_jl)) (hf_sub : Fits9 (v_ml - q * v_jl))
    {s : State}
    (hpc : s.pc = pcAddr 42)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 m)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 j)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 l)
    (ht0 : readBigS s (tSlot regions.scratch.1 0) = q)
    (hmjl : readBigS s (mSlot regions.scratch.1 j l) = v_jl)
    (hmml : readBigS s (mSlot regions.scratch.1 m l) = v_ml) :
    ∃ t : State,
      RunsLe regions s t 1400 ∧
      t.pc = pcAddr 42 ∧
      RegsEqOutside ClobLLL s t ∧
      MemEqOutsideSlots [tSlot regions.scratch.1 1, mSlot regions.scratch.1 m l] s t ∧
      t.getReg .x21 = BitVec.ofNat 64 j ∧
      t.getReg .x22 = BitVec.ofNat 64 (l + 1) ∧
      readBigS t (mSlot regions.scratch.1 m l) = v_ml - q * v_jl := by
  set sb := regions.scratch.1
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb_lt := env.scratch_end_lt
  have htri_ml := Bareiss.triIdx_lt_36 (show m < 8 by omega) (by omega : l ≤ m)
  -- PC 42..49: T1 := T0 * M[j, l]
  have h0 := step_BLT_notTaken (regions := regions) (s := s) (by decide) hpc decode_42
    (by rw [hs5, hs6]; exact bge_ge_true (by omega) (by omega) hlj)
  set s1 := s.setPC (pcAddr 43)
  have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_43
  set s2 := (s1.setReg .x10 (s1.getReg .x8 + signExtend12 72)).setPC (pcAddr 44)
  have h2 := step_ADDI (regions := regions) (s := s2) (by decide) rfl decode_44
  set s3 := (s2.setReg .x11 (s2.getReg .x8 + signExtend12 0)).setPC (pcAddr 45)
  have hs3_s0 : s3.getReg .x8 = BitVec.ofNat 64 sb := by simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs0]
  have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 (tSlot sb 1) := by
    simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs0]
    unfold tSlot; exact addr_add_imm (base := sb) (off := 72) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)
  have hs3_x11 : s3.getReg .x11 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs0]
    unfold tSlot; simp only [mul_zero, Nat.add_zero]; exact addr_add_zero sb (by unfold SCRATCH_BYTES at hsb_lt; omega)
  have hs3_x21 : s3.getReg .x21 = BitVec.ofNat 64 j := by simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5]
  have hs3_x22 : s3.getReg .x22 = BitVec.ofNat 64 l := by simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6]
  obtain ⟨s4, hm_jl, hpc4, hreg4, hmem4, hs4_x12⟩ :=
    step_call_m_addr env (s := s3) (pc0 := 45) (i := j) (j := l) (by decide) (by omega) hlj (by decide) (by decide)
      rfl decode_45 decode_46 decode_47 decode_48 (by decide) hs3_s0 hs3_x21 hs3_x22
  have h3 := step_JAL (regions := regions) (s := s4) (target := PC_bi_mul) (by decide) (by decide) hpc4 decode_49 (by decide)
  set s5 := (s4.setReg .x1 (pcAddr 50)).setPC (pcAddr PC_bi_mul)
  have hpre1 := (((h0.trans h1).trans h2).trans hm_jl).trans h3
  have hreg_s5 : RegsEqOutside ClobLLL s s5 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide)
    have h10' : r ≠ .x10 := fun h => hr (by subst h; decide); have h11' : r ≠ .x11 := fun h => hr (by subst h; decide)
    simp only [s5, getReg_setPC, getReg_setReg_ne _ _ h1']; rw [(hreg4.mono (by decide)) r hr]
    simp only [s3, s2, s1, getReg_setPC, getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h10']
  have hmem_s5 : MemEq s s5 := fun a =>
    (show s5.getMem a = s4.getMem a from rfl).trans ((hmem4 a).trans (show s3.getMem a = s.getMem a from rfl))
  obtain ⟨s6, hmul, hpc6, hreg6, hmem6, ht1_u⟩ :=
    bi_mul_spec env (s := s5) (valid_tSlot env (idx := 1) (by decide)) (valid_tSlot env (idx := 0) (by decide))
      (valid_mSlot env (i := j) (j := l) (by omega) hlj)
      (tSlot_disj_tSlot (by decide)) (tSlot_disj_mSlot (by decide)) (retIdx := 50) (by decide) rfl
      (by simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg4 .x10 (by decide), hs3_x10])
      (by simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg4 .x11 (by decide), hs3_x11])
      (by simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_x12])
  have ht1_s : readBigS s6 (tSlot sb 1) = q * v_jl := by
    have ha : readBigS s5 (tSlot sb 0) = q := (readBigS_eq_of_limbs fun _ _ => hmem_s5 _).trans ht0
    have hb : readBigS s5 (mSlot sb j l) = v_jl := (readBigS_eq_of_limbs fun _ _ => hmem_s5 _).trans hmjl
    rw [bi_mul_signed ht1_u (by rw [ha, hb]; exact hf_mul), ha, hb]
  -- PC 50..57: M[m, l] := M[m, l] - T1
  have hs6_s0 : s6.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg6 .x8 (by decide), hreg_s5 .x8 (by decide), hs0]
  have hs6_s4 : s6.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg6 .x20 (by decide), hreg_s5 .x20 (by decide), hs4]
  have hs6_x21 : s6.getReg .x21 = BitVec.ofNat 64 j := by
    rw [hreg6 .x21 (by decide)]; simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg4 .x21 (by decide), hs3_x21]
  have hs6_x22 : s6.getReg .x22 = BitVec.ofNat 64 l := by
    rw [hreg6 .x22 (by decide)]; simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg4 .x22 (by decide), hs3_x22]
  obtain ⟨s7, hm_ml, hpc7, hreg7, hmem7, hs7_x10⟩ :=
    step_call_m_addr env (pc0 := 50) (i := m) (j := l) (by decide) (by omega) (by omega) (by decide) (by decide)
      hpc6 decode_50 decode_51 decode_52 decode_53 (by decide) hs6_s0 hs6_s4 hs6_x22
  have h4 := step_ADDI (regions := regions) (s := s7) (by decide) hpc7 decode_54
  set s8 := (s7.setReg .x11 (s7.getReg .x10 + signExtend12 0)).setPC (pcAddr 55)
  have h5 := step_ADDI (regions := regions) (s := s8) (by decide) rfl decode_55
  set s9 := (s8.setReg .x12 (s8.getReg .x8 + signExtend12 72)).setPC (pcAddr 56)
  have h6 := step_ADDI (regions := regions) (s := s9) (by decide) rfl decode_56
  set s10 := (s9.setReg .x13 (s9.getReg .x0 + signExtend12 72)).setPC (pcAddr 57)
  have h7 := step_JAL (regions := regions) (s := s10) (target := PC_bi_sub_n) (by decide) (by decide) rfl decode_57 (by decide)
  set s11 := (s10.setReg .x1 (pcAddr 58)).setPC (pcAddr PC_bi_sub_n)
  have hpre2 := (((hm_ml.trans h4).trans h5).trans h6).trans h7
  have hreg_s611 : RegsEqOutside ClobLLL s6 s11 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide)
    have h11' : r ≠ .x11 := fun h => hr (by subst h; decide)
    have h12' : r ≠ .x12 := fun h => hr (by subst h; decide); have h13' : r ≠ .x13 := fun h => hr (by subst h; decide)
    simp only [s11, s10, s9, s8, getReg_setPC, getReg_setReg_ne _ _ h1', getReg_setReg_ne _ _ h13',
      getReg_setReg_ne _ _ h12', getReg_setReg_ne _ _ h11']
    exact (hreg7.mono (by decide)) r hr
  have hmem_s611 : MemEq s6 s11 := fun a =>
    (show s11.getMem a = s7.getMem a from rfl).trans (hmem7 a)
  obtain ⟨s12, hsub, hpc12, hreg12, hmem12, hmml_u⟩ :=
    bi_sub_spec env (s := s11) (valid_mSlot env (i := m) (j := l) (by omega) (by omega))
      (valid_mSlot env (i := m) (j := l) (by omega) (by omega)) (valid_tSlot env (idx := 1) (by decide))
      (SlotAliasOrDisj.refl _) (SlotAliasOrDisj.ofDisj (tSlot_disj_mSlot (by decide)).symm)
      (retIdx := 58) (by decide) rfl
      (by simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s11, s10, s9, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs7_x10])
      (by simp only [s11, s10, s9, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs7_x10]
          exact addr_add_zero _ (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb_lt; omega))
      (by simp only [s11, s10, s9, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
          rw [hreg7 .x8 (by decide), hs6_s0]
          unfold tSlot; exact addr_add_imm (base := sb) (off := 72) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide))
      (by simp only [s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
  have hmml_s : readBigS s12 (mSlot sb m l) = v_ml - q * v_jl := by
    have ha : readBigS s11 (mSlot sb m l) = v_ml := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s611 _,
          readBigS_frame (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb_lt; omega) (tSlot_disj_mSlot (by decide)).symm hmem6,
          readBigS_eq_of_limbs fun _ _ => hmem_s5 _, hmml]
    have hb : readBigS s11 (tSlot sb 1) = q * v_jl :=
      (readBigS_eq_of_limbs fun _ _ => hmem_s611 _).trans ht1_s
    rw [bi_sub_signed hmml_u (by rw [ha, hb]; exact hf_sub), ha, hb]
  -- PC 58..59: l := l + 1; JAL 42
  have h8 := step_ADDI (regions := regions) (s := s12) (by decide) hpc12 decode_58
  set s13 := (s12.setReg .x22 (s12.getReg .x22 + signExtend12 1)).setPC (pcAddr 59)
  have h9 := step_JAL (regions := regions) (s := s13) (target := 42) (by decide) (by decide) rfl decode_59 (by decide)
  set t := (s13.setReg .x0 (pcAddr 60)).setPC (pcAddr 42)
  have ht_eq : t = s13.setPC (pcAddr 42) := rfl
  have hreg_all : RegsEqOutside ClobLLL s t := by
    have h1' := ((hreg_s5.trans (hreg6.mono ClobMul_sub_LLL)).trans hreg_s611).trans (hreg12.mono ClobLeaf_sub_LLL)
    intro r hr; have h22' : r ≠ .x22 := fun h => hr (by subst h; decide)
    simp only [ht_eq, s13, getReg_setPC, getReg_setReg_ne _ _ h22']; exact h1' r hr
  have hmem_all : MemEqOutsideSlots [tSlot sb 1, mSlot sb m l] s t := by
    have hm1 : MemEqOutsideSlots [tSlot sb 1, mSlot sb m l] s s6 :=
      (MemEqOutsideSlots.ofMemEq hmem_s5).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem6)
    have hm2 : MemEqOutsideSlots [tSlot sb 1, mSlot sb m l] s6 s12 :=
      (MemEqOutsideSlots.ofMemEq hmem_s611).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem12)
    exact (hm1.trans hm2).trans (MemEqOutsideSlots.ofMemEq fun _ => by simp only [ht_eq, s13, getMem_setPC, getMem_setReg])
  have hs12_x21 : s12.getReg .x21 = BitVec.ofNat 64 j := by
    rw [hreg12 .x21 (by decide)]; simp only [s11, s10, s9, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg7 .x21 (by decide), hs6_x21]
  have hs12_x22 : s12.getReg .x22 = BitVec.ofNat 64 l := by
    rw [hreg12 .x22 (by decide)]; simp only [s11, s10, s9, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg7 .x22 (by decide), hs6_x22]
  have hruns := (((((hpre1.trans hmul).trans hpre2).trans hsub).trans h8).trans h9)
  exact ⟨t, hruns.weaken (by decide), rfl, hreg_all, hmem_all,
    by simp only [ht_eq, s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs12_x21],
    by simp only [ht_eq, s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs12_x22]; exact bv_add_one (by omega),
    hmml_s⟩

/-- Full unified `sr_l_loop` (PC 42..60): updates `M[m, l] := M[m, l] - q * M[j, l]` for all `0 ≤ l ≤ j`. -/
private lemma sr_l_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} {m j : Nat} {q : Int} (hjm : j < m) (hmk : m < k)
    (hfits : ∀ l : Fin k, l.val ≤ j →
      Fits9 (q * bareissFinal B ⟨j, by omega⟩ l) ∧
      Fits9 (bareissFinal B ⟨m, hmk⟩ l - q * bareissFinal B ⟨j, by omega⟩ l)) :
    ∀ (rem : Nat), rem ≤ j + 1 → ∀ (s : State),
      s.pc = pcAddr 42 →
      s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 →
      s.getReg .x20 = BitVec.ofNat 64 m →
      s.getReg .x21 = BitVec.ofNat 64 j →
      s.getReg .x22 = BitVec.ofNat 64 (j + 1 - rem) →
      readBigS s (tSlot regions.scratch.1 0) = q →
      (∀ i l : Fin k, l.val ≤ i.val →
        readBigS s (mSlot regions.scratch.1 i.val l.val) =
          if i.val = m ∧ l.val < j + 1 - rem then
            bareissFinal B ⟨m, hmk⟩ l - q * bareissFinal B ⟨j, by omega⟩ l
          else bareissFinal B i l) →
      ∃ t : State,
        RunsLe regions s t (1400 * rem + 1) ∧
        t.pc = pcAddr 60 ∧
        RegsEqOutside ClobLLL s t ∧
        (∀ a : Word, a.toNat < regions.scratch.1 ∨
          (regions.scratch.1 + 144 ≤ a.toNat ∧ a.toNat < regions.scratch.1 + 504) →
          t.getMem a = s.getMem a) ∧
        t.getReg .x21 = BitVec.ofNat 64 j ∧
        (∀ i l : Fin k, l.val ≤ i.val →
          readBigS t (mSlot regions.scratch.1 i.val l.val) =
            if i.val = m ∧ l.val ≤ j then
              bareissFinal B ⟨m, hmk⟩ l - q * bareissFinal B ⟨j, by omega⟩ l
            else bareissFinal B i l) := by
  intro rem
  induction rem with
  | zero =>
    intro _ s hpc _ _ hs5 hs6 _ hM
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have h0 := step_BLT_taken (regions := regions) (s := s) (target := 60) (by decide) (by decide) hpc decode_42 (by decide)
      (by rw [hs5, hs6]; simp only [Nat.sub_zero]; exact bge_lt_false (by omega) (by omega) (by omega))
    refine ⟨s.setPC (pcAddr 60), h0.weaken (by omega), rfl,
      (RegsEqOutside.refl _ _).setPC_right, fun _ _ => rfl, by simp only [getReg_setPC, hs5], ?_⟩
    intro i l hli; have h1 := hM i l hli
    simp only [Nat.sub_zero, Nat.lt_succ_iff] at h1; exact h1
  | succ rem' ih =>
    intro hrem s hpc hs0 hs4 hs5 hs6 ht0 hM
    set sb := regions.scratch.1
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have hsb_lt := env.scratch_end_lt
    set l := j + 1 - (rem' + 1)
    have hlj : l ≤ j := by omega
    have hlk : l < k := by omega
    have hjl : readBigS s (mSlot sb j l) = bareissFinal B ⟨j, by omega⟩ ⟨l, hlk⟩ := by
      have h1 := hM ⟨j, by omega⟩ ⟨l, hlk⟩ hlj
      simp only [show ¬ (j = m ∧ l < l) by omega, ite_false] at h1; exact h1
    have hml : readBigS s (mSlot sb m l) = bareissFinal B ⟨m, hmk⟩ ⟨l, hlk⟩ := by
      have h1 := hM ⟨m, hmk⟩ ⟨l, hlk⟩ (by dsimp; omega)
      simp only [Nat.lt_irrefl, and_false, ite_false] at h1; exact h1
    obtain ⟨hf_mul, hf_sub⟩ := hfits ⟨l, hlk⟩ hlj
    obtain ⟨s1, hstep, hpc1, hreg1, hmem1, hx21_1, hx22_1, hml1⟩ :=
      sr_l_step env hlj hjm hmk hf_mul hf_sub hpc hs0 hs4 hs5 hs6 ht0 hjl hml
    have hlow1 : ∀ a : Word, a.toNat < sb ∨ (sb + 144 ≤ a.toNat ∧ a.toNat < sb + 504) →
        s1.getMem a = s.getMem a := by
      intro a ha; apply hmem1; intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · unfold tSlot; rcases ha with h | ⟨h1, h2⟩ <;> omega
      · rw [mSlot_eq]; rcases ha with h | ⟨h1, h2⟩ <;> omega
    have ht0_1 : readBigS s1 (tSlot sb 0) = q := by
      rw [readBigS_frame_slots (by unfold tSlot SCRATCH_BYTES at *; omega)
        (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl
            · exact tSlot_disj_tSlot (by decide)
            · exact tSlot_disj_mSlot (by decide)) hmem1, ht0]
    have hM1 : ∀ i l' : Fin k, l'.val ≤ i.val →
        readBigS s1 (mSlot sb i.val l'.val) =
          if i.val = m ∧ l'.val < j + 1 - rem' then
            bareissFinal B ⟨m, hmk⟩ l' - q * bareissFinal B ⟨j, by omega⟩ l'
          else bareissFinal B i l' := by
      intro i l' hli
      by_cases hml' : i.val = m ∧ l'.val = l
      · have hle : l' = ⟨l, hlk⟩ := Fin.ext hml'.2
        rw [hml'.1, hml'.2, hle, hml1, if_pos (by omega)]
      · have htri := Bareiss.triIdx_lt_36 (show i.val < 8 by omega) hli
        have hne : i.val ≠ m ∨ l'.val ≠ l := by omega
        rw [readBigS_frame_slots (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb_lt; omega)
          (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
              rcases hb with rfl | rfl
              · exact (tSlot_disj_mSlot (by decide)).symm
              · exact mSlot_disj_mSlot (by omega) hli (by omega) (by omega) hne) hmem1, hM i l' hli]
        by_cases hcond : i.val = m ∧ l'.val < l
        · rw [if_pos hcond, if_pos (by omega)]
        · rw [if_neg hcond, if_neg (by omega)]
    have hx22_1' : s1.getReg .x22 = BitVec.ofNat 64 (j + 1 - rem') := by
      rw [hx22_1]; exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨t, hrest, hpc_t, hreg_t, hlow_t, hx21_t, hM_t⟩ :=
      ih (by omega) s1 hpc1 (by rw [hreg1 .x8 (by decide), hs0])
        (by rw [hreg1 .x20 (by decide), hs4]) hx21_1 hx22_1' ht0_1 hM1
    exact ⟨t, (hstep.trans hrest).weaken (by omega), hpc_t, hreg1.trans hreg_t,
      fun a ha => (hlow_t a ha).trans (hlow1 a ha), hx21_t, hM_t⟩

/-- One outer iteration of `sr_loop` (PC 13..61) for a given `j < m`:
    computes `q = roundDiv M[m,j] M[j,j]`, updates `B` and `M`, and decrements `j`. -/
private lemma sr_j_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    {m j E : Nat} (hjm : j < m) (hmk : m < k) (hE : E = 21 + 20 * (m - 1) + (m - 1 - j))
    (hred_j : ∀ l : Fin k, l.val < j → |mu B ⟨j, by omega⟩ l| ≤ 1 / 2)
    (hmu_m : ∀ l : Fin k, l.val ≤ j → |mu B ⟨m, hmk⟩ l| < (((2 : Int) ^ E : Int) : ℝ))
    {s : State}
    (hB : HoldsBasis s B)
    (ht4 : readBigS s (tSlot regions.scratch.1 4) = 1)
    (hM : ∀ i l : Fin k, l.val ≤ i.val → readBigS s (mSlot regions.scratch.1 i.val l.val) = bareissFinal B i l)
    (hpc : s.pc = pcAddr 13)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8))
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 m)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 j) :
    let q := roundDiv (bareissFinal B ⟨m, hmk⟩ ⟨j, by omega⟩) (bareissFinal B ⟨j, by omega⟩ ⟨j, by omega⟩)
    let B' := sizeReduceCol B ⟨m, hmk⟩ ⟨j, by omega⟩ q
    ∃ t : State,
      RunsLe regions s t (srStepCyc m j) ∧
      t.pc = pcAddr 13 ∧
      RegsEqOutside ClobLLL s t ∧
      HoldsBasis t B' ∧
      readBigS t (tSlot regions.scratch.1 4) = 1 ∧
      (∀ i l : Fin k, l.val ≤ i.val →
        readBigS t (mSlot regions.scratch.1 i.val l.val) = bareissFinal B' i l) ∧
      t.getReg .x21 = (if j = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (j - 1)) := by
  intro q B'
  set sb := regions.scratch.1
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb_lt := env.scratch_end_lt
  have hE147 : E ≤ 147 := by omega
  obtain ⟨hd_pos, _, h2d_fit, _, hnum_fit, _, h2d_lt, hnum_lt, hml_fits⟩ :=
    sr_fits9 hk8 B hdet hgs (m := ⟨m, hmk⟩) (j := ⟨j, by omega⟩) hjm hE147 hmu_m hred_j
  have hnneg_fit : Fits9 (-bareissFinal B ⟨m, hmk⟩ ⟨j, by omega⟩) :=
    fits9_neg_of_two_abs_add_pos hd_pos hnum_fit
  -- PC 13..23: T0 := bi_round_div(M[m, j], M[j, j])
  have hslt : BitVec.slt (s.getReg .x21) (s.getReg .x0) = false := by
    rw [hs5, getReg_x0]; exact bge_ge_true (by omega) (by decide) (Nat.zero_le j)
  have h0 := step_BLT_notTaken (regions := regions) (s := s) (by decide) hpc decode_13 hslt
  set s1 := s.setPC (pcAddr 14)
  have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_14
  set s2 := (s1.setReg .x10 (s1.getReg .x8 + signExtend12 0)).setPC (pcAddr 15)
  have hs2_s0 : s2.getReg .x8 = BitVec.ofNat 64 sb := by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs0]
  have hs2_s4 : s2.getReg .x20 = BitVec.ofNat 64 m := by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4]
  have hs2_x21 : s2.getReg .x21 = BitVec.ofNat 64 j := by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5]
  have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs0]
    unfold tSlot; simp only [mul_zero, Nat.add_zero]; exact addr_add_zero sb (by unfold SCRATCH_BYTES at hsb_lt; omega)
  obtain ⟨s3, hm_mj, hpc3, hreg3, hmem3, hs3_x11⟩ :=
    step_call_m_addr env (s := s2) (pc0 := 15) (i := m) (j := j) (by decide) (by omega) (by omega) (by decide) (by decide)
      rfl decode_15 decode_16 decode_17 decode_18 (by decide) hs2_s0 hs2_s4 hs2_x21
  obtain ⟨s4, hm_jj, hpc4, hreg4, hmem4, hs4_x12⟩ :=
    step_call_m_addr env (pc0 := 19) (i := j) (j := j) (by decide) (by omega) le_rfl (by decide) (by decide)
      hpc3 decode_19 decode_20 decode_21 decode_22 (by decide)
      (by rw [hreg3 .x8 (by decide), hs2_s0]) (by rw [hreg3 .x21 (by decide), hs2_x21]) (by rw [hreg3 .x21 (by decide), hs2_x21])
  have h2 := step_JAL (regions := regions) (s := s4) (target := PC_bi_round_div) (by decide) (by decide) hpc4 decode_23 (by decide)
  set s5 := (s4.setReg .x4 (pcAddr 24)).setPC (pcAddr PC_bi_round_div)
  have hpre1 := (((h0.trans h1).trans hm_mj).trans hm_jj).trans h2
  have hreg_s5 : RegsEqOutside ClobLLL s s5 := by
    intro r hr; have h4' : r ≠ .x4 := fun h => hr (by subst h; decide)
    have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    simp only [s5, getReg_setPC, getReg_setReg_ne _ _ h4']
    rw [(hreg4.mono (by decide)) r hr, (hreg3.mono (by decide)) r hr]
    simp only [s2, s1, getReg_setPC, getReg_setReg_ne _ _ h10']
  have hmem_s5 : MemEq s s5 := fun a =>
    (show s5.getMem a = s4.getMem a from rfl).trans ((hmem4 a).trans ((hmem3 a).trans (show s2.getMem a = s.getMem a from rfl)))
  have hs5_mj : readBigS s5 (mSlot sb m j) = bareissFinal B ⟨m, hmk⟩ ⟨j, by omega⟩ :=
    (readBigS_eq_of_limbs fun _ _ => hmem_s5 _).trans (hM ⟨m, hmk⟩ ⟨j, by omega⟩ (by dsimp; omega))
  have hs5_jj : readBigS s5 (mSlot sb j j) = bareissFinal B ⟨j, by omega⟩ ⟨j, by omega⟩ :=
    (readBigS_eq_of_limbs fun _ _ => hmem_s5 _).trans (hM ⟨j, by omega⟩ ⟨j, by omega⟩ le_rfl)
  set al := ceilDiv64 (39 * (j + 1) + E + 2)
  set bl := ceilDiv64 (39 * (j + 1) + 1)
  obtain ⟨s6, hrdiv, hpc6, hreg6, hmem6, ht0_6⟩ :=
    bi_round_div_spec env (s := s5) (al := al) (bl := bl)
      (valid_tSlot env (idx := 0) (by decide))
      (valid_mSlot env (i := m) (j := j) (by omega) (by omega))
      (valid_mSlot env (i := j) (j := j) (by omega) le_rfl)
      (tSlot_disj_mSlot (by decide)) (tSlot_disj_mSlot (by decide))
      (tSlot_disj_tSlot (i1 := 0) (i2 := 2) (by decide))
      (tSlot_disj_tSlot (i1 := 0) (i2 := 3) (by decide))
      (tSlot_disj_tSlot (i1 := 0) (i2 := 5) (by decide))
      (tSlot_disj_mSlot (idx := 2) (by decide)).symm (tSlot_disj_mSlot (idx := 3) (by decide)).symm
      (tSlot_disj_mSlot (idx := 5) (by decide)).symm
      (tSlot_disj_mSlot (idx := 2) (by decide)).symm (tSlot_disj_mSlot (idx := 3) (by decide)).symm
      (tSlot_disj_mSlot (idx := 5) (by decide)).symm
      (one_le_ceilDiv64 (by omega)) (ceilDiv64_le_9 (by omega))
      (one_le_ceilDiv64 (by omega)) (ceilDiv64_le_9 (by omega))
      (retIdx := 24) (by decide)
      (by rw [hs5_jj]; exact hd_pos)
      (by rw [hs5_jj]; exact lt_of_lt_of_le h2d_lt (pow_le_pow_right₀ (by norm_num) (le_mul_ceilDiv64 _)))
      (by rw [hs5_jj]; exact h2d_fit)
      (by rw [hs5_mj, hs5_jj]; exact lt_of_lt_of_le hnum_lt (pow_le_pow_right₀ (by norm_num) (le_mul_ceilDiv64 _)))
      (by rw [hs5_mj, hs5_jj]; exact hnum_fit)
      (by rw [hs5_mj]; exact hnneg_fit)
      rfl
      (by simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by rw [hreg_s5 .x8 (by decide), hs0])
      (by simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg4 .x10 (by decide), hreg3 .x10 (by decide), hs2_x10])
      (by simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg4 .x11 (by decide), hs3_x11])
      (by simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_x12])
  rw [hs5_mj, hs5_jj] at ht0_6
  have hB6 : HoldsBasis s6 B :=
    holdsBasis_of_memEqOutsideSlots env
      (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> (try unfold tSlot) <;> omega)
      (fun r c => (hmem_s5 _).trans (hB r c)) hmem6
  have ht4_6 : readBigS s6 (tSlot sb 4) = 1 := by
    rw [readBigS_frame_slots (by unfold tSlot SCRATCH_BYTES at *; omega)
      (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl | rfl
          · exact tSlot_disj_tSlot (by decide)
          · exact tSlot_disj_tSlot (i1 := 4) (i2 := 2) (by decide)
          · exact tSlot_disj_tSlot (i1 := 4) (i2 := 3) (by decide)
          · exact tSlot_disj_tSlot (i1 := 4) (i2 := 5) (by decide)) hmem6,
      readBigS_eq_of_limbs fun _ _ => hmem_s5 _, ht4]
  have hM6 : ∀ i l : Fin k, l.val ≤ i.val → readBigS s6 (mSlot sb i.val l.val) = bareissFinal B i l := by
    intro i l hli
    have htri := Bareiss.triIdx_lt_36 (show i.val < 8 by omega) hli
    rw [readBigS_frame_slots (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb_lt; omega)
      (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl | rfl
          · exact (tSlot_disj_mSlot (by decide)).symm
          · exact (tSlot_disj_mSlot (idx := 2) (by decide)).symm
          · exact (tSlot_disj_mSlot (idx := 3) (by decide)).symm
          · exact (tSlot_disj_mSlot (idx := 5) (by decide)).symm) hmem6,
      readBigS_eq_of_limbs fun _ _ => hmem_s5 _, hM i l hli]
  -- PC 24..25: LD x24, 0(x8); ADDI x22, x0, 0
  have hs6_s0 : s6.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg6 .x8 (by decide), hreg_s5 .x8 (by decide), hs0]
  have hs6_s1 : s6.getReg .x9 = BitVec.ofNat 64 k := by rw [hreg6 .x9 (by decide), hreg_s5 .x9 (by decide), hs1]
  have hs6_s2 : s6.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) := by rw [hreg6 .x18 (by decide), hreg_s5 .x18 (by decide), hs2]
  have hs6_s4 : s6.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg6 .x20 (by decide), hreg_s5 .x20 (by decide), hs4]
  have hs6_x21 : s6.getReg .x21 = BitVec.ofNat 64 j := by
    rw [hreg6 .x21 (by decide)]; simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg4 .x21 (by decide), hreg3 .x21 (by decide), hs2_x21]
  have haccT0 := (valid_tSlot env (idx := 0) (by decide)).limb_access env (i := 0) (by decide) false
  have hs6_addr0 : s6.getReg .x8 + signExtend12 0 = BitVec.ofNat 64 (tSlot sb 0 + 8 * 0) := by
    rw [hs6_s0]; unfold tSlot; simp only [mul_zero, Nat.add_zero]; exact addr_add_zero sb (by unfold SCRATCH_BYTES at hsb_lt; omega)
  have h3 := step_LD (regions := regions) (s := s6) (by decide) hpc6 decode_24
    (by rw [hs6_addr0]; exact haccT0.2.1) (by rw [hs6_addr0]; exact haccT0.2.2.1) (by rw [hs6_addr0]; exact haccT0.2.2.2)
  set s7 := (s6.setReg .x24 (s6.getMem (s6.getReg .x8 + signExtend12 0))).setPC (pcAddr 25)
  have h4 := step_ADDI (regions := regions) (s := s7) (by decide) rfl decode_25
  set s8 := (s7.setReg .x22 (s7.getReg .x0 + signExtend12 0)).setPC (pcAddr 26)
  have hreg_s68 : RegsEqOutside ClobLLL s6 s8 := by
    intro r hr; have h22 : r ≠ .x22 := fun h => hr (by subst h; decide); have h24 : r ≠ .x24 := fun h => hr (by subst h; decide)
    simp only [s8, s7, getReg_setPC, getReg_setReg_ne _ _ h22, getReg_setReg_ne _ _ h24]
  have hmem_s68 : MemEq s6 s8 := fun _ => by simp only [s8, s7, getMem_setPC, getMem_setReg]
  have hs8_x24 : s8.getReg .x24 = BitVec.ofInt 64 q := by
    have h7_24 : s7.getReg .x24 = slotLimb s6 (tSlot sb 0) 0 := by
      simp only [s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs6_addr0]; rfl
    have h8_24 : s8.getReg .x24 = s7.getReg .x24 := by simp only [s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [h8_24, h7_24, slotLimb_zero_eq_ofInt, ht0_6]
  -- PC 26..41: sr_b_loop
  obtain ⟨s9, hbloop, hpc9, hreg9, hscr9, hB9⟩ :=
    sr_b_loop env hjm hmk (q := q) k le_rfl s8
      (fun r c => by simp only [Nat.sub_self, Nat.not_lt_zero, ite_false]; exact (hmem_s68 _).trans (hB6 r c))
      rfl (by rw [hreg_s68 .x9 (by decide), hs6_s1]) (by rw [hreg_s68 .x18 (by decide), hs6_s2])
      (by rw [hreg_s68 .x20 (by decide), hs6_s4])
      (by simp only [s8, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_x21])
      (by simp only [Nat.sub_self, s8, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
      hs8_x24
  have hscr69 : MemEqOnScratch env s6 s9 := MemEqOnScratch.trans (fun a _ => hmem_s68 a) hscr9
  -- PC 41..60: sr_l_loop (l = 0..j)
  have h5 := step_ADDI (regions := regions) (s := s9) (by decide) hpc9 decode_41
  set s10 := (s9.setReg .x22 (s9.getReg .x0 + signExtend12 0)).setPC (pcAddr 42)
  have hs9_s0 : s9.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg9 .x8 (by decide), hreg_s68 .x8 (by decide), hs6_s0]
  have hs9_s4 : s9.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg9 .x20 (by decide), hreg_s68 .x20 (by decide), hs6_s4]
  have hs9_x21 : s9.getReg .x21 = BitVec.ofNat 64 j := by
    rw [hreg9 .x21 (by decide)]; simp only [s8, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_x21]
  have hM10 : ∀ i l : Fin k, l.val ≤ i.val →
      readBigS s10 (mSlot sb i.val l.val) =
        if i.val = m ∧ l.val < j + 1 - (j + 1) then
          bareissFinal B ⟨m, hmk⟩ l - q * bareissFinal B ⟨j, by omega⟩ l
        else bareissFinal B i l := by
    intro i l hli
    simp only [Nat.sub_self, Nat.not_lt_zero, and_false, ite_false]
    rw [show readBigS s10 (mSlot sb i.val l.val) = readBigS s9 (mSlot sb i.val l.val) from rfl,
        readBigS_of_memEqOnScratch env (valid_mSlot env (by omega) hli) hscr69, hM6 i l hli]
  have ht0_10 : readBigS s10 (tSlot sb 0) = q := by
    rw [show readBigS s10 (tSlot sb 0) = readBigS s9 (tSlot sb 0) from rfl,
        readBigS_of_memEqOnScratch env (valid_tSlot env (idx := 0) (by decide)) hscr69, ht0_6]
  obtain ⟨s11, hlloop, hpc11, hreg11, hlow11, hx21_11, hM11⟩ :=
    sr_l_loop env hjm hmk (fun l hlj => ⟨(hml_fits l hlj).2.2.1, (hml_fits l hlj).2.2.2⟩)
      (j + 1) le_rfl s10 rfl
      (by simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_s0, sb])
      (by simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_s4])
      (by simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_x21])
      (by simp only [Nat.sub_self, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
      ht0_10 hM10
  -- PC 60..61: j := j - 1; JAL 13
  have h6 := step_ADDI (regions := regions) (s := s11) (by decide) hpc11 decode_60
  set s12 := (s11.setReg .x21 (s11.getReg .x21 + signExtend12 (-1))).setPC (pcAddr 61)
  have h7 := step_JAL (regions := regions) (s := s12) (target := 13) (by decide) (by decide) rfl decode_61 (by decide)
  set t := (s12.setReg .x0 (pcAddr 62)).setPC (pcAddr 13)
  have ht_eq : t = s12.setPC (pcAddr 13) := rfl
  have hreg_all : RegsEqOutside ClobLLL s t := by
    have hreg_s910 : RegsEqOutside ClobLLL s9 s10 := fun r hr => by
      have h22 : r ≠ .x22 := fun h => hr (by subst h; decide)
      simp only [s10, getReg_setPC, getReg_setReg_ne _ _ h22]
    have h1' := ((((hreg_s5.trans (hreg6.mono ClobSdiv_sub_LLL)).trans hreg_s68).trans
      (hreg9.mono (by decide))).trans hreg_s910).trans hreg11
    intro r hr; have h21 : r ≠ .x21 := fun h => hr (by subst h; decide)
    simp only [ht_eq, s12, getReg_setPC, getReg_setReg_ne _ _ h21]; exact h1' r hr
  have hB_t : HoldsBasis t B' := by
    intro r c
    have hacc := env.b_access r.isLt c.isLt false
    have hsb := env.scratch_base_eq
    have hidx : r.val * k + c.val < k * k := by
      have h1' : (r.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
      have h2' : r.val * k + k = (r.val + 1) * k := by rw [Nat.succ_mul]
      omega
    rw [show t.getMem _ = s11.getMem _ from rfl,
        hlow11 _ (Or.inl (by unfold bAddr; rw [hacc.1, hsb]; omega))]
    exact (show s10.getMem _ = s9.getMem _ from rfl).trans (hB9 r c)
  have ht4_t : readBigS t (tSlot sb 4) = 1 := by
    have h1' : readBigS t (tSlot sb 4) = readBigS s11 (tSlot sb 4) := rfl
    have h2' : readBigS s11 (tSlot sb 4) = readBigS s10 (tSlot sb 4) := by
      apply readBigS_eq_of_limbs; intro idx hidx
      apply hlow11; right
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold tSlot SCRATCH_BYTES at *; omega)]
      unfold tSlot; omega
    rw [h1', h2', show readBigS s10 (tSlot sb 4) = readBigS s9 (tSlot sb 4) from rfl,
        readBigS_of_memEqOnScratch env (valid_tSlot env (idx := 4) (by decide)) hscr69, ht4_6]
  have hM_t : ∀ i l : Fin k, l.val ≤ i.val → readBigS t (mSlot sb i.val l.val) = bareissFinal B' i l := by
    obtain ⟨hbf_diag, hbf_ne, hbf_gt, hbf_eq, hbf_lt⟩ :=
      bareissFinal_sizeReduceCol B hdet (m := ⟨m, hmk⟩) (j := ⟨j, by omega⟩) hjm q
    intro i l hli
    rw [show readBigS t (mSlot sb i.val l.val) = readBigS s11 (mSlot sb i.val l.val) from rfl, hM11 i l hli]
    by_cases him : i.val = m ∧ l.val ≤ j
    · rw [if_pos him]; have hie : i = ⟨m, hmk⟩ := Fin.ext him.1; rw [hie]
      by_cases hle : l.val = j
      · have hle' : l = ⟨j, by omega⟩ := Fin.ext hle; rw [hle', hbf_eq]
      · rw [hbf_lt l (by dsimp; omega)]
    · rw [if_neg him]
      by_cases heq : l.val = i.val
      · have hle' : l = i := Fin.ext heq; rw [hle', hbf_diag]
      · by_cases him' : i.val = m
        · have hie : i = ⟨m, hmk⟩ := Fin.ext him'; rw [hie, hbf_gt l (by dsimp; omega) (by dsimp; omega)]
        · rw [hbf_ne i l (by omega) (fun h => him' (congrArg Fin.val h))]
  have ht_x21 : t.getReg .x21 = (if j = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (j - 1)) := by
    simp only [ht_eq, s12, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx21_11]
    by_cases hj0 : j = 0
    · subst hj0; decide
    · rw [if_neg hj0]; exact bv_sub_one (by omega) (by omega)
  have hruns := ((((((hpre1.trans hrdiv).trans h3).trans h4).trans hbloop).trans h5).trans hlloop).trans h6 |>.trans h7
  refine ⟨t, hruns.weaken ?_, rfl, hreg_all, hB_t, ht4_t, hM_t, ht_x21⟩
  have hk_le : 17 * k + 1 ≤ 137 := by omega
  simp only [srStepCyc, al, bl, hE]
  omega

/-- Full size-reduction loop `sr_loop` (PC 13..62): reduces column `m` against `j = cnt - 1 .. 0`. -/
private lemma sr_loop_aux {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {m : Nat} (hm1 : 1 ≤ m) (hmk : m < k) :
    ∀ (cnt : Nat), cnt ≤ m → ∀ (B : Basis k) (s : State),
      B.det ≠ 0 →
      (∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39) →
      (∀ i l : Fin k, i.val < m → l.val < i.val → 2 * |bareissFinal B i l| ≤ gramDet B (l.val + 1)) →
      (∀ l : Fin k, cnt ≤ l.val → l.val < m → 2 * |bareissFinal B ⟨m, hmk⟩ l| ≤ gramDet B (l.val + 1)) →
      (∀ l : Fin k, l.val < cnt → |mu B ⟨m, hmk⟩ l| < (((2 : Int) ^ (21 + 20 * (m - 1) + (m - cnt)) : Int) : ℝ)) →
      HoldsBasis s B →
      readBigS s (tSlot regions.scratch.1 4) = 1 →
      (∀ i l : Fin k, l.val ≤ i.val → readBigS s (mSlot regions.scratch.1 i.val l.val) = bareissFinal B i l) →
      s.pc = pcAddr 13 →
      s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) →
      s.getReg .x20 = BitVec.ofNat 64 m →
      s.getReg .x21 = (if cnt = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (cnt - 1)) →
      ∃ (B' : Basis k) (t : State),
        RunsLe regions s t (srLoopCyc m cnt) ∧
        t.pc = pcAddr 62 ∧
        RegsEqOutside ClobLLL s t ∧
        B'.det = B.det ∧
        (∀ v : Vector k, InLattice B' v → InLattice B v) ∧
        (∀ l : Fin k, gs B' l = gs B l) ∧
        (∀ c : Fin k, c.val ≠ m → col B' c = col B c) ∧
        (∀ p : Nat, p ≤ k → gramDet B' p = gramDet B p) ∧
        (∀ i l : Fin k, i.val ≤ m → l.val < i.val → 2 * |bareissFinal B' i l| ≤ gramDet B' (l.val + 1)) ∧
        HoldsBasis t B' ∧
        readBigS t (tSlot regions.scratch.1 4) = 1 ∧
        (∀ i l : Fin k, l.val ≤ i.val → readBigS t (mSlot regions.scratch.1 i.val l.val) = bareissFinal B' i l) := by
  intro cnt
  induction cnt with
  | zero =>
    intro _ B s _ _ hpre hpost _ hB ht4 hM hpc _ _ _ _ hs5
    have hslt : BitVec.slt (s.getReg .x21) (s.getReg .x0) := by
      rw [hs5, if_pos rfl, getReg_x0]; decide
    have h0 := step_BLT_taken (regions := regions) (s := s) (target := 62) (by decide) (by decide) hpc decode_13 (by decide) hslt
    refine ⟨B, s.setPC (pcAddr 62), h0.weaken (by rw [srLoopCyc_zero]), rfl,
      (RegsEqOutside.refl _ _).setPC_right, rfl, fun _ h => h, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      ?_, hB, ht4, hM⟩
    intro i l him hli
    by_cases heq : i.val = m
    · have hie : i = ⟨m, hmk⟩ := Fin.ext heq; rw [hie]; exact hpost l (Nat.zero_le _) (by omega)
    · exact hpre i l (by omega) hli
  | succ cnt' ih =>
    intro hcnt B s hdet hgs hpre hpost hmu hB ht4 hM hpc hs0 hs1 hs2 hs4 hs5
    have hjm : cnt' < m := by omega
    have hs5' : s.getReg .x21 = BitVec.ofNat 64 cnt' := by
      rw [hs5, if_neg (by omega)]; simp only [Nat.add_sub_cancel]
    have hred_j : ∀ l : Fin k, l.val < cnt' → |mu B ⟨cnt', by omega⟩ l| ≤ 1 / 2 := fun l hlj =>
      (abs_mu_le_half_iff B hdet hlj).mp (hpre ⟨cnt', by omega⟩ l hjm hlj)
    have hmu_le : ∀ l : Fin k, l.val ≤ cnt' →
        |mu B ⟨m, hmk⟩ l| < (((2 : Int) ^ (21 + 20 * (m - 1) + (m - 1 - cnt')) : Int) : ℝ) := by
      intro l hlj
      have h1 := hmu l (by omega)
      have heq : m - (cnt' + 1) = m - 1 - cnt' := by omega
      rwa [heq] at h1
    set q := roundDiv (bareissFinal B ⟨m, hmk⟩ ⟨cnt', by omega⟩) (bareissFinal B ⟨cnt', by omega⟩ ⟨cnt', by omega⟩)
    set B1 := sizeReduceCol B ⟨m, hmk⟩ ⟨cnt', by omega⟩ q
    obtain ⟨s1, hstep, hpc1, hreg1, hB1, ht4_1, hM1, hx21_1⟩ :=
      sr_j_step env hdet hgs hjm hmk rfl hred_j hmu_le hB ht4 hM hpc hs0 hs1 hs2 hs4 hs5'
    have hne : (⟨cnt', by omega⟩ : Fin k) ≠ ⟨m, hmk⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hdet1 : B1.det = B.det := det_sizeReduceCol B hne q
    have hdet1_ne : B1.det ≠ 0 := hdet1 ▸ hdet
    have hgs1 : ∀ l : Fin k, gs B1 l = gs B l := gs_sizeReduceCol B hdet hjm q
    have hgs1_lt : ∀ l : Fin k, normSq (gs B1 l) < (2 : ℝ) ^ 39 := fun l => by rw [hgs1 l]; exact hgs l
    have hgd1 : ∀ p : Nat, p ≤ k → gramDet B1 p = gramDet B p :=
      fun p hp => gramDet_sizeReduceCol B hdet hjm q p hp
    have hcol1 : ∀ c : Fin k, c.val ≠ m → col B1 c = col B c :=
      fun c hc => col_sizeReduceCol_ne B (fun h => hc (congrArg Fin.val h)) q
    obtain ⟨_, hbf_ne, hbf_gt, hbf_eq, _⟩ :=
      bareissFinal_sizeReduceCol B hdet (m := ⟨m, hmk⟩) (j := ⟨cnt', by omega⟩) hjm q
    have hpre1 : ∀ i l : Fin k, i.val < m → l.val < i.val →
        2 * |bareissFinal B1 i l| ≤ gramDet B1 (l.val + 1) := by
      intro i l him hli
      rw [hbf_ne i l hli (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
          hgd1 (l.val + 1) (by omega)]
      exact hpre i l him hli
    have hpost1 : ∀ l : Fin k, cnt' ≤ l.val → l.val < m →
        2 * |bareissFinal B1 ⟨m, hmk⟩ l| ≤ gramDet B1 (l.val + 1) := by
      intro l hcl hlm
      rw [hgd1 (l.val + 1) (by omega)]
      by_cases hle : l.val = cnt'
      · have hle' : l = ⟨cnt', by omega⟩ := Fin.ext hle
        rw [hle', hbf_eq]
        have hd_eq : bareissFinal B ⟨cnt', by omega⟩ ⟨cnt', by omega⟩ = gramDet B (cnt' + 1) :=
          bareissFinal_diag B ⟨cnt', by omega⟩
        change 2 * |bareissFinal B ⟨m, hmk⟩ ⟨cnt', by omega⟩ -
            roundDiv (bareissFinal B ⟨m, hmk⟩ ⟨cnt', by omega⟩) (bareissFinal B ⟨cnt', by omega⟩ ⟨cnt', by omega⟩) *
              bareissFinal B ⟨cnt', by omega⟩ ⟨cnt', by omega⟩| ≤ gramDet B (cnt' + 1)
        rw [hd_eq]
        exact (roundDiv_spec (a := bareissFinal B ⟨m, hmk⟩ ⟨cnt', by omega⟩)
          (d := gramDet B (cnt' + 1)) (gramDet_pos B hdet (by omega))).1
      · rw [hbf_gt l (by dsimp; omega) (by dsimp; omega)]
        exact hpost l (by omega) hlm
    have hmu1 : ∀ l : Fin k, l.val < cnt' →
        |mu B1 ⟨m, hmk⟩ l| < (((2 : Int) ^ (21 + 20 * (m - 1) + (m - cnt')) : Int) : ℝ) := by
      have hq_real : |(q : ℝ) - mu B ⟨m, hmk⟩ ⟨cnt', by omega⟩| ≤ 1 / 2 := by
        have hd_eq : bareissFinal B ⟨cnt', by omega⟩ ⟨cnt', by omega⟩ = gramDet B (cnt' + 1) :=
          bareissFinal_diag B ⟨cnt', by omega⟩
        have hd_pos : 0 < bareissFinal B ⟨cnt', by omega⟩ ⟨cnt', by omega⟩ := by
          rw [hd_eq]; exact gramDet_pos B hdet (by omega)
        have hmu_eq : (bareissFinal B ⟨m, hmk⟩ ⟨cnt', by omega⟩ : ℝ) /
            (bareissFinal B ⟨cnt', by omega⟩ ⟨cnt', by omega⟩ : ℝ) = mu B ⟨m, hmk⟩ ⟨cnt', by omega⟩ := by
          rw [bareissFinal_lower B hjm.le, bareissInt_mu B hdet, hd_eq]
          have hne0 : (gramDet B (cnt' + 1) : ℝ) ≠ 0 := (Int.cast_pos.mpr (gramDet_pos B hdet (by omega))).ne'
          field_simp
        have hr := roundDiv_real_abs_sub hd_pos (a := bareissFinal B ⟨m, hmk⟩ ⟨cnt', by omega⟩)
        rw [hmu_eq, abs_sub_comm] at hr; exact hr
      have hsr_m := (sr_mu_step B hdet hjm q hmu_le hred_j hq_real).2
      intro l hlj
      have h1 := hsr_m l hlj
      have heq : 21 + 20 * (m - 1) + (m - 1 - cnt') + 1 = 21 + 20 * (m - 1) + (m - cnt') := by omega
      rwa [heq] at h1
    obtain ⟨B2, t, hrest, hpc_t, hreg_t, hdet2, hlat2, hgs2, hcol2, hgd2, hred2, hBt, ht4_t, hMt⟩ :=
      ih (by omega) B1 s1 hdet1_ne hgs1_lt hpre1 hpost1 hmu1 hB1 ht4_1 hM1 hpc1
        (by rw [hreg1 .x8 (by decide), hs0]) (by rw [hreg1 .x9 (by decide), hs1])
        (by rw [hreg1 .x18 (by decide), hs2]) (by rw [hreg1 .x20 (by decide), hs4]) hx21_1
    refine ⟨B2, t, (hstep.trans hrest).weaken (by rw [srLoopCyc_succ]), hpc_t, hreg1.trans hreg_t,
      hdet2.trans hdet1, fun v hv => inLattice_sizeReduceCol hne q (hlat2 v hv),
      fun l => (hgs2 l).trans (hgs1 l), fun c hc => (hcol2 c hc).trans (hcol1 c hc),
      fun p hp => (hgd2 p hp).trans (hgd1 p hp), hred2, hBt, ht4_t, hMt⟩

/-! ## 2. `(5/6)`-Lovász Condition Check (`lovasz_check`, PC 62..113) -/

/-- Exact verification of `(5/6)`-Lovász check (`PC 62..113`, `≤ 7000` cycles):
    sets `x10 = 1` iff `6 * (D_{m+1}*D_{m-1} + λ_{m,m-1}²) < 5 * D_m²`, else `0`;
    leaves `T0 = D_{m+1}*D_{m-1} + λ_{m,m-1}²` and `x21 = m - 1` ready for `lll_swap_and_update_spec`! -/
private lemma lovasz_check_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    {m : Nat} (hm1 : 1 ≤ m) (hmk : m < k)
    (hsr : 2 * |bareissFinal B ⟨m, hmk⟩ ⟨m - 1, by omega⟩| ≤ gramDet B m)
    {s : State}
    (ht4 : readBigS s (tSlot regions.scratch.1 4) = 1)
    (hM : ∀ i j : Fin k, j.val ≤ i.val → readBigS s (mSlot regions.scratch.1 i.val j.val) = bareissFinal B i j)
    (hpc : s.pc = pcAddr 62)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 m) :
    ∃ t : State,
      RunsLe regions s t 7000 ∧
      t.pc = pcAddr 113 ∧
      RegsEqOutside ClobLLL s t ∧
      MemEqOutsideSlots [tSlot regions.scratch.1 0, tSlot regions.scratch.1 1,
        tSlot regions.scratch.1 2, tSlot regions.scratch.1 3, tSlot regions.scratch.1 5] s t ∧
      t.getReg .x21 = BitVec.ofNat 64 (m - 1) ∧
      readBigS t (tSlot regions.scratch.1 0) =
        gramDet B (m + 1) * gramDet B (m - 1) + (bareissFinal B ⟨m, hmk⟩ ⟨m - 1, by omega⟩) ^ 2 ∧
      t.getReg .x10 =
        if (6 : Int) * (gramDet B (m + 1) * gramDet B (m - 1) +
            (bareissFinal B ⟨m, hmk⟩ ⟨m - 1, by omega⟩) ^ 2) <
          (5 : Int) * (gramDet B m) ^ 2
        then 1 else 0 := by
  set sb := regions.scratch.1
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb_lt := env.scratch_end_lt
  set dprev := gramDet B (m - 1)
  set dm := gramDet B m
  set dnext := gramDet B (m + 1)
  set lam := bareissFinal B ⟨m, hmk⟩ ⟨m - 1, by omega⟩
  obtain ⟨hf_dp, hf_lam2, hf_sum, hf_lhs, hf_dm2, hf_rhs, _, _⟩ :=
    lovasz_fits9 hk8 B hdet hgs hm1 hmk hsr
  have htri_mm := Bareiss.triIdx_lt_36 (show m < 8 by omega) le_rfl
  have htri_m1 := Bareiss.triIdx_lt_36 (show m < 8 by omega) (by omega : m - 1 ≤ m)
  have htri_m11 := Bareiss.triIdx_lt_36 (show m - 1 < 8 by omega) le_rfl
  -- PC 62..71: select dprev address in x12
  set dprevAddr := if m = 1 then tSlot sb 4 else mSlot sb (m - 2) (m - 2)
  have hdprev_valid : ValidSlot regions dprevAddr := by
    dsimp [dprevAddr]; split
    · exact valid_tSlot env (idx := 4) (by decide)
    · exact valid_mSlot env (by omega) le_rfl
  have hdprev_disj_t0 : SlotDisj (tSlot sb 0) dprevAddr := by
    dsimp [dprevAddr]; split
    · exact tSlot_disj_tSlot (by decide)
    · exact tSlot_disj_mSlot (by decide)
  have hdprev_val : readBigS s dprevAddr = dprev := by
    dsimp [dprevAddr]; split
    · rename_i hm_eq; subst hm_eq; rw [ht4]; exact (gramDet_zero B).symm
    · rename_i hm_ne
      rw [hM ⟨m - 2, by omega⟩ ⟨m - 2, by omega⟩ le_rfl, bareissFinal_diag]
      exact congrArg (gramDet B) (by dsimp; omega)
  have hsel : ∃ s1 : State, RunsLe regions s s1 20 ∧ s1.pc = pcAddr 71 ∧
      RegsEqOutside [.x5, .x6, .x7, .x12, .x22, .x28] s s1 ∧ MemEq s s1 ∧
      s1.getReg .x12 = BitVec.ofNat 64 dprevAddr := by
    have ha := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_62
    set u1 := (s.setReg .x5 (s.getReg .x0 + signExtend12 1)).setPC (pcAddr 63)
    have hu1_x5 : u1.getReg .x5 = BitVec.ofNat 64 1 := by
      simp only [u1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
    have hu1_s4 : u1.getReg .x20 = BitVec.ofNat 64 m := by
      simp only [u1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4]
    by_cases hm_eq : m = 1
    · have hb := step_BEQ_taken (regions := regions) (s := u1) (target := 70) (by decide) (by decide) rfl decode_63 (by decide)
        (by rw [hu1_s4, hu1_x5, hm_eq])
      set u2 := u1.setPC (pcAddr 70)
      have hc := step_ADDI (regions := regions) (s := u2) (by decide) rfl decode_70
      set u3 := (u2.setReg .x12 (u2.getReg .x8 + signExtend12 288)).setPC (pcAddr 71)
      refine ⟨u3, ((ha.trans hb).trans hc).weaken (by decide), rfl, ?_, fun _ => rfl, ?_⟩
      · intro r hr; have h5' : r ≠ .x5 := fun h => hr (by subst h; decide); have h12' : r ≠ .x12 := fun h => hr (by subst h; decide)
        simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ne _ _ h12', getReg_setReg_ne _ _ h5']
      · simp only [u3, u2, u1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs0, dprevAddr, hm_eq, ite_true]
        unfold tSlot; exact addr_add_imm (base := sb) (off := 288) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)
    · have hbne : u1.getReg .x20 ≠ u1.getReg .x5 := by
        rw [hu1_s4, hu1_x5]; intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide)] at this; exact hm_eq this
      have hb := step_BEQ_notTaken (regions := regions) (s := u1) (by decide) rfl decode_63 hbne
      set u2 := u1.setPC (pcAddr 64)
      have hc := step_ADDI (regions := regions) (s := u2) (by decide) rfl decode_64
      set u3 := (u2.setReg .x22 (u2.getReg .x20 + signExtend12 (-2))).setPC (pcAddr 65)
      have hu3_x22 : u3.getReg .x22 = BitVec.ofNat 64 (m - 2) := by
        simp only [u3, u2, u1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs4]
        apply BitVec.eq_of_toNat_eq
        have hm2 : (signExtend12 (-2 : BitVec 12)).toNat = 2 ^ 64 - 2 := by decide
        rw [BitVec.toNat_add, hm2, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show m - 2 < 2 ^ 64 by omega)]
        omega
      obtain ⟨u4, hm_dp, hpc_u4, hreg_u4, hmem_u4, hu4_x12⟩ :=
        step_call_m_addr env (s := u3) (pc0 := 65) (i := m - 2) (j := m - 2) (by decide) (by omega) le_rfl (by decide) (by decide)
          rfl decode_65 decode_66 decode_67 decode_68 (by decide)
          (by simp only [u3, u2, u1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs0, sb]) hu3_x22 hu3_x22
      have hd := step_JAL (regions := regions) (s := u4) (target := 71) (by decide) (by decide) hpc_u4 decode_69 (by decide)
      set u5 := (u4.setReg .x0 (pcAddr 70)).setPC (pcAddr 71)
      have hu5_eq : u5 = u4.setPC (pcAddr 71) := rfl
      refine ⟨u5, ((((ha.trans hb).trans hc).trans hm_dp).trans hd).weaken (by decide), rfl, ?_,
        fun a => (show u5.getMem a = u4.getMem a from rfl).trans (hmem_u4 a), ?_⟩
      · intro r hr; have h5' : r ≠ .x5 := fun h => hr (by subst h; decide); have h22' : r ≠ .x22 := fun h => hr (by subst h; decide)
        rw [hu5_eq, getReg_setPC, (hreg_u4.mono (by decide)) r hr]
        simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ne _ _ h22', getReg_setReg_ne _ _ h5']
      · rw [hu5_eq, getReg_setPC, hu4_x12]; simp only [dprevAddr, hm_eq, ite_false]; rfl
  obtain ⟨s1, hsel_run, hpc1, hreg1, hmem1, hs1_x12⟩ := hsel
  have hs1_s0 : s1.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg1 .x8 (by decide), hs0]
  have hs1_s4 : s1.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg1 .x20 (by decide), hs4]
  -- PC 71..76: T0 := M[m, m] * dprev
  have h1 := step_ADDI (regions := regions) (s := s1) (by decide) hpc1 decode_71
  set s2 := (s1.setReg .x10 (s1.getReg .x8 + signExtend12 0)).setPC (pcAddr 72)
  have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs1_s0]
    unfold tSlot; simp only [mul_zero, Nat.add_zero]; exact addr_add_zero sb (by unfold SCRATCH_BYTES at hsb_lt; omega)
  obtain ⟨s3, hm_mm, hpc3, hreg3, hmem3, hs3_x11⟩ :=
    step_call_m_addr env (s := s2) (pc0 := 72) (i := m) (j := m) (by decide) (by omega) le_rfl (by decide) (by decide)
      rfl decode_72 decode_73 decode_74 decode_75 (by decide)
      (by simp only [s2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs1_s0, sb])
      (by simp only [s2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs1_s4])
      (by simp only [s2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs1_s4])
  have h2 := step_JAL (regions := regions) (s := s3) (target := PC_bi_mul) (by decide) (by decide) hpc3 decode_76 (by decide)
  set s4 := (s3.setReg .x1 (pcAddr 77)).setPC (pcAddr PC_bi_mul)
  have hpre1 := ((hsel_run.trans h1).trans hm_mm).trans h2
  have hreg_s4 : RegsEqOutside ClobLLL s s4 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide); have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    simp only [s4, getReg_setPC, getReg_setReg_ne _ _ h1']; rw [(hreg3.mono (by decide)) r hr]
    simp only [s2, getReg_setPC, getReg_setReg_ne _ _ h10']; exact (hreg1.mono (by decide)) r hr
  have hmem_s4 : MemEq s s4 := fun a =>
    (show s4.getMem a = s3.getMem a from rfl).trans ((hmem3 a).trans ((show s2.getMem a = s1.getMem a from rfl).trans (hmem1 a)))
  obtain ⟨s5, hmul1, hpc5, hreg5, hmem5, ht0_5_u⟩ :=
    bi_mul_spec env (s := s4) (valid_tSlot env (idx := 0) (by decide)) (valid_mSlot env (i := m) (j := m) (by omega) le_rfl)
      hdprev_valid (tSlot_disj_mSlot (by decide)) hdprev_disj_t0 (retIdx := 77) (by decide) rfl
      (by simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg3 .x10 (by decide), hs2_x10])
      (by simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs3_x11])
      (by simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg3 .x12 (by decide)]; simp only [s2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs1_x12])
  have ht0_5 : readBigS s5 (tSlot sb 0) = dnext * dprev := by
    have ha : readBigS s4 (mSlot sb m m) = dnext := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s4 _, hM ⟨m, hmk⟩ ⟨m, hmk⟩ le_rfl, bareissFinal_diag]
    have hb : readBigS s4 dprevAddr = dprev := (readBigS_eq_of_limbs fun _ _ => hmem_s4 _).trans hdprev_val
    rw [bi_mul_signed ht0_5_u (by rw [ha, hb]; exact hf_dp), ha, hb]
  -- PC 77..84: x21 := m - 1; T1 := M[m, m-1]^2
  have hs5_s0 : s5.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg5 .x8 (by decide), hreg_s4 .x8 (by decide), hs0]
  have hs5_s4 : s5.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg5 .x20 (by decide), hreg_s4 .x20 (by decide), hs4]
  have h3 := step_ADDI (regions := regions) (s := s5) (by decide) hpc5 decode_77
  set s6 := (s5.setReg .x21 (s5.getReg .x20 + signExtend12 (-1))).setPC (pcAddr 78)
  have h4 := step_ADDI (regions := regions) (s := s6) (by decide) rfl decode_78
  set s7 := (s6.setReg .x10 (s6.getReg .x8 + signExtend12 72)).setPC (pcAddr 79)
  have hs7_x21 : s7.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    simp only [s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs5_s4]
    exact bv_sub_one hm1 (by omega)
  have hs7_x10 : s7.getReg .x10 = BitVec.ofNat 64 (tSlot sb 1) := by
    simp only [s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs5_s0]
    unfold tSlot; exact addr_add_imm (base := sb) (off := 72) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)
  obtain ⟨s8, hm_lam, hpc8, hreg8, hmem8, hs8_x11⟩ :=
    step_call_m_addr env (s := s7) (pc0 := 79) (i := m) (j := m - 1) (by decide) (by omega) (by omega) (by decide) (by decide)
      rfl decode_79 decode_80 decode_81 decode_82 (by decide)
      (by simp only [s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5_s0, sb])
      (by simp only [s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5_s4]) hs7_x21
  have h5 := step_ADDI (regions := regions) (s := s8) (by decide) hpc8 decode_83
  set s9 := (s8.setReg .x12 (s8.getReg .x11 + signExtend12 0)).setPC (pcAddr 84)
  have h6 := step_JAL (regions := regions) (s := s9) (target := PC_bi_mul) (by decide) (by decide) rfl decode_84 (by decide)
  set s10 := (s9.setReg .x1 (pcAddr 85)).setPC (pcAddr PC_bi_mul)
  have hpre2 := (((h3.trans h4).trans hm_lam).trans h5).trans h6
  have hreg_s510 : RegsEqOutside ClobLLL s5 s10 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide); have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h12' : r ≠ .x12 := fun h => hr (by subst h; decide); have h21' : r ≠ .x21 := fun h => hr (by subst h; decide)
    simp only [s10, s9, getReg_setPC, getReg_setReg_ne _ _ h1', getReg_setReg_ne _ _ h12']; rw [(hreg8.mono (by decide)) r hr]
    simp only [s7, s6, getReg_setPC, getReg_setReg_ne _ _ h10', getReg_setReg_ne _ _ h21']
  have hmem_s510 : MemEq s5 s10 := fun a =>
    (show s10.getMem a = s8.getMem a from rfl).trans ((hmem8 a).trans (show s7.getMem a = s5.getMem a from rfl))
  obtain ⟨s11, hmul2, hpc11, hreg11, hmem11, ht1_11_u⟩ :=
    bi_mul_spec env (s := s10) (valid_tSlot env (idx := 1) (by decide))
      (valid_mSlot env (i := m) (j := m - 1) (by omega) (by omega))
      (valid_mSlot env (i := m) (j := m - 1) (by omega) (by omega))
      (tSlot_disj_mSlot (by decide)) (tSlot_disj_mSlot (by decide)) (retIdx := 85) (by decide) rfl
      (by simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s10, s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg8 .x10 (by decide), hs7_x10])
      (by simp only [s10, s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs8_x11])
      (by simp only [s10, s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs8_x11]
          exact addr_add_zero _ (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb_lt; omega))
  have ht1_11 : readBigS s11 (tSlot sb 1) = lam * lam := by
    have ha : readBigS s10 (mSlot sb m (m - 1)) = lam := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s510 _,
          readBigS_frame (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb_lt; omega) (tSlot_disj_mSlot (by decide)).symm hmem5,
          readBigS_eq_of_limbs fun _ _ => hmem_s4 _, hM ⟨m, hmk⟩ ⟨m - 1, by omega⟩ (by dsimp; omega)]
    rw [bi_mul_signed ht1_11_u (by rw [ha]; exact hf_lam2), ha]
  -- PC 85..88: T0 := T0 + T1 (= dnext*dprev + lam^2)
  have hs11_s0 : s11.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg11 .x8 (by decide), hreg_s510 .x8 (by decide), hs5_s0]
  have hs11_x21 : s11.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg11 .x21 (by decide)]; simp only [s10, s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg8 .x21 (by decide), hs7_x21]
  have h7 := step_ADDI (regions := regions) (s := s11) (by decide) hpc11 decode_85
  set s12 := (s11.setReg .x10 (s11.getReg .x8 + signExtend12 0)).setPC (pcAddr 86)
  have h8 := step_ADDI (regions := regions) (s := s12) (by decide) rfl decode_86
  set s13 := (s12.setReg .x11 (s12.getReg .x10 + signExtend12 0)).setPC (pcAddr 87)
  have h9 := step_ADDI (regions := regions) (s := s13) (by decide) rfl decode_87
  set s14 := (s13.setReg .x12 (s13.getReg .x8 + signExtend12 72)).setPC (pcAddr 88)
  have h10 := step_JAL (regions := regions) (s := s14) (target := PC_bi_add) (by decide) (by decide) rfl decode_88 (by decide)
  set s15 := (s14.setReg .x1 (pcAddr 89)).setPC (pcAddr PC_bi_add)
  have hpre3 := ((h7.trans h8).trans h9).trans h10
  have hreg_s1115 : RegsEqOutside ClobLLL s11 s15 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide); have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11' : r ≠ .x11 := fun h => hr (by subst h; decide); have h12' : r ≠ .x12 := fun h => hr (by subst h; decide)
    simp only [s15, s14, s13, s12, getReg_setPC, getReg_setReg_ne _ _ h1', getReg_setReg_ne _ _ h12', getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h10']
  have hmem_s1115 : MemEq s11 s15 := fun _ => by simp only [s15, s14, s13, s12, getMem_setPC, getMem_setReg]
  have hs12_x10 : s12.getReg .x10 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s12, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs11_s0]
    unfold tSlot; simp only [mul_zero, Nat.add_zero]; exact addr_add_zero sb (by unfold SCRATCH_BYTES at hsb_lt; omega)
  obtain ⟨s16, hadd, hpc16, hreg16, hmem16, ht0_16_u⟩ :=
    bi_add_spec env (s := s15) (valid_tSlot env (idx := 0) (by decide)) (valid_tSlot env (idx := 0) (by decide))
      (valid_tSlot env (idx := 1) (by decide)) (SlotAliasOrDisj.refl _) (SlotAliasOrDisj.ofDisj (tSlot_disj_tSlot (by decide)))
      (retIdx := 89) (by decide) rfl
      (by simp only [s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s15, s14, s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs12_x10, sb])
      (by simp only [s15, s14, s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs12_x10, sb]; exact addr_add_zero _ (by unfold tSlot SCRATCH_BYTES at *; omega))
      (by simp only [s15, s14, s13, s12, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs11_s0]; unfold tSlot; exact addr_add_imm (base := sb) (off := 72) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide))
  have ht0_16 : readBigS s16 (tSlot sb 0) = dnext * dprev + lam * lam := by
    have ha : readBigS s15 (tSlot sb 0) = dnext * dprev := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s1115 _,
          readBigS_frame (by unfold tSlot SCRATCH_BYTES at *; omega) (tSlot_disj_tSlot (by decide)) hmem11,
          readBigS_eq_of_limbs fun _ _ => hmem_s510 _, ht0_5]
    have hb : readBigS s15 (tSlot sb 1) = lam * lam := (readBigS_eq_of_limbs fun _ _ => hmem_s1115 _).trans ht1_11
    rw [bi_add_signed ht0_16_u (by rw [ha, hb]; exact hf_sum), ha, hb]
  -- PC 89..91: T1 := 6
  have hs16_s0 : s16.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg16 .x8 (by decide), hreg_s1115 .x8 (by decide), hs11_s0]
  have hs16_x21 : s16.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg16 .x21 (by decide)]; simp only [s15, s14, s13, s12, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs11_x21]
  have h11 := step_ADDI (regions := regions) (s := s16) (by decide) hpc16 decode_89
  set s17 := (s16.setReg .x10 (s16.getReg .x8 + signExtend12 72)).setPC (pcAddr 90)
  have h12 := step_ADDI (regions := regions) (s := s17) (by decide) rfl decode_90
  set s18 := (s17.setReg .x11 (s17.getReg .x0 + signExtend12 6)).setPC (pcAddr 91)
  have h13 := step_JAL (regions := regions) (s := s18) (target := PC_bi_from_s64) (by decide) (by decide) rfl decode_91 (by decide)
  set s19 := (s18.setReg .x1 (pcAddr 92)).setPC (pcAddr PC_bi_from_s64)
  have hpre4 := (h11.trans h12).trans h13
  have hreg_s1619 : RegsEqOutside ClobLLL s16 s19 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide); have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11' : r ≠ .x11 := fun h => hr (by subst h; decide)
    simp only [s19, s18, s17, getReg_setPC, getReg_setReg_ne _ _ h1', getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h10']
  have hmem_s1619 : MemEq s16 s19 := fun _ => by simp only [s19, s18, s17, getMem_setPC, getMem_setReg]
  obtain ⟨s20, hf6, hpc20, hreg20, hmem20, ht1_20⟩ :=
    bi_from_s64_spec env (s := s19) (valid_tSlot env (idx := 1) (by decide)) (retIdx := 92) (by decide) rfl
      (by simp only [s19, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s19, s18, s17, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs16_s0]
          unfold tSlot; exact addr_add_imm (base := sb) (off := 72) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)) rfl
  have ht1_20_val : readBigS s20 (tSlot sb 1) = 6 := by
    rw [ht1_20]; simp only [s19, s18, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
  -- PC 92..95: T2 := T0 * T1 (= 6 * (dnext*dprev + lam^2))
  have hs20_s0 : s20.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg20 .x8 (by decide), hreg_s1619 .x8 (by decide), hs16_s0]
  have hs20_x21 : s20.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg20 .x21 (by decide)]; simp only [s19, s18, s17, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs16_x21]
  have h14 := step_ADDI (regions := regions) (s := s20) (by decide) hpc20 decode_92
  set s21 := (s20.setReg .x10 (s20.getReg .x8 + signExtend12 144)).setPC (pcAddr 93)
  have h15 := step_ADDI (regions := regions) (s := s21) (by decide) rfl decode_93
  set s22 := (s21.setReg .x11 (s21.getReg .x8 + signExtend12 0)).setPC (pcAddr 94)
  have h16 := step_ADDI (regions := regions) (s := s22) (by decide) rfl decode_94
  set s23 := (s22.setReg .x12 (s22.getReg .x8 + signExtend12 72)).setPC (pcAddr 95)
  have h17 := step_JAL (regions := regions) (s := s23) (target := PC_bi_mul) (by decide) (by decide) rfl decode_95 (by decide)
  set s24 := (s23.setReg .x1 (pcAddr 96)).setPC (pcAddr PC_bi_mul)
  have hpre5 := ((h14.trans h15).trans h16).trans h17
  have hreg_s2024 : RegsEqOutside ClobLLL s20 s24 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide); have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11' : r ≠ .x11 := fun h => hr (by subst h; decide); have h12' : r ≠ .x12 := fun h => hr (by subst h; decide)
    simp only [s24, s23, s22, s21, getReg_setPC, getReg_setReg_ne _ _ h1', getReg_setReg_ne _ _ h12', getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h10']
  have hmem_s2024 : MemEq s20 s24 := fun _ => by simp only [s24, s23, s22, s21, getMem_setPC, getMem_setReg]
  obtain ⟨s25, hmul3, hpc25, hreg25, hmem25, ht2_25_u⟩ :=
    bi_mul_spec env (s := s24) (valid_tSlot env (idx := 2) (by decide)) (valid_tSlot env (idx := 0) (by decide))
      (valid_tSlot env (idx := 1) (by decide)) (tSlot_disj_tSlot (by decide)) (tSlot_disj_tSlot (by decide))
      (retIdx := 96) (by decide) rfl
      (by simp only [s24, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s24, s23, s22, s21, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs20_s0]
          unfold tSlot; exact addr_add_imm (base := sb) (off := 144) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide))
      (by simp only [s24, s23, s22, s21, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs20_s0]
          unfold tSlot; simp only [mul_zero, Nat.add_zero]; exact addr_add_zero sb (by unfold SCRATCH_BYTES at hsb_lt; omega))
      (by simp only [s24, s23, s22, s21, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs20_s0]
          unfold tSlot; exact addr_add_imm (base := sb) (off := 72) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide))
  have ht2_25 : readBigS s25 (tSlot sb 2) = 6 * (dnext * dprev + lam * lam) := by
    have ha : readBigS s24 (tSlot sb 0) = dnext * dprev + lam * lam := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s2024 _,
          readBigS_frame (by unfold tSlot SCRATCH_BYTES at *; omega) (tSlot_disj_tSlot (by decide)) hmem20,
          readBigS_eq_of_limbs fun _ _ => hmem_s1619 _, ht0_16]
    have hb : readBigS s24 (tSlot sb 1) = 6 := (readBigS_eq_of_limbs fun _ _ => hmem_s2024 _).trans ht1_20_val
    rw [bi_mul_signed ht2_25_u (by rw [ha, hb, mul_comm]; exact hf_lhs), ha, hb, mul_comm]
  -- PC 96..102: T1 := M[m-1, m-1]^2 (= dm^2)
  have hs25_s0 : s25.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg25 .x8 (by decide), hreg_s2024 .x8 (by decide), hs20_s0]
  have hs25_x21 : s25.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg25 .x21 (by decide)]; simp only [s24, s23, s22, s21, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs20_x21]
  have h18 := step_ADDI (regions := regions) (s := s25) (by decide) hpc25 decode_96
  set s26 := (s25.setReg .x10 (s25.getReg .x8 + signExtend12 72)).setPC (pcAddr 97)
  have hs26_x10 : s26.getReg .x10 = BitVec.ofNat 64 (tSlot sb 1) := by
    simp only [s26, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs25_s0]
    unfold tSlot; exact addr_add_imm (base := sb) (off := 72) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)
  obtain ⟨s27, hm_m11, hpc27, hreg27, hmem27, hs27_x11⟩ :=
    step_call_m_addr env (s := s26) (pc0 := 97) (i := m - 1) (j := m - 1) (by decide) (by omega) le_rfl (by decide) (by decide)
      rfl decode_97 decode_98 decode_99 decode_100 (by decide)
      (by simp only [s26, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs25_s0, sb])
      (by simp only [s26, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs25_x21])
      (by simp only [s26, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs25_x21])
  have h19 := step_ADDI (regions := regions) (s := s27) (by decide) hpc27 decode_101
  set s28 := (s27.setReg .x12 (s27.getReg .x11 + signExtend12 0)).setPC (pcAddr 102)
  have h20 := step_JAL (regions := regions) (s := s28) (target := PC_bi_mul) (by decide) (by decide) rfl decode_102 (by decide)
  set s29 := (s28.setReg .x1 (pcAddr 103)).setPC (pcAddr PC_bi_mul)
  have hpre6 := ((h18.trans hm_m11).trans h19).trans h20
  have hreg_s2529 : RegsEqOutside ClobLLL s25 s29 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide); have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h12' : r ≠ .x12 := fun h => hr (by subst h; decide)
    simp only [s29, s28, getReg_setPC, getReg_setReg_ne _ _ h1', getReg_setReg_ne _ _ h12']; rw [(hreg27.mono (by decide)) r hr]
    simp only [s26, getReg_setPC, getReg_setReg_ne _ _ h10']
  have hmem_s2529 : MemEq s25 s29 := fun a =>
    (show s29.getMem a = s27.getMem a from rfl).trans ((hmem27 a).trans (show s26.getMem a = s25.getMem a from rfl))
  obtain ⟨s30, hmul4, hpc30, hreg30, hmem30, ht1_30_u⟩ :=
    bi_mul_spec env (s := s29) (valid_tSlot env (idx := 1) (by decide))
      (valid_mSlot env (i := m - 1) (j := m - 1) (by omega) le_rfl)
      (valid_mSlot env (i := m - 1) (j := m - 1) (by omega) le_rfl)
      (tSlot_disj_mSlot (by decide)) (tSlot_disj_mSlot (by decide)) (retIdx := 103) (by decide) rfl
      (by simp only [s29, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s29, s28, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg27 .x10 (by decide), hs26_x10])
      (by simp only [s29, s28, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs27_x11])
      (by simp only [s29, s28, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs27_x11]
          exact addr_add_zero _ (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb_lt; omega))
  have hmem_s25 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1, tSlot sb 2] s s25 := by
    have hm1 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1, tSlot sb 2] s s5 :=
      (MemEqOutsideSlots.ofMemEq hmem_s4).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem5)
    have hm2 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1, tSlot sb 2] s5 s11 :=
      (MemEqOutsideSlots.ofMemEq hmem_s510).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem11)
    have hm3 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1, tSlot sb 2] s11 s16 :=
      (MemEqOutsideSlots.ofMemEq hmem_s1115).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem16)
    have hm4 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1, tSlot sb 2] s16 s20 :=
      (MemEqOutsideSlots.ofMemEq hmem_s1619).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem20)
    have hm5 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1, tSlot sb 2] s20 s25 :=
      (MemEqOutsideSlots.ofMemEq hmem_s2024).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem25)
    exact (((hm1.trans hm2).trans hm3).trans hm4).trans hm5
  have ht1_30 : readBigS s30 (tSlot sb 1) = dm * dm := by
    have ha : readBigS s29 (mSlot sb (m - 1) (m - 1)) = dm := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s2529 _,
          readBigS_frame_slots (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb_lt; omega)
            (fun b hb => by simp at hb; rcases hb with rfl | rfl | rfl <;> exact (tSlot_disj_mSlot (by decide)).symm) hmem_s25,
          hM ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩ le_rfl, bareissFinal_diag]
      exact congrArg (gramDet B) (Nat.sub_add_cancel hm1)
    rw [bi_mul_signed ht1_30_u (by rw [ha]; exact hf_dm2), ha]
  -- PC 103..105: T3 := 5
  have hs30_s0 : s30.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg30 .x8 (by decide), hreg_s2529 .x8 (by decide), hs25_s0]
  have hs30_x21 : s30.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg30 .x21 (by decide)]; simp only [s29, s28, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg27 .x21 (by decide)]; simp only [s26, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs25_x21]
  have h21 := step_ADDI (regions := regions) (s := s30) (by decide) hpc30 decode_103
  set s31 := (s30.setReg .x10 (s30.getReg .x8 + signExtend12 216)).setPC (pcAddr 104)
  have h22 := step_ADDI (regions := regions) (s := s31) (by decide) rfl decode_104
  set s32 := (s31.setReg .x11 (s31.getReg .x0 + signExtend12 5)).setPC (pcAddr 105)
  have h23 := step_JAL (regions := regions) (s := s32) (target := PC_bi_from_s64) (by decide) (by decide) rfl decode_105 (by decide)
  set s33 := (s32.setReg .x1 (pcAddr 106)).setPC (pcAddr PC_bi_from_s64)
  have hpre7 := (h21.trans h22).trans h23
  have hreg_s3033 : RegsEqOutside ClobLLL s30 s33 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide); have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11' : r ≠ .x11 := fun h => hr (by subst h; decide)
    simp only [s33, s32, s31, getReg_setPC, getReg_setReg_ne _ _ h1', getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h10']
  have hmem_s3033 : MemEq s30 s33 := fun _ => by simp only [s33, s32, s31, getMem_setPC, getMem_setReg]
  obtain ⟨s34, hf5, hpc34, hreg34, hmem34, ht3_34⟩ :=
    bi_from_s64_spec env (s := s33) (valid_tSlot env (idx := 3) (by decide)) (retIdx := 106) (by decide) rfl
      (by simp only [s33, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s33, s32, s31, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs30_s0]
          unfold tSlot; exact addr_add_imm (base := sb) (off := 216) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)) rfl
  have ht3_34_val : readBigS s34 (tSlot sb 3) = 5 := by
    rw [ht3_34]; simp only [s33, s32, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
  -- PC 106..109: T5 := T1 * T3 (= 5 * dm^2)
  have hs34_s0 : s34.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg34 .x8 (by decide), hreg_s3033 .x8 (by decide), hs30_s0]
  have hs34_x21 : s34.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg34 .x21 (by decide)]; simp only [s33, s32, s31, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs30_x21]
  have h24 := step_ADDI (regions := regions) (s := s34) (by decide) hpc34 decode_106
  set s35 := (s34.setReg .x10 (s34.getReg .x8 + signExtend12 360)).setPC (pcAddr 107)
  have h25 := step_ADDI (regions := regions) (s := s35) (by decide) rfl decode_107
  set s36 := (s35.setReg .x11 (s35.getReg .x8 + signExtend12 72)).setPC (pcAddr 108)
  have h26 := step_ADDI (regions := regions) (s := s36) (by decide) rfl decode_108
  set s37 := (s36.setReg .x12 (s36.getReg .x8 + signExtend12 216)).setPC (pcAddr 109)
  have h27 := step_JAL (regions := regions) (s := s37) (target := PC_bi_mul) (by decide) (by decide) rfl decode_109 (by decide)
  set s38 := (s37.setReg .x1 (pcAddr 110)).setPC (pcAddr PC_bi_mul)
  have hpre8 := ((h24.trans h25).trans h26).trans h27
  have hreg_s3438 : RegsEqOutside ClobLLL s34 s38 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide); have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11' : r ≠ .x11 := fun h => hr (by subst h; decide); have h12' : r ≠ .x12 := fun h => hr (by subst h; decide)
    simp only [s38, s37, s36, s35, getReg_setPC, getReg_setReg_ne _ _ h1', getReg_setReg_ne _ _ h12', getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h10']
  have hmem_s3438 : MemEq s34 s38 := fun _ => by simp only [s38, s37, s36, s35, getMem_setPC, getMem_setReg]
  obtain ⟨s39, hmul5, hpc39, hreg39, hmem39, ht5_39_u⟩ :=
    bi_mul_spec env (s := s38) (valid_tSlot env (idx := 5) (by decide)) (valid_tSlot env (idx := 1) (by decide))
      (valid_tSlot env (idx := 3) (by decide)) (tSlot_disj_tSlot (by decide)) (tSlot_disj_tSlot (by decide))
      (retIdx := 110) (by decide) rfl
      (by simp only [s38, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s38, s37, s36, s35, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs34_s0]
          unfold tSlot; exact addr_add_imm (base := sb) (off := 360) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide))
      (by simp only [s38, s37, s36, s35, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs34_s0]
          unfold tSlot; exact addr_add_imm (base := sb) (off := 72) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide))
      (by simp only [s38, s37, s36, s35, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs34_s0]
          unfold tSlot; exact addr_add_imm (base := sb) (off := 216) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide))
  have ht5_39 : readBigS s39 (tSlot sb 5) = 5 * (dm * dm) := by
    have ha : readBigS s38 (tSlot sb 1) = dm * dm := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s3438 _,
          readBigS_frame (by unfold tSlot SCRATCH_BYTES at *; omega) (tSlot_disj_tSlot (by decide)) hmem34,
          readBigS_eq_of_limbs fun _ _ => hmem_s3033 _, ht1_30]
    have hb : readBigS s38 (tSlot sb 3) = 5 := (readBigS_eq_of_limbs fun _ _ => hmem_s3438 _).trans ht3_34_val
    rw [bi_mul_signed ht5_39_u (by rw [ha, hb, mul_comm]; exact hf_rhs), ha, hb, mul_comm]
  -- PC 110..112: x10 := bi_slt(T2, T5)
  have hs39_s0 : s39.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg39 .x8 (by decide), hreg_s3438 .x8 (by decide), hs34_s0]
  have hs39_x21 : s39.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg39 .x21 (by decide)]; simp only [s38, s37, s36, s35, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs34_x21]
  have h28 := step_ADDI (regions := regions) (s := s39) (by decide) hpc39 decode_110
  set s40 := (s39.setReg .x10 (s39.getReg .x8 + signExtend12 144)).setPC (pcAddr 111)
  have h29 := step_ADDI (regions := regions) (s := s40) (by decide) rfl decode_111
  set s41 := (s40.setReg .x11 (s40.getReg .x8 + signExtend12 360)).setPC (pcAddr 112)
  have h30 := step_JAL (regions := regions) (s := s41) (target := PC_bi_slt) (by decide) (by decide) rfl decode_112 (by decide)
  set s42 := (s41.setReg .x1 (pcAddr 113)).setPC (pcAddr PC_bi_slt)
  have hpre9 := (h28.trans h29).trans h30
  have hreg_s3942 : RegsEqOutside ClobLLL s39 s42 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide); have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11' : r ≠ .x11 := fun h => hr (by subst h; decide)
    simp only [s42, s41, s40, getReg_setPC, getReg_setReg_ne _ _ h1', getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h10']
  have hmem_s3942 : MemEq s39 s42 := fun _ => by simp only [s42, s41, s40, getMem_setPC, getMem_setReg]
  obtain ⟨t, hslt, hpc_t, hreg_t, hmem_t, hx10_t⟩ :=
    bi_slt_spec env (s := s42) (valid_tSlot env (idx := 2) (by decide)) (valid_tSlot env (idx := 5) (by decide))
      (retIdx := 113) (by decide) rfl
      (by simp only [s42, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s42, s41, s40, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs39_s0]
          unfold tSlot; exact addr_add_imm (base := sb) (off := 144) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide))
      (by simp only [s42, s41, s40, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs39_s0]
          unfold tSlot; exact addr_add_imm (base := sb) (off := 360) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide))
  have hmem_2539 : MemEqOutsideSlots [tSlot sb 1, tSlot sb 3, tSlot sb 5] s25 s39 := by
    have hm1 : MemEqOutsideSlots [tSlot sb 1, tSlot sb 3, tSlot sb 5] s25 s30 :=
      (MemEqOutsideSlots.ofMemEq hmem_s2529).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem30)
    have hm2 : MemEqOutsideSlots [tSlot sb 1, tSlot sb 3, tSlot sb 5] s30 s34 :=
      (MemEqOutsideSlots.ofMemEq hmem_s3033).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem34)
    have hm3 : MemEqOutsideSlots [tSlot sb 1, tSlot sb 3, tSlot sb 5] s34 s39 :=
      (MemEqOutsideSlots.ofMemEq hmem_s3438).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem39)
    exact (hm1.trans hm2).trans hm3
  have ht0_t : readBigS t (tSlot sb 0) = dnext * dprev + lam ^ 2 := by
    have hmem_16t : MemEqOutsideSlots [tSlot sb 1, tSlot sb 2, tSlot sb 3, tSlot sb 5] s16 t := by
      have hm1 : MemEqOutsideSlots [tSlot sb 1, tSlot sb 2, tSlot sb 3, tSlot sb 5] s16 s20 :=
        (MemEqOutsideSlots.ofMemEq hmem_s1619).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem20)
      have hm2 : MemEqOutsideSlots [tSlot sb 1, tSlot sb 2, tSlot sb 3, tSlot sb 5] s20 s25 :=
        (MemEqOutsideSlots.ofMemEq hmem_s2024).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem25)
      have hm3 : MemEqOutsideSlots [tSlot sb 1, tSlot sb 2, tSlot sb 3, tSlot sb 5] s25 s39 :=
        hmem_2539.mono (by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl)))
      exact ((hm1.trans hm2).trans hm3).trans (MemEqOutsideSlots.ofMemEq fun a => (hmem_t a).trans (hmem_s3942 a))
    rw [readBigS_frame_slots (by unfold tSlot SCRATCH_BYTES at *; omega)
      (fun b hb => by simp at hb; rcases hb with rfl | rfl | rfl | rfl <;> exact tSlot_disj_tSlot (by decide)) hmem_16t,
      ht0_16, sq]
  have ht2_42 : readBigS s42 (tSlot sb 2) = 6 * (dnext * dprev + lam ^ 2) := by
    rw [readBigS_eq_of_limbs fun _ _ => hmem_s3942 _,
        readBigS_frame_slots (by unfold tSlot SCRATCH_BYTES at *; omega)
          (fun b hb => by simp at hb; rcases hb with rfl | rfl | rfl <;> exact tSlot_disj_tSlot (by decide)) hmem_2539,
        ht2_25, sq]
  have ht5_42 : readBigS s42 (tSlot sb 5) = 5 * dm ^ 2 := by
    rw [readBigS_eq_of_limbs fun _ _ => hmem_s3942 _, ht5_39, sq]
  rw [ht2_42, ht5_42] at hx10_t
  have hreg_all : RegsEqOutside ClobLLL s t :=
    (((((((((((((((hreg_s4.trans (hreg5.mono ClobMul_sub_LLL)).trans hreg_s510).trans
      (hreg11.mono ClobMul_sub_LLL)).trans hreg_s1115).trans (hreg16.mono ClobLeaf_sub_LLL)).trans
      hreg_s1619).trans (hreg20.mono ClobLeaf_sub_LLL)).trans hreg_s2024).trans
      (hreg25.mono ClobMul_sub_LLL)).trans hreg_s2529).trans (hreg30.mono ClobMul_sub_LLL)).trans
      hreg_s3033).trans (hreg34.mono ClobLeaf_sub_LLL)).trans hreg_s3438).trans
      (hreg39.mono ClobMul_sub_LLL)).trans hreg_s3942 |>.trans (hreg_t.mono ClobLeaf_sub_LLL)
  have hmem_all : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1, tSlot sb 2, tSlot sb 3, tSlot sb 5] s t := by
    have hm1 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1, tSlot sb 2, tSlot sb 3, tSlot sb 5] s s25 :=
      hmem_s25.mono (by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)))
    have hm2 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1, tSlot sb 2, tSlot sb 3, tSlot sb 5] s25 s39 :=
      hmem_2539.mono (by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr (Or.inl rfl))); exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    exact (hm1.trans hm2).trans (MemEqOutsideSlots.ofMemEq fun a => (hmem_t a).trans (hmem_s3942 a))
  have ht_x21 : t.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg_t .x21 (by decide)]; simp only [s42, s41, s40, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs39_x21]
  have hruns := ((((((((((((((((hpre1.trans hmul1).trans hpre2).trans hmul2).trans hpre3).trans hadd).trans
    hpre4).trans hf6).trans hpre5).trans hmul3).trans hpre6).trans hmul4).trans hpre7).trans hf5).trans
    hpre8).trans hmul5).trans hpre9).trans hslt
  exact ⟨t, hruns.weaken (by decide), hpc_t, hreg_all, hmem_all, ht_x21, ht0_t, hx10_t⟩

/-! ## 3. Outer LLL Loop (`PC 11..245`) with Per-Index Swap Budget & Exact Potential -/

/-- Full outer-loop invariant at `PC = 11` tracking per-index swap counts `sw : Nat → Nat`. -/
structure LLLInv {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    (B0 : Basis k) (s : State) (B : Basis k) (sw : Nat → Nat) (m : Nat) : Prop where
  hm1 : 1 ≤ m
  hmk : m ≤ k
  hdet : B.det ≠ 0
  hdet_abs : |B.det| = |B0.det|
  hlat : ∀ v : Vector k, InLattice B v → InLattice B0 v
  hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39
  hcol : ∀ c : Fin k, normSq (col B c) < (2 : ℝ) ^ 41
  hsw_le : ∀ t : Nat, 1 ≤ t → t < k → sw t ≤ maxSwapsFor t
  hdet_shrink : ∀ t : Nat, 1 ≤ t → t < k →
    (6 : Int) ^ (sw t) * gramDet B t ≤ (5 : Int) ^ (sw t) * gramDet B0 t
  hsr_pre : ∀ i j : Fin k, i.val < m → j.val < i.val →
    2 * |bareissFinal B i j| ≤ gramDet B (j.val + 1)
  hlov_pre : ∀ t : Nat, (ht1 : 1 ≤ t) → (htm : t < m) →
    (5 : Int) * (gramDet B t) ^ 2 ≤
      (6 : Int) * (gramDet B (t + 1) * gramDet B (t - 1) +
        (bareissFinal B ⟨t, by omega⟩ ⟨t - 1, by omega⟩) ^ 2)
  hB : HoldsBasis s B
  ht4 : readBigS s (tSlot regions.scratch.1 4) = 1
  hM : ∀ i j : Fin k, j.val ≤ i.val →
    readBigS s (mSlot regions.scratch.1 i.val j.val) = bareissFinal B i j
  hpc : s.pc = pcAddr 11
  hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1
  hs1 : s.getReg .x9 = BitVec.ofNat 64 k
  hs2 : s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8)
  hs3 : s.getReg .x19 = BitVec.ofNat 64 regions.output.1
  hs4 : s.getReg .x20 = BitVec.ofNat 64 m

/-- One outer iteration of `lll_loop` when `m < k` (`PC 11 → PC 11`):
    either advances `m → m + 1` in `stepCyc m` cycles, OR performs an `O(k)` incremental
    Lovász swap incrementing `sw m` (with `sw m < maxSwapsFor m`) in `stepCyc m + swapCyc k m` cycles! -/
private lemma lll_outer_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B0 B : Basis k} {s : State} {sw : Nat → Nat} {m : Nat}
    (hD0 : ∀ t : Nat, 1 ≤ t → t < k → gramDet B0 t < (2 : Int) ^ (39 * t))
    (hinv : LLLInv env B0 s B sw m) (hmk : m < k) :
    (∃ (B' : Basis k) (t : State),
      RunsLe regions s t (stepCyc m) ∧
      LLLInv env B0 t B' sw (m + 1)) ∨
    (sw m < maxSwapsFor m ∧
      ∃ (B' : Basis k) (t : State),
        RunsLe regions s t (stepCyc m + swapCyc k m) ∧
        LLLInv env B0 t B' (fun idx => if idx = m then sw m + 1 else sw idx)
          (if m = 1 then 1 else m - 1)) := by
  set sb := regions.scratch.1
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hm1 : 1 ≤ m := hinv.hm1
  have hsb_lt := env.scratch_end_lt
  -- PC 11..12: BGE x20, x9 (not taken); ADDI x21, x20, -1
  have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hinv.hpc decode_11
    (by rw [hinv.hs4, hinv.hs1]; exact bge_lt_false (by omega) (by omega) hmk)
  set s1 := s.setPC (pcAddr 12)
  have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_12
  set s2 := (s1.setReg .x21 (s1.getReg .x20 + signExtend12 (-1))).setPC (pcAddr 13)
  have hreg_s2 : RegsEqOutside ClobLLL s s2 := by
    intro r hr; have h21 : r ≠ .x21 := fun h => hr (by subst h; decide)
    simp only [s2, s1, getReg_setPC, getReg_setReg_ne _ _ h21]
  have hs2_x21 : s2.getReg .x21 = (if m = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (m - 1)) := by
    rw [if_neg (by omega)]
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hinv.hs4]
    exact bv_sub_one hm1 (by omega)
  have hread2 : ∀ a, s2.getMem a = s.getMem a := fun _ => by simp only [s2, s1, getMem_setPC, getMem_setReg]
  -- Size reduction: PC 13..62
  obtain ⟨B1, s3, hsr_run, hpc3, hreg3, hdet1, hlat1, hgs1, hcol1_ne, hgd1, hred1, hB1, ht4_1, hM1⟩ :=
    sr_loop_aux env hm1 hmk m le_rfl B s2 hinv.hdet hinv.hgs hinv.hsr_pre
      (fun l h1' h2' => by omega)
      (fun l hlm => by
        simp only [Nat.sub_self, Nat.add_zero]
        exact mu_abs_lt_initial_m hk8 B hinv.hdet hinv.hgs (m := ⟨m, hmk⟩) (l := l) hlm (hinv.hcol ⟨m, hmk⟩))
      (fun r c => (hread2 _).trans (hinv.hB r c))
      ((readBigS_eq_of_limbs fun _ _ => hread2 _).trans hinv.ht4)
      (fun i l hli => (readBigS_eq_of_limbs fun _ _ => hread2 _).trans (hinv.hM i l hli))
      rfl (by rw [hreg_s2 .x8 (by decide), hinv.hs0]) (by rw [hreg_s2 .x9 (by decide), hinv.hs1])
      (by rw [hreg_s2 .x18 (by decide), hinv.hs2]) (by rw [hreg_s2 .x20 (by decide), hinv.hs4]) hs2_x21
  have hdet1_ne : B1.det ≠ 0 := hdet1 ▸ hinv.hdet
  have hdet1_abs : |B1.det| = |B0.det| := by rw [hdet1, hinv.hdet_abs]
  have hgs1_lt : ∀ l : Fin k, normSq (gs B1 l) < (2 : ℝ) ^ 39 := fun l => by rw [hgs1 l]; exact hinv.hgs l
  have hcol1_lt : ∀ c : Fin k, normSq (col B1 c) < (2 : ℝ) ^ 41 := by
    intro c
    by_cases hcm : c.val = m
    · have hce : c = ⟨m, hmk⟩ := Fin.ext hcm; subst hce
      exact normSq_col_lt_of_sizeReduced hk8 B1 hdet1_ne hgs1_lt ⟨m, hmk⟩ (fun l hlm => hred1 ⟨m, hmk⟩ l le_rfl hlm)
    · rw [hcol1_ne c hcm]; exact hinv.hcol c
  have hlov1_pre : ∀ t : Nat, (ht1 : 1 ≤ t) → (htm : t < m) →
      (5 : Int) * (gramDet B1 t) ^ 2 ≤
        (6 : Int) * (gramDet B1 (t + 1) * gramDet B1 (t - 1) +
          (bareissFinal B1 ⟨t, by omega⟩ ⟨t - 1, by omega⟩) ^ 2) := by
    intro t ht1 htm
    have hbf : bareissFinal B1 ⟨t, by omega⟩ ⟨t - 1, by omega⟩ = bareissFinal B ⟨t, by omega⟩ ⟨t - 1, by omega⟩ := by
      have hreal : (bareissFinal B1 ⟨t, by omega⟩ ⟨t - 1, by omega⟩ : ℝ) =
          (bareissFinal B ⟨t, by omega⟩ ⟨t - 1, by omega⟩ : ℝ) := by
        rw [bareissFinal_lower _ (by dsimp; omega), bareissFinal_lower _ (by dsimp; omega),
            bareissInt_mu B1 hdet1_ne, bareissInt_mu B hinv.hdet, hgd1 _ (by omega)]
        have hmu_eq : mu B1 ⟨t, by omega⟩ ⟨t - 1, by omega⟩ = mu B ⟨t, by omega⟩ ⟨t - 1, by omega⟩ := by
          unfold mu; rw [hcol1_ne ⟨t, by omega⟩ (by dsimp; omega), hgs1]
        rw [hmu_eq]
      exact Int.cast_injective (α := ℝ) hreal
    rw [hgd1 t (by omega), hgd1 (t + 1) (by omega), hgd1 (t - 1) (by omega), hbf]
    exact hinv.hlov_pre t ht1 htm
  -- Lovász check: PC 62..113
  have hs3_s0 : s3.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg3 .x8 (by decide), hreg_s2 .x8 (by decide), hinv.hs0]
  have hs3_s1 : s3.getReg .x9 = BitVec.ofNat 64 k := by rw [hreg3 .x9 (by decide), hreg_s2 .x9 (by decide), hinv.hs1]
  have hs3_s2 : s3.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) := by rw [hreg3 .x18 (by decide), hreg_s2 .x18 (by decide), hinv.hs2]
  have hs3_s3 : s3.getReg .x19 = BitVec.ofNat 64 regions.output.1 := by rw [hreg3 .x19 (by decide), hreg_s2 .x19 (by decide), hinv.hs3]
  have hs3_s4 : s3.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg3 .x20 (by decide), hreg_s2 .x20 (by decide), hinv.hs4]
  have hsr_m : 2 * |bareissFinal B1 ⟨m, hmk⟩ ⟨m - 1, by omega⟩| ≤ gramDet B1 m := by
    have h1' := hred1 ⟨m, hmk⟩ ⟨m - 1, by omega⟩ le_rfl (by dsimp; omega)
    simpa [Nat.sub_add_cancel hm1] using h1'
  obtain ⟨s4, hlov_run, hpc4, hreg4, hmem4, hx21_4, ht0_4, hx10_4⟩ :=
    lovasz_check_spec env hdet1_ne hgs1_lt hm1 hmk hsr_m ht4_1 hM1 hpc3 hs3_s0 hs3_s4
  have hB4 : HoldsBasis s4 B1 :=
    holdsBasis_of_memEqOutsideSlots env
      (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl | rfl | rfl <;> unfold tSlot <;> omega)
      hB1 hmem4
  have ht4_4 : readBigS s4 (tSlot regions.scratch.1 4) = 1 := by
    rw [readBigS_frame_slots (by unfold tSlot SCRATCH_BYTES at *; omega)
      (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl | rfl | rfl <;> exact tSlot_disj_tSlot (by decide)) hmem4, ht4_1]
  have hM4 : ∀ i j : Fin k, j.val ≤ i.val → readBigS s4 (mSlot regions.scratch.1 i.val j.val) = bareissFinal B1 i j := by
    intro i j hji
    have htri := Bareiss.triIdx_lt_36 (show i.val < 8 by omega) hji
    rw [readBigS_frame_slots (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb_lt; omega)
      (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl | rfl | rfl <;> exact (tSlot_disj_mSlot (by decide)).symm)
      hmem4, hM1 i j hji]
  have hs4_s0 : s4.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg4 .x8 (by decide), hs3_s0]
  have hs4_s1 : s4.getReg .x9 = BitVec.ofNat 64 k := by rw [hreg4 .x9 (by decide), hs3_s1]
  have hs4_s2 : s4.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) := by rw [hreg4 .x18 (by decide), hs3_s2]
  have hs4_s3 : s4.getReg .x19 = BitVec.ofNat 64 regions.output.1 := by rw [hreg4 .x19 (by decide), hs3_s3]
  have hs4_s4 : s4.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg4 .x20 (by decide), hs3_s4]
  -- Branch at PC 113: BEQ x10, x0, 520 (-> PC 243 = advance)
  by_cases hfail : (6 : Int) * (gramDet B1 (m + 1) * gramDet B1 (m - 1) +
      (bareissFinal B1 ⟨m, hmk⟩ ⟨m - 1, by omega⟩) ^ 2) < (5 : Int) * (gramDet B1 m) ^ 2
  · -- SWAP BRANCH (PC 113..242): O(k) incremental swap + update!
    right
    have hx10_1 : s4.getReg .x10 = 1 := by rw [hx10_4, if_pos hfail]
    have hbr := step_BEQ_notTaken (regions := regions) (s := s4) (by decide) hpc4 decode_113
      (by rw [hx10_1, getReg_x0]; decide)
    set s5 := s4.setPC (pcAddr 114)
    set B2 := swapCols B1 ⟨m - 1, by omega⟩ ⟨m, hmk⟩
    have hs5_mem : ∀ addr, readBigS s5 addr = readBigS s4 addr := fun _ => readBigS_eq_of_limbs fun _ _ => rfl
    obtain ⟨s6, hswap_run, hpc6, hreg6, hB6, ht4_6, hM6⟩ :=
      lll_swap_and_update_spec env (s := s5) hdet1_ne hgs1_lt hcol1_lt hm1 hmk hsr_m
        hB4 ((hs5_mem _).trans ht0_4) ((hs5_mem _).trans ht4_4)
        (fun i j hji => (hs5_mem _).trans (hM4 i j hji)) rfl
        (by simp only [s5, getReg_setPC, hs4_s0, sb])
        (by simp only [s5, getReg_setPC, hs4_s1])
        (by simp only [s5, getReg_setPC, hs4_s2])
        (by simp only [s5, getReg_setPC, hs4_s4])
        (by simp only [s5, getReg_setPC, hx21_4])
    -- Mathematical invariants for B2
    have hne_fin : (⟨m - 1, by omega⟩ : Fin k) ≠ ⟨m, hmk⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hdet2 : B2.det = -B1.det := det_swapCols B1 hne_fin
    have hdet2_ne : B2.det ≠ 0 := by rw [hdet2]; exact neg_ne_zero.mpr hdet1_ne
    have hdet2_abs : |B2.det| = |B0.det| := by rw [hdet2, abs_neg, hdet1_abs]
    have hlat2 : ∀ v : Vector k, InLattice B2 v → InLattice B0 v :=
      fun v hv => hinv.hlat v (hlat1 v (inLattice_swapCols hv))
    have hgs2_lt : ∀ l : Fin k, normSq (gs B2 l) < (2 : ℝ) ^ 39 :=
      (lovaszSwap_step B1 hdet1_ne (deltaNum := 5) (deltaDen := 6) hm1 hmk (by decide) (by decide) hgs1_lt hfail).1
    have hcol2_lt : ∀ c : Fin k, normSq (col B2 c) < (2 : ℝ) ^ 41 := by
      intro c
      have hcol_eq : col B2 c =
          if c = ⟨m - 1, by omega⟩ then col B1 ⟨m, hmk⟩
          else if c = ⟨m, hmk⟩ then col B1 ⟨m - 1, by omega⟩ else col B1 c := by
        funext r; dsimp only [col, B2, swapCols]
        by_cases h1' : c = ⟨m - 1, by omega⟩
        · simp [h1', col]
        · by_cases h2' : c = ⟨m, hmk⟩
          · simp [h1', h2', col, show m ≠ m - 1 by omega]
          · simp [h1', h2', col]
      rw [hcol_eq]; split; exact hcol1_lt _; split; exact hcol1_lt _; exact hcol1_lt _
    have hshrink_m_step : (6 : Int) * gramDet B2 m < (5 : Int) * gramDet B1 m :=
      lovaszSwap_gramDet_shrink B1 hdet1_ne (deltaNum := 5) (deltaDen := 6) hm1 hmk (by decide) hfail
    have hshrink_m : (6 : Int) ^ (sw m + 1) * gramDet B2 m ≤ (5 : Int) ^ (sw m + 1) * gramDet B0 m := by
      have hprev : (6 : Int) ^ (sw m) * gramDet B1 m ≤ (5 : Int) ^ (sw m) * gramDet B0 m := by
        rw [hgd1 m (by omega)]; exact hinv.hdet_shrink m hm1 hmk
      have h1' : (6 : Int) ^ (sw m) * ((6 : Int) * gramDet B2 m) ≤
          (6 : Int) ^ (sw m) * ((5 : Int) * gramDet B1 m) :=
        mul_le_mul_of_nonneg_left hshrink_m_step.le (pow_nonneg (by norm_num) (sw m))
      have h2' : (5 : Int) * ((6 : Int) ^ (sw m) * gramDet B1 m) ≤
          (5 : Int) * ((5 : Int) ^ (sw m) * gramDet B0 m) :=
        mul_le_mul_of_nonneg_left hprev (by norm_num)
      calc (6 : Int) ^ (sw m + 1) * gramDet B2 m
          = (6 : Int) ^ (sw m) * ((6 : Int) * gramDet B2 m) := by rw [pow_succ]; ring
        _ ≤ (6 : Int) ^ (sw m) * ((5 : Int) * gramDet B1 m) := h1'
        _ = (5 : Int) * ((6 : Int) ^ (sw m) * gramDet B1 m) := by ring
        _ ≤ (5 : Int) * ((5 : Int) ^ (sw m) * gramDet B0 m) := h2'
        _ = (5 : Int) ^ (sw m + 1) * gramDet B0 m := by rw [pow_succ]; ring
    have hsw_m_lt : sw m < maxSwapsFor m := by
      have hlt := swaps_lt_maxFor hm1 (hD0 m hm1 hmk) (gramDet_pos B2 hdet2_ne (by omega)) hshrink_m
      omega
    set sw' : Nat → Nat := fun idx => if idx = m then sw m + 1 else sw idx
    have hsw'_le : ∀ t : Nat, 1 ≤ t → t < k → sw' t ≤ maxSwapsFor t := by
      intro t ht1 htk; dsimp [sw']; split
      · rename_i heq; subst heq; omega
      · exact hinv.hsw_le t ht1 htk
    have hdet_shrink' : ∀ t : Nat, 1 ≤ t → t < k →
        (6 : Int) ^ (sw' t) * gramDet B2 t ≤ (5 : Int) ^ (sw' t) * gramDet B0 t := by
      intro t ht1 htk; dsimp [sw']; split
      · rename_i heq; subst heq; exact hshrink_m
      · rename_i hne
        rw [(swapCols_adj_gramDet B1 hdet1_ne hm1 hmk).1 t (by omega) hne, hgd1 t (by omega)]
        exact hinv.hdet_shrink t ht1 htk
    have hsr2_pre : ∀ i j : Fin k, i.val < (if m = 1 then 1 else m - 1) → j.val < i.val →
        2 * |bareissFinal B2 i j| ≤ gramDet B2 (j.val + 1) := by
      intro i j hi hji
      by_cases hm_eq : m = 1
      · rw [if_pos hm_eq] at hi; omega
      · rw [if_neg hm_eq] at hi
        rw [bareissFinal_swapCols_prefix B1 hm1 hmk hi hji.le,
            gramDet_swapCols_prefix B1 hm1 hmk (by omega)]
        exact hred1 i j (by omega) hji
    have hlov2_pre : ∀ t : Nat, (ht1 : 1 ≤ t) → (htm : t < (if m = 1 then 1 else m - 1)) →
        (5 : Int) * (gramDet B2 t) ^ 2 ≤
          (6 : Int) * (gramDet B2 (t + 1) * gramDet B2 (t - 1) +
            (bareissFinal B2 ⟨t, by split at htm <;> omega⟩ ⟨t - 1, by split at htm <;> omega⟩) ^ 2) := by
      intro t ht1 htm
      by_cases hm_eq : m = 1
      · rw [if_pos hm_eq] at htm; omega
      · rw [if_neg hm_eq] at htm
        rw [gramDet_swapCols_prefix B1 hm1 hmk (by omega),
            gramDet_swapCols_prefix B1 hm1 hmk (by omega),
            gramDet_swapCols_prefix B1 hm1 hmk (by omega),
            bareissFinal_swapCols_prefix B1 hm1 hmk htm (by dsimp; omega)]
        exact hlov1_pre t ht1 (by omega)
    -- PC 239..242: m := max 1 (m - 1); jump to PC 11
    have hs6_s0 : s6.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg6 .x8 (by decide)]; simp only [s5, getReg_setPC, hs4_s0]
    have hs6_s1 : s6.getReg .x9 = BitVec.ofNat 64 k := by rw [hreg6 .x9 (by decide)]; simp only [s5, getReg_setPC, hs4_s1]
    have hs6_s2 : s6.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) := by rw [hreg6 .x18 (by decide)]; simp only [s5, getReg_setPC, hs4_s2]
    have hs6_s3 : s6.getReg .x19 = BitVec.ofNat 64 regions.output.1 := by rw [hreg6 .x19 (by decide)]; simp only [s5, getReg_setPC, hs4_s3]
    have hs6_s4 : s6.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg6 .x20 (by decide)]; simp only [s5, getReg_setPC, hs4_s4]
    have h2 := step_ADDI (regions := regions) (s := s6) (by decide) hpc6 decode_239
    set s7 := (s6.setReg .x5 (s6.getReg .x0 + signExtend12 1)).setPC (pcAddr 240)
    have hs7_x5 : s7.getReg .x5 = BitVec.ofNat 64 1 := by
      simp only [s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
    have hs7_s4 : s7.getReg .x20 = BitVec.ofNat 64 m := by
      simp only [s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_s4]
    by_cases hm_eq : m = 1
    · have h3 := step_BEQ_taken (regions := regions) (s := s7) (target := 11) (by decide) (by decide) rfl decode_240 (by decide)
        (by rw [hs7_s4, hs7_x5, hm_eq])
      set t := s7.setPC (pcAddr 11)
      have hruns := ((((((h0.trans h1).trans hsr_run).trans hlov_run).trans hbr).trans hswap_run).trans h2).trans h3
      refine ⟨hsw_m_lt, B2, t, hruns.weaken (by unfold stepCyc; omega),
        ⟨by simp [hm_eq], by simp [hm_eq]; omega, hdet2_ne, hdet2_abs, hlat2, hgs2_lt, hcol2_lt,
         hsw'_le, hdet_shrink', hsr2_pre, hlov2_pre, hB6, ht4_6, hM6, rfl,
         by simp only [t, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_s0, sb],
         by simp only [t, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_s1],
         by simp only [t, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_s2],
         by simp only [t, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_s3],
         by simp only [t, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_s4, hm_eq, ite_true]⟩⟩
    · have hbne : s7.getReg .x20 ≠ s7.getReg .x5 := by
        rw [hs7_s4, hs7_x5]; intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide)] at this; exact hm_eq this
      have h3 := step_BEQ_notTaken (regions := regions) (s := s7) (by decide) rfl decode_240 hbne
      set s8 := s7.setPC (pcAddr 241)
      have h4 := step_ADDI (regions := regions) (s := s8) (by decide) rfl decode_241
      set s9 := (s8.setReg .x20 (s8.getReg .x20 + signExtend12 (-1))).setPC (pcAddr 242)
      have h5 := step_JAL (regions := regions) (s := s9) (target := 11) (by decide) (by decide) rfl decode_242 (by decide)
      set t := (s9.setReg .x0 (pcAddr 243)).setPC (pcAddr 11)
      have ht_eq : t = s9.setPC (pcAddr 11) := rfl
      have hruns := ((((((((h0.trans h1).trans hsr_run).trans hlov_run).trans hbr).trans hswap_run).trans h2).trans h3).trans h4).trans h5
      refine ⟨hsw_m_lt, B2, t, hruns.weaken (by unfold stepCyc; omega),
        ⟨by rw [if_neg hm_eq]; omega, by rw [if_neg hm_eq]; omega, hdet2_ne, hdet2_abs, hlat2, hgs2_lt, hcol2_lt,
         hsw'_le, hdet_shrink', hsr2_pre, hlov2_pre, hB6, ht4_6, hM6, rfl,
         by simp only [ht_eq, s9, s8, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_s0, sb],
         by simp only [ht_eq, s9, s8, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_s1],
         by simp only [ht_eq, s9, s8, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_s2],
         by simp only [ht_eq, s9, s8, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_s3],
         by simp only [ht_eq, s9, s8, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs6_s4, hm_eq, ite_false]
            exact bv_sub_one hm1 (by omega)⟩⟩
  · -- ADVANCE BRANCH (PC 113 -> PC 243..244 -> PC 11)
    left
    have hlov_m : (5 : Int) * (gramDet B1 m) ^ 2 ≤
        (6 : Int) * (gramDet B1 (m + 1) * gramDet B1 (m - 1) +
          (bareissFinal B1 ⟨m, hmk⟩ ⟨m - 1, by omega⟩) ^ 2) := not_lt.mp hfail
    have hx10_0 : s4.getReg .x10 = 0 := by rw [hx10_4, if_neg hfail]
    have hbr := step_BEQ_taken (regions := regions) (s := s4) (target := 243) (by decide) (by decide) hpc4 decode_113 (by decide)
      (by rw [hx10_0, getReg_x0])
    set s5 := s4.setPC (pcAddr 243)
    have h2 := step_ADDI (regions := regions) (s := s5) (by decide) rfl decode_243
    set s6 := (s5.setReg .x20 (s5.getReg .x20 + signExtend12 1)).setPC (pcAddr 244)
    have h3 := step_JAL (regions := regions) (s := s6) (target := 11) (by decide) (by decide) rfl decode_244 (by decide)
    set t := (s6.setReg .x0 (pcAddr 245)).setPC (pcAddr 11)
    have ht_eq : t = s6.setPC (pcAddr 11) := rfl
    have hruns := (((((h0.trans h1).trans hsr_run).trans hlov_run).trans hbr).trans h2).trans h3
    refine ⟨B1, t, hruns.weaken (by unfold stepCyc; omega),
      ⟨by omega, by omega, hdet1_ne, hdet1_abs, fun v hv => hinv.hlat v (hlat1 v hv),
       hgs1_lt, hcol1_lt, hinv.hsw_le,
       fun t' ht1 htk => by rw [hgd1 t' (by omega)]; exact hinv.hdet_shrink t' ht1 htk,
       fun i j hi hji => hred1 i j (by omega) hji,
       fun t' ht1 htm => by
         by_cases heq : t' = m
         · subst heq; exact hlov_m
         · exact hlov1_pre t' ht1 (by omega),
       hB4, ht4_4, hM4, rfl,
       by simp only [ht_eq, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_s0, sb],
       by simp only [ht_eq, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_s1],
       by simp only [ht_eq, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_s2],
       by simp only [ht_eq, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_s3],
       by simp only [ht_eq, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs4_s4]
          exact bv_add_one (by omega)⟩⟩

/-- Full `lll_loop` termination and correctness with exact potential cycle bound `lllPotCyc k m rem + 1`. -/
private lemma lll_loop_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B0 : Basis k} (hD0 : ∀ t : Nat, 1 ≤ t → t < k → gramDet B0 t < (2 : Int) ^ (39 * t)) :
    ∀ (fuel : Nat) (B : Basis k) (s : State) (sw : Nat → Nat) (m : Nat),
      2 * (∑ t ∈ Finset.Ico 1 k, (maxSwapsFor t - sw t)) + (k - m) ≤ fuel →
      LLLInv env B0 s B sw m →
      ∃ (Bfin : Basis k) (t : State),
        RunsLe regions s t (lllPotCyc k m (fun idx => maxSwapsFor idx - sw idx) + 1) ∧
        t.pc = pcAddr 245 ∧
        Bfin.det ≠ 0 ∧
        |Bfin.det| = |B0.det| ∧
        (∀ v : Vector k, InLattice Bfin v → InLattice B0 v) ∧
        (∀ c : Fin k, normSq (col Bfin c) < (2 : ℝ) ^ 41) ∧
        IsLLLReduced Bfin 5 6 ∧
        (∀ l : Fin k, normSq (gs Bfin l) < (2 : ℝ) ^ 39) ∧
        HoldsBasis t Bfin ∧
        (∀ i j : Fin k, j.val ≤ i.val →
          readBigS t (mSlot regions.scratch.1 i.val j.val) = bareissFinal Bfin i j) ∧
        t.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 ∧
        t.getReg .x9 = BitVec.ofNat 64 k ∧
        t.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) ∧
        t.getReg .x19 = BitVec.ofNat 64 regions.output.1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro B s sw m hfuel hinv
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have hmeq : m = k := by have := hinv.hmk; omega
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 245) (by decide) (by decide) hinv.hpc decode_11 (by decide)
      (by rw [hinv.hs4, hinv.hs1, hmeq]; exact bge_ge_true (by omega) (by omega) le_rfl)
    refine ⟨B, s.setPC (pcAddr 245), h0.weaken (by omega), rfl,
      hinv.hdet, hinv.hdet_abs, hinv.hlat, hinv.hcol,
      ⟨fun i j hji => hinv.hsr_pre i j (by omega) hji,
       fun t ht1 htk => hinv.hlov_pre t ht1 (by omega)⟩,
      hinv.hgs, hinv.hB, hinv.hM,
      by simp only [getReg_setPC, hinv.hs0], by simp only [getReg_setPC, hinv.hs1],
      by simp only [getReg_setPC, hinv.hs2], by simp only [getReg_setPC, hinv.hs3]⟩
  | succ fuel' ih =>
    intro B s sw m hfuel hinv
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    by_cases hmk : m < k
    · rcases lll_outer_step env hD0 hinv hmk with ⟨B1, s1, hstep, hinv1⟩ | ⟨hsw_lt, B1, s1, hstep, hinv1⟩
      · obtain ⟨Bfin, t, hrest, hpc_t, hdet_t, hdet_abs_t, hlat_t, hcol_t, hred_t, hgs_t, hBt, hMt, hs0_t, hs1_t, hs2_t, hs3_t⟩ :=
          ih B1 s1 sw (m + 1) (by omega) hinv1
        refine ⟨Bfin, t, (hstep.trans hrest).weaken ?_, hpc_t, hdet_t, hdet_abs_t, hlat_t, hcol_t, hred_t, hgs_t, hBt, hMt, hs0_t, hs1_t, hs2_t, hs3_t⟩
        rw [lllPotCyc_advance hmk]; omega
      · set sw' : Nat → Nat := fun idx => if idx = m then sw m + 1 else sw idx
        set m' : Nat := if m = 1 then 1 else m - 1
        have hmem : m ∈ Finset.Ico 1 k := Finset.mem_Ico.mpr ⟨hinv.hm1, hmk⟩
        have hsum_drop : (∑ t ∈ Finset.Ico 1 k, (maxSwapsFor t - sw t)) =
            (∑ t ∈ Finset.Ico 1 k, (maxSwapsFor t - sw' t)) + 1 := by
          rw [← Finset.add_sum_erase _ _ hmem,
              ← Finset.add_sum_erase (Finset.Ico 1 k) (fun t => maxSwapsFor t - sw' t) hmem]
          have hrest_eq : (∑ t ∈ (Finset.Ico 1 k).erase m, (maxSwapsFor t - sw t)) =
              ∑ t ∈ (Finset.Ico 1 k).erase m, (maxSwapsFor t - sw' t) := by
            apply Finset.sum_congr rfl; intro t ht
            have hne : t ≠ m := (Finset.mem_erase.mp ht).1
            simp [sw', hne]
          rw [hrest_eq]; simp only [sw', ite_true]; omega
        have hkm' : k - m' ≤ (k - m) + 1 := by dsimp [m']; split <;> omega
        obtain ⟨Bfin, t, hrest, hpc_t, hdet_t, hdet_abs_t, hlat_t, hcol_t, hred_t, hgs_t, hBt, hMt, hs0_t, hs1_t, hs2_t, hs3_t⟩ :=
          ih B1 s1 sw' m' (by omega) hinv1
        refine ⟨Bfin, t, (hstep.trans hrest).weaken ?_, hpc_t, hdet_t, hdet_abs_t, hlat_t, hcol_t, hred_t, hgs_t, hBt, hMt, hs0_t, hs1_t, hs2_t, hs3_t⟩
        have hrem_eq : (fun idx => maxSwapsFor idx - sw' idx) =
            (fun idx => if idx = m then (maxSwapsFor m - sw m) - 1 else maxSwapsFor idx - sw idx) := by
          funext idx; by_cases h : idx = m
          · subst h; simp only [sw', ite_true]; omega
          · simp only [sw', h, ite_false]
        rw [hrem_eq]
        have hpot := lllPotCyc_swap hinv.hm1 hmk (fun idx => maxSwapsFor idx - sw idx) (by omega)
        dsimp only at hpot; dsimp only [m']; rw [hpot]; omega
    · have hmeq : m = k := by have := hinv.hmk; omega
      have h0 := step_BGE_taken (regions := regions) (s := s) (target := 245) (by decide) (by decide) hinv.hpc decode_11 (by decide)
        (by rw [hinv.hs4, hinv.hs1, hmeq]; exact bge_ge_true (by omega) (by omega) le_rfl)
      refine ⟨B, s.setPC (pcAddr 245), h0.weaken (by omega), rfl,
        hinv.hdet, hinv.hdet_abs, hinv.hlat, hinv.hcol,
        ⟨fun i j hji => hinv.hsr_pre i j (by omega) hji,
         fun t ht1 htk => hinv.hlov_pre t ht1 (by omega)⟩,
        hinv.hgs, hinv.hB, hinv.hM,
        by simp only [getReg_setPC, hinv.hs0], by simp only [getReg_setPC, hinv.hs1],
        by simp only [getReg_setPC, hinv.hs2], by simp only [getReg_setPC, hinv.hs3]⟩

/-! ## 4. Output Writeback (`output_col0`, PC 245..256) and End-to-End Entry (`PC 0..256 → PC 593`) -/

private lemma output_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} {r : Nat} (hr : r < k) {s : State}
    (hB : HoldsBasis s B)
    (hpc : s.pc = pcAddr 246)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8))
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 regions.output.1)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 r) :
    ∃ t : State,
      RunsLe regions s t 11 ∧
      t.pc = pcAddr 246 ∧
      RegsEqOutside [.x5, .x6, .x7, .x21] s t ∧
      HoldsBasis t B ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 (regions.output.1 + 8 * r) → t.getMem a = s.getMem a) ∧
      t.getMem (BitVec.ofNat 64 (regions.output.1 + 8 * r)) = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨0, env.hk0⟩) ∧
      t.getReg .x21 = BitVec.ofNat 64 (r + 1) := by
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hdisj := env.regions_disjoint
  have haccB := env.b_access hr env.hk0 false
  have haccO := env.out_access hr true
  have hk2 : k * k ≤ 64 := Nat.mul_le_mul hk8 hk8
  have hidx0 : r * k + 0 < k * k := by
    have h1' : (r + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    have h2' : r * k + k = (r + 1) * k := by rw [Nat.succ_mul]
    omega
  have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_246
    (by rw [hs5, hs1]; exact bge_lt_false (by omega) (by omega) hr)
  set s1 := s.setPC (pcAddr 247)
  have h1 := step_MUL (regions := regions) (s := s1) (by decide) rfl decode_247
  set s2 := (s1.setReg .x5 (s1.getReg .x21 * s1.getReg .x9)).setPC (pcAddr 248)
  have h2 := step_SLLI (regions := regions) (s := s2) (by decide) rfl decode_248
  set s3 := (s2.setReg .x5 (s2.getReg .x5 <<< (3 : Nat))).setPC (pcAddr 249)
  have h3 := step_ADD (regions := regions) (s := s3) (by decide) rfl decode_249
  set s4 := (s3.setReg .x5 (s3.getReg .x18 + s3.getReg .x5)).setPC (pcAddr 250)
  have hs4_x5 : s4.getReg .x5 = BitVec.ofNat 64 (bAddr k r 0) := by
    simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs1, hs2, hs5]
    rw [bv_mul_small (by omega) (by omega), bv_shl3_small (by omega),
        bv_add_small (by unfold DIMENSION_INPUT_BASE; omega)]
    exact congrArg (BitVec.ofNat 64) (by unfold bAddr; omega)
  have haddrB : s4.getReg .x5 + signExtend12 0 = BitVec.ofNat 64 (bAddr k r 0) := by
    rw [hs4_x5]; exact addr_add_zero _ (by unfold bAddr DIMENSION_INPUT_BASE; omega)
  have h4 := step_LD (regions := regions) (s := s4) (by decide) rfl decode_250
    (by rw [haddrB]; exact haccB.2.1) (by rw [haddrB]; exact haccB.2.2.1) (by rw [haddrB]; exact haccB.2.2.2)
  set s5 := (s4.setReg .x6 (s4.getMem (s4.getReg .x5 + signExtend12 0))).setPC (pcAddr 251)
  have h5 := step_SLLI (regions := regions) (s := s5) (by decide) rfl decode_251
  set s6 := (s5.setReg .x7 (s5.getReg .x21 <<< (3 : Nat))).setPC (pcAddr 252)
  have h6 := step_ADD (regions := regions) (s := s6) (by decide) rfl decode_252
  set s7 := (s6.setReg .x7 (s6.getReg .x19 + s6.getReg .x7)).setPC (pcAddr 253)
  have hout_lt : regions.output.1 + 8 * r < 2 ^ 30 := by
    have := env.scratch_end_lt; unfold SCRATCH_BYTES at this; omega
  have hs7_x7 : s7.getReg .x7 = BitVec.ofNat 64 (regions.output.1 + 8 * r) := by
    simp only [s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs3, hs5]
    rw [bv_shl3_small (by omega), bv_add_small (by omega)]
  have haddrO : s7.getReg .x7 + signExtend12 0 = BitVec.ofNat 64 (regions.output.1 + 8 * r) := by
    rw [hs7_x7]; exact addr_add_zero _ (by omega)
  have h7 := step_SD (regions := regions) (s := s7) (by decide) rfl decode_253
    (by rw [haddrO]; exact haccO.2.1) (by rw [haddrO]; exact haccO.2.2.1) (by rw [haddrO]; exact haccO.2.2.2)
  set s8 := (s7.setMem (s7.getReg .x7 + signExtend12 0) (s7.getReg .x6)).setPC (pcAddr 254)
  have h8 := step_ADDI (regions := regions) (s := s8) (by decide) rfl decode_254
  set s9 := (s8.setReg .x21 (s8.getReg .x21 + signExtend12 1)).setPC (pcAddr 255)
  have h9 := step_JAL (regions := regions) (s := s9) (target := 246) (by decide) (by decide) rfl decode_255 (by decide)
  set t := (s9.setReg .x0 (pcAddr 256)).setPC (pcAddr 246)
  have ht_eq : t = s9.setPC (pcAddr 246) := rfl
  have hmem_ne : ∀ a : Word, a ≠ BitVec.ofNat 64 (regions.output.1 + 8 * r) → t.getMem a = s.getMem a := by
    intro a hne
    rw [ht_eq, getMem_setPC]; simp only [s9, s8, getMem_setPC, getMem_setReg]
    rw [haddrO, getMem_setMem_ne _ _ hne]
    simp only [s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
  have hBt : HoldsBasis t B := by
    intro r' c'
    have hacc' := env.b_access r'.isLt c'.isLt false
    have hidx' : r'.val * k + c'.val < k * k := by
      have h1' : (r'.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
      have h2' : r'.val * k + k = (r'.val + 1) * k := by rw [Nat.succ_mul]
      omega
    rw [hmem_ne _ (by apply word_ne_of_toNat_ne; unfold bAddr; rw [hacc'.1, haccO.1]; omega)]
    exact hB r' c'
  have hval : t.getMem (BitVec.ofNat 64 (regions.output.1 + 8 * r)) = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨0, env.hk0⟩) := by
    rw [ht_eq, getMem_setPC]; simp only [s9, s8, getMem_setPC, getMem_setReg]
    rw [haddrO, getMem_setMem_self]
    simp only [s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, haddrB]
    simp only [s4, s3, s2, s1, getMem_setPC, getMem_setReg]; exact hB ⟨r, hr⟩ ⟨0, env.hk0⟩
  have hreg : RegsEqOutside [.x5, .x6, .x7, .x21] s t := by
    intro reg hreg
    have h5' : reg ≠ .x5 := fun h => hreg (by subst h; decide)
    have h6' : reg ≠ .x6 := fun h => hreg (by subst h; decide)
    have h7' : reg ≠ .x7 := fun h => hreg (by subst h; decide)
    have h21' : reg ≠ .x21 := fun h => hreg (by subst h; decide)
    simp only [ht_eq, getReg_setPC, s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setMem,
      getReg_setReg_ne _ _ h21', getReg_setReg_ne _ _ h7', getReg_setReg_ne _ _ h6', getReg_setReg_ne _ _ h5']
  have ht_x21 : t.getReg .x21 = BitVec.ofNat 64 (r + 1) := by
    simp only [ht_eq, getReg_setPC, s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setMem,
      getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs5]
    exact bv_add_one (by omega)
  have hruns : RunsLe regions s t 11 := (((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).weaken (by decide)
  exact ⟨t, hruns, rfl, hreg, hBt, hmem_ne, hval, ht_x21⟩

private lemma output_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} :
    ∀ (rem : Nat), rem ≤ k → ∀ (s : State),
      HoldsBasis s B →
      (∀ r : Fin k, r.val < k - rem →
        s.getMem (BitVec.ofNat 64 (regions.output.1 + 8 * r.val)) = BitVec.ofInt 64 (B r ⟨0, env.hk0⟩)) →
      s.pc = pcAddr 246 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) →
      s.getReg .x19 = BitVec.ofNat 64 regions.output.1 →
      s.getReg .x21 = BitVec.ofNat 64 (k - rem) →
      ∃ t : State,
        RunsLe regions s t (11 * rem + 1) ∧
        t.pc = pcAddr 256 ∧
        RegsEqOutside [.x5, .x6, .x7, .x21] s t ∧
        MemEqOutside regions.output.1 (regions.output.1 + 8 * k) s t ∧
        HoldsBasis t B ∧
        (∀ r : Fin k, t.getMem (BitVec.ofNat 64 (regions.output.1 + 8 * r.val)) =
          BitVec.ofInt 64 (B r ⟨0, env.hk0⟩)) := by
  intro rem
  induction rem with
  | zero =>
    intro _ s hB hout hpc hs1 _ _ hs5
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 256) (by decide) (by decide) hpc decode_246 (by decide)
      (by rw [hs5, hs1]; simp only [Nat.sub_zero]; exact bge_ge_true (by omega) (by omega) le_rfl)
    exact ⟨s.setPC (pcAddr 256), h0.weaken (by omega), rfl,
      fun _ _ => rfl, fun _ _ => rfl, hB, fun r => hout r (by omega)⟩
  | succ rem' ih =>
    intro hrem s hB hout hpc hs1 hs2 hs3 hs5
    set r := k - (rem' + 1)
    have hr : r < k := by omega
    obtain ⟨s1, hstep, hpc1, hreg1, hB1, hne1, hval1, hx21_1⟩ :=
      output_step env hr hB hpc hs1 hs2 hs3 hs5
    have hmem1 : MemEqOutside regions.output.1 (regions.output.1 + 8 * k) s s1 := by
      intro a ha; apply hne1; have haccO := env.out_access hr false
      intro heq; rw [heq, haccO.1] at ha; omega
    have hout1 : ∀ r' : Fin k, r'.val < k - rem' →
        s1.getMem (BitVec.ofNat 64 (regions.output.1 + 8 * r'.val)) = BitVec.ofInt 64 (B r' ⟨0, env.hk0⟩) := by
      intro r' hr'
      by_cases heq : r'.val = r
      · have hre : r' = ⟨r, hr⟩ := Fin.ext heq; subst hre; exact hval1
      · have hne_a : BitVec.ofNat 64 (regions.output.1 + 8 * r'.val) ≠ BitVec.ofNat 64 (regions.output.1 + 8 * r) := by
          have ha1 := (env.out_access r'.isLt false).1; have ha2 := (env.out_access hr false).1
          apply word_ne_of_toNat_ne; rw [ha1, ha2]; omega
        rw [hne1 _ hne_a]; exact hout r' (by omega)
    have hx21_1' : s1.getReg .x21 = BitVec.ofNat 64 (k - rem') := by
      rw [hx21_1]; exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨t, hrest, hpc_t, hreg_t, hmem_t, hBt, hout_t⟩ :=
      ih (by omega) s1 hB1 hout1 hpc1 (by rw [hreg1 .x9 (by decide), hs1])
        (by rw [hreg1 .x18 (by decide), hs2]) (by rw [hreg1 .x19 (by decide), hs3]) hx21_1'
    exact ⟨t, (hstep.trans hrest).weaken (by omega), hpc_t, hreg1.trans hreg_t, hmem1.trans hmem_t, hBt, hout_t⟩

private lemma output_and_jump_svp {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} {s : State}
    (hB : HoldsBasis s B)
    (hpc : s.pc = pcAddr 245)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8))
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 regions.output.1) :
    ∃ t : State,
      RunsLe regions s t 100 ∧
      t.pc = pcAddr PC_exact_svp ∧
      MemEqOutside regions.output.1 (regions.output.1 + 8 * k) s t ∧
      HoldsBasis t B ∧
      t.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 ∧
      t.getReg .x9 = BitVec.ofNat 64 k ∧
      t.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) ∧
      t.getReg .x19 = BitVec.ofNat 64 regions.output.1 ∧
      (∀ r : Fin k, t.getMem (BitVec.ofNat 64 (regions.output.1 + 8 * r.val)) =
        BitVec.ofInt 64 (B r ⟨0, env.hk0⟩)) := by
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_245
  set s1 := (s.setReg .x21 (s.getReg .x0 + signExtend12 0)).setPC (pcAddr 246)
  obtain ⟨s2, hloop, hpc2, hreg2, hmem2, hB2, hout2⟩ :=
    output_loop env (B := B) k le_rfl s1 hB (fun _ h => by omega) rfl
      (by simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs1])
      (by simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs2])
      (by simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs3])
      (by simp only [Nat.sub_self, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
  have h1 := step_JAL (regions := regions) (s := s2) (target := PC_exact_svp) (by decide) (by decide) hpc2 decode_256 (by decide)
  set t := (s2.setReg .x0 (pcAddr 257)).setPC (pcAddr PC_exact_svp)
  refine ⟨t, ((h0.trans hloop).trans h1).weaken (by omega), rfl, hmem2, hB2,
    by change s2.getReg .x8 = _; rw [hreg2 .x8 (by decide)]; simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs0],
    by change s2.getReg .x9 = _; rw [hreg2 .x9 (by decide)]; simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs1],
    by change s2.getReg .x18 = _; rw [hreg2 .x18 (by decide)]; simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs2],
    by change s2.getReg .x19 = _; rw [hreg2 .x19 (by decide)]; simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs3],
    fun r => hout2 r⟩

/-- Deterministic `(5/6)`-LLL front-end (`PC 0..256 → PC 593`) for Exact SVP:
    reduces `basis` to a `(5, 6)`-LLL-reduced basis `Bfin` with exact lower-triangular Bareiss matrix
    in `M` (when `1 < k`), initializes `output[0..k-1] = col0(Bfin)`, and enters `PC_exact_svp` (PC 593)
    within **`2_255_000_000`** cycles (47× faster than the previous `107B` front-end!). -/
theorem lll_to_exact_svp {p k : Nat} (hk0 : 0 < k) (hkp : k ≤ p) (hp8 : p ≤ 8)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis) :
    let regions := dimensionRegions p k image SPACE_BOUND GAMMA_NUM GAMMA_DEN
    let s0 := riscvDimensionInitial p image basis SPACE_BOUND GAMMA_NUM GAMMA_DEN
    ∃ (Bfin : Basis k) (s593 : State),
      RunsLe regions s0 s593 2255000000 ∧
      s593.pc = pcAddr PC_exact_svp ∧
      Bfin.det ≠ 0 ∧
      |Bfin.det| = |basis.det| ∧
      (∀ v : Vector k, InLattice Bfin v → InLattice basis v) ∧
      (∀ c : Fin k, normSq (col Bfin c) < (2 : ℝ) ^ 41) ∧
      (∀ l : Fin k, normSq (gs Bfin l) < (2 : ℝ) ^ 39) ∧
      IsLLLReduced Bfin 5 6 ∧
      HoldsBasis s593 Bfin ∧
      (1 < k → ∀ i j : Fin k, j.val ≤ i.val →
        readBigS s593 (mSlot regions.scratch.1 i.val j.val) = bareissFinal Bfin i j) ∧
      (∀ r : Fin k, s593.getMem (BitVec.ofNat 64 (regions.output.1 + 8 * r.val)) =
        BitVec.ofInt 64 (Bfin r ⟨0, hk0⟩)) ∧
      s593.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 ∧
      s593.getReg .x9 = BitVec.ofNat 64 k ∧
      s593.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) ∧
      s593.getReg .x19 = BitVec.ofNat 64 regions.output.1 := by
  set regions := dimensionRegions p k image SPACE_BOUND GAMMA_NUM GAMMA_DEN
  have env : ValidEnv p k regions := ⟨hk0, hkp, hp8, rfl⟩
  set s0 := riscvDimensionInitial p image basis SPACE_BOUND GAMMA_NUM GAMMA_DEN
  have hk8 : k ≤ 8 := Nat.le_trans hkp hp8
  have hp0 : 0 < p := Nat.lt_of_lt_of_le hk0 hkp
  have hiw : inputLimbs p = 1 := inputLimbs_dim8 hp0 hp8
  have hdet0 : basis.det ≠ 0 := hinput.1
  obtain ⟨hcol0, hgs0⟩ := initial_normSq_lt hkp hp8 hinput
  have hcol0_41 : ∀ j : Fin k, normSq (col basis j) < (2 : ℝ) ^ 41 := fun j =>
    lt_trans (hcol0 j) (by norm_num)
  have hs0_pc : s0.pc = pcAddr 0 := by simp only [s0, riscvDimensionInitial, Riscv.initialMachine, pcAddr]; rfl
  have hs0_x10 : s0.getReg .x10 = BitVec.ofNat 64 DIMENSION_INPUT_BASE := by simp [s0, riscvDimensionInitial, getReg_setReg_eq]
  have hs0_x11 : s0.getReg .x11 = BitVec.ofNat 64 regions.output.1 := by simp [s0, riscvDimensionInitial, getReg_setReg_eq, regions]
  have hs0_x12 : s0.getReg .x12 = BitVec.ofNat 64 k := by simp [s0, riscvDimensionInitial, getReg_setReg_eq]
  have hs0_x15 : s0.getReg .x15 = BitVec.ofNat 64 regions.scratch.1 := by simp [s0, riscvDimensionInitial, getReg_setReg_eq, regions]
  have hB0 : HoldsBasis s0 basis := by
    intro r c
    have h1 := dimensionInitial_limb (by omega : p ≤ 1024) hkp image basis SPACE_BOUND GAMMA_NUM GAMMA_DEN r c 0 (by rw [hiw]; decide)
    simp only [hiw, mul_one, Nat.add_zero] at h1
    have haddr_eq : DIMENSION_INPUT_BASE + 8 * (k * r.val + c.val + 1) = bAddr k r.val c.val := by
      unfold bAddr; rw [Nat.mul_comm k r.val]; omega
    rw [← haddr_eq, h1]; simp [signedLimb]
  have h0 := step_ADDI (regions := regions) (s := s0) (by decide) hs0_pc decode_0
  set s1 := (s0.setReg .x8 (s0.getReg .x15 + signExtend12 0)).setPC (pcAddr 1)
  have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_1
  set s2 := (s1.setReg .x9 (s1.getReg .x12 + signExtend12 0)).setPC (pcAddr 2)
  have h2 := step_ADDI (regions := regions) (s := s2) (by decide) rfl decode_2
  set s3 := (s2.setReg .x18 (s2.getReg .x10 + signExtend12 8)).setPC (pcAddr 3)
  have h3 := step_ADDI (regions := regions) (s := s3) (by decide) rfl decode_3
  set s4 := (s3.setReg .x19 (s3.getReg .x11 + signExtend12 0)).setPC (pcAddr 4)
  have h4 := step_ADDI (regions := regions) (s := s4) (by decide) rfl decode_4
  set s5 := (s4.setReg .x5 (s4.getReg .x0 + signExtend12 1)).setPC (pcAddr 5)
  have hpre0 := (((h0.trans h1).trans h2).trans h3).trans h4
  have hsb_lt := env.scratch_end_lt
  have hout_lt : regions.output.1 < 2 ^ 30 := by
    have := env.regions_disjoint; unfold SCRATCH_BYTES at hsb_lt; omega
  have hs5_s0 : s5.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by
    simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs0_x15]
    exact addr_add_zero _ (by unfold SCRATCH_BYTES at hsb_lt; omega)
  have hs5_s1 : s5.getReg .x9 = BitVec.ofNat 64 k := by
    simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs0_x12]
    exact addr_add_zero k (by omega)
  have hs5_s2 : s5.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) := by
    simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs0_x10]
    exact addr_add_imm (base := DIMENSION_INPUT_BASE) (off := 8) (by unfold DIMENSION_INPUT_BASE; omega) (by decide)
  have hs5_s3 : s5.getReg .x19 = BitVec.ofNat 64 regions.output.1 := by
    simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs0_x11]
    exact addr_add_zero _ (by omega)
  have hs5_x5 : s5.getReg .x5 = BitVec.ofNat 64 1 := by
    simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
  have hB5 : HoldsBasis s5 basis := fun r c => by
    simp only [s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]; exact hB0 r c
  have hto245 : ∃ (Bfin : Basis k) (s245 : State),
      RunsLe regions s5 s245 2254000000 ∧
      s245.pc = pcAddr 245 ∧
      Bfin.det ≠ 0 ∧
      |Bfin.det| = |basis.det| ∧
      (∀ v : Vector k, InLattice Bfin v → InLattice basis v) ∧
      (∀ c : Fin k, normSq (col Bfin c) < (2 : ℝ) ^ 41) ∧
      (∀ l : Fin k, normSq (gs Bfin l) < (2 : ℝ) ^ 39) ∧
      IsLLLReduced Bfin 5 6 ∧
      HoldsBasis s245 Bfin ∧
      (1 < k → ∀ i j : Fin k, j.val ≤ i.val →
        readBigS s245 (mSlot regions.scratch.1 i.val j.val) = bareissFinal Bfin i j) ∧
      s245.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 ∧
      s245.getReg .x9 = BitVec.ofNat 64 k ∧
      s245.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) ∧
      s245.getReg .x19 = BitVec.ofNat 64 regions.output.1 := by
    by_cases hk1 : k = 1
    · have hbr := step_BEQ_taken (regions := regions) (s := s5) (target := 245) (by decide) (by decide) rfl decode_5 (by decide)
        (by rw [hs5_s1, hs5_x5, hk1])
      refine ⟨basis, s5.setPC (pcAddr 245), hbr.weaken (by decide), rfl,
        hdet0, rfl, fun _ hv => hv, hcol0_41, hgs0,
        ⟨fun i j hji => by omega, fun t ht1 htk => by omega⟩,
        hB5, fun hlt => by omega,
        by simp only [getReg_setPC, hs5_s0], by simp only [getReg_setPC, hs5_s1],
        by simp only [getReg_setPC, hs5_s2], by simp only [getReg_setPC, hs5_s3]⟩
    · have hk2 : 2 ≤ k := by omega
      have hbne : s5.getReg .x9 ≠ s5.getReg .x5 := by
        rw [hs5_s1, hs5_x5]; intro hc; have := congrArg BitVec.toNat hc
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide)] at this; exact hk1 this
      have hbr := step_BEQ_notTaken (regions := regions) (s := s5) (by decide) rfl decode_5 hbne
      set s6 := s5.setPC (pcAddr 6)
      have h5 := step_ADDI (regions := regions) (s := s6) (by decide) rfl decode_6
      set s7 := (s6.setReg .x10 (s6.getReg .x8 + signExtend12 288)).setPC (pcAddr 7)
      have h6 := step_ADDI (regions := regions) (s := s7) (by decide) rfl decode_7
      set s8 := (s7.setReg .x11 (s7.getReg .x0 + signExtend12 1)).setPC (pcAddr 8)
      have h7 := step_JAL (regions := regions) (s := s8) (target := PC_bi_from_s64) (by decide) (by decide) rfl decode_8 (by decide)
      set s9 := (s8.setReg .x1 (pcAddr 9)).setPC (pcAddr PC_bi_from_s64)
      obtain ⟨s10, hf1, hpc10, hreg10, hmem10, ht4_10⟩ :=
        bi_from_s64_spec env (s := s9) (valid_tSlot env (idx := 4) (by decide)) (retIdx := 9) (by decide) rfl
          (by simp only [s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
          (by simp only [s9, s8, s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs5_s0]
              unfold tSlot; exact addr_add_imm (base := regions.scratch.1) (off := 288) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)) rfl
      have ht4_10_val : readBigS s10 (tSlot regions.scratch.1 4) = 1 := by
        rw [ht4_10]; simp only [s9, s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
      have hB10 : HoldsBasis s10 basis :=
        holdsBasis_of_memEqOutsideSlot env (by unfold tSlot; omega)
          (fun r c => (show s9.getMem _ = s5.getMem _ from rfl).trans (hB5 r c)) hmem10
      have hs10_s0 : s10.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by
        rw [hreg10 .x8 (by decide)]; simp only [s9, s8, s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5_s0]
      have hs10_s1 : s10.getReg .x9 = BitVec.ofNat 64 k := by
        rw [hreg10 .x9 (by decide)]; simp only [s9, s8, s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5_s1]
      have hs10_s2 : s10.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) := by
        rw [hreg10 .x18 (by decide)]; simp only [s9, s8, s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5_s2]
      have hs10_s3 : s10.getReg .x19 = BitVec.ofNat 64 regions.output.1 := by
        rw [hreg10 .x19 (by decide)]; simp only [s9, s8, s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5_s3]
      -- PC 9: call compute_bareiss (returns to PC 10)
      have h8 := step_JAL (regions := regions) (s := s10) (target := PC_compute_bareiss) (by decide) (by decide) hpc10 decode_9 (by decide)
      set s11 := (s10.setReg .x27 (pcAddr 10)).setPC (pcAddr PC_compute_bareiss)
      obtain ⟨s12, hbar, hpc12, hreg12, hmb12, hM12⟩ :=
        compute_bareiss_spec env hdet0 hgs0 hcol0_41 (retIdx := 10) (by decide)
          (fun r c => (show s11.getMem _ = s10.getMem _ from rfl).trans (hB10 r c))
          ((show readBigS s11 (tSlot regions.scratch.1 4) = readBigS s10 (tSlot regions.scratch.1 4) from rfl).trans ht4_10_val)
          rfl
          (by simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_s0])
          (by simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_s1])
          (by simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_s2])
          (by simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      have hB12 : HoldsBasis s12 basis :=
        holdsBasis_of_memEqOutsideBareiss env (fun r c => (show s11.getMem _ = s10.getMem _ from rfl).trans (hB10 r c)) hmb12
      have ht4_12 : readBigS s12 (tSlot regions.scratch.1 4) = 1 := by
        rw [t4_preserved_of_memEqOutsideBareiss env hmb12]; exact ht4_10_val
      -- PC 10: ADDI x20, x0, 1
      have h9 := step_ADDI (regions := regions) (s := s12) (by decide) hpc12 decode_10
      set s13 := (s12.setReg .x20 (s12.getReg .x0 + signExtend12 1)).setPC (pcAddr 11)
      have hinv0 : LLLInv env basis s13 basis (fun _ => 0) 1 :=
        ⟨le_rfl, by omega, hdet0, rfl, fun _ h => h, hgs0, hcol0_41,
         fun _ _ _ => Nat.zero_le _, fun _ _ _ => by simp,
         fun i j hi hji => by omega, fun t ht1 htm => by omega,
         hB12, ht4_12, hM12, rfl,
         by simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg12 .x8 (by decide)]; simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_s0],
         by simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg12 .x9 (by decide)]; simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_s1],
         by simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg12 .x18 (by decide)]; simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_s2],
         by simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg12 .x19 (by decide)]; simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_s3],
         by simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide⟩
      have hD0 : ∀ t : Nat, 1 ≤ t → t < k → gramDet basis t < (2 : Int) ^ (39 * t) :=
        fun t ht1 htk => gramDet_lt_pow_pos basis hdet0 hgs0 t (by omega) (by omega)
      obtain ⟨Bfin, s245, hloop, hpc245, hdetF, hdetAbsF, hlatF, hcolF, hredF, hgsF, hBF, hMF, hs0F, hs1F, hs2F, hs3F⟩ :=
        lll_loop_spec env hD0 (2 * (∑ t ∈ Finset.Ico 1 k, (maxSwapsFor t - 0)) + (k - 1)) basis s13 (fun _ => 0) 1 le_rfl hinv0
      have hpot_init : lllPotCyc k 1 (fun idx => maxSwapsFor idx - 0) ≤ 2235000000 := by
        simpa [Nat.sub_zero] using lllPotCyc_init_le (by omega : 1 ≤ k) hk8
      have hruns := (((((((hbr.trans h5).trans h6).trans h7).trans hf1).trans h8).trans hbar).trans h9).trans hloop
      refine ⟨Bfin, s245, hruns.weaken (by omega), hpc245,
        hdetF, hdetAbsF, hlatF, hcolF, hgsF, hredF, hBF, fun _ => hMF, hs0F, hs1F, hs2F, hs3F⟩
  obtain ⟨Bfin, s245, hto, hpc245, hdetF, hdetAbsF, hlatF, hcolF, hgsF, hredF, hBF, hMF, hs0F, hs1F, hs2F, hs3F⟩ := hto245
  obtain ⟨s593, hout_run, hpc593, hmem_out, hB593, hs0_593, hs1_593, hs2_593, hs3_593, hout593⟩ :=
    output_and_jump_svp env hBF hpc245 hs0F hs1F hs2F hs3F
  have hM593 : 1 < k → ∀ i j : Fin k, j.val ≤ i.val →
      readBigS s593 (mSlot regions.scratch.1 i.val j.val) = bareissFinal Bfin i j := by
    intro hk1' i j hji
    have hdisj := env.regions_disjoint
    have htri := Bareiss.triIdx_lt_36 (show i.val < 8 by omega) hji
    have hframe : readBigS s593 (mSlot regions.scratch.1 i.val j.val) =
        readBigS s245 (mSlot regions.scratch.1 i.val j.val) := by
      apply readBigS_eq_of_limbs; intro l hl
      apply hmem_out
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb_lt; omega)]
      rw [mSlot_eq]; omega
    rw [hframe]; exact hMF hk1' i j hji
  exact ⟨Bfin, s593, ((hpre0.trans hto).trans hout_run).weaken (by omega),
    hpc593, hdetF, hdetAbsF, hlatF, hcolF, hgsF, hredF, hB593, hM593, hout593,
    hs0_593, hs1_593, hs2_593, hs3_593⟩

end HermiteSVP.LLL.Main
