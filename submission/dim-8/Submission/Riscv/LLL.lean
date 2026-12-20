import Submission.Riscv.Bareiss

/-!
# Full Verification of Native `dim-8` Exact-Integer LLL (PC 0..182)

Verifies:
1. Size-reduction loop (`sr_b_loop`, `sr_m_loop`, `sr_j_step`, `sr_loop`, PC 12..86).
2. Lovász condition check (`lovasz_check`, PC 87..146) and column swap (`swap_loop`, PC 147..161).
3. Outer LLL loop (`lll_loop`, PC 11..169) with exact potential termination (`MAX_SWAPS = 2,639`)
   and tight cycle bound (`≤ 106_720_000_000 < 107_000_000_000`).
4. Entry initialization (`PC 0..11`), output writeback (`PC 169..182`), and end-to-end
   deterministic execution theorem `lll_run` for `1 ≤ k ≤ p ≤ 8`.
-/

namespace HermiteSVP.LLL.Main

open HermiteSVP HermiteSVP.Riscv RiscvZkvm.Rv64 HermiteSVP.LLL.Code HermiteSVP.LLL.RiscvCore
open HermiteSVP.LLL.Math HermiteSVP.LLL.BigInt HermiteSVP.LLL.Bareiss
open scoped BigOperators

/-! ## Helper Lemmas -/

private lemma fits10_neg_of_two_abs_add_pos {a d : Int} (hd : 0 < d) (h : Fits10 (2 * |a| + d)) :
    Fits10 (-a) := by
  have habs : |a| < (2 : Int) ^ 639 := by
    have h1 : |a| ≤ 2 * |a| := le_mul_of_one_le_left (abs_nonneg a) (by norm_num)
    have h2 : 2 * |a| < 2 * |a| + d := lt_add_of_pos_right _ hd
    exact lt_of_le_of_lt h1 (lt_trans h2 h.2)
  exact fits10_of_abs_lt (by rwa [abs_neg])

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

private lemma lllPotential_sizeReduceCol {k : Nat} (B : Basis k) (hdet : B.det ≠ 0)
    {m j : Fin k} (hjm : j.val < m.val) (q : Int) :
    lllPotential (sizeReduceCol B m j q) = lllPotential B := by
  unfold lllPotential
  apply Finset.prod_congr rfl
  intro p _
  exact gramDet_sizeReduceCol B hdet hjm q (p.val + 1) (by omega)

/-- Memory outside `B` (addresses `≥ regions.scratch.1`) is preserved. -/
def MemEqOnScratch {p k : Nat} {regions : MemoryRegions} (_env : ValidEnv p k regions)
    (s t : State) : Prop :=
  ∀ a : Word, regions.scratch.1 ≤ a.toNat → t.getMem a = s.getMem a

lemma MemEqOnScratch.refl {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions) (s : State) :
    MemEqOnScratch env s s := fun _ _ => rfl

lemma MemEqOnScratch.trans {p k : Nat} {regions : MemoryRegions} {env : ValidEnv p k regions}
    {s1 s2 s3 : State} (h1 : MemEqOnScratch env s1 s2) (h2 : MemEqOnScratch env s2 s3) :
    MemEqOnScratch env s1 s3 := fun a ha => (h2 a ha).trans (h1 a ha)

lemma readBigS_of_memEqOnScratch {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {s t : State} {base : Nat} (hb : ValidSlot regions base) (hm : MemEqOnScratch env s t) :
    readBigS t base = readBigS s base := by
  have hlt := hb.base_lt env
  apply readBigS_eq_of_limbs
  intro i hi
  apply hm
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact le_trans hb.1 (Nat.le_add_right _ _)

lemma holdsBasis_of_memEqOutsideSlots {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {s t : State} {slots : List Nat} {B : Basis k}
    (hslots : ∀ b ∈ slots, regions.scratch.1 ≤ b)
    (hB : HoldsBasis s B) (hm : MemEqOutsideSlots slots s t) : HoldsBasis t B := by
  intro r c
  have hsb := env.scratch_base_eq
  have hacc := env.b_access r.isLt c.isLt false
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hidx : r.val * k + c.val < k * k := by
    have h1 : (r.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    have h2 : r.val * k + k = (r.val + 1) * k := by rw [Nat.succ_mul]
    omega
  rw [hm (BitVec.ofNat 64 (bAddr k r.val c.val)) (by
    intro b hb
    have h1 := hslots b hb
    unfold bAddr; rw [hacc.1]; omega)]
  exact hB r c

lemma holdsBasis_of_memEqOutsideSlot {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {s t : State} {base : Nat} {B : Basis k} (hb : regions.scratch.1 ≤ base)
    (hB : HoldsBasis s B) (hm : MemEqOutside base (base + 80) s t) : HoldsBasis t B :=
  holdsBasis_of_memEqOutsideSlots env (slots := [base]) (by intro b h; simp at h; subst h; exact hb)
    hB (MemEqOutsideSlots.ofSingle (by simp) hm)

/-- Preserved outer registers during LLL body (`sr_loop`, `lovasz_check`, `swap_loop`, `compute_bareiss`). -/
def ClobLLL : List Reg :=
  [.x1, .x3, .x4, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31]

lemma ClobLeaf_sub_LLL : ∀ r, r ∈ ClobLeaf → r ∈ ClobLLL := by decide
lemma ClobMul_sub_LLL : ∀ r, r ∈ ClobMul → r ∈ ClobLLL := by decide
lemma ClobSdiv_sub_LLL : ∀ r, r ∈ ClobSdiv → r ∈ ClobLLL := by decide
lemma ClobBareiss_sub_LLL : ∀ r, r ∈ ClobBareiss → r ∈ ClobLLL := by decide

/-! ## 1. Size-Reduction Sub-Loops (`sr_b_loop`, `sr_m_loop`, `sr_j_step`, `sr_loop`) -/

/-- One row update in `sr_b_loop` (PC 30..44): `B[r, m] := B[r, m] - q * B[r, j]` mod `2^64`. -/
private lemma sr_b_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} {m j r : Nat} {q : Int}
    (hjm : j < m) (hmk : m < k) (hr : r < k)
    {s : State}
    (hB_r : s.getMem (BitVec.ofNat 64 (bAddr k r m)) = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨m, hmk⟩))
    (hB_j : s.getMem (BitVec.ofNat 64 (bAddr k r j)) = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨j, by omega⟩))
    (hpc : s.pc = pcAddr 30)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8))
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 m)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 j)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 r)
    (hs8 : s.getReg .x24 = BitVec.ofInt 64 q) :
    ∃ t : State,
      RunsLe regions s t 17 ∧
      t.pc = pcAddr 30 ∧
      RegsEqOutside [.x5, .x6, .x7, .x10, .x22, .x28] s t ∧
      MemEqOnScratch env s t ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 (bAddr k r m) → t.getMem a = s.getMem a) ∧
      t.getMem (BitVec.ofNat 64 (bAddr k r m)) =
        BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨m, hmk⟩ - q * B ⟨r, hr⟩ ⟨j, by omega⟩) ∧
      t.getReg .x22 = BitVec.ofNat 64 (r + 1) := by
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb := env.scratch_base_eq
  have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_30
    (by rw [hs6, hs1]; exact bge_lt_false (by omega) (by omega) hr)
  set s1 := s.setPC (pcAddr 31)
  have h1 := step_MUL (regions := regions) (s := s1) (by decide) rfl decode_31
  set s2 := (s1.setReg .x5 (s1.getReg .x22 * s1.getReg .x9)).setPC (pcAddr 32)
  have h2 := step_SLLI (regions := regions) (s := s2) (by decide) rfl decode_32
  set s3 := (s2.setReg .x5 (s2.getReg .x5 <<< (3 : Nat))).setPC (pcAddr 33)
  have h3 := step_ADD (regions := regions) (s := s3) (by decide) rfl decode_33
  set s4 := (s3.setReg .x5 (s3.getReg .x18 + s3.getReg .x5)).setPC (pcAddr 34)
  have h4 := step_SLLI (regions := regions) (s := s4) (by decide) rfl decode_34
  set s5 := (s4.setReg .x6 (s4.getReg .x21 <<< (3 : Nat))).setPC (pcAddr 35)
  have h5 := step_ADD (regions := regions) (s := s5) (by decide) rfl decode_35
  set s6 := (s5.setReg .x6 (s5.getReg .x5 + s5.getReg .x6)).setPC (pcAddr 36)
  have h6 := step_SLLI (regions := regions) (s := s6) (by decide) rfl decode_36
  set s7 := (s6.setReg .x7 (s6.getReg .x20 <<< (3 : Nat))).setPC (pcAddr 37)
  have h7 := step_ADD (regions := regions) (s := s7) (by decide) rfl decode_37
  set s8 := (s7.setReg .x7 (s7.getReg .x5 + s7.getReg .x7)).setPC (pcAddr 38)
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
  have h8 := step_LD (regions := regions) (s := s8) (by decide) rfl decode_38
    (by rw [haddrJ]; exact haccJ.2.1) (by rw [haddrJ]; exact haccJ.2.2.1) (by rw [haddrJ]; exact haccJ.2.2.2)
  set s9 := (s8.setReg .x28 (s8.getMem (s8.getReg .x6 + signExtend12 0))).setPC (pcAddr 39)
  have haddrM9 : s9.getReg .x7 + signExtend12 0 = BitVec.ofNat 64 (bAddr k r m) := by
    simp only [s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs8_x7]
    exact addr_add_zero (bAddr k r m) (by unfold bAddr DIMENSION_INPUT_BASE; omega)
  have h9 := step_LD (regions := regions) (s := s9) (by decide) rfl decode_39
    (by rw [haddrM9]; exact haccMr.2.1) (by rw [haddrM9]; exact haccMr.2.2.1) (by rw [haddrM9]; exact haccMr.2.2.2)
  set s10 := (s9.setReg .x10 (s9.getMem (s9.getReg .x7 + signExtend12 0))).setPC (pcAddr 40)
  have h10 := step_MUL (regions := regions) (s := s10) (by decide) rfl decode_40
  set s11 := (s10.setReg .x28 (s10.getReg .x24 * s10.getReg .x28)).setPC (pcAddr 41)
  have h11 := step_SUB (regions := regions) (s := s11) (by decide) rfl decode_41
  set s12 := (s11.setReg .x10 (s11.getReg .x10 - s11.getReg .x28)).setPC (pcAddr 42)
  have haddrM12 : s12.getReg .x7 + signExtend12 0 = BitVec.ofNat 64 (bAddr k r m) := by
    simp only [s12, s11, s10, s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs8_x7]
    exact addr_add_zero (bAddr k r m) (by unfold bAddr DIMENSION_INPUT_BASE; omega)
  have h12 := step_SD (regions := regions) (s := s12) (by decide) rfl decode_42
    (by rw [haddrM12]; exact haccMw.2.1) (by rw [haddrM12]; exact haccMw.2.2.1) (by rw [haddrM12]; exact haccMw.2.2.2)
  set s13 := (s12.setMem (s12.getReg .x7 + signExtend12 0) (s12.getReg .x10)).setPC (pcAddr 43)
  have h13 := step_ADDI (regions := regions) (s := s13) (by decide) rfl decode_43
  set s14 := (s13.setReg .x22 (s13.getReg .x22 + signExtend12 1)).setPC (pcAddr 44)
  have h14 := step_JAL (regions := regions) (s := s14) (target := 30) (by decide) (by decide) rfl decode_44 (by decide)
  set t := (s14.setReg .x0 (pcAddr 45)).setPC (pcAddr 30)
  have ht_eq : t = s14.setPC (pcAddr 30) := rfl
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
    simp only [ht_eq, getMem_setPC, s14, s13, getMem_setReg, haddrM12]
    rw [getMem_setMem_ne _ _ hne]
    simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
  have hmem_scr : MemEqOnScratch env s t := by
    intro a ha
    apply hmem_ne
    intro heq
    have hnat : a.toNat = bAddr k r m := by rw [heq]; exact haccMw.1
    unfold bAddr at hnat; omega
  have hmem_eq : t.getMem (BitVec.ofNat 64 (bAddr k r m)) =
      BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨m, hmk⟩ - q * B ⟨r, hr⟩ ⟨j, by omega⟩) := by
    simp only [ht_eq, getMem_setPC, s14, s13, getMem_setReg, haddrM12, getMem_setMem_eq, ite_true]
    have h10_28 : s10.getReg .x28 = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨j, by omega⟩) := by
      simp only [s10, s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, haddrJ]
      simp only [s8, s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
      exact hB_j
    have h10_24 : s10.getReg .x24 = BitVec.ofInt 64 q := by
      simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs8]
    have h11_10 : s11.getReg .x10 = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨m, hmk⟩) := by
      simp only [s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, haddrM9]
      simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
      exact hB_r
    simp only [s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, h10_28, h10_24]
    have h10_10 : s10.getReg .x10 = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨m, hmk⟩) := by
      simpa only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false] using h11_10
    rw [h10_10, sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_mul]; exact BitVec.sub_eq_add_neg _ _
  have ht_x22 : t.getReg .x22 = BitVec.ofNat 64 (r + 1) := by
    simp only [ht_eq, getReg_setPC, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
      getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs6]
    exact bv_add_one (by omega)
  have hruns := (((((((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).trans h11).trans h12).trans h13).trans h14
  exact ⟨t, hruns.weaken (by omega), rfl, hreg, hmem_scr, hmem_ne, hmem_eq, ht_x22⟩

/-- Full `sr_b_loop` (PC 30..45): replaces column `m` with `b_m - q * b_j` in memory. -/
private lemma sr_b_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} {m j : Nat} {q : Int} (hjm : j < m) (hmk : m < k) :
    ∀ (rem : Nat), rem ≤ k → ∀ (s : State),
      (∀ (r c : Fin k), s.getMem (BitVec.ofNat 64 (bAddr k r.val c.val)) =
        BitVec.ofInt 64 (if r.val < k - rem then sizeReduceCol B ⟨m, hmk⟩ ⟨j, by omega⟩ q r c else B r c)) →
      s.pc = pcAddr 30 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) →
      s.getReg .x20 = BitVec.ofNat 64 m →
      s.getReg .x21 = BitVec.ofNat 64 j →
      s.getReg .x22 = BitVec.ofNat 64 (k - rem) →
      s.getReg .x24 = BitVec.ofInt 64 q →
      ∃ t : State,
        RunsLe regions s t (17 * rem + 1) ∧
        t.pc = pcAddr 45 ∧
        RegsEqOutside [.x5, .x6, .x7, .x10, .x22, .x28] s t ∧
        MemEqOnScratch env s t ∧
        HoldsBasis t (sizeReduceCol B ⟨m, hmk⟩ ⟨j, by omega⟩ q) := by
  intro rem
  induction rem with
  | zero =>
    intro _ s hB hpc hs1 _ _ _ hs6 _
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 45) (by decide) (by decide) hpc decode_30 (by decide)
      (by rw [hs6, hs1]; simp only [Nat.sub_zero]; exact bge_ge_true (by omega) (by omega) le_rfl)
    refine ⟨s.setPC (pcAddr 45), h0.weaken (by omega), rfl,
      (RegsEqOutside.refl _ _).setPC_right, MemEqOnScratch.refl env s, ?_⟩
    intro r c
    have h1 := hB r c
    simp only [Nat.sub_zero, r.isLt, ite_true] at h1
    exact h1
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
      · obtain ⟨hr', hc'⟩ := hrc
        have hre : r' = ⟨r, hr⟩ := Fin.ext hr'
        have hce : c' = ⟨m, hmk⟩ := Fin.ext hc'
        subst hre; subst hce
        rw [heq1, if_pos (by omega)]; simp [sizeReduceCol]
      · have haddr_ne : BitVec.ofNat 64 (bAddr k r'.val c'.val) ≠ BitVec.ofNat 64 (bAddr k r m) := by
          have ha1 := (env.b_access r'.isLt c'.isLt false).1
          have ha2 := (env.b_access hr hmk false).1
          apply word_ne_of_toNat_ne
          unfold bAddr; rw [ha1, ha2]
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

/-- One step of `sr_m_loop` (PC 64..84): `M[m, l] := M[m, l] - T0 * M[j, l]`. -/
private lemma sr_m_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {m j l : Nat} {q v_jl v_ml : Int}
    (hlj : l < j) (hjm : j < m) (hmk : m < k)
    (hf_mul : Fits10 (q * v_jl)) (hf_sub : Fits10 (v_ml - q * v_jl))
    {s : State}
    (hpc : s.pc = pcAddr 64)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 m)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 j)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 l)
    (ht0 : readBigS s (tSlot regions.scratch.1 0) = q)
    (hmjl : readBigS s (mSlot regions.scratch.1 j l) = v_jl)
    (hmml : readBigS s (mSlot regions.scratch.1 m l) = v_ml) :
    ∃ t : State,
      RunsLe regions s t 2150 ∧
      t.pc = pcAddr 64 ∧
      RegsEqOutside ClobLLL s t ∧
      MemEqOutsideSlots [tSlot regions.scratch.1 1, mSlot regions.scratch.1 m l] s t ∧
      t.getReg .x21 = BitVec.ofNat 64 j ∧
      t.getReg .x22 = BitVec.ofNat 64 (l + 1) ∧
      readBigS t (mSlot regions.scratch.1 m l) = v_ml - q * v_jl := by
  set sb := regions.scratch.1
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb_lt := env.scratch_end_lt
  -- PC 64..73: T1 := T0 * M[j, l]
  have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_64
    (by rw [hs6, hs5]; exact bge_lt_false (by omega) (by omega) hlj)
  set s1 := s.setPC (pcAddr 65)
  have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_65
  set s2 := (s1.setReg .x10 (s1.getReg .x8 + signExtend12 80)).setPC (pcAddr 66)
  have h2 := step_ADDI (regions := regions) (s := s2) (by decide) rfl decode_66
  set s3 := (s2.setReg .x11 (s2.getReg .x8 + signExtend12 0)).setPC (pcAddr 67)
  have hs3_s0 : s3.getReg .x8 = BitVec.ofNat 64 sb := by simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs0]
  have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 (tSlot sb 1) := by
    simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs0]
    unfold tSlot; exact addr_add_imm (base := sb) (off := 80) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)
  have hs3_x11 : s3.getReg .x11 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs0]
    unfold tSlot; simp only [mul_zero, Nat.add_zero]; exact addr_add_zero sb (by unfold SCRATCH_BYTES at hsb_lt; omega)
  have hs3_x21 : s3.getReg .x21 = BitVec.ofNat 64 j := by simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5]
  have hs3_x22 : s3.getReg .x22 = BitVec.ofNat 64 l := by simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6]
  obtain ⟨s9, hm_jl, hpc9, hreg9, hmem9, hs9_x12⟩ :=
    step_load_mSlot env (pc0 := 67) (i := j) (j := l) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      rfl decode_67 decode_68 decode_69 decode_70 decode_71 decode_72 hs3_s0 hs3_x21 hs3_x22
  have h9 := step_JAL (regions := regions) (s := s9) (target := PC_bi_mul) (by decide) (by decide) hpc9 decode_73 (by decide)
  set s10 := (s9.setReg .x1 (pcAddr 74)).setPC (pcAddr PC_bi_mul)
  have hpre1 := (((h0.trans h1).trans h2).trans hm_jl).trans h9
  have hreg_s3 : RegsEqOutside ClobLLL s s3 := by
    intro r hr; have h10' : r ≠ .x10 := fun h => hr (by subst h; decide); have h11' : r ≠ .x11 := fun h => hr (by subst h; decide)
    simp only [s3, s2, s1, getReg_setPC, getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h10']
  have hreg_s910 : RegsEqOutside ClobLLL s9 s10 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide)
    simp only [s10, getReg_setPC, getReg_setReg_ne _ _ h1']
  have hreg_s10 : RegsEqOutside ClobLLL s s10 := (hreg_s3.trans (hreg9.mono (by decide))).trans hreg_s910
  have hmem_s10 : MemEq s s10 := fun a =>
    (show s10.getMem a = s9.getMem a from rfl).trans ((hmem9 a).trans (show s3.getMem a = s.getMem a from rfl))
  have hs10_ra : s10.getReg .x1 = pcAddr 74 := by simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hs10_x10 : s10.getReg .x10 = BitVec.ofNat 64 (tSlot sb 1) := by
    simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg9 .x10 (by decide), hs3_x10]
  have hs10_x11 : s10.getReg .x11 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg9 .x11 (by decide), hs3_x11]
  have hs10_x12 : s10.getReg .x12 = BitVec.ofNat 64 (mSlot sb j l) := by
    simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_x12]; rfl
  obtain ⟨s11, hmul, hpc11, hreg11, hmem11, ht1_u⟩ :=
    bi_mul_spec env (valid_tSlot env (by decide)) (valid_tSlot env (by decide))
      (valid_mSlot env (by omega) (by omega))
      (tSlot_disj_tSlot (by decide)) (tSlot_disj_mSlot (by decide)) (by decide)
      rfl hs10_ra hs10_x10 hs10_x11 hs10_x12
  have ht1_s : readBigS s11 (tSlot sb 1) = q * v_jl := by
    have ha : readBigS s10 (tSlot sb 0) = q := (readBigS_eq_of_limbs fun _ _ => hmem_s10 _).trans ht0
    have hb : readBigS s10 (mSlot sb j l) = v_jl := (readBigS_eq_of_limbs fun _ _ => hmem_s10 _).trans hmjl
    rw [bi_mul_signed ht1_u (by rw [ha, hb]; exact hf_mul), ha, hb]
  -- PC 74..82: M[m, l] := M[m, l] - T1
  have hs11_s0 : s11.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg11 .x8 (by decide), hreg_s10 .x8 (by decide), hs0]
  have hs11_s4 : s11.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg11 .x20 (by decide), hreg_s10 .x20 (by decide), hs4]
  have hs11_x21 : s11.getReg .x21 = BitVec.ofNat 64 j := by
    rw [hreg11 .x21 (by decide)]; simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg9 .x21 (by decide), hs3_x21]
  have hs11_x22 : s11.getReg .x22 = BitVec.ofNat 64 l := by
    rw [hreg11 .x22 (by decide)]; simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg9 .x22 (by decide), hs3_x22]
  obtain ⟨s17, hm_ml, hpc17, hreg17, hmem17, hs17_x10⟩ :=
    step_load_mSlot env (pc0 := 74) (i := m) (j := l) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      hpc11 decode_74 decode_75 decode_76 decode_77 decode_78 decode_79 hs11_s0 hs11_s4 hs11_x22
  have h16 := step_ADDI (regions := regions) (s := s17) (by decide) hpc17 decode_80
  set s18 := (s17.setReg .x11 (s17.getReg .x10 + signExtend12 0)).setPC (pcAddr 81)
  have h17 := step_ADDI (regions := regions) (s := s18) (by decide) rfl decode_81
  set s19 := (s18.setReg .x12 (s18.getReg .x8 + signExtend12 80)).setPC (pcAddr 82)
  have h18 := step_JAL (regions := regions) (s := s19) (target := PC_bi_sub) (by decide) (by decide) rfl decode_82 (by decide)
  set s20 := (s19.setReg .x1 (pcAddr 83)).setPC (pcAddr PC_bi_sub)
  have hpre2 := ((hm_ml.trans h16).trans h17).trans h18
  have hreg_s1720 : RegsEqOutside ClobLLL s17 s20 := by
    intro r hr
    have h1' : r ≠ .x1 := fun h => hr (by subst h; decide)
    have h11' : r ≠ .x11 := fun h => hr (by subst h; decide)
    have h12' : r ≠ .x12 := fun h => hr (by subst h; decide)
    simp only [s20, s19, s18, getReg_setPC, getReg_setReg_ne _ _ h1', getReg_setReg_ne _ _ h12', getReg_setReg_ne _ _ h11']
  have hreg_s1120 : RegsEqOutside ClobLLL s11 s20 := (hreg17.mono (by decide)).trans hreg_s1720
  have hmem_s1120 : MemEq s11 s20 := fun a =>
    (show s20.getMem a = s17.getMem a from rfl).trans (hmem17 a)
  have hs20_ra : s20.getReg .x1 = pcAddr 83 := by simp only [s20, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hs20_x10 : s20.getReg .x10 = BitVec.ofNat 64 (mSlot sb m l) := by
    simp only [s20, s19, s18, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs17_x10]; rfl
  have hs20_x11 : s20.getReg .x11 = BitVec.ofNat 64 (mSlot sb m l) := by
    simp only [s20, s19, s18, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs17_x10]
    exact addr_add_zero (mSlot sb m l) (by unfold mSlot SCRATCH_BYTES at *; omega)
  have hs20_x12 : s20.getReg .x12 = BitVec.ofNat 64 (tSlot sb 1) := by
    simp only [s20, s19, s18, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    rw [hreg17 .x8 (by decide), hs11_s0]
    unfold tSlot; exact addr_add_imm (base := sb) (off := 80) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)
  obtain ⟨s21, hsub, hpc21, hreg21, hmem21, hml_u⟩ :=
    bi_sub_spec env (valid_mSlot env (by omega) (by omega)) (valid_mSlot env (by omega) (by omega))
      (valid_tSlot env (by decide)) (SlotAliasOrDisj.refl _) (SlotAliasOrDisj.ofDisj (tSlot_disj_mSlot (by decide)).symm)
      (by decide) rfl hs20_ra hs20_x10 hs20_x11 hs20_x12
  have hml_s : readBigS s21 (mSlot sb m l) = v_ml - q * v_jl := by
    have ha : readBigS s20 (mSlot sb m l) = v_ml := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s1120 _,
          readBigS_frame (by unfold mSlot SCRATCH_BYTES at *; omega) (tSlot_disj_mSlot (by decide)).symm hmem11,
          readBigS_eq_of_limbs fun _ _ => hmem_s10 _, hmml]
    have hb : readBigS s20 (tSlot sb 1) = q * v_jl :=
      (readBigS_eq_of_limbs fun _ _ => hmem_s1120 _).trans ht1_s
    rw [bi_sub_signed hml_u (by rw [ha, hb]; exact hf_sub), ha, hb]
  -- PC 83..84: l := l + 1, JAL x0, -80 (-> 64)
  have h19 := step_ADDI (regions := regions) (s := s21) (by decide) hpc21 decode_83
  set s22 := (s21.setReg .x22 (s21.getReg .x22 + signExtend12 1)).setPC (pcAddr 84)
  have h20 := step_JAL (regions := regions) (s := s22) (target := 64) (by decide) (by decide) rfl decode_84 (by decide)
  set t := (s22.setReg .x0 (pcAddr 85)).setPC (pcAddr 64)
  have ht_eq : t = s22.setPC (pcAddr 64) := rfl
  have hreg_all : RegsEqOutside ClobLLL s t := by
    have h1' := ((hreg_s10.trans (hreg11.mono ClobMul_sub_LLL)).trans hreg_s1120).trans (hreg21.mono ClobLeaf_sub_LLL)
    intro r hr; have h22 : r ≠ .x22 := fun h => hr (by subst h; decide)
    simp only [ht_eq, getReg_setPC, s22, getReg_setReg_ne _ _ h22]; exact h1' r hr
  have hmem_all : MemEqOutsideSlots [tSlot sb 1, mSlot sb m l] s t := by
    have hm1 : MemEqOutsideSlots [tSlot sb 1, mSlot sb m l] s s11 :=
      (MemEqOutsideSlots.ofMemEq hmem_s10).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem11)
    have hm2 : MemEqOutsideSlots [tSlot sb 1, mSlot sb m l] s11 s21 :=
      (MemEqOutsideSlots.ofMemEq hmem_s1120).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem21)
    exact (hm1.trans hm2).trans (MemEqOutsideSlots.ofMemEq fun _ => by simp only [ht_eq, s22, getMem_setPC, getMem_setReg])
  have hs21_x21 : s21.getReg .x21 = BitVec.ofNat 64 j := by
    rw [hreg21 .x21 (by decide)]; simp only [s20, s19, s18, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg17 .x21 (by decide), hs11_x21]
  have hs21_x22 : s21.getReg .x22 = BitVec.ofNat 64 l := by
    rw [hreg21 .x22 (by decide)]; simp only [s20, s19, s18, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg17 .x22 (by decide), hs11_x22]
  have ht_x21 : t.getReg .x21 = BitVec.ofNat 64 j := by
    simp only [ht_eq, getReg_setPC, s22, getReg_setReg_eq, reduceCtorEq, ite_false, hs21_x21]
  have ht_x22 : t.getReg .x22 = BitVec.ofNat 64 (l + 1) := by
    simp only [ht_eq, getReg_setPC, s22, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs21_x22]
    exact bv_add_one (by omega)
  have hval : readBigS t (mSlot sb m l) = v_ml - q * v_jl := by
    rw [show readBigS t (mSlot sb m l) = readBigS s21 (mSlot sb m l) from
          readBigS_eq_of_limbs fun _ _ => by simp only [t, s22, slotLimb, getMem_setPC, getMem_setReg], hml_s]
  have hruns : RunsLe regions s t 2150 := (((((hpre1.trans hmul).trans hpre2).trans hsub).trans h19).trans h20).weaken (by decide)
  exact ⟨t, hruns, rfl, hreg_all, hmem_all, ht_x21, ht_x22, hval⟩

/-- Full `sr_m_loop` (PC 64..85): updates `M[m, l]` for all `l ∈ [j - rem, j)`. -/
private lemma sr_m_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} {m j : Nat} {q : Int} (hjm : j < m) (hmk : m < k)
    (hfit : ∀ l : Fin k, l.val < j →
      Fits10 (q * bareissFinal B ⟨j, by omega⟩ l) ∧
      Fits10 (bareissFinal B ⟨m, hmk⟩ l - q * bareissFinal B ⟨j, by omega⟩ l)) :
    ∀ (rem : Nat), rem ≤ j → ∀ (s : State),
      s.pc = pcAddr 64 →
      s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 →
      s.getReg .x20 = BitVec.ofNat 64 m →
      s.getReg .x21 = BitVec.ofNat 64 j →
      s.getReg .x22 = BitVec.ofNat 64 (j - rem) →
      readBigS s (tSlot regions.scratch.1 0) = q →
      (∀ l : Fin k, j - rem ≤ l.val → l.val < j →
        readBigS s (mSlot regions.scratch.1 j l.val) = bareissFinal B ⟨j, by omega⟩ l ∧
        readBigS s (mSlot regions.scratch.1 m l.val) = bareissFinal B ⟨m, hmk⟩ l) →
      ∃ t : State,
        RunsLe regions s t (2150 * rem + 1) ∧
        t.pc = pcAddr 85 ∧
        RegsEqOutside ClobLLL s t ∧
        (∀ a : Word, (a.toNat < regions.scratch.1 ∨
          (regions.scratch.1 + 320 ≤ a.toNat ∧ a.toNat < regions.scratch.1 + 400)) → t.getMem a = s.getMem a) ∧
        t.getReg .x21 = BitVec.ofNat 64 j ∧
        (∀ i' l' : Fin k, (i'.val ≠ m ∨ l'.val < j - rem ∨ j ≤ l'.val) →
          readBigS t (mSlot regions.scratch.1 i'.val l'.val) = readBigS s (mSlot regions.scratch.1 i'.val l'.val)) ∧
        (∀ l : Fin k, j - rem ≤ l.val → l.val < j →
          readBigS t (mSlot regions.scratch.1 m l.val) =
            bareissFinal B ⟨m, hmk⟩ l - q * bareissFinal B ⟨j, by omega⟩ l) := by
  intro rem
  induction rem with
  | zero =>
    intro _ s hpc _ _ hs5 hs6 _ _
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 85) (by decide) (by decide) hpc decode_64 (by decide)
      (by rw [hs6, hs5]; simp only [Nat.sub_zero]; exact bge_ge_true (by omega) (by omega) le_rfl)
    exact ⟨s.setPC (pcAddr 85), h0.weaken (by omega), rfl,
      (RegsEqOutside.refl _ _).setPC_right, fun _ _ => rfl, by simp only [getReg_setPC, hs5],
      fun _ _ _ => rfl, fun _ h1 h2 => by omega⟩
  | succ rem' ih =>
    intro hrem s hpc hs0 hs4 hs5 hs6 ht0 hM
    set sb := regions.scratch.1
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have hsb_lt := env.scratch_end_lt
    set l := j - (rem' + 1)
    have hlj : l < j := by omega
    have hlk : l < k := by omega
    obtain ⟨hmjl, hmml⟩ := hM ⟨l, hlk⟩ le_rfl hlj
    obtain ⟨hf1, hf2⟩ := hfit ⟨l, hlk⟩ hlj
    obtain ⟨s1, hstep, hpc1, hreg1, hmem1, hx21_1, hx22_1, hval1⟩ :=
      sr_m_step env hlj hjm hmk hf1 hf2 hpc hs0 hs4 hs5 hs6 ht0 hmjl hmml
    have hpres_bt4 : ∀ a : Word, (a.toNat < sb ∨ (sb + 320 ≤ a.toNat ∧ a.toNat < sb + 400)) →
        s1.getMem a = s.getMem a := by
      intro a ha
      apply hmem1
      intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · unfold tSlot; rcases ha with h | ⟨h1, h2⟩ <;> omega
      · unfold mSlot; rcases ha with h | ⟨h1, h2⟩ <;> omega
    have hframe_m : ∀ i' l' : Fin k, (i'.val ≠ m ∨ l'.val ≠ l) →
        readBigS s1 (mSlot sb i'.val l'.val) = readBigS s (mSlot sb i'.val l'.val) := by
      intro i' l' hne
      exact readBigS_frame_slots (by unfold mSlot SCRATCH_BYTES at *; omega)
        (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
            · exact (tSlot_disj_mSlot (by decide)).symm
            · exact mSlot_disj_mSlot (by omega) (by omega) (by omega) (by omega) hne) hmem1
    have ht0_1 : readBigS s1 (tSlot sb 0) = q := by
      rw [readBigS_frame_slots (by unfold tSlot SCRATCH_BYTES at *; omega)
        (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
            · exact tSlot_disj_tSlot (by decide)
            · exact tSlot_disj_mSlot (by decide)) hmem1, ht0]
    have hx22_1' : s1.getReg .x22 = BitVec.ofNat 64 (j - rem') := by
      rw [hx22_1]; exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨t, hrest, hpc_t, hreg_t, hbt4_t, hx21_t, hpres_t, hfill_t⟩ :=
      ih (by omega) s1 hpc1 (by rw [hreg1 .x8 (by decide), hs0]) (by rw [hreg1 .x20 (by decide), hs4])
        hx21_1 hx22_1' ht0_1
        (fun l' hl'1 hl'2 =>
          ⟨by rw [hframe_m ⟨j, by omega⟩ l' (Or.inl (by dsimp; omega))]; exact (hM l' (by omega) hl'2).1,
           by rw [hframe_m ⟨m, hmk⟩ l' (Or.inr (by dsimp; omega))]; exact (hM l' (by omega) hl'2).2⟩)
    refine ⟨t, (hstep.trans hrest).weaken (by omega), hpc_t, hreg1.trans hreg_t,
      fun a ha => (hbt4_t a ha).trans (hpres_bt4 a ha), hx21_t, ?_, ?_⟩
    · intro i' l' hcond
      have hcond' : i'.val ≠ m ∨ l'.val < j - rem' ∨ j ≤ l'.val := by
        rcases hcond with h | h | h; exact Or.inl h; exact Or.inr (Or.inl (by omega)); exact Or.inr (Or.inr h)
      have hne : i'.val ≠ m ∨ l'.val ≠ l := by
        rcases hcond with h | h | h; exact Or.inl h; exact Or.inr (by omega); exact Or.inr (by omega)
      rw [hpres_t i' l' hcond', hframe_m i' l' hne]
    · intro l' hl'1 hl'2
      by_cases heq : l'.val = l
      · have hl'e : l' = ⟨l, hlk⟩ := Fin.ext heq
        subst hl'e
        rw [hpres_t ⟨m, hmk⟩ ⟨l, hlk⟩ (Or.inr (Or.inl (by dsimp; omega))), hval1]
      · exact hfill_t l' (by omega) hl'2

/-- One `j`-iteration of `sr_loop` (PC 13..86): computes `q = roundDiv M[m, j] M[j, j]`,
    reduces column `m` in `B` and updates row `m` of `M` (`0..j`). -/
private lemma sr_j_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    {m j : Nat} (hjm : j < m) (hmk : m < k)
    (hmu_m : ∀ l : Fin k, l.val ≤ j → |mu B ⟨m, hmk⟩ l| < (((2 : Int) ^ 144 : Int) : ℝ))
    (hred_j : ∀ l : Fin k, l.val < j → |mu B ⟨j, by omega⟩ l| ≤ 1 / 2)
    {s : State}
    (hB : HoldsBasis s B)
    (ht4 : readBigS s (tSlot regions.scratch.1 4) = 1)
    (hM : ∀ i l : Fin k, l.val ≤ i.val →
      readBigS s (mSlot regions.scratch.1 i.val l.val) = bareissFinal B i l)
    (hpc : s.pc = pcAddr 13)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8))
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 m)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 j) :
    let q := roundDiv (bareissFinal B ⟨m, hmk⟩ ⟨j, by omega⟩) (bareissFinal B ⟨j, by omega⟩ ⟨j, by omega⟩)
    let B' := sizeReduceCol B ⟨m, hmk⟩ ⟨j, by omega⟩ q
    ∃ t : State,
      RunsLe regions s t 271000 ∧
      t.pc = pcAddr 13 ∧
      RegsEqOutside ClobLLL s t ∧
      HoldsBasis t B' ∧
      readBigS t (tSlot regions.scratch.1 4) = 1 ∧
      (∀ i l : Fin k, l.val ≤ i.val →
        readBigS t (mSlot regions.scratch.1 i.val l.val) = bareissFinal B' i l) ∧
      t.getReg .x21 = (if j = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (j - 1)) := by
  set sb := regions.scratch.1
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb_lt := env.scratch_end_lt
  set mf : Fin k := ⟨m, hmk⟩
  set jf : Fin k := ⟨j, by omega⟩
  set q := roundDiv (bareissFinal B mf jf) (bareissFinal B jf jf)
  set B' := sizeReduceCol B mf jf q
  have hsr_fit := sr_fits10 hk8 B hdet hgs (m := mf) (j := jf) hjm hmu_m hred_j
  rcases hsr_fit with ⟨hd_pos, _, h2d_fit, _, hnum_fit, _, hall_fit⟩
  have hnneg_fit : Fits10 (-bareissFinal B mf jf) := fits10_neg_of_two_abs_add_pos hd_pos hnum_fit
  -- PC 13: BLT x21, x0, 296 (not taken since j ≥ 0)
  have hslt : BitVec.slt (s.getReg .x21) (s.getReg .x0) = false := by
    rw [hs5, getReg_x0]; exact bge_ge_true (by omega) (by decide) (Nat.zero_le j)
  have h0 := step_BLT_notTaken (regions := regions) (s := s) (by decide) hpc decode_13 hslt
  set s1 := s.setPC (pcAddr 14)
  -- PC 14..27: bi_round_div(T0, M[m, j], M[j, j])
  have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_14
  set s2 := (s1.setReg .x10 (s1.getReg .x8 + signExtend12 0)).setPC (pcAddr 15)
  have hs2_s0 : s2.getReg .x8 = BitVec.ofNat 64 sb := by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs0]
  have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs0]
    unfold tSlot; simp only [mul_zero, Nat.add_zero]; exact addr_add_zero sb (by unfold SCRATCH_BYTES at hsb_lt; omega)
  have hs2_s4 : s2.getReg .x20 = BitVec.ofNat 64 m := by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4]
  have hs2_x21 : s2.getReg .x21 = BitVec.ofNat 64 j := by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5]
  obtain ⟨s8, hm_mj, hpc8, hreg8, hmem8, hs8_x11⟩ :=
    step_load_mSlot env (pc0 := 15) (i := m) (j := j) (by decide) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide)
      rfl decode_15 decode_16 decode_17 decode_18 decode_19 decode_20 hs2_s0 hs2_s4 hs2_x21
  have hs8_s0 : s8.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg8 .x8 (by decide), hs2_s0]
  have hs8_x21 : s8.getReg .x21 = BitVec.ofNat 64 j := by rw [hreg8 .x21 (by decide), hs2_x21]
  obtain ⟨s14, hm_jj, hpc14, hreg14, hmem14, hs14_x12⟩ :=
    step_load_mSlot env (pc0 := 21) (i := j) (j := j) (by decide) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide)
      hpc8 decode_21 decode_22 decode_23 decode_24 decode_25 decode_26 hs8_s0 hs8_x21 hs8_x21
  have h14 := step_JAL (regions := regions) (s := s14) (target := PC_bi_round_div) (by decide) (by decide) hpc14 decode_27 (by decide)
  set s15 := (s14.setReg .x4 (pcAddr 28)).setPC (pcAddr PC_bi_round_div)
  have hpre1 := (((h0.trans h1).trans hm_mj).trans hm_jj).trans h14
  have hreg_s2 : RegsEqOutside ClobLLL s s2 := by
    intro r hr; have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    simp only [s2, s1, getReg_setPC, getReg_setReg_ne _ _ h10']
  have hreg_s1415 : RegsEqOutside ClobLLL s14 s15 := by
    intro r hr; have h4' : r ≠ .x4 := fun h => hr (by subst h; decide)
    simp only [s15, getReg_setPC, getReg_setReg_ne _ _ h4']
  have hreg_s15 : RegsEqOutside ClobLLL s s15 :=
    ((hreg_s2.trans (hreg8.mono (by decide))).trans (hreg14.mono (by decide))).trans hreg_s1415
  have hmem_s15 : MemEq s s15 := fun a =>
    (show s15.getMem a = s14.getMem a from rfl).trans ((hmem14 a).trans ((hmem8 a).trans (show s2.getMem a = s.getMem a from rfl)))
  have hs15_tp : s15.getReg .x4 = pcAddr 28 := by simp only [s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hs15_s0 : s15.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg_s15 .x8 (by decide), hs0]
  have hs15_x10 : s15.getReg .x10 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg14 .x10 (by decide), hreg8 .x10 (by decide), hs2_x10]
  have hs15_x11 : s15.getReg .x11 = BitVec.ofNat 64 (mSlot sb m j) := by
    simp only [s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg14 .x11 (by decide), hs8_x11]
  have hs15_x12 : s15.getReg .x12 = BitVec.ofNat 64 (mSlot sb j j) := by
    simp only [s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs14_x12]; rfl
  have h15_mj : readBigS s15 (mSlot sb m j) = bareissFinal B mf jf :=
    (readBigS_eq_of_limbs fun _ _ => hmem_s15 _).trans (hM mf jf (by dsimp [mf, jf]; omega))
  have h15_jj : readBigS s15 (mSlot sb j j) = bareissFinal B jf jf :=
    (readBigS_eq_of_limbs fun _ _ => hmem_s15 _).trans (hM jf jf le_rfl)
  obtain ⟨s16, hrdiv, hpc16, hreg16, hmem16, ht0_16⟩ :=
    bi_round_div_spec env (valid_tSlot env (by decide)) (valid_mSlot env (by omega) (by omega))
      (valid_mSlot env (by omega) (by omega))
      (tSlot_disj_mSlot (by decide)) (tSlot_disj_mSlot (by decide))
      (tSlot_disj_tSlot (i1 := 0) (i2 := 2) (by decide))
      (tSlot_disj_tSlot (i1 := 0) (i2 := 3) (by decide))
      (tSlot_disj_tSlot (i1 := 0) (i2 := 5) (by decide))
      (tSlot_disj_mSlot (idx := 2) (by decide)).symm (tSlot_disj_mSlot (idx := 3) (by decide)).symm
      (tSlot_disj_mSlot (idx := 5) (by decide)).symm
      (tSlot_disj_mSlot (idx := 2) (by decide)).symm (tSlot_disj_mSlot (idx := 3) (by decide)).symm
      (tSlot_disj_mSlot (idx := 5) (by decide)).symm (by decide)
      (by rw [h15_jj]; exact hd_pos) (by rw [h15_jj]; exact h2d_fit)
      (by rw [h15_mj, h15_jj]; exact hnum_fit) (by rw [h15_mj]; exact hnneg_fit)
      rfl hs15_tp hs15_s0 hs15_x10 hs15_x11 hs15_x12
  rw [h15_mj, h15_jj] at ht0_16
  have hB16 : HoldsBasis s16 B :=
    holdsBasis_of_memEqOutsideSlots env (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> (try unfold tSlot) <;> omega)
      (fun r c => (hmem_s15 _).trans (hB r c)) hmem16
  have ht4_16 : readBigS s16 (tSlot sb 4) = 1 := by
    rw [readBigS_frame_slots (by unfold tSlot SCRATCH_BYTES at *; omega)
      (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
          · exact tSlot_disj_tSlot (by decide)
          · exact tSlot_disj_tSlot (i1 := 4) (i2 := 2) (by decide)
          · exact tSlot_disj_tSlot (i1 := 4) (i2 := 3) (by decide)
          · exact tSlot_disj_tSlot (i1 := 4) (i2 := 5) (by decide)) hmem16,
      readBigS_eq_of_limbs fun _ _ => hmem_s15 _, ht4]
  have hM16 : ∀ i l : Fin k, l.val ≤ i.val → readBigS s16 (mSlot sb i.val l.val) = bareissFinal B i l := by
    intro i l hli
    rw [readBigS_frame_slots (by unfold mSlot SCRATCH_BYTES at *; omega)
      (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
          · exact (tSlot_disj_mSlot (by decide)).symm
          · exact (tSlot_disj_mSlot (idx := 2) (by decide)).symm
          · exact (tSlot_disj_mSlot (idx := 3) (by decide)).symm
          · exact (tSlot_disj_mSlot (idx := 5) (by decide)).symm) hmem16,
      readBigS_eq_of_limbs fun _ _ => hmem_s15 _, hM i l hli]
  -- PC 28..29: LD x24, x8, 0; ADDI x22, x0, 0
  have hs16_s0 : s16.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg16 .x8 (by decide), hs15_s0]
  have hs16_s1 : s16.getReg .x9 = BitVec.ofNat 64 k := by rw [hreg16 .x9 (by decide), hreg_s15 .x9 (by decide), hs1]
  have hs16_s2 : s16.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) := by rw [hreg16 .x18 (by decide), hreg_s15 .x18 (by decide), hs2]
  have hs16_s4 : s16.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg16 .x20 (by decide), hreg_s15 .x20 (by decide), hs4]
  have hs16_x21 : s16.getReg .x21 = BitVec.ofNat 64 j := by
    rw [hreg16 .x21 (by decide)]; simp only [s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg14 .x21 (by decide), hs8_x21]
  have haccT0 := (valid_tSlot env (idx := 0) (by decide)).limb_access env (i := 0) (by decide) false
  have hs16_addr0 : s16.getReg .x8 + signExtend12 0 = BitVec.ofNat 64 (tSlot sb 0 + 8 * 0) := by
    rw [hs16_s0]; unfold tSlot; simp only [mul_zero, Nat.add_zero]; exact addr_add_zero sb (by unfold SCRATCH_BYTES at hsb_lt; omega)
  have h15 := step_LD (regions := regions) (s := s16) (by decide) hpc16 decode_28
    (by rw [hs16_addr0]; exact haccT0.2.1) (by rw [hs16_addr0]; exact haccT0.2.2.1) (by rw [hs16_addr0]; exact haccT0.2.2.2)
  set s17 := (s16.setReg .x24 (s16.getMem (s16.getReg .x8 + signExtend12 0))).setPC (pcAddr 29)
  have h16 := step_ADDI (regions := regions) (s := s17) (by decide) rfl decode_29
  set s18 := (s17.setReg .x22 (s17.getReg .x0 + signExtend12 0)).setPC (pcAddr 30)
  have hreg_s1618 : RegsEqOutside ClobLLL s16 s18 := by
    intro r hr
    have h22 : r ≠ .x22 := fun h => hr (by subst h; decide)
    have h24 : r ≠ .x24 := fun h => hr (by subst h; decide)
    simp only [s18, s17, getReg_setPC, getReg_setReg_ne _ _ h22, getReg_setReg_ne _ _ h24]
  have hmem_s1618 : MemEq s16 s18 := fun _ => by simp only [s18, s17, getMem_setPC, getMem_setReg]
  have hs18_x24 : s18.getReg .x24 = BitVec.ofInt 64 q := by
    have h17_24 : s17.getReg .x24 = slotLimb s16 (tSlot sb 0) 0 := by
      simp only [s17, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs16_addr0]; rfl
    have h18_24 : s18.getReg .x24 = s17.getReg .x24 := by
      simp only [s18, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [h18_24, h17_24, slotLimb_zero_eq_ofInt, ht0_16]
  -- PC 30..45: sr_b_loop
  obtain ⟨s19, hbloop, hpc19, hreg19, hscr19, hB19⟩ :=
    sr_b_loop env hjm hmk (q := q) k le_rfl s18
      (fun r c => by simp only [Nat.sub_self, Nat.not_lt_zero, ite_false]; exact (hmem_s1618 _).trans (hB16 r c))
      rfl (by rw [hreg_s1618 .x9 (by decide), hs16_s1]) (by rw [hreg_s1618 .x18 (by decide), hs16_s2])
      (by rw [hreg_s1618 .x20 (by decide), hs16_s4])
      (by simp only [s18, s17, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs16_x21])
      (by simp only [Nat.sub_self, s18, s17, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
      hs18_x24
  have hscr1619 : MemEqOnScratch env s16 s19 :=
    MemEqOnScratch.trans (fun a _ => hmem_s1618 a) hscr19
  -- PC 45..53: T1 := T0 * M[j, j]
  have hs19_s0 : s19.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg19 .x8 (by decide), hreg_s1618 .x8 (by decide), hs16_s0]
  have hs19_s4 : s19.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg19 .x20 (by decide), hreg_s1618 .x20 (by decide), hs16_s4]
  have hs19_x21 : s19.getReg .x21 = BitVec.ofNat 64 j := by
    rw [hreg19 .x21 (by decide)]; simp only [s18, s17, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs16_x21]
  have h17 := step_ADDI (regions := regions) (s := s19) (by decide) hpc19 decode_45
  set s20 := (s19.setReg .x10 (s19.getReg .x8 + signExtend12 80)).setPC (pcAddr 46)
  have h18 := step_ADDI (regions := regions) (s := s20) (by decide) rfl decode_46
  set s21 := (s20.setReg .x11 (s20.getReg .x8 + signExtend12 0)).setPC (pcAddr 47)
  have hs21_s0 : s21.getReg .x8 = BitVec.ofNat 64 sb := by simp only [s21, s20, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs19_s0]
  have hs21_x10 : s21.getReg .x10 = BitVec.ofNat 64 (tSlot sb 1) := by
    simp only [s21, s20, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs19_s0]
    unfold tSlot; exact addr_add_imm (base := sb) (off := 80) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)
  have hs21_x11 : s21.getReg .x11 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s21, s20, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs19_s0]
    unfold tSlot; simp only [mul_zero, Nat.add_zero]; exact addr_add_zero sb (by unfold SCRATCH_BYTES at hsb_lt; omega)
  have hs21_x21 : s21.getReg .x21 = BitVec.ofNat 64 j := by simp only [s21, s20, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs19_x21]
  obtain ⟨s27, hm_jj2, hpc27, hreg27, hmem27, hs27_x12⟩ :=
    step_load_mSlot env (pc0 := 47) (i := j) (j := j) (by decide) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide)
      rfl decode_47 decode_48 decode_49 decode_50 decode_51 decode_52 hs21_s0 hs21_x21 hs21_x21
  have h25 := step_JAL (regions := regions) (s := s27) (target := PC_bi_mul) (by decide) (by decide) hpc27 decode_53 (by decide)
  set s28 := (s27.setReg .x1 (pcAddr 54)).setPC (pcAddr PC_bi_mul)
  have hpre2 := (((h17.trans h18).trans hm_jj2).trans h25)
  have hreg_s1921 : RegsEqOutside ClobLLL s19 s21 := by
    intro r hr; have h10' : r ≠ .x10 := fun h => hr (by subst h; decide); have h11' : r ≠ .x11 := fun h => hr (by subst h; decide)
    simp only [s21, s20, getReg_setPC, getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h10']
  have hreg_s2728 : RegsEqOutside ClobLLL s27 s28 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide)
    simp only [s28, getReg_setPC, getReg_setReg_ne _ _ h1']
  have hreg_s1928 : RegsEqOutside ClobLLL s19 s28 := (hreg_s1921.trans (hreg27.mono (by decide))).trans hreg_s2728
  have hmem_s1928 : MemEq s19 s28 := fun a =>
    (show s28.getMem a = s27.getMem a from rfl).trans ((hmem27 a).trans (show s21.getMem a = s19.getMem a from rfl))
  have hs28_ra : s28.getReg .x1 = pcAddr 54 := by simp only [s28, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hs28_x10 : s28.getReg .x10 = BitVec.ofNat 64 (tSlot sb 1) := by
    simp only [s28, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg27 .x10 (by decide), hs21_x10]
  have hs28_x11 : s28.getReg .x11 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s28, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg27 .x11 (by decide), hs21_x11]
  have hs28_x12 : s28.getReg .x12 = BitVec.ofNat 64 (mSlot sb j j) := by
    simp only [s28, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs27_x12]; rfl
  obtain ⟨s29, hmul_jj, hpc29, hreg29, hmem29, ht1_29_u⟩ :=
    bi_mul_spec env (valid_tSlot env (by decide)) (valid_tSlot env (by decide))
      (valid_mSlot env (by omega) (by omega))
      (tSlot_disj_tSlot (by decide)) (tSlot_disj_mSlot (by decide)) (by decide)
      rfl hs28_ra hs28_x10 hs28_x11 hs28_x12
  have ht1_29_s : readBigS s29 (tSlot sb 1) = q * bareissFinal B jf jf := by
    have ha : readBigS s28 (tSlot sb 0) = q := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s1928 _,
          readBigS_of_memEqOnScratch env (valid_tSlot env (by decide)) hscr1619, ht0_16]
    have hb : readBigS s28 (mSlot sb j j) = bareissFinal B jf jf := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s1928 _,
          readBigS_of_memEqOnScratch env (valid_mSlot env (by omega) (by omega)) hscr1619, hM16 jf jf le_rfl]
    rw [bi_mul_signed ht1_29_u (by rw [ha, hb]; exact (hall_fit jf le_rfl).2.2.1), ha, hb]
  -- PC 54..62: M[m, j] := M[m, j] - T1
  have hs29_s0 : s29.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg29 .x8 (by decide), hreg_s1928 .x8 (by decide), hs19_s0]
  have hs29_s4 : s29.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg29 .x20 (by decide), hreg_s1928 .x20 (by decide), hs19_s4]
  have hs29_x21 : s29.getReg .x21 = BitVec.ofNat 64 j := by
    rw [hreg29 .x21 (by decide)]; simp only [s28, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg27 .x21 (by decide), hs21_x21]
  obtain ⟨s35, hm_mj2, hpc35, hreg35, hmem35, hs35_x10⟩ :=
    step_load_mSlot env (pc0 := 54) (i := m) (j := j) (by decide) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide)
      hpc29 decode_54 decode_55 decode_56 decode_57 decode_58 decode_59 hs29_s0 hs29_s4 hs29_x21
  have h32 := step_ADDI (regions := regions) (s := s35) (by decide) hpc35 decode_60
  set s36 := (s35.setReg .x11 (s35.getReg .x10 + signExtend12 0)).setPC (pcAddr 61)
  have h33 := step_ADDI (regions := regions) (s := s36) (by decide) rfl decode_61
  set s37 := (s36.setReg .x12 (s36.getReg .x8 + signExtend12 80)).setPC (pcAddr 62)
  have h34 := step_JAL (regions := regions) (s := s37) (target := PC_bi_sub) (by decide) (by decide) rfl decode_62 (by decide)
  set s38 := (s37.setReg .x1 (pcAddr 63)).setPC (pcAddr PC_bi_sub)
  have hpre3 := ((hm_mj2.trans h32).trans h33).trans h34
  have hreg_s3538 : RegsEqOutside ClobLLL s35 s38 := by
    intro r hr
    have h1' : r ≠ .x1 := fun h => hr (by subst h; decide)
    have h11' : r ≠ .x11 := fun h => hr (by subst h; decide)
    have h12' : r ≠ .x12 := fun h => hr (by subst h; decide)
    simp only [s38, s37, s36, getReg_setPC, getReg_setReg_ne _ _ h1', getReg_setReg_ne _ _ h12', getReg_setReg_ne _ _ h11']
  have hreg_s2938 : RegsEqOutside ClobLLL s29 s38 := (hreg35.mono (by decide)).trans hreg_s3538
  have hmem_s2938 : MemEq s29 s38 := fun a =>
    (show s38.getMem a = s35.getMem a from rfl).trans (hmem35 a)
  have hs38_ra : s38.getReg .x1 = pcAddr 63 := by simp only [s38, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hs38_x10 : s38.getReg .x10 = BitVec.ofNat 64 (mSlot sb m j) := by
    simp only [s38, s37, s36, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs35_x10]; rfl
  have hs38_x11 : s38.getReg .x11 = BitVec.ofNat 64 (mSlot sb m j) := by
    simp only [s38, s37, s36, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs35_x10]
    exact addr_add_zero (mSlot sb m j) (by unfold mSlot SCRATCH_BYTES at *; omega)
  have hs38_x12 : s38.getReg .x12 = BitVec.ofNat 64 (tSlot sb 1) := by
    simp only [s38, s37, s36, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    rw [hreg35 .x8 (by decide), hs29_s0]
    unfold tSlot; exact addr_add_imm (base := sb) (off := 80) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)
  obtain ⟨s39, hsub_mj, hpc39, hreg39, hmem39, hmj_39_u⟩ :=
    bi_sub_spec env (valid_mSlot env (by omega) (by omega)) (valid_mSlot env (by omega) (by omega))
      (valid_tSlot env (by decide)) (SlotAliasOrDisj.refl _) (SlotAliasOrDisj.ofDisj (tSlot_disj_mSlot (by decide)).symm)
      (by decide) rfl hs38_ra hs38_x10 hs38_x11 hs38_x12
  have hmem_s1939 : MemEqOutsideSlots [tSlot sb 1, mSlot sb m j] s19 s39 := by
    have hm1 : MemEqOutsideSlots [tSlot sb 1, mSlot sb m j] s19 s29 :=
      (MemEqOutsideSlots.ofMemEq hmem_s1928).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem29)
    have hm2 : MemEqOutsideSlots [tSlot sb 1, mSlot sb m j] s29 s39 :=
      (MemEqOutsideSlots.ofMemEq hmem_s2938).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem39)
    exact hm1.trans hm2
  have hmj_39_s : readBigS s39 (mSlot sb m j) = bareissFinal B mf jf - q * bareissFinal B jf jf := by
    have ha : readBigS s38 (mSlot sb m j) = bareissFinal B mf jf := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s2938 _,
          readBigS_frame (by unfold mSlot SCRATCH_BYTES at *; omega) (tSlot_disj_mSlot (by decide)).symm hmem29,
          readBigS_eq_of_limbs fun _ _ => hmem_s1928 _,
          readBigS_of_memEqOnScratch env (valid_mSlot env (by omega) (by omega)) hscr1619, hM16 mf jf (by dsimp [mf, jf]; omega)]
    have hb : readBigS s38 (tSlot sb 1) = q * bareissFinal B jf jf :=
      (readBigS_eq_of_limbs fun _ _ => hmem_s2938 _).trans ht1_29_s
    rw [bi_sub_signed hmj_39_u (by rw [ha, hb]; exact (hall_fit jf le_rfl).2.2.2), ha, hb]
  -- PC 63: ADDI x22, x0, 0 -> PC 64..85: sr_m_loop
  have hs39_s0 : s39.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg39 .x8 (by decide), hreg_s2938 .x8 (by decide), hs29_s0]
  have hs39_s4 : s39.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg39 .x20 (by decide), hreg_s2938 .x20 (by decide), hs29_s4]
  have hs39_x21 : s39.getReg .x21 = BitVec.ofNat 64 j := by
    rw [hreg39 .x21 (by decide)]; simp only [s38, s37, s36, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg35 .x21 (by decide), hs29_x21]
  have h35 := step_ADDI (regions := regions) (s := s39) (by decide) hpc39 decode_63
  set s40 := (s39.setReg .x22 (s39.getReg .x0 + signExtend12 0)).setPC (pcAddr 64)
  have hreg_s3940 : RegsEqOutside ClobLLL s39 s40 := by
    intro r hr; have h22 : r ≠ .x22 := fun h => hr (by subst h; decide)
    simp only [s40, getReg_setPC, getReg_setReg_ne _ _ h22]
  have hread40 : ∀ a, readBigS s40 a = readBigS s39 a := fun a =>
    readBigS_eq_of_limbs fun _ _ => by simp only [s40, slotLimb, getMem_setPC, getMem_setReg]
  have ht0_40 : readBigS s40 (tSlot sb 0) = q := by
    rw [hread40, readBigS_frame_slots (by unfold tSlot SCRATCH_BYTES at *; omega)
      (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
          · exact tSlot_disj_tSlot (by decide)
          · exact tSlot_disj_mSlot (by decide)) hmem_s1939,
      readBigS_of_memEqOnScratch env (valid_tSlot env (by decide)) hscr1619, ht0_16]
  have hM39_ne : ∀ i' l' : Fin k, l'.val ≤ i'.val → (i'.val ≠ m ∨ l'.val ≠ j) →
      readBigS s39 (mSlot sb i'.val l'.val) = bareissFinal B i' l' := by
    intro i' l' hli hne
    rw [readBigS_frame_slots (by unfold mSlot SCRATCH_BYTES at *; omega)
      (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
          · exact (tSlot_disj_mSlot (by decide)).symm
          · exact mSlot_disj_mSlot (by omega) (by omega) (by omega) (by omega) hne) hmem_s1939,
      readBigS_of_memEqOnScratch env (valid_mSlot env (by omega) (by omega)) hscr1619, hM16 i' l' hli]
  obtain ⟨s41, hmloop, hpc41, hreg41, hbt4_41, hx21_41, hpres41, hfill41⟩ :=
    sr_m_loop env hjm hmk (q := q)
      (fun l hlj => ⟨(hall_fit l (le_of_lt hlj)).2.2.1, (hall_fit l (le_of_lt hlj)).2.2.2⟩)
      j le_rfl s40 rfl (by simp only [s40, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs39_s0]; rfl)
      (by simp only [s40, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs39_s4])
      (by simp only [s40, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs39_x21])
      (by simp only [Nat.sub_self, s40, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
      ht0_40
      (fun l _ hlj =>
        ⟨by rw [hread40]; exact hM39_ne jf l (by dsimp [jf]; omega) (Or.inl (by dsimp [jf]; omega)),
         by rw [hread40]; exact hM39_ne mf l (by dsimp [mf]; omega) (Or.inr (by omega))⟩)
  -- PC 85..86: x21 := j - 1, JAL x0, -292 (-> 13)
  have h36 := step_ADDI (regions := regions) (s := s41) (by decide) hpc41 decode_85
  set s42 := (s41.setReg .x21 (s41.getReg .x21 + signExtend12 (-1))).setPC (pcAddr 86)
  have h37 := step_JAL (regions := regions) (s := s42) (target := 13) (by decide) (by decide) rfl decode_86 (by decide)
  set t := (s42.setReg .x0 (pcAddr 87)).setPC (pcAddr 13)
  have ht_eq : t = s42.setPC (pcAddr 13) := rfl
  have hreg_all : RegsEqOutside ClobLLL s t := by
    have h1' := ((((((((hreg_s15.trans (hreg16.mono ClobSdiv_sub_LLL)).trans hreg_s1618).trans
      (hreg19.mono (by decide))).trans hreg_s1928).trans (hreg29.mono ClobMul_sub_LLL)).trans
      hreg_s2938).trans (hreg39.mono ClobLeaf_sub_LLL)).trans hreg_s3940).trans hreg41
    intro r hr; have h21 : r ≠ .x21 := fun h => hr (by subst h; decide)
    simp only [ht_eq, getReg_setPC, s42, getReg_setReg_ne _ _ h21]; exact h1' r hr
  have hread_t41 : ∀ a, t.getMem a = s41.getMem a := fun a => by
    simp only [ht_eq, getMem_setPC, s42, getMem_setReg]
  have hB_t : HoldsBasis t B' := by
    have hB39 : HoldsBasis s39 B' :=
      holdsBasis_of_memEqOutsideSlots env
        (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
            · unfold tSlot; omega
            · unfold mSlot; omega) hB19 hmem_s1939
    intro r c
    have hacc := env.b_access r.isLt c.isLt false
    have hsb := env.scratch_base_eq
    have hidx : r.val * k + c.val < k * k := by
      have h1' : (r.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
      have h2' : r.val * k + k = (r.val + 1) * k := by rw [Nat.succ_mul]
      omega
    rw [hread_t41, hbt4_41 _ (Or.inl (by unfold bAddr; rw [hacc.1, hsb]; omega))]
    exact (show s40.getMem _ = s39.getMem _ from rfl).trans (hB39 r c)
  have ht4_t : readBigS t (tSlot sb 4) = 1 := by
    have ht4_39 : readBigS s39 (tSlot sb 4) = 1 := by
      rw [readBigS_frame_slots (by unfold tSlot SCRATCH_BYTES at *; omega)
        (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
            · exact tSlot_disj_tSlot (i1 := 4) (i2 := 1) (by decide)
            · exact tSlot_disj_mSlot (by decide)) hmem_s1939,
        readBigS_of_memEqOnScratch env (valid_tSlot env (by decide)) hscr1619, ht4_16]
    have ht4_41 : readBigS s41 (tSlot sb 4) = readBigS s40 (tSlot sb 4) := by
      apply readBigS_eq_of_limbs; intro i hi
      apply hbt4_41; right
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold tSlot SCRATCH_BYTES at *; omega)]
      unfold tSlot; omega
    rw [readBigS_eq_of_limbs fun _ _ => hread_t41 _, ht4_41, hread40, ht4_39]
  have hM_t : ∀ i l : Fin k, l.val ≤ i.val → readBigS t (mSlot sb i.val l.val) = bareissFinal B' i l := by
    have hupd := bareissFinal_sizeReduceCol B hdet (m := mf) (j := jf) hjm q
    rcases hupd with ⟨hdiag, hne_m, hgt_j, heq_j, hlt_j⟩
    intro i l hli
    rw [readBigS_eq_of_limbs fun _ _ => hread_t41 _]
    by_cases him : i = mf
    · subst him
      by_cases hlj : l.val < j
      · rw [hfill41 l (by omega) hlj, hlt_j l hlj]
      · by_cases heq : l.val = j
        · have hle : l = jf := Fin.ext heq; subst hle
          rw [hpres41 mf jf (Or.inr (Or.inr le_rfl)), hread40, hmj_39_s, heq_j]
        · by_cases heqm : l = mf
          · subst heqm
            rw [hpres41 mf mf (Or.inr (Or.inr (by dsimp [mf]; omega))), hread40,
                hM39_ne mf mf le_rfl (Or.inr (by dsimp [mf]; omega)), hdiag mf]
          · have hltm : l.val < m := lt_of_le_of_ne hli (fun h => heqm (Fin.ext h))
            rw [hpres41 mf l (Or.inr (Or.inr (by omega))), hread40,
                hM39_ne mf l hli (Or.inr (by omega)), hgt_j l (by dsimp [jf]; omega) hltm]
    · have him_val : i.val ≠ m := fun h => him (Fin.ext h)
      rw [hpres41 i l (Or.inl him_val), hread40, hM39_ne i l hli (Or.inl him_val)]
      by_cases hli' : l.val = i.val
      · have hle : l = i := Fin.ext hli'; rw [hle]; exact (hdiag i).symm
      · exact (hne_m i l (lt_of_le_of_ne hli hli') him).symm
  have ht_x21 : t.getReg .x21 = (if j = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (j - 1)) := by
    simp only [ht_eq, getReg_setPC, s42, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx21_41]
    by_cases hj0 : j = 0
    · subst hj0; rw [if_pos rfl]; decide
    · rw [if_neg hj0]; exact bv_sub_one (by omega) (by omega)
  have hruns : RunsLe regions s t 271000 := ((((((((((((hpre1.trans hrdiv).trans h15).trans h16).trans hbloop).trans hpre2).trans
    hmul_jj).trans hpre3).trans hsub_mj).trans h35).trans hmloop).trans h36).trans h37).weaken (by omega)
  exact ⟨t, hruns, rfl, hreg_all, hB_t, ht4_t, hM_t, ht_x21⟩

/-- Full `sr_loop` (PC 13..87): size-reduces column `m` against `j = cnt - 1` down to `0`. -/
private lemma sr_loop_aux {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {m : Nat} (hm1 : 1 ≤ m) (hmk : m < k) :
    ∀ (cnt : Nat), cnt ≤ m → ∀ (B : Basis k) (s : State),
      B.det ≠ 0 →
      (∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39) →
      (∀ i l : Fin k, i.val < m → l.val < i.val → 2 * |bareissFinal B i l| ≤ gramDet B (l.val + 1)) →
      (∀ l : Fin k, cnt ≤ l.val → l.val < m → 2 * |bareissFinal B ⟨m, hmk⟩ l| ≤ gramDet B (l.val + 1)) →
      (∀ l : Fin k, l.val < cnt → |mu B ⟨m, hmk⟩ l| < (((2 : Int) ^ (138 + (m - cnt)) : Int) : ℝ)) →
      HoldsBasis s B →
      readBigS s (tSlot regions.scratch.1 4) = 1 →
      (∀ i l : Fin k, l.val ≤ i.val →
        readBigS s (mSlot regions.scratch.1 i.val l.val) = bareissFinal B i l) →
      s.pc = pcAddr 13 →
      s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) →
      s.getReg .x20 = BitVec.ofNat 64 m →
      s.getReg .x21 = (if cnt = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (cnt - 1)) →
      ∃ (B' : Basis k) (t : State),
        RunsLe regions s t (271000 * cnt + 1) ∧
        t.pc = pcAddr 87 ∧
        RegsEqOutside ClobLLL s t ∧
        B'.det = B.det ∧
        (∀ v : Vector k, InLattice B' v → InLattice B v) ∧
        (∀ l : Fin k, gs B' l = gs B l) ∧
        (∀ c : Fin k, c.val ≠ m → col B' c = col B c) ∧
        lllPotential B' = lllPotential B ∧
        (∀ i l : Fin k, i.val ≤ m → l.val < i.val →
          2 * |bareissFinal B' i l| ≤ gramDet B' (l.val + 1)) ∧
        HoldsBasis t B' ∧
        readBigS t (tSlot regions.scratch.1 4) = 1 ∧
        (∀ i l : Fin k, l.val ≤ i.val →
          readBigS t (mSlot regions.scratch.1 i.val l.val) = bareissFinal B' i l) := by
  intro cnt
  induction cnt with
  | zero =>
    intro _ B s _ _ hred_pre hred_m _ hB ht4 hM hpc _ _ _ _ hs5
    have hslt : BitVec.slt (s.getReg .x21) (s.getReg .x0) = true := by
      rw [hs5, if_pos rfl, getReg_x0]; decide
    have h0 := step_BLT_taken (regions := regions) (s := s) (target := 87) (by decide) (by decide) hpc decode_13 (by decide) hslt
    refine ⟨B, s.setPC (pcAddr 87), h0.weaken (by omega), rfl,
      (RegsEqOutside.refl _ _).setPC_right, rfl, fun _ h => h, fun _ => rfl, fun _ _ => rfl, rfl,
      ?_, hB, ht4, hM⟩
    intro i l him hli
    by_cases heq : i.val = m
    · have hie : i = ⟨m, hmk⟩ := Fin.ext heq; subst hie; exact hred_m l (Nat.zero_le _) hli
    · exact hred_pre i l (by omega) hli
  | succ j ih =>
    intro hjm B s hdet hgs hred_pre hred_m hmu_m hB ht4 hM hpc hs0 hs1 hs2 hs4 hs5
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have hs5' : s.getReg .x21 = BitVec.ofNat 64 j := by simpa using hs5
    have hE_le : 138 + (m - (j + 1)) ≤ 144 := by omega
    have hmu144 : ∀ l : Fin k, l.val ≤ j → |mu B ⟨m, hmk⟩ l| < (((2 : Int) ^ 144 : Int) : ℝ) := by
      intro l hlj
      have h1 := hmu_m l (by omega)
      have hpow : (((2 : Int) ^ (138 + (m - (j + 1))) : Int) : ℝ) ≤ (((2 : Int) ^ 144 : Int) : ℝ) :=
        Int.cast_le.mpr (pow_le_pow_right₀ (by norm_num) hE_le)
      exact lt_of_lt_of_le h1 hpow
    have hred_j : ∀ l : Fin k, l.val < j → |mu B ⟨j, by omega⟩ l| ≤ 1 / 2 := by
      intro l hlj
      exact (abs_mu_le_half_iff B hdet (i := ⟨j, by omega⟩) (j := l) hlj).mp (hred_pre ⟨j, by omega⟩ l (by dsimp; omega) hlj)
    set q := roundDiv (bareissFinal B ⟨m, hmk⟩ ⟨j, by omega⟩) (bareissFinal B ⟨j, by omega⟩ ⟨j, by omega⟩)
    set B1 := sizeReduceCol B ⟨m, hmk⟩ ⟨j, by omega⟩ q
    obtain ⟨s1, hstep, hpc1, hreg1, hB1, ht4_1, hM1, hx21_1⟩ :=
      sr_j_step env hdet hgs (by omega) hmk hmu144 hred_j hB ht4 hM hpc hs0 hs1 hs2 hs4 hs5'
    have hdet1 : B1.det = B.det := det_sizeReduceCol B (fun h => by have := congrArg Fin.val h; dsimp at this; omega) q
    have hdet1_ne : B1.det ≠ 0 := hdet1 ▸ hdet
    have hgs1 : ∀ l : Fin k, gs B1 l = gs B l := gs_sizeReduceCol B hdet (by dsimp; omega) q
    have hgs1_lt : ∀ l : Fin k, normSq (gs B1 l) < (2 : ℝ) ^ 39 := fun l => by rw [hgs1 l]; exact hgs l
    have hupd := bareissFinal_sizeReduceCol B hdet (m := ⟨m, hmk⟩) (j := ⟨j, by omega⟩) (by dsimp; omega) q
    have hq_half : |(q : ℝ) - mu B ⟨m, hmk⟩ ⟨j, by omega⟩| ≤ 1 / 2 := by
      have hd_eq : bareissFinal B ⟨j, by omega⟩ ⟨j, by omega⟩ = gramDet B (j + 1) := bareissFinal_diag B ⟨j, by omega⟩
      have hd_pos : 0 < bareissFinal B ⟨j, by omega⟩ ⟨j, by omega⟩ := by rw [hd_eq]; exact gramDet_pos B hdet (by omega)
      have hmu_eq : mu B ⟨m, hmk⟩ ⟨j, by omega⟩ =
          (bareissFinal B ⟨m, hmk⟩ ⟨j, by omega⟩ : ℝ) / (bareissFinal B ⟨j, by omega⟩ ⟨j, by omega⟩ : ℝ) := by
        rw [hd_eq, bareissFinal_lower B (by dsimp; omega), bareissInt_mu B hdet ⟨m, hmk⟩ ⟨j, by omega⟩]
        have hne : (gramDet B (j + 1) : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast gramDet_pos B hdet (by omega))
        field_simp [hne]
      rw [hmu_eq, abs_sub_comm]
      exact roundDiv_real_abs_sub hd_pos
    obtain ⟨hmu1_j, hmu1_lt⟩ := sr_mu_step B hdet (m := ⟨m, hmk⟩) (j := ⟨j, by omega⟩) (by dsimp; omega) q
      (E := 138 + (m - (j + 1))) (fun l hlj => hmu_m l (by dsimp at hlj; omega)) hred_j hq_half
    have hred_pre1 : ∀ i l : Fin k, i.val < m → l.val < i.val → 2 * |bareissFinal B1 i l| ≤ gramDet B1 (l.val + 1) := by
      intro i l him hli
      dsimp only [B1]
      rw [hupd.2.1 i l hli (fun h => by subst h; dsimp at him; omega),
          gramDet_sizeReduceCol B hdet (m := ⟨m, hmk⟩) (j := ⟨j, by omega⟩) (by dsimp; omega) q (l.val + 1) (by omega)]
      exact hred_pre i l him hli
    have hred_m1 : ∀ l : Fin k, j ≤ l.val → l.val < m → 2 * |bareissFinal B1 ⟨m, hmk⟩ l| ≤ gramDet B1 (l.val + 1) := by
      intro l hjl hlm
      by_cases heq : l.val = j
      · have hle : l = ⟨j, by omega⟩ := Fin.ext heq; rw [hle]
        exact (abs_mu_le_half_iff B1 hdet1_ne (by dsimp; omega)).mpr hmu1_j
      · dsimp only [B1]
        rw [hupd.2.2.1 l (by dsimp; omega) hlm,
            gramDet_sizeReduceCol B hdet (m := ⟨m, hmk⟩) (j := ⟨j, by omega⟩) (by dsimp; omega) q (l.val + 1) (by omega)]
        exact hred_m l (by omega) hlm
    have hmu_m1 : ∀ l : Fin k, l.val < j → |mu B1 ⟨m, hmk⟩ l| < (((2 : Int) ^ (138 + (m - j)) : Int) : ℝ) := by
      intro l hlj
      rw [show 138 + (m - j) = (138 + (m - (j + 1))) + 1 by omega]
      exact hmu1_lt l hlj
    obtain ⟨B', t, hrest, hpc_t, hreg_t, hdet_t, hlat_t, hgs_t, hcol_t, hpot_t, hred_t, hBt, ht4_t, hMt⟩ :=
      ih (by omega) B1 s1 hdet1_ne hgs1_lt hred_pre1 hred_m1 hmu_m1 hB1 ht4_1 hM1 hpc1
        (by rw [hreg1 .x8 (by decide), hs0]) (by rw [hreg1 .x9 (by decide), hs1])
        (by rw [hreg1 .x18 (by decide), hs2]) (by rw [hreg1 .x20 (by decide), hs4]) hx21_1
    refine ⟨B', t, (hstep.trans hrest).weaken (by omega), hpc_t, hreg1.trans hreg_t,
      hdet_t.trans hdet1,
      fun v hv => inLattice_sizeReduceCol (fun h => by have := congrArg Fin.val h; dsimp at this; omega) q (hlat_t v hv),
      fun l => (hgs_t l).trans (hgs1 l),
      fun c hcm => (hcol_t c hcm).trans (col_sizeReduceCol_ne B (fun h => hcm (congrArg Fin.val h)) q),
      hpot_t.trans (lllPotential_sizeReduceCol B hdet (by dsimp; omega) q),
      hred_t, hBt, ht4_t, hMt⟩

/-! ## 2. Lovász Check (PC 87..146) and Column Swap (PC 147..161) -/

/-- Exact specification of `lovasz_check` (PC 87..146):
    computes `x10 = 1` iff `4 * (d_{m+1}*d_{m-1} + λ_{m, m-1}^2) < 3 * d_m^2`,
    setting `x21 = m - 1`, preserving `B`, `T4`, `M`, and `s0..s4`, in `≤ 13_000` cycles. -/
private lemma lovasz_check_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    {m : Nat} (hm1 : 1 ≤ m) (hmk : m < k)
    (hsr : 2 * |bareissFinal B ⟨m, hmk⟩ ⟨m - 1, by omega⟩| ≤ gramDet B m)
    {s : State}
    (hB : HoldsBasis s B)
    (ht4 : readBigS s (tSlot regions.scratch.1 4) = 1)
    (hM : ∀ i l : Fin k, l.val ≤ i.val →
      readBigS s (mSlot regions.scratch.1 i.val l.val) = bareissFinal B i l)
    (hpc : s.pc = pcAddr 87)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 m) :
    ∃ t : State,
      RunsLe regions s t 13000 ∧
      t.pc = pcAddr 146 ∧
      RegsEqOutside ClobLLL s t ∧
      MemEqOutsideSlots [tSlot regions.scratch.1 0, tSlot regions.scratch.1 1,
        tSlot regions.scratch.1 2, tSlot regions.scratch.1 3] s t ∧
      t.getReg .x21 = BitVec.ofNat 64 (m - 1) ∧
      t.getReg .x10 = (if (4 : Int) * (gramDet B (m + 1) * gramDet B (m - 1) +
          (bareissFinal B ⟨m, hmk⟩ ⟨m - 1, by omega⟩) ^ 2) < (3 : Int) * (gramDet B m) ^ 2
        then 1 else 0) := by
  set sb := regions.scratch.1
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb_lt := env.scratch_end_lt
  set mf : Fin k := ⟨m, hmk⟩
  set m1f : Fin k := ⟨m - 1, by omega⟩
  set dprev := gramDet B (m - 1)
  set dm := gramDet B m
  set dnext := gramDet B (m + 1)
  set lam := bareissFinal B mf m1f
  obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6⟩ := lovasz_fits10 hk8 B hdet hgs hm1 hmk hsr
  -- PC 87..98: select dprevAddr (T4 if m = 1 else M[m-2, m-2]) into x12
  set dprevAddr := if m = 1 then tSlot sb 4 else mSlot sb (m - 2) (m - 2)
  have hdprev_valid : ValidSlot regions dprevAddr := by
    dsimp only [dprevAddr]; split
    · exact valid_tSlot env (by decide)
    · exact valid_mSlot env (by omega) (by omega)
  have hdprev_disj_t0 : SlotDisj (tSlot sb 0) dprevAddr := by
    dsimp only [dprevAddr]; split
    · exact tSlot_disj_tSlot (by decide)
    · exact tSlot_disj_mSlot (by decide)
  have hdprev_val : readBigS s dprevAddr = dprev := by
    dsimp only [dprevAddr, dprev]; split
    · rename_i hm1'; subst hm1'; rw [ht4, gramDet_zero]
    · rename_i hm1'
      have h1 := hM ⟨m - 2, by omega⟩ ⟨m - 2, by omega⟩ le_rfl
      rw [bareissFinal_diag B ⟨m - 2, by omega⟩] at h1
      simpa [show m - 2 + 1 = m - 1 by omega] using h1
  have hsel : ∃ s1 : State,
      RunsLe regions s s1 11 ∧
      s1.pc = pcAddr 98 ∧
      RegsEqOutside [.x5, .x6, .x12] s s1 ∧
      MemEq s s1 ∧
      s1.getReg .x12 = BitVec.ofNat 64 dprevAddr := by
    have ha := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_87
    set u1 := (s.setReg .x5 (s.getReg .x0 + signExtend12 1)).setPC (pcAddr 88)
    have hu1_x5 : u1.getReg .x5 = BitVec.ofNat 64 1 := by
      simp only [u1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
    have hu1_s4 : u1.getReg .x20 = BitVec.ofNat 64 m := by
      simp only [u1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4]
    have hu1_s0 : u1.getReg .x8 = BitVec.ofNat 64 sb := by
      simp only [u1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs0]
    by_cases hm_eq : m = 1
    · have hbeq : u1.getReg .x20 = u1.getReg .x5 := by rw [hu1_s4, hu1_x5, hm_eq]
      have hb := step_BEQ_taken (regions := regions) (s := u1) (target := 97) (by decide) (by decide) rfl decode_88 (by decide) hbeq
      set u2 := u1.setPC (pcAddr 97)
      have hc := step_ADDI (regions := regions) (s := u2) (by decide) rfl decode_97
      set u3 := (u2.setReg .x12 (u2.getReg .x8 + signExtend12 320)).setPC (pcAddr 98)
      refine ⟨u3, ((ha.trans hb).trans hc).weaken (by omega), rfl, ?_,
        fun _ => by simp only [u3, u2, u1, getMem_setPC, getMem_setReg], ?_⟩
      · intro r hr
        have h5' : r ≠ .x5 := fun h => hr (by subst h; decide)
        have h12' : r ≠ .x12 := fun h => hr (by subst h; decide)
        simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ne _ _ h12', getReg_setReg_ne _ _ h5']
      · simp only [u3, u2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hu1_s0, dprevAddr, hm_eq, ite_true]
        unfold tSlot; exact addr_add_imm (base := sb) (off := 320) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)
    · have hbne : u1.getReg .x20 ≠ u1.getReg .x5 := by
        rw [hu1_s4, hu1_x5]; intro hc
        have := congrArg BitVec.toNat hc
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide)] at this
        exact hm_eq this
      have hb := step_BEQ_notTaken (regions := regions) (s := u1) (by decide) rfl decode_88 hbne
      set u2 := u1.setPC (pcAddr 89)
      have hc := step_ADDI (regions := regions) (s := u2) (by decide) rfl decode_89
      set u3 := (u2.setReg .x6 (u2.getReg .x20 + signExtend12 (-2))).setPC (pcAddr 90)
      have hu3_x6 : u3.getReg .x6 = BitVec.ofNat 64 (m - 2) := by
        simp only [u3, u2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hu1_s4]
        apply BitVec.eq_of_toNat_eq
        have hm2 : (signExtend12 (-2 : BitVec 12)).toNat = 2 ^ 64 - 2 := by decide
        rw [BitVec.toNat_add, hm2, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show m - 2 < 2 ^ 64 by omega)]
        omega
      have hu3_s0 : u3.getReg .x8 = BitVec.ofNat 64 sb := by
        simp only [u3, u2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hu1_s0]
      obtain ⟨u9, hm_m2, hpc9, hreg9, hmem9, hu9_x12⟩ :=
        step_load_mSlot env (pc0 := 90) (i := m - 2) (j := m - 2) (by decide) (by omega) (by omega)
          (by decide) (by decide) (by decide) (by decide)
          rfl decode_90 decode_91 decode_92 decode_93 decode_94 decode_95 hu3_s0 hu3_x6 hu3_x6
      have hj' := step_JAL (regions := regions) (s := u9) (target := 98) (by decide) (by decide) hpc9 decode_96 (by decide)
      set u10 := (u9.setReg .x0 (pcAddr 97)).setPC (pcAddr 98)
      have hu10_eq : u10 = u9.setPC (pcAddr 98) := rfl
      have hruns' := (((ha.trans hb).trans hc).trans hm_m2).trans hj'
      have hreg_u3 : RegsEqOutside [.x5, .x6, .x12] s u3 := by
        intro r hr
        have h5' : r ≠ .x5 := fun h => hr (by subst h; decide)
        have h6' : r ≠ .x6 := fun h => hr (by subst h; decide)
        simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ne _ _ h6', getReg_setReg_ne _ _ h5']
      refine ⟨u10, hruns'.weaken (by decide), rfl, ?_,
        fun a => (show u10.getMem a = u9.getMem a from rfl).trans ((hmem9 a).trans (show u3.getMem a = s.getMem a from rfl)), ?_⟩
      · exact (hreg_u3.trans (hreg9.mono (by decide))).trans (by intro r _; simp only [hu10_eq, getReg_setPC])
      · simp only [hu10_eq, getReg_setPC, hu9_x12, dprevAddr, hm_eq, ite_false]; rfl
  obtain ⟨s1, hsel_run, hpc1, hreg1, hmem1, hs1_x12⟩ := hsel
  have hs1_s0 : s1.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg1 .x8 (by decide), hs0]
  have hs1_s4 : s1.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg1 .x20 (by decide), hs4]
  -- PC 98..105: T0 := M[m, m] * dprev
  have h2 := step_ADDI (regions := regions) (s := s1) (by decide) hpc1 decode_98
  set s2 := (s1.setReg .x10 (s1.getReg .x8 + signExtend12 0)).setPC (pcAddr 99)
  have hs2_s0 : s2.getReg .x8 = BitVec.ofNat 64 sb := by simp only [s2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs1_s0]
  have hs2_s4 : s2.getReg .x20 = BitVec.ofNat 64 m := by simp only [s2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs1_s4]
  have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs1_s0]
    unfold tSlot; simp only [mul_zero, Nat.add_zero]; exact addr_add_zero sb (by unfold SCRATCH_BYTES at hsb_lt; omega)
  have hs2_x12 : s2.getReg .x12 = BitVec.ofNat 64 dprevAddr := by simp only [s2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs1_x12]
  obtain ⟨s8, hm_mm, hpc8, hreg8, hmem8, hs8_x11⟩ :=
    step_load_mSlot env (pc0 := 99) (i := m) (j := m) (by decide) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide)
      rfl decode_99 decode_100 decode_101 decode_102 decode_103 decode_104 hs2_s0 hs2_s4 hs2_s4
  have h9 := step_JAL (regions := regions) (s := s8) (target := PC_bi_mul) (by decide) (by decide) hpc8 decode_105 (by decide)
  set s9 := (s8.setReg .x1 (pcAddr 106)).setPC (pcAddr PC_bi_mul)
  have hpre1 := (h2.trans hm_mm).trans h9
  have hreg_s12 : RegsEqOutside ClobLLL s1 s2 := by
    intro r hr; have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    simp only [s2, getReg_setPC, getReg_setReg_ne _ _ h10']
  have hreg_s89 : RegsEqOutside ClobLLL s8 s9 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide)
    simp only [s9, getReg_setPC, getReg_setReg_ne _ _ h1']
  have hreg_s19 : RegsEqOutside ClobLLL s1 s9 := (hreg_s12.trans (hreg8.mono (by decide))).trans hreg_s89
  have hmem_s19 : MemEq s1 s9 := fun a =>
    (show s9.getMem a = s8.getMem a from rfl).trans ((hmem8 a).trans (show s2.getMem a = s1.getMem a from rfl))
  have hs9_ra : s9.getReg .x1 = pcAddr 106 := by simp only [s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hs9_x10 : s9.getReg .x10 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg8 .x10 (by decide), hs2_x10]
  have hs9_x11 : s9.getReg .x11 = BitVec.ofNat 64 (mSlot sb m m) := by
    simp only [s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs8_x11]; rfl
  have hs9_x12 : s9.getReg .x12 = BitVec.ofNat 64 dprevAddr := by
    simp only [s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg8 .x12 (by decide), hs2_x12]
  obtain ⟨s10, hmul1, hpc10, hreg10, hmem10, ht0_10_u⟩ :=
    bi_mul_spec env (valid_tSlot env (by decide)) (valid_mSlot env (by omega) (by omega)) hdprev_valid
      (tSlot_disj_mSlot (by decide)) hdprev_disj_t0 (by decide) rfl hs9_ra hs9_x10 hs9_x11 hs9_x12
  have ht0_10_s : readBigS s10 (tSlot sb 0) = dnext * dprev := by
    have ha : readBigS s9 (mSlot sb m m) = dnext := by
      rw [readBigS_eq_of_limbs fun _ _ => (hmem_s19 _).trans (hmem1 _), hM mf mf le_rfl, bareissFinal_diag]
    have hb : readBigS s9 dprevAddr = dprev :=
      (readBigS_eq_of_limbs fun _ _ => (hmem_s19 _).trans (hmem1 _)).trans hdprev_val
    rw [bi_mul_signed ht0_10_u (by rw [ha, hb]; exact hf1), ha, hb]
  -- PC 106..115: x21 := m - 1; T1 := M[m, m-1] * M[m, m-1]
  have hs10_s0 : s10.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg10 .x8 (by decide), hreg_s19 .x8 (by decide), hs1_s0]
  have hs10_s4 : s10.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg10 .x20 (by decide), hreg_s19 .x20 (by decide), hs1_s4]
  have h10 := step_ADDI (regions := regions) (s := s10) (by decide) hpc10 decode_106
  set s11 := (s10.setReg .x21 (s10.getReg .x20 + signExtend12 (-1))).setPC (pcAddr 107)
  have hs11_x21 : s11.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs10_s4]
    exact bv_sub_one hm1 (by omega)
  have h11 := step_ADDI (regions := regions) (s := s11) (by decide) rfl decode_107
  set s12 := (s11.setReg .x10 (s11.getReg .x8 + signExtend12 80)).setPC (pcAddr 108)
  have hs12_s0 : s12.getReg .x8 = BitVec.ofNat 64 sb := by simp only [s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_s0]
  have hs12_s4 : s12.getReg .x20 = BitVec.ofNat 64 m := by simp only [s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_s4]
  have hs12_x21 : s12.getReg .x21 = BitVec.ofNat 64 (m - 1) := by simp only [s12, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs11_x21]
  have hs12_x10 : s12.getReg .x10 = BitVec.ofNat 64 (tSlot sb 1) := by
    simp only [s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs10_s0]
    unfold tSlot; exact addr_add_imm (base := sb) (off := 80) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)
  obtain ⟨s18, hm_mm1, hpc18, hreg18, hmem18, hs18_x11⟩ :=
    step_load_mSlot env (pc0 := 108) (i := m) (j := m - 1) (by decide) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide)
      rfl decode_108 decode_109 decode_110 decode_111 decode_112 decode_113 hs12_s0 hs12_s4 hs12_x21
  have h18 := step_ADDI (regions := regions) (s := s18) (by decide) hpc18 decode_114
  set s19 := (s18.setReg .x12 (s18.getReg .x11 + signExtend12 0)).setPC (pcAddr 115)
  have h19 := step_JAL (regions := regions) (s := s19) (target := PC_bi_mul) (by decide) (by decide) rfl decode_115 (by decide)
  set s20 := (s19.setReg .x1 (pcAddr 116)).setPC (pcAddr PC_bi_mul)
  have hpre2 := (((h10.trans h11).trans hm_mm1).trans h18).trans h19
  have hreg_s1012 : RegsEqOutside ClobLLL s10 s12 := by
    intro r hr; have h10' : r ≠ .x10 := fun h => hr (by subst h; decide); have h21' : r ≠ .x21 := fun h => hr (by subst h; decide)
    simp only [s12, s11, getReg_setPC, getReg_setReg_ne _ _ h10', getReg_setReg_ne _ _ h21']
  have hreg_s1820 : RegsEqOutside ClobLLL s18 s20 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide); have h12' : r ≠ .x12 := fun h => hr (by subst h; decide)
    simp only [s20, s19, getReg_setPC, getReg_setReg_ne _ _ h1', getReg_setReg_ne _ _ h12']
  have hreg_s1020 : RegsEqOutside ClobLLL s10 s20 := (hreg_s1012.trans (hreg18.mono (by decide))).trans hreg_s1820
  have hmem_s1020 : MemEq s10 s20 := fun a =>
    (show s20.getMem a = s18.getMem a from rfl).trans ((hmem18 a).trans (show s12.getMem a = s10.getMem a from rfl))
  have hs20_ra : s20.getReg .x1 = pcAddr 116 := by simp only [s20, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hs20_x10 : s20.getReg .x10 = BitVec.ofNat 64 (tSlot sb 1) := by
    simp only [s20, s19, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg18 .x10 (by decide), hs12_x10]
  have hs20_x11 : s20.getReg .x11 = BitVec.ofNat 64 (mSlot sb m (m - 1)) := by
    simp only [s20, s19, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs18_x11]; rfl
  have hs20_x12 : s20.getReg .x12 = BitVec.ofNat 64 (mSlot sb m (m - 1)) := by
    simp only [s20, s19, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs18_x11]
    exact addr_add_zero (mSlot sb m (m - 1)) (by unfold mSlot SCRATCH_BYTES at *; omega)
  obtain ⟨s21, hmul2, hpc21, hreg21, hmem21, ht1_21_u⟩ :=
    bi_mul_spec env (valid_tSlot env (by decide)) (valid_mSlot env (by omega) (by omega))
      (valid_mSlot env (by omega) (by omega))
      (tSlot_disj_mSlot (by decide)) (tSlot_disj_mSlot (by decide)) (by decide)
      rfl hs20_ra hs20_x10 hs20_x11 hs20_x12
  have ht1_21_s : readBigS s21 (tSlot sb 1) = lam * lam := by
    have ha : readBigS s20 (mSlot sb m (m - 1)) = lam := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s1020 _,
          readBigS_frame (by unfold mSlot SCRATCH_BYTES at *; omega) (tSlot_disj_mSlot (by decide)).symm hmem10,
          readBigS_eq_of_limbs fun _ _ => (hmem_s19 _).trans (hmem1 _), hM mf m1f (by dsimp [mf, m1f]; omega)]
    rw [bi_mul_signed ht1_21_u (by rw [ha]; exact hf2), ha]
  -- PC 116..119: T0 := T0 + T1
  have hs21_s0 : s21.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg21 .x8 (by decide), hreg_s1020 .x8 (by decide), hs10_s0]
  have hs21_x21 : s21.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg21 .x21 (by decide)]; simp only [s20, s19, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg18 .x21 (by decide), hs12_x21]
  have h20 := step_ADDI (regions := regions) (s := s21) (by decide) hpc21 decode_116
  set s22 := (s21.setReg .x10 (s21.getReg .x8 + signExtend12 0)).setPC (pcAddr 117)
  have h21 := step_ADDI (regions := regions) (s := s22) (by decide) rfl decode_117
  set s23 := (s22.setReg .x11 (s22.getReg .x10 + signExtend12 0)).setPC (pcAddr 118)
  have h22 := step_ADDI (regions := regions) (s := s23) (by decide) rfl decode_118
  set s24 := (s23.setReg .x12 (s23.getReg .x8 + signExtend12 80)).setPC (pcAddr 119)
  have h23 := step_JAL (regions := regions) (s := s24) (target := PC_bi_add) (by decide) (by decide) rfl decode_119 (by decide)
  set s25 := (s24.setReg .x1 (pcAddr 120)).setPC (pcAddr PC_bi_add)
  have hpre3 := ((h20.trans h21).trans h22).trans h23
  have hreg_s2125 : RegsEqOutside ClobLLL s21 s25 := by
    intro r hr
    have h1' : r ≠ .x1 := fun h => hr (by subst h; decide)
    have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11' : r ≠ .x11 := fun h => hr (by subst h; decide)
    have h12' : r ≠ .x12 := fun h => hr (by subst h; decide)
    simp only [s25, s24, s23, s22, getReg_setPC, getReg_setReg_ne _ _ h1',
      getReg_setReg_ne _ _ h12', getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h10']
  have hmem_s2125 : MemEq s21 s25 := fun _ => by simp only [s25, s24, s23, s22, getMem_setPC, getMem_setReg]
  have hs22_x10 : s22.getReg .x10 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s22, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs21_s0]
    unfold tSlot; simp only [mul_zero, Nat.add_zero]; exact addr_add_zero sb (by unfold SCRATCH_BYTES at hsb_lt; omega)
  have hs25_ra : s25.getReg .x1 = pcAddr 120 := by simp only [s25, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hs25_x10 : s25.getReg .x10 = BitVec.ofNat 64 (tSlot sb 0) := by simp only [s25, s24, s23, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs22_x10]
  have hs25_x11 : s25.getReg .x11 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s25, s24, s23, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs22_x10]
    exact addr_add_zero (tSlot sb 0) (by unfold tSlot SCRATCH_BYTES at *; omega)
  have hs25_x12 : s25.getReg .x12 = BitVec.ofNat 64 (tSlot sb 1) := by
    simp only [s25, s24, s23, s22, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs21_s0]
    unfold tSlot; exact addr_add_imm (base := sb) (off := 80) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)
  obtain ⟨s26, hadd, hpc26, hreg26, hmem26, ht0_26_u⟩ :=
    bi_add_spec env (valid_tSlot env (by decide)) (valid_tSlot env (by decide)) (valid_tSlot env (by decide))
      (SlotAliasOrDisj.refl _) (SlotAliasOrDisj.ofDisj (tSlot_disj_tSlot (by decide))) (by decide)
      rfl hs25_ra hs25_x10 hs25_x11 hs25_x12
  have ht0_26_s : readBigS s26 (tSlot sb 0) = dnext * dprev + lam * lam := by
    have ha : readBigS s25 (tSlot sb 0) = dnext * dprev := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s2125 _,
          readBigS_frame (by unfold tSlot SCRATCH_BYTES at *; omega) (tSlot_disj_tSlot (by decide)) hmem21,
          readBigS_eq_of_limbs fun _ _ => hmem_s1020 _, ht0_10_s]
    have hb : readBigS s25 (tSlot sb 1) = lam * lam := (readBigS_eq_of_limbs fun _ _ => hmem_s2125 _).trans ht1_21_s
    rw [bi_add_signed ht0_26_u (by rw [ha, hb]; exact hf3), ha, hb]
  -- PC 120..122: T1 := 4; PC 123..126: T2 := T0 * T1
  have hs26_s0 : s26.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg26 .x8 (by decide), hreg_s2125 .x8 (by decide), hs21_s0]
  have hs26_x21 : s26.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg26 .x21 (by decide)]; simp only [s25, s24, s23, s22, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs21_x21]
  have h24 := step_ADDI (regions := regions) (s := s26) (by decide) hpc26 decode_120
  set s27 := (s26.setReg .x10 (s26.getReg .x8 + signExtend12 80)).setPC (pcAddr 121)
  have h25 := step_ADDI (regions := regions) (s := s27) (by decide) rfl decode_121
  set s28 := (s27.setReg .x11 (s27.getReg .x0 + signExtend12 4)).setPC (pcAddr 122)
  have h26 := step_JAL (regions := regions) (s := s28) (target := PC_bi_from_s64) (by decide) (by decide) rfl decode_122 (by decide)
  set s29 := (s28.setReg .x1 (pcAddr 123)).setPC (pcAddr PC_bi_from_s64)
  have hpre4 := (h24.trans h25).trans h26
  have hreg_s2629 : RegsEqOutside ClobLLL s26 s29 := by
    intro r hr
    have h1' : r ≠ .x1 := fun h => hr (by subst h; decide)
    have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11' : r ≠ .x11 := fun h => hr (by subst h; decide)
    simp only [s29, s28, s27, getReg_setPC, getReg_setReg_ne _ _ h1', getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h10']
  have hmem_s2629 : MemEq s26 s29 := fun _ => by simp only [s29, s28, s27, getMem_setPC, getMem_setReg]
  obtain ⟨s30, hfrom1, hpc30, hreg30, hmem30, ht1_30_s⟩ :=
    bi_from_s64_spec env (valid_tSlot env (idx := 1) (by decide)) (retIdx := 123) (by decide) rfl
      (by simp only [s29, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s29, s28, s27, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs26_s0]
          unfold tSlot; exact addr_add_imm (base := sb) (off := 80) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide))
      (show s29.getReg .x11 = BitVec.ofNat 64 4 by
        simp only [s29, s28, s27, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
  have ht1_30_eq : readBigS s30 (tSlot sb 1) = 4 := by rw [ht1_30_s]; decide
  have hs30_s0 : s30.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg30 .x8 (by decide), hreg_s2629 .x8 (by decide), hs26_s0]
  have hs30_x21 : s30.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg30 .x21 (by decide)]; simp only [s29, s28, s27, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs26_x21]
  have h27 := step_ADDI (regions := regions) (s := s30) (by decide) hpc30 decode_123
  set s31 := (s30.setReg .x10 (s30.getReg .x8 + signExtend12 160)).setPC (pcAddr 124)
  have h28 := step_ADDI (regions := regions) (s := s31) (by decide) rfl decode_124
  set s32 := (s31.setReg .x11 (s31.getReg .x8 + signExtend12 0)).setPC (pcAddr 125)
  have h29 := step_ADDI (regions := regions) (s := s32) (by decide) rfl decode_125
  set s33 := (s32.setReg .x12 (s32.getReg .x8 + signExtend12 80)).setPC (pcAddr 126)
  have h30 := step_JAL (regions := regions) (s := s33) (target := PC_bi_mul) (by decide) (by decide) rfl decode_126 (by decide)
  set s34 := (s33.setReg .x1 (pcAddr 127)).setPC (pcAddr PC_bi_mul)
  have hpre5 := ((h27.trans h28).trans h29).trans h30
  have hreg_s3034 : RegsEqOutside ClobLLL s30 s34 := by
    intro r hr
    have h1' : r ≠ .x1 := fun h => hr (by subst h; decide)
    have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11' : r ≠ .x11 := fun h => hr (by subst h; decide)
    have h12' : r ≠ .x12 := fun h => hr (by subst h; decide)
    simp only [s34, s33, s32, s31, getReg_setPC, getReg_setReg_ne _ _ h1',
      getReg_setReg_ne _ _ h12', getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h10']
  have hmem_s3034 : MemEq s30 s34 := fun _ => by simp only [s34, s33, s32, s31, getMem_setPC, getMem_setReg]
  obtain ⟨s35, hmul3, hpc35, hreg35, hmem35, ht2_35_u⟩ :=
    bi_mul_spec env (s := s34) (valid_tSlot env (idx := 2) (by decide)) (valid_tSlot env (idx := 0) (by decide))
      (valid_tSlot env (idx := 1) (by decide))
      (tSlot_disj_tSlot (i1 := 2) (i2 := 0) (by decide)) (tSlot_disj_tSlot (i1 := 2) (i2 := 1) (by decide))
      (retIdx := 127) (by decide) rfl
      (by simp only [s34, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s34, s33, s32, s31, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs30_s0]
          unfold tSlot; exact addr_add_imm (base := sb) (off := 160) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide))
      (by simp only [s34, s33, s32, s31, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs30_s0]
          unfold tSlot; simp only [mul_zero, Nat.add_zero]; exact addr_add_zero sb (by unfold SCRATCH_BYTES at hsb_lt; omega))
      (by simp only [s34, s33, s32, s31, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs30_s0]
          unfold tSlot; exact addr_add_imm (base := sb) (off := 80) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide))
  have ht2_35_s : readBigS s35 (tSlot sb 2) = 4 * (dnext * dprev + lam * lam) := by
    have ha : readBigS s34 (tSlot sb 0) = dnext * dprev + lam * lam := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s3034 _,
          readBigS_frame (by unfold tSlot SCRATCH_BYTES at *; omega) (tSlot_disj_tSlot (by decide)) hmem30,
          readBigS_eq_of_limbs fun _ _ => hmem_s2629 _, ht0_26_s]
    have hb : readBigS s34 (tSlot sb 1) = 4 := (readBigS_eq_of_limbs fun _ _ => hmem_s3034 _).trans ht1_30_eq
    rw [bi_mul_signed ht2_35_u (by rw [ha, hb, mul_comm]; exact hf4), ha, hb, mul_comm]
  -- PC 127..135: T0 := M[m-1, m-1] * M[m-1, m-1]
  have hs35_s0 : s35.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg35 .x8 (by decide), hreg_s3034 .x8 (by decide), hs30_s0]
  have hs35_x21 : s35.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg35 .x21 (by decide)]; simp only [s34, s33, s32, s31, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs30_x21]
  have hmem_s35 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1, tSlot sb 2, tSlot sb 3] s s35 := by
    have hm1 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1, tSlot sb 2, tSlot sb 3] s s10 :=
      (MemEqOutsideSlots.ofMemEq fun a => (hmem_s19 a).trans (hmem1 a)).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem10)
    have hm2 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1, tSlot sb 2, tSlot sb 3] s10 s21 :=
      (MemEqOutsideSlots.ofMemEq hmem_s1020).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem21)
    have hm3 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1, tSlot sb 2, tSlot sb 3] s21 s26 :=
      (MemEqOutsideSlots.ofMemEq hmem_s2125).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem26)
    have hm4 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1, tSlot sb 2, tSlot sb 3] s26 s30 :=
      (MemEqOutsideSlots.ofMemEq hmem_s2629).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem30)
    have hm5 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1, tSlot sb 2, tSlot sb 3] s30 s35 :=
      (MemEqOutsideSlots.ofMemEq hmem_s3034).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem35)
    exact (((hm1.trans hm2).trans hm3).trans hm4).trans hm5
  have h31 := step_ADDI (regions := regions) (s := s35) (by decide) hpc35 decode_127
  set s36 := (s35.setReg .x10 (s35.getReg .x8 + signExtend12 0)).setPC (pcAddr 128)
  have hs36_s0 : s36.getReg .x8 = BitVec.ofNat 64 sb := by simp only [s36, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs35_s0]
  have hs36_x21 : s36.getReg .x21 = BitVec.ofNat 64 (m - 1) := by simp only [s36, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs35_x21]
  have hs36_x10 : s36.getReg .x10 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s36, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs35_s0]
    unfold tSlot; simp only [mul_zero, Nat.add_zero]; exact addr_add_zero sb (by unfold SCRATCH_BYTES at hsb_lt; omega)
  obtain ⟨s42, hm_m1m1, hpc42, hreg42, hmem42, hs42_x11⟩ :=
    step_load_mSlot env (pc0 := 128) (i := m - 1) (j := m - 1) (by decide) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide)
      rfl decode_128 decode_129 decode_130 decode_131 decode_132 decode_133 hs36_s0 hs36_x21 hs36_x21
  have h38 := step_ADDI (regions := regions) (s := s42) (by decide) hpc42 decode_134
  set s43 := (s42.setReg .x12 (s42.getReg .x11 + signExtend12 0)).setPC (pcAddr 135)
  have h39 := step_JAL (regions := regions) (s := s43) (target := PC_bi_mul) (by decide) (by decide) rfl decode_135 (by decide)
  set s44 := (s43.setReg .x1 (pcAddr 136)).setPC (pcAddr PC_bi_mul)
  have hpre6 := ((h31.trans hm_m1m1).trans h38).trans h39
  have hreg_s3536 : RegsEqOutside ClobLLL s35 s36 := by
    intro r hr; have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    simp only [s36, getReg_setPC, getReg_setReg_ne _ _ h10']
  have hreg_s4244 : RegsEqOutside ClobLLL s42 s44 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide); have h12' : r ≠ .x12 := fun h => hr (by subst h; decide)
    simp only [s44, s43, getReg_setPC, getReg_setReg_ne _ _ h1', getReg_setReg_ne _ _ h12']
  have hreg_s3544 : RegsEqOutside ClobLLL s35 s44 := (hreg_s3536.trans (hreg42.mono (by decide))).trans hreg_s4244
  have hmem_s3544 : MemEq s35 s44 := fun a =>
    (show s44.getMem a = s42.getMem a from rfl).trans ((hmem42 a).trans (show s36.getMem a = s35.getMem a from rfl))
  obtain ⟨s45, hmul4, hpc45, hreg45, hmem45, ht0_45_u⟩ :=
    bi_mul_spec env (s := s44) (valid_tSlot env (idx := 0) (by decide))
      (valid_mSlot env (i := m - 1) (j := m - 1) (by omega) (by omega))
      (valid_mSlot env (i := m - 1) (j := m - 1) (by omega) (by omega))
      (tSlot_disj_mSlot (by decide)) (tSlot_disj_mSlot (by decide)) (retIdx := 136) (by decide) rfl
      (by simp only [s44, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s44, s43, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg42 .x10 (by decide), hs36_x10])
      (by simp only [s44, s43, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs42_x11])
      (by simp only [s44, s43, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs42_x11]
          exact addr_add_zero (mSlot sb (m - 1) (m - 1)) (by unfold mSlot SCRATCH_BYTES at *; omega))
  have ht0_45_s : readBigS s45 (tSlot sb 0) = dm * dm := by
    have ha : readBigS s44 (mSlot sb (m - 1) (m - 1)) = dm := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s3544 _,
          readBigS_frame_slots (by unfold mSlot SCRATCH_BYTES at *; omega)
            (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> exact (tSlot_disj_mSlot (by decide)).symm)
            hmem_s35,
          hM m1f m1f le_rfl, bareissFinal_diag]
      dsimp only [dm, m1f]; exact congrArg (gramDet B) (by omega)
    rw [bi_mul_signed ht0_45_u (by rw [ha]; exact hf5), ha]
  -- PC 136..138: T1 := 3; PC 139..142: T3 := T0 * T1; PC 143..145: x10 := bi_slt(T2, T3)
  have hs45_s0 : s45.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg45 .x8 (by decide), hreg_s3544 .x8 (by decide), hs35_s0]
  have hs45_x21 : s45.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg45 .x21 (by decide)]; simp only [s44, s43, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg42 .x21 (by decide), hs36_x21]
  have h40 := step_ADDI (regions := regions) (s := s45) (by decide) hpc45 decode_136
  set s46 := (s45.setReg .x10 (s45.getReg .x8 + signExtend12 80)).setPC (pcAddr 137)
  have h41 := step_ADDI (regions := regions) (s := s46) (by decide) rfl decode_137
  set s47 := (s46.setReg .x11 (s46.getReg .x0 + signExtend12 3)).setPC (pcAddr 138)
  have h42 := step_JAL (regions := regions) (s := s47) (target := PC_bi_from_s64) (by decide) (by decide) rfl decode_138 (by decide)
  set s48 := (s47.setReg .x1 (pcAddr 139)).setPC (pcAddr PC_bi_from_s64)
  have hpre7 := (h40.trans h41).trans h42
  have hreg_s4548 : RegsEqOutside ClobLLL s45 s48 := by
    intro r hr
    have h1' : r ≠ .x1 := fun h => hr (by subst h; decide)
    have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11' : r ≠ .x11 := fun h => hr (by subst h; decide)
    simp only [s48, s47, s46, getReg_setPC, getReg_setReg_ne _ _ h1', getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h10']
  have hmem_s4548 : MemEq s45 s48 := fun _ => by simp only [s48, s47, s46, getMem_setPC, getMem_setReg]
  obtain ⟨s49, hfrom2, hpc49, hreg49, hmem49, ht1_49_s⟩ :=
    bi_from_s64_spec env (valid_tSlot env (idx := 1) (by decide)) (retIdx := 139) (by decide) rfl
      (by simp only [s48, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s48, s47, s46, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs45_s0]
          unfold tSlot; exact addr_add_imm (base := sb) (off := 80) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide))
      (show s48.getReg .x11 = BitVec.ofNat 64 3 by
        simp only [s48, s47, s46, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
  have ht1_49_eq : readBigS s49 (tSlot sb 1) = 3 := by rw [ht1_49_s]; decide
  have hs49_s0 : s49.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg49 .x8 (by decide), hreg_s4548 .x8 (by decide), hs45_s0]
  have hs49_x21 : s49.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg49 .x21 (by decide)]; simp only [s48, s47, s46, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs45_x21]
  have h43 := step_ADDI (regions := regions) (s := s49) (by decide) hpc49 decode_139
  set s50 := (s49.setReg .x10 (s49.getReg .x8 + signExtend12 240)).setPC (pcAddr 140)
  have h44 := step_ADDI (regions := regions) (s := s50) (by decide) rfl decode_140
  set s51 := (s50.setReg .x11 (s50.getReg .x8 + signExtend12 0)).setPC (pcAddr 141)
  have h45 := step_ADDI (regions := regions) (s := s51) (by decide) rfl decode_141
  set s52 := (s51.setReg .x12 (s51.getReg .x8 + signExtend12 80)).setPC (pcAddr 142)
  have h46 := step_JAL (regions := regions) (s := s52) (target := PC_bi_mul) (by decide) (by decide) rfl decode_142 (by decide)
  set s53 := (s52.setReg .x1 (pcAddr 143)).setPC (pcAddr PC_bi_mul)
  have hpre8 := ((h43.trans h44).trans h45).trans h46
  have hreg_s4953 : RegsEqOutside ClobLLL s49 s53 := by
    intro r hr
    have h1' : r ≠ .x1 := fun h => hr (by subst h; decide)
    have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11' : r ≠ .x11 := fun h => hr (by subst h; decide)
    have h12' : r ≠ .x12 := fun h => hr (by subst h; decide)
    simp only [s53, s52, s51, s50, getReg_setPC, getReg_setReg_ne _ _ h1',
      getReg_setReg_ne _ _ h12', getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h10']
  have hmem_s4953 : MemEq s49 s53 := fun _ => by simp only [s53, s52, s51, s50, getMem_setPC, getMem_setReg]
  obtain ⟨s54, hmul5, hpc54, hreg54, hmem54, ht3_54_u⟩ :=
    bi_mul_spec env (s := s53) (valid_tSlot env (idx := 3) (by decide)) (valid_tSlot env (idx := 0) (by decide))
      (valid_tSlot env (idx := 1) (by decide))
      (tSlot_disj_tSlot (i1 := 3) (i2 := 0) (by decide)) (tSlot_disj_tSlot (i1 := 3) (i2 := 1) (by decide))
      (retIdx := 143) (by decide) rfl
      (by simp only [s53, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s53, s52, s51, s50, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs49_s0]
          unfold tSlot; exact addr_add_imm (base := sb) (off := 240) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide))
      (by simp only [s53, s52, s51, s50, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs49_s0]
          unfold tSlot; simp only [mul_zero, Nat.add_zero]; exact addr_add_zero sb (by unfold SCRATCH_BYTES at hsb_lt; omega))
      (by simp only [s53, s52, s51, s50, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs49_s0]
          unfold tSlot; exact addr_add_imm (base := sb) (off := 80) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide))
  have ht3_54_s : readBigS s54 (tSlot sb 3) = 3 * (dm * dm) := by
    have ha : readBigS s53 (tSlot sb 0) = dm * dm := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s4953 _,
          readBigS_frame (by unfold tSlot SCRATCH_BYTES at *; omega) (tSlot_disj_tSlot (by decide)) hmem49,
          readBigS_eq_of_limbs fun _ _ => hmem_s4548 _, ht0_45_s]
    have hb : readBigS s53 (tSlot sb 1) = 3 := (readBigS_eq_of_limbs fun _ _ => hmem_s4953 _).trans ht1_49_eq
    rw [bi_mul_signed ht3_54_u (by rw [ha, hb, mul_comm]; exact hf6), ha, hb, mul_comm]
  have hs54_s0 : s54.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg54 .x8 (by decide), hreg_s4953 .x8 (by decide), hs49_s0]
  have hs54_x21 : s54.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg54 .x21 (by decide)]; simp only [s53, s52, s51, s50, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs49_x21]
  have h47 := step_ADDI (regions := regions) (s := s54) (by decide) hpc54 decode_143
  set s55 := (s54.setReg .x10 (s54.getReg .x8 + signExtend12 160)).setPC (pcAddr 144)
  have h48 := step_ADDI (regions := regions) (s := s55) (by decide) rfl decode_144
  set s56 := (s55.setReg .x11 (s55.getReg .x8 + signExtend12 240)).setPC (pcAddr 145)
  have h49 := step_JAL (regions := regions) (s := s56) (target := PC_bi_slt) (by decide) (by decide) rfl decode_145 (by decide)
  set s57 := (s56.setReg .x1 (pcAddr 146)).setPC (pcAddr PC_bi_slt)
  have hpre9 := (h47.trans h48).trans h49
  have hreg_s5457 : RegsEqOutside ClobLLL s54 s57 := by
    intro r hr
    have h1' : r ≠ .x1 := fun h => hr (by subst h; decide)
    have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11' : r ≠ .x11 := fun h => hr (by subst h; decide)
    simp only [s57, s56, s55, getReg_setPC, getReg_setReg_ne _ _ h1', getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h10']
  have hmem_s5457 : MemEq s54 s57 := fun _ => by simp only [s57, s56, s55, getMem_setPC, getMem_setReg]
  obtain ⟨t, hslt, hpc_t, hreg_t, hmem_t, hx10_t⟩ :=
    bi_slt_spec env (s := s57) (valid_tSlot env (idx := 2) (by decide)) (valid_tSlot env (idx := 3) (by decide)) (retIdx := 146) (by decide) rfl
      (by simp only [s57, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s57, s56, s55, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs54_s0]
          unfold tSlot; exact addr_add_imm (base := sb) (off := 160) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide))
      (by simp only [s57, s56, s55, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs54_s0]
          unfold tSlot; exact addr_add_imm (base := sb) (off := 240) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide))
  have ht2_57 : readBigS s57 (tSlot sb 2) = 4 * (dnext * dprev + lam * lam) := by
    rw [readBigS_eq_of_limbs fun _ _ => hmem_s5457 _,
        readBigS_frame (by unfold tSlot SCRATCH_BYTES at *; omega) (tSlot_disj_tSlot (i1 := 2) (i2 := 3) (by decide)) hmem54,
        readBigS_eq_of_limbs fun _ _ => hmem_s4953 _,
        readBigS_frame (by unfold tSlot SCRATCH_BYTES at *; omega) (tSlot_disj_tSlot (i1 := 2) (i2 := 1) (by decide)) hmem49,
        readBigS_eq_of_limbs fun _ _ => hmem_s4548 _,
        readBigS_frame (by unfold tSlot SCRATCH_BYTES at *; omega) (tSlot_disj_tSlot (i1 := 2) (i2 := 0) (by decide)) hmem45,
        readBigS_eq_of_limbs fun _ _ => hmem_s3544 _, ht2_35_s]
  have ht3_57 : readBigS s57 (tSlot sb 3) = 3 * (dm * dm) :=
    (readBigS_eq_of_limbs fun _ _ => hmem_s5457 _).trans ht3_54_s
  rw [ht2_57, ht3_57, ← sq lam, ← sq dm] at hx10_t
  have hreg_all : RegsEqOutside ClobLLL s t :=
    (((((((((((((((hreg1.mono (by decide)).trans hreg_s19).trans (hreg10.mono ClobMul_sub_LLL)).trans
      hreg_s1020).trans (hreg21.mono ClobMul_sub_LLL)).trans hreg_s2125).trans (hreg26.mono ClobLeaf_sub_LLL)).trans
      hreg_s2629).trans (hreg30.mono ClobLeaf_sub_LLL)).trans hreg_s3034).trans (hreg35.mono ClobMul_sub_LLL)).trans
      hreg_s3544).trans (hreg45.mono ClobMul_sub_LLL)).trans hreg_s4548).trans
      ((hreg49.mono ClobLeaf_sub_LLL).trans ((hreg_s4953.trans (hreg54.mono ClobMul_sub_LLL)).trans
        (hreg_s5457.trans (hreg_t.mono ClobLeaf_sub_LLL)))))
  have hmem_all : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1, tSlot sb 2, tSlot sb 3] s t := by
    have hm6 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1, tSlot sb 2, tSlot sb 3] s35 s45 :=
      (MemEqOutsideSlots.ofMemEq hmem_s3544).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem45)
    have hm7 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1, tSlot sb 2, tSlot sb 3] s45 s49 :=
      (MemEqOutsideSlots.ofMemEq hmem_s4548).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem49)
    have hm8 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1, tSlot sb 2, tSlot sb 3] s49 s54 :=
      (MemEqOutsideSlots.ofMemEq hmem_s4953).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem54)
    have hm9 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1, tSlot sb 2, tSlot sb 3] s54 t :=
      MemEqOutsideSlots.ofMemEq fun a => (hmem_t a).trans (hmem_s5457 a)
    exact (((hmem_s35.trans hm6).trans hm7).trans hm8).trans hm9
  have ht_x21 : t.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg_t .x21 (by decide)]; simp only [s57, s56, s55, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs54_x21]
  have hruns : RunsLe regions s t 13000 := ((((((((((((((((((hsel_run.trans hpre1).trans hmul1).trans hpre2).trans hmul2).trans
    hpre3).trans hadd).trans hpre4).trans hfrom1).trans hpre5).trans hmul3).trans hpre6).trans
    hmul4).trans hpre7).trans hfrom2).trans hpre8).trans hmul5).trans hpre9).trans hslt).weaken (by decide)
  exact ⟨t, hruns, hpc_t, hreg_all, hmem_all, ht_x21, hx10_t⟩

/-- One row swap in `swap_loop` (PC 148..161): swaps `B[r, m - 1]` and `B[r, m]`. -/
private lemma swap_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} {m r : Nat} (hm1 : 1 ≤ m) (hmk : m < k) (hr : r < k)
    {s : State}
    (hB_m1 : s.getMem (BitVec.ofNat 64 (bAddr k r (m - 1))) = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨m - 1, by omega⟩))
    (hB_m : s.getMem (BitVec.ofNat 64 (bAddr k r m)) = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨m, hmk⟩))
    (hpc : s.pc = pcAddr 148)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8))
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 m)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 (m - 1))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 r) :
    ∃ t : State,
      RunsLe regions s t 15 ∧
      t.pc = pcAddr 148 ∧
      RegsEqOutside [.x5, .x6, .x7, .x10, .x22, .x28] s t ∧
      MemEqOnScratch env s t ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 (bAddr k r (m - 1)) → a ≠ BitVec.ofNat 64 (bAddr k r m) →
        t.getMem a = s.getMem a) ∧
      t.getMem (BitVec.ofNat 64 (bAddr k r (m - 1))) = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨m, hmk⟩) ∧
      t.getMem (BitVec.ofNat 64 (bAddr k r m)) = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨m - 1, by omega⟩) ∧
      t.getReg .x22 = BitVec.ofNat 64 (r + 1) := by
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb := env.scratch_base_eq
  have hk2 : k * k ≤ 64 := Nat.mul_le_mul hk8 hk8
  have hidx1 : r * k + (m - 1) < k * k := by
    have h1' : (r + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    have h2' : r * k + k = (r + 1) * k := by rw [Nat.succ_mul]
    omega
  have hidx2 : r * k + m < k * k := by
    have h1' : (r + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    have h2' : r * k + k = (r + 1) * k := by rw [Nat.succ_mul]
    omega
  have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_148
    (by rw [hs6, hs1]; exact bge_lt_false (by omega) (by omega) hr)
  set s1 := s.setPC (pcAddr 149)
  have h1 := step_MUL (regions := regions) (s := s1) (by decide) rfl decode_149
  set s2 := (s1.setReg .x5 (s1.getReg .x22 * s1.getReg .x9)).setPC (pcAddr 150)
  have h2 := step_SLLI (regions := regions) (s := s2) (by decide) rfl decode_150
  set s3 := (s2.setReg .x5 (s2.getReg .x5 <<< (3 : Nat))).setPC (pcAddr 151)
  have h3 := step_ADD (regions := regions) (s := s3) (by decide) rfl decode_151
  set s4 := (s3.setReg .x5 (s3.getReg .x18 + s3.getReg .x5)).setPC (pcAddr 152)
  have h4 := step_SLLI (regions := regions) (s := s4) (by decide) rfl decode_152
  set s5 := (s4.setReg .x6 (s4.getReg .x21 <<< (3 : Nat))).setPC (pcAddr 153)
  have h5 := step_ADD (regions := regions) (s := s5) (by decide) rfl decode_153
  set s6 := (s5.setReg .x6 (s5.getReg .x5 + s5.getReg .x6)).setPC (pcAddr 154)
  have h6 := step_SLLI (regions := regions) (s := s6) (by decide) rfl decode_154
  set s7 := (s6.setReg .x7 (s6.getReg .x20 <<< (3 : Nat))).setPC (pcAddr 155)
  have h7 := step_ADD (regions := regions) (s := s7) (by decide) rfl decode_155
  set s8 := (s7.setReg .x7 (s7.getReg .x5 + s7.getReg .x7)).setPC (pcAddr 156)
  have hs8_x6 : s8.getReg .x6 = BitVec.ofNat 64 (bAddr k r (m - 1)) := by
    simp only [s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true,
      hs1, hs2, hs5, hs6]
    exact bAddr_calc hk8 hr (by omega)
  have hs8_x7 : s8.getReg .x7 = BitVec.ofNat 64 (bAddr k r m) := by
    simp only [s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true,
      hs1, hs2, hs4, hs6]
    exact bAddr_calc hk8 hr hmk
  have hacc1r := env.b_access hr (by omega : m - 1 < k) false
  have hacc1w := env.b_access hr (by omega : m - 1 < k) true
  have hacc2r := env.b_access hr hmk false
  have hacc2w := env.b_access hr hmk true
  have haddr1 : s8.getReg .x6 + signExtend12 0 = BitVec.ofNat 64 (bAddr k r (m - 1)) := by
    rw [hs8_x6]; exact addr_add_zero _ (by unfold bAddr DIMENSION_INPUT_BASE; omega)
  have h8 := step_LD (regions := regions) (s := s8) (by decide) rfl decode_156
    (by rw [haddr1]; exact hacc1r.2.1) (by rw [haddr1]; exact hacc1r.2.2.1) (by rw [haddr1]; exact hacc1r.2.2.2)
  set s9 := (s8.setReg .x28 (s8.getMem (s8.getReg .x6 + signExtend12 0))).setPC (pcAddr 157)
  have haddr2 : s9.getReg .x7 + signExtend12 0 = BitVec.ofNat 64 (bAddr k r m) := by
    simp only [s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs8_x7]
    exact addr_add_zero _ (by unfold bAddr DIMENSION_INPUT_BASE; omega)
  have h9 := step_LD (regions := regions) (s := s9) (by decide) rfl decode_157
    (by rw [haddr2]; exact hacc2r.2.1) (by rw [haddr2]; exact hacc2r.2.2.1) (by rw [haddr2]; exact hacc2r.2.2.2)
  set s10 := (s9.setReg .x10 (s9.getMem (s9.getReg .x7 + signExtend12 0))).setPC (pcAddr 158)
  have haddr1_10 : s10.getReg .x6 + signExtend12 0 = BitVec.ofNat 64 (bAddr k r (m - 1)) := by
    simp only [s10, s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs8_x6]
    exact addr_add_zero _ (by unfold bAddr DIMENSION_INPUT_BASE; omega)
  have h10 := step_SD (regions := regions) (s := s10) (by decide) rfl decode_158
    (by rw [haddr1_10]; exact hacc1w.2.1) (by rw [haddr1_10]; exact hacc1w.2.2.1) (by rw [haddr1_10]; exact hacc1w.2.2.2)
  set s11 := (s10.setMem (s10.getReg .x6 + signExtend12 0) (s10.getReg .x10)).setPC (pcAddr 159)
  have haddr2_11 : s11.getReg .x7 + signExtend12 0 = BitVec.ofNat 64 (bAddr k r m) := by
    simp only [s11, s10, s9, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hs8_x7]
    exact addr_add_zero _ (by unfold bAddr DIMENSION_INPUT_BASE; omega)
  have h11 := step_SD (regions := regions) (s := s11) (by decide) rfl decode_159
    (by rw [haddr2_11]; exact hacc2w.2.1) (by rw [haddr2_11]; exact hacc2w.2.2.1) (by rw [haddr2_11]; exact hacc2w.2.2.2)
  set s12 := (s11.setMem (s11.getReg .x7 + signExtend12 0) (s11.getReg .x28)).setPC (pcAddr 160)
  have h12 := step_ADDI (regions := regions) (s := s12) (by decide) rfl decode_160
  set s13 := (s12.setReg .x22 (s12.getReg .x22 + signExtend12 1)).setPC (pcAddr 161)
  have h13 := step_JAL (regions := regions) (s := s13) (target := 148) (by decide) (by decide) rfl decode_161 (by decide)
  set t := (s13.setReg .x0 (pcAddr 162)).setPC (pcAddr 148)
  have ht_eq : t = s13.setPC (pcAddr 148) := rfl
  have hne12 : BitVec.ofNat 64 (bAddr k r (m - 1)) ≠ BitVec.ofNat 64 (bAddr k r m) := by
    apply word_ne_of_toNat_ne; unfold bAddr; rw [hacc1w.1, hacc2w.1]; omega
  have hreg : RegsEqOutside [.x5, .x6, .x7, .x10, .x22, .x28] s t := by
    intro reg hreg
    have h5' : reg ≠ .x5 := fun h => hreg (by subst h; decide)
    have h6' : reg ≠ .x6 := fun h => hreg (by subst h; decide)
    have h7' : reg ≠ .x7 := fun h => hreg (by subst h; decide)
    have h10' : reg ≠ .x10 := fun h => hreg (by subst h; decide)
    have h22' : reg ≠ .x22 := fun h => hreg (by subst h; decide)
    have h28' : reg ≠ .x28 := fun h => hreg (by subst h; decide)
    simp only [ht_eq, getReg_setPC, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
      getReg_setMem, getReg_setReg_ne _ _ h22', getReg_setReg_ne _ _ h10', getReg_setReg_ne _ _ h28',
      getReg_setReg_ne _ _ h7', getReg_setReg_ne _ _ h6', getReg_setReg_ne _ _ h5']
  have hmem_ne : ∀ a : Word, a ≠ BitVec.ofNat 64 (bAddr k r (m - 1)) → a ≠ BitVec.ofNat 64 (bAddr k r m) →
      t.getMem a = s.getMem a := by
    intro a h1' h2'
    simp only [ht_eq, getMem_setPC, s13, s12, getMem_setReg, haddr2_11]
    rw [getMem_setMem_ne _ _ h2']
    simp only [s11, getMem_setPC, haddr1_10]
    rw [getMem_setMem_ne _ _ h1']
    simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
  have hmem_scr : MemEqOnScratch env s t := by
    intro a ha
    apply hmem_ne
    · intro heq; have hnat : a.toNat = bAddr k r (m - 1) := by rw [heq]; exact hacc1w.1
      unfold bAddr at hnat; omega
    · intro heq; have hnat : a.toNat = bAddr k r m := by rw [heq]; exact hacc2w.1
      unfold bAddr at hnat; omega
  have hval1 : t.getMem (BitVec.ofNat 64 (bAddr k r (m - 1))) = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨m, hmk⟩) := by
    simp only [ht_eq, getMem_setPC, s13, s12, getMem_setReg, haddr2_11]
    rw [getMem_setMem_ne _ _ hne12]
    simp only [s11, getMem_setPC, haddr1_10, getMem_setMem_eq, ite_true]
    simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, haddr2]
    simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
    exact hB_m
  have hval2 : t.getMem (BitVec.ofNat 64 (bAddr k r m)) = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨m - 1, by omega⟩) := by
    simp only [ht_eq, getMem_setPC, s13, s12, getMem_setReg, haddr2_11, getMem_setMem_eq, ite_true]
    simp only [s11, s10, s9, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, haddr1]
    simp only [s8, s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
    exact hB_m1
  have ht_x22 : t.getReg .x22 = BitVec.ofNat 64 (r + 1) := by
    simp only [ht_eq, getReg_setPC, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
      getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs6]
    exact bv_add_one (by omega)
  have hruns := ((((((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).trans h11).trans h12).trans h13
  exact ⟨t, hruns.weaken (by omega), rfl, hreg, hmem_scr, hmem_ne, hval1, hval2, ht_x22⟩

/-- Full `swap_loop` (PC 148..162): swaps columns `m - 1` and `m` of `B` in memory. -/
private lemma swap_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} {m : Nat} (hm1 : 1 ≤ m) (hmk : m < k) :
    ∀ (rem : Nat), rem ≤ k → ∀ (s : State),
      (∀ (r c : Fin k), s.getMem (BitVec.ofNat 64 (bAddr k r.val c.val)) =
        BitVec.ofInt 64 (if r.val < k - rem then swapCols B ⟨m - 1, by omega⟩ ⟨m, hmk⟩ r c else B r c)) →
      s.pc = pcAddr 148 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) →
      s.getReg .x20 = BitVec.ofNat 64 m →
      s.getReg .x21 = BitVec.ofNat 64 (m - 1) →
      s.getReg .x22 = BitVec.ofNat 64 (k - rem) →
      ∃ t : State,
        RunsLe regions s t (15 * rem + 1) ∧
        t.pc = pcAddr 162 ∧
        RegsEqOutside [.x5, .x6, .x7, .x10, .x22, .x28] s t ∧
        MemEqOnScratch env s t ∧
        HoldsBasis t (swapCols B ⟨m - 1, by omega⟩ ⟨m, hmk⟩) := by
  intro rem
  induction rem with
  | zero =>
    intro _ s hB hpc hs1 _ _ _ hs6
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 162) (by decide) (by decide) hpc decode_148 (by decide)
      (by rw [hs6, hs1]; simp only [Nat.sub_zero]; exact bge_ge_true (by omega) (by omega) le_rfl)
    refine ⟨s.setPC (pcAddr 162), h0.weaken (by omega), rfl,
      (RegsEqOutside.refl _ _).setPC_right, MemEqOnScratch.refl env s, ?_⟩
    intro r c
    have h1 := hB r c; simp only [Nat.sub_zero, r.isLt, ite_true] at h1; exact h1
  | succ rem' ih =>
    intro hrem s hB hpc hs1 hs2 hs4 hs5 hs6
    set r := k - (rem' + 1)
    have hr : r < k := by omega
    have hBm1 : s.getMem (BitVec.ofNat 64 (bAddr k r (m - 1))) = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨m - 1, by omega⟩) := by
      have h1 := hB ⟨r, hr⟩ ⟨m - 1, by omega⟩; simp only [show ¬ (r < r) by omega, ite_false] at h1; exact h1
    have hBm : s.getMem (BitVec.ofNat 64 (bAddr k r m)) = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨m, hmk⟩) := by
      have h1 := hB ⟨r, hr⟩ ⟨m, hmk⟩; simp only [show ¬ (r < r) by omega, ite_false] at h1; exact h1
    obtain ⟨s1, hstep, hpc1, hreg1, hscr1, hne1, hval1, hval2, hx22_1⟩ :=
      swap_step env hm1 hmk hr hBm1 hBm hpc hs1 hs2 hs4 hs5 hs6
    have hB1 : ∀ (r' c' : Fin k), s1.getMem (BitVec.ofNat 64 (bAddr k r'.val c'.val)) =
        BitVec.ofInt 64 (if r'.val < k - rem' then swapCols B ⟨m - 1, by omega⟩ ⟨m, hmk⟩ r' c' else B r' c') := by
      intro r' c'
      by_cases hrc1 : r'.val = r ∧ c'.val = m - 1
      · obtain ⟨hr', hc'⟩ := hrc1
        have hre : r' = ⟨r, hr⟩ := Fin.ext hr'; have hce : c' = ⟨m - 1, by omega⟩ := Fin.ext hc'
        rw [hre, hce, hval1, if_pos (by omega)]; simp [swapCols]
      · by_cases hrc2 : r'.val = r ∧ c'.val = m
        · obtain ⟨hr', hc'⟩ := hrc2
          have hre : r' = ⟨r, hr⟩ := Fin.ext hr'; have hce : c' = ⟨m, hmk⟩ := Fin.ext hc'
          rw [hre, hce, hval2, if_pos (by omega)]
          have hne_fin : (⟨m, hmk⟩ : Fin k) ≠ ⟨m - 1, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [swapCols, hne_fin]
        · have hne_addr : ∀ c0 (hc0 : c0 < k), ¬ (r'.val = r ∧ c'.val = c0) →
              BitVec.ofNat 64 (bAddr k r'.val c'.val) ≠ BitVec.ofNat 64 (bAddr k r c0) := by
            intro c0 hc0 hnot
            have ha1 := (env.b_access r'.isLt c'.isLt false).1
            have ha2 := (env.b_access hr hc0 false).1
            apply word_ne_of_toNat_ne; unfold bAddr; rw [ha1, ha2]
            intro heq
            have hidx_eq : r'.val * k + c'.val = r * k + c0 := by omega
            have hdiv1 : (r'.val * k + c'.val) / k = r'.val := by
              rw [Nat.mul_comm, Nat.mul_add_div env.hk0, Nat.div_eq_of_lt c'.isLt, Nat.add_zero]
            have hdiv2 : (r * k + c0) / k = r := by
              rw [Nat.mul_comm, Nat.mul_add_div env.hk0, Nat.div_eq_of_lt hc0, Nat.add_zero]
            have hr_eq : r'.val = r := by rw [← hdiv1, hidx_eq, hdiv2]
            have hc_eq : c'.val = c0 := by rw [hr_eq] at hidx_eq; omega
            exact hnot ⟨hr_eq, hc_eq⟩
          rw [hne1 _ (hne_addr (m - 1) (by omega) hrc1) (hne_addr m hmk hrc2), hB r' c']
          by_cases hlt : r'.val < r
          · rw [if_pos hlt, if_pos (by omega)]
          · by_cases heq : r'.val = r
            · rw [if_neg hlt, if_pos (by omega)]
              have hc1 : c' ≠ ⟨m - 1, by omega⟩ := fun hc => hrc1 ⟨heq, congrArg Fin.val hc⟩
              have hc2 : c' ≠ ⟨m, hmk⟩ := fun hc => hrc2 ⟨heq, congrArg Fin.val hc⟩
              simp [swapCols, hc1, hc2]
            · rw [if_neg hlt, if_neg (by omega)]
    have hx22_1' : s1.getReg .x22 = BitVec.ofNat 64 (k - rem') := by
      rw [hx22_1]; exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨t, hrest, hpc_t, hreg_t, hscr_t, hBt⟩ :=
      ih (by omega) s1 hB1 hpc1 (by rw [hreg1 .x9 (by decide), hs1])
        (by rw [hreg1 .x18 (by decide), hs2]) (by rw [hreg1 .x20 (by decide), hs4])
        (by rw [hreg1 .x21 (by decide), hs5]) hx22_1'
    exact ⟨t, (hstep.trans hrest).weaken (by omega), hpc_t, hreg1.trans hreg_t, hscr1.trans hscr_t, hBt⟩

/-! ## 3. Outer LLL Loop (PC 11..169) with Exact Potential Termination -/

/-- Full outer-loop invariant at `PC = 11`. -/
structure LLLInv {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    (B0 : Basis k) (s : State) (B : Basis k) (swaps m : Nat) : Prop where
  hm1 : 1 ≤ m
  hmk : m ≤ k
  hdet : B.det ≠ 0
  hdet_abs : |B.det| = |B0.det|
  hlat : ∀ v : Vector k, InLattice B v → InLattice B0 v
  hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39
  hcol : ∀ c : Fin k, normSq (col B c) < (2 : ℝ) ^ 41
  hpot : (4 : Int) ^ swaps * lllPotential B ≤ (3 : Int) ^ swaps * lllPotential B0
  hsr_pre : ∀ i j : Fin k, i.val < m → j.val < i.val →
    2 * |bareissFinal B i j| ≤ gramDet B (j.val + 1)
  hlov_pre : ∀ t : Nat, (ht1 : 1 ≤ t) → (htm : t < m) →
    (3 : Int) * (gramDet B t) ^ 2 ≤
      (4 : Int) * (gramDet B (t + 1) * gramDet B (t - 1) +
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

/-- One outer iteration of `lll_loop` when `m < k` (PC 11 -> PC 11):
    either advances `m → m + 1` in `≤ 1_920_000` cycles, OR performs a Lovász swap +
    `compute_bareiss` with `swaps → swaps + 1` and `m → max 1 (m - 1)` in `≤ 38_500_000` cycles. -/
private lemma lll_outer_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B0 B : Basis k} {s : State} {swaps m : Nat}
    (hD0 : lllPotential B0 < (2 : Int) ^ 1092)
    (hinv : LLLInv env B0 s B swaps m) (hmk : m < k) :
    (∃ (B' : Basis k) (t : State),
      RunsLe regions s t 1920000 ∧
      LLLInv env B0 t B' swaps (m + 1)) ∨
    (swaps < MAX_SWAPS ∧
      ∃ (B' : Basis k) (t : State),
        RunsLe regions s t 38500000 ∧
        LLLInv env B0 t B' (swaps + 1) (if m = 1 then 1 else m - 1)) := by
  set sb := regions.scratch.1
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hm1 : 1 ≤ m := hinv.hm1
  have hsb_lt := env.scratch_end_lt
  -- PC 11..12: BGE x20, x9 (not taken), ADDI x21, x20, -1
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
    exact bv_sub_one hinv.hm1 (by omega)
  have hread2 : ∀ a, s2.getMem a = s.getMem a := fun _ => by simp only [s2, s1, getMem_setPC, getMem_setReg]
  -- Size reduction: PC 13..87
  obtain ⟨B1, s3, hsr_run, hpc3, hreg3, hdet1, hlat1, hgs1, hcol1_ne, hpot1, hred1, hB1, ht4_1, hM1⟩ :=
    sr_loop_aux env hinv.hm1 hmk m le_rfl B s2 hinv.hdet hinv.hgs hinv.hsr_pre
      (fun l h1' h2' => by omega)
      (fun l hlm => by
        simp only [Nat.sub_self, Nat.add_zero]
        exact mu_abs_lt_initial hk8 B hinv.hdet hinv.hgs (m := ⟨m, hmk⟩) (l := l) hlm (hinv.hcol ⟨m, hmk⟩))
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
  -- Prefix Lovász preserved by size reduction of column m (since all gramDet and bareissFinal for i < m are unchanged!)
  have hlov1_pre : ∀ t : Nat, (ht1 : 1 ≤ t) → (htm : t < m) →
      (3 : Int) * (gramDet B1 t) ^ 2 ≤
        (4 : Int) * (gramDet B1 (t + 1) * gramDet B1 (t - 1) +
          (bareissFinal B1 ⟨t, by omega⟩ ⟨t - 1, by omega⟩) ^ 2) := by
    intro t ht1 htm
    have hgd : ∀ p, p ≤ k → gramDet B1 p = gramDet B p := by
      intro p hp
      have hreal : (gramDet B1 p : ℝ) = (gramDet B p : ℝ) := by
        rw [gramDet_eq_prod_gs B1 hdet1_ne p hp, gramDet_eq_prod_gs B hinv.hdet p hp]
        apply Finset.prod_congr rfl; intro l _; rw [hgs1]
      exact Int.cast_injective (α := ℝ) hreal
    have hbf : bareissFinal B1 ⟨t, by omega⟩ ⟨t - 1, by omega⟩ = bareissFinal B ⟨t, by omega⟩ ⟨t - 1, by omega⟩ := by
      have hreal : (bareissFinal B1 ⟨t, by omega⟩ ⟨t - 1, by omega⟩ : ℝ) =
          (bareissFinal B ⟨t, by omega⟩ ⟨t - 1, by omega⟩ : ℝ) := by
        rw [bareissFinal_lower _ (by dsimp; omega), bareissFinal_lower _ (by dsimp; omega),
            bareissInt_mu B1 hdet1_ne, bareissInt_mu B hinv.hdet, hgd _ (by omega)]
        have hmu_eq : mu B1 ⟨t, by omega⟩ ⟨t - 1, by omega⟩ = mu B ⟨t, by omega⟩ ⟨t - 1, by omega⟩ := by
          unfold mu; rw [hcol1_ne ⟨t, by omega⟩ (by dsimp; omega), hgs1]
        rw [hmu_eq]
      exact Int.cast_injective (α := ℝ) hreal
    rw [hgd t (by omega), hgd (t + 1) (by omega), hgd (t - 1) (by omega), hbf]
    exact hinv.hlov_pre t ht1 htm
  -- Lovász check: PC 87..146
  have hs3_s0 : s3.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg3 .x8 (by decide), hreg_s2 .x8 (by decide), hinv.hs0]
  have hs3_s1 : s3.getReg .x9 = BitVec.ofNat 64 k := by rw [hreg3 .x9 (by decide), hreg_s2 .x9 (by decide), hinv.hs1]
  have hs3_s2 : s3.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) := by rw [hreg3 .x18 (by decide), hreg_s2 .x18 (by decide), hinv.hs2]
  have hs3_s3 : s3.getReg .x19 = BitVec.ofNat 64 regions.output.1 := by rw [hreg3 .x19 (by decide), hreg_s2 .x19 (by decide), hinv.hs3]
  have hs3_s4 : s3.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg3 .x20 (by decide), hreg_s2 .x20 (by decide), hinv.hs4]
  have hsr_m : 2 * |bareissFinal B1 ⟨m, hmk⟩ ⟨m - 1, by omega⟩| ≤ gramDet B1 m := by
    have h1' := hred1 ⟨m, hmk⟩ ⟨m - 1, by omega⟩ le_rfl (by dsimp; omega)
    simpa [show m - 1 + 1 = m by omega] using h1'
  obtain ⟨s4, hlov_run, hpc4, hreg4, hmem4, hx21_4, hx10_4⟩ :=
    lovasz_check_spec env hdet1_ne hgs1_lt hinv.hm1 hmk hsr_m hB1 ht4_1 hM1 hpc3 hs3_s0 hs3_s4
  have hB4 : HoldsBasis s4 B1 :=
    holdsBasis_of_memEqOutsideSlots env
      (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> unfold tSlot <;> omega)
      hB1 hmem4
  have ht4_4 : readBigS s4 (tSlot sb 4) = 1 := by
    rw [readBigS_frame_slots (by unfold tSlot SCRATCH_BYTES at *; omega)
      (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
          · exact tSlot_disj_tSlot (i1 := 4) (i2 := 0) (by decide)
          · exact tSlot_disj_tSlot (i1 := 4) (i2 := 1) (by decide)
          · exact tSlot_disj_tSlot (i1 := 4) (i2 := 2) (by decide)
          · exact tSlot_disj_tSlot (i1 := 4) (i2 := 3) (by decide)) hmem4, ht4_1]
  have hM4 : ∀ i j : Fin k, j.val ≤ i.val → readBigS s4 (mSlot sb i.val j.val) = bareissFinal B1 i j := by
    intro i j hji
    rw [readBigS_frame_slots (by unfold mSlot SCRATCH_BYTES at *; omega)
      (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> exact (tSlot_disj_mSlot (by decide)).symm)
      hmem4, hM1 i j hji]
  have hs4_s0 : s4.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg4 .x8 (by decide), hs3_s0]
  have hs4_s1 : s4.getReg .x9 = BitVec.ofNat 64 k := by rw [hreg4 .x9 (by decide), hs3_s1]
  have hs4_s2 : s4.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) := by rw [hreg4 .x18 (by decide), hs3_s2]
  have hs4_s3 : s4.getReg .x19 = BitVec.ofNat 64 regions.output.1 := by rw [hreg4 .x19 (by decide), hs3_s3]
  have hs4_s4 : s4.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg4 .x20 (by decide), hs3_s4]
  -- Branch at PC 146: BEQ x10, x0, 84 (-> PC 167 = advance)
  by_cases hfail : (4 : Int) * (gramDet B1 (m + 1) * gramDet B1 (m - 1) +
      (bareissFinal B1 ⟨m, hmk⟩ ⟨m - 1, by omega⟩) ^ 2) < (3 : Int) * (gramDet B1 m) ^ 2
  · -- SWAP BRANCH (PC 146..166)
    right
    have hx10_1 : s4.getReg .x10 = 1 := by rw [hx10_4, if_pos hfail]
    have hbr := step_BEQ_notTaken (regions := regions) (s := s4) (by decide) hpc4 decode_146
      (by rw [hx10_1, getReg_x0]; decide)
    set s5 := s4.setPC (pcAddr 147)
    have h2 := step_ADDI (regions := regions) (s := s5) (by decide) rfl decode_147
    set s6 := (s5.setReg .x22 (s5.getReg .x0 + signExtend12 0)).setPC (pcAddr 148)
    have hread6 : ∀ a, s6.getMem a = s4.getMem a := fun _ => by simp only [s6, s5, getMem_setPC, getMem_setReg]
    set B2 := swapCols B1 ⟨m - 1, by omega⟩ ⟨m, hmk⟩
    obtain ⟨s7, hswap_run, hpc7, hreg7, hscr7, hB2⟩ :=
      swap_loop env hinv.hm1 hmk (B := B1) k le_rfl s6
        (fun r c => by simp only [Nat.sub_self, Nat.not_lt_zero, ite_false]; exact (hread6 _).trans (hB4 r c))
        rfl (by simp only [s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_s1])
        (by simp only [s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_s2])
        (by simp only [s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_s4])
        (by simp only [s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx21_4])
        (by simp only [Nat.sub_self, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
    -- Mathematical properties of B2 = swapCols B1 (m-1) m
    have hne_fin : (⟨m - 1, by omega⟩ : Fin k) ≠ ⟨m, hmk⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hdet2 : B2.det = -B1.det := det_swapCols B1 hne_fin
    have hdet2_ne : B2.det ≠ 0 := by rw [hdet2]; exact neg_ne_zero.mpr hdet1_ne
    have hdet2_abs : |B2.det| = |B0.det| := by rw [hdet2, abs_neg, hdet1_abs]
    have hlat2 : ∀ v : Vector k, InLattice B2 v → InLattice B0 v :=
      fun v hv => hinv.hlat v (hlat1 v (inLattice_swapCols hv))
    obtain ⟨hgs2_lt, hpot2_step⟩ :=
      lovaszSwap_step B1 hdet1_ne (deltaNum := 3) (deltaDen := 4) hinv.hm1 hmk (by decide) (by decide) hgs1_lt hfail
    have hcol2_lt : ∀ c : Fin k, normSq (col B2 c) < (2 : ℝ) ^ 41 := by
      intro c
      have hcol_eq : col B2 c =
          if c = ⟨m - 1, by omega⟩ then col B1 ⟨m, hmk⟩
          else if c = ⟨m, hmk⟩ then col B1 ⟨m - 1, by omega⟩ else col B1 c := by
        funext r
        by_cases h1 : c = ⟨m - 1, by omega⟩
        · rw [if_pos h1]; dsimp only [col, B2, swapCols]; rw [if_pos h1]
        · rw [if_neg h1]
          by_cases h2 : c = ⟨m, hmk⟩
          · rw [if_pos h2]; dsimp only [col, B2, swapCols]; rw [if_neg h1, if_pos h2]
          · rw [if_neg h2]; dsimp only [col, B2, swapCols]; rw [if_neg h1, if_neg h2]
      rw [hcol_eq]; split; exact hcol1_lt _; split; exact hcol1_lt _; exact hcol1_lt _
    have hpot2 : (4 : Int) ^ (swaps + 1) * lllPotential B2 ≤ (3 : Int) ^ (swaps + 1) * lllPotential B0 := by
      have h1' : (4 : Int) ^ swaps * ((4 : Int) * lllPotential B2) ≤
          (4 : Int) ^ swaps * ((3 : Int) * lllPotential B1) :=
        mul_le_mul_of_nonneg_left hpot2_step.le (pow_nonneg (by norm_num) swaps)
      have h2' : (3 : Int) * ((4 : Int) ^ swaps * lllPotential B1) ≤
          (3 : Int) * ((3 : Int) ^ swaps * lllPotential B0) :=
        mul_le_mul_of_nonneg_left (hpot1 ▸ hinv.hpot) (by norm_num)
      calc (4 : Int) ^ (swaps + 1) * lllPotential B2
          = (4 : Int) ^ swaps * ((4 : Int) * lllPotential B2) := by rw [pow_succ]; ring
        _ ≤ (4 : Int) ^ swaps * ((3 : Int) * lllPotential B1) := h1'
        _ = (3 : Int) * ((4 : Int) ^ swaps * lllPotential B1) := by ring
        _ ≤ (3 : Int) * ((3 : Int) ^ swaps * lllPotential B0) := h2'
        _ = (3 : Int) ^ (swaps + 1) * lllPotential B0 := by rw [pow_succ]; ring
    have hswaps_lt : swaps < MAX_SWAPS := by
      have h1' : swaps + 1 < MAX_SWAPS :=
        swaps_lt_max hD0 (lllPotential_pos B2 hdet2_ne) hpot2
      omega
    -- PC 162: call compute_bareiss (returns to PC 163)
    have h3 := step_JAL (regions := regions) (s := s7) (target := PC_compute_bareiss) (by decide) (by decide) hpc7 decode_162 (by decide)
    set s8 := (s7.setReg .x27 (pcAddr 163)).setPC (pcAddr PC_compute_bareiss)
    have ht4_7 : readBigS s7 (tSlot sb 4) = 1 := by
      rw [readBigS_of_memEqOnScratch env (valid_tSlot env (by decide)) hscr7,
          readBigS_eq_of_limbs fun _ _ => hread6 _, ht4_4]
    have hs7_s0 : s7.getReg .x8 = BitVec.ofNat 64 sb := by
      rw [hreg7 .x8 (by decide)]; simp only [s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_s0]
    have hs7_s1 : s7.getReg .x9 = BitVec.ofNat 64 k := by
      rw [hreg7 .x9 (by decide)]; simp only [s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_s1]
    have hs7_s2 : s7.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) := by
      rw [hreg7 .x18 (by decide)]; simp only [s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_s2]
    have hs7_s3 : s7.getReg .x19 = BitVec.ofNat 64 regions.output.1 := by
      rw [hreg7 .x19 (by decide)]; simp only [s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_s3]
    have hs7_s4 : s7.getReg .x20 = BitVec.ofNat 64 m := by
      rw [hreg7 .x20 (by decide)]; simp only [s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_s4]
    obtain ⟨s9, hbar_run, hpc9, hreg9, hmb9, hM9⟩ :=
      compute_bareiss_spec env hdet2_ne hgs2_lt hcol2_lt (retIdx := 163) (by decide)
        (fun r c => (show s8.getMem _ = s7.getMem _ from rfl).trans (hB2 r c))
        ((show readBigS s8 (tSlot sb 4) = readBigS s7 (tSlot sb 4) from rfl).trans ht4_7)
        rfl
        (by simp only [s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs7_s0]; rfl)
        (by simp only [s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs7_s1])
        (by simp only [s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs7_s2])
        (by simp only [s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
    have hs9_s0 : s9.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg9 .x8 (by decide)]; simp only [s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs7_s0]
    have hs9_s1 : s9.getReg .x9 = BitVec.ofNat 64 k := by rw [hreg9 .x9 (by decide)]; simp only [s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs7_s1]
    have hs9_s2 : s9.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) := by rw [hreg9 .x18 (by decide)]; simp only [s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs7_s2]
    have hs9_s3 : s9.getReg .x19 = BitVec.ofNat 64 regions.output.1 := by rw [hreg9 .x19 (by decide)]; simp only [s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs7_s3]
    have hs9_s4 : s9.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg9 .x20 (by decide)]; simp only [s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs7_s4]
    have hB9 : HoldsBasis s9 B2 := holdsBasis_of_memEqOutsideBareiss env (fun r c => (show s8.getMem _ = s7.getMem _ from rfl).trans (hB2 r c)) hmb9
    have ht4_9 : readBigS s9 (tSlot sb 4) = 1 := by
      rw [t4_preserved_of_memEqOutsideBareiss env hmb9]; exact ht4_7
    -- PC 163..166: m := max 1 (m - 1), jump to PC 11
    have h4 := step_ADDI (regions := regions) (s := s9) (by decide) hpc9 decode_163
    set s10 := (s9.setReg .x5 (s9.getReg .x0 + signExtend12 1)).setPC (pcAddr 164)
    have hs10_x5 : s10.getReg .x5 = BitVec.ofNat 64 1 := by
      simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
    have hs10_s4 : s10.getReg .x20 = BitVec.ofNat 64 m := by
      simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_s4]
    have hsr2_pre : ∀ i j : Fin k, i.val < (if m = 1 then 1 else m - 1) → j.val < i.val →
        2 * |bareissFinal B2 i j| ≤ gramDet B2 (j.val + 1) := by
      intro i j hi hji
      by_cases hm_eq : m = 1
      · rw [if_pos hm_eq] at hi; omega
      · rw [if_neg hm_eq] at hi
        rw [bareissFinal_swapCols_prefix B1 hinv.hm1 hmk hi hji.le,
            gramDet_swapCols_prefix B1 hinv.hm1 hmk (by omega)]
        exact hred1 i j (by omega) hji
    have hlov2_pre : ∀ t : Nat, (ht1 : 1 ≤ t) → (htm : t < (if m = 1 then 1 else m - 1)) →
        (3 : Int) * (gramDet B2 t) ^ 2 ≤
          (4 : Int) * (gramDet B2 (t + 1) * gramDet B2 (t - 1) +
            (bareissFinal B2 ⟨t, by split at htm <;> omega⟩ ⟨t - 1, by split at htm <;> omega⟩) ^ 2) := by
      intro t ht1 htm
      by_cases hm_eq : m = 1
      · rw [if_pos hm_eq] at htm; omega
      · rw [if_neg hm_eq] at htm
        rw [gramDet_swapCols_prefix B1 hinv.hm1 hmk (by omega),
            gramDet_swapCols_prefix B1 hinv.hm1 hmk (by omega),
            gramDet_swapCols_prefix B1 hinv.hm1 hmk (by omega),
            bareissFinal_swapCols_prefix B1 hinv.hm1 hmk htm (by dsimp; omega)]
        exact hlov1_pre t ht1 (by omega)
    by_cases hm_eq : m = 1
    · have hbeq : s10.getReg .x20 = s10.getReg .x5 := by rw [hs10_s4, hs10_x5, hm_eq]
      have h5 := step_BEQ_taken (regions := regions) (s := s10) (target := 11) (by decide) (by decide) rfl decode_164 (by decide) hbeq
      set t := s10.setPC (pcAddr 11)
      have hruns := (((((((((h0.trans h1).trans hsr_run).trans hlov_run).trans hbr).trans h2).trans hswap_run).trans h3).trans hbar_run).trans h4).trans h5
      refine ⟨hswaps_lt, B2, t, hruns.weaken (by omega),
        ⟨by simp [hm_eq], by simp [hm_eq]; omega, hdet2_ne, hdet2_abs, hlat2, hgs2_lt, hcol2_lt, hpot2,
         hsr2_pre, hlov2_pre, hB9, ht4_9, hM9, rfl,
         by simp only [t, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_s0]; rfl,
         by simp only [t, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_s1],
         by simp only [t, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_s2],
         by simp only [t, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_s3],
         by simp only [t, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_s4, hm_eq, ite_true]⟩⟩
    · have hbne : s10.getReg .x20 ≠ s10.getReg .x5 := by
        rw [hs10_s4, hs10_x5]; intro hc
        have := congrArg BitVec.toNat hc
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide)] at this
        exact hm_eq this
      have h5 := step_BEQ_notTaken (regions := regions) (s := s10) (by decide) rfl decode_164 hbne
      set s11 := s10.setPC (pcAddr 165)
      have h6 := step_ADDI (regions := regions) (s := s11) (by decide) rfl decode_165
      set s12 := (s11.setReg .x20 (s11.getReg .x20 + signExtend12 (-1))).setPC (pcAddr 166)
      have h7 := step_JAL (regions := regions) (s := s12) (target := 11) (by decide) (by decide) rfl decode_166 (by decide)
      set t := (s12.setReg .x0 (pcAddr 167)).setPC (pcAddr 11)
      have ht_eq : t = s12.setPC (pcAddr 11) := rfl
      have hruns := (((((((((((h0.trans h1).trans hsr_run).trans hlov_run).trans hbr).trans h2).trans hswap_run).trans h3).trans hbar_run).trans h4).trans h5).trans h6).trans h7
      refine ⟨hswaps_lt, B2, t, hruns.weaken (by omega),
        ⟨by rw [if_neg hm_eq]; omega, by rw [if_neg hm_eq]; omega, hdet2_ne, hdet2_abs, hlat2, hgs2_lt, hcol2_lt, hpot2,
         hsr2_pre, hlov2_pre, hB9, ht4_9, hM9, rfl,
         by simp only [ht_eq, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_s0]; rfl,
         by simp only [ht_eq, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_s1],
         by simp only [ht_eq, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_s2],
         by simp only [ht_eq, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_s3],
         by simp only [ht_eq, s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs9_s4, hm_eq, ite_false]
            exact bv_sub_one hinv.hm1 (by omega)⟩⟩
  · -- ADVANCE BRANCH (PC 146 -> PC 167..168 -> PC 11)
    left
    have hlov_m : (3 : Int) * (gramDet B1 m) ^ 2 ≤
        (4 : Int) * (gramDet B1 (m + 1) * gramDet B1 (m - 1) +
          (bareissFinal B1 ⟨m, hmk⟩ ⟨m - 1, by omega⟩) ^ 2) := not_lt.mp hfail
    have hx10_0 : s4.getReg .x10 = 0 := by rw [hx10_4, if_neg hfail]
    have hbr := step_BEQ_taken (regions := regions) (s := s4) (target := 167) (by decide) (by decide) hpc4 decode_146 (by decide)
      (by rw [hx10_0, getReg_x0])
    set s5 := s4.setPC (pcAddr 167)
    have h2 := step_ADDI (regions := regions) (s := s5) (by decide) rfl decode_167
    set s6 := (s5.setReg .x20 (s5.getReg .x20 + signExtend12 1)).setPC (pcAddr 168)
    have h3 := step_JAL (regions := regions) (s := s6) (target := 11) (by decide) (by decide) rfl decode_168 (by decide)
    set t := (s6.setReg .x0 (pcAddr 169)).setPC (pcAddr 11)
    have ht_eq : t = s6.setPC (pcAddr 11) := rfl
    have hruns := (((((h0.trans h1).trans hsr_run).trans hlov_run).trans hbr).trans h2).trans h3
    refine ⟨B1, t, hruns.weaken (by omega),
      ⟨by omega, by omega, hdet1_ne, hdet1_abs, fun v hv => hinv.hlat v (hlat1 v hv),
       hgs1_lt, hcol1_lt, hpot1 ▸ hinv.hpot,
       fun i j hi hji => hred1 i j (by omega) hji,
       fun t' ht1 htm => by
         by_cases heq : t' = m
         · subst heq; exact hlov_m
         · exact hlov1_pre t' ht1 (by omega),
       hB4, ht4_4, hM4, rfl,
       by simp only [ht_eq, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_s0]; rfl,
       by simp only [ht_eq, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_s1],
       by simp only [ht_eq, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_s2],
       by simp only [ht_eq, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_s3],
       by simp only [ht_eq, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs4_s4]
          exact bv_add_one (by omega)⟩⟩

/-- Full `lll_loop` termination and correctness by induction on `fuel = 2 * (MAX_SWAPS - swaps) + (k - m)`. -/
private lemma lll_loop_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B0 : Basis k} (hD0 : lllPotential B0 < (2 : Int) ^ 1092) :
    ∀ (fuel : Nat) (B : Basis k) (s : State) (swaps m : Nat),
      swaps ≤ MAX_SWAPS →
      2 * (MAX_SWAPS - swaps) + (k - m) ≤ fuel →
      LLLInv env B0 s B swaps m →
      ∃ (Bfin : Basis k) (t : State),
        RunsLe regions s t ((MAX_SWAPS - swaps) * 40420000 + (k - m) * 1920000 + 1) ∧
        t.pc = pcAddr 169 ∧
        Bfin.det ≠ 0 ∧
        |Bfin.det| = |B0.det| ∧
        (∀ v : Vector k, InLattice Bfin v → InLattice B0 v) ∧
        (∀ c : Fin k, normSq (col Bfin c) < (2 : ℝ) ^ 41) ∧
        IsLLLReduced Bfin 3 4 ∧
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
    intro B s swaps m _ hfuel hinv
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have hmeq : m = k := by have := hinv.hmk; omega
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 169) (by decide) (by decide) hinv.hpc decode_11 (by decide)
      (by rw [hinv.hs4, hinv.hs1, hmeq]; exact bge_ge_true (by omega) (by omega) le_rfl)
    refine ⟨B, s.setPC (pcAddr 169), h0.weaken (by omega), rfl,
      hinv.hdet, hinv.hdet_abs, hinv.hlat, hinv.hcol,
      ⟨fun i j hji => hinv.hsr_pre i j (by omega) hji,
       fun t ht1 htk => hinv.hlov_pre t ht1 (by omega)⟩,
      hinv.hgs, hinv.hB, hinv.hM,
      by simp only [getReg_setPC, hinv.hs0], by simp only [getReg_setPC, hinv.hs1],
      by simp only [getReg_setPC, hinv.hs2], by simp only [getReg_setPC, hinv.hs3]⟩
  | succ fuel' ih =>
    intro B s swaps m hsw hfuel hinv
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    by_cases hmk : m < k
    · rcases lll_outer_step env hD0 hinv hmk with ⟨B1, s1, hstep, hinv1⟩ | ⟨hsw_lt, B1, s1, hstep, hinv1⟩
      · obtain ⟨Bfin, t, hrest, hpc_t, hdet_t, hdet_abs_t, hlat_t, hcol_t, hred_t, hgs_t, hBt, hMt, hs0_t, hs1_t, hs2_t, hs3_t⟩ :=
          ih B1 s1 swaps (m + 1) hsw (by omega) hinv1
        refine ⟨Bfin, t, (hstep.trans hrest).weaken ?_, hpc_t, hdet_t, hdet_abs_t, hlat_t, hcol_t, hred_t, hgs_t, hBt, hMt, hs0_t, hs1_t, hs2_t, hs3_t⟩
        have hsub : k - m = (k - (m + 1)) + 1 := by omega
        rw [hsub]; omega
      · set m' := if m = 1 then 1 else m - 1
        have hkm' : k - m' ≤ (k - m) + 1 := by dsimp [m']; split <;> omega
        have hsw' : swaps + 1 ≤ MAX_SWAPS := by omega
        obtain ⟨Bfin, t, hrest, hpc_t, hdet_t, hdet_abs_t, hlat_t, hcol_t, hred_t, hgs_t, hBt, hMt, hs0_t, hs1_t, hs2_t, hs3_t⟩ :=
          ih B1 s1 (swaps + 1) m' hsw' (by omega) hinv1
        refine ⟨Bfin, t, (hstep.trans hrest).weaken ?_, hpc_t, hdet_t, hdet_abs_t, hlat_t, hcol_t, hred_t, hgs_t, hBt, hMt, hs0_t, hs1_t, hs2_t, hs3_t⟩
        have hrem : MAX_SWAPS - swaps = (MAX_SWAPS - (swaps + 1)) + 1 := by omega
        rw [hrem]
        have hm1 : (k - m') * 1920000 ≤ ((k - m) + 1) * 1920000 := Nat.mul_le_mul_right _ hkm'
        omega
    · have hmeq : m = k := by have := hinv.hmk; omega
      have h0 := step_BGE_taken (regions := regions) (s := s) (target := 169) (by decide) (by decide) hinv.hpc decode_11 (by decide)
        (by rw [hinv.hs4, hinv.hs1, hmeq]; exact bge_ge_true (by omega) (by omega) le_rfl)
      refine ⟨B, s.setPC (pcAddr 169), h0.weaken (by omega), rfl,
        hinv.hdet, hinv.hdet_abs, hinv.hlat, hinv.hcol,
        ⟨fun i j hji => hinv.hsr_pre i j (by omega) hji,
         fun t ht1 htk => hinv.hlov_pre t ht1 (by omega)⟩,
        hinv.hgs, hinv.hB, hinv.hM,
        by simp only [getReg_setPC, hinv.hs0], by simp only [getReg_setPC, hinv.hs1],
        by simp only [getReg_setPC, hinv.hs2], by simp only [getReg_setPC, hinv.hs3]⟩

/-! ## 4. Output Writeback (`output_col0`, PC 169..182) and End-to-End Entry (`PC 0..182`) -/

private lemma output_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} {r : Nat} (hr : r < k) {s : State}
    (hB : HoldsBasis s B)
    (hpc : s.pc = pcAddr 170)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8))
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 regions.output.1)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 r) :
    ∃ t : State,
      RunsLe regions s t 11 ∧
      t.pc = pcAddr 170 ∧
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
  have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_170
    (by rw [hs5, hs1]; exact bge_lt_false (by omega) (by omega) hr)
  set s1 := s.setPC (pcAddr 171)
  have h1 := step_MUL (regions := regions) (s := s1) (by decide) rfl decode_171
  set s2 := (s1.setReg .x5 (s1.getReg .x21 * s1.getReg .x9)).setPC (pcAddr 172)
  have h2 := step_SLLI (regions := regions) (s := s2) (by decide) rfl decode_172
  set s3 := (s2.setReg .x5 (s2.getReg .x5 <<< (3 : Nat))).setPC (pcAddr 173)
  have h3 := step_ADD (regions := regions) (s := s3) (by decide) rfl decode_173
  set s4 := (s3.setReg .x5 (s3.getReg .x18 + s3.getReg .x5)).setPC (pcAddr 174)
  have hs4_x5 : s4.getReg .x5 = BitVec.ofNat 64 (bAddr k r 0) := by
    simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs1, hs2, hs5]
    rw [bv_mul_small (by omega) (by omega), bv_shl3_small (by omega),
        bv_add_small (by unfold DIMENSION_INPUT_BASE; omega)]
    exact congrArg (BitVec.ofNat 64) (by unfold bAddr; omega)
  have haddrB : s4.getReg .x5 + signExtend12 0 = BitVec.ofNat 64 (bAddr k r 0) := by
    rw [hs4_x5]; exact addr_add_zero _ (by unfold bAddr DIMENSION_INPUT_BASE; omega)
  have h4 := step_LD (regions := regions) (s := s4) (by decide) rfl decode_174
    (by rw [haddrB]; exact haccB.2.1) (by rw [haddrB]; exact haccB.2.2.1) (by rw [haddrB]; exact haccB.2.2.2)
  set s5 := (s4.setReg .x6 (s4.getMem (s4.getReg .x5 + signExtend12 0))).setPC (pcAddr 175)
  have h5 := step_SLLI (regions := regions) (s := s5) (by decide) rfl decode_175
  set s6 := (s5.setReg .x7 (s5.getReg .x21 <<< (3 : Nat))).setPC (pcAddr 176)
  have h6 := step_ADD (regions := regions) (s := s6) (by decide) rfl decode_176
  set s7 := (s6.setReg .x7 (s6.getReg .x19 + s6.getReg .x7)).setPC (pcAddr 177)
  have hout_lt : regions.output.1 + 8 * r < 2 ^ 30 := by
    have := env.scratch_end_lt; unfold SCRATCH_BYTES at this; omega
  have hs7_x7 : s7.getReg .x7 = BitVec.ofNat 64 (regions.output.1 + 8 * r) := by
    simp only [s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs3, hs5]
    rw [bv_shl3_small (by omega), bv_add_small (by omega)]
  have haddrO : s7.getReg .x7 + signExtend12 0 = BitVec.ofNat 64 (regions.output.1 + 8 * r) := by
    rw [hs7_x7]; exact addr_add_zero _ (by omega)
  have h7 := step_SD (regions := regions) (s := s7) (by decide) rfl decode_177
    (by rw [haddrO]; exact haccO.2.1) (by rw [haddrO]; exact haccO.2.2.1) (by rw [haddrO]; exact haccO.2.2.2)
  set s8 := (s7.setMem (s7.getReg .x7 + signExtend12 0) (s7.getReg .x6)).setPC (pcAddr 178)
  have h8 := step_ADDI (regions := regions) (s := s8) (by decide) rfl decode_178
  set s9 := (s8.setReg .x21 (s8.getReg .x21 + signExtend12 1)).setPC (pcAddr 179)
  have h9 := step_JAL (regions := regions) (s := s9) (target := 170) (by decide) (by decide) rfl decode_179 (by decide)
  set t := (s9.setReg .x0 (pcAddr 180)).setPC (pcAddr 170)
  have ht_eq : t = s9.setPC (pcAddr 170) := rfl
  have hmem_ne : ∀ a : Word, a ≠ BitVec.ofNat 64 (regions.output.1 + 8 * r) → t.getMem a = s.getMem a := by
    intro a hne
    simp only [ht_eq, getMem_setPC, s9, s8, getMem_setReg, haddrO]
    rw [getMem_setMem_ne _ _ hne]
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
    simp only [ht_eq, getMem_setPC, s9, s8, getMem_setReg, haddrO, getMem_setMem_eq, ite_true]
    simp only [s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, haddrB]
    simp only [s4, s3, s2, s1, getMem_setPC, getMem_setReg]
    exact hB ⟨r, hr⟩ ⟨0, env.hk0⟩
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
      s.pc = pcAddr 170 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) →
      s.getReg .x19 = BitVec.ofNat 64 regions.output.1 →
      s.getReg .x21 = BitVec.ofNat 64 (k - rem) →
      ∃ t : State,
        RunsLe regions s t (11 * rem + 1) ∧
        t.pc = pcAddr 180 ∧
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
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 180) (by decide) (by decide) hpc decode_170 (by decide)
      (by rw [hs5, hs1]; simp only [Nat.sub_zero]; exact bge_ge_true (by omega) (by omega) le_rfl)
    exact ⟨s.setPC (pcAddr 180), h0.weaken (by omega), rfl,
      fun _ _ => rfl, fun _ _ => rfl, hB, fun r => hout r (by omega)⟩
  | succ rem' ih =>
    intro hrem s hB hout hpc hs1 hs2 hs3 hs5
    set r := k - (rem' + 1)
    have hr : r < k := by omega
    obtain ⟨s1, hstep, hpc1, hreg1, hB1, hne1, hval1, hx21_1⟩ :=
      output_step env hr hB hpc hs1 hs2 hs3 hs5
    have hmem1 : MemEqOutside regions.output.1 (regions.output.1 + 8 * k) s s1 := by
      intro a ha
      apply hne1
      have haccO := env.out_access hr false
      intro heq; rw [heq, haccO.1] at ha; omega
    have hout1 : ∀ r' : Fin k, r'.val < k - rem' →
        s1.getMem (BitVec.ofNat 64 (regions.output.1 + 8 * r'.val)) = BitVec.ofInt 64 (B r' ⟨0, env.hk0⟩) := by
      intro r' hr'
      by_cases heq : r'.val = r
      · have hre : r' = ⟨r, hr⟩ := Fin.ext heq; subst hre; exact hval1
      · have hne_a : BitVec.ofNat 64 (regions.output.1 + 8 * r'.val) ≠ BitVec.ofNat 64 (regions.output.1 + 8 * r) := by
          have ha1 := (env.out_access r'.isLt false).1
          have ha2 := (env.out_access hr false).1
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
    (hpc : s.pc = pcAddr 169)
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
  have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_169
  set s1 := (s.setReg .x21 (s.getReg .x0 + signExtend12 0)).setPC (pcAddr 170)
  obtain ⟨s2, hloop, hpc2, hreg2, hmem2, hB2, hout2⟩ :=
    output_loop env (B := B) k le_rfl s1 hB (fun _ h => by omega) rfl
      (by simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs1])
      (by simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs2])
      (by simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs3])
      (by simp only [Nat.sub_self, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
  have h1 := step_JAL (regions := regions) (s := s2) (target := PC_exact_svp) (by decide) (by decide) hpc2 decode_180 (by decide)
  set t := (s2.setReg .x0 (pcAddr 181)).setPC (pcAddr PC_exact_svp)
  refine ⟨t, ((h0.trans hloop).trans h1).weaken (by omega), rfl, hmem2, hB2,
    by change s2.getReg .x8 = _; rw [hreg2 .x8 (by decide)]; simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs0],
    by change s2.getReg .x9 = _; rw [hreg2 .x9 (by decide)]; simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs1],
    by change s2.getReg .x18 = _; rw [hreg2 .x18 (by decide)]; simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs2],
    by change s2.getReg .x19 = _; rw [hreg2 .x19 (by decide)]; simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs3],
    fun r => hout2 r⟩

/-- Deterministic LLL front-end (`PC 0..180 → PC 497`) for Exact SVP:
    reduces `basis` to a `(3, 4)`-LLL-reduced basis `Bfin` with exact Bareiss matrix in `M`
    (when `1 < k`), initializes `output[0..k-1] = col0(Bfin)`, and enters `PC_exact_svp` (PC 497)
    within `106_999_999_000` cycles. -/
theorem lll_to_exact_svp {p k : Nat} (hk0 : 0 < k) (hkp : k ≤ p) (hp8 : p ≤ 8)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis) :
    let regions := dimensionRegions p k image SPACE_BOUND GAMMA_NUM GAMMA_DEN
    let s0 := riscvDimensionInitial p image basis SPACE_BOUND GAMMA_NUM GAMMA_DEN
    ∃ (Bfin : Basis k) (s497 : State),
      RunsLe regions s0 s497 106999999000 ∧
      s497.pc = pcAddr PC_exact_svp ∧
      Bfin.det ≠ 0 ∧
      |Bfin.det| = |basis.det| ∧
      (∀ v : Vector k, InLattice Bfin v → InLattice basis v) ∧
      (∀ c : Fin k, normSq (col Bfin c) < (2 : ℝ) ^ 41) ∧
      (∀ l : Fin k, normSq (gs Bfin l) < (2 : ℝ) ^ 39) ∧
      IsLLLReduced Bfin 3 4 ∧
      HoldsBasis s497 Bfin ∧
      (1 < k → ∀ i j : Fin k, j.val ≤ i.val →
        readBigS s497 (mSlot regions.scratch.1 i.val j.val) = bareissFinal Bfin i j) ∧
      (∀ r : Fin k, s497.getMem (BitVec.ofNat 64 (regions.output.1 + 8 * r.val)) =
        BitVec.ofInt 64 (Bfin r ⟨0, hk0⟩)) ∧
      s497.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 ∧
      s497.getReg .x9 = BitVec.ofNat 64 k ∧
      s497.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) ∧
      s497.getReg .x19 = BitVec.ofNat 64 regions.output.1 := by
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
  have hs0_pc : s0.pc = pcAddr 0 := by
    simp only [s0, riscvDimensionInitial, Riscv.initialMachine, pcAddr]; rfl
  have hs0_x10 : s0.getReg .x10 = BitVec.ofNat 64 DIMENSION_INPUT_BASE := by
    simp [s0, riscvDimensionInitial, getReg_setReg_eq]
  have hs0_x11 : s0.getReg .x11 = BitVec.ofNat 64 regions.output.1 := by
    simp [s0, riscvDimensionInitial, getReg_setReg_eq, regions]
  have hs0_x12 : s0.getReg .x12 = BitVec.ofNat 64 k := by
    simp [s0, riscvDimensionInitial, getReg_setReg_eq]
  have hs0_x15 : s0.getReg .x15 = BitVec.ofNat 64 regions.scratch.1 := by
    simp [s0, riscvDimensionInitial, getReg_setReg_eq, regions]
  have hB0 : HoldsBasis s0 basis := by
    intro r c
    have h1 := dimensionInitial_limb (by omega : p ≤ 1024) hkp image basis SPACE_BOUND GAMMA_NUM GAMMA_DEN r c 0 (by rw [hiw]; decide)
    simp only [hiw, mul_one, Nat.add_zero] at h1
    have haddr_eq : DIMENSION_INPUT_BASE + 8 * (k * r.val + c.val + 1) = bAddr k r.val c.val := by
      unfold bAddr; rw [Nat.mul_comm k r.val]; omega
    rw [← haddr_eq, h1]
    simp [signedLimb]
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
  have hto169 : ∃ (Bfin : Basis k) (s169 : State),
      RunsLe regions s5 s169 106999800000 ∧
      s169.pc = pcAddr 169 ∧
      Bfin.det ≠ 0 ∧
      |Bfin.det| = |basis.det| ∧
      (∀ v : Vector k, InLattice Bfin v → InLattice basis v) ∧
      (∀ c : Fin k, normSq (col Bfin c) < (2 : ℝ) ^ 41) ∧
      (∀ l : Fin k, normSq (gs Bfin l) < (2 : ℝ) ^ 39) ∧
      IsLLLReduced Bfin 3 4 ∧
      HoldsBasis s169 Bfin ∧
      (1 < k → ∀ i j : Fin k, j.val ≤ i.val →
        readBigS s169 (mSlot regions.scratch.1 i.val j.val) = bareissFinal Bfin i j) ∧
      s169.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 ∧
      s169.getReg .x9 = BitVec.ofNat 64 k ∧
      s169.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) ∧
      s169.getReg .x19 = BitVec.ofNat 64 regions.output.1 := by
    by_cases hk1 : k = 1
    · have hbeq : s5.getReg .x9 = s5.getReg .x5 := by rw [hs5_s1, hs5_x5, hk1]
      have h5 := step_BEQ_taken (regions := regions) (s := s5) (target := 169) (by decide) (by decide) rfl decode_5 (by decide) hbeq
      refine ⟨basis, s5.setPC (pcAddr 169), h5.weaken (by decide), rfl,
        hdet0, rfl, fun _ h => h, hcol0_41, hgs0,
        ⟨fun i j hji => by omega, fun t ht1 htk => by omega⟩,
        hB5, fun hlt => by omega,
        by simp only [getReg_setPC, hs5_s0], by simp only [getReg_setPC, hs5_s1],
        by simp only [getReg_setPC, hs5_s2], by simp only [getReg_setPC, hs5_s3]⟩
    · have hbne : s5.getReg .x9 ≠ s5.getReg .x5 := by
        rw [hs5_s1, hs5_x5]; intro hc
        have := congrArg BitVec.toNat hc
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide)] at this
        exact hk1 this
      have h5 := step_BEQ_notTaken (regions := regions) (s := s5) (by decide) rfl decode_5 hbne
      set s6 := s5.setPC (pcAddr 6)
      have h6 := step_ADDI (regions := regions) (s := s6) (by decide) rfl decode_6
      set s7 := (s6.setReg .x10 (s6.getReg .x8 + signExtend12 320)).setPC (pcAddr 7)
      have h7 := step_ADDI (regions := regions) (s := s7) (by decide) rfl decode_7
      set s8 := (s7.setReg .x11 (s7.getReg .x0 + signExtend12 1)).setPC (pcAddr 8)
      have h8 := step_JAL (regions := regions) (s := s8) (target := PC_bi_from_s64) (by decide) (by decide) rfl decode_8 (by decide)
      set s9 := (s8.setReg .x1 (pcAddr 9)).setPC (pcAddr PC_bi_from_s64)
      obtain ⟨s10, hfrom1, hpc10, hreg10, hmem10, ht4_10⟩ :=
        bi_from_s64_spec env (valid_tSlot env (idx := 4) (by decide)) (retIdx := 9) (by decide) rfl
          (by simp only [s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
          (by simp only [s9, s8, s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs5_s0]
              unfold tSlot; exact addr_add_imm (base := regions.scratch.1) (off := 320) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide))
          (show s9.getReg .x11 = BitVec.ofNat 64 1 by
            simp only [s9, s8, s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
      have ht4_10_eq : readBigS s10 (tSlot regions.scratch.1 4) = 1 := by rw [ht4_10]; decide
      have hB10 : HoldsBasis s10 basis :=
        holdsBasis_of_memEqOutsideSlot env (by unfold tSlot; omega)
          (fun r c => by simp only [s9, s8, s7, s6, getMem_setPC, getMem_setReg]; exact hB5 r c) hmem10
      have hs10_s0 : s10.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by
        rw [hreg10 .x8 (by decide)]; simp only [s9, s8, s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5_s0]
      have hs10_s1 : s10.getReg .x9 = BitVec.ofNat 64 k := by
        rw [hreg10 .x9 (by decide)]; simp only [s9, s8, s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5_s1]
      have hs10_s2 : s10.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) := by
        rw [hreg10 .x18 (by decide)]; simp only [s9, s8, s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5_s2]
      have hs10_s3 : s10.getReg .x19 = BitVec.ofNat 64 regions.output.1 := by
        rw [hreg10 .x19 (by decide)]; simp only [s9, s8, s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5_s3]
      have h9 := step_JAL (regions := regions) (s := s10) (target := PC_compute_bareiss) (by decide) (by decide) hpc10 decode_9 (by decide)
      set s11 := (s10.setReg .x27 (pcAddr 10)).setPC (pcAddr PC_compute_bareiss)
      obtain ⟨s12, hbar_run, hpc12, hreg12, hmb12, hM12⟩ :=
        compute_bareiss_spec env hdet0 hgs0 hcol0_41 (retIdx := 10) (by decide)
          (fun r c => (show s11.getMem _ = s10.getMem _ from rfl).trans (hB10 r c))
          ((show readBigS s11 (tSlot regions.scratch.1 4) = readBigS s10 (tSlot regions.scratch.1 4) from rfl).trans ht4_10_eq)
          rfl
          (by simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_s0])
          (by simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_s1])
          (by simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_s2])
          (by simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      have h10 := step_ADDI (regions := regions) (s := s12) (by decide) hpc12 decode_10
      set s13 := (s12.setReg .x20 (s12.getReg .x0 + signExtend12 1)).setPC (pcAddr 11)
      have hinv0 : LLLInv env basis s13 basis 0 1 :=
        ⟨le_rfl, by omega, hdet0, rfl, fun _ h => h, hgs0, hcol0_41, by simp,
         fun i j hi hji => by omega, fun t ht1 htm => by omega,
         holdsBasis_of_memEqOutsideBareiss env hB10 hmb12,
         by rw [show readBigS s13 (tSlot regions.scratch.1 4) = readBigS s12 (tSlot regions.scratch.1 4) from rfl,
                t4_preserved_of_memEqOutsideBareiss env hmb12]; exact ht4_10_eq,
         hM12, rfl,
         by simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
            rw [hreg12 .x8 (by decide)]; simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_s0],
         by simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
            rw [hreg12 .x9 (by decide)]; simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_s1],
         by simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
            rw [hreg12 .x18 (by decide)]; simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_s2],
         by simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
            rw [hreg12 .x19 (by decide)]; simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_s3],
         by simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide⟩
      have hD0 := lllPotential_lt_pow hk8 basis hdet0 hgs0
      obtain ⟨Bfin, s169, hlll_run, hpc169, hdet_f, hdet_abs_f, hlat_f, hcol_f, hred_f, hgs_f, hBf, hMf, hs0_f, hs1_f, hs2_f, hs3_f⟩ :=
        lll_loop_spec env hD0 (2 * MAX_SWAPS + k) basis s13 0 1 (Nat.zero_le _) (by omega) hinv0
      have hruns := (((((((h5.trans h6).trans h7).trans h8).trans hfrom1).trans h9).trans hbar_run).trans h10).trans hlll_run
      refine ⟨Bfin, s169, hruns.weaken ?_, hpc169, hdet_f, hdet_abs_f, hlat_f, hcol_f, hgs_f, hred_f, hBf, fun _ => hMf, hs0_f, hs1_f, hs2_f, hs3_f⟩
      unfold MAX_SWAPS; omega
  obtain ⟨Bfin, s169, hto169_run, hpc169, hdet_f, hdet_abs_f, hlat_f, hcol_f, hgs_f, hred_f, hBf, hMf, hs0_f, hs1_f, hs2_f, hs3_f⟩ := hto169
  obtain ⟨s497, hout_run, hpc497, hmem497, hB497, hs0_497, hs1_497, hs2_497, hs3_497, hout_mem⟩ :=
    output_and_jump_svp env hBf hpc169 hs0_f hs1_f hs2_f hs3_f
  have hM497 : 1 < k → ∀ i j : Fin k, j.val ≤ i.val →
      readBigS s497 (mSlot regions.scratch.1 i.val j.val) = bareissFinal Bfin i j := by
    intro hk1' i j hji
    have hdisj := env.regions_disjoint
    have hpres : readBigS s497 (mSlot regions.scratch.1 i.val j.val) = readBigS s169 (mSlot regions.scratch.1 i.val j.val) := by
      have hsb := env.scratch_end_lt
      exact readBigS_frame (base := mSlot regions.scratch.1 i.val j.val)
        (by unfold mSlot SCRATCH_BYTES at *; have := i.isLt; have := j.isLt; omega)
        (Or.inr (by unfold mSlot; omega)) hmem497
    rw [hpres]
    exact hMf hk1' i j hji
  exact ⟨Bfin, s497, ((hpre0.trans hto169_run).trans hout_run).weaken (by decide), hpc497,
    hdet_f, hdet_abs_f, hlat_f, hcol_f, hgs_f, hred_f, hB497, hM497, hout_mem,
    hs0_497, hs1_497, hs2_497, hs3_497⟩

end HermiteSVP.LLL.Main
