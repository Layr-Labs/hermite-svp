import Submission.Riscv.Bareiss

/-!
# Verification of `O(k)` Incremental Bareiss Swap Update (PC 114..239)

Verifies:
1. Column swap `swap_loop` (PC 115..129, `17 * k + 1` cycles).
2. Prefix row swap `swap_mj_loop` (PC 130..154, `215 * (m - 1) + 1` cycles).
3. Diagonal Bareiss update `D_{m-1}` (PC 154..167, `sdivCycles al_diag bl + 100` cycles).
4. Suffix column update `swap_mi_loop` (PC 168..239, `(k - 1 - m) * swapMiStepCyc m + 1` cycles).
5. Master theorem `lll_swap_and_update_spec` (PC 114..239) establishing exact `bareissFinal`
   invariance on `swapCols B (m-1) m` in `≤ swapCyc k m` cycles.
-/

namespace HermiteSVP.LLL.Main

open HermiteSVP HermiteSVP.Riscv RiscvZkvm.Rv64 HermiteSVP.LLL.Code HermiteSVP.LLL.RiscvCore
open HermiteSVP.LLL.Math HermiteSVP.LLL.BigInt HermiteSVP.LLL.Bareiss
open scoped BigOperators

/-! ## Shared LLL Framing & Cycle Definitions -/

/-- Ceiling division by 64 for active limb count bounds. -/
def ceilDiv64 (b : Nat) : Nat := (b + 63) / 64

lemma le_mul_ceilDiv64 (b : Nat) : b ≤ 64 * ceilDiv64 b := by
  unfold ceilDiv64; omega

lemma one_le_ceilDiv64 {b : Nat} (hb : 1 ≤ b) : 1 ≤ ceilDiv64 b := by
  unfold ceilDiv64; omega

lemma ceilDiv64_le_9 {b : Nat} (hb : b ≤ 576) : ceilDiv64 b ≤ 9 := by
  unfold ceilDiv64; omega

/-- Preserved outer registers during LLL body (`s0, s1, s2, s3, s4` = `x8, x9, x18, x19, x20`). -/
def ClobLLL : List Reg :=
  [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31]

lemma ClobLeaf_sub_LLL : ∀ r, r ∈ ClobLeaf → r ∈ ClobLLL := by decide
lemma ClobMul_sub_LLL : ∀ r, r ∈ ClobMul → r ∈ ClobLLL := by decide
lemma ClobSdiv_sub_LLL : ∀ r, r ∈ ClobSdiv → r ∈ ClobLLL := by decide
lemma ClobBareiss_sub_LLL : ∀ r, r ∈ ClobBareiss → r ∈ ClobLLL := by decide

/-- Memory at addresses `≥ regions.scratch.1` is preserved. -/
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
    (hB : HoldsBasis s B) (hm : MemEqOutside base (base + 72) s t) : HoldsBasis t B :=
  holdsBasis_of_memEqOutsideSlots env (slots := [base]) (by intro b h; simp at h; subst h; exact hb)
    hB (MemEqOutsideSlots.ofSingle (by simp) hm)

def swapMiStepCyc (m : Nat) : Nat :=
  let bl := ceilDiv64 (39 * m)
  let al := ceilDiv64 (78 * m + 42)
  2 * sdivCycles al bl + 5400

def swapCyc (k m : Nat) : Nat :=
  let bl := ceilDiv64 (39 * m)
  let al_diag := ceilDiv64 (78 * m + 1)
  17 * k + 25 + (m - 1) * 215 + 25 + sdivCycles al_diag bl + 120 + (k - 1 - m) * swapMiStepCyc m + 25

/-! ## 1. Column Swap `swap_loop` (PC 115..129) -/

private lemma swap_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} {m r : Nat} (hm1 : 1 ≤ m) (hmk : m < k) (hr : r < k)
    {s : State}
    (hB_m1 : s.getMem (BitVec.ofNat 64 (bAddr k r (m - 1))) = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨m - 1, by omega⟩))
    (hB_m : s.getMem (BitVec.ofNat 64 (bAddr k r m)) = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨m, hmk⟩))
    (hpc : s.pc = pcAddr 115)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8))
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 m)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 (m - 1))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 r) :
    ∃ t : State,
      RunsLe regions s t 17 ∧
      t.pc = pcAddr 115 ∧
      RegsEqOutside [.x5, .x6, .x7, .x10, .x22, .x28] s t ∧
      MemEqOnScratch env s t ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 (bAddr k r (m - 1)) → a ≠ BitVec.ofNat 64 (bAddr k r m) →
        t.getMem a = s.getMem a) ∧
      t.getMem (BitVec.ofNat 64 (bAddr k r (m - 1))) = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨m, hmk⟩) ∧
      t.getMem (BitVec.ofNat 64 (bAddr k r m)) = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨m - 1, by omega⟩) ∧
      t.getReg .x22 = BitVec.ofNat 64 (r + 1) := by
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb := env.scratch_base_eq
  have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_115
    (by rw [hs6, hs1]; exact bge_lt_false (by omega) (by omega) hr)
  set s1 := s.setPC (pcAddr 116)
  have h1 := step_MUL (regions := regions) (s := s1) (by decide) rfl decode_116
  set s2 := (s1.setReg .x5 (s1.getReg .x22 * s1.getReg .x9)).setPC (pcAddr 117)
  have h2 := step_SLLI (regions := regions) (s := s2) (by decide) rfl decode_117
  set s3 := (s2.setReg .x5 (s2.getReg .x5 <<< (3 : Nat))).setPC (pcAddr 118)
  have h3 := step_ADD (regions := regions) (s := s3) (by decide) rfl decode_118
  set s4 := (s3.setReg .x5 (s3.getReg .x18 + s3.getReg .x5)).setPC (pcAddr 119)
  have h4 := step_SLLI (regions := regions) (s := s4) (by decide) rfl decode_119
  set s5 := (s4.setReg .x6 (s4.getReg .x21 <<< (3 : Nat))).setPC (pcAddr 120)
  have h5 := step_ADD (regions := regions) (s := s5) (by decide) rfl decode_120
  set s6 := (s5.setReg .x6 (s5.getReg .x5 + s5.getReg .x6)).setPC (pcAddr 121)
  have h6 := step_SLLI (regions := regions) (s := s6) (by decide) rfl decode_121
  set s7 := (s6.setReg .x7 (s6.getReg .x20 <<< (3 : Nat))).setPC (pcAddr 122)
  have h7 := step_ADD (regions := regions) (s := s7) (by decide) rfl decode_122
  set s8 := (s7.setReg .x7 (s7.getReg .x5 + s7.getReg .x7)).setPC (pcAddr 123)
  have hs8_x6 : s8.getReg .x6 = BitVec.ofNat 64 (bAddr k r (m - 1)) := by
    simp only [s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true,
      hs1, hs2, hs5, hs6]
    exact bAddr_calc hk8 hr (by omega)
  have hs8_x7 : s8.getReg .x7 = BitVec.ofNat 64 (bAddr k r m) := by
    simp only [s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true,
      hs1, hs2, hs4, hs6]
    exact bAddr_calc hk8 hr hmk
  have hk2 : k * k ≤ 64 := Nat.mul_le_mul hk8 hk8
  have hidx1 : r * k + (m - 1) < k * k := by
    have h1' : (r + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    have h2' : r * k + k = (r + 1) * k := by rw [Nat.succ_mul]
    omega
  have hidx2 : r * k + m < k * k := by
    have h1' : (r + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    have h2' : r * k + k = (r + 1) * k := by rw [Nat.succ_mul]
    omega
  have hacc1r := env.b_access hr (by omega : m - 1 < k) false
  have hacc2r := env.b_access hr hmk false
  have hacc1w := env.b_access hr (by omega : m - 1 < k) true
  have hacc2w := env.b_access hr hmk true
  have haddr1 : s8.getReg .x6 + signExtend12 0 = BitVec.ofNat 64 (bAddr k r (m - 1)) := by
    rw [hs8_x6]; exact addr_add_zero _ (by unfold bAddr DIMENSION_INPUT_BASE; omega)
  have h8 := step_LD (regions := regions) (s := s8) (by decide) rfl decode_123
    (by rw [haddr1]; exact hacc1r.2.1) (by rw [haddr1]; exact hacc1r.2.2.1) (by rw [haddr1]; exact hacc1r.2.2.2)
  set s9 := (s8.setReg .x28 (s8.getMem (s8.getReg .x6 + signExtend12 0))).setPC (pcAddr 124)
  have haddr2 : s9.getReg .x7 + signExtend12 0 = BitVec.ofNat 64 (bAddr k r m) := by
    simp only [s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs8_x7]
    exact addr_add_zero _ (by unfold bAddr DIMENSION_INPUT_BASE; omega)
  have h9 := step_LD (regions := regions) (s := s9) (by decide) rfl decode_124
    (by rw [haddr2]; exact hacc2r.2.1) (by rw [haddr2]; exact hacc2r.2.2.1) (by rw [haddr2]; exact hacc2r.2.2.2)
  set s10 := (s9.setReg .x10 (s9.getMem (s9.getReg .x7 + signExtend12 0))).setPC (pcAddr 125)
  have haddr1_10 : s10.getReg .x6 + signExtend12 0 = BitVec.ofNat 64 (bAddr k r (m - 1)) := by
    simp only [s10, s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs8_x6]
    exact addr_add_zero _ (by unfold bAddr DIMENSION_INPUT_BASE; omega)
  have h10 := step_SD (regions := regions) (s := s10) (by decide) rfl decode_125
    (by rw [haddr1_10]; exact hacc1w.2.1) (by rw [haddr1_10]; exact hacc1w.2.2.1) (by rw [haddr1_10]; exact hacc1w.2.2.2)
  set s11 := (s10.setMem (s10.getReg .x6 + signExtend12 0) (s10.getReg .x10)).setPC (pcAddr 126)
  have haddr2_11 : s11.getReg .x7 + signExtend12 0 = BitVec.ofNat 64 (bAddr k r m) := by
    simp only [s11, s10, s9, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hs8_x7]
    exact addr_add_zero _ (by unfold bAddr DIMENSION_INPUT_BASE; omega)
  have h11 := step_SD (regions := regions) (s := s11) (by decide) rfl decode_126
    (by rw [haddr2_11]; exact hacc2w.2.1) (by rw [haddr2_11]; exact hacc2w.2.2.1) (by rw [haddr2_11]; exact hacc2w.2.2.2)
  set s12 := (s11.setMem (s11.getReg .x7 + signExtend12 0) (s11.getReg .x28)).setPC (pcAddr 127)
  have h12 := step_ADDI (regions := regions) (s := s12) (by decide) rfl decode_127
  set s13 := (s12.setReg .x22 (s12.getReg .x22 + signExtend12 1)).setPC (pcAddr 128)
  have h13 := step_JAL (regions := regions) (s := s13) (target := 115) (by decide) (by decide) rfl decode_128 (by decide)
  set t := (s13.setReg .x0 (pcAddr 129)).setPC (pcAddr 115)
  have ht_eq : t = s13.setPC (pcAddr 115) := rfl
  have haddr_ne : BitVec.ofNat 64 (bAddr k r (m - 1)) ≠ BitVec.ofNat 64 (bAddr k r m) := by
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
    intro a hne1 hne2
    rw [ht_eq, getMem_setPC]
    simp only [s13, s12, getMem_setPC, getMem_setReg]
    rw [haddr2_11, getMem_setMem_ne _ _ hne2]
    simp only [s11, getMem_setPC, getMem_setReg]
    rw [haddr1_10, getMem_setMem_ne _ _ hne1]
    simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
  have hmem_scr : MemEqOnScratch env s t := by
    intro a ha
    apply hmem_ne
    · intro heq; have hnat : a.toNat = bAddr k r (m - 1) := by rw [heq]; exact hacc1w.1
      unfold bAddr at hnat; omega
    · intro heq; have hnat : a.toNat = bAddr k r m := by rw [heq]; exact hacc2w.1
      unfold bAddr at hnat; omega
  have hval1 : t.getMem (BitVec.ofNat 64 (bAddr k r (m - 1))) = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨m, hmk⟩) := by
    rw [ht_eq, getMem_setPC]
    simp only [s13, s12, getMem_setPC, getMem_setReg]
    rw [haddr2_11, getMem_setMem_ne _ _ haddr_ne]
    simp only [s11, getMem_setPC, getMem_setReg]
    rw [haddr1_10, getMem_setMem_self]
    simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, haddr2]
    simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]; exact hB_m
  have hval2 : t.getMem (BitVec.ofNat 64 (bAddr k r m)) = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨m - 1, by omega⟩) := by
    rw [ht_eq, getMem_setPC]
    simp only [s13, s12, getMem_setPC, getMem_setReg]
    rw [haddr2_11, getMem_setMem_self]
    simp only [s11, s10, s9, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, haddr1]
    simp only [s8, s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]; exact hB_m1
  have ht_x22 : t.getReg .x22 = BitVec.ofNat 64 (r + 1) := by
    simp only [ht_eq, getReg_setPC, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
      getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs6]
    exact bv_add_one (by omega)
  have hruns := ((((((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).trans h11).trans h12).trans h13
  exact ⟨t, hruns.weaken (by decide), rfl, hreg, hmem_scr, hmem_ne, hval1, hval2, ht_x22⟩

lemma swap_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} {m : Nat} (hm1 : 1 ≤ m) (hmk : m < k) :
    ∀ (rem : Nat), rem ≤ k → ∀ (s : State),
      (∀ (r c : Fin k), s.getMem (BitVec.ofNat 64 (bAddr k r.val c.val)) =
        BitVec.ofInt 64 (if r.val < k - rem then swapCols B ⟨m - 1, by omega⟩ ⟨m, hmk⟩ r c else B r c)) →
      s.pc = pcAddr 115 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) →
      s.getReg .x20 = BitVec.ofNat 64 m →
      s.getReg .x21 = BitVec.ofNat 64 (m - 1) →
      s.getReg .x22 = BitVec.ofNat 64 (k - rem) →
      ∃ t : State,
        RunsLe regions s t (17 * rem + 1) ∧
        t.pc = pcAddr 129 ∧
        RegsEqOutside [.x5, .x6, .x7, .x10, .x22, .x28] s t ∧
        MemEqOnScratch env s t ∧
        HoldsBasis t (swapCols B ⟨m - 1, by omega⟩ ⟨m, hmk⟩) := by
  intro rem
  induction rem with
  | zero =>
    intro _ s hB hpc hs1 _ _ _ hs6
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 129) (by decide) (by decide) hpc decode_115 (by decide)
      (by rw [hs6, hs1]; simp only [Nat.sub_zero]; exact bge_ge_true (by omega) (by omega) le_rfl)
    refine ⟨s.setPC (pcAddr 129), h0.weaken (by omega), rfl,
      (RegsEqOutside.refl _ _).setPC_right, MemEqOnScratch.refl env s, ?_⟩
    intro r c; have h1 := hB r c; simp only [Nat.sub_zero, r.isLt, ite_true] at h1; exact h1
  | succ rem' ih =>
    intro hrem s hB hpc hs1 hs2 hs4 hs5 hs6
    set r := k - (rem' + 1)
    have hr : r < k := by omega
    have hB1 : s.getMem (BitVec.ofNat 64 (bAddr k r (m - 1))) = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨m - 1, by omega⟩) := by
      have h := hB ⟨r, hr⟩ ⟨m - 1, by omega⟩; simp only [show ¬ (r < r) by omega, ite_false] at h; exact h
    have hB2 : s.getMem (BitVec.ofNat 64 (bAddr k r m)) = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨m, hmk⟩) := by
      have h := hB ⟨r, hr⟩ ⟨m, hmk⟩; simp only [show ¬ (r < r) by omega, ite_false] at h; exact h
    obtain ⟨s1, hstep, hpc1, hreg1, hscr1, hne1, hv1, hv2, hx22_1⟩ :=
      swap_step env hm1 hmk hr hB1 hB2 hpc hs1 hs2 hs4 hs5 hs6
    have hB_next : ∀ (r' c' : Fin k), s1.getMem (BitVec.ofNat 64 (bAddr k r'.val c'.val)) =
        BitVec.ofInt 64 (if r'.val < k - rem' then swapCols B ⟨m - 1, by omega⟩ ⟨m, hmk⟩ r' c' else B r' c') := by
      intro r' c'
      by_cases h1 : r'.val = r ∧ c'.val = m - 1
      · have hre : r' = ⟨r, hr⟩ := Fin.ext h1.1; have hce : c' = ⟨m - 1, by omega⟩ := Fin.ext h1.2
        rw [hre, hce, hv1, if_pos (by omega)]; simp [swapCols]
      · by_cases h2 : r'.val = r ∧ c'.val = m
        · have hre : r' = ⟨r, hr⟩ := Fin.ext h2.1; have hce : c' = ⟨m, hmk⟩ := Fin.ext h2.2
          rw [hre, hce, hv2, if_pos (by omega)]
          simp only [swapCols, show (⟨m, hmk⟩ : Fin k) ≠ ⟨m - 1, by omega⟩ by
            intro h; have := congrArg Fin.val h; dsimp at this; omega, ite_false, ite_true]
        · have haddr_ne1 : BitVec.ofNat 64 (bAddr k r'.val c'.val) ≠ BitVec.ofNat 64 (bAddr k r (m - 1)) := by
            have ha1 := (env.b_access r'.isLt c'.isLt false).1
            have ha2 := (env.b_access hr (by omega : m - 1 < k) false).1
            apply word_ne_of_toNat_ne; unfold bAddr; rw [ha1, ha2]
            have hne_idx : r'.val * k + c'.val ≠ r * k + (m - 1) := by
              intro heq
              have hq : (k * r'.val + c'.val) / k = (k * r + (m - 1)) / k := by
                rw [Nat.mul_comm k r'.val, Nat.mul_comm k r, heq]
              have hmod : (k * r'.val + c'.val) % k = (k * r + (m - 1)) % k := by
                rw [Nat.mul_comm k r'.val, Nat.mul_comm k r, heq]
              rw [Nat.mul_add_div env.hk0, Nat.div_eq_of_lt c'.isLt, Nat.add_zero,
                  Nat.mul_add_div env.hk0, Nat.div_eq_of_lt (by omega : m - 1 < k), Nat.add_zero] at hq
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt c'.isLt, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : m - 1 < k)] at hmod
              exact h1 ⟨hq, hmod⟩
            omega
          have haddr_ne2 : BitVec.ofNat 64 (bAddr k r'.val c'.val) ≠ BitVec.ofNat 64 (bAddr k r m) := by
            have ha1 := (env.b_access r'.isLt c'.isLt false).1
            have ha2 := (env.b_access hr hmk false).1
            apply word_ne_of_toNat_ne; unfold bAddr; rw [ha1, ha2]
            have hne_idx : r'.val * k + c'.val ≠ r * k + m := by
              intro heq
              have hq : (k * r'.val + c'.val) / k = (k * r + m) / k := by
                rw [Nat.mul_comm k r'.val, Nat.mul_comm k r, heq]
              have hmod : (k * r'.val + c'.val) % k = (k * r + m) % k := by
                rw [Nat.mul_comm k r'.val, Nat.mul_comm k r, heq]
              rw [Nat.mul_add_div env.hk0, Nat.div_eq_of_lt c'.isLt, Nat.add_zero,
                  Nat.mul_add_div env.hk0, Nat.div_eq_of_lt hmk, Nat.add_zero] at hq
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt c'.isLt, Nat.mul_add_mod, Nat.mod_eq_of_lt hmk] at hmod
              exact h2 ⟨hq, hmod⟩
            omega
          rw [hne1 _ haddr_ne1 haddr_ne2, hB r' c']
          by_cases hlt : r'.val < r
          · rw [if_pos hlt, if_pos (by omega)]
          · by_cases heq : r'.val = r
            · rw [if_neg (by omega), if_pos (by omega)]
              have hc1 : c' ≠ ⟨m - 1, by omega⟩ := fun hc => h1 ⟨heq, by subst hc; rfl⟩
              have hc2 : c' ≠ ⟨m, hmk⟩ := fun hc => h2 ⟨heq, by subst hc; rfl⟩
              simp [swapCols, hc1, hc2]
            · rw [if_neg (by omega), if_neg (by omega)]
    have hx22_1' : s1.getReg .x22 = BitVec.ofNat 64 (k - rem') := by
      rw [hx22_1]; exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨t, hrest, hpc_t, hreg_t, hscr_t, hBt⟩ :=
      ih (by omega) s1 hB_next hpc1 (by rw [hreg1 .x9 (by decide), hs1])
        (by rw [hreg1 .x18 (by decide), hs2]) (by rw [hreg1 .x20 (by decide), hs4])
        (by rw [hreg1 .x21 (by decide), hs5]) hx22_1'
    exact ⟨t, (hstep.trans hrest).weaken (by omega), hpc_t, hreg1.trans hreg_t, hscr1.trans hscr_t, hBt⟩

/-! ## 2. Prefix Row Swap `swap_mj_loop` (PC 130..154) -/

private lemma swap_mj_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {m j : Nat} (hm1 : 1 ≤ m) (hmk : m < k) (hjm : j < m - 1) {s : State}
    (hpc : s.pc = pcAddr 130)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 m)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 (m - 1))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 j) :
    ∃ t : State,
      RunsLe regions s t 215 ∧
      t.pc = pcAddr 130 ∧
      RegsEqOutside ClobLLL s t ∧
      MemEqOutsideSlots [tSlot regions.scratch.1 1, mSlot regions.scratch.1 (m - 1) j,
        mSlot regions.scratch.1 m j] s t ∧
      t.getReg .x21 = BitVec.ofNat 64 (m - 1) ∧
      t.getReg .x22 = BitVec.ofNat 64 (j + 1) ∧
      readBigS t (mSlot regions.scratch.1 (m - 1) j) = readBigS s (mSlot regions.scratch.1 m j) ∧
      readBigS t (mSlot regions.scratch.1 m j) = readBigS s (mSlot regions.scratch.1 (m - 1) j) := by
  set sb := regions.scratch.1
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb_lt := env.scratch_end_lt
  have htri1 := Bareiss.triIdx_lt_36 (show m - 1 < 8 by omega) (by omega : j ≤ m - 1)
  have htri2 := Bareiss.triIdx_lt_36 (show m < 8 by omega) (by omega : j ≤ m)
  -- PC 130..136: T1 := copy(M[m-1, j])
  have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_130
    (by rw [hs6, hs5]; exact bge_lt_false (by omega) (by omega) hjm)
  set s1 := s.setPC (pcAddr 131)
  have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_131
  set s2 := (s1.setReg .x10 (s1.getReg .x8 + signExtend12 72)).setPC (pcAddr 132)
  have hs2_s0 : s2.getReg .x8 = BitVec.ofNat 64 sb := by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs0]
  have hs2_s4 : s2.getReg .x20 = BitVec.ofNat 64 m := by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4]
  have hs2_x21 : s2.getReg .x21 = BitVec.ofNat 64 (m - 1) := by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5]
  have hs2_x22 : s2.getReg .x22 = BitVec.ofNat 64 j := by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6]
  have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 (tSlot sb 1) := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs0]
    unfold tSlot; exact addr_add_imm (base := sb) (off := 72) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)
  obtain ⟨s3, hm1', hpc3, hreg3, hmem3, hs3_x11⟩ :=
    step_call_m_addr env (pc0 := 132) (i := m - 1) (j := j) (by decide) (by omega) (by omega) (by decide) (by decide)
      rfl decode_132 decode_133 decode_134 decode_135 (by decide) hs2_s0 hs2_x21 hs2_x22
  have h2 := step_JAL (regions := regions) (s := s3) (target := PC_bi_copy) (by decide) (by decide) hpc3 decode_136 (by decide)
  set s4 := (s3.setReg .x1 (pcAddr 137)).setPC (pcAddr PC_bi_copy)
  have hpre1 := ((h0.trans h1).trans hm1').trans h2
  have hreg_s4 : RegsEqOutside ClobLLL s s4 := by
    intro r hr
    have h1' : r ≠ .x1 := fun h => hr (by subst h; decide)
    have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    simp only [s4, getReg_setPC, getReg_setReg_ne _ _ h1']
    rw [(hreg3.mono (by decide)) r hr]
    simp only [s2, s1, getReg_setPC, getReg_setReg_ne _ _ h10']
  have hmem_s4 : MemEq s s4 := fun a =>
    (show s4.getMem a = s3.getMem a from rfl).trans ((hmem3 a).trans (show s2.getMem a = s.getMem a from rfl))
  obtain ⟨s5, hcp1, hpc5, hreg5, hmem5, _, hval_t1⟩ :=
    bi_copy_spec env (s := s4) (valid_tSlot env (idx := 1) (by decide)) (valid_mSlot env (i := m - 1) (j := j) (by omega) (by omega))
      (SlotAliasOrDisj.ofDisj (tSlot_disj_mSlot (by decide))) (retIdx := 137) (by decide) rfl
      (by simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg3 .x10 (by decide), hs2_x10])
      (by simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs3_x11])
  -- PC 137..145: M[m-1, j] := copy(M[m, j])
  have hs5_s0 : s5.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg5 .x8 (by decide), hreg_s4 .x8 (by decide), hs0]
  have hs5_s4 : s5.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg5 .x20 (by decide), hreg_s4 .x20 (by decide), hs4]
  have hs5_x21 : s5.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg5 .x21 (by decide)]; simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg3 .x21 (by decide), hs2_x21]
  have hs5_x22 : s5.getReg .x22 = BitVec.ofNat 64 j := by
    rw [hreg5 .x22 (by decide)]; simp only [s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg3 .x22 (by decide), hs2_x22]
  obtain ⟨s6, hm2, hpc6, hreg6, hmem6, hs6_x10⟩ :=
    step_call_m_addr env (pc0 := 137) (i := m - 1) (j := j) (by decide) (by omega) (by omega) (by decide) (by decide)
      hpc5 decode_137 decode_138 decode_139 decode_140 (by decide) hs5_s0 hs5_x21 hs5_x22
  obtain ⟨s7, hm3, hpc7, hreg7, hmem7, hs7_x11⟩ :=
    step_call_m_addr env (pc0 := 141) (i := m) (j := j) (by decide) (by omega) (by omega) (by decide) (by decide)
      hpc6 decode_141 decode_142 decode_143 decode_144 (by decide)
      (by rw [hreg6 .x8 (by decide), hs5_s0]) (by rw [hreg6 .x20 (by decide), hs5_s4]) (by rw [hreg6 .x22 (by decide), hs5_x22])
  have h3 := step_JAL (regions := regions) (s := s7) (target := PC_bi_copy) (by decide) (by decide) hpc7 decode_145 (by decide)
  set s8 := (s7.setReg .x1 (pcAddr 146)).setPC (pcAddr PC_bi_copy)
  have hpre2 := (hm2.trans hm3).trans h3
  have hreg_s58 : RegsEqOutside ClobLLL s5 s8 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide)
    simp only [s8, getReg_setPC, getReg_setReg_ne _ _ h1']
    rw [(hreg7.mono (by decide)) r hr]; exact (hreg6.mono (by decide)) r hr
  have hmem_s58 : MemEq s5 s8 := fun a =>
    (show s8.getMem a = s7.getMem a from rfl).trans ((hmem7 a).trans (hmem6 a))
  obtain ⟨s9, hcp2, hpc9, hreg9, hmem9, _, hval_m1j⟩ :=
    bi_copy_spec env (s := s8) (valid_mSlot env (i := m - 1) (j := j) (by omega) (by omega))
      (valid_mSlot env (i := m) (j := j) (by omega) (by omega))
      (SlotAliasOrDisj.ofDisj (mSlot_disj_mSlot (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))))
      (retIdx := 146) (by decide) rfl
      (by simp only [s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg7 .x10 (by decide), hs6_x10])
      (by simp only [s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs7_x11])
  -- PC 146..151: M[m, j] := copy(T1)
  have hs9_s0 : s9.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg9 .x8 (by decide), hreg_s58 .x8 (by decide), hs5_s0]
  have hs9_s4 : s9.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg9 .x20 (by decide), hreg_s58 .x20 (by decide), hs5_s4]
  have hs9_x21 : s9.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg9 .x21 (by decide)]; simp only [s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg7 .x21 (by decide), hreg6 .x21 (by decide), hs5_x21]
  have hs9_x22 : s9.getReg .x22 = BitVec.ofNat 64 j := by
    rw [hreg9 .x22 (by decide)]; simp only [s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg7 .x22 (by decide), hreg6 .x22 (by decide), hs5_x22]
  obtain ⟨s10, hm4, hpc10, hreg10, hmem10, hs10_x10⟩ :=
    step_call_m_addr env (pc0 := 146) (i := m) (j := j) (by decide) (by omega) (by omega) (by decide) (by decide)
      hpc9 decode_146 decode_147 decode_148 decode_149 (by decide) hs9_s0 hs9_s4 hs9_x22
  have h4 := step_ADDI (regions := regions) (s := s10) (by decide) hpc10 decode_150
  set s11 := (s10.setReg .x11 (s10.getReg .x8 + signExtend12 72)).setPC (pcAddr 151)
  have h5 := step_JAL (regions := regions) (s := s11) (target := PC_bi_copy) (by decide) (by decide) rfl decode_151 (by decide)
  set s12 := (s11.setReg .x1 (pcAddr 152)).setPC (pcAddr PC_bi_copy)
  have hpre3 := (hm4.trans h4).trans h5
  have hreg_s912 : RegsEqOutside ClobLLL s9 s12 := by
    intro r hr
    have h1' : r ≠ .x1 := fun h => hr (by subst h; decide)
    have h11' : r ≠ .x11 := fun h => hr (by subst h; decide)
    simp only [s12, s11, getReg_setPC, getReg_setReg_ne _ _ h1', getReg_setReg_ne _ _ h11']
    exact (hreg10.mono (by decide)) r hr
  have hmem_s912 : MemEq s9 s12 := fun a =>
    (show s12.getMem a = s10.getMem a from rfl).trans (hmem10 a)
  obtain ⟨s13, hcp3, hpc13, hreg13, hmem13, _, hval_mj⟩ :=
    bi_copy_spec env (s := s12) (valid_mSlot env (i := m) (j := j) (by omega) (by omega))
      (valid_tSlot env (idx := 1) (by decide))
      (SlotAliasOrDisj.ofDisj (tSlot_disj_mSlot (by decide)).symm) (retIdx := 152) (by decide) rfl
      (by simp only [s12, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_x10])
      (by simp only [s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
          rw [hreg10 .x8 (by decide), hs9_s0]
          unfold tSlot; exact addr_add_imm (base := sb) (off := 72) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide))
  -- PC 152..153: j := j + 1, JAL 130
  have h6 := step_ADDI (regions := regions) (s := s13) (by decide) hpc13 decode_152
  set s14 := (s13.setReg .x22 (s13.getReg .x22 + signExtend12 1)).setPC (pcAddr 153)
  have h7 := step_JAL (regions := regions) (s := s14) (target := 130) (by decide) (by decide) rfl decode_153 (by decide)
  set t := (s14.setReg .x0 (pcAddr 154)).setPC (pcAddr 130)
  have ht_eq : t = s14.setPC (pcAddr 130) := rfl
  have hreg_all : RegsEqOutside ClobLLL s t := by
    have h1' := ((((hreg_s4.trans (hreg5.mono ClobLeaf_sub_LLL)).trans hreg_s58).trans
      (hreg9.mono ClobLeaf_sub_LLL)).trans hreg_s912).trans (hreg13.mono ClobLeaf_sub_LLL)
    intro r hr; have h22' : r ≠ .x22 := fun h => hr (by subst h; decide)
    simp only [ht_eq, s14, getReg_setPC, getReg_setReg_ne _ _ h22']; exact h1' r hr
  have hmem_all : MemEqOutsideSlots [tSlot sb 1, mSlot sb (m - 1) j, mSlot sb m j] s t := by
    have hm_a : MemEqOutsideSlots [tSlot sb 1, mSlot sb (m - 1) j, mSlot sb m j] s s5 :=
      (MemEqOutsideSlots.ofMemEq hmem_s4).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem5)
    have hm_b : MemEqOutsideSlots [tSlot sb 1, mSlot sb (m - 1) j, mSlot sb m j] s5 s9 :=
      (MemEqOutsideSlots.ofMemEq hmem_s58).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem9)
    have hm_c : MemEqOutsideSlots [tSlot sb 1, mSlot sb (m - 1) j, mSlot sb m j] s9 s13 :=
      (MemEqOutsideSlots.ofMemEq hmem_s912).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem13)
    exact ((hm_a.trans hm_b).trans hm_c).trans (MemEqOutsideSlots.ofMemEq fun _ => by simp only [ht_eq, s14, getMem_setPC, getMem_setReg])
  have hs13_x21 : s13.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg13 .x21 (by decide)]; simp only [s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg10 .x21 (by decide), hs9_x21]
  have hs13_x22 : s13.getReg .x22 = BitVec.ofNat 64 j := by
    rw [hreg13 .x22 (by decide)]; simp only [s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg10 .x22 (by decide), hs9_x22]
  have hv_m1j : readBigS t (mSlot sb (m - 1) j) = readBigS s (mSlot sb m j) := by
    have h1' : readBigS t (mSlot sb (m - 1) j) = readBigS s13 (mSlot sb (m - 1) j) := rfl
    rw [h1',
        readBigS_frame (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb_lt; omega)
          (mSlot_disj_mSlot (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))) hmem13,
        readBigS_eq_of_limbs fun _ _ => hmem_s912 _, hval_m1j,
        readBigS_eq_of_limbs fun _ _ => hmem_s58 _,
        readBigS_frame (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb_lt; omega)
          (tSlot_disj_mSlot (by decide)).symm hmem5,
        readBigS_eq_of_limbs fun _ _ => hmem_s4 _]
  have hv_mj : readBigS t (mSlot sb m j) = readBigS s (mSlot sb (m - 1) j) := by
    have h1' : readBigS t (mSlot sb m j) = readBigS s13 (mSlot sb m j) := rfl
    rw [h1', hval_mj,
        readBigS_eq_of_limbs fun _ _ => hmem_s912 _,
        readBigS_frame (by unfold tSlot SCRATCH_BYTES at *; omega) (tSlot_disj_mSlot (by decide)) hmem9,
        readBigS_eq_of_limbs fun _ _ => hmem_s58 _, hval_t1,
        readBigS_eq_of_limbs fun _ _ => hmem_s4 _]
  have hruns := (((((((hpre1.trans hcp1).trans hpre2).trans hcp2).trans hpre3).trans hcp3).trans h6).trans h7)
  exact ⟨t, hruns.weaken (by decide), rfl, hreg_all, hmem_all,
    by simp only [ht_eq, s14, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs13_x21],
    by simp only [ht_eq, s14, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs13_x22]; exact bv_add_one (by omega),
    hv_m1j, hv_mj⟩

private lemma swap_mj_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {m : Nat} (hm1 : 1 ≤ m) (hmk : m < k) :
    ∀ (rem : Nat), rem ≤ m - 1 → ∀ (s : State),
      s.pc = pcAddr 130 →
      s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 →
      s.getReg .x20 = BitVec.ofNat 64 m →
      s.getReg .x21 = BitVec.ofNat 64 (m - 1) →
      s.getReg .x22 = BitVec.ofNat 64 (m - 1 - rem) →
      ∃ t : State,
        RunsLe regions s t (215 * rem + 1) ∧
        t.pc = pcAddr 154 ∧
        RegsEqOutside ClobLLL s t ∧
        (∀ a : Word, (a.toNat < regions.scratch.1 + 72 ∨
          (regions.scratch.1 + 144 ≤ a.toNat ∧ a.toNat < regions.scratch.1 + 504)) → t.getMem a = s.getMem a) ∧
        t.getReg .x21 = BitVec.ofNat 64 (m - 1) ∧
        (∀ i l : Fin k, l.val ≤ i.val →
          ((i.val ≠ m - 1 ∧ i.val ≠ m) ∨ l.val < m - 1 - rem ∨ m - 1 ≤ l.val) →
          readBigS t (mSlot regions.scratch.1 i.val l.val) = readBigS s (mSlot regions.scratch.1 i.val l.val)) ∧
        (∀ j : Fin k, m - 1 - rem ≤ j.val → j.val < m - 1 →
          readBigS t (mSlot regions.scratch.1 (m - 1) j.val) = readBigS s (mSlot regions.scratch.1 m j.val) ∧
          readBigS t (mSlot regions.scratch.1 m j.val) = readBigS s (mSlot regions.scratch.1 (m - 1) j.val)) := by
  intro rem
  induction rem with
  | zero =>
    intro _ s hpc _ _ hs5 hs6
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 154) (by decide) (by decide) hpc decode_130 (by decide)
      (by rw [hs6, hs5]; simp only [Nat.sub_zero]; exact bge_ge_true (by omega) (by omega) le_rfl)
    exact ⟨s.setPC (pcAddr 154), h0.weaken (by omega), rfl, (RegsEqOutside.refl _ _).setPC_right,
      fun _ _ => rfl, by simp only [getReg_setPC, hs5], fun _ _ _ _ => rfl, fun _ h1 h2 => by omega⟩
  | succ rem' ih =>
    intro hrem s hpc hs0 hs4 hs5 hs6
    set sb := regions.scratch.1
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have hsb_lt := env.scratch_end_lt
    set j := m - 1 - (rem' + 1)
    have hjm : j < m - 1 := by omega
    obtain ⟨s1, hstep, hpc1, hreg1, hmem1, hx21_1, hx22_1, hvm1, hvm⟩ :=
      swap_mj_step env hm1 hmk hjm hpc hs0 hs4 hs5 hs6
    have hx22_1' : s1.getReg .x22 = BitVec.ofNat 64 (m - 1 - rem') := by
      rw [hx22_1]; exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨t, hrest, hpc_t, hreg_t, hpres_low_t, hx21_t, hpres_m_t, hswap_t⟩ :=
      ih (by omega) s1 hpc1 (by rw [hreg1 .x8 (by decide), hs0]) (by rw [hreg1 .x20 (by decide), hs4]) hx21_1 hx22_1'
    have hpres_low1 : ∀ a : Word, (a.toNat < sb + 72 ∨ (sb + 144 ≤ a.toNat ∧ a.toNat < sb + 504)) →
        s1.getMem a = s.getMem a := by
      intro a ha
      apply hmem1
      intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · unfold tSlot; rcases ha with h | ⟨h1, h2⟩ <;> omega
      · rw [mSlot_eq]; rcases ha with h | ⟨h1, h2⟩ <;> omega
      · rw [mSlot_eq]; rcases ha with h | ⟨h1, h2⟩ <;> omega
    have hframe1 : ∀ i l : Fin k, l.val ≤ i.val →
        ((i.val ≠ m - 1 ∧ i.val ≠ m) ∨ l.val ≠ j) →
        readBigS s1 (mSlot sb i.val l.val) = readBigS s (mSlot sb i.val l.val) := by
      intro i l hli hcond
      have htri := Bareiss.triIdx_lt_36 (show i.val < 8 by omega) hli
      exact readBigS_frame_slots (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb_lt; omega)
        (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl
            · exact (tSlot_disj_mSlot (by decide)).symm
            · exact mSlot_disj_mSlot (by omega) hli (by omega) (by omega) (by rcases hcond with ⟨h1, _⟩ | h; exact Or.inl h1; exact Or.inr h)
            · exact mSlot_disj_mSlot (by omega) hli (by omega) (by omega) (by rcases hcond with ⟨_, h2⟩ | h; exact Or.inl h2; exact Or.inr h))
        hmem1
    refine ⟨t, (hstep.trans hrest).weaken (by omega), hpc_t, hreg1.trans hreg_t,
      fun a ha => (hpres_low_t a ha).trans (hpres_low1 a ha), hx21_t, ?_, ?_⟩
    · intro i l hli hcond
      have hcond_t : (i.val ≠ m - 1 ∧ i.val ≠ m) ∨ l.val < m - 1 - rem' ∨ m - 1 ≤ l.val := by
        rcases hcond with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr h)
      have hcond_1 : (i.val ≠ m - 1 ∧ i.val ≠ m) ∨ l.val ≠ j := by
        rcases hcond with h | h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
      rw [hpres_m_t i l hli hcond_t, hframe1 i l hli hcond_1]
    · intro j' hj'1 hj'2
      by_cases heq : j'.val = j
      · rw [heq]
        have h1' := hpres_m_t ⟨m - 1, by omega⟩ ⟨j, by omega⟩ (by dsimp; omega) (Or.inr (Or.inl (by dsimp; omega)))
        have h2' := hpres_m_t ⟨m, hmk⟩ ⟨j, by omega⟩ (by dsimp; omega) (Or.inr (Or.inl (by dsimp; omega)))
        exact ⟨h1'.trans hvm1, h2'.trans hvm⟩
      · obtain ⟨ha, hb⟩ := hswap_t j' (by omega) hj'2
        rw [ha, hb,
            hframe1 ⟨m, hmk⟩ j' (by dsimp; omega) (Or.inr heq),
            hframe1 ⟨m - 1, by omega⟩ j' (by dsimp; omega) (Or.inr heq)]
        exact ⟨rfl, rfl⟩

/-! ## 3. Diagonal Update `D_{m-1}` (PC 154..167) -/

private lemma swap_d_update {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    {m : Nat} (hm1 : 1 ≤ m) (hmk : m < k)
    (hsr : 2 * |bareissFinal B ⟨m, hmk⟩ ⟨m - 1, by omega⟩| ≤ gramDet B m)
    {s : State}
    (hpc : s.pc = pcAddr 154)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 m)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 (m - 1))
    (ht0 : readBigS s (tSlot regions.scratch.1 0) =
      gramDet B (m + 1) * gramDet B (m - 1) + (bareissFinal B ⟨m, hmk⟩ ⟨m - 1, by omega⟩) ^ 2)
    (hm1m1 : readBigS s (mSlot regions.scratch.1 (m - 1) (m - 1)) = gramDet B m) :
    ∃ t : State,
      RunsLe regions s t (sdivCycles (ceilDiv64 (78 * m + 1)) (ceilDiv64 (39 * m)) + 100) ∧
      t.pc = pcAddr 167 ∧
      RegsEqOutside ClobLLL s t ∧
      MemEqOutsideSlots [tSlot regions.scratch.1 2, mSlot regions.scratch.1 (m - 1) (m - 1),
        tSlot regions.scratch.1 5, tSlot regions.scratch.1 6] s t ∧
      t.getReg .x21 = BitVec.ofNat 64 (m - 1) ∧
      readBigS t (tSlot regions.scratch.1 2) = gramDet B m ∧
      readBigS t (mSlot regions.scratch.1 (m - 1) (m - 1)) =
        bareissFinal (swapCols B ⟨m - 1, by omega⟩ ⟨m, hmk⟩) ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩ := by
  set sb := regions.scratch.1
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb_lt := env.scratch_end_lt
  set mf : Fin k := ⟨m, hmk⟩
  set m1f : Fin k := ⟨m - 1, by omega⟩
  set B' := swapCols B m1f mf
  have hlov := lovasz_fits9 hk8 B hdet hgs hm1 hmk hsr
  have hupd := (bareissFinal_swapCols_update B hdet hm1 hmk).2.2.1
  -- PC 154..159: T2 := copy(M[m-1, m-1])
  have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_154
  set s1 := (s.setReg .x10 (s.getReg .x8 + signExtend12 144)).setPC (pcAddr 155)
  have hs1_s0 : s1.getReg .x8 = BitVec.ofNat 64 sb := by simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs0]
  have hs1_x21 : s1.getReg .x21 = BitVec.ofNat 64 (m - 1) := by simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5]
  have hs1_x10 : s1.getReg .x10 = BitVec.ofNat 64 (tSlot sb 2) := by
    simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs0]
    unfold tSlot; exact addr_add_imm (base := sb) (off := 144) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)
  obtain ⟨s2, hm_m1, hpc2, hreg2, hmem2, hs2_x11⟩ :=
    step_call_m_addr env (pc0 := 155) (i := m - 1) (j := m - 1) (by decide) (by omega) le_rfl (by decide) (by decide)
      rfl decode_155 decode_156 decode_157 decode_158 (by decide) hs1_s0 hs1_x21 hs1_x21
  have h1 := step_JAL (regions := regions) (s := s2) (target := PC_bi_copy) (by decide) (by decide) hpc2 decode_159 (by decide)
  set s3 := (s2.setReg .x1 (pcAddr 160)).setPC (pcAddr PC_bi_copy)
  have hpre1 := (h0.trans hm_m1).trans h1
  have hreg_s3 : RegsEqOutside ClobLLL s s3 := by
    intro r hr
    have h1' : r ≠ .x1 := fun h => hr (by subst h; decide)
    have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    simp only [s3, getReg_setPC, getReg_setReg_ne _ _ h1']
    rw [(hreg2.mono (by decide)) r hr]; simp only [s1, getReg_setPC, getReg_setReg_ne _ _ h10']
  have hmem_s3 : MemEq s s3 := fun a =>
    (show s3.getMem a = s2.getMem a from rfl).trans ((hmem2 a).trans (show s1.getMem a = s.getMem a from rfl))
  obtain ⟨s4, hcp, hpc4, hreg4, hmem4, _, ht2_4⟩ :=
    bi_copy_spec env (s := s3) (valid_tSlot env (idx := 2) (by decide)) (valid_mSlot env (i := m - 1) (j := m - 1) (by omega) le_rfl)
      (SlotAliasOrDisj.ofDisj (tSlot_disj_mSlot (by decide))) (retIdx := 160) (by decide) rfl
      (by simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg2 .x10 (by decide), hs1_x10])
      (by simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs2_x11])
  have ht2_4_val : readBigS s4 (tSlot sb 2) = gramDet B m := by
    rw [ht2_4, readBigS_eq_of_limbs fun _ _ => hmem_s3 _, hm1m1]
  -- PC 160..166: M[m-1, m-1] := bi_sdiv_exact(T0, T2)
  have hs4_s0 : s4.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg4 .x8 (by decide), hreg_s3 .x8 (by decide), hs0]
  have hs4_x21 : s4.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg4 .x21 (by decide)]; simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg2 .x21 (by decide), hs1_x21]
  obtain ⟨s5, hm_dst, hpc5, hreg5, hmem5, hs5_x10⟩ :=
    step_call_m_addr env (pc0 := 160) (i := m - 1) (j := m - 1) (by decide) (by omega) le_rfl (by decide) (by decide)
      hpc4 decode_160 decode_161 decode_162 decode_163 (by decide) hs4_s0 hs4_x21 hs4_x21
  have h2 := step_ADDI (regions := regions) (s := s5) (by decide) hpc5 decode_164
  set s6 := (s5.setReg .x11 (s5.getReg .x8 + signExtend12 0)).setPC (pcAddr 165)
  have h3 := step_ADDI (regions := regions) (s := s6) (by decide) rfl decode_165
  set s7 := (s6.setReg .x12 (s6.getReg .x8 + signExtend12 144)).setPC (pcAddr 166)
  have h4 := step_JAL (regions := regions) (s := s7) (target := PC_bi_sdiv_exact) (by decide) (by decide) rfl decode_166 (by decide)
  set s8 := (s7.setReg .x4 (pcAddr 167)).setPC (pcAddr PC_bi_sdiv_exact)
  have hpre2 := ((hm_dst.trans h2).trans h3).trans h4
  have hreg_s48 : RegsEqOutside ClobLLL s4 s8 := by
    intro r hr
    have h4' : r ≠ .x4 := fun h => hr (by subst h; decide)
    have h11' : r ≠ .x11 := fun h => hr (by subst h; decide)
    have h12' : r ≠ .x12 := fun h => hr (by subst h; decide)
    simp only [s8, s7, s6, getReg_setPC, getReg_setReg_ne _ _ h4', getReg_setReg_ne _ _ h12', getReg_setReg_ne _ _ h11']
    exact (hreg5.mono (by decide)) r hr
  have hmem_s48 : MemEq s4 s8 := fun a =>
    (show s8.getMem a = s5.getMem a from rfl).trans (hmem5 a)
  have hs8_s0 : s8.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg_s48 .x8 (by decide), hs4_s0]
  have hs8_x10 : s8.getReg .x10 = BitVec.ofNat 64 (mSlot sb (m - 1) (m - 1)) := by
    simp only [s8, s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5_x10]; rfl
  have hs8_x11 : s8.getReg .x11 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s8, s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    rw [hreg5 .x8 (by decide), hs4_s0]; unfold tSlot; simp only [mul_zero, Nat.add_zero]
    exact addr_add_zero sb (by unfold SCRATCH_BYTES at hsb_lt; omega)
  have hs8_x12 : s8.getReg .x12 = BitVec.ofNat 64 (tSlot sb 2) := by
    simp only [s8, s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    rw [hreg5 .x8 (by decide), hs4_s0]
    unfold tSlot; exact addr_add_imm (base := sb) (off := 144) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)
  have ht0_8 : readBigS s8 (tSlot sb 0) =
      gramDet B (m + 1) * gramDet B (m - 1) + bareissFinal B mf m1f * bareissFinal B mf m1f := by
    rw [readBigS_eq_of_limbs fun _ _ => hmem_s48 _,
        readBigS_frame (by unfold tSlot SCRATCH_BYTES at *; omega) (tSlot_disj_tSlot (by decide)) hmem4,
        readBigS_eq_of_limbs fun _ _ => hmem_s3 _, ht0, sq]
  have ht2_8 : readBigS s8 (tSlot sb 2) = gramDet B m :=
    (readBigS_eq_of_limbs fun _ _ => hmem_s48 _).trans ht2_4_val
  have hDpos : 0 < readBigS s8 (tSlot sb 2) := by rw [ht2_8]; exact gramDet_pos B hdet (by omega)
  have hDlt : readBigS s8 (tSlot sb 2) < (2 : Int) ^ (64 * ceilDiv64 (39 * m)) := by
    rw [ht2_8]
    exact lt_of_lt_of_le hlov.2.2.2.2.2.2.2 (pow_le_pow_right₀ (by norm_num) (le_mul_ceilDiv64 _))
  have hNlt : |readBigS s8 (tSlot sb 0)| < (2 : Int) ^ (64 * ceilDiv64 (78 * m + 1)) := by
    rw [ht0_8]
    exact lt_of_lt_of_le hlov.2.2.2.2.2.2.1 (pow_le_pow_right₀ (by norm_num) (le_mul_ceilDiv64 _))
  have hNfit : Fits9 (-readBigS s8 (tSlot sb 0)) := by
    rw [ht0_8]
    have h547 : |gramDet B (m + 1) * gramDet B (m - 1) + bareissFinal B mf m1f * bareissFinal B mf m1f| < (2 : Int) ^ 547 :=
      lt_of_lt_of_le hlov.2.2.2.2.2.2.1 (pow_le_pow_right₀ (by norm_num) (by omega))
    exact fits9_of_abs_lt_pow (e := 547) (by decide) (by rw [abs_neg]; exact h547)
  have hdvd : readBigS s8 (tSlot sb 2) ∣ readBigS s8 (tSlot sb 0) := by
    rw [ht2_8, ht0_8]; exact ⟨bareissFinal B' m1f m1f, hupd.symm⟩
  obtain ⟨t, hsdiv, hpc_t, hreg_t, hmem_t, hval_t⟩ :=
    bi_sdiv_exact_spec env (s := s8) (valid_mSlot env (i := m - 1) (j := m - 1) (by omega) le_rfl)
      (valid_tSlot env (idx := 0) (by decide)) (valid_tSlot env (idx := 2) (by decide))
      (tSlot_disj_mSlot (by decide)).symm (tSlot_disj_mSlot (by decide)).symm
      (tSlot_disj_mSlot (idx := 5) (by decide)).symm (tSlot_disj_mSlot (idx := 6) (by decide)).symm
      (tSlot_disj_tSlot (i1 := 0) (i2 := 5) (by decide)) (tSlot_disj_tSlot (i1 := 0) (i2 := 6) (by decide))
      (tSlot_disj_tSlot (i1 := 2) (i2 := 5) (by decide)) (tSlot_disj_tSlot (i1 := 2) (i2 := 6) (by decide))
      (one_le_ceilDiv64 (by omega)) (ceilDiv64_le_9 (by omega))
      (one_le_ceilDiv64 (by omega)) (ceilDiv64_le_9 (by omega))
      (retIdx := 167) (by decide) hDpos hDlt hNlt hNfit hdvd rfl
      (by simp only [s8, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      hs8_s0 hs8_x10 hs8_x11 hs8_x12
  have hmem_all : MemEqOutsideSlots [tSlot sb 2, mSlot sb (m - 1) (m - 1), tSlot sb 5, tSlot sb 6] s t := by
    have hm1 : MemEqOutsideSlots [tSlot sb 2, mSlot sb (m - 1) (m - 1), tSlot sb 5, tSlot sb 6] s s4 :=
      (MemEqOutsideSlots.ofMemEq hmem_s3).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem4)
    have hm2 : MemEqOutsideSlots [tSlot sb 2, mSlot sb (m - 1) (m - 1), tSlot sb 5, tSlot sb 6] s4 t :=
      (MemEqOutsideSlots.ofMemEq hmem_s48).trans (hmem_t.mono (by
        intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
        rcases hb with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl (by unfold tSlot; rfl)))
        · exact Or.inr (Or.inr (Or.inr (by unfold tSlot; rfl)))))
    exact hm1.trans hm2
  have ht2_t : readBigS t (tSlot sb 2) = gramDet B m := by
    rw [readBigS_frame_slots (by unfold tSlot SCRATCH_BYTES at *; omega)
      (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl
          · exact tSlot_disj_mSlot (by decide)
          · exact tSlot_disj_tSlot (i1 := 2) (i2 := 5) (by decide)
          · exact tSlot_disj_tSlot (i1 := 2) (i2 := 6) (by decide)) hmem_t,
      ht2_8]
  have hval_m1 : readBigS t (mSlot sb (m - 1) (m - 1)) = bareissFinal B' m1f m1f := by
    rw [hval_t, ht0_8, ht2_8, ← hupd, Int.mul_ediv_cancel_left _ (ne_of_gt (gramDet_pos B hdet (by omega)))]
  have ht_x21 : t.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg_t .x21 (by decide)]; simp only [s8, s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg5 .x21 (by decide), hs4_x21]
  have hruns := (((hpre1.trans hcp).trans hpre2).trans hsdiv)
  exact ⟨t, hruns.weaken (by omega), hpc_t,
    ((hreg_s3.trans (hreg4.mono ClobLeaf_sub_LLL)).trans hreg_s48).trans (hreg_t.mono ClobSdiv_sub_LLL),
    hmem_all, ht_x21, ht2_t, hval_m1⟩

/-! ## 4. Suffix Column Update `swap_mi_loop` (PC 168..239) -/

private lemma swap_mi_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hcol : ∀ l : Fin k, normSq (col B l) < (2 : ℝ) ^ 41)
    {m i : Nat} (hm1 : 1 ≤ m) (hmi : m < i) (hik : i < k)
    (hsr : 2 * |bareissFinal B ⟨m, by omega⟩ ⟨m - 1, by omega⟩| ≤ gramDet B m)
    {s : State}
    (hpc : s.pc = pcAddr 168)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 m)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 (m - 1))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 i)
    (ht2 : readBigS s (tSlot regions.scratch.1 2) = gramDet B m)
    (ht4 : readBigS s (tSlot regions.scratch.1 4) = 1)
    (hdprev : m > 1 → readBigS s (mSlot regions.scratch.1 (m - 2) (m - 2)) = gramDet B (m - 1))
    (hlam : readBigS s (mSlot regions.scratch.1 m (m - 1)) = bareissFinal B ⟨m, by omega⟩ ⟨m - 1, by omega⟩)
    (hdm : readBigS s (mSlot regions.scratch.1 m m) = gramDet B (m + 1))
    (him1 : readBigS s (mSlot regions.scratch.1 i (m - 1)) = bareissFinal B ⟨i, hik⟩ ⟨m - 1, by omega⟩)
    (him : readBigS s (mSlot regions.scratch.1 i m) = bareissFinal B ⟨i, hik⟩ ⟨m, by omega⟩) :
    ∃ t : State,
      RunsLe regions s t (swapMiStepCyc m) ∧
      t.pc = pcAddr 168 ∧
      RegsEqOutside ClobLLL s t ∧
      MemEqOutsideSlots [tSlot regions.scratch.1 0, tSlot regions.scratch.1 1, tSlot regions.scratch.1 3,
        tSlot regions.scratch.1 5, tSlot regions.scratch.1 6,
        mSlot regions.scratch.1 i (m - 1), mSlot regions.scratch.1 i m] s t ∧
      t.getReg .x21 = BitVec.ofNat 64 (m - 1) ∧
      t.getReg .x22 = BitVec.ofNat 64 (i + 1) ∧
      readBigS t (mSlot regions.scratch.1 i (m - 1)) =
        bareissFinal (swapCols B ⟨m - 1, by omega⟩ ⟨m, by omega⟩) ⟨i, hik⟩ ⟨m - 1, by omega⟩ ∧
      readBigS t (mSlot regions.scratch.1 i m) =
        bareissFinal (swapCols B ⟨m - 1, by omega⟩ ⟨m, by omega⟩) ⟨i, hik⟩ ⟨m, by omega⟩ := by
  set sb := regions.scratch.1
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb_lt := env.scratch_end_lt
  have hmk : m < k := by omega
  set m1f : Fin k := ⟨m - 1, by omega⟩
  set mf : Fin k := ⟨m, hmk⟩
  set ifin : Fin k := ⟨i, hik⟩
  set B' := swapCols B m1f mf
  set dprev := gramDet B (m - 1)
  set dm1 := gramDet B m
  set dm := gramDet B (m + 1)
  set lam := bareissFinal B mf m1f
  set a := bareissFinal B ifin m1f
  set b := bareissFinal B ifin mf
  obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6, hnum1_lt, hnum2_lt⟩ :=
    swap_update_fits9 hk8 B hdet hgs hcol hm1 hmk hsr (i := ifin) hmi
  obtain ⟨hupd1, hupd2⟩ := (bareissFinal_swapCols_update B hdet hm1 hmk).2.2.2.2.2.1 ifin hmi
  -- PC 168: BGE x22, x9, 284 (not taken)
  have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_168
    (by rw [hs6, hs1]; exact bge_lt_false (by omega) (by omega) hik)
  set s1 := s.setPC (pcAddr 169)
  -- PC 169..177: select dprevAddr into x11
  set dprevAddr := if m = 1 then tSlot sb 4 else mSlot sb (m - 2) (m - 2)
  have hdprev_valid : ValidSlot regions dprevAddr := by
    dsimp only [dprevAddr]; split
    · exact valid_tSlot env (by decide)
    · exact valid_mSlot env (by omega) le_rfl
  have hdprev_disj_t0 : SlotDisj (tSlot sb 0) dprevAddr := by
    dsimp only [dprevAddr]; split
    · exact tSlot_disj_tSlot (by decide)
    · exact tSlot_disj_mSlot (by decide)
  have hdprev_val : readBigS s dprevAddr = dprev := by
    dsimp only [dprevAddr, dprev]; split
    · rename_i hm1'; subst hm1'; rw [ht4, gramDet_zero]
    · rename_i hm1'; exact hdprev (by omega)
  have hsel : ∃ s2 : State,
      RunsLe regions s1 s2 20 ∧
      s2.pc = pcAddr 178 ∧
      RegsEqOutside [.x5, .x6, .x7, .x11, .x23, .x28] s1 s2 ∧
      MemEq s1 s2 ∧
      s2.getReg .x11 = BitVec.ofNat 64 dprevAddr := by
    have ha' := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_169
    set u1 := (s1.setReg .x5 (s1.getReg .x0 + signExtend12 1)).setPC (pcAddr 170)
    have hu1_x5 : u1.getReg .x5 = BitVec.ofNat 64 1 := by
      simp only [u1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
    have hu1_s4 : u1.getReg .x20 = BitVec.ofNat 64 m := by simp only [u1, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4]
    have hu1_s0 : u1.getReg .x8 = BitVec.ofNat 64 sb := by simp only [u1, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs0]
    by_cases hm_eq : m = 1
    · have hb' := step_BEQ_taken (regions := regions) (s := u1) (target := 177) (by decide) (by decide) rfl decode_170 (by decide)
        (by rw [hu1_s4, hu1_x5, hm_eq])
      set u2 := u1.setPC (pcAddr 177)
      have hc' := step_ADDI (regions := regions) (s := u2) (by decide) rfl decode_177
      set u3 := (u2.setReg .x11 (u2.getReg .x8 + signExtend12 288)).setPC (pcAddr 178)
      refine ⟨u3, ((ha'.trans hb').trans hc').weaken (by decide), rfl, ?_,
        fun _ => by simp only [u3, u2, u1, getMem_setPC, getMem_setReg], ?_⟩
      · intro r hr
        have h5' : r ≠ .x5 := fun h => hr (by subst h; decide)
        have h11' : r ≠ .x11 := fun h => hr (by subst h; decide)
        simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h5']
      · simp only [u3, u2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hu1_s0, dprevAddr, hm_eq, ite_true]
        unfold tSlot; exact addr_add_imm (base := sb) (off := 288) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)
    · have hbne : u1.getReg .x20 ≠ u1.getReg .x5 := by
        rw [hu1_s4, hu1_x5]; intro hc
        have := congrArg BitVec.toNat hc
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide)] at this
        exact hm_eq this
      have hb' := step_BEQ_notTaken (regions := regions) (s := u1) (by decide) rfl decode_170 hbne
      set u2 := u1.setPC (pcAddr 171)
      have hc' := step_ADDI (regions := regions) (s := u2) (by decide) rfl decode_171
      set u3 := (u2.setReg .x23 (u2.getReg .x20 + signExtend12 (-2))).setPC (pcAddr 172)
      have hu3_x23 : u3.getReg .x23 = BitVec.ofNat 64 (m - 2) := by
        simp only [u3, u2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hu1_s4]
        apply BitVec.eq_of_toNat_eq
        have hm2 : (signExtend12 (-2 : BitVec 12)).toNat = 2 ^ 64 - 2 := by decide
        rw [BitVec.toNat_add, hm2, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show m - 2 < 2 ^ 64 by omega)]
        omega
      have hu3_s0 : u3.getReg .x8 = BitVec.ofNat 64 sb := by simp only [u3, u2, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hu1_s0]
      obtain ⟨u4, hm_m2, hpc4, hreg4, hmem4, hu4_x11⟩ :=
        step_call_m_addr env (pc0 := 172) (i := m - 2) (j := m - 2) (by decide) (by omega) le_rfl (by decide) (by decide)
          rfl decode_172 decode_173 decode_174 decode_175 (by decide) hu3_s0 hu3_x23 hu3_x23
      have hd' := step_JAL (regions := regions) (s := u4) (target := 178) (by decide) (by decide) hpc4 decode_176 (by decide)
      set u5 := (u4.setReg .x0 (pcAddr 177)).setPC (pcAddr 178)
      have hu5_eq : u5 = u4.setPC (pcAddr 178) := rfl
      refine ⟨u5, (((ha'.trans hb').trans hc').trans hm_m2).trans hd' |>.weaken (by decide), rfl, ?_,
        fun a => (show u5.getMem a = u4.getMem a from rfl).trans ((hmem4 a).trans (show u3.getMem a = s1.getMem a from rfl)), ?_⟩
      · intro r hr
        have h5' : r ≠ .x5 := fun h => hr (by subst h; decide)
        have h23' : r ≠ .x23 := fun h => hr (by subst h; decide)
        rw [hu5_eq, getReg_setPC, hreg4 r (fun h => hr (by simp at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide))]
        simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ne _ _ h23', getReg_setReg_ne _ _ h5']
      · rw [hu5_eq, getReg_setPC, hu4_x11]; simp only [dprevAddr, hm_eq, ite_false]; rfl
  obtain ⟨s2, hsel_run, hpc2, hreg2, hmem2, hs2_x11⟩ := hsel
  have hs2_s0 : s2.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg2 .x8 (by decide)]; exact hs0
  have hs2_s4 : s2.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg2 .x20 (by decide)]; exact hs4
  have hs2_x21 : s2.getReg .x21 = BitVec.ofNat 64 (m - 1) := by rw [hreg2 .x21 (by decide)]; exact hs5
  have hs2_x22 : s2.getReg .x22 = BitVec.ofNat 64 i := by rw [hreg2 .x22 (by decide)]; exact hs6
  -- PC 178..183: T0 := dprev * M[i, m]
  have h1 := step_ADDI (regions := regions) (s := s2) (by decide) hpc2 decode_178
  set s3 := (s2.setReg .x10 (s2.getReg .x8 + signExtend12 0)).setPC (pcAddr 179)
  have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs2_s0]
    unfold tSlot; simp only [mul_zero, Nat.add_zero]; exact addr_add_zero sb (by unfold SCRATCH_BYTES at hsb_lt; omega)
  obtain ⟨s4, hm_im1, hpc4, hreg4, hmem4, hs4_x12⟩ :=
    step_call_m_addr env (s := s3) (pc0 := 179) (i := i) (j := m) (by decide) (by omega) (by omega) (by decide) (by decide)
      rfl decode_179 decode_180 decode_181 decode_182 (by decide)
      (by simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs2_s0, sb])
      (by simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs2_x22])
      (by simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs2_s4])
  have h2 := step_JAL (regions := regions) (s := s4) (target := PC_bi_mul) (by decide) (by decide) hpc4 decode_183 (by decide)
  set s5 := (s4.setReg .x1 (pcAddr 184)).setPC (pcAddr PC_bi_mul)
  have hpre1 := ((h0.trans hsel_run).trans h1).trans hm_im1 |>.trans h2
  have hreg_s5 : RegsEqOutside ClobLLL s s5 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide); have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    simp only [s5, getReg_setPC, getReg_setReg_ne _ _ h1']; rw [(hreg4.mono (by decide)) r hr]
    simp only [s3, getReg_setPC, getReg_setReg_ne _ _ h10']; exact (hreg2.mono (by decide)) r hr
  have hmem_s5 : MemEq s s5 := fun a =>
    (show s5.getMem a = s4.getMem a from rfl).trans ((hmem4 a).trans ((show s3.getMem a = s2.getMem a from rfl).trans (hmem2 a)))
  obtain ⟨s6, hmul1, hpc6, hreg6, hmem6, ht0_6_u⟩ :=
    bi_mul_spec env (s := s5) (valid_tSlot env (idx := 0) (by decide)) hdprev_valid (valid_mSlot env (i := i) (j := m) (by omega) (by omega))
      hdprev_disj_t0 (tSlot_disj_mSlot (by decide)) (retIdx := 184) (by decide) rfl
      (by simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg4 .x10 (by decide), hs3_x10])
      (by simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg4 .x11 (by decide)]; simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs2_x11])
      (by simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_x12])
  have ht0_6 : readBigS s6 (tSlot sb 0) = dprev * b := by
    have ha' : readBigS s5 dprevAddr = dprev := (readBigS_eq_of_limbs fun _ _ => hmem_s5 _).trans hdprev_val
    have hb' : readBigS s5 (mSlot sb i m) = b := (readBigS_eq_of_limbs fun _ _ => hmem_s5 _).trans him
    rw [bi_mul_signed ht0_6_u (by rw [ha', hb']; exact hf1), ha', hb']
  -- PC 184..193: T1 := lam * M[i, m-1]
  have hs6_s0 : s6.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg6 .x8 (by decide), hreg_s5 .x8 (by decide), hs0]
  have hs6_s4 : s6.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg6 .x20 (by decide), hreg_s5 .x20 (by decide), hs4]
  have hs6_x21 : s6.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg6 .x21 (by decide)]; simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg4 .x21 (by decide)]; simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs2_x21]
  have hs6_x22 : s6.getReg .x22 = BitVec.ofNat 64 i := by
    rw [hreg6 .x22 (by decide)]; simp only [s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg4 .x22 (by decide)]; simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs2_x22]
  have h3 := step_ADDI (regions := regions) (s := s6) (by decide) hpc6 decode_184
  set s7 := (s6.setReg .x10 (s6.getReg .x8 + signExtend12 72)).setPC (pcAddr 185)
  have hs7_x10 : s7.getReg .x10 = BitVec.ofNat 64 (tSlot sb 1) := by
    simp only [s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs6_s0]
    unfold tSlot; exact addr_add_imm (base := sb) (off := 72) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)
  obtain ⟨s8, hm_lam1, hpc8, hreg8, hmem8, hs8_x11⟩ :=
    step_call_m_addr env (s := s7) (pc0 := 185) (i := m) (j := m - 1) (by decide) (by omega) (by omega) (by decide) (by decide)
      rfl decode_185 decode_186 decode_187 decode_188 (by decide)
      (by simp only [s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_s0, sb])
      (by simp only [s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_s4])
      (by simp only [s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_x21])
  obtain ⟨s9, hm_im1_1, hpc9, hreg9, hmem9, hs9_x12⟩ :=
    step_call_m_addr env (pc0 := 189) (i := i) (j := m - 1) (by decide) (by omega) (by omega) (by decide) (by decide)
      hpc8 decode_189 decode_190 decode_191 decode_192 (by decide)
      (by rw [hreg8 .x8 (by decide)]; simp only [s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_s0, sb])
      (by rw [hreg8 .x22 (by decide)]; simp only [s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_x22])
      (by rw [hreg8 .x21 (by decide)]; simp only [s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_x21])
  have h4 := step_JAL (regions := regions) (s := s9) (target := PC_bi_mul) (by decide) (by decide) hpc9 decode_193 (by decide)
  set s10 := (s9.setReg .x1 (pcAddr 194)).setPC (pcAddr PC_bi_mul)
  have hpre2 := ((h3.trans hm_lam1).trans hm_im1_1).trans h4
  have hreg_s610 : RegsEqOutside ClobLLL s6 s10 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide); have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    simp only [s10, getReg_setPC, getReg_setReg_ne _ _ h1']; rw [(hreg9.mono (by decide)) r hr, (hreg8.mono (by decide)) r hr]
    simp only [s7, getReg_setPC, getReg_setReg_ne _ _ h10']
  have hmem_s610 : MemEq s6 s10 := fun a =>
    (show s10.getMem a = s9.getMem a from rfl).trans ((hmem9 a).trans ((hmem8 a).trans (show s7.getMem a = s6.getMem a from rfl)))
  obtain ⟨s11, hmul2, hpc11, hreg11, hmem11, ht1_11_u⟩ :=
    bi_mul_spec env (s := s10) (valid_tSlot env (idx := 1) (by decide))
      (valid_mSlot env (i := m) (j := m - 1) (by omega) (by omega))
      (valid_mSlot env (i := i) (j := m - 1) (by omega) (by omega))
      (tSlot_disj_mSlot (by decide)) (tSlot_disj_mSlot (by decide)) (retIdx := 194) (by decide) rfl
      (by simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg9 .x10 (by decide), hreg8 .x10 (by decide), hs7_x10])
      (by simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg9 .x11 (by decide), hs8_x11])
      (by simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_x12])
  have htri_lam := Bareiss.triIdx_lt_36 (show m < 8 by omega) (by omega : m - 1 ≤ m)
  have htri_im1 := Bareiss.triIdx_lt_36 (show i < 8 by omega) (by omega : m - 1 ≤ i)
  have htri_im := Bareiss.triIdx_lt_36 (show i < 8 by omega) (by omega : m ≤ i)
  have htri_mm := Bareiss.triIdx_lt_36 (show m < 8 by omega) le_rfl
  have ht1_11 : readBigS s11 (tSlot sb 1) = lam * a := by
    have ha' : readBigS s10 (mSlot sb m (m - 1)) = lam := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s610 _,
          readBigS_frame (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb_lt; omega) (tSlot_disj_mSlot (by decide)).symm hmem6,
          readBigS_eq_of_limbs fun _ _ => hmem_s5 _, hlam]
    have hb' : readBigS s10 (mSlot sb i (m - 1)) = a := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s610 _,
          readBigS_frame (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb_lt; omega) (tSlot_disj_mSlot (by decide)).symm hmem6,
          readBigS_eq_of_limbs fun _ _ => hmem_s5 _, him1]
    rw [bi_mul_signed ht1_11_u (by rw [ha', hb']; exact hf2), ha', hb']
  -- PC 194..197: T0 := T0 + T1 (= num1)
  have hs11_s0 : s11.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg11 .x8 (by decide), hreg_s610 .x8 (by decide), hs6_s0]
  have hs11_s4 : s11.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg11 .x20 (by decide), hreg_s610 .x20 (by decide), hs6_s4]
  have hs11_x21 : s11.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg11 .x21 (by decide)]; simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg9 .x21 (by decide), hreg8 .x21 (by decide)]; simp only [s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_x21]
  have hs11_x22 : s11.getReg .x22 = BitVec.ofNat 64 i := by
    rw [hreg11 .x22 (by decide)]; simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg9 .x22 (by decide), hreg8 .x22 (by decide)]; simp only [s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_x22]
  have h5 := step_ADDI (regions := regions) (s := s11) (by decide) hpc11 decode_194
  set s12 := (s11.setReg .x10 (s11.getReg .x8 + signExtend12 0)).setPC (pcAddr 195)
  have h6 := step_ADDI (regions := regions) (s := s12) (by decide) rfl decode_195
  set s13 := (s12.setReg .x11 (s12.getReg .x10 + signExtend12 0)).setPC (pcAddr 196)
  have h7 := step_ADDI (regions := regions) (s := s13) (by decide) rfl decode_196
  set s14 := (s13.setReg .x12 (s13.getReg .x8 + signExtend12 72)).setPC (pcAddr 197)
  have h8 := step_JAL (regions := regions) (s := s14) (target := PC_bi_add) (by decide) (by decide) rfl decode_197 (by decide)
  set s15 := (s14.setReg .x1 (pcAddr 198)).setPC (pcAddr PC_bi_add)
  have hpre3 := ((h5.trans h6).trans h7).trans h8
  have hreg_s1115 : RegsEqOutside ClobLLL s11 s15 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide); have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11' : r ≠ .x11 := fun h => hr (by subst h; decide); have h12' : r ≠ .x12 := fun h => hr (by subst h; decide)
    simp only [s15, s14, s13, s12, getReg_setPC, getReg_setReg_ne _ _ h1', getReg_setReg_ne _ _ h12', getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h10']
  have hmem_s1115 : MemEq s11 s15 := fun _ => by simp only [s15, s14, s13, s12, getMem_setPC, getMem_setReg]
  have hs12_x10 : s12.getReg .x10 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s12, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs11_s0]
    unfold tSlot; simp only [mul_zero, Nat.add_zero]; exact addr_add_zero sb (by unfold SCRATCH_BYTES at hsb_lt; omega)
  obtain ⟨s16, hadd1, hpc16, hreg16, hmem16, ht0_16_u⟩ :=
    bi_add_spec env (s := s15) (valid_tSlot env (idx := 0) (by decide)) (valid_tSlot env (idx := 0) (by decide))
      (valid_tSlot env (idx := 1) (by decide)) (SlotAliasOrDisj.refl _) (SlotAliasOrDisj.ofDisj (tSlot_disj_tSlot (by decide)))
      (retIdx := 198) (by decide) rfl
      (by simp only [s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s15, s14, s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs12_x10, sb])
      (by simp only [s15, s14, s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs12_x10]; exact addr_add_zero _ (by unfold tSlot SCRATCH_BYTES at *; omega))
      (by simp only [s15, s14, s13, s12, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs11_s0]; unfold tSlot; exact addr_add_imm (base := sb) (off := 72) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide))
  have ht0_16 : readBigS s16 (tSlot sb 0) = dprev * b + lam * a := by
    have ha' : readBigS s15 (tSlot sb 0) = dprev * b := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s1115 _,
          readBigS_frame (by unfold tSlot SCRATCH_BYTES at *; omega) (tSlot_disj_tSlot (by decide)) hmem11,
          readBigS_eq_of_limbs fun _ _ => hmem_s610 _, ht0_6]
    have hb' : readBigS s15 (tSlot sb 1) = lam * a :=
      (readBigS_eq_of_limbs fun _ _ => hmem_s1115 _).trans ht1_11
    rw [bi_add_signed ht0_16_u (by rw [ha', hb']; exact hf3), ha', hb']
  have hmem_s16 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1] s s16 := by
    have hm1 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1] s s6 :=
      (MemEqOutsideSlots.ofMemEq hmem_s5).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem6)
    have hm2 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1] s6 s11 :=
      (MemEqOutsideSlots.ofMemEq hmem_s610).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem11)
    have hm3 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1] s11 s16 :=
      (MemEqOutsideSlots.ofMemEq hmem_s1115).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem16)
    exact (hm1.trans hm2).trans hm3
  -- PC 198..207: T3 := dm * M[i, m-1]
  have hs16_s0 : s16.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg16 .x8 (by decide), hreg_s1115 .x8 (by decide), hs11_s0]
  have hs16_s4 : s16.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg16 .x20 (by decide), hreg_s1115 .x20 (by decide), hs11_s4]
  have hs16_x21 : s16.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg16 .x21 (by decide)]; simp only [s15, s14, s13, s12, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs11_x21]
  have hs16_x22 : s16.getReg .x22 = BitVec.ofNat 64 i := by
    rw [hreg16 .x22 (by decide)]; simp only [s15, s14, s13, s12, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs11_x22]
  have h9 := step_ADDI (regions := regions) (s := s16) (by decide) hpc16 decode_198
  set s17 := (s16.setReg .x10 (s16.getReg .x8 + signExtend12 216)).setPC (pcAddr 199)
  have hs17_x10 : s17.getReg .x10 = BitVec.ofNat 64 (tSlot sb 3) := by
    simp only [s17, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs16_s0]
    unfold tSlot; exact addr_add_imm (base := sb) (off := 216) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)
  obtain ⟨s18, hm_mm, hpc18, hreg18, hmem18, hs18_x11⟩ :=
    step_call_m_addr env (s := s17) (pc0 := 199) (i := m) (j := m) (by decide) (by omega) le_rfl (by decide) (by decide)
      rfl decode_199 decode_200 decode_201 decode_202 (by decide)
      (by simp only [s17, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs16_s0, sb])
      (by simp only [s17, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs16_s4])
      (by simp only [s17, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs16_s4])
  obtain ⟨s19, hm_im1_2, hpc19, hreg19, hmem19, hs19_x12⟩ :=
    step_call_m_addr env (pc0 := 203) (i := i) (j := m - 1) (by decide) (by omega) (by omega) (by decide) (by decide)
      hpc18 decode_203 decode_204 decode_205 decode_206 (by decide)
      (by rw [hreg18 .x8 (by decide)]; simp only [s17, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs16_s0, sb])
      (by rw [hreg18 .x22 (by decide)]; simp only [s17, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs16_x22])
      (by rw [hreg18 .x21 (by decide)]; simp only [s17, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs16_x21])
  have h10 := step_JAL (regions := regions) (s := s19) (target := PC_bi_mul) (by decide) (by decide) hpc19 decode_207 (by decide)
  set s20 := (s19.setReg .x1 (pcAddr 208)).setPC (pcAddr PC_bi_mul)
  have hpre4 := ((h9.trans hm_mm).trans hm_im1_2).trans h10
  have hreg_s1620 : RegsEqOutside ClobLLL s16 s20 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide); have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    simp only [s20, getReg_setPC, getReg_setReg_ne _ _ h1']; rw [(hreg19.mono (by decide)) r hr, (hreg18.mono (by decide)) r hr]
    simp only [s17, getReg_setPC, getReg_setReg_ne _ _ h10']
  have hmem_s1620 : MemEq s16 s20 := fun a =>
    (show s20.getMem a = s19.getMem a from rfl).trans ((hmem19 a).trans ((hmem18 a).trans (show s17.getMem a = s16.getMem a from rfl)))
  obtain ⟨s21, hmul3, hpc21, hreg21, hmem21, ht3_21_u⟩ :=
    bi_mul_spec env (s := s20) (valid_tSlot env (idx := 3) (by decide))
      (valid_mSlot env (i := m) (j := m) (by omega) le_rfl)
      (valid_mSlot env (i := i) (j := m - 1) (by omega) (by omega))
      (tSlot_disj_mSlot (by decide)) (tSlot_disj_mSlot (by decide)) (retIdx := 208) (by decide) rfl
      (by simp only [s20, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s20, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg19 .x10 (by decide), hreg18 .x10 (by decide), hs17_x10])
      (by simp only [s20, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg19 .x11 (by decide), hs18_x11])
      (by simp only [s20, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs19_x12])
  have ht3_21 : readBigS s21 (tSlot sb 3) = dm * a := by
    have ha' : readBigS s20 (mSlot sb m m) = dm := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s1620 _,
          readBigS_frame_slots (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb_lt; omega)
            (fun b hb => by simp at hb; rcases hb with rfl | rfl <;> exact (tSlot_disj_mSlot (by decide)).symm) hmem_s16,
          hdm]
    have hb' : readBigS s20 (mSlot sb i (m - 1)) = a := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s1620 _,
          readBigS_frame_slots (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb_lt; omega)
            (fun b hb => by simp at hb; rcases hb with rfl | rfl <;> exact (tSlot_disj_mSlot (by decide)).symm) hmem_s16,
          him1]
    rw [bi_mul_signed ht3_21_u (by rw [ha', hb']; exact hf4), ha', hb']
  -- PC 208..217: T1 := lam * M[i, m]
  have hs21_s0 : s21.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg21 .x8 (by decide), hreg_s1620 .x8 (by decide), hs16_s0]
  have hs21_s4 : s21.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg21 .x20 (by decide), hreg_s1620 .x20 (by decide), hs16_s4]
  have hs21_x21 : s21.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg21 .x21 (by decide)]; simp only [s20, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg19 .x21 (by decide), hreg18 .x21 (by decide)]; simp only [s17, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs16_x21]
  have hs21_x22 : s21.getReg .x22 = BitVec.ofNat 64 i := by
    rw [hreg21 .x22 (by decide)]; simp only [s20, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg19 .x22 (by decide), hreg18 .x22 (by decide)]; simp only [s17, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs16_x22]
  have h11 := step_ADDI (regions := regions) (s := s21) (by decide) hpc21 decode_208
  set s22 := (s21.setReg .x10 (s21.getReg .x8 + signExtend12 72)).setPC (pcAddr 209)
  have hs22_x10 : s22.getReg .x10 = BitVec.ofNat 64 (tSlot sb 1) := by
    simp only [s22, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs21_s0]
    unfold tSlot; exact addr_add_imm (base := sb) (off := 72) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)
  obtain ⟨s23, hm_lam2, hpc23, hreg23, hmem23, hs23_x11⟩ :=
    step_call_m_addr env (s := s22) (pc0 := 209) (i := m) (j := m - 1) (by decide) (by omega) (by omega) (by decide) (by decide)
      rfl decode_209 decode_210 decode_211 decode_212 (by decide)
      (by simp only [s22, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs21_s0, sb])
      (by simp only [s22, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs21_s4])
      (by simp only [s22, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs21_x21])
  obtain ⟨s24, hm_im2, hpc24, hreg24, hmem24, hs24_x12⟩ :=
    step_call_m_addr env (pc0 := 213) (i := i) (j := m) (by decide) (by omega) (by omega) (by decide) (by decide)
      hpc23 decode_213 decode_214 decode_215 decode_216 (by decide)
      (by rw [hreg23 .x8 (by decide)]; simp only [s22, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs21_s0, sb])
      (by rw [hreg23 .x22 (by decide)]; simp only [s22, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs21_x22])
      (by rw [hreg23 .x20 (by decide)]; simp only [s22, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs21_s4])
  have h12 := step_JAL (regions := regions) (s := s24) (target := PC_bi_mul) (by decide) (by decide) hpc24 decode_217 (by decide)
  set s25 := (s24.setReg .x1 (pcAddr 218)).setPC (pcAddr PC_bi_mul)
  have hpre5 := ((h11.trans hm_lam2).trans hm_im2).trans h12
  have hreg_s2125 : RegsEqOutside ClobLLL s21 s25 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide); have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    simp only [s25, getReg_setPC, getReg_setReg_ne _ _ h1']; rw [(hreg24.mono (by decide)) r hr, (hreg23.mono (by decide)) r hr]
    simp only [s22, getReg_setPC, getReg_setReg_ne _ _ h10']
  have hmem_s2125 : MemEq s21 s25 := fun a =>
    (show s25.getMem a = s24.getMem a from rfl).trans ((hmem24 a).trans ((hmem23 a).trans (show s22.getMem a = s21.getMem a from rfl)))
  obtain ⟨s26, hmul4, hpc26, hreg26, hmem26, ht1_26_u⟩ :=
    bi_mul_spec env (s := s25) (valid_tSlot env (idx := 1) (by decide))
      (valid_mSlot env (i := m) (j := m - 1) (by omega) (by omega))
      (valid_mSlot env (i := i) (j := m) (by omega) (by omega))
      (tSlot_disj_mSlot (by decide)) (tSlot_disj_mSlot (by decide)) (retIdx := 218) (by decide) rfl
      (by simp only [s25, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s25, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg24 .x10 (by decide), hreg23 .x10 (by decide), hs22_x10])
      (by simp only [s25, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg24 .x11 (by decide), hs23_x11])
      (by simp only [s25, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs24_x12])
  have hmem_s21 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1, tSlot sb 3] s s21 :=
    (hmem_s16.mono (by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))).trans
      ((MemEqOutsideSlots.ofMemEq hmem_s1620).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem21))
  have ht1_26 : readBigS s26 (tSlot sb 1) = lam * b := by
    have ha' : readBigS s25 (mSlot sb m (m - 1)) = lam := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s2125 _,
          readBigS_frame_slots (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb_lt; omega)
            (fun b hb => by simp at hb; rcases hb with rfl | rfl | rfl <;> exact (tSlot_disj_mSlot (by decide)).symm) hmem_s21,
          hlam]
    have hb' : readBigS s25 (mSlot sb i m) = b := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s2125 _,
          readBigS_frame_slots (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb_lt; omega)
            (fun b hb => by simp at hb; rcases hb with rfl | rfl | rfl <;> exact (tSlot_disj_mSlot (by decide)).symm) hmem_s21,
          him]
    rw [bi_mul_signed ht1_26_u (by rw [ha', hb']; exact hf5), ha', hb']
  -- PC 218..222: T3 := T3 - T1 (= num2)
  have hs26_s0 : s26.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg26 .x8 (by decide), hreg_s2125 .x8 (by decide), hs21_s0]
  have hs26_s4 : s26.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg26 .x20 (by decide), hreg_s2125 .x20 (by decide), hs21_s4]
  have hs26_x21 : s26.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg26 .x21 (by decide)]; simp only [s25, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg24 .x21 (by decide), hreg23 .x21 (by decide)]; simp only [s22, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs21_x21]
  have hs26_x22 : s26.getReg .x22 = BitVec.ofNat 64 i := by
    rw [hreg26 .x22 (by decide)]; simp only [s25, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg24 .x22 (by decide), hreg23 .x22 (by decide)]; simp only [s22, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs21_x22]
  have h13 := step_ADDI (regions := regions) (s := s26) (by decide) hpc26 decode_218
  set s27 := (s26.setReg .x10 (s26.getReg .x8 + signExtend12 216)).setPC (pcAddr 219)
  have h14 := step_ADDI (regions := regions) (s := s27) (by decide) rfl decode_219
  set s28 := (s27.setReg .x11 (s27.getReg .x10 + signExtend12 0)).setPC (pcAddr 220)
  have h15 := step_ADDI (regions := regions) (s := s28) (by decide) rfl decode_220
  set s29 := (s28.setReg .x12 (s28.getReg .x8 + signExtend12 72)).setPC (pcAddr 221)
  have h16 := step_ADDI (regions := regions) (s := s29) (by decide) rfl decode_221
  set s30 := (s29.setReg .x13 (s29.getReg .x0 + signExtend12 72)).setPC (pcAddr 222)
  have h17 := step_JAL (regions := regions) (s := s30) (target := PC_bi_sub_n) (by decide) (by decide) rfl decode_222 (by decide)
  set s31 := (s30.setReg .x1 (pcAddr 223)).setPC (pcAddr PC_bi_sub_n)
  have hpre6 := (((h13.trans h14).trans h15).trans h16).trans h17
  have hreg_s2631 : RegsEqOutside ClobLLL s26 s31 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide); have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11' : r ≠ .x11 := fun h => hr (by subst h; decide); have h12' : r ≠ .x12 := fun h => hr (by subst h; decide)
    have h13' : r ≠ .x13 := fun h => hr (by subst h; decide)
    simp only [s31, s30, s29, s28, s27, getReg_setPC, getReg_setReg_ne _ _ h1', getReg_setReg_ne _ _ h13',
      getReg_setReg_ne _ _ h12', getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h10']
  have hmem_s2631 : MemEq s26 s31 := fun _ => by simp only [s31, s30, s29, s28, s27, getMem_setPC, getMem_setReg]
  have hs27_x10 : s27.getReg .x10 = BitVec.ofNat 64 (tSlot sb 3) := by
    simp only [s27, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs26_s0]
    unfold tSlot; exact addr_add_imm (base := sb) (off := 216) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)
  obtain ⟨s32, hsub, hpc32, hreg32, hmem32, ht3_32_u⟩ :=
    bi_sub_spec env (s := s31) (valid_tSlot env (idx := 3) (by decide)) (valid_tSlot env (idx := 3) (by decide))
      (valid_tSlot env (idx := 1) (by decide)) (SlotAliasOrDisj.refl _) (SlotAliasOrDisj.ofDisj (tSlot_disj_tSlot (by decide)))
      (retIdx := 223) (by decide) rfl
      (by simp only [s31, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by simp only [s31, s30, s29, s28, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs27_x10, sb])
      (by simp only [s31, s30, s29, s28, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs27_x10]; exact addr_add_zero _ (by unfold tSlot SCRATCH_BYTES at *; omega))
      (by simp only [s31, s30, s29, s28, s27, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs26_s0]; unfold tSlot; exact addr_add_imm (base := sb) (off := 72) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide))
      (by simp only [s31, s30, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
  have ht3_32 : readBigS s32 (tSlot sb 3) = dm * a - lam * b := by
    have ha' : readBigS s31 (tSlot sb 3) = dm * a := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s2631 _,
          readBigS_frame (by unfold tSlot SCRATCH_BYTES at *; omega) (tSlot_disj_tSlot (by decide)) hmem26,
          readBigS_eq_of_limbs fun _ _ => hmem_s2125 _, ht3_21]
    have hb' : readBigS s31 (tSlot sb 1) = lam * b := (readBigS_eq_of_limbs fun _ _ => hmem_s2631 _).trans ht1_26
    rw [bi_sub_signed ht3_32_u (by rw [ha', hb']; exact hf6), ha', hb']
  have hmem_s32 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1, tSlot sb 3] s s32 :=
    (hmem_s21.trans ((MemEqOutsideSlots.ofMemEq hmem_s2125).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem26))).trans
      ((MemEqOutsideSlots.ofMemEq hmem_s2631).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem32))
  have ht0_32 : readBigS s32 (tSlot sb 0) = dprev * b + lam * a := by
    have hmem_1632 : MemEqOutsideSlots [tSlot sb 1, tSlot sb 3] s16 s32 := by
      have hm1 : MemEqOutsideSlots [tSlot sb 1, tSlot sb 3] s16 s21 :=
        (MemEqOutsideSlots.ofMemEq hmem_s1620).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem21)
      have hm2 : MemEqOutsideSlots [tSlot sb 1, tSlot sb 3] s21 s26 :=
        (MemEqOutsideSlots.ofMemEq hmem_s2125).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem26)
      have hm3 : MemEqOutsideSlots [tSlot sb 1, tSlot sb 3] s26 s32 :=
        (MemEqOutsideSlots.ofMemEq hmem_s2631).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem32)
      exact (hm1.trans hm2).trans hm3
    rw [readBigS_frame_slots (by unfold tSlot SCRATCH_BYTES at *; omega)
      (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> exact tSlot_disj_tSlot (by decide)) hmem_1632, ht0_16]
  have ht2_32 : readBigS s32 (tSlot sb 2) = dm1 := by
    rw [readBigS_frame_slots (by unfold tSlot SCRATCH_BYTES at *; omega)
      (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> exact tSlot_disj_tSlot (by decide)) hmem_s32, ht2]
  -- PC 223..229: M[i, m-1] := bi_sdiv_exact(T0, T2)
  have hs32_s0 : s32.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg32 .x8 (by decide), hreg_s2631 .x8 (by decide), hs26_s0]
  have hs32_s4 : s32.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg32 .x20 (by decide), hreg_s2631 .x20 (by decide), hs26_s4]
  have hs32_x21 : s32.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg32 .x21 (by decide)]; simp only [s31, s30, s29, s28, s27, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs26_x21]
  have hs32_x22 : s32.getReg .x22 = BitVec.ofNat 64 i := by
    rw [hreg32 .x22 (by decide)]; simp only [s31, s30, s29, s28, s27, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs26_x22]
  obtain ⟨s33, hm_d1, hpc33, hreg33, hmem33, hs33_x10⟩ :=
    step_call_m_addr env (pc0 := 223) (i := i) (j := m - 1) (by decide) (by omega) (by omega) (by decide) (by decide)
      hpc32 decode_223 decode_224 decode_225 decode_226 (by decide) hs32_s0 hs32_x22 hs32_x21
  have h18 := step_ADDI (regions := regions) (s := s33) (by decide) hpc33 decode_227
  set s34 := (s33.setReg .x11 (s33.getReg .x8 + signExtend12 0)).setPC (pcAddr 228)
  have h19 := step_ADDI (regions := regions) (s := s34) (by decide) rfl decode_228
  set s35 := (s34.setReg .x12 (s34.getReg .x8 + signExtend12 144)).setPC (pcAddr 229)
  have h20 := step_JAL (regions := regions) (s := s35) (target := PC_bi_sdiv_exact) (by decide) (by decide) rfl decode_229 (by decide)
  set s36 := (s35.setReg .x4 (pcAddr 230)).setPC (pcAddr PC_bi_sdiv_exact)
  have hpre7 := ((hm_d1.trans h18).trans h19).trans h20
  have hreg_s3236 : RegsEqOutside ClobLLL s32 s36 := by
    intro r hr; have h4' : r ≠ .x4 := fun h => hr (by subst h; decide); have h11' : r ≠ .x11 := fun h => hr (by subst h; decide)
    have h12' : r ≠ .x12 := fun h => hr (by subst h; decide)
    simp only [s36, s35, s34, getReg_setPC, getReg_setReg_ne _ _ h4', getReg_setReg_ne _ _ h12', getReg_setReg_ne _ _ h11']
    exact (hreg33.mono (by decide)) r hr
  have hmem_s3236 : MemEq s32 s36 := fun a => (show s36.getMem a = s33.getMem a from rfl).trans (hmem33 a)
  have hdm1_pos : 0 < dm1 := gramDet_pos B hdet (by omega)
  have hdm1_lt : dm1 < (2 : Int) ^ (64 * ceilDiv64 (39 * m)) :=
    lt_of_lt_of_le (gramDet_lt_pow_pos B hdet hgs m (by omega) (by omega)) (pow_le_pow_right₀ (by norm_num) (le_mul_ceilDiv64 _))
  have ht0_36 : readBigS s36 (tSlot sb 0) = dprev * b + lam * a := (readBigS_eq_of_limbs fun _ _ => hmem_s3236 _).trans ht0_32
  have ht2_36 : readBigS s36 (tSlot sb 2) = dm1 := (readBigS_eq_of_limbs fun _ _ => hmem_s3236 _).trans ht2_32
  obtain ⟨s37, hsdiv1, hpc37, hreg37, hmem37, hval_im1⟩ :=
    bi_sdiv_exact_spec env (s := s36) (al := ceilDiv64 (78 * m + 42)) (bl := ceilDiv64 (39 * m))
      (valid_mSlot env (i := i) (j := m - 1) (by omega) (by omega))
      (valid_tSlot env (idx := 0) (by decide)) (valid_tSlot env (idx := 2) (by decide))
      (tSlot_disj_mSlot (by decide)).symm (tSlot_disj_mSlot (by decide)).symm
      (tSlot_disj_mSlot (idx := 5) (by decide)).symm (tSlot_disj_mSlot (idx := 6) (by decide)).symm
      (tSlot_disj_tSlot (i1 := 0) (i2 := 5) (by decide)) (tSlot_disj_tSlot (i1 := 0) (i2 := 6) (by decide))
      (tSlot_disj_tSlot (i1 := 2) (i2 := 5) (by decide)) (tSlot_disj_tSlot (i1 := 2) (i2 := 6) (by decide))
      (one_le_ceilDiv64 (by omega)) (ceilDiv64_le_9 (by omega))
      (one_le_ceilDiv64 (by omega)) (ceilDiv64_le_9 (by omega))
      (retIdx := 230) (by decide) (by rw [ht2_36]; exact hdm1_pos) (by rw [ht2_36]; exact hdm1_lt)
      (by rw [ht0_36]; exact lt_of_lt_of_le hnum1_lt (pow_le_pow_right₀ (by norm_num) (le_mul_ceilDiv64 _)))
      (by rw [ht0_36]; exact fits9_of_abs_lt_pow (e := 78 * m + 42) (by omega) (by rw [abs_neg]; exact hnum1_lt))
      (by rw [ht2_36, ht0_36]; exact ⟨bareissFinal B' ifin m1f, hupd1.symm⟩) rfl
      (by simp only [s36, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by rw [hreg_s3236 .x8 (by decide), hs32_s0])
      (by simp only [s36, s35, s34, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs33_x10])
      (by simp only [s36, s35, s34, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]; rw [hreg33 .x8 (by decide), hs32_s0]; unfold tSlot; simp only [mul_zero, Nat.add_zero]; exact addr_add_zero sb (by unfold SCRATCH_BYTES at hsb_lt; omega))
      (by simp only [s36, s35, s34, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]; rw [hreg33 .x8 (by decide), hs32_s0]; unfold tSlot; exact addr_add_imm (base := sb) (off := 144) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide))
  have hval_im1_eq : readBigS s37 (mSlot sb i (m - 1)) = bareissFinal B' ifin m1f := by
    rw [hval_im1, ht0_36, ht2_36, ← hupd1, Int.mul_ediv_cancel_left _ (ne_of_gt hdm1_pos)]
  -- PC 230..236: M[i, m] := bi_sdiv_exact(T3, T2)
  have hs37_s0 : s37.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg37 .x8 (by decide), hreg_s3236 .x8 (by decide), hs32_s0]
  have hs37_s4 : s37.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg37 .x20 (by decide), hreg_s3236 .x20 (by decide), hs32_s4]
  have hs37_x21 : s37.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg37 .x21 (by decide)]; simp only [s36, s35, s34, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg33 .x21 (by decide), hs32_x21]
  have hs37_x22 : s37.getReg .x22 = BitVec.ofNat 64 i := by
    rw [hreg37 .x22 (by decide)]; simp only [s36, s35, s34, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg33 .x22 (by decide), hs32_x22]
  obtain ⟨s38, hm_d2, hpc38, hreg38, hmem38, hs38_x10⟩ :=
    step_call_m_addr env (pc0 := 230) (i := i) (j := m) (by decide) (by omega) (by omega) (by decide) (by decide)
      hpc37 decode_230 decode_231 decode_232 decode_233 (by decide) hs37_s0 hs37_x22 hs37_s4
  have h21 := step_ADDI (regions := regions) (s := s38) (by decide) hpc38 decode_234
  set s39 := (s38.setReg .x11 (s38.getReg .x8 + signExtend12 216)).setPC (pcAddr 235)
  have h22 := step_ADDI (regions := regions) (s := s39) (by decide) rfl decode_235
  set s40 := (s39.setReg .x12 (s39.getReg .x8 + signExtend12 144)).setPC (pcAddr 236)
  have h23 := step_JAL (regions := regions) (s := s40) (target := PC_bi_sdiv_exact) (by decide) (by decide) rfl decode_236 (by decide)
  set s41 := (s40.setReg .x4 (pcAddr 237)).setPC (pcAddr PC_bi_sdiv_exact)
  have hpre8 := ((hm_d2.trans h21).trans h22).trans h23
  have hreg_s3741 : RegsEqOutside ClobLLL s37 s41 := by
    intro r hr; have h4' : r ≠ .x4 := fun h => hr (by subst h; decide); have h11' : r ≠ .x11 := fun h => hr (by subst h; decide)
    have h12' : r ≠ .x12 := fun h => hr (by subst h; decide)
    simp only [s41, s40, s39, getReg_setPC, getReg_setReg_ne _ _ h4', getReg_setReg_ne _ _ h12', getReg_setReg_ne _ _ h11']
    exact (hreg38.mono (by decide)) r hr
  have hmem_s3741 : MemEq s37 s41 := fun a => (show s41.getMem a = s38.getMem a from rfl).trans (hmem38 a)
  have ht3_41 : readBigS s41 (tSlot sb 3) = dm * a - lam * b := by
    rw [readBigS_eq_of_limbs fun _ _ => hmem_s3741 _,
        readBigS_frame_slots (by unfold tSlot SCRATCH_BYTES at *; omega)
          (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
              · exact tSlot_disj_mSlot (by decide)
              · exact tSlot_disj_tSlot (i1 := 3) (i2 := 5) (by decide)
              · exact tSlot_disj_tSlot (i1 := 3) (i2 := 6) (by decide)) hmem37,
        readBigS_eq_of_limbs fun _ _ => hmem_s3236 _, ht3_32]
  have ht2_41 : readBigS s41 (tSlot sb 2) = dm1 := by
    rw [readBigS_eq_of_limbs fun _ _ => hmem_s3741 _,
        readBigS_frame_slots (by unfold tSlot SCRATCH_BYTES at *; omega)
          (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
              · exact tSlot_disj_mSlot (by decide)
              · exact tSlot_disj_tSlot (i1 := 2) (i2 := 5) (by decide)
              · exact tSlot_disj_tSlot (i1 := 2) (i2 := 6) (by decide)) hmem37,
        ht2_36]
  obtain ⟨s42, hsdiv2, hpc42, hreg42, hmem42, hval_im⟩ :=
    bi_sdiv_exact_spec env (s := s41) (al := ceilDiv64 (78 * m + 42)) (bl := ceilDiv64 (39 * m))
      (valid_mSlot env (i := i) (j := m) (by omega) (by omega))
      (valid_tSlot env (idx := 3) (by decide)) (valid_tSlot env (idx := 2) (by decide))
      (tSlot_disj_mSlot (by decide)).symm (tSlot_disj_mSlot (by decide)).symm
      (tSlot_disj_mSlot (idx := 5) (by decide)).symm (tSlot_disj_mSlot (idx := 6) (by decide)).symm
      (tSlot_disj_tSlot (i1 := 3) (i2 := 5) (by decide)) (tSlot_disj_tSlot (i1 := 3) (i2 := 6) (by decide))
      (tSlot_disj_tSlot (i1 := 2) (i2 := 5) (by decide)) (tSlot_disj_tSlot (i1 := 2) (i2 := 6) (by decide))
      (one_le_ceilDiv64 (by omega)) (ceilDiv64_le_9 (by omega))
      (one_le_ceilDiv64 (by omega)) (ceilDiv64_le_9 (by omega))
      (retIdx := 237) (by decide) (by rw [ht2_41]; exact hdm1_pos) (by rw [ht2_41]; exact hdm1_lt)
      (by rw [ht3_41]; exact lt_of_lt_of_le hnum2_lt (pow_le_pow_right₀ (by norm_num) (le_mul_ceilDiv64 _)))
      (by rw [ht3_41]; exact fits9_of_abs_lt_pow (e := 78 * m + 42) (by omega) (by rw [abs_neg]; exact hnum2_lt))
      (by rw [ht2_41, ht3_41]; exact ⟨bareissFinal B' ifin mf, hupd2.symm⟩) rfl
      (by simp only [s41, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
      (by rw [hreg_s3741 .x8 (by decide), hs37_s0])
      (by simp only [s41, s40, s39, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs38_x10])
      (by simp only [s41, s40, s39, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]; rw [hreg38 .x8 (by decide), hs37_s0]; unfold tSlot; exact addr_add_imm (base := sb) (off := 216) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide))
      (by simp only [s41, s40, s39, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]; rw [hreg38 .x8 (by decide), hs37_s0]; unfold tSlot; exact addr_add_imm (base := sb) (off := 144) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide))
  -- PC 237..238: i := i + 1; JAL 168
  have h24 := step_ADDI (regions := regions) (s := s42) (by decide) hpc42 decode_237
  set s43 := (s42.setReg .x22 (s42.getReg .x22 + signExtend12 1)).setPC (pcAddr 238)
  have h25 := step_JAL (regions := regions) (s := s43) (target := 168) (by decide) (by decide) rfl decode_238 (by decide)
  set t := (s43.setReg .x0 (pcAddr 239)).setPC (pcAddr 168)
  have ht_eq : t = s43.setPC (pcAddr 168) := rfl
  have hreg_all : RegsEqOutside ClobLLL s t := by
    have h1' := (((((((((((hreg_s5.trans (hreg6.mono ClobMul_sub_LLL)).trans hreg_s610).trans
      (hreg11.mono ClobMul_sub_LLL)).trans hreg_s1115).trans (hreg16.mono ClobLeaf_sub_LLL)).trans
      hreg_s1620).trans (hreg21.mono ClobMul_sub_LLL)).trans hreg_s2125).trans (hreg26.mono ClobMul_sub_LLL)).trans
      hreg_s2631).trans (hreg32.mono ClobLeaf_sub_LLL)).trans hreg_s3236
    have h2' := ((h1'.trans (hreg37.mono ClobSdiv_sub_LLL)).trans hreg_s3741).trans (hreg42.mono ClobSdiv_sub_LLL)
    intro r hr; have h22' : r ≠ .x22 := fun h => hr (by subst h; decide)
    simp only [ht_eq, s43, getReg_setPC, getReg_setReg_ne _ _ h22']; exact h2' r hr
  have hmem_all : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1, tSlot sb 3, tSlot sb 5, tSlot sb 6,
      mSlot sb i (m - 1), mSlot sb i m] s t := by
    have hm1 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1, tSlot sb 3, tSlot sb 5, tSlot sb 6,
        mSlot sb i (m - 1), mSlot sb i m] s s32 := hmem_s32.mono (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl)))
    have hm2 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1, tSlot sb 3, tSlot sb 5, tSlot sb 6,
        mSlot sb i (m - 1), mSlot sb i m] s32 s37 :=
      (MemEqOutsideSlots.ofMemEq hmem_s3236).trans (hmem37.mono (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by unfold tSlot; rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold tSlot; rfl)))))))
    have hm3 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1, tSlot sb 3, tSlot sb 5, tSlot sb 6,
        mSlot sb i (m - 1), mSlot sb i m] s37 s42 :=
      (MemEqOutsideSlots.ofMemEq hmem_s3741).trans (hmem42.mono (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by unfold tSlot; rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold tSlot; rfl)))))))
    exact ((hm1.trans hm2).trans hm3).trans (MemEqOutsideSlots.ofMemEq fun _ => by simp only [ht_eq, s43, getMem_setPC, getMem_setReg])
  have hs42_x21 : s42.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    rw [hreg42 .x21 (by decide)]; simp only [s41, s40, s39, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg38 .x21 (by decide), hs37_x21]
  have hs42_x22 : s42.getReg .x22 = BitVec.ofNat 64 i := by
    rw [hreg42 .x22 (by decide)]; simp only [s41, s40, s39, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg38 .x22 (by decide), hs37_x22]
  have hval_im1_t : readBigS t (mSlot sb i (m - 1)) = bareissFinal B' ifin m1f := by
    have h1' : readBigS t (mSlot sb i (m - 1)) = readBigS s42 (mSlot sb i (m - 1)) := rfl
    rw [h1',
        readBigS_frame_slots (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb_lt; omega)
          (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
              · exact mSlot_disj_mSlot (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
              · exact (tSlot_disj_mSlot (idx := 5) (by decide)).symm
              · exact (tSlot_disj_mSlot (idx := 6) (by decide)).symm) hmem42,
        readBigS_eq_of_limbs fun _ _ => hmem_s3741 _, hval_im1_eq]
  have hval_im_t : readBigS t (mSlot sb i m) = bareissFinal B' ifin mf := by
    have h1' : readBigS t (mSlot sb i m) = readBigS s42 (mSlot sb i m) := rfl
    rw [h1', hval_im, ht3_41, ht2_41, ← hupd2, Int.mul_ediv_cancel_left _ (ne_of_gt hdm1_pos)]
  have hruns := (((((((((((((((hpre1.trans hmul1).trans hpre2).trans hmul2).trans hpre3).trans hadd1).trans
    hpre4).trans hmul3).trans hpre5).trans hmul4).trans hpre6).trans hsub).trans hpre7).trans hsdiv1).trans hpre8).trans hsdiv2).trans h24 |>.trans h25
  exact ⟨t, hruns.weaken (by simp only [swapMiStepCyc]; omega), rfl, hreg_all, hmem_all,
    by simp only [ht_eq, s43, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs42_x21],
    by simp only [ht_eq, s43, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs42_x22]; exact bv_add_one (by omega),
    hval_im1_t, hval_im_t⟩

private lemma swap_mi_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hcol : ∀ l : Fin k, normSq (col B l) < (2 : ℝ) ^ 41)
    {m : Nat} (hm1 : 1 ≤ m) (hmk : m < k)
    (hsr : 2 * |bareissFinal B ⟨m, hmk⟩ ⟨m - 1, by omega⟩| ≤ gramDet B m) :
    ∀ (rem : Nat), m + 1 + rem ≤ k → ∀ (s : State),
      s.pc = pcAddr 168 →
      s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x20 = BitVec.ofNat 64 m →
      s.getReg .x21 = BitVec.ofNat 64 (m - 1) →
      s.getReg .x22 = BitVec.ofNat 64 (k - rem) →
      readBigS s (tSlot regions.scratch.1 2) = gramDet B m →
      readBigS s (tSlot regions.scratch.1 4) = 1 →
      (m > 1 → readBigS s (mSlot regions.scratch.1 (m - 2) (m - 2)) = gramDet B (m - 1)) →
      readBigS s (mSlot regions.scratch.1 m (m - 1)) = bareissFinal B ⟨m, hmk⟩ ⟨m - 1, by omega⟩ →
      readBigS s (mSlot regions.scratch.1 m m) = gramDet B (m + 1) →
      (∀ i : Fin k, k - rem ≤ i.val →
        readBigS s (mSlot regions.scratch.1 i.val (m - 1)) = bareissFinal B i ⟨m - 1, by omega⟩ ∧
        readBigS s (mSlot regions.scratch.1 i.val m) = bareissFinal B i ⟨m, hmk⟩) →
      ∃ t : State,
        RunsLe regions s t (rem * swapMiStepCyc m + 1) ∧
        t.pc = pcAddr 239 ∧
        RegsEqOutside ClobLLL s t ∧
        (∀ a : Word, (a.toNat < regions.scratch.1 ∨
          (regions.scratch.1 + 288 ≤ a.toNat ∧ a.toNat < regions.scratch.1 + 360)) → t.getMem a = s.getMem a) ∧
        (∀ i l : Fin k, l.val ≤ i.val →
          (i.val < k - rem ∨ (l.val ≠ m - 1 ∧ l.val ≠ m)) →
          readBigS t (mSlot regions.scratch.1 i.val l.val) = readBigS s (mSlot regions.scratch.1 i.val l.val)) ∧
        (∀ i : Fin k, k - rem ≤ i.val →
          readBigS t (mSlot regions.scratch.1 i.val (m - 1)) =
            bareissFinal (swapCols B ⟨m - 1, by omega⟩ ⟨m, hmk⟩) i ⟨m - 1, by omega⟩ ∧
          readBigS t (mSlot regions.scratch.1 i.val m) =
            bareissFinal (swapCols B ⟨m - 1, by omega⟩ ⟨m, hmk⟩) i ⟨m, hmk⟩) := by
  intro rem
  induction rem with
  | zero =>
    intro _ s hpc _ hs1 _ _ hs6 _ _ _ _ _ _
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 239) (by decide) (by decide) hpc decode_168 (by decide)
      (by rw [hs6, hs1]; simp only [Nat.sub_zero]; exact bge_ge_true (by omega) (by omega) le_rfl)
    exact ⟨s.setPC (pcAddr 239), h0.weaken (by omega), rfl, (RegsEqOutside.refl _ _).setPC_right,
      fun _ _ => rfl, fun _ _ _ _ => rfl, fun i hi => by have := i.isLt; omega⟩
  | succ rem' ih =>
    intro hrem s hpc hs0 hs1 hs4 hs5 hs6 ht2 ht4 hdprev hlam hdm hrows
    set sb := regions.scratch.1
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have hsb_lt := env.scratch_end_lt
    set i := k - (rem' + 1)
    have hmi : m < i := by omega
    have hik : i < k := by omega
    obtain ⟨him1, him⟩ := hrows ⟨i, hik⟩ le_rfl
    obtain ⟨s1, hstep, hpc1, hreg1, hmem1, hx21_1, hx22_1, hv_m1, hv_m⟩ :=
      swap_mi_step env hdet hgs hcol hm1 hmi hik hsr hpc hs0 hs1 hs4 hs5 hs6 ht2 ht4 hdprev hlam hdm him1 him
    have hbt4_1 : ∀ a : Word, (a.toNat < sb ∨ (sb + 288 ≤ a.toNat ∧ a.toNat < sb + 360)) → s1.getMem a = s.getMem a := by
      intro a ha; apply hmem1
      intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · unfold tSlot; rcases ha with h | ⟨h1, h2⟩ <;> omega
      · unfold tSlot; rcases ha with h | ⟨h1, h2⟩ <;> omega
      · unfold tSlot; rcases ha with h | ⟨h1, h2⟩ <;> omega
      · unfold tSlot; rcases ha with h | ⟨h1, h2⟩ <;> omega
      · unfold tSlot; rcases ha with h | ⟨h1, h2⟩ <;> omega
      · rw [mSlot_eq]; rcases ha with h | ⟨h1, h2⟩ <;> omega
      · rw [mSlot_eq]; rcases ha with h | ⟨h1, h2⟩ <;> omega
    have hframe_m : ∀ i' l' : Fin k, l'.val ≤ i'.val → (i'.val ≠ i ∨ (l'.val ≠ m - 1 ∧ l'.val ≠ m)) →
        readBigS s1 (mSlot sb i'.val l'.val) = readBigS s (mSlot sb i'.val l'.val) := by
      intro i' l' hli hcond
      have htri := Bareiss.triIdx_lt_36 (show i'.val < 8 by omega) hli
      exact readBigS_frame_slots (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb_lt; omega)
        (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact (tSlot_disj_mSlot (by decide)).symm
            · exact (tSlot_disj_mSlot (by decide)).symm
            · exact (tSlot_disj_mSlot (by decide)).symm
            · exact (tSlot_disj_mSlot (by decide)).symm
            · exact (tSlot_disj_mSlot (by decide)).symm
            · exact mSlot_disj_mSlot (by omega) hli (by omega) (by omega) (by rcases hcond with h | ⟨h1, _⟩; exact Or.inl h; exact Or.inr h1)
            · exact mSlot_disj_mSlot (by omega) hli (by omega) (by omega) (by rcases hcond with h | ⟨_, h2⟩; exact Or.inl h; exact Or.inr h2))
        hmem1
    have ht2_1 : readBigS s1 (tSlot sb 2) = gramDet B m := by
      rw [readBigS_frame_slots (by unfold tSlot SCRATCH_BYTES at *; omega)
        (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact tSlot_disj_tSlot (by decide)
            · exact tSlot_disj_tSlot (by decide)
            · exact tSlot_disj_tSlot (by decide)
            · exact tSlot_disj_tSlot (by decide)
            · exact tSlot_disj_tSlot (by decide)
            · exact tSlot_disj_mSlot (by decide)
            · exact tSlot_disj_mSlot (by decide)) hmem1, ht2]
    have ht4_1 : readBigS s1 (tSlot sb 4) = 1 := by
      rw [readBigS_frame_slots (by unfold tSlot SCRATCH_BYTES at *; omega)
        (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact tSlot_disj_tSlot (by decide)
            · exact tSlot_disj_tSlot (by decide)
            · exact tSlot_disj_tSlot (by decide)
            · exact tSlot_disj_tSlot (by decide)
            · exact tSlot_disj_tSlot (by decide)
            · exact tSlot_disj_mSlot (by decide)
            · exact tSlot_disj_mSlot (by decide)) hmem1, ht4]
    have hx22_1' : s1.getReg .x22 = BitVec.ofNat 64 (k - rem') := by
      rw [hx22_1]; exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨t, hrest, hpc_t, hreg_t, hbt4_t, hpres_t, hfill_t⟩ :=
      ih (by omega) s1 hpc1 (by rw [hreg1 .x8 (by decide), hs0]) (by rw [hreg1 .x9 (by decide), hs1])
        (by rw [hreg1 .x20 (by decide), hs4]) hx21_1 hx22_1' ht2_1 ht4_1
        (fun hm2 => by rw [hframe_m ⟨m - 2, by omega⟩ ⟨m - 2, by omega⟩ le_rfl (Or.inl (by dsimp; omega))]; exact hdprev hm2)
        (by rw [hframe_m ⟨m, hmk⟩ ⟨m - 1, by omega⟩ (by dsimp; omega) (Or.inl (by dsimp; omega))]; exact hlam)
        (by rw [hframe_m ⟨m, hmk⟩ ⟨m, hmk⟩ le_rfl (Or.inl (by dsimp; omega))]; exact hdm)
        (fun i' hi' => ⟨by rw [hframe_m i' ⟨m - 1, by omega⟩ (by dsimp; omega) (Or.inl (by omega))]; exact (hrows i' (by omega)).1,
                        by rw [hframe_m i' ⟨m, hmk⟩ (by dsimp; omega) (Or.inl (by omega))]; exact (hrows i' (by omega)).2⟩)
    have hcyc : swapMiStepCyc m + (rem' * swapMiStepCyc m + 1) ≤ (rem' + 1) * swapMiStepCyc m + 1 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    refine ⟨t, (hstep.trans hrest).weaken hcyc, hpc_t, hreg1.trans hreg_t,
      fun a ha => (hbt4_t a ha).trans (hbt4_1 a ha), ?_, ?_⟩
    · intro i' l' hli hcond
      have hcond_t : i'.val < k - rem' ∨ (l'.val ≠ m - 1 ∧ l'.val ≠ m) := by
        rcases hcond with h | h; exact Or.inl (by omega); exact Or.inr h
      have hcond_1 : i'.val ≠ i ∨ (l'.val ≠ m - 1 ∧ l'.val ≠ m) := by
        rcases hcond with h | h; exact Or.inl (by omega); exact Or.inr h
      rw [hpres_t i' l' hli hcond_t, hframe_m i' l' hli hcond_1]
    · intro i' hi'
      by_cases heq : i'.val = i
      · have hie : i' = ⟨i, hik⟩ := Fin.ext heq; subst hie
        have h1' := hpres_t ⟨i, hik⟩ ⟨m - 1, by omega⟩ (by dsimp; omega) (Or.inl (by dsimp; omega))
        have h2' := hpres_t ⟨i, hik⟩ ⟨m, hmk⟩ (by dsimp; omega) (Or.inl (by dsimp; omega))
        exact ⟨h1'.trans hv_m1, h2'.trans hv_m⟩
      · exact hfill_t i' (by omega)

/-! ## 5. Master Incremental Swap + Bareiss Update (PC 114..239) -/

/-- Full specification of the `O(k)` swap + incremental Bareiss update (`PC 114..239`):
    swaps columns `m - 1` and `m` of `B` and updates all lower-triangular Bareiss minors
    `M[i, j] = bareissFinal (swapCols B (m-1) m) i j` in `≤ swapCyc k m` cycles! -/
theorem lll_swap_and_update_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hcol : ∀ l : Fin k, normSq (col B l) < (2 : ℝ) ^ 41)
    {m : Nat} (hm1 : 1 ≤ m) (hmk : m < k)
    (hsr : 2 * |bareissFinal B ⟨m, hmk⟩ ⟨m - 1, by omega⟩| ≤ gramDet B m)
    {s : State}
    (hB : HoldsBasis s B)
    (ht0 : readBigS s (tSlot regions.scratch.1 0) =
      gramDet B (m + 1) * gramDet B (m - 1) + (bareissFinal B ⟨m, hmk⟩ ⟨m - 1, by omega⟩) ^ 2)
    (ht4 : readBigS s (tSlot regions.scratch.1 4) = 1)
    (hM : ∀ i j : Fin k, j.val ≤ i.val →
      readBigS s (mSlot regions.scratch.1 i.val j.val) = bareissFinal B i j)
    (hpc : s.pc = pcAddr 114)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8))
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 m)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 (m - 1)) :
    let B' := swapCols B ⟨m - 1, by omega⟩ ⟨m, hmk⟩
    ∃ t : State,
      RunsLe regions s t (swapCyc k m) ∧
      t.pc = pcAddr 239 ∧
      RegsEqOutside ClobLLL s t ∧
      HoldsBasis t B' ∧
      readBigS t (tSlot regions.scratch.1 4) = 1 ∧
      (∀ i j : Fin k, j.val ≤ i.val →
        readBigS t (mSlot regions.scratch.1 i.val j.val) = bareissFinal B' i j) := by
  intro B'
  set sb := regions.scratch.1
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb_lt := env.scratch_end_lt
  set m1f : Fin k := ⟨m - 1, by omega⟩
  set mf : Fin k := ⟨m, hmk⟩
  -- PC 114..129: swap columns m-1 and m of B
  have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_114
  set s1 := (s.setReg .x22 (s.getReg .x0 + signExtend12 0)).setPC (pcAddr 115)
  obtain ⟨s2, hsw_b, hpc2, hreg2, hscr2, hB2⟩ :=
    swap_loop env hm1 hmk (B := B) k le_rfl s1
      (fun r c => by simp only [Nat.sub_self, Nat.not_lt_zero, ite_false]; exact hB r c)
      rfl (by simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs1])
      (by simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs2])
      (by simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4])
      (by simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5])
      (by simp only [Nat.sub_self, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
  -- PC 129..154: swap M[m-1, j] <-> M[m, j] for j < m - 1
  have h1 := step_ADDI (regions := regions) (s := s2) (by decide) hpc2 decode_129
  set s3 := (s2.setReg .x22 (s2.getReg .x0 + signExtend12 0)).setPC (pcAddr 130)
  have hs3_s0 : s3.getReg .x8 = BitVec.ofNat 64 sb := by
    simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg2 .x8 (by decide)]; exact hs0
  have hs3_s1 : s3.getReg .x9 = BitVec.ofNat 64 k := by
    simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg2 .x9 (by decide)]; exact hs1
  have hs3_s4 : s3.getReg .x20 = BitVec.ofNat 64 m := by
    simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg2 .x20 (by decide)]; exact hs4
  have hs3_x21 : s3.getReg .x21 = BitVec.ofNat 64 (m - 1) := by
    simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg2 .x21 (by decide)]; exact hs5
  obtain ⟨s4, hsw_mj, hpc4, hreg4, hlow4, hx21_4, hpres4, hswap4⟩ :=
    swap_mj_loop env hm1 hmk (m - 1) le_rfl s3 rfl hs3_s0 hs3_s4 hs3_x21
      (by simp only [Nat.sub_self, s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
  have hM3 : ∀ i j : Fin k, j.val ≤ i.val → readBigS s3 (mSlot regions.scratch.1 i.val j.val) = bareissFinal B i j := by
    intro i j hji
    have hs32 : readBigS s3 (mSlot regions.scratch.1 i.val j.val) = readBigS s2 (mSlot regions.scratch.1 i.val j.val) :=
      readBigS_eq_of_limbs fun _ _ => rfl
    have hs10 : readBigS s1 (mSlot regions.scratch.1 i.val j.val) = readBigS s (mSlot regions.scratch.1 i.val j.val) :=
      readBigS_eq_of_limbs fun _ _ => rfl
    rw [hs32, readBigS_of_memEqOnScratch env (valid_mSlot env (by omega) hji) hscr2, hs10]
    exact hM i j hji
  have ht0_4 : readBigS s4 (tSlot regions.scratch.1 0) =
      gramDet B (m + 1) * gramDet B (m - 1) + (bareissFinal B mf m1f) ^ 2 := by
    have h43 : readBigS s4 (tSlot regions.scratch.1 0) = readBigS s3 (tSlot regions.scratch.1 0) := by
      apply readBigS_eq_of_limbs; intro idx hidx
      apply hlow4; left
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold tSlot SCRATCH_BYTES at *; omega)]
      unfold tSlot; omega
    have hs32 : readBigS s3 (tSlot regions.scratch.1 0) = readBigS s2 (tSlot regions.scratch.1 0) :=
      readBigS_eq_of_limbs fun _ _ => rfl
    have hs10 : readBigS s1 (tSlot regions.scratch.1 0) = readBigS s (tSlot regions.scratch.1 0) :=
      readBigS_eq_of_limbs fun _ _ => rfl
    rw [h43, hs32, readBigS_of_memEqOnScratch env (valid_tSlot env (idx := 0) (by decide)) hscr2, hs10]
    exact ht0
  have ht4_4 : readBigS s4 (tSlot regions.scratch.1 4) = 1 := by
    have h43 : readBigS s4 (tSlot regions.scratch.1 4) = readBigS s3 (tSlot regions.scratch.1 4) := by
      apply readBigS_eq_of_limbs; intro idx hidx
      apply hlow4; right
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold tSlot SCRATCH_BYTES at *; omega)]
      unfold tSlot; omega
    have hs32 : readBigS s3 (tSlot regions.scratch.1 4) = readBigS s2 (tSlot regions.scratch.1 4) :=
      readBigS_eq_of_limbs fun _ _ => rfl
    have hs10 : readBigS s1 (tSlot regions.scratch.1 4) = readBigS s (tSlot regions.scratch.1 4) :=
      readBigS_eq_of_limbs fun _ _ => rfl
    rw [h43, hs32, readBigS_of_memEqOnScratch env (valid_tSlot env (idx := 4) (by decide)) hscr2, hs10]
    exact ht4
  have hB4 : HoldsBasis s4 B' := by
    intro r c
    have hacc := env.b_access r.isLt c.isLt false
    have hsb := env.scratch_base_eq
    have hidx : r.val * k + c.val < k * k := by
      have h1' : (r.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
      have h2' : r.val * k + k = (r.val + 1) * k := by rw [Nat.succ_mul]
      omega
    rw [hlow4 _ (Or.inl (by unfold bAddr; rw [hacc.1, hsb]; omega))]
    exact (show s3.getMem _ = s2.getMem _ from rfl).trans (hB2 r c)
  have hm1m1_4 : readBigS s4 (mSlot regions.scratch.1 (m - 1) (m - 1)) = gramDet B m := by
    have h1' := hpres4 m1f m1f le_rfl (Or.inr (Or.inr le_rfl))
    have h2' := hM3 m1f m1f le_rfl
    dsimp only [m1f] at h1' h2'
    rw [h1', h2', bareissFinal_diag, Nat.sub_add_cancel hm1]
  -- PC 154..167: D_{m-1} update
  obtain ⟨s5, hd_upd, hpc5, hreg5, hmem5, hx21_5, ht2_5, hm1m1_5⟩ :=
    swap_d_update env hdet hgs hm1 hmk hsr hpc4 (by rw [hreg4 .x8 (by decide), hs3_s0])
      (by rw [hreg4 .x20 (by decide), hs3_s4]) hx21_4 ht0_4 hm1m1_4
  -- PC 167..239: swap_mi_loop for i = m + 1 .. k - 1
  have h2 := step_ADDI (regions := regions) (s := s5) (by decide) hpc5 decode_167
  set s6 := (s5.setReg .x22 (s5.getReg .x20 + signExtend12 1)).setPC (pcAddr 168)
  have hs5_s0 : s5.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by rw [hreg5 .x8 (by decide), hreg4 .x8 (by decide), hs3_s0]
  have hs5_s1 : s5.getReg .x9 = BitVec.ofNat 64 k := by rw [hreg5 .x9 (by decide), hreg4 .x9 (by decide), hs3_s1]
  have hs5_s4 : s5.getReg .x20 = BitVec.ofNat 64 m := by rw [hreg5 .x20 (by decide), hreg4 .x20 (by decide), hs3_s4]
  have hframe5 : ∀ i l : Fin k, l.val ≤ i.val → (i.val ≠ m - 1 ∨ l.val ≠ m - 1) →
      readBigS s5 (mSlot regions.scratch.1 i.val l.val) = readBigS s4 (mSlot regions.scratch.1 i.val l.val) := by
    intro i l hli hne
    have htri := Bareiss.triIdx_lt_36 (show i.val < 8 by omega) hli
    exact readBigS_frame_slots (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb_lt; omega)
      (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl | rfl
          · exact (tSlot_disj_mSlot (by decide)).symm
          · exact mSlot_disj_mSlot (by omega) hli (by omega) le_rfl hne
          · exact (tSlot_disj_mSlot (by decide)).symm
          · exact (tSlot_disj_mSlot (by decide)).symm) hmem5
  have ht4_5 : readBigS s5 (tSlot regions.scratch.1 4) = 1 := by
    rw [readBigS_frame_slots (by unfold tSlot SCRATCH_BYTES at *; omega)
      (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl | rfl
          · exact tSlot_disj_tSlot (by decide)
          · exact tSlot_disj_mSlot (by decide)
          · exact tSlot_disj_tSlot (by decide)
          · exact tSlot_disj_tSlot (by decide)) hmem5, ht4_4]
  have hB5 : HoldsBasis s5 B' :=
    holdsBasis_of_memEqOutsideSlots env
      (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl | rfl
          · unfold tSlot; omega
          · rw [mSlot_eq]; omega
          · unfold tSlot; omega
          · unfold tSlot; omega) hB4 hmem5
  have hs6_x22 : s6.getReg .x22 = BitVec.ofNat 64 (k - (k - 1 - m)) := by
    simp only [s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs5_s4]
    rw [bv_add_one (by omega)]; exact congrArg (BitVec.ofNat 64) (by omega)
  have hs6_mem : ∀ addr : Nat, readBigS s6 addr = readBigS s5 addr := fun _ =>
    readBigS_eq_of_limbs fun _ _ => rfl
  obtain ⟨t, hsw_mi, hpc_t, hreg_t, hbt4_t, hpres_t, hfill_t⟩ :=
    swap_mi_loop env hdet hgs hcol hm1 hmk hsr (k - 1 - m) (by omega) s6 rfl
      (by simp only [s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5_s0])
      (by simp only [s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5_s1])
      (by simp only [s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5_s4])
      (by simp only [s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx21_5])
      hs6_x22 (by rw [hs6_mem]; exact ht2_5) (by rw [hs6_mem]; exact ht4_5)
      (fun hm2 => by
        rw [hs6_mem,
            hframe5 ⟨m - 2, by omega⟩ ⟨m - 2, by omega⟩ le_rfl (Or.inl (by dsimp; omega)),
            hpres4 ⟨m - 2, by omega⟩ ⟨m - 2, by omega⟩ le_rfl (Or.inl (by dsimp; omega)),
            hM3 ⟨m - 2, by omega⟩ ⟨m - 2, by omega⟩ le_rfl, bareissFinal_diag]
        exact congrArg (gramDet B) (show m - 2 + 1 = m - 1 from by clear_value s1 s3 s6; omega))
      (by rw [hs6_mem,
              hframe5 mf m1f (by dsimp [mf, m1f]; omega) (Or.inl (by dsimp [mf]; omega)),
              hpres4 mf m1f (by dsimp [mf, m1f]; omega) (Or.inr (Or.inr le_rfl)), hM3 mf m1f (by dsimp [mf, m1f]; omega)])
      (by rw [hs6_mem,
              hframe5 mf mf le_rfl (Or.inl (by dsimp [mf]; omega)),
              hpres4 mf mf le_rfl (Or.inr (Or.inr (by dsimp [mf]; omega))), hM3 mf mf le_rfl, bareissFinal_diag])
      (fun i' hi' =>
        ⟨by rw [hs6_mem,
                hframe5 i' m1f (by dsimp [m1f]; omega) (Or.inl (by omega)),
                hpres4 i' m1f (by dsimp [m1f]; omega) (Or.inl (by omega)), hM3 i' m1f (by dsimp [m1f]; omega)],
         by rw [hs6_mem,
                hframe5 i' mf (by dsimp [mf]; omega) (Or.inl (by omega)),
                hpres4 i' mf (by dsimp [mf]; omega) (Or.inl (by omega)), hM3 i' mf (by dsimp [mf]; omega)]⟩)
  have hreg_all : RegsEqOutside ClobLLL s t := by
    have hreg_s1 : RegsEqOutside ClobLLL s s1 := fun r hr => by
      have h22 : r ≠ .x22 := fun h => hr (by subst h; decide)
      simp only [s1, getReg_setPC, getReg_setReg_ne _ _ h22]
    have hreg_s23 : RegsEqOutside ClobLLL s2 s3 := fun r hr => by
      have h22 : r ≠ .x22 := fun h => hr (by subst h; decide)
      simp only [s3, getReg_setPC, getReg_setReg_ne _ _ h22]
    have hreg_s56 : RegsEqOutside ClobLLL s5 s6 := fun r hr => by
      have h22 : r ≠ .x22 := fun h => hr (by subst h; decide)
      simp only [s6, getReg_setPC, getReg_setReg_ne _ _ h22]
    exact (((((hreg_s1.trans (hreg2.mono (by decide))).trans hreg_s23).trans hreg4).trans hreg5).trans hreg_s56).trans hreg_t
  have hB_t : HoldsBasis t B' := by
    intro r c
    have hacc := env.b_access r.isLt c.isLt false
    have hsb := env.scratch_base_eq
    have hidx : r.val * k + c.val < k * k := by
      have h1' : (r.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
      have h2' : r.val * k + k = (r.val + 1) * k := by rw [Nat.succ_mul]
      omega
    rw [hbt4_t _ (Or.inl (by unfold bAddr; rw [hacc.1, hsb]; omega))]
    exact (show s6.getMem _ = s5.getMem _ from rfl).trans (hB5 r c)
  have ht4_t : readBigS t (tSlot sb 4) = 1 := by
    have h1' : readBigS t (tSlot sb 4) = readBigS s6 (tSlot sb 4) := by
      apply readBigS_eq_of_limbs; intro idx hidx
      apply hbt4_t; right
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold tSlot SCRATCH_BYTES at *; omega)]
      unfold tSlot; omega
    rw [h1']; exact ht4_5
  -- Assemble all 7 cases of bareissFinal_swapCols_update!
  have hM_t : ∀ i j : Fin k, j.val ≤ i.val → readBigS t (mSlot regions.scratch.1 i.val j.val) = bareissFinal B' i j := by
    obtain ⟨hc1, hc2, _, hc4, hc5, _, hc7⟩ := bareissFinal_swapCols_update B hdet hm1 hmk
    intro i j hji
    by_cases hjm1 : j.val < m - 1
    · by_cases hi1 : i = m1f
      · subst hi1
        rw [hpres_t m1f j hji (Or.inl (by dsimp [m1f]; omega)), hs6_mem,
            hframe5 m1f j hji (Or.inr (by omega)),
            (hswap4 j (by omega) hjm1).1, hM3 mf j (by dsimp [mf]; omega), (hc2 j hjm1).1]
      · by_cases hi2 : i = mf
        · subst hi2
          rw [hpres_t mf j hji (Or.inl (by dsimp [mf]; omega)), hs6_mem,
              hframe5 mf j hji (Or.inl (by dsimp [mf]; omega)),
              (hswap4 j (by omega) hjm1).2, hM3 m1f j (by dsimp [m1f]; omega), (hc2 j hjm1).2]
        · have hi1v : i.val ≠ m - 1 := fun h => hi1 (Fin.ext h)
          have hi2v : i.val ≠ m := fun h => hi2 (Fin.ext h)
          rw [hpres_t i j hji (Or.inr ⟨by omega, by omega⟩), hs6_mem,
              hframe5 i j hji (Or.inl hi1v),
              hpres4 i j hji (Or.inl ⟨hi1v, hi2v⟩), hM3 i j hji, hc1 i j hji hjm1 hi1 hi2]
    · by_cases hj_m1 : j.val = m - 1
      · have hje : j = m1f := Fin.ext hj_m1; subst hje
        by_cases hi_m1 : i.val = m - 1
        · have hie : i = m1f := Fin.ext hi_m1; subst hie
          rw [hpres_t m1f m1f le_rfl (Or.inl (by dsimp [m1f]; omega)), hs6_mem, hm1m1_5]
        · by_cases hi_m : i.val = m
          · have hie : i = mf := Fin.ext hi_m; subst hie
            rw [hpres_t mf m1f hji (Or.inl (by dsimp [mf]; omega)), hs6_mem,
                hframe5 mf m1f hji (Or.inl (by dsimp [mf]; omega)),
                hpres4 mf m1f hji (Or.inr (Or.inr le_rfl)), hM3 mf m1f hji, hc4]
          · exact (hfill_t i (by omega)).1
      · by_cases hj_m : j.val = m
        · have hje : j = mf := Fin.ext hj_m; subst hje
          by_cases hi_m : i.val = m
          · have hie : i = mf := Fin.ext hi_m; subst hie
            rw [hpres_t mf mf le_rfl (Or.inl (by dsimp [mf]; omega)), hs6_mem,
                hframe5 mf mf le_rfl (Or.inl (by dsimp [mf]; omega)),
                hpres4 mf mf le_rfl (Or.inr (Or.inr (by dsimp [mf]; omega))), hM3 mf mf le_rfl,
                bareissFinal_diag, hc5]
          · exact (hfill_t i (by omega)).2
        · -- j > m
          rw [hpres_t i j hji (Or.inr ⟨by omega, by omega⟩), hs6_mem,
              hframe5 i j hji (Or.inr (by omega)),
              hpres4 i j hji (Or.inr (Or.inr (by omega))), hM3 i j hji, hc7 i j hji (by omega)]
  have hruns := (((((h0.trans hsw_b).trans h1).trans hsw_mj).trans hd_upd).trans h2).trans hsw_mi
  refine ⟨t, hruns.weaken ?_, hpc_t, hreg_all, hB_t, ht4_t, hM_t⟩
  simp only [swapCyc]; omega

end HermiteSVP.LLL.Main
