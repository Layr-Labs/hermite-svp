import Submission.Riscv.BigIntDiv
import Submission.Math.Bounds

/-!
# Verification of Lower-Triangular `compute_bareiss` (PC 257..338)

Proves exact functional correctness, memory framing, register preservation,
and tight cycle bound (`≤ 15_000_000` cycles) for the exact-integer lower-triangular
Gram + Bareiss elimination subroutine `compute_bareiss`.
-/

namespace HermiteSVP.LLL.Bareiss

open HermiteSVP.Riscv RiscvZkvm.Rv64 HermiteSVP.LLL.Code HermiteSVP.LLL.RiscvCore
open HermiteSVP.LLL.Math HermiteSVP.LLL.BigInt
open scoped BigOperators

/-! ## Scratch Slot Addressing, Basis Memory Representation, and Framing -/

/-- Byte address of 9-limb scratch temporary `T_idx` (`0 ≤ idx < 7`). -/
def tSlot (sb idx : Nat) : Nat := sb + 72 * idx

/-- Byte address of 9-limb lower-triangular Bareiss matrix entry `M[i, j]` (`0 ≤ j ≤ i < 8`). -/
def mSlot (sb i j : Nat) : Nat := mSlotAddr sb i j

lemma mSlot_eq (sb i j : Nat) : mSlot sb i j = sb + 504 + 72 * triIdx i j := rfl

/-- Byte address of basis entry `B[r, c]` in the input region. -/
def bAddr (k r c : Nat) : Nat := DIMENSION_INPUT_BASE + 8 + 8 * (r * k + c)

/-- State `s` holds integer basis `B : Basis k` as 64-bit two's-complement words in row-major order. -/
def HoldsBasis {k : Nat} (s : State) (B : Basis k) : Prop :=
  ∀ (r c : Fin k), s.getMem (BitVec.ofNat 64 (bAddr k r.val c.val)) = BitVec.ofInt 64 (B r c)

/-- Registers clobbered by `compute_bareiss` (all of `ClobSdiv` plus `x4, x21, x22, x23`).
    Preserves `x8 (s0), x9 (s1), x18 (s2), x19 (s3), x20 (s4), x27 (s11)`. -/
def ClobBareiss : List Reg :=
  [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x21, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31]

lemma ClobLeaf_sub_Bareiss : ∀ r, r ∈ ClobLeaf → r ∈ ClobBareiss := by decide
lemma ClobMul_sub_Bareiss : ∀ r, r ∈ ClobMul → r ∈ ClobBareiss := by decide
lemma ClobSdiv_sub_Bareiss : ∀ r, r ∈ ClobSdiv → r ∈ ClobBareiss := by decide

/-- Memory outside `compute_bareiss`'s working scratch (`T0, T1, T5, T6, M`) is preserved.
    In particular, input `B`, `output`, and `T2, T3, T4` (`sb + 144 .. sb + 360`) are untouched! -/
def MemEqOutsideBareiss (sb : Nat) (s t : State) : Prop :=
  ∀ a : Word,
    (a.toNat < sb ∨ (sb + 144 ≤ a.toNat ∧ a.toNat < sb + 360) ∨ sb + SCRATCH_BYTES ≤ a.toNat) →
    t.getMem a = s.getMem a

lemma MemEqOutsideBareiss.refl (sb : Nat) (s : State) : MemEqOutsideBareiss sb s s :=
  fun _ _ => rfl

lemma MemEqOutsideBareiss.trans {sb : Nat} {s1 s2 s3 : State}
    (h1 : MemEqOutsideBareiss sb s1 s2) (h2 : MemEqOutsideBareiss sb s2 s3) :
    MemEqOutsideBareiss sb s1 s3 :=
  fun a ha => (h2 a ha).trans (h1 a ha)

lemma MemEqOutsideBareiss.ofMemEq {sb : Nat} {s t : State} (h : MemEq s t) :
    MemEqOutsideBareiss sb s t :=
  fun a _ => h a

lemma MemEqOutsideBareiss.setPC_right {sb : Nat} {s t : State} {pc : Word}
    (h : MemEqOutsideBareiss sb s t) : MemEqOutsideBareiss sb s (t.setPC pc) :=
  fun a ha => (getMem_setPC t pc a).trans (h a ha)

lemma MemEqOutsideBareiss.ofSlot {sb base : Nat} {s t : State}
    (hbase : (sb ≤ base ∧ base + 72 ≤ sb + 144) ∨ (sb + 360 ≤ base ∧ base + 72 ≤ sb + SCRATCH_BYTES))
    (h : MemEqOutside base (base + 72) s t) : MemEqOutsideBareiss sb s t := by
  intro a ha
  apply h a
  unfold SCRATCH_BYTES at *
  rcases hbase with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ha with ha | ⟨ha1, ha2⟩ | ha <;> omega

lemma MemEqOutsideBareiss.ofSlots {sb : Nat} {bases : List Nat} {s t : State}
    (hb : ∀ b ∈ bases, (sb ≤ b ∧ b + 72 ≤ sb + 144) ∨ (sb + 360 ≤ b ∧ b + 72 ≤ sb + SCRATCH_BYTES))
    (h : MemEqOutsideSlots bases s t) : MemEqOutsideBareiss sb s t := by
  intro a ha
  apply h a
  intro b hbm
  have hbb := hb b hbm
  unfold SCRATCH_BYTES at *
  rcases hbb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ha with ha | ⟨ha1, ha2⟩ | ha <;> omega

lemma triIdx_lt_36 {i j : Nat} (hi : i < 8) (hj : j ≤ i) : triIdx i j < 36 := by
  unfold triIdx
  interval_cases i <;> omega

lemma triIdx_ne {i1 j1 i2 j2 : Nat} (hi1 : i1 < 8) (hj1 : j1 ≤ i1)
    (hi2 : i2 < 8) (hj2 : j2 ≤ i2) (hne : i1 ≠ i2 ∨ j1 ≠ j2) :
    triIdx i1 j1 ≠ triIdx i2 j2 := by
  unfold triIdx
  interval_cases i1 <;> interval_cases i2 <;> omega

lemma valid_tSlot {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {idx : Nat} (hidx : idx < 7) : ValidSlot regions (tSlot regions.scratch.1 idx) := by
  have hal := env.scratch_base_align
  exact ⟨by unfold tSlot; omega, by unfold tSlot SCRATCH_BYTES; omega, by unfold tSlot; omega⟩

lemma valid_mSlot {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {i j : Nat} (hi : i < 8) (hj : j ≤ i) : ValidSlot regions (mSlot regions.scratch.1 i j) := by
  have hal := env.scratch_base_align
  have htri := triIdx_lt_36 hi hj
  rw [mSlot_eq]
  exact ⟨by omega, by unfold SCRATCH_BYTES; omega, by omega⟩

lemma tSlot_disj_tSlot {sb i1 i2 : Nat} (hne : i1 ≠ i2) :
    SlotDisj (tSlot sb i1) (tSlot sb i2) := by
  unfold SlotDisj tSlot; omega

lemma tSlot_disj_mSlot {sb idx i j : Nat} (hidx : idx < 7) :
    SlotDisj (tSlot sb idx) (mSlot sb i j) := by
  rw [mSlot_eq]; exact Or.inl (by unfold tSlot; omega)

lemma mSlot_disj_mSlot {sb i1 j1 i2 j2 : Nat} (hi1 : i1 < 8) (hj1 : j1 ≤ i1)
    (hi2 : i2 < 8) (hj2 : j2 ≤ i2) (hne : i1 ≠ i2 ∨ j1 ≠ j2) :
    SlotDisj (mSlot sb i1 j1) (mSlot sb i2 j2) := by
  have htri := triIdx_ne hi1 hj1 hi2 hj2 hne
  rw [mSlot_eq, mSlot_eq]; unfold SlotDisj; omega

lemma holdsBasis_of_memEqOutsideBareiss {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {s t : State} {B : Basis k} (hB : HoldsBasis s B)
    (hm : MemEqOutsideBareiss regions.scratch.1 s t) : HoldsBasis t B := by
  intro r c
  have hsb := env.scratch_base_eq
  have hacc := env.b_access r.isLt c.isLt false
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hidx : r.val * k + c.val < k * k := by
    have h1 : (r.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    have h2 : r.val * k + k = (r.val + 1) * k := by rw [Nat.succ_mul]
    omega
  rw [hm (BitVec.ofNat 64 (bAddr k r.val c.val)) (Or.inl (by unfold bAddr; rw [hacc.1, hsb]; omega))]
  exact hB r c

lemma t4_preserved_of_memEqOutsideBareiss {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {s t : State} (hm : MemEqOutsideBareiss regions.scratch.1 s t) :
    readBigS t (tSlot regions.scratch.1 4) = readBigS s (tSlot regions.scratch.1 4) := by
  apply readBigS_eq_of_limbs
  intro i hi
  have hlt := env.scratch_end_lt
  apply hm (BitVec.ofNat 64 (tSlot regions.scratch.1 4 + 8 * i))
  right; left
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold tSlot SCRATCH_BYTES at *; omega)]
  unfold tSlot; omega

/-! ## BitVec Address-Calculation Helpers -/

lemma bv_shl3_small {n : Nat} (hn : n < 2 ^ 30) :
    BitVec.ofNat 64 n <<< (3 : Nat) = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

lemma bv_mul_small {a b : Nat} (ha : a < 2 ^ 20) (hb : b < 2 ^ 20) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  have hprod : a * b < 2 ^ 64 := by
    have : a * b < 2 ^ 20 * 2 ^ 20 := Nat.mul_lt_mul'' ha hb
    omega
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt hprod]

lemma bv_add_small {a b : Nat} (hab : a + b < 2 ^ 30) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show a + b < 2 ^ 64 by omega)]

lemma bAddr_calc {k r c : Nat} (hk : k ≤ 8) (hr : r < k) (hc : c < k) :
    (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) +
      ((BitVec.ofNat 64 r * BitVec.ofNat 64 k) <<< (3 : Nat))) +
      (BitVec.ofNat 64 c <<< (3 : Nat)) =
    BitVec.ofNat 64 (bAddr k r c) := by
  have hidx : r * k + c < 64 := by
    have h1 : (r + 1) * k ≤ 64 := Nat.mul_le_mul (show r + 1 ≤ 8 by omega) hk
    have h2 : r * k + k = (r + 1) * k := by rw [Nat.succ_mul]
    omega
  rw [bv_mul_small (by omega) (by omega), bv_shl3_small (by omega), bv_shl3_small (by omega),
      bv_add_small (by unfold DIMENSION_INPUT_BASE; omega),
      bv_add_small (by unfold DIMENSION_INPUT_BASE; omega)]
  exact congrArg (BitVec.ofNat 64) (by unfold bAddr; omega)

lemma bge_lt_false {a b : Nat} (ha : a < 2 ^ 30) (hb : b < 2 ^ 30) (hlt : a < b) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true := by
  rw [BitVec.slt_eq_decide]
  have h1 : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  have h2 : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  rw [h1, h2, decide_eq_true_eq]; omega

lemma bge_ge_true {a b : Nat} (ha : a < 2 ^ 30) (hb : b < 2 ^ 30) (hge : b ≤ a) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  rw [BitVec.slt_eq_decide]
  have h1 : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  have h2 : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  rw [h1, h2, decide_eq_false_iff_not]; omega

lemma bv_add_one {n : Nat} (hn : n + 1 < 2 ^ 30) :
    BitVec.ofNat 64 n + signExtend12 1 = BitVec.ofNat 64 (n + 1) :=
  addr_add_imm (base := n) (off := 1) (by omega) (by decide)

lemma bv_sub_one {n : Nat} (hn1 : 1 ≤ n) (hn : n < 2 ^ 30) :
    BitVec.ofNat 64 n + signExtend12 (-1) = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hm1 : (signExtend12 (-1 : BitVec 12)).toNat = 2 ^ 64 - 1 := by decide
  rw [BitVec.toNat_add, hm1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n - 1 < 2 ^ 64 by omega)]
  omega

/-- Reusable 4-instruction `call_M_addr(rd, ri, rj)` helper calling `m_addr` (`PC 464..472`):
    `ADDI x5, ri, 0; ADDI x6, rj, 0; JAL x7, m_addr; ADDI rd, x5, 0`.
    Returns an opaque state `t` in `≤ 14` cycles, setting `rd := mSlot sb i j`. -/
lemma step_call_m_addr {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {pc0 i j : Nat} {rd ri rj : Reg} {jalImm : BitVec 21} {s : State}
    (hpc0 : pc0 + 4 < 2 ^ 40) (hi : i < 8) (hj : j ≤ i)
    (hrd0 : rd ≠ .x0) (hrj5 : rj ≠ .x5)
    (hpc : s.pc = pcAddr pc0)
    (hd0 : (image.code[pc0]?).bind decodeInstruction = some (.base (.ADDI .x5 ri 0)))
    (hd1 : (image.code[pc0 + 1]?).bind decodeInstruction = some (.base (.ADDI .x6 rj 0)))
    (hd2 : (image.code[pc0 + 2]?).bind decodeInstruction = some (.base (.JAL .x7 jalImm)))
    (hd3 : (image.code[pc0 + 3]?).bind decodeInstruction = some (.base (.ADDI rd .x5 0)))
    (htarget : (4096 : Int) + 4 * ((pc0 + 2 : Nat) : Int) + jalImm.toInt = 4096 + 4 * (PC_m_addr : Int))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (hri : s.getReg ri = BitVec.ofNat 64 i)
    (hrj : s.getReg rj = BitVec.ofNat 64 j) :
    ∃ t : State,
      RunsLe regions s t 15 ∧
      t.pc = pcAddr (pc0 + 4) ∧
      RegsEqOutside [.x5, .x6, .x7, .x28, rd] s t ∧
      MemEq s t ∧
      t.getReg rd = BitVec.ofNat 64 (mSlot regions.scratch.1 i j) := by
  have hsb_lt := env.scratch_end_lt
  have h0 := step_ADDI (regions := regions) (s := s) (by omega) hpc hd0
  set s1 := (s.setReg .x5 (s.getReg ri + signExtend12 0)).setPC (pcAddr (pc0 + 1))
  have h1 := step_ADDI (regions := regions) (s := s1) (by omega) rfl hd1
  set s2 := (s1.setReg .x6 (s1.getReg rj + signExtend12 0)).setPC (pcAddr (pc0 + 2))
  have h2 := step_JAL (regions := regions) (s := s2) (target := PC_m_addr) (by omega) (by decide) rfl hd2 htarget
  set s3 := (s2.setReg .x7 (pcAddr (pc0 + 3))).setPC (pcAddr PC_m_addr)
  have hs3_s0 : s3.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by
    simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs0]
  have hs3_x5 : s3.getReg .x5 = BitVec.ofNat 64 i := by
    simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hri]
    exact addr_add_zero i (by omega)
  have hs3_x6 : s3.getReg .x6 = BitVec.ofNat 64 j := by
    simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true,
      getReg_setReg_ne _ _ hrj5, hrj]
    exact addr_add_zero j (by omega)
  have hs3_x7 : s3.getReg .x7 = pcAddr (pc0 + 3) := by
    simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  obtain ⟨s4, hm, hpc4, hreg4, hmem4, hs4_x5⟩ :=
    m_addr_spec env hi hj (by omega) rfl hs3_s0 hs3_x5 hs3_x6 hs3_x7
  have h3 := step_ADDI (regions := regions) (s := s4) (by omega) hpc4 hd3
  set t := (s4.setReg rd (s4.getReg .x5 + signExtend12 0)).setPC (pcAddr (pc0 + 4))
  have htri := triIdx_lt_36 hi hj
  have ht_rd : t.getReg rd = BitVec.ofNat 64 (mSlot regions.scratch.1 i j) := by
    have h1' : t.getReg rd = s4.getReg .x5 + signExtend12 0 := by
      simp only [t, getReg_setPC, getReg_setReg_eq, hrd0, ite_true, ite_false]
    rw [h1', hs4_x5]
    change BitVec.ofNat 64 (mSlot regions.scratch.1 i j) + signExtend12 0 = _
    rw [mSlot_eq]
    exact addr_add_zero _ (by unfold SCRATCH_BYTES at hsb_lt; omega)
  have hreg : RegsEqOutside [.x5, .x6, .x7, .x28, rd] s t := by
    intro r hr
    have h5' : r ≠ .x5 := fun h => hr (by subst h; simp)
    have h6' : r ≠ .x6 := fun h => hr (by subst h; simp)
    have h7' : r ≠ .x7 := fun h => hr (by subst h; simp)
    have h28' : r ≠ .x28 := fun h => hr (by subst h; simp)
    have hrd' : r ≠ rd := fun h => hr (by subst h; simp)
    have hstep4 : t.getReg r = s4.getReg r := by simp only [t, getReg_setPC, getReg_setReg_ne _ _ hrd']
    have hstep3 : s4.getReg r = s3.getReg r := hreg4 r (by simp [h5', h28'])
    have hstep03 : s3.getReg r = s.getReg r := by
      simp only [s3, s2, s1, getReg_setPC, getReg_setReg_ne _ _ h7', getReg_setReg_ne _ _ h6', getReg_setReg_ne _ _ h5']
    exact hstep4.trans (hstep3.trans hstep03)
  have hmem : MemEq s t := fun a => by
    have h4' : t.getMem a = s4.getMem a := by simp only [t, getMem_setPC, getMem_setReg]
    have h3' : s4.getMem a = s3.getMem a := hmem4 a
    have h03' : s3.getMem a = s.getMem a := by simp only [s3, s2, s1, getMem_setPC, getMem_setReg]
    exact h4'.trans (h3'.trans h03')
  exact ⟨t, ((((h0.trans h1).trans h2).trans hm).trans h3).weaken (by omega), rfl, hreg, hmem, ht_rd⟩

/-- Sum of triangular numbers `∑_{t=1}^{n} t*(t+1)/2` for lower-triangular Bareiss (`sumTri 7 = 84`). -/
def sumTri : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) * (n + 2) / 2 + sumTri n

lemma sumTri_le_84 {n : Nat} (hn : n ≤ 7) : sumTri n ≤ 84 := by
  interval_cases n <;> decide

/-! ## Loop 1: Exact Lower-Triangular Integer Gram Matrix Computation (PC 257..285) -/

/-- One iteration of `cb_gr_loop` (PC 263..276): accumulates `B[r, i] * B[r, j]` into `x11`. -/
private lemma cb_gr_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} {s : State} {i j r : Nat}
    (hi : i < k) (hj : j < k) (hr : r < k)
    (hB : HoldsBasis s B)
    (hpc : s.pc = pcAddr 263)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8))
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 i)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 j)
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 r) :
    ∃ t : State,
      RunsLe regions s t 16 ∧
      t.pc = pcAddr 263 ∧
      RegsEqOutside [.x5, .x6, .x7, .x11, .x23] s t ∧
      MemEq s t ∧
      t.getReg .x23 = BitVec.ofNat 64 (r + 1) ∧
      t.getReg .x11 = s.getReg .x11 +
        BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨i, hi⟩ * B ⟨r, hr⟩ ⟨j, hj⟩) := by
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_263
    (by rw [hs7, hs1]; exact bge_lt_false (by omega) (by omega) hr)
  set s1 := s.setPC (pcAddr 264)
  have h1 := step_MUL (regions := regions) (s := s1) (by decide) rfl decode_264
  set s2 := (s1.setReg .x5 (s1.getReg .x23 * s1.getReg .x9)).setPC (pcAddr 265)
  have h2 := step_SLLI (regions := regions) (s := s2) (by decide) rfl decode_265
  set s3 := (s2.setReg .x5 (s2.getReg .x5 <<< (3 : Nat))).setPC (pcAddr 266)
  have h3 := step_ADD (regions := regions) (s := s3) (by decide) rfl decode_266
  set s4 := (s3.setReg .x5 (s3.getReg .x18 + s3.getReg .x5)).setPC (pcAddr 267)
  have h4 := step_SLLI (regions := regions) (s := s4) (by decide) rfl decode_267
  set s5 := (s4.setReg .x6 (s4.getReg .x21 <<< (3 : Nat))).setPC (pcAddr 268)
  have h5 := step_ADD (regions := regions) (s := s5) (by decide) rfl decode_268
  set s6 := (s5.setReg .x6 (s5.getReg .x5 + s5.getReg .x6)).setPC (pcAddr 269)
  have h6 := step_SLLI (regions := regions) (s := s6) (by decide) rfl decode_269
  set s7 := (s6.setReg .x7 (s6.getReg .x22 <<< (3 : Nat))).setPC (pcAddr 270)
  have h7 := step_ADD (regions := regions) (s := s7) (by decide) rfl decode_270
  set s8 := (s7.setReg .x7 (s7.getReg .x5 + s7.getReg .x7)).setPC (pcAddr 271)
  have hs8_x6 : s8.getReg .x6 = BitVec.ofNat 64 (bAddr k r i) := by
    simp only [s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true,
      hs1, hs2, hs5, hs7]
    exact bAddr_calc hk8 hr hi
  have hs8_x7 : s8.getReg .x7 = BitVec.ofNat 64 (bAddr k r j) := by
    simp only [s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true,
      hs1, hs2, hs6, hs7]
    exact bAddr_calc hk8 hr hj
  have haccI := env.b_access hr hi false
  have haccJ := env.b_access hr hj false
  have hidxI : r * k + i < 64 := by
    have : (r + 1) * k ≤ 64 := Nat.mul_le_mul (show r + 1 ≤ 8 by omega) hk8
    have : r * k + k = (r + 1) * k := by rw [Nat.succ_mul]
    omega
  have hidxJ : r * k + j < 64 := by
    have : (r + 1) * k ≤ 64 := Nat.mul_le_mul (show r + 1 ≤ 8 by omega) hk8
    have : r * k + k = (r + 1) * k := by rw [Nat.succ_mul]
    omega
  have haddrI : s8.getReg .x6 + signExtend12 0 = BitVec.ofNat 64 (bAddr k r i) := by
    rw [hs8_x6]; exact addr_add_zero (bAddr k r i) (by unfold bAddr DIMENSION_INPUT_BASE; omega)
  have h8 := step_LD (regions := regions) (s := s8) (by decide) rfl decode_271
    (by rw [haddrI]; exact haccI.2.1) (by rw [haddrI]; exact haccI.2.2.1) (by rw [haddrI]; exact haccI.2.2.2)
  set s9 := (s8.setReg .x6 (s8.getMem (s8.getReg .x6 + signExtend12 0))).setPC (pcAddr 272)
  have haddrJ : s9.getReg .x7 + signExtend12 0 = BitVec.ofNat 64 (bAddr k r j) := by
    simp only [s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs8_x7]
    exact addr_add_zero (bAddr k r j) (by unfold bAddr DIMENSION_INPUT_BASE; omega)
  have h9 := step_LD (regions := regions) (s := s9) (by decide) rfl decode_272
    (by rw [haddrJ]; exact haccJ.2.1) (by rw [haddrJ]; exact haccJ.2.2.1) (by rw [haddrJ]; exact haccJ.2.2.2)
  set s10 := (s9.setReg .x7 (s9.getMem (s9.getReg .x7 + signExtend12 0))).setPC (pcAddr 273)
  have h10 := step_MUL (regions := regions) (s := s10) (by decide) rfl decode_273
  set s11 := (s10.setReg .x6 (s10.getReg .x6 * s10.getReg .x7)).setPC (pcAddr 274)
  have h11 := step_ADD (regions := regions) (s := s11) (by decide) rfl decode_274
  set s12 := (s11.setReg .x11 (s11.getReg .x11 + s11.getReg .x6)).setPC (pcAddr 275)
  have h12 := step_ADDI (regions := regions) (s := s12) (by decide) rfl decode_275
  set s13 := (s12.setReg .x23 (s12.getReg .x23 + signExtend12 1)).setPC (pcAddr 276)
  have h13 := step_JAL (regions := regions) (s := s13) (target := 263) (by decide) (by decide) rfl decode_276 (by decide)
  set t := (s13.setReg .x0 (pcAddr 277)).setPC (pcAddr 263)
  have hmem : MemEq s t := fun _ => by
    simp only [t, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
  have hreg : RegsEqOutside [.x5, .x6, .x7, .x11, .x23] s t := by
    intro reg hreg
    have h5' : reg ≠ .x5 := fun h => hreg (by subst h; decide)
    have h6' : reg ≠ .x6 := fun h => hreg (by subst h; decide)
    have h7' : reg ≠ .x7 := fun h => hreg (by subst h; decide)
    have h11' : reg ≠ .x11 := fun h => hreg (by subst h; decide)
    have h23' : reg ≠ .x23 := fun h => hreg (by subst h; decide)
    have hx0 : ∀ (st : State) (v : Word), (st.setReg .x0 v).getReg reg = st.getReg reg := fun _ _ => rfl
    simp only [t, getReg_setPC, hx0, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
      getReg_setReg_ne _ _ h23', getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h7',
      getReg_setReg_ne _ _ h6', getReg_setReg_ne _ _ h5']
  have ht_x23 : t.getReg .x23 = BitVec.ofNat 64 (r + 1) := by
    have hx0 : (s13.setReg .x0 (pcAddr 277)).getReg .x23 = s13.getReg .x23 := rfl
    simp only [t, getReg_setPC, hx0, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
      getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs7]
    exact bv_add_one (by omega)
  have ht_x11 : t.getReg .x11 = s.getReg .x11 + BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨i, hi⟩ * B ⟨r, hr⟩ ⟨j, hj⟩) := by
    have hx0 : (s13.setReg .x0 (pcAddr 277)).getReg .x11 = s13.getReg .x11 := rfl
    have h10_6 : s10.getReg .x6 = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨i, hi⟩) := by
      simp only [s10, s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, haddrI]
      simp only [s8, s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
      exact hB ⟨r, hr⟩ ⟨i, hi⟩
    have h10_7 : s10.getReg .x7 = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨j, hj⟩) := by
      simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, haddrJ]
      simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
      exact hB ⟨r, hr⟩ ⟨j, hj⟩
    have h11_11 : s11.getReg .x11 = s.getReg .x11 := by
      simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    simp only [t, getReg_setPC, hx0, s13, s12, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, h11_11]
    simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, h10_6, h10_7]
    rw [BitVec.ofInt_mul]
  have hruns := ((((((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).trans h11).trans h12).trans h13
  exact ⟨t, hruns.weaken (by omega), rfl, hreg, hmem, ht_x23, ht_x11⟩

/-- Full `cb_gr_loop` (PC 263..277): finishes dot product `∑_{r=r0}^{k-1} B[r,i]*B[r,j]` in `x11`. -/
private lemma cb_gr_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} {i j : Nat} (hi : i < k) (hj : j < k) :
    ∀ (rem : Nat), rem ≤ k → ∀ (s : State),
      HoldsBasis s B →
      s.pc = pcAddr 263 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) →
      s.getReg .x21 = BitVec.ofNat 64 i →
      s.getReg .x22 = BitVec.ofNat 64 j →
      s.getReg .x23 = BitVec.ofNat 64 (k - rem) →
      ∃ t : State,
        RunsLe regions s t (16 * rem + 1) ∧
        t.pc = pcAddr 277 ∧
        RegsEqOutside [.x5, .x6, .x7, .x11, .x23] s t ∧
        MemEq s t ∧
        t.getReg .x11 = s.getReg .x11 +
          BitVec.ofInt 64 (∑ r ∈ Finset.Ico (k - rem) k,
            if hr : r < k then B ⟨r, hr⟩ ⟨i, hi⟩ * B ⟨r, hr⟩ ⟨j, hj⟩ else 0) := by
  intro rem
  induction rem with
  | zero =>
    intro _ s _ hpc hs1 _ _ _ hs7
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 277) (by decide) (by decide) hpc decode_263 (by decide)
      (by rw [hs7, hs1]; simp only [Nat.sub_zero]; exact bge_ge_true (by omega) (by omega) le_rfl)
    refine ⟨s.setPC (pcAddr 277), h0.weaken (by omega), rfl,
      (RegsEqOutside.refl _ _).setPC_right, fun _ => getMem_setPC _ _ _, ?_⟩
    simp only [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty, getReg_setPC]
    change s.getReg .x11 = s.getReg .x11 + BitVec.ofInt 64 0
    have hz : BitVec.ofInt 64 0 = 0#64 := rfl
    rw [hz, BitVec.add_zero]
  | succ rem' ih =>
    intro hrem s hB hpc hs1 hs2 hs5 hs6 hs7
    have hr : k - (rem' + 1) < k := by omega
    obtain ⟨s1, hstep, hpc1, hreg1, hmem1, hx23_1, hx11_1⟩ :=
      cb_gr_step env hi hj hr hB hpc hs1 hs2 hs5 hs6 hs7
    have hB1 : HoldsBasis s1 B := fun r c => (hmem1 _).trans (hB r c)
    have hx23_1' : s1.getReg .x23 = BitVec.ofNat 64 (k - rem') := by
      rw [hx23_1]; exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨t, hrest, hpc_t, hreg_t, hmem_t, hx11_t⟩ :=
      ih (by omega) s1 hB1 hpc1 (by rw [hreg1 .x9 (by decide), hs1])
        (by rw [hreg1 .x18 (by decide), hs2]) (by rw [hreg1 .x21 (by decide), hs5])
        (by rw [hreg1 .x22 (by decide), hs6]) hx23_1'
    have hsum : ∑ r ∈ Finset.Ico (k - (rem' + 1)) k,
          (if hr' : r < k then B ⟨r, hr'⟩ ⟨i, hi⟩ * B ⟨r, hr'⟩ ⟨j, hj⟩ else 0) =
        B ⟨k - (rem' + 1), hr⟩ ⟨i, hi⟩ * B ⟨k - (rem' + 1), hr⟩ ⟨j, hj⟩ +
        ∑ r ∈ Finset.Ico (k - rem') k,
          (if hr' : r < k then B ⟨r, hr'⟩ ⟨i, hi⟩ * B ⟨r, hr'⟩ ⟨j, hj⟩ else 0) := by
      rw [show k - rem' = (k - (rem' + 1)) + 1 by omega]
      rw [Finset.sum_eq_sum_Ico_succ_bot hr]
      simp [hr]
    refine ⟨t, (hstep.trans hrest).weaken (by omega), hpc_t, hreg1.trans hreg_t,
      fun a => (hmem_t a).trans (hmem1 a), ?_⟩
    rw [hx11_t, hx11_1, hsum, BitVec.ofInt_add]
    exact BitVec.add_assoc _ _ _

/-- One iteration of `cb_gj_loop` (PC 260..283) for `j ≤ i`: computes and stores `M[i, j] = G[i, j]`. -/
private lemma cb_gj_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hcol : ∀ l : Fin k, normSq (col B l) < (2 : ℝ) ^ 41)
    {s : State} {i j : Nat} (hi : i < k) (hji : j ≤ i)
    (hB : HoldsBasis s B)
    (hpc : s.pc = pcAddr 260)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8))
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 i)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 j) :
    ∃ t : State,
      RunsLe regions s t 210 ∧
      t.pc = pcAddr 260 ∧
      RegsEqOutside ClobBareiss s t ∧
      MemEqOutside (mSlot regions.scratch.1 i j) (mSlot regions.scratch.1 i j + 72) s t ∧
      t.getReg .x21 = BitVec.ofNat 64 i ∧
      t.getReg .x22 = BitVec.ofNat 64 (j + 1) ∧
      readBigS t (mSlot regions.scratch.1 i j) = bareissInt B 0 ⟨i, hi⟩ ⟨j, by omega⟩ := by
  set sb := regions.scratch.1
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hj : j < k := by omega
  have h0 := step_BLT_notTaken (regions := regions) (s := s) (by decide) hpc decode_260
    (by rw [hs5, hs6]; exact bge_ge_true (by omega) (by omega) hji)
  set s1 := s.setPC (pcAddr 261)
  have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_261
  set s2 := (s1.setReg .x11 (s1.getReg .x0 + signExtend12 0)).setPC (pcAddr 262)
  have h2 := step_ADDI (regions := regions) (s := s2) (by decide) rfl decode_262
  set s3 := (s2.setReg .x23 (s2.getReg .x0 + signExtend12 0)).setPC (pcAddr 263)
  have hpre1 := (h0.trans h1).trans h2
  have hs3_x11 : s3.getReg .x11 = 0 := by
    simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
  have hs3_x23 : s3.getReg .x23 = BitVec.ofNat 64 (k - k) := by
    simp only [Nat.sub_self, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
  have hreg_s3 : RegsEqOutside ClobBareiss s s3 := by
    intro r hr
    have h11 : r ≠ .x11 := fun h => hr (by subst h; decide)
    have h23 : r ≠ .x23 := fun h => hr (by subst h; decide)
    simp only [s3, s2, s1, getReg_setPC, getReg_setReg_ne _ _ h23, getReg_setReg_ne _ _ h11]
  have hmem_s3 : MemEq s s3 := fun _ => by simp only [s3, s2, s1, getMem_setPC, getMem_setReg]
  obtain ⟨s4, hgr, hpc4, hreg4, hmem4, hx11_4⟩ :=
    cb_gr_loop env hi hj k le_rfl s3 (fun r c => (hmem_s3 _).trans (hB r c)) rfl
      (by rw [hreg_s3 .x9 (by decide), hs1]) (by rw [hreg_s3 .x18 (by decide), hs2])
      (by simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5])
      (by simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6])
      hs3_x23
  -- PC 277..281: call_M_addr(x10, x21, x22); bi_from_s64(x10, x11)
  have hs4_s0 : s4.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg4 .x8 (by decide), hreg_s3 .x8 (by decide), hs0]
  have hs4_x21 : s4.getReg .x21 = BitVec.ofNat 64 i := by
    rw [hreg4 .x21 (by decide)]; simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5]
  have hs4_x22 : s4.getReg .x22 = BitVec.ofNat 64 j := by
    rw [hreg4 .x22 (by decide)]; simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6]
  obtain ⟨s5, hm_addr, hpc5, hreg5, hmem5, hs5_x10⟩ :=
    step_call_m_addr env (pc0 := 277) (i := i) (j := j) (by decide) (by omega) hji (by decide) (by decide)
      hpc4 decode_277 decode_278 decode_279 decode_280 (by decide) hs4_s0 hs4_x21 hs4_x22
  have h9 := step_JAL (regions := regions) (s := s5) (target := PC_bi_from_s64) (by decide) (by decide) hpc5 decode_281 (by decide)
  set s6 := (s5.setReg .x1 (pcAddr 282)).setPC (pcAddr PC_bi_from_s64)
  have hs6_ra : s6.getReg .x1 = pcAddr 282 := by simp only [s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hs6_x10 : s6.getReg .x10 = BitVec.ofNat 64 (mSlot sb i j) := by
    simp only [s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5_x10]; rfl
  have hs6_x11 : s6.getReg .x11 = BitVec.ofInt 64 (bareissInt B 0 ⟨i, hi⟩ ⟨j, hj⟩) := by
    have heq : s6.getReg .x11 = s4.getReg .x11 := by
      simp only [s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
      exact hreg5 .x11 (by decide)
    rw [heq, hx11_4, hs3_x11, show (0 : Word) = 0#64 from rfl, BitVec.zero_add, bareissInt_zero]
    apply congrArg (BitVec.ofInt 64)
    simp only [Nat.sub_self, ← Finset.range_eq_Ico]
    have hf : ∑ r : Fin k, B r ⟨i, hi⟩ * B r ⟨j, hj⟩ =
        ∑ r : Fin k, (if hr : r.val < k then B ⟨r.val, hr⟩ ⟨i, hi⟩ * B ⟨r.val, hr⟩ ⟨j, hj⟩ else 0) :=
      Finset.sum_congr rfl fun r _ => by simp [r.isLt]
    rw [hf, Fin.sum_univ_eq_sum_range (fun r => if hr : r < k then B ⟨r, hr⟩ ⟨i, hi⟩ * B ⟨r, hr⟩ ⟨j, hj⟩ else 0) k]
  have hreg_s46 : RegsEqOutside ClobBareiss s4 s6 := by
    intro r hr
    have h1' : r ≠ .x1 := fun h => hr (by subst h; decide)
    simp only [s6, getReg_setPC, getReg_setReg_ne _ _ h1']
    exact (hreg5.mono (by decide)) r hr
  have hmem_s46 : MemEq s4 s6 := fun a =>
    (show s6.getMem a = s5.getMem a from rfl).trans (hmem5 a)
  obtain ⟨s7, hfrom, hpc7, hreg7, hmem7, hm_val⟩ :=
    bi_from_s64_spec env (valid_mSlot env (by omega) hji) (by decide) rfl hs6_ra hs6_x10 hs6_x11
  -- PC 282..283: j := j + 1, JAL x0, -92 (-> 260)
  have h10 := step_ADDI (regions := regions) (s := s7) (by decide) hpc7 decode_282
  set s8 := (s7.setReg .x22 (s7.getReg .x22 + signExtend12 1)).setPC (pcAddr 283)
  have h11 := step_JAL (regions := regions) (s := s8) (target := 260) (by decide) (by decide) rfl decode_283 (by decide)
  set t := (s8.setReg .x0 (pcAddr 284)).setPC (pcAddr 260)
  have hreg_all : RegsEqOutside ClobBareiss s t := by
    have h1' := ((hreg_s3.trans (hreg4.mono (by decide))).trans hreg_s46).trans (hreg7.mono ClobLeaf_sub_Bareiss)
    intro r hr
    have h22 : r ≠ .x22 := fun h => hr (by subst h; decide)
    have hx0 : (s8.setReg .x0 (pcAddr 284)).getReg r = s8.getReg r := rfl
    simp only [t, getReg_setPC, hx0, s8, getReg_setReg_ne _ _ h22]; exact h1' r hr
  have hmem_all : MemEqOutside (mSlot sb i j) (mSlot sb i j + 72) s t := by
    intro a ha
    have hm1 : s6.getMem a = s.getMem a := (hmem_s46 a).trans ((hmem4 a).trans (hmem_s3 a))
    have hm2 : s7.getMem a = s6.getMem a := hmem7 a ha
    have hm3 : t.getMem a = s7.getMem a := by simp only [t, s8, getMem_setPC, getMem_setReg]
    exact hm3.trans (hm2.trans hm1)
  have hs7_x21 : s7.getReg .x21 = BitVec.ofNat 64 i := by
    rw [hreg7 .x21 (by decide)]; simp only [s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg5 .x21 (by decide), hs4_x21]
  have hs7_x22 : s7.getReg .x22 = BitVec.ofNat 64 j := by
    rw [hreg7 .x22 (by decide)]; simp only [s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg5 .x22 (by decide), hs4_x22]
  have ht_x21 : t.getReg .x21 = BitVec.ofNat 64 i := by
    have hx0 : (s8.setReg .x0 (pcAddr 284)).getReg .x21 = s8.getReg .x21 := rfl
    simp only [t, getReg_setPC, hx0, s8, getReg_setReg_eq, reduceCtorEq, ite_false, hs7_x21]
  have ht_x22 : t.getReg .x22 = BitVec.ofNat 64 (j + 1) := by
    have hx0 : (s8.setReg .x0 (pcAddr 284)).getReg .x22 = s8.getReg .x22 := rfl
    simp only [t, getReg_setPC, hx0, s8, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs7_x22]
    exact bv_add_one (by omega)
  have hval : readBigS t (mSlot sb i j) = bareissInt B 0 ⟨i, hi⟩ ⟨j, hj⟩ := by
    have hfit : |bareissInt B 0 ⟨i, hi⟩ ⟨j, hj⟩| < (2 : Int) ^ 63 := by
      rw [bareissInt_zero]
      exact lt_trans (gramEntry_abs_lt B ⟨i, hi⟩ ⟨j, hj⟩ (hcol _) (hcol _)) (by norm_num)
    have htoInt : (BitVec.ofInt 64 (bareissInt B 0 ⟨i, hi⟩ ⟨j, hj⟩)).toInt = bareissInt B 0 ⟨i, hi⟩ ⟨j, hj⟩ := by
      rw [BitVec.toInt_ofInt]
      have h1 : -(2 : Int) ^ 63 ≤ bareissInt B 0 ⟨i, hi⟩ ⟨j, hj⟩ := by linarith [(abs_lt.mp hfit).1]
      have h2 : bareissInt B 0 ⟨i, hi⟩ ⟨j, hj⟩ < (2 : Int) ^ 63 := (abs_lt.mp hfit).2
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [show readBigS t (mSlot sb i j) = readBigS s7 (mSlot sb i j) from
          readBigS_eq_of_limbs fun _ _ => by simp only [t, s8, slotLimb, getMem_setPC, getMem_setReg],
        hm_val, htoInt]
  have hruns := (((((hpre1.trans hgr).trans hm_addr).trans h9).trans hfrom).trans h10).trans h11
  exact ⟨t, hruns.weaken (by omega), rfl, hreg_all, hmem_all, ht_x21, ht_x22, hval⟩

/-- Full `cb_gj_loop` for fixed row `i`: fills `M[i, j] = bareissInt B 0 i j` for `j ∈ [i + 1 - rem, i]`. -/
private lemma cb_gj_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hcol : ∀ l : Fin k, normSq (col B l) < (2 : ℝ) ^ 41)
    {i : Nat} (hi : i < k) :
    ∀ (rem : Nat), rem ≤ i + 1 → ∀ (s : State),
      HoldsBasis s B →
      s.pc = pcAddr 260 →
      s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) →
      s.getReg .x21 = BitVec.ofNat 64 i →
      s.getReg .x22 = BitVec.ofNat 64 (i + 1 - rem) →
      ∃ t : State,
        RunsLe regions s t (210 * rem + 1) ∧
        t.pc = pcAddr 284 ∧
        RegsEqOutside ClobBareiss s t ∧
        MemEqOutsideBareiss regions.scratch.1 s t ∧
        t.getReg .x21 = BitVec.ofNat 64 i ∧
        (∀ i' j', i' < k → j' ≤ i' → (i' ≠ i ∨ j' < i + 1 - rem) →
          readBigS t (mSlot regions.scratch.1 i' j') = readBigS s (mSlot regions.scratch.1 i' j')) ∧
        (∀ j', i + 1 - rem ≤ j' → (hj' : j' ≤ i) →
          readBigS t (mSlot regions.scratch.1 i j') = bareissInt B 0 ⟨i, hi⟩ ⟨j', by omega⟩) := by
  intro rem
  induction rem with
  | zero =>
    intro _ s _ hpc _ _ _ hs5 hs6
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have h0 := step_BLT_taken (regions := regions) (s := s) (target := 284) (by decide) (by decide) hpc decode_260 (by decide)
      (by rw [hs5, hs6]; simp only [Nat.sub_zero]; exact bge_lt_false (by omega) (by omega) (by omega))
    exact ⟨s.setPC (pcAddr 284), h0.weaken (by omega), rfl,
      (RegsEqOutside.refl _ _).setPC_right, (MemEqOutsideBareiss.refl _ _).setPC_right,
      by simp only [getReg_setPC, hs5],
      fun _ _ _ _ _ => rfl, fun _ h1 h2 => by omega⟩
  | succ rem' ih =>
    intro hrem s hB hpc hs0 hs1 hs2 hs5 hs6
    set sb := regions.scratch.1
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have hsb_lt := env.scratch_end_lt
    set j := i + 1 - (rem' + 1)
    have hji : j ≤ i := by omega
    obtain ⟨s1, hstep, hpc1, hreg1, hmem1, hx21_1, hx22_1, hm1⟩ :=
      cb_gj_step env hcol hi hji hB hpc hs0 hs1 hs2 hs5 hs6
    have htri := triIdx_lt_36 (show i < 8 by omega) hji
    have hmb1 : MemEqOutsideBareiss sb s s1 :=
      MemEqOutsideBareiss.ofSlot (base := mSlot sb i j)
        (Or.inr ⟨by rw [mSlot_eq]; omega, by rw [mSlot_eq]; unfold SCRATCH_BYTES; omega⟩) hmem1
    have hB1 := holdsBasis_of_memEqOutsideBareiss env hB hmb1
    have hx22_1' : s1.getReg .x22 = BitVec.ofNat 64 (i + 1 - rem') := by
      rw [hx22_1]; exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨t, hrest, hpc_t, hreg_t, hmb_t, hx21_t, hpres_t, hfill_t⟩ :=
      ih (by omega) s1 hB1 hpc1 (by rw [hreg1 .x8 (by decide), hs0])
        (by rw [hreg1 .x9 (by decide), hs1]) (by rw [hreg1 .x18 (by decide), hs2]) hx21_1 hx22_1'
    refine ⟨t, (hstep.trans hrest).weaken (by omega), hpc_t, hreg1.trans hreg_t, hmb1.trans hmb_t,
      hx21_t, ?_, ?_⟩
    · intro i' j' hi' hj' hcond
      have hne : i' ≠ i ∨ j' ≠ j := by rcases hcond with h | h; exact Or.inl h; exact Or.inr (by omega)
      have hcond' : i' ≠ i ∨ j' < i + 1 - rem' := by rcases hcond with h | h; exact Or.inl h; exact Or.inr (by omega)
      rw [hpres_t i' j' hi' hj' hcond']
      have htri' := triIdx_lt_36 (show i' < 8 by omega) hj'
      exact readBigS_frame (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb_lt; omega)
        (mSlot_disj_mSlot (by omega) hj' (by omega) hji hne) hmem1
    · intro j' hj'1 hj'2
      by_cases heq : j' = j
      · subst heq
        rw [hpres_t i j hi hji (Or.inr (by omega)), hm1]
      · exact hfill_t j' (by omega) hj'2

/-- Full `cb_gi_loop` (PC 258..286): computes entire lower-triangular Gram matrix `M[i, j] = bareissInt B 0 i j`. -/
private lemma cb_gram_phase {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hcol : ∀ l : Fin k, normSq (col B l) < (2 : ℝ) ^ 41) :
    ∀ (rem : Nat), rem ≤ k → ∀ (s : State),
      HoldsBasis s B →
      s.pc = pcAddr 258 →
      s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) →
      s.getReg .x21 = BitVec.ofNat 64 (k - rem) →
      ∃ t : State,
        RunsLe regions s t (1700 * rem + 1) ∧
        t.pc = pcAddr 286 ∧
        RegsEqOutside ClobBareiss s t ∧
        MemEqOutsideBareiss regions.scratch.1 s t ∧
        (∀ i' j', i' < k - rem → j' ≤ i' →
          readBigS t (mSlot regions.scratch.1 i' j') = readBigS s (mSlot regions.scratch.1 i' j')) ∧
        (∀ i' j', k - rem ≤ i' → (hi' : i' < k) → (hji' : j' ≤ i') →
          readBigS t (mSlot regions.scratch.1 i' j') = bareissInt B 0 ⟨i', hi'⟩ ⟨j', by omega⟩) := by
  intro rem
  induction rem with
  | zero =>
    intro _ s _ hpc _ hs1 _ hs5
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 286) (by decide) (by decide) hpc decode_258 (by decide)
      (by rw [hs5, hs1]; simp only [Nat.sub_zero]; exact bge_ge_true (by omega) (by omega) le_rfl)
    exact ⟨s.setPC (pcAddr 286), h0.weaken (by omega), rfl,
      (RegsEqOutside.refl _ _).setPC_right, (MemEqOutsideBareiss.refl _ _).setPC_right,
      fun _ _ _ _ => rfl, fun _ _ h1 h2 => by omega⟩
  | succ rem' ih =>
    intro hrem s hB hpc hs0 hs1 hs2 hs5
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    set i := k - (rem' + 1)
    have hi : i < k := by omega
    have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_258
      (by rw [hs5, hs1]; exact bge_lt_false (by omega) (by omega) hi)
    set s1 := s.setPC (pcAddr 259)
    have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_259
    set s2 := (s1.setReg .x22 (s1.getReg .x0 + signExtend12 0)).setPC (pcAddr 260)
    have hreg_s2 : RegsEqOutside ClobBareiss s s2 := by
      intro r hr; have h22 : r ≠ .x22 := fun h => hr (by subst h; decide)
      simp only [s2, s1, getReg_setPC, getReg_setReg_ne _ _ h22]
    have hmb_s2 : MemEqOutsideBareiss regions.scratch.1 s s2 :=
      MemEqOutsideBareiss.ofMemEq fun _ => by simp only [s2, s1, getMem_setPC, getMem_setReg]
    obtain ⟨s3, hgj, hpc3, hreg3, hmb3, hx21_3, hpres3, hfill3⟩ :=
      cb_gj_loop env hcol hi (i + 1) le_rfl s2 (holdsBasis_of_memEqOutsideBareiss env hB hmb_s2) rfl
        (by rw [hreg_s2 .x8 (by decide), hs0]) (by rw [hreg_s2 .x9 (by decide), hs1])
        (by rw [hreg_s2 .x18 (by decide), hs2])
        (by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5])
        (by simp only [Nat.sub_self, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
    have h2 := step_ADDI (regions := regions) (s := s3) (by decide) hpc3 decode_284
    set s4 := (s3.setReg .x21 (s3.getReg .x21 + signExtend12 1)).setPC (pcAddr 285)
    have h3 := step_JAL (regions := regions) (s := s4) (target := 258) (by decide) (by decide) rfl decode_285 (by decide)
    set s5 := (s4.setReg .x0 (pcAddr 286)).setPC (pcAddr 258)
    have hreg_s35 : RegsEqOutside ClobBareiss s3 s5 := by
      intro r hr; have h21 : r ≠ .x21 := fun h => hr (by subst h; decide)
      have hx0 : (s4.setReg .x0 (pcAddr 286)).getReg r = s4.getReg r := rfl
      simp only [s5, getReg_setPC, hx0, s4, getReg_setReg_ne _ _ h21]
    have hmb_s35 : MemEqOutsideBareiss regions.scratch.1 s3 s5 :=
      MemEqOutsideBareiss.ofMemEq fun _ => by simp only [s5, s4, getMem_setPC, getMem_setReg]
    have hreg_pre := (hreg_s2.trans hreg3).trans hreg_s35
    have hmb_pre := (hmb_s2.trans hmb3).trans hmb_s35
    have hs5_x21 : s5.getReg .x21 = BitVec.ofNat 64 (k - rem') := by
      simp only [s5, getReg_setPC, s4, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx21_3]
      rw [bv_add_one (by omega)]; exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨t, hrest, hpc_t, hreg_t, hmb_t, hpres_t, hfill_t⟩ :=
      ih (by omega) s5 (holdsBasis_of_memEqOutsideBareiss env hB hmb_pre) rfl
        (by rw [hreg_pre .x8 (by decide), hs0]) (by rw [hreg_pre .x9 (by decide), hs1])
        (by rw [hreg_pre .x18 (by decide), hs2]) hs5_x21
    have hruns := ((((h0.trans h1).trans hgj).trans h2).trans h3).trans hrest
    refine ⟨t, hruns.weaken (by omega), hpc_t, hreg_pre.trans hreg_t, hmb_pre.trans hmb_t, ?_, ?_⟩
    · intro i' j' hi' hj'
      rw [hpres_t i' j' (by omega) hj']
      have heq53 : readBigS s5 (mSlot regions.scratch.1 i' j') = readBigS s3 (mSlot regions.scratch.1 i' j') :=
        readBigS_eq_of_limbs fun _ _ => by simp only [s5, s4, slotLimb, getMem_setPC, getMem_setReg]
      rw [heq53, hpres3 i' j' (by omega) hj' (Or.inl (by omega))]
      exact readBigS_eq_of_limbs fun _ _ => by simp only [s2, s1, slotLimb, getMem_setPC, getMem_setReg]
    · intro i' j' hi'1 hi'2 hj'2
      by_cases heq : i' = i
      · subst heq
        rw [hpres_t i j' (by omega) hj'2]
        have heq53 : readBigS s5 (mSlot regions.scratch.1 i j') =
            readBigS s3 (mSlot regions.scratch.1 i j') :=
          readBigS_eq_of_limbs fun _ _ => by simp only [s5, s4, slotLimb, getMem_setPC, getMem_setReg]
        rw [heq53]
        exact hfill3 j' (by omega) hj'2
      · exact hfill_t i' j' (by omega) hi'2 hj'2

private lemma bareiss_num_abs_lt_575 {k : Nat} (hk8 : k ≤ 8) (B : Basis k) (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hcol : ∀ l : Fin k, normSq (col B l) < (2 : ℝ) ^ 41)
    {pv : Nat} (hpv : pv + 1 < k) (i j : Fin k) :
    |bareissInt B pv ⟨pv, by omega⟩ ⟨pv, by omega⟩ * bareissInt B pv i j -
     bareissInt B pv i ⟨pv, by omega⟩ * bareissInt B pv j ⟨pv, by omega⟩| < (2 : Int) ^ 551 := by
  have hp6 : pv ≤ 6 := by omega
  have hle : 39 * pv + 41 ≤ 275 := by omega
  have h1 := lt_of_lt_of_le (bareissInt_abs_lt B hdet hgs hcol (by omega) ⟨pv, by omega⟩ ⟨pv, by omega⟩) (pow_le_pow_right₀ (by norm_num) hle)
  have h2 := lt_of_lt_of_le (bareissInt_abs_lt B hdet hgs hcol (by omega) i j) (pow_le_pow_right₀ (by norm_num) hle)
  have h3 := lt_of_lt_of_le (bareissInt_abs_lt B hdet hgs hcol (by omega) i ⟨pv, by omega⟩) (pow_le_pow_right₀ (by norm_num) hle)
  have h4 := lt_of_lt_of_le (bareissInt_abs_lt B hdet hgs hcol (by omega) j ⟨pv, by omega⟩) (pow_le_pow_right₀ (by norm_num) hle)
  have hp1 : |bareissInt B pv ⟨pv, by omega⟩ ⟨pv, by omega⟩ * bareissInt B pv i j| < (2 : Int) ^ 550 := by
    rw [abs_mul, show (550 : Nat) = 275 + 275 by decide, pow_add]; exact mul_lt_mul'' h1 h2 (abs_nonneg _) (abs_nonneg _)
  have hp2 : |bareissInt B pv i ⟨pv, by omega⟩ * bareissInt B pv j ⟨pv, by omega⟩| < (2 : Int) ^ 550 := by
    rw [abs_mul, show (550 : Nat) = 275 + 275 by decide, pow_add]; exact mul_lt_mul'' h3 h4 (abs_nonneg _) (abs_nonneg _)
  calc _ ≤ _ + _ := abs_sub _ _
    _ < (2 : Int) ^ 550 + (2 : Int) ^ 550 := add_lt_add hp1 hp2
    _ = (2 : Int) ^ 551 := by rw [← mul_two, ← pow_succ]

/-! ## Loop 2: Exact Lower-Triangular Bareiss Elimination (PC 286..338) -/

/-- One inner `(p, i, j)` lower-triangular Bareiss update (`pv < j ≤ i < k`, PC 292..333):
    replaces `M[i, j]` with `(M[p,p] * M[i,j] - M[i,p] * M[j,p]) / d_p = bareissInt B (p+1) i j`. -/
private lemma cb_j_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hcol : ∀ l : Fin k, normSq (col B l) < (2 : ℝ) ^ 41)
    {s : State} {pv i j : Nat}
    (hpv : pv + 1 < k) (hi2 : i < k) (hj1 : pv < j) (hji : j ≤ i)
    (hpc : s.pc = pcAddr 292)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 pv)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 i)
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 j)
    (ht4 : readBigS s (tSlot regions.scratch.1 4) = 1)
    (hMpp : readBigS s (mSlot regions.scratch.1 pv pv) = bareissInt B pv ⟨pv, by omega⟩ ⟨pv, by omega⟩)
    (hMij : readBigS s (mSlot regions.scratch.1 i j) = bareissInt B pv ⟨i, hi2⟩ ⟨j, by omega⟩)
    (hMip : readBigS s (mSlot regions.scratch.1 i pv) = bareissInt B pv ⟨i, hi2⟩ ⟨pv, by omega⟩)
    (hMjp : readBigS s (mSlot regions.scratch.1 j pv) = bareissInt B pv ⟨j, by omega⟩ ⟨pv, by omega⟩)
    (hDprev : pv > 0 → readBigS s (mSlot regions.scratch.1 (pv - 1) (pv - 1)) = gramDet B pv) :
    ∃ t : State,
      RunsLe regions s t 165000 ∧
      t.pc = pcAddr 292 ∧
      RegsEqOutside ClobBareiss s t ∧
      MemEqOutsideSlots [mSlot regions.scratch.1 i j, tSlot regions.scratch.1 0,
        tSlot regions.scratch.1 1, tSlot regions.scratch.1 5, tSlot regions.scratch.1 6] s t ∧
      t.getReg .x21 = BitVec.ofNat 64 pv ∧
      t.getReg .x22 = BitVec.ofNat 64 i ∧
      t.getReg .x23 = BitVec.ofNat 64 (j + 1) ∧
      readBigS t (mSlot regions.scratch.1 i j) = bareissInt B (pv + 1) ⟨i, hi2⟩ ⟨j, by omega⟩ := by
  set sb := regions.scratch.1
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb_lt := env.scratch_end_lt
  have hj2 : j < k := by omega
  have hsymm : bareissInt B pv ⟨j, hj2⟩ ⟨pv, by omega⟩ = bareissInt B pv ⟨pv, by omega⟩ ⟨j, hj2⟩ :=
    bareissInt_symm B pv ⟨j, hj2⟩ ⟨pv, by omega⟩
  have hfit := bareiss_num_fits9 hk8 B hdet hgs hcol hpv ⟨i, hi2⟩ ⟨j, hj2⟩
  -- PC 292..302: T0 := M[pv, pv] * M[i, j]
  have h0 := step_BLT_notTaken (regions := regions) (s := s) (by decide) hpc decode_292
    (by rw [hs6, hs7]; exact bge_ge_true (by omega) (by omega) hji)
  set s1 := s.setPC (pcAddr 293)
  have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_293
  set s2 := (s1.setReg .x10 (s1.getReg .x8 + signExtend12 0)).setPC (pcAddr 294)
  have hs2_s0 : s2.getReg .x8 = BitVec.ofNat 64 sb := by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs0]
  have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs0]
    unfold tSlot; simp only [mul_zero, Nat.add_zero]; exact addr_add_zero sb (by unfold SCRATCH_BYTES at hsb_lt; omega)
  have hs2_x21 : s2.getReg .x21 = BitVec.ofNat 64 pv := by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5]
  have hs2_x22 : s2.getReg .x22 = BitVec.ofNat 64 i := by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6]
  have hs2_x23 : s2.getReg .x23 = BitVec.ofNat 64 j := by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs7]
  obtain ⟨s6, hm_pp, hpc6, hreg6, hmem6, hs6_x11⟩ :=
    step_call_m_addr env (pc0 := 294) (i := pv) (j := pv) (by decide) (by omega) le_rfl (by decide) (by decide)
      rfl decode_294 decode_295 decode_296 decode_297 (by decide) hs2_s0 hs2_x21 hs2_x21
  obtain ⟨s10, hm_ij, hpc10, hreg10, hmem10, hs10_x12⟩ :=
    step_call_m_addr env (pc0 := 298) (i := i) (j := j) (by decide) (by omega) hji (by decide) (by decide)
      hpc6 decode_298 decode_299 decode_300 decode_301 (by decide)
      (by rw [hreg6 .x8 (by decide), hs2_s0]) (by rw [hreg6 .x22 (by decide), hs2_x22]) (by rw [hreg6 .x23 (by decide), hs2_x23])
  have h10 := step_JAL (regions := regions) (s := s10) (target := PC_bi_mul) (by decide) (by decide) hpc10 decode_302 (by decide)
  set s11 := (s10.setReg .x1 (pcAddr 303)).setPC (pcAddr PC_bi_mul)
  have hpre1 := (((h0.trans h1).trans hm_pp).trans hm_ij).trans h10
  have hreg_s2 : RegsEqOutside ClobBareiss s s2 := by
    intro r hr; have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    simp only [s2, s1, getReg_setPC, getReg_setReg_ne _ _ h10']
  have hreg_s1011 : RegsEqOutside ClobBareiss s10 s11 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide)
    simp only [s11, getReg_setPC, getReg_setReg_ne _ _ h1']
  have hreg_s11 : RegsEqOutside ClobBareiss s s11 :=
    ((hreg_s2.trans (hreg6.mono (by decide))).trans (hreg10.mono (by decide))).trans hreg_s1011
  have hmem_s11 : MemEq s s11 := fun a =>
    (show s11.getMem a = s10.getMem a from rfl).trans ((hmem10 a).trans ((hmem6 a).trans (show s2.getMem a = s.getMem a from rfl)))
  have hs11_ra : s11.getReg .x1 = pcAddr 303 := by simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hs11_x10 : s11.getReg .x10 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg10 .x10 (by decide), hreg6 .x10 (by decide), hs2_x10]
  have hs11_x11 : s11.getReg .x11 = BitVec.ofNat 64 (mSlot sb pv pv) := by
    simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg10 .x11 (by decide), hs6_x11]
  have hs11_x12 : s11.getReg .x12 = BitVec.ofNat 64 (mSlot sb i j) := by
    simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_x12]; rfl
  obtain ⟨s12, hmul1, hpc12, hreg12, hmem12, ht0_12_u⟩ :=
    bi_mul_spec env (valid_tSlot env (by decide)) (valid_mSlot env (by omega) le_rfl)
      (valid_mSlot env (by omega) hji)
      (tSlot_disj_mSlot (by decide)) (tSlot_disj_mSlot (by decide)) (by decide)
      rfl hs11_ra hs11_x10 hs11_x11 hs11_x12
  have ht0_12_s : readBigS s12 (tSlot sb 0) =
      bareissInt B pv ⟨pv, by omega⟩ ⟨pv, by omega⟩ * bareissInt B pv ⟨i, hi2⟩ ⟨j, hj2⟩ := by
    have h11a : readBigS s11 (mSlot sb pv pv) = bareissInt B pv ⟨pv, by omega⟩ ⟨pv, by omega⟩ :=
      (readBigS_eq_of_limbs fun _ _ => hmem_s11 _).trans hMpp
    have h11b : readBigS s11 (mSlot sb i j) = bareissInt B pv ⟨i, hi2⟩ ⟨j, hj2⟩ :=
      (readBigS_eq_of_limbs fun _ _ => hmem_s11 _).trans hMij
    have hf : Fits9 (readBigS s11 (mSlot sb pv pv) * readBigS s11 (mSlot sb i j)) := by rw [h11a, h11b]; exact hfit.1
    rw [bi_mul_signed ht0_12_u hf, h11a, h11b]
  -- PC 303..312: T1 := M[i, pv] * M[j, pv]
  have hs12_s0 : s12.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg12 .x8 (by decide), hreg_s11 .x8 (by decide), hs0]
  have hs12_x21 : s12.getReg .x21 = BitVec.ofNat 64 pv := by
    rw [hreg12 .x21 (by decide)]; simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg10 .x21 (by decide), hreg6 .x21 (by decide), hs2_x21]
  have hs12_x22 : s12.getReg .x22 = BitVec.ofNat 64 i := by
    rw [hreg12 .x22 (by decide)]; simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg10 .x22 (by decide), hreg6 .x22 (by decide), hs2_x22]
  have hs12_x23 : s12.getReg .x23 = BitVec.ofNat 64 j := by
    rw [hreg12 .x23 (by decide)]; simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg10 .x23 (by decide), hreg6 .x23 (by decide), hs2_x23]
  have h11 := step_ADDI (regions := regions) (s := s12) (by decide) hpc12 decode_303
  set s13 := (s12.setReg .x10 (s12.getReg .x8 + signExtend12 72)).setPC (pcAddr 304)
  have hs13_s0 : s13.getReg .x8 = BitVec.ofNat 64 sb := by simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs12_s0]
  have hs13_x10 : s13.getReg .x10 = BitVec.ofNat 64 (tSlot sb 1) := by
    simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs12_s0]
    unfold tSlot; exact addr_add_imm (base := sb) (off := 72) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)
  have hs13_x21 : s13.getReg .x21 = BitVec.ofNat 64 pv := by simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs12_x21]
  have hs13_x22 : s13.getReg .x22 = BitVec.ofNat 64 i := by simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs12_x22]
  have hs13_x23 : s13.getReg .x23 = BitVec.ofNat 64 j := by simp only [s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs12_x23]
  obtain ⟨s17, hm_ip, hpc17, hreg17, hmem17, hs17_x11⟩ :=
    step_call_m_addr env (pc0 := 304) (i := i) (j := pv) (by decide) (by omega) (by omega) (by decide) (by decide)
      rfl decode_304 decode_305 decode_306 decode_307 (by decide) hs13_s0 hs13_x22 hs13_x21
  obtain ⟨s21, hm_jp, hpc21, hreg21, hmem21, hs21_x12⟩ :=
    step_call_m_addr env (pc0 := 308) (i := j) (j := pv) (by decide) (by omega) (by omega) (by decide) (by decide)
      hpc17 decode_308 decode_309 decode_310 decode_311 (by decide)
      (by rw [hreg17 .x8 (by decide), hs13_s0]) (by rw [hreg17 .x23 (by decide), hs13_x23]) (by rw [hreg17 .x21 (by decide), hs13_x21])
  have h21 := step_JAL (regions := regions) (s := s21) (target := PC_bi_mul) (by decide) (by decide) hpc21 decode_312 (by decide)
  set s22 := (s21.setReg .x1 (pcAddr 313)).setPC (pcAddr PC_bi_mul)
  have hpre2 := ((h11.trans hm_ip).trans hm_jp).trans h21
  have hreg_s1213 : RegsEqOutside ClobBareiss s12 s13 := by
    intro r hr; have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    simp only [s13, getReg_setPC, getReg_setReg_ne _ _ h10']
  have hreg_s2122 : RegsEqOutside ClobBareiss s21 s22 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide)
    simp only [s22, getReg_setPC, getReg_setReg_ne _ _ h1']
  have hreg_s1222 : RegsEqOutside ClobBareiss s12 s22 :=
    ((hreg_s1213.trans (hreg17.mono (by decide))).trans (hreg21.mono (by decide))).trans hreg_s2122
  have hmem_s1222 : MemEq s12 s22 := fun a =>
    (show s22.getMem a = s21.getMem a from rfl).trans ((hmem21 a).trans ((hmem17 a).trans (show s13.getMem a = s12.getMem a from rfl)))
  have hs22_ra : s22.getReg .x1 = pcAddr 313 := by simp only [s22, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hs22_x10 : s22.getReg .x10 = BitVec.ofNat 64 (tSlot sb 1) := by
    simp only [s22, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg21 .x10 (by decide), hreg17 .x10 (by decide), hs13_x10]
  have hs22_x11 : s22.getReg .x11 = BitVec.ofNat 64 (mSlot sb i pv) := by
    simp only [s22, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg21 .x11 (by decide), hs17_x11]
  have hs22_x12 : s22.getReg .x12 = BitVec.ofNat 64 (mSlot sb j pv) := by
    simp only [s22, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs21_x12]; rfl
  obtain ⟨s23, hmul2, hpc23, hreg23, hmem23, ht1_23_u⟩ :=
    bi_mul_spec env (valid_tSlot env (by decide)) (valid_mSlot env (by omega) (by omega))
      (valid_mSlot env (by omega) (by omega))
      (tSlot_disj_mSlot (by decide)) (tSlot_disj_mSlot (by decide)) (by decide)
      rfl hs22_ra hs22_x10 hs22_x11 hs22_x12
  have ht1_23_s : readBigS s23 (tSlot sb 1) =
      bareissInt B pv ⟨i, hi2⟩ ⟨pv, by omega⟩ * bareissInt B pv ⟨j, hj2⟩ ⟨pv, by omega⟩ := by
    have htri_ip := triIdx_lt_36 (show i < 8 by omega) (by omega : pv ≤ i)
    have htri_jp := triIdx_lt_36 (show j < 8 by omega) (by omega : pv ≤ j)
    have h22a : readBigS s22 (mSlot sb i pv) = bareissInt B pv ⟨i, hi2⟩ ⟨pv, by omega⟩ := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s1222 _,
          readBigS_frame (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb_lt; omega) (tSlot_disj_mSlot (by decide)).symm hmem12,
          readBigS_eq_of_limbs fun _ _ => hmem_s11 _, hMip]
    have h22b : readBigS s22 (mSlot sb j pv) = bareissInt B pv ⟨j, hj2⟩ ⟨pv, by omega⟩ := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s1222 _,
          readBigS_frame (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb_lt; omega) (tSlot_disj_mSlot (by decide)).symm hmem12,
          readBigS_eq_of_limbs fun _ _ => hmem_s11 _, hMjp]
    have hf : Fits9 (readBigS s22 (mSlot sb i pv) * readBigS s22 (mSlot sb j pv)) := by
      rw [h22a, h22b, hsymm]; exact hfit.2.1
    rw [bi_mul_signed ht1_23_u hf, h22a, h22b]
  -- PC 313..317: T0 := T0 - T1 (via bi_sub_n with a3 = 72)
  have hs23_s0 : s23.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg23 .x8 (by decide), hreg_s1222 .x8 (by decide), hs12_s0]
  have hs23_x21 : s23.getReg .x21 = BitVec.ofNat 64 pv := by
    rw [hreg23 .x21 (by decide)]; simp only [s22, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg21 .x21 (by decide), hreg17 .x21 (by decide), hs13_x21]
  have hs23_x22 : s23.getReg .x22 = BitVec.ofNat 64 i := by
    rw [hreg23 .x22 (by decide)]; simp only [s22, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg21 .x22 (by decide), hreg17 .x22 (by decide), hs13_x22]
  have hs23_x23 : s23.getReg .x23 = BitVec.ofNat 64 j := by
    rw [hreg23 .x23 (by decide)]; simp only [s22, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg21 .x23 (by decide), hreg17 .x23 (by decide), hs13_x23]
  have h22 := step_ADDI (regions := regions) (s := s23) (by decide) hpc23 decode_313
  set s24 := (s23.setReg .x10 (s23.getReg .x8 + signExtend12 0)).setPC (pcAddr 314)
  have h23 := step_ADDI (regions := regions) (s := s24) (by decide) rfl decode_314
  set s25 := (s24.setReg .x11 (s24.getReg .x10 + signExtend12 0)).setPC (pcAddr 315)
  have h24 := step_ADDI (regions := regions) (s := s25) (by decide) rfl decode_315
  set s26 := (s25.setReg .x12 (s25.getReg .x8 + signExtend12 72)).setPC (pcAddr 316)
  have h25 := step_ADDI (regions := regions) (s := s26) (by decide) rfl decode_316
  set s27 := (s26.setReg .x13 (s26.getReg .x0 + signExtend12 72)).setPC (pcAddr 317)
  have h26 := step_JAL (regions := regions) (s := s27) (target := PC_bi_sub_n) (by decide) (by decide) rfl decode_317 (by decide)
  set s28 := (s27.setReg .x1 (pcAddr 318)).setPC (pcAddr PC_bi_sub_n)
  have hpre3 := (((h22.trans h23).trans h24).trans h25).trans h26
  have hreg_s2328 : RegsEqOutside ClobBareiss s23 s28 := by
    intro r hr
    have h1' : r ≠ .x1 := fun h => hr (by subst h; decide)
    have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11' : r ≠ .x11 := fun h => hr (by subst h; decide)
    have h12' : r ≠ .x12 := fun h => hr (by subst h; decide)
    have h13' : r ≠ .x13 := fun h => hr (by subst h; decide)
    simp only [s28, s27, s26, s25, s24, getReg_setPC, getReg_setReg_ne _ _ h1',
      getReg_setReg_ne _ _ h13', getReg_setReg_ne _ _ h12', getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h10']
  have hmem_s2328 : MemEq s23 s28 := fun _ => by simp only [s28, s27, s26, s25, s24, getMem_setPC, getMem_setReg]
  have hs24_x10 : s24.getReg .x10 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s24, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs23_s0]
    unfold tSlot; simp only [mul_zero, Nat.add_zero]; exact addr_add_zero sb (by unfold SCRATCH_BYTES at hsb_lt; omega)
  have hs28_ra : s28.getReg .x1 = pcAddr 318 := by simp only [s28, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hs28_x10 : s28.getReg .x10 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s28, s27, s26, s25, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs24_x10]
  have hs28_x11 : s28.getReg .x11 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s28, s27, s26, s25, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs24_x10]
    exact addr_add_zero (tSlot sb 0) (by unfold tSlot SCRATCH_BYTES at *; omega)
  have hs28_x12 : s28.getReg .x12 = BitVec.ofNat 64 (tSlot sb 1) := by
    simp only [s28, s27, s26, s25, s24, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs23_s0]
    unfold tSlot; exact addr_add_imm (base := sb) (off := 72) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)
  have hs28_x13 : s28.getReg .x13 = BitVec.ofNat 64 72 := by
    simp only [s28, s27, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
  obtain ⟨s29, hsub, hpc29, hreg29, hmem29, ht0_29_u⟩ :=
    bi_sub_spec env (valid_tSlot env (by decide)) (valid_tSlot env (by decide)) (valid_tSlot env (by decide))
      (SlotAliasOrDisj.refl _) (SlotAliasOrDisj.ofDisj (tSlot_disj_tSlot (by decide))) (by decide)
      rfl hs28_ra hs28_x10 hs28_x11 hs28_x12 hs28_x13
  have ht0_29_s : readBigS s29 (tSlot sb 0) =
      bareissInt B pv ⟨pv, by omega⟩ ⟨pv, by omega⟩ * bareissInt B pv ⟨i, hi2⟩ ⟨j, hj2⟩ -
      bareissInt B pv ⟨i, hi2⟩ ⟨pv, by omega⟩ * bareissInt B pv ⟨j, hj2⟩ ⟨pv, by omega⟩ := by
    have h28a : readBigS s28 (tSlot sb 0) =
        bareissInt B pv ⟨pv, by omega⟩ ⟨pv, by omega⟩ * bareissInt B pv ⟨i, hi2⟩ ⟨j, hj2⟩ := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s2328 _,
          readBigS_frame (by unfold tSlot SCRATCH_BYTES at *; omega) (tSlot_disj_tSlot (by decide)) hmem23,
          readBigS_eq_of_limbs fun _ _ => hmem_s1222 _, ht0_12_s]
    have h28b : readBigS s28 (tSlot sb 1) =
        bareissInt B pv ⟨i, hi2⟩ ⟨pv, by omega⟩ * bareissInt B pv ⟨j, hj2⟩ ⟨pv, by omega⟩ :=
      (readBigS_eq_of_limbs fun _ _ => hmem_s2328 _).trans ht1_23_s
    have hf : Fits9 (readBigS s28 (tSlot sb 0) - readBigS s28 (tSlot sb 1)) := by
      rw [h28a, h28b, hsymm]; exact hfit.2.2
    rw [bi_sub_signed ht0_29_u hf, h28a, h28b]
  -- PC 318..326: select divisor slot denAddr (T4 if pv = 0 else M[pv-1, pv-1])
  have hs29_s0 : s29.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg29 .x8 (by decide), hreg_s2328 .x8 (by decide), hs23_s0]
  have hs29_x21 : s29.getReg .x21 = BitVec.ofNat 64 pv := by
    rw [hreg29 .x21 (by decide)]; simp only [s28, s27, s26, s25, s24, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs23_x21]
  have hs29_x22 : s29.getReg .x22 = BitVec.ofNat 64 i := by
    rw [hreg29 .x22 (by decide)]; simp only [s28, s27, s26, s25, s24, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs23_x22]
  have hs29_x23 : s29.getReg .x23 = BitVec.ofNat 64 j := by
    rw [hreg29 .x23 (by decide)]; simp only [s28, s27, s26, s25, s24, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs23_x23]
  have hmem_s29_slots : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1] s s29 := by
    have hm1 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1] s s12 :=
      (MemEqOutsideSlots.ofMemEq hmem_s11).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem12)
    have hm2 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1] s12 s23 :=
      (MemEqOutsideSlots.ofMemEq hmem_s1222).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem23)
    have hm3 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1] s23 s29 :=
      (MemEqOutsideSlots.ofMemEq hmem_s2328).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem29)
    exact (hm1.trans hm2).trans hm3
  set denAddr := if pv = 0 then tSlot sb 4 else mSlot sb (pv - 1) (pv - 1)
  have hden_valid : ValidSlot regions denAddr := by
    dsimp only [denAddr]; split
    · exact valid_tSlot env (by decide)
    · exact valid_mSlot env (by omega) le_rfl
  have hden_disj_mij : SlotDisj (mSlot sb i j) denAddr := by
    dsimp only [denAddr]; split
    · exact (tSlot_disj_mSlot (by decide)).symm
    · exact mSlot_disj_mSlot (by omega) hji (by omega) le_rfl (Or.inl (by omega))
  have hden_disj_t5 : SlotDisj denAddr (sb + 360) := by
    change SlotDisj denAddr (tSlot sb 5)
    dsimp only [denAddr]; split
    · exact tSlot_disj_tSlot (by decide)
    · exact (tSlot_disj_mSlot (by decide)).symm
  have hden_disj_t6 : SlotDisj denAddr (sb + 432) := by
    change SlotDisj denAddr (tSlot sb 6)
    dsimp only [denAddr]; split
    · exact tSlot_disj_tSlot (by decide)
    · exact (tSlot_disj_mSlot (by decide)).symm
  have hden_disj_t01 : ∀ b ∈ [tSlot sb 0, tSlot sb 1], SlotDisj denAddr b := by
    intro b hb; simp at hb; rcases hb with rfl | rfl
    · dsimp only [denAddr]; split
      · exact tSlot_disj_tSlot (by decide)
      · exact (tSlot_disj_mSlot (by decide)).symm
    · dsimp only [denAddr]; split
      · exact tSlot_disj_tSlot (by decide)
      · exact (tSlot_disj_mSlot (by decide)).symm
  have hden_val29 : readBigS s29 denAddr = gramDet B pv := by
    rw [readBigS_frame_slots (lt_trans (hden_valid.base_lt env) (by decide)) hden_disj_t01 hmem_s29_slots]
    dsimp only [denAddr]; split
    · rename_i hp0; subst hp0; rw [ht4, gramDet_zero]
    · rename_i hp0; exact hDprev (by omega)
  have hsel : ∃ s30 : State,
      RunsLe regions s29 s30 19 ∧
      s30.pc = pcAddr 326 ∧
      RegsEqOutside [.x5, .x6, .x7, .x12, .x24, .x28] s29 s30 ∧
      MemEq s29 s30 ∧
      s30.getReg .x12 = BitVec.ofNat 64 denAddr := by
    by_cases hp0 : pv = 0
    · have hbeq : s29.getReg .x21 = s29.getReg .x0 := by
        rw [hs29_x21, hp0, getReg_x0]; rfl
      have ha := step_BEQ_taken (regions := regions) (s := s29) (target := 325) (by decide) (by decide) hpc29 decode_318 (by decide) hbeq
      set u1 := s29.setPC (pcAddr 325)
      have hb := step_ADDI (regions := regions) (s := u1) (by decide) rfl decode_325
      set u2 := (u1.setReg .x12 (u1.getReg .x8 + signExtend12 288)).setPC (pcAddr 326)
      refine ⟨u2, (ha.trans hb).weaken (by decide), rfl, ?_,
        fun _ => by simp only [u2, u1, getMem_setPC, getMem_setReg], ?_⟩
      · intro r hr; have h12 : r ≠ .x12 := fun h => hr (by subst h; decide)
        simp only [u2, u1, getReg_setPC, getReg_setReg_ne _ _ h12]
      · simp only [u2, u1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs29_s0, denAddr, hp0, ite_true]
        unfold tSlot; exact addr_add_imm (base := sb) (off := 288) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)
    · have hbne : s29.getReg .x21 ≠ s29.getReg .x0 := by
        rw [hs29_x21, getReg_x0]
        intro hc
        have := congrArg BitVec.toNat hc
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        exact hp0 this
      have ha := step_BEQ_notTaken (regions := regions) (s := s29) (by decide) hpc29 decode_318 hbne
      set u1 := s29.setPC (pcAddr 319)
      have hb := step_ADDI (regions := regions) (s := u1) (by decide) rfl decode_319
      set u2 := (u1.setReg .x24 (u1.getReg .x21 + signExtend12 (-1))).setPC (pcAddr 320)
      have hu2_x24 : u2.getReg .x24 = BitVec.ofNat 64 (pv - 1) := by
        simp only [u2, u1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs29_x21]
        exact bv_sub_one (by omega) (by omega)
      have hu2_s0 : u2.getReg .x8 = BitVec.ofNat 64 sb := by
        simp only [u2, u1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs29_s0]
      obtain ⟨u6, hm_d, hpc_u6, hreg_u6, hmem_u6, hu6_x12⟩ :=
        step_call_m_addr env (pc0 := 320) (i := pv - 1) (j := pv - 1) (by decide) (by omega) le_rfl (by decide) (by decide)
          rfl decode_320 decode_321 decode_322 decode_323 (by decide) hu2_s0 hu2_x24 hu2_x24
      have hi' := step_JAL (regions := regions) (s := u6) (target := 326) (by decide) (by decide) hpc_u6 decode_324 (by decide)
      set u7 := (u6.setReg .x0 (pcAddr 325)).setPC (pcAddr 326)
      have hu7_eq : u7 = u6.setPC (pcAddr 326) := rfl
      refine ⟨u7, (((ha.trans hb).trans hm_d).trans hi').weaken (by decide), rfl, ?_,
        fun a => (show u7.getMem a = u6.getMem a from rfl).trans ((hmem_u6 a).trans (show u2.getMem a = s29.getMem a from rfl)), ?_⟩
      · intro r hr
        have h24' : r ≠ .x24 := fun h => hr (by subst h; decide)
        rw [hu7_eq, getReg_setPC, hreg_u6 r (fun h => hr (by simp at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide))]
        simp only [u2, u1, getReg_setPC, getReg_setReg_ne _ _ h24']
      · rw [hu7_eq, getReg_setPC, hu6_x12]; simp only [denAddr, hp0, ite_false]; rfl
  obtain ⟨s30, hsel_run, hpc30, hreg30, hmem30, hs30_x12⟩ := hsel
  -- PC 326..331: call_M_addr(x10, x22, x23); x11 := T0; bi_sdiv_exact(x10, x11, x12)
  have hs30_s0 : s30.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg30 .x8 (by decide), hs29_s0]
  have hs30_x21 : s30.getReg .x21 = BitVec.ofNat 64 pv := by rw [hreg30 .x21 (by decide), hs29_x21]
  have hs30_x22 : s30.getReg .x22 = BitVec.ofNat 64 i := by rw [hreg30 .x22 (by decide), hs29_x22]
  have hs30_x23 : s30.getReg .x23 = BitVec.ofNat 64 j := by rw [hreg30 .x23 (by decide), hs29_x23]
  obtain ⟨s34, hm_dst, hpc34, hreg34, hmem34, hs34_x10⟩ :=
    step_call_m_addr env (pc0 := 326) (i := i) (j := j) (by decide) (by omega) hji (by decide) (by decide)
      hpc30 decode_326 decode_327 decode_328 decode_329 (by decide) hs30_s0 hs30_x22 hs30_x23
  have h34 := step_ADDI (regions := regions) (s := s34) (by decide) hpc34 decode_330
  set s35 := (s34.setReg .x11 (s34.getReg .x8 + signExtend12 0)).setPC (pcAddr 331)
  have h35 := step_JAL (regions := regions) (s := s35) (target := PC_bi_sdiv_exact) (by decide) (by decide) rfl decode_331 (by decide)
  set s36 := (s35.setReg .x4 (pcAddr 332)).setPC (pcAddr PC_bi_sdiv_exact)
  have hpre4 := (hm_dst.trans h34).trans h35
  have hreg_s3436 : RegsEqOutside ClobBareiss s34 s36 := by
    intro r hr
    have h4' : r ≠ .x4 := fun h => hr (by subst h; decide)
    have h11' : r ≠ .x11 := fun h => hr (by subst h; decide)
    simp only [s36, s35, getReg_setPC, getReg_setReg_ne _ _ h4', getReg_setReg_ne _ _ h11']
  have hreg_s3036 : RegsEqOutside ClobBareiss s30 s36 :=
    (hreg34.mono (by decide)).trans hreg_s3436
  have hmem_s3036 : MemEq s30 s36 := fun a =>
    (show s36.getMem a = s34.getMem a from rfl).trans (hmem34 a)
  have hs36_tp : s36.getReg .x4 = pcAddr 332 := by simp only [s36, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hs36_s0 : s36.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg_s3036 .x8 (by decide), hs30_s0]
  have hs36_x10 : s36.getReg .x10 = BitVec.ofNat 64 (mSlot sb i j) := by
    simp only [s36, s35, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs34_x10]; rfl
  have hs36_x11 : s36.getReg .x11 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s36, s35, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    rw [hreg34 .x8 (by decide), hs30_s0]
    unfold tSlot; simp only [mul_zero, Nat.add_zero]; exact addr_add_zero sb (by unfold SCRATCH_BYTES at hsb_lt; omega)
  have hs36_x12 : s36.getReg .x12 = BitVec.ofNat 64 denAddr := by
    simp only [s36, s35, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg34 .x12 (by decide), hs30_x12]
  have hnum36 : readBigS s36 (tSlot sb 0) =
      bareissInt B pv ⟨pv, by omega⟩ ⟨pv, by omega⟩ * bareissInt B pv ⟨i, hi2⟩ ⟨j, hj2⟩ -
      bareissInt B pv ⟨i, hi2⟩ ⟨pv, by omega⟩ * bareissInt B pv ⟨j, hj2⟩ ⟨pv, by omega⟩ :=
    (readBigS_eq_of_limbs fun _ _ => (hmem_s3036 _).trans (hmem30 _)).trans ht0_29_s
  have hden36 : readBigS s36 denAddr = gramDet B pv :=
    (readBigS_eq_of_limbs fun _ _ => (hmem_s3036 _).trans (hmem30 _)).trans hden_val29
  have hstep_eq : gramDet B pv * bareissInt B (pv + 1) ⟨i, hi2⟩ ⟨j, hj2⟩ =
      bareissInt B pv ⟨pv, by omega⟩ ⟨pv, by omega⟩ * bareissInt B pv ⟨i, hi2⟩ ⟨j, hj2⟩ -
      bareissInt B pv ⟨i, hi2⟩ ⟨pv, by omega⟩ * bareissInt B pv ⟨j, hj2⟩ ⟨pv, by omega⟩ := by
    rw [hsymm]; exact bareissInt_step B hdet (by omega : pv < k) ⟨i, hi2⟩ ⟨j, hj2⟩
  have hDpos : 0 < readBigS s36 denAddr := by rw [hden36]; exact gramDet_pos B hdet (by omega)
  have hDlt : readBigS s36 denAddr < (2 : Int) ^ (64 * 9) := by
    rw [hden36]
    have hle := gramDet_le_pow B hdet hgs pv (by omega)
    have hlt : (2 : Int) ^ (39 * pv) < (2 : Int) ^ (64 * 9) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    exact lt_of_le_of_lt hle hlt
  have hNabs := bareiss_num_abs_lt_575 hk8 B hdet hgs hcol hpv ⟨i, hi2⟩ ⟨j, hj2⟩
  have hNlt : |readBigS s36 (tSlot sb 0)| < (2 : Int) ^ (64 * 9) := by
    rw [hnum36]; exact lt_of_lt_of_le hNabs (pow_le_pow_right₀ (by norm_num) (by decide))
  have hNnegFit : Fits9 (-readBigS s36 (tSlot sb 0)) := by
    rw [hnum36]; exact fits9_of_abs_lt_pow (e := 551) (by decide) (by rw [abs_neg]; exact hNabs)
  have hdvd : readBigS s36 denAddr ∣ readBigS s36 (tSlot sb 0) := by
    rw [hden36, hnum36]; exact ⟨bareissInt B (pv + 1) ⟨i, hi2⟩ ⟨j, hj2⟩, hstep_eq.symm⟩
  obtain ⟨s37, hsdiv, hpc37, hreg37, hmem37, hm37_val⟩ :=
    bi_sdiv_exact_spec env (valid_mSlot env (by omega) hji) (valid_tSlot env (by decide)) hden_valid
      (tSlot_disj_mSlot (by decide)).symm hden_disj_mij
      (tSlot_disj_mSlot (idx := 5) (by decide)).symm (tSlot_disj_mSlot (idx := 6) (by decide)).symm
      (tSlot_disj_tSlot (i1 := 0) (i2 := 5) (by decide)) (tSlot_disj_tSlot (i1 := 0) (i2 := 6) (by decide))
      hden_disj_t5 hden_disj_t6 (by decide) le_rfl (by decide) le_rfl (by decide)
      hDpos hDlt hNlt hNnegFit hdvd rfl hs36_tp hs36_s0 hs36_x10 hs36_x11 hs36_x12
  -- PC 332..333: j := j + 1, JAL x0, -164 (-> 292)
  have h36 := step_ADDI (regions := regions) (s := s37) (by decide) hpc37 decode_332
  set s38 := (s37.setReg .x23 (s37.getReg .x23 + signExtend12 1)).setPC (pcAddr 333)
  have h37 := step_JAL (regions := regions) (s := s38) (target := 292) (by decide) (by decide) rfl decode_333 (by decide)
  set t := (s38.setReg .x0 (pcAddr 334)).setPC (pcAddr 292)
  have hreg_all : RegsEqOutside ClobBareiss s t := by
    have h1' := ((((((hreg_s11.trans (hreg12.mono ClobMul_sub_Bareiss)).trans hreg_s1222).trans
      (hreg23.mono ClobMul_sub_Bareiss)).trans hreg_s2328).trans (hreg29.mono ClobLeaf_sub_Bareiss)).trans
      (hreg30.mono (by decide))).trans hreg_s3036
    have h2' := h1'.trans (hreg37.mono ClobSdiv_sub_Bareiss)
    intro r hr
    have h23 : r ≠ .x23 := fun h => hr (by subst h; decide)
    have hx0 : (s38.setReg .x0 (pcAddr 334)).getReg r = s38.getReg r := rfl
    simp only [t, getReg_setPC, hx0, s38, getReg_setReg_ne _ _ h23]; exact h2' r hr
  have hmem_all : MemEqOutsideSlots [mSlot sb i j, tSlot sb 0, tSlot sb 1, tSlot sb 5, tSlot sb 6] s t := by
    have hm1 : MemEqOutsideSlots [mSlot sb i j, tSlot sb 0, tSlot sb 1, tSlot sb 5, tSlot sb 6] s s36 :=
      (hmem_s29_slots.mono (by
        intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
        rcases hb with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl)))).trans
        (MemEqOutsideSlots.ofMemEq fun a => (hmem_s3036 a).trans (hmem30 a))
    have hm2 : MemEqOutsideSlots [mSlot sb i j, tSlot sb 0, tSlot sb 1, tSlot sb 5, tSlot sb 6] s36 s37 :=
      hmem37.mono (by
        intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
        rcases hb with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by unfold tSlot; rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by unfold tSlot; rfl)))))
    exact (hm1.trans hm2).trans (MemEqOutsideSlots.ofMemEq fun _ => by simp only [t, s38, getMem_setPC, getMem_setReg])
  have hs37_x21 : s37.getReg .x21 = BitVec.ofNat 64 pv := by
    rw [hreg37 .x21 (by decide)]; simp only [s36, s35, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg34 .x21 (by decide), hs30_x21]
  have hs37_x22 : s37.getReg .x22 = BitVec.ofNat 64 i := by
    rw [hreg37 .x22 (by decide)]; simp only [s36, s35, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg34 .x22 (by decide), hs30_x22]
  have hs37_x23 : s37.getReg .x23 = BitVec.ofNat 64 j := by
    rw [hreg37 .x23 (by decide)]; simp only [s36, s35, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg34 .x23 (by decide), hs30_x23]
  have ht_eq : t = s38.setPC (pcAddr 292) := rfl
  have ht_x21 : t.getReg .x21 = BitVec.ofNat 64 pv := by
    simp only [ht_eq, getReg_setPC, s38, getReg_setReg_eq, reduceCtorEq, ite_false, hs37_x21]
  have ht_x22 : t.getReg .x22 = BitVec.ofNat 64 i := by
    simp only [ht_eq, getReg_setPC, s38, getReg_setReg_eq, reduceCtorEq, ite_false, hs37_x22]
  have ht_x23 : t.getReg .x23 = BitVec.ofNat 64 (j + 1) := by
    simp only [ht_eq, getReg_setPC, s38, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs37_x23]
    exact bv_add_one (by omega)
  have hval : readBigS t (mSlot sb i j) = bareissInt B (pv + 1) ⟨i, hi2⟩ ⟨j, hj2⟩ := by
    have ht_eq' : readBigS t (mSlot sb i j) = readBigS s37 (mSlot sb i j) :=
      readBigS_eq_of_limbs fun _ _ => by simp only [t, s38, slotLimb, getMem_setPC, getMem_setReg]
    rw [ht_eq', hm37_val, hnum36, hden36, ← hstep_eq, Int.mul_ediv_cancel_left _ (ne_of_gt (gramDet_pos B hdet (by omega)))]
  have hruns := (((((((((hpre1.trans hmul1).trans hpre2).trans hmul2).trans hpre3).trans hsub).trans
    hsel_run).trans hpre4).trans hsdiv).trans h36).trans h37
  exact ⟨t, hruns.weaken (by unfold sdivCycles udivCycles; decide), rfl, hreg_all, hmem_all, ht_x21, ht_x22, ht_x23, hval⟩

/-- Full `cb_j_loop` for fixed `(pv, i)` (`pv < i < k`): updates `M[i, j]` from `bareissInt B pv`
    to `bareissInt B (pv + 1)` for all `j ∈ [i + 1 - rem, i]`. -/
private lemma cb_j_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hcol : ∀ l : Fin k, normSq (col B l) < (2 : ℝ) ^ 41)
    {pv i : Nat} (hpv : pv + 1 < k) (hi1 : pv < i) (hi2 : i < k) :
    ∀ (rem : Nat), pv + 1 + rem ≤ i + 1 → ∀ (s : State),
      s.pc = pcAddr 292 →
      s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x21 = BitVec.ofNat 64 pv →
      s.getReg .x22 = BitVec.ofNat 64 i →
      s.getReg .x23 = BitVec.ofNat 64 (i + 1 - rem) →
      readBigS s (tSlot regions.scratch.1 4) = 1 →
      readBigS s (mSlot regions.scratch.1 pv pv) = bareissInt B pv ⟨pv, by omega⟩ ⟨pv, by omega⟩ →
      readBigS s (mSlot regions.scratch.1 i pv) = bareissInt B pv ⟨i, hi2⟩ ⟨pv, by omega⟩ →
      (∀ j', i + 1 - rem ≤ j' → (hj' : j' ≤ i) →
        readBigS s (mSlot regions.scratch.1 j' pv) = bareissInt B pv ⟨j', by omega⟩ ⟨pv, by omega⟩ ∧
        readBigS s (mSlot regions.scratch.1 i j') = bareissInt B pv ⟨i, hi2⟩ ⟨j', by omega⟩) →
      (pv > 0 → readBigS s (mSlot regions.scratch.1 (pv - 1) (pv - 1)) = gramDet B pv) →
      ∃ t : State,
        RunsLe regions s t (165000 * rem + 1) ∧
        t.pc = pcAddr 334 ∧
        RegsEqOutside ClobBareiss s t ∧
        MemEqOutsideBareiss regions.scratch.1 s t ∧
        t.getReg .x21 = BitVec.ofNat 64 pv ∧
        t.getReg .x22 = BitVec.ofNat 64 i ∧
        (∀ i' j', i' < k → j' ≤ i' → (i' ≠ i ∨ j' < i + 1 - rem) →
          readBigS t (mSlot regions.scratch.1 i' j') = readBigS s (mSlot regions.scratch.1 i' j')) ∧
        (∀ j', i + 1 - rem ≤ j' → (hj' : j' ≤ i) →
          readBigS t (mSlot regions.scratch.1 i j') = bareissInt B (pv + 1) ⟨i, hi2⟩ ⟨j', by omega⟩) := by
  intro rem
  induction rem with
  | zero =>
    intro _ s hpc _ _ hs5 hs6 hs7 _ _ _ _ _
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have h0 := step_BLT_taken (regions := regions) (s := s) (target := 334) (by decide) (by decide) hpc decode_292 (by decide)
      (by rw [hs6, hs7]; simp only [Nat.sub_zero]; exact bge_lt_false (by omega) (by omega) (by omega))
    exact ⟨s.setPC (pcAddr 334), h0.weaken (by omega), rfl,
      (RegsEqOutside.refl _ _).setPC_right, (MemEqOutsideBareiss.refl _ _).setPC_right,
      by simp only [getReg_setPC, hs5], by simp only [getReg_setPC, hs6],
      fun _ _ _ _ _ => rfl, fun _ h1 h2 => by omega⟩
  | succ rem' ih =>
    intro hrem s hpc hs0 hs1 hs5 hs6 hs7 ht4 hMpp hMip hrow hDprev
    set sb := regions.scratch.1
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have hsb_lt := env.scratch_end_lt
    set j := i + 1 - (rem' + 1)
    have hj1 : pv < j := by omega
    have hji : j ≤ i := by omega
    obtain ⟨hMjp, hMij⟩ := hrow j le_rfl hji
    obtain ⟨s1, hstep, hpc1, hreg1, hmem1, hx21_1, hx22_1, hx23_1, hval1⟩ :=
      cb_j_step env hdet hgs hcol hpv hi2 hj1 hji hpc hs0 hs1 hs5 hs6 hs7 ht4 hMpp hMij hMip hMjp hDprev
    have htri := triIdx_lt_36 (show i < 8 by omega) hji
    have hmb1 : MemEqOutsideBareiss sb s s1 :=
      MemEqOutsideBareiss.ofSlots (by
        intro b hb; simp at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr ⟨by rw [mSlot_eq]; omega, by rw [mSlot_eq]; unfold SCRATCH_BYTES; omega⟩
        · exact Or.inl ⟨by unfold tSlot; omega, by unfold tSlot; omega⟩
        · exact Or.inl ⟨by unfold tSlot; omega, by unfold tSlot; omega⟩
        · exact Or.inr ⟨by unfold tSlot; omega, by unfold tSlot SCRATCH_BYTES; omega⟩
        · exact Or.inr ⟨by unfold tSlot; omega, by unfold tSlot SCRATCH_BYTES; omega⟩) hmem1
    have hframe_m : ∀ i' j', i' < k → j' ≤ i' → (i' ≠ i ∨ j' ≠ j) →
        readBigS s1 (mSlot sb i' j') = readBigS s (mSlot sb i' j') := by
      intro i' j' hi' hj' hne
      have htri' := triIdx_lt_36 (show i' < 8 by omega) hj'
      exact readBigS_frame_slots (by rw [mSlot_eq]; unfold SCRATCH_BYTES at hsb_lt; omega)
        (by intro b hb; simp at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
            · exact mSlot_disj_mSlot (by omega) hj' (by omega) hji hne
            · exact (tSlot_disj_mSlot (by decide)).symm
            · exact (tSlot_disj_mSlot (by decide)).symm
            · exact (tSlot_disj_mSlot (by decide)).symm
            · exact (tSlot_disj_mSlot (by decide)).symm) hmem1
    have hx23_1' : s1.getReg .x23 = BitVec.ofNat 64 (i + 1 - rem') := by
      rw [hx23_1]; exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨t, hrest, hpc_t, hreg_t, hmb_t, hx21_t, hx22_t, hpres_t, hfill_t⟩ :=
      ih (by omega) s1 hpc1 (by rw [hreg1 .x8 (by decide), hs0]) (by rw [hreg1 .x9 (by decide), hs1])
        hx21_1 hx22_1 hx23_1'
        (by rw [t4_preserved_of_memEqOutsideBareiss env hmb1, ht4])
        (by rw [hframe_m pv pv (by omega) le_rfl (Or.inl (by omega)), hMpp])
        (by rw [hframe_m i pv hi2 (by omega) (Or.inr (by omega)), hMip])
        (fun j' hj'1 hj'2 => ⟨by rw [hframe_m j' pv (by omega) (by omega) (Or.inr (by omega))]; exact (hrow j' (by omega) hj'2).1,
                              by rw [hframe_m i j' hi2 hj'2 (Or.inr (by omega))]; exact (hrow j' (by omega) hj'2).2⟩)
        (fun hpos => by rw [hframe_m (pv - 1) (pv - 1) (by omega) le_rfl (Or.inl (by omega))]; exact hDprev hpos)
    refine ⟨t, (hstep.trans hrest).weaken (by omega), hpc_t, hreg1.trans hreg_t, hmb1.trans hmb_t,
      hx21_t, hx22_t, ?_, ?_⟩
    · intro i' j' hi' hj' hcond
      have hne : i' ≠ i ∨ j' ≠ j := by rcases hcond with h | h; exact Or.inl h; exact Or.inr (by omega)
      have hcond' : i' ≠ i ∨ j' < i + 1 - rem' := by rcases hcond with h | h; exact Or.inl h; exact Or.inr (by omega)
      rw [hpres_t i' j' hi' hj' hcond', hframe_m i' j' hi' hj' hne]
    · intro j' hj'1 hj'2
      by_cases heq : j' = j
      · subst heq
        rw [hpres_t i j hi2 hji (Or.inr (by omega)), hval1]
      · exact hfill_t j' (by omega) hj'2

/-- Full `cb_i_loop` for fixed pivot `pv`: updates `M[i, j]` for `i ∈ [k - rem, k)` and `j ∈ [pv + 1, i]`.
    Total work across `i = pv+1 .. k-1` (`rem = k - 1 - pv`) is `≤ 165010 * (rem * (rem + 1) / 2) + 10 * rem + 1`. -/
private lemma cb_i_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hcol : ∀ l : Fin k, normSq (col B l) < (2 : ℝ) ^ 41)
    {pv : Nat} (hpv : pv + 1 < k) :
    ∀ (rem : Nat), pv + 1 + rem ≤ k → ∀ (s : State),
      s.pc = pcAddr 290 →
      s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x21 = BitVec.ofNat 64 pv →
      s.getReg .x22 = BitVec.ofNat 64 (k - rem) →
      readBigS s (tSlot regions.scratch.1 4) = 1 →
      (∀ i' j', pv ≤ i' → (hi' : i' < k) → pv ≤ j' → (hji' : j' ≤ i') →
        (i' ≥ k - rem ∨ j' = pv) →
        readBigS s (mSlot regions.scratch.1 i' j') = bareissInt B pv ⟨i', hi'⟩ ⟨j', by omega⟩) →
      (pv > 0 → readBigS s (mSlot regions.scratch.1 (pv - 1) (pv - 1)) = gramDet B pv) →
      ∃ t : State,
        RunsLe regions s t (165000 * (∑ r ∈ Finset.range rem, (k - rem + r - pv)) + 10 * rem + 1) ∧
        t.pc = pcAddr 336 ∧
        RegsEqOutside ClobBareiss s t ∧
        MemEqOutsideBareiss regions.scratch.1 s t ∧
        t.getReg .x21 = BitVec.ofNat 64 pv ∧
        (∀ i' j', i' < k → j' ≤ i' → (i' < k - rem ∨ j' ≤ pv) →
          readBigS t (mSlot regions.scratch.1 i' j') = readBigS s (mSlot regions.scratch.1 i' j')) ∧
        (∀ i' j', k - rem ≤ i' → (hi' : i' < k) → pv < j' → (hji' : j' ≤ i') →
          readBigS t (mSlot regions.scratch.1 i' j') = bareissInt B (pv + 1) ⟨i', hi'⟩ ⟨j', by omega⟩) := by
  intro rem
  induction rem with
  | zero =>
    intro _ s hpc _ hs1 hs5 hs6 _ _ _
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 336) (by decide) (by decide) hpc decode_290 (by decide)
      (by rw [hs6, hs1]; simp only [Nat.sub_zero]; exact bge_ge_true (by omega) (by omega) le_rfl)
    exact ⟨s.setPC (pcAddr 336), h0.weaken (by simp), rfl,
      (RegsEqOutside.refl _ _).setPC_right, (MemEqOutsideBareiss.refl _ _).setPC_right,
      by simp only [getReg_setPC, hs5],
      fun _ _ _ _ _ => rfl, fun _ _ h1 h2 _ _ => by omega⟩
  | succ rem' ih =>
    intro hrem s hpc hs0 hs1 hs5 hs6 ht4 hM hDprev
    set sb := regions.scratch.1
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    set i := k - (rem' + 1)
    have hi1 : pv < i := by omega
    have hi2 : i < k := by omega
    have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_290
      (by rw [hs6, hs1]; exact bge_lt_false (by omega) (by omega) hi2)
    set s1 := s.setPC (pcAddr 291)
    have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_291
    set s2 := (s1.setReg .x23 (s1.getReg .x21 + signExtend12 1)).setPC (pcAddr 292)
    have hreg_s2 : RegsEqOutside ClobBareiss s s2 := by
      intro r hr; have h23 : r ≠ .x23 := fun h => hr (by subst h; decide)
      simp only [s2, s1, getReg_setPC, getReg_setReg_ne _ _ h23]
    have hmb_s2 : MemEqOutsideBareiss sb s s2 :=
      MemEqOutsideBareiss.ofMemEq fun _ => by simp only [s2, s1, getMem_setPC, getMem_setReg]
    have hs2_x23 : s2.getReg .x23 = BitVec.ofNat 64 (i + 1 - (i - pv)) := by
      simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs5]
      rw [bv_add_one (by omega)]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hread2 : ∀ a, readBigS s2 a = readBigS s a := fun a =>
      readBigS_eq_of_limbs fun _ _ => by simp only [s2, s1, slotLimb, getMem_setPC, getMem_setReg]
    obtain ⟨s3, hjloop, hpc3, hreg3, hmb3, hx21_3, hx22_3, hpres3, hfill3⟩ :=
      cb_j_loop env hdet hgs hcol hpv hi1 hi2 (i - pv) (by omega) s2 rfl
        (by rw [hreg_s2 .x8 (by decide), hs0]) (by rw [hreg_s2 .x9 (by decide), hs1])
        (by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5])
        (by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6])
        hs2_x23 (by rw [hread2, ht4])
        (by rw [hread2]; exact hM pv pv le_rfl (by omega) le_rfl le_rfl (Or.inr rfl))
        (by rw [hread2]; exact hM i pv (by omega) hi2 le_rfl (by omega) (Or.inr rfl))
        (fun j' hj'1 hj'2 =>
          ⟨by rw [hread2]; exact hM j' pv (by omega) (by omega) le_rfl (by omega) (Or.inr rfl),
           by rw [hread2]; exact hM i j' (by omega) hi2 (by omega) hj'2 (Or.inl le_rfl)⟩)
        (fun hpos => by rw [hread2]; exact hDprev hpos)
    -- PC 334..335: i := i + 1, JAL x0, -180 (-> 290)
    have h2 := step_ADDI (regions := regions) (s := s3) (by decide) hpc3 decode_334
    set s4 := (s3.setReg .x22 (s3.getReg .x22 + signExtend12 1)).setPC (pcAddr 335)
    have h3 := step_JAL (regions := regions) (s := s4) (target := 290) (by decide) (by decide) rfl decode_335 (by decide)
    set s5 := (s4.setReg .x0 (pcAddr 336)).setPC (pcAddr 290)
    have hreg_s35 : RegsEqOutside ClobBareiss s3 s5 := by
      intro r hr; have h22 : r ≠ .x22 := fun h => hr (by subst h; decide)
      have hx0 : (s4.setReg .x0 (pcAddr 336)).getReg r = s4.getReg r := rfl
      simp only [s5, getReg_setPC, hx0, s4, getReg_setReg_ne _ _ h22]
    have hmb_s35 : MemEqOutsideBareiss sb s3 s5 :=
      MemEqOutsideBareiss.ofMemEq fun _ => by simp only [s5, s4, getMem_setPC, getMem_setReg]
    have hreg_pre := (hreg_s2.trans hreg3).trans hreg_s35
    have hmb_pre := (hmb_s2.trans hmb3).trans hmb_s35
    have hread53 : ∀ a, readBigS s5 a = readBigS s3 a := fun a =>
      readBigS_eq_of_limbs fun _ _ => by simp only [s5, s4, slotLimb, getMem_setPC, getMem_setReg]
    have hs5_x21 : s5.getReg .x21 = BitVec.ofNat 64 pv := by
      have hx0 : (s4.setReg .x0 (pcAddr 336)).getReg .x21 = s4.getReg .x21 := rfl
      simp only [s5, getReg_setPC, hx0, s4, getReg_setReg_eq, reduceCtorEq, ite_false, hx21_3]
    have hs5_x22 : s5.getReg .x22 = BitVec.ofNat 64 (k - rem') := by
      simp only [s5, getReg_setPC, s4, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx22_3]
      rw [bv_add_one (by omega)]; exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨t, hrest, hpc_t, hreg_t, hmb_t, hx21_t, hpres_t, hfill_t⟩ :=
      ih (by omega) s5 rfl (by rw [hreg_pre .x8 (by decide), hs0])
        (by rw [hreg_pre .x9 (by decide), hs1]) hs5_x21 hs5_x22
        (by rw [t4_preserved_of_memEqOutsideBareiss env hmb_pre, ht4])
        (fun i' j' hi'1 hi'2 hj'1 hj'2 hcond => by
          rw [hread53]
          have hcond3 : i' ≠ i ∨ j' < i + 1 - (i - pv) := by
            rcases hcond with hge | rfl
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)
          rw [hpres3 i' j' hi'2 hj'2 hcond3, hread2]
          exact hM i' j' hi'1 hi'2 hj'1 hj'2 (by rcases hcond with h | h; exact Or.inl (by omega); exact Or.inr h))
        (fun hpos => by
          rw [hread53, hpres3 (pv - 1) (pv - 1) (by omega) le_rfl (Or.inl (by omega)), hread2]
          exact hDprev hpos)
    have hruns := ((((h0.trans h1).trans hjloop).trans h2).trans h3).trans hrest
    have hsum_step : (∑ r ∈ Finset.range (rem' + 1), (k - (rem' + 1) + r - pv)) =
        (i - pv) + (∑ r ∈ Finset.range rem', (k - rem' + r - pv)) := by
      rw [Finset.sum_range_succ', Nat.add_zero, Nat.add_comm]
      exact congrArg ((i - pv) + ·) (Finset.sum_congr rfl fun r _ => by omega)
    refine ⟨t, hruns.weaken (by rw [hsum_step]; omega), hpc_t, hreg_pre.trans hreg_t, hmb_pre.trans hmb_t, hx21_t, ?_, ?_⟩
    · intro i' j' hi' hj' hcond
      have hcond_t : i' < k - rem' ∨ j' ≤ pv := by rcases hcond with h | h; exact Or.inl (by omega); exact Or.inr h
      have hcond_3 : i' ≠ i ∨ j' < i + 1 - (i - pv) := by rcases hcond with h | h; exact Or.inl (by omega); exact Or.inr (by omega)
      rw [hpres_t i' j' hi' hj' hcond_t, hread53, hpres3 i' j' hi' hj' hcond_3, hread2]
    · intro i' j' hi'1 hi'2 hj'1 hj'2
      by_cases heq : i' = i
      · subst heq
        rw [hpres_t i j' hi2 hj'2 (Or.inl (by omega)), hread53]
        exact hfill3 j' (by omega) hj'2
      · exact hfill_t i' j' (by omega) hi'2 hj'1 hj'2

private lemma sum_range_tri (n : Nat) : ∑ r ∈ Finset.range n, (r + 1) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [h1, Nat.add_mul_div_left _ _ (by decide)]

/-- Full `cb_p_loop` (PC 287..338): eliminates pivots `pv = k - 1 - rem` through `k - 2`. -/
private lemma cb_p_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hcol : ∀ l : Fin k, normSq (col B l) < (2 : ℝ) ^ 41) :
    ∀ (rem : Nat), rem + 1 ≤ k → ∀ (s : State),
      s.pc = pcAddr 287 →
      s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x21 = BitVec.ofNat 64 (k - 1 - rem) →
      readBigS s (tSlot regions.scratch.1 4) = 1 →
      (∀ i' j', k - 1 - rem ≤ i' → (hi' : i' < k) → k - 1 - rem ≤ j' → (hji' : j' ≤ i') →
        readBigS s (mSlot regions.scratch.1 i' j') = bareissInt B (k - 1 - rem) ⟨i', hi'⟩ ⟨j', by omega⟩) →
      (∀ i' j', (hi' : i' < k) → (hji' : j' ≤ i') → j' < k - 1 - rem →
        readBigS s (mSlot regions.scratch.1 i' j') = bareissFinal B ⟨i', hi'⟩ ⟨j', by omega⟩) →
      ∃ t : State,
        RunsLe regions s t (165000 * sumTri rem + 100 * rem + 2) ∧
        t.pc = pcAddr 338 ∧
        RegsEqOutside ClobBareiss s t ∧
        MemEqOutsideBareiss regions.scratch.1 s t ∧
        (∀ i' j' : Fin k, j'.val ≤ i'.val →
          readBigS t (mSlot regions.scratch.1 i'.val j'.val) = bareissFinal B i' j') := by
  intro rem
  induction rem with
  | zero =>
    intro hrem s hpc _ hs1 hs5 _ hcur hfin
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_287
    set s1 := (s.setReg .x5 (s.getReg .x21 + signExtend12 1)).setPC (pcAddr 288)
    have hs1_x5 : s1.getReg .x5 = BitVec.ofNat 64 k := by
      simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs5, Nat.sub_zero]
      rw [bv_add_one (by omega)]; exact congrArg (BitVec.ofNat 64) (by omega)
    have h1 := step_BGE_taken (regions := regions) (s := s1) (target := 338) (by decide) (by decide) rfl decode_288 (by decide)
      (by rw [hs1_x5]; simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs1]
          exact bge_ge_true (by omega) (by omega) le_rfl)
    set t := s1.setPC (pcAddr 338)
    refine ⟨t, (h0.trans h1).weaken (by omega), rfl, ?_,
      MemEqOutsideBareiss.ofMemEq fun _ => by simp only [t, s1, getMem_setPC, getMem_setReg], ?_⟩
    · intro r hr; have h5 : r ≠ .x5 := fun h => hr (by subst h; decide)
      simp only [t, s1, getReg_setPC, getReg_setReg_ne _ _ h5]
    · intro i' j' hji
      have heq : readBigS t (mSlot regions.scratch.1 i'.val j'.val) = readBigS s (mSlot regions.scratch.1 i'.val j'.val) :=
        readBigS_eq_of_limbs fun _ _ => by simp only [t, s1, slotLimb, getMem_setPC, getMem_setReg]
      rw [heq]
      by_cases hlt : j'.val < k - 1
      · exact hfin i'.val j'.val i'.isLt hji (by simpa using hlt)
      · have hj_eq : j'.val = k - 1 := by omega
        have hi_eq : i'.val = k - 1 := by omega
        have h1' := hcur i'.val j'.val (by omega) i'.isLt (by omega) hji
        rw [h1', bareissFinal_lower B hji, show k - 1 - 0 = j'.val by omega]
  | succ rem' ih =>
    intro hrem s hpc hs0 hs1 hs5 ht4 hcur hfin
    set sb := regions.scratch.1
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    set pv := k - 1 - (rem' + 1)
    have hpv : pv + 1 < k := by omega
    have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_287
    set s1 := (s.setReg .x5 (s.getReg .x21 + signExtend12 1)).setPC (pcAddr 288)
    have hs1_x5 : s1.getReg .x5 = BitVec.ofNat 64 (pv + 1) := by
      simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs5]
      exact bv_add_one (by omega)
    have h1 := step_BGE_notTaken (regions := regions) (s := s1) (by decide) rfl decode_288
      (by rw [hs1_x5]; simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs1]
          exact bge_lt_false (by omega) (by omega) hpv)
    set s2 := s1.setPC (pcAddr 289)
    have h2 := step_ADDI (regions := regions) (s := s2) (by decide) rfl decode_289
    set s3 := (s2.setReg .x22 (s2.getReg .x21 + signExtend12 1)).setPC (pcAddr 290)
    have hreg_s3 : RegsEqOutside ClobBareiss s s3 := by
      intro r hr
      have h5 : r ≠ .x5 := fun h => hr (by subst h; decide)
      have h22 : r ≠ .x22 := fun h => hr (by subst h; decide)
      simp only [s3, s2, s1, getReg_setPC, getReg_setReg_ne _ _ h22, getReg_setReg_ne _ _ h5]
    have hmb_s3 : MemEqOutsideBareiss sb s s3 :=
      MemEqOutsideBareiss.ofMemEq fun _ => by simp only [s3, s2, s1, getMem_setPC, getMem_setReg]
    have hread3 : ∀ a, readBigS s3 a = readBigS s a := fun a =>
      readBigS_eq_of_limbs fun _ _ => by simp only [s3, s2, s1, slotLimb, getMem_setPC, getMem_setReg]
    have hs3_x22 : s3.getReg .x22 = BitVec.ofNat 64 (k - (rem' + 1)) := by
      simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs5]
      rw [bv_add_one (by omega)]; exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨s4, hiloop, hpc4, hreg4, hmb4, hx21_4, hpres4, hfill4⟩ :=
      cb_i_loop env hdet hgs hcol hpv (rem' + 1) (by omega) s3 rfl
        (by rw [hreg_s3 .x8 (by decide), hs0]) (by rw [hreg_s3 .x9 (by decide), hs1])
        (by simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5])
        hs3_x22 (by rw [hread3, ht4])
        (fun i' j' hi'1 hi'2 hj'1 hj'2 _ => by rw [hread3]; exact hcur i' j' hi'1 hi'2 hj'1 hj'2)
        (fun hpos => by
          rw [hread3, hfin (pv - 1) (pv - 1) (by omega) le_rfl (by omega),
              bareissFinal_diag B ⟨pv - 1, by omega⟩]
          exact congrArg (gramDet B) (by dsimp; omega))
    -- PC 336..337: pv := pv + 1, JAL x0, -200 (-> 287)
    have h3 := step_ADDI (regions := regions) (s := s4) (by decide) hpc4 decode_336
    set s5 := (s4.setReg .x21 (s4.getReg .x21 + signExtend12 1)).setPC (pcAddr 337)
    have h4 := step_JAL (regions := regions) (s := s5) (target := 287) (by decide) (by decide) rfl decode_337 (by decide)
    set s6 := (s5.setReg .x0 (pcAddr 338)).setPC (pcAddr 287)
    have hreg_s46 : RegsEqOutside ClobBareiss s4 s6 := by
      intro r hr; have h21 : r ≠ .x21 := fun h => hr (by subst h; decide)
      have hx0 : (s5.setReg .x0 (pcAddr 338)).getReg r = s5.getReg r := rfl
      simp only [s6, getReg_setPC, hx0, s5, getReg_setReg_ne _ _ h21]
    have hmb_s46 : MemEqOutsideBareiss sb s4 s6 :=
      MemEqOutsideBareiss.ofMemEq fun _ => by simp only [s6, s5, getMem_setPC, getMem_setReg]
    have hreg_pre := (hreg_s3.trans hreg4).trans hreg_s46
    have hmb_pre := (hmb_s3.trans hmb4).trans hmb_s46
    have hread64 : ∀ a, readBigS s6 a = readBigS s4 a := fun a =>
      readBigS_eq_of_limbs fun _ _ => by simp only [s6, s5, slotLimb, getMem_setPC, getMem_setReg]
    have hs6_x21 : s6.getReg .x21 = BitVec.ofNat 64 (k - 1 - rem') := by
      simp only [s6, getReg_setPC, s5, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx21_4]
      rw [bv_add_one (by omega)]; exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨t, hrest, hpc_t, hreg_t, hmb_t, hfin_t⟩ :=
      ih (by omega) s6 rfl (by rw [hreg_pre .x8 (by decide), hs0])
        (by rw [hreg_pre .x9 (by decide), hs1]) hs6_x21
        (by rw [t4_preserved_of_memEqOutsideBareiss env hmb_pre, ht4])
        (fun i' j' hi'1 hi'2 hj'1 hj'2 => by
          rw [hread64]
          have heq_p : pv + 1 = k - 1 - rem' := by omega
          rw [← heq_p]
          exact hfill4 i' j' (by omega) hi'2 (by omega) hj'2)
        (fun i' j' hi' hji hjlt => by
          rw [hread64]
          by_cases hprev : j' < pv
          · rw [hpres4 i' j' hi' hji (Or.inr (by omega)), hread3]
            exact hfin i' j' hi' hji hprev
          · have hj_eq : j' = pv := by omega
            subst hj_eq
            rw [hpres4 i' pv hi' hji (Or.inr le_rfl), hread3,
                hcur i' pv (by omega) hi' le_rfl hji, bareissFinal_lower B hji])
    have hruns := (((((h0.trans h1).trans h2).trans hiloop).trans h3).trans h4).trans hrest
    have hsum_eq : (∑ r ∈ Finset.range (rem' + 1), (k - (rem' + 1) + r - pv)) =
        (rem' + 1) * (rem' + 2) / 2 := by
      rw [← sum_range_tri (rem' + 1)]
      apply Finset.sum_congr rfl; intro r _; omega
    have htri_step : sumTri (rem' + 1) = (rem' + 1) * (rem' + 2) / 2 + sumTri rem' := rfl
    refine ⟨t, hruns.weaken (by rw [hsum_eq, htri_step]; omega), hpc_t,
      hreg_pre.trans hreg_t, hmb_pre.trans hmb_t, hfin_t⟩

/-! ## Master `compute_bareiss` Specification (PC 257..338) -/

/-- Full specification of lower-triangular `compute_bareiss` (`PC = 257`, returns via `x27 = s11`):
    computes exact final Bareiss minors `M[i, j] = bareissFinal B i j` for all `j ≤ i < k`
    in `≤ 15_000_000` cycles, preserving `B`, `output`, `T2..T4`, and `s0..s4, s11`. -/
theorem compute_bareiss_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hcol : ∀ l : Fin k, normSq (col B l) < (2 : ℝ) ^ 41)
    {s : State} {retIdx : Nat}
    (hret : retIdx < 2 ^ 40)
    (hB : HoldsBasis s B)
    (ht4 : readBigS s (tSlot regions.scratch.1 4) = 1)
    (hpc : s.pc = pcAddr PC_compute_bareiss)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8))
    (hs11 : s.getReg .x27 = pcAddr retIdx) :
    ∃ t : State,
      RunsLe regions s t 15000000 ∧
      t.pc = pcAddr retIdx ∧
      RegsEqOutside ClobBareiss s t ∧
      MemEqOutsideBareiss regions.scratch.1 s t ∧
      (∀ i j : Fin k, j.val ≤ i.val →
        readBigS t (mSlot regions.scratch.1 i.val j.val) = bareissFinal B i j) := by
  have hk0 := env.hk0
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  -- PC 257: ADDI x21, x0, 0
  have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_257
  set s1 := (s.setReg .x21 (s.getReg .x0 + signExtend12 0)).setPC (pcAddr 258)
  have hreg_s1 : RegsEqOutside ClobBareiss s s1 := by
    intro r hr; have h21 : r ≠ .x21 := fun h => hr (by subst h; decide)
    simp only [s1, getReg_setPC, getReg_setReg_ne _ _ h21]
  have hmb_s1 : MemEqOutsideBareiss regions.scratch.1 s s1 :=
    MemEqOutsideBareiss.ofMemEq fun _ => by simp only [s1, getMem_setPC, getMem_setReg]
  -- Phase 1: Lower-triangular Gram matrix (PC 258..286)
  obtain ⟨s2, hgram, hpc2, hreg2, hmb2, _, hfill2⟩ :=
    cb_gram_phase env hcol k le_rfl s1 (holdsBasis_of_memEqOutsideBareiss env hB hmb_s1) rfl
      (by rw [hreg_s1 .x8 (by decide), hs0]) (by rw [hreg_s1 .x9 (by decide), hs1])
      (by rw [hreg_s1 .x18 (by decide), hs2])
      (by simp only [Nat.sub_self, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
  -- PC 286: ADDI x21, x0, 0
  have h1 := step_ADDI (regions := regions) (s := s2) (by decide) hpc2 decode_286
  set s3 := (s2.setReg .x21 (s2.getReg .x0 + signExtend12 0)).setPC (pcAddr 287)
  have hreg_s23 : RegsEqOutside ClobBareiss s2 s3 := by
    intro r hr; have h21 : r ≠ .x21 := fun h => hr (by subst h; decide)
    simp only [s3, getReg_setPC, getReg_setReg_ne _ _ h21]
  have hmb_s23 : MemEqOutsideBareiss regions.scratch.1 s2 s3 :=
    MemEqOutsideBareiss.ofMemEq fun _ => by simp only [s3, getMem_setPC, getMem_setReg]
  have hreg_s3 := (hreg_s1.trans hreg2).trans hreg_s23
  have hmb_s3 := (hmb_s1.trans hmb2).trans hmb_s23
  have hread32 : ∀ a, readBigS s3 a = readBigS s2 a := fun a =>
    readBigS_eq_of_limbs fun _ _ => by simp only [s3, slotLimb, getMem_setPC, getMem_setReg]
  -- Phase 2: Lower-triangular Bareiss elimination (PC 287..338)
  obtain ⟨s4, hbar, hpc4, hreg4, hmb4, hfin4⟩ :=
    cb_p_loop env hdet hgs hcol (k - 1) (by omega) s3 rfl
      (by rw [hreg_s3 .x8 (by decide), hs0]) (by rw [hreg_s3 .x9 (by decide), hs1])
      (by simp only [show k - 1 - (k - 1) = 0 by omega, s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
      (by rw [t4_preserved_of_memEqOutsideBareiss env hmb_s3, ht4])
      (fun i' j' _ hi' _ hj' => by
        rw [hread32, show k - 1 - (k - 1) = 0 by omega]; exact hfill2 i' j' (by omega) hi' hj')
      (fun _ _ _ _ hlt => by omega)
  have hreg_all := hreg_s3.trans hreg4
  have hmb_all := hmb_s3.trans hmb4
  -- PC 338: JALR x0, x27, 0
  have hret_step := step_JALR_ret (regions := regions) (s := s4) (by decide) hret hpc4 decode_338
    (by rw [hreg_all .x27 (by decide), hs11])
  set t := s4.setPC (pcAddr retIdx)
  have htri : sumTri (k - 1) ≤ 84 := sumTri_le_84 (by omega)
  have hruns := (((h0.trans hgram).trans h1).trans hbar).trans hret_step
  refine ⟨t, hruns.weaken (by omega), rfl, hreg_all.setPC_right, hmb_all.setPC_right, ?_⟩
  intro i j hji
  rw [show readBigS t (mSlot regions.scratch.1 i.val j.val) = readBigS s4 (mSlot regions.scratch.1 i.val j.val) from rfl]
  exact hfin4 i j hji

end HermiteSVP.LLL.Bareiss
