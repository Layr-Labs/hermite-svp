import Submission.Riscv.BigIntDiv
import Submission.Math.Bounds

/-!
# Verification of `compute_bareiss` (PC 183..277)

Proves exact functional correctness, memory framing, register preservation,
and tight cycle bound (`≤ 36_500_000` cycles) for the exact-integer Gram +
Bareiss elimination subroutine `compute_bareiss`.
-/

namespace HermiteSVP.LLL.Bareiss

open HermiteSVP.Riscv RiscvZkvm.Rv64 HermiteSVP.LLL.Code HermiteSVP.LLL.RiscvCore
open HermiteSVP.LLL.Math HermiteSVP.LLL.BigInt
open scoped BigOperators

/-! ## Scratch Slot Addressing, Basis Memory Representation, and Framing -/

/-- Byte address of 10-limb scratch temporary `T_idx` (`0 ≤ idx < 7`). -/
def tSlot (sb idx : Nat) : Nat := sb + 80 * idx

/-- Byte address of 10-limb Bareiss matrix entry `M[i, j]` (`0 ≤ i, j < 8`). -/
def mSlot (sb i j : Nat) : Nat := sb + 560 + 80 * (8 * i + j)

/-- Byte address of basis entry `B[r, c]` in the input region. -/
def bAddr (k r c : Nat) : Nat := DIMENSION_INPUT_BASE + 8 + 8 * (r * k + c)

/-- State `s` holds integer basis `B : Basis k` as 64-bit two's-complement words in row-major order. -/
def HoldsBasis {k : Nat} (s : State) (B : Basis k) : Prop :=
  ∀ (r c : Fin k), s.getMem (BitVec.ofNat 64 (bAddr k r.val c.val)) = BitVec.ofInt 64 (B r c)

/-- Registers clobbered by `compute_bareiss` (all of `ClobSdiv` plus `x4, x21, x22, x23`).
    Preserves `x8 (s0), x9 (s1), x18 (s2), x19 (s3), x20 (s4), x27 (s11)`. -/
def ClobBareiss : List Reg :=
  [.x1, .x3, .x4, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x21, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31]

lemma ClobLeaf_sub_Bareiss : ∀ r, r ∈ ClobLeaf → r ∈ ClobBareiss := by decide
lemma ClobMul_sub_Bareiss : ∀ r, r ∈ ClobMul → r ∈ ClobBareiss := by decide
lemma ClobSdiv_sub_Bareiss : ∀ r, r ∈ ClobSdiv → r ∈ ClobBareiss := by decide

/-- Memory outside `compute_bareiss`'s working scratch (`T0, T1, T5, T6, M[0..7, 0..7]`) is preserved.
    In particular, input `B`, `output`, and `T2, T3, T4` (`sb + 160 .. sb + 400`) are untouched! -/
def MemEqOutsideBareiss (sb : Nat) (s t : State) : Prop :=
  ∀ a : Word,
    (a.toNat < sb ∨ (sb + 160 ≤ a.toNat ∧ a.toNat < sb + 400) ∨ sb + SCRATCH_BYTES ≤ a.toNat) →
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
    (hbase : (sb ≤ base ∧ base + 80 ≤ sb + 160) ∨ (sb + 400 ≤ base ∧ base + 80 ≤ sb + SCRATCH_BYTES))
    (h : MemEqOutside base (base + 80) s t) : MemEqOutsideBareiss sb s t := by
  intro a ha
  apply h a
  unfold SCRATCH_BYTES at *
  rcases hbase with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ha with ha | ⟨ha1, ha2⟩ | ha <;> omega

lemma MemEqOutsideBareiss.ofSlots {sb : Nat} {bases : List Nat} {s t : State}
    (hb : ∀ b ∈ bases, (sb ≤ b ∧ b + 80 ≤ sb + 160) ∨ (sb + 400 ≤ b ∧ b + 80 ≤ sb + SCRATCH_BYTES))
    (h : MemEqOutsideSlots bases s t) : MemEqOutsideBareiss sb s t := by
  intro a ha
  apply h a
  intro b hbm
  have hbb := hb b hbm
  unfold SCRATCH_BYTES at *
  rcases hbb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ha with ha | ⟨ha1, ha2⟩ | ha <;> omega

lemma valid_tSlot {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {idx : Nat} (hidx : idx < 7) : ValidSlot regions (tSlot regions.scratch.1 idx) := by
  have hal := env.scratch_base_align
  exact ⟨by unfold tSlot; omega, by unfold tSlot SCRATCH_BYTES; omega, by unfold tSlot; omega⟩

lemma valid_mSlot {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {i j : Nat} (hi : i < 8) (hj : j < 8) : ValidSlot regions (mSlot regions.scratch.1 i j) := by
  have hal := env.scratch_base_align
  exact ⟨by unfold mSlot; omega, by unfold mSlot SCRATCH_BYTES; omega, by unfold mSlot; omega⟩

lemma tSlot_disj_tSlot {sb i1 i2 : Nat} (hne : i1 ≠ i2) :
    SlotDisj (tSlot sb i1) (tSlot sb i2) := by
  unfold SlotDisj tSlot; omega

lemma tSlot_disj_mSlot {sb idx i j : Nat} (hidx : idx < 7) :
    SlotDisj (tSlot sb idx) (mSlot sb i j) :=
  Or.inl (by unfold tSlot mSlot; omega)

lemma mSlot_disj_mSlot {sb i1 j1 i2 j2 : Nat} (hi1 : i1 < 8) (hj1 : j1 < 8)
    (hi2 : i2 < 8) (hj2 : j2 < 8) (hne : i1 ≠ i2 ∨ j1 ≠ j2) :
    SlotDisj (mSlot sb i1 j1) (mSlot sb i2 j2) := by
  unfold SlotDisj mSlot
  have : 8 * i1 + j1 ≠ 8 * i2 + j2 := by omega
  omega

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

lemma mSlot_addr_calc {sb i j : Nat} (hsb : sb + SCRATCH_BYTES < 2 ^ 30) (hi : i < 8) (hj : j < 8) :
    (BitVec.ofNat 64 sb +
      (((BitVec.ofNat 64 i <<< (3 : Nat)) + BitVec.ofNat 64 j) *
        ((0 : Word) + signExtend12 80))) + signExtend12 560 =
    BitVec.ofNat 64 (mSlot sb i j) := by
  have h80 : (0 : Word) + signExtend12 80 = BitVec.ofNat 64 80 := by decide
  rw [h80, bv_shl3_small (by omega), bv_add_small (by omega),
      bv_mul_small (by omega) (by omega), bv_add_small (by unfold SCRATCH_BYTES at hsb; omega)]
  have h560 : (560 : BitVec 12) = BitVec.ofNat 12 560 := rfl
  rw [h560, addr_add_imm (base := sb + (8 * i + j) * 80) (off := 560)
    (by unfold SCRATCH_BYTES at hsb; omega) (by decide)]
  exact congrArg (BitVec.ofNat 64) (by unfold mSlot; omega)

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

/-- Reusable 6-instruction `M[i, j]` address calculation block:
    `SLLI rd, ri, 3; ADD rd, rd, rj; ADDI x5, x0, 80; MUL rd, rd, x5; ADD rd, x8, rd; ADDI rd, rd, 560`.
    Returns an opaque state `t`, preventing exponential `let`/`set` term blowup in callers! -/
lemma step_load_mSlot {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {pc0 i j : Nat} {rd ri rj : Reg} {s : State}
    (hpc0 : pc0 + 6 < 2 ^ 40) (hi : i < 8) (hj : j < 8)
    (hrd0 : rd ≠ .x0) (hrd5 : rd ≠ .x5) (hrd8 : rd ≠ .x8) (hrdrj : rd ≠ rj)
    (hpc : s.pc = pcAddr pc0)
    (hd0 : (image.code[pc0]?).bind decodeInstruction = some (.base (.SLLI rd ri 3)))
    (hd1 : (image.code[pc0 + 1]?).bind decodeInstruction = some (.base (.ADD rd rd rj)))
    (hd2 : (image.code[pc0 + 2]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 80)))
    (hd3 : (image.code[pc0 + 3]?).bind decodeInstruction = some (.base (.MUL rd rd .x5)))
    (hd4 : (image.code[pc0 + 4]?).bind decodeInstruction = some (.base (.ADD rd .x8 rd)))
    (hd5 : (image.code[pc0 + 5]?).bind decodeInstruction = some (.base (.ADDI rd rd 560)))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (hri : s.getReg ri = BitVec.ofNat 64 i)
    (hrj : s.getReg rj = BitVec.ofNat 64 j) :
    ∃ t : State,
      RunsLe regions s t 7 ∧
      t.pc = pcAddr (pc0 + 6) ∧
      RegsEqOutside [.x5, rd] s t ∧
      MemEq s t ∧
      t.getReg rd = BitVec.ofNat 64 (mSlot regions.scratch.1 i j) := by
  have hsb_lt := env.scratch_end_lt
  have h0 := step_SLLI (regions := regions) (s := s) (by omega) hpc hd0
  set s1 := (s.setReg rd (s.getReg ri <<< (3 : Nat))).setPC (pcAddr (pc0 + 1))
  have hs1_rd : s1.getReg rd = BitVec.ofNat 64 (8 * i) := by
    rw [show s1.getReg rd = s.getReg ri <<< (3 : Nat) by simp only [s1, getReg_setPC, getReg_setReg_eq, hrd0, ite_true, ite_false],
        hri]; exact bv_shl3_small (by omega)
  have hs1_rj : s1.getReg rj = BitVec.ofNat 64 j := by
    simp only [s1, getReg_setPC, getReg_setReg_ne _ _ hrdrj.symm, hrj]
  have hs1_s0 : s1.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by
    simp only [s1, getReg_setPC, getReg_setReg_ne _ _ hrd8.symm, hs0]
  have h1 := step_ADD (regions := regions) (s := s1) (by omega) rfl hd1
  set s2 := (s1.setReg rd (s1.getReg rd + s1.getReg rj)).setPC (pcAddr (pc0 + 2))
  have hs2_rd : s2.getReg rd = BitVec.ofNat 64 (8 * i + j) := by
    rw [show s2.getReg rd = s1.getReg rd + s1.getReg rj by simp only [s2, getReg_setPC, getReg_setReg_eq, hrd0, ite_true, ite_false],
        hs1_rd, hs1_rj]; exact bv_add_small (by omega)
  have hs2_s0 : s2.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by
    simp only [s2, getReg_setPC, getReg_setReg_ne _ _ hrd8.symm, hs1_s0]
  have h2 := step_ADDI (regions := regions) (s := s2) (by omega) rfl hd2
  set s3 := (s2.setReg .x5 (s2.getReg .x0 + signExtend12 80)).setPC (pcAddr (pc0 + 3))
  have hs3_x5 : s3.getReg .x5 = BitVec.ofNat 64 80 := by
    simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
  have hs3_rd : s3.getReg rd = BitVec.ofNat 64 (8 * i + j) := by
    simp only [s3, getReg_setPC, getReg_setReg_ne _ _ hrd5, hs2_rd]
  have hs3_s0 : s3.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by
    simp only [s3, getReg_setPC, getReg_setReg_ne _ _ (by decide : Reg.x8 ≠ .x5), hs2_s0]
  have h3 := step_MUL (regions := regions) (s := s3) (by omega) rfl hd3
  set s4 := (s3.setReg rd (s3.getReg rd * s3.getReg .x5)).setPC (pcAddr (pc0 + 4))
  have hs4_rd : s4.getReg rd = BitVec.ofNat 64 ((8 * i + j) * 80) := by
    rw [show s4.getReg rd = s3.getReg rd * s3.getReg .x5 by simp only [s4, getReg_setPC, getReg_setReg_eq, hrd0, ite_true, ite_false],
        hs3_rd, hs3_x5]; exact bv_mul_small (by omega) (by omega)
  have hs4_s0 : s4.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by
    simp only [s4, getReg_setPC, getReg_setReg_ne _ _ hrd8.symm, hs3_s0]
  have h4 := step_ADD (regions := regions) (s := s4) (by omega) rfl hd4
  set s5 := (s4.setReg rd (s4.getReg .x8 + s4.getReg rd)).setPC (pcAddr (pc0 + 5))
  have hs5_rd : s5.getReg rd = BitVec.ofNat 64 (regions.scratch.1 + (8 * i + j) * 80) := by
    rw [show s5.getReg rd = s4.getReg .x8 + s4.getReg rd by simp only [s5, getReg_setPC, getReg_setReg_eq, hrd0, ite_true, ite_false],
        hs4_s0, hs4_rd]; exact bv_add_small (by unfold SCRATCH_BYTES at hsb_lt; omega)
  have h5 := step_ADDI (regions := regions) (s := s5) (by omega) rfl hd5
  set t := (s5.setReg rd (s5.getReg rd + signExtend12 560)).setPC (pcAddr (pc0 + 6))
  have ht_rd : t.getReg rd = BitVec.ofNat 64 (mSlot regions.scratch.1 i j) := by
    rw [show t.getReg rd = s5.getReg rd + signExtend12 560 by simp only [t, getReg_setPC, getReg_setReg_eq, hrd0, ite_true, ite_false],
        hs5_rd, show (560 : BitVec 12) = BitVec.ofNat 12 560 from rfl,
        addr_add_imm (base := regions.scratch.1 + (8 * i + j) * 80) (off := 560)
          (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)]
    exact congrArg (BitVec.ofNat 64) (by unfold mSlot; omega)
  have hreg : RegsEqOutside [.x5, rd] s t := by
    intro r hr
    have h5' : r ≠ .x5 := fun h => hr (by subst h; simp)
    have hrd' : r ≠ rd := fun h => hr (by subst h; simp)
    have hstep5 : t.getReg r = s5.getReg r := by simp only [t, getReg_setPC, getReg_setReg_ne _ _ hrd']
    have hstep4 : s5.getReg r = s4.getReg r := by simp only [s5, getReg_setPC, getReg_setReg_ne _ _ hrd']
    have hstep3 : s4.getReg r = s3.getReg r := by simp only [s4, getReg_setPC, getReg_setReg_ne _ _ hrd']
    have hstep2 : s3.getReg r = s2.getReg r := by simp only [s3, getReg_setPC, getReg_setReg_ne _ _ h5']
    have hstep1 : s2.getReg r = s1.getReg r := by simp only [s2, getReg_setPC, getReg_setReg_ne _ _ hrd']
    have hstep0 : s1.getReg r = s.getReg r := by simp only [s1, getReg_setPC, getReg_setReg_ne _ _ hrd']
    exact hstep5.trans (hstep4.trans (hstep3.trans (hstep2.trans (hstep1.trans hstep0))))
  have hmem : MemEq s t := fun a => by
    have h5' : t.getMem a = s5.getMem a := by simp only [t, getMem_setPC, getMem_setReg]
    have h4' : s5.getMem a = s4.getMem a := by simp only [s5, getMem_setPC, getMem_setReg]
    have h3' : s4.getMem a = s3.getMem a := by simp only [s4, getMem_setPC, getMem_setReg]
    have h2' : s3.getMem a = s2.getMem a := by simp only [s3, getMem_setPC, getMem_setReg]
    have h1' : s2.getMem a = s1.getMem a := by simp only [s2, getMem_setPC, getMem_setReg]
    have h0' : s1.getMem a = s.getMem a := by simp only [s1, getMem_setPC, getMem_setReg]
    exact h5'.trans (h4'.trans (h3'.trans (h2'.trans (h1'.trans h0'))))
  have hruns := ((((h0.trans h1).trans h2).trans h3).trans h4).trans h5
  exact ⟨t, hruns.weaken (by decide), rfl, hreg, hmem, ht_rd⟩

/-- Sum of squares `∑_{t=1}^{n} t^2` for tight Bareiss cycle counting (`sumSq 7 = 140`). -/
def sumSq : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) * (n + 1) + sumSq n

lemma sumSq_le_140 {n : Nat} (hn : n ≤ 7) : sumSq n ≤ 140 := by
  interval_cases n <;> decide

/-! ## Loop 1: Exact Integer Gram Matrix Computation (PC 183..213) -/

/-- One iteration of `cb_gr_loop` (PC 189..202): accumulates `B[r, i] * B[r, j]` into `x11`. -/
private lemma cb_gr_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} {s : State} {i j r : Nat}
    (hi : i < k) (hj : j < k) (hr : r < k)
    (hB : HoldsBasis s B)
    (hpc : s.pc = pcAddr 189)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8))
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 i)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 j)
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 r) :
    ∃ t : State,
      RunsLe regions s t 16 ∧
      t.pc = pcAddr 189 ∧
      RegsEqOutside [.x5, .x6, .x7, .x11, .x23] s t ∧
      MemEq s t ∧
      t.getReg .x23 = BitVec.ofNat 64 (r + 1) ∧
      t.getReg .x11 = s.getReg .x11 +
        BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨i, hi⟩ * B ⟨r, hr⟩ ⟨j, hj⟩) := by
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_189
    (by rw [hs7, hs1]; exact bge_lt_false (by omega) (by omega) hr)
  set s1 := s.setPC (pcAddr 190)
  have h1 := step_MUL (regions := regions) (s := s1) (by decide) rfl decode_190
  set s2 := (s1.setReg .x5 (s1.getReg .x23 * s1.getReg .x9)).setPC (pcAddr 191)
  have h2 := step_SLLI (regions := regions) (s := s2) (by decide) rfl decode_191
  set s3 := (s2.setReg .x5 (s2.getReg .x5 <<< (3 : Nat))).setPC (pcAddr 192)
  have h3 := step_ADD (regions := regions) (s := s3) (by decide) rfl decode_192
  set s4 := (s3.setReg .x5 (s3.getReg .x18 + s3.getReg .x5)).setPC (pcAddr 193)
  have h4 := step_SLLI (regions := regions) (s := s4) (by decide) rfl decode_193
  set s5 := (s4.setReg .x6 (s4.getReg .x21 <<< (3 : Nat))).setPC (pcAddr 194)
  have h5 := step_ADD (regions := regions) (s := s5) (by decide) rfl decode_194
  set s6 := (s5.setReg .x6 (s5.getReg .x5 + s5.getReg .x6)).setPC (pcAddr 195)
  have h6 := step_SLLI (regions := regions) (s := s6) (by decide) rfl decode_195
  set s7 := (s6.setReg .x7 (s6.getReg .x22 <<< (3 : Nat))).setPC (pcAddr 196)
  have h7 := step_ADD (regions := regions) (s := s7) (by decide) rfl decode_196
  set s8 := (s7.setReg .x7 (s7.getReg .x5 + s7.getReg .x7)).setPC (pcAddr 197)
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
  have h8 := step_LD (regions := regions) (s := s8) (by decide) rfl decode_197
    (by rw [haddrI]; exact haccI.2.1) (by rw [haddrI]; exact haccI.2.2.1) (by rw [haddrI]; exact haccI.2.2.2)
  set s9 := (s8.setReg .x6 (s8.getMem (s8.getReg .x6 + signExtend12 0))).setPC (pcAddr 198)
  have haddrJ : s9.getReg .x7 + signExtend12 0 = BitVec.ofNat 64 (bAddr k r j) := by
    simp only [s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs8_x7]
    exact addr_add_zero (bAddr k r j) (by unfold bAddr DIMENSION_INPUT_BASE; omega)
  have h9 := step_LD (regions := regions) (s := s9) (by decide) rfl decode_198
    (by rw [haddrJ]; exact haccJ.2.1) (by rw [haddrJ]; exact haccJ.2.2.1) (by rw [haddrJ]; exact haccJ.2.2.2)
  set s10 := (s9.setReg .x7 (s9.getMem (s9.getReg .x7 + signExtend12 0))).setPC (pcAddr 199)
  have h10 := step_MUL (regions := regions) (s := s10) (by decide) rfl decode_199
  set s11 := (s10.setReg .x6 (s10.getReg .x6 * s10.getReg .x7)).setPC (pcAddr 200)
  have h11 := step_ADD (regions := regions) (s := s11) (by decide) rfl decode_200
  set s12 := (s11.setReg .x11 (s11.getReg .x11 + s11.getReg .x6)).setPC (pcAddr 201)
  have h12 := step_ADDI (regions := regions) (s := s12) (by decide) rfl decode_201
  set s13 := (s12.setReg .x23 (s12.getReg .x23 + signExtend12 1)).setPC (pcAddr 202)
  have h13 := step_JAL (regions := regions) (s := s13) (target := 189) (by decide) (by decide) rfl decode_202 (by decide)
  set t := (s13.setReg .x0 (pcAddr 203)).setPC (pcAddr 189)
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
    have hx0 : (s13.setReg .x0 (pcAddr 203)).getReg .x23 = s13.getReg .x23 := rfl
    simp only [t, getReg_setPC, hx0, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
      getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs7]
    exact bv_add_one (by omega)
  have ht_x11 : t.getReg .x11 = s.getReg .x11 + BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨i, hi⟩ * B ⟨r, hr⟩ ⟨j, hj⟩) := by
    have hx0 : (s13.setReg .x0 (pcAddr 203)).getReg .x11 = s13.getReg .x11 := rfl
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

/-- Full `cb_gr_loop` (PC 189..203): finishes dot product `∑_{r=r0}^{k-1} B[r,i]*B[r,j]` in `x11`. -/
private lemma cb_gr_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} {i j : Nat} (hi : i < k) (hj : j < k) :
    ∀ (rem : Nat), rem ≤ k → ∀ (s : State),
      HoldsBasis s B →
      s.pc = pcAddr 189 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) →
      s.getReg .x21 = BitVec.ofNat 64 i →
      s.getReg .x22 = BitVec.ofNat 64 j →
      s.getReg .x23 = BitVec.ofNat 64 (k - rem) →
      ∃ t : State,
        RunsLe regions s t (16 * rem + 1) ∧
        t.pc = pcAddr 203 ∧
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
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 203) (by decide) (by decide) hpc decode_189 (by decide)
      (by rw [hs7, hs1]; simp only [Nat.sub_zero]; exact bge_ge_true (by omega) (by omega) le_rfl)
    refine ⟨s.setPC (pcAddr 203), h0.weaken (by omega), rfl,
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

/-- One iteration of `cb_gj_loop` (PC 186..211): computes and stores `M[i, j] = G[i, j]`. -/
private lemma cb_gj_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hcol : ∀ l : Fin k, normSq (col B l) < (2 : ℝ) ^ 41)
    {s : State} {i j : Nat} (hi : i < k) (hj : j < k)
    (hB : HoldsBasis s B)
    (hpc : s.pc = pcAddr 186)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8))
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 i)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 j) :
    ∃ t : State,
      RunsLe regions s t 230 ∧
      t.pc = pcAddr 186 ∧
      RegsEqOutside ClobBareiss s t ∧
      MemEqOutside (mSlot regions.scratch.1 i j) (mSlot regions.scratch.1 i j + 80) s t ∧
      t.getReg .x21 = BitVec.ofNat 64 i ∧
      t.getReg .x22 = BitVec.ofNat 64 (j + 1) ∧
      readBigS t (mSlot regions.scratch.1 i j) = bareissInt B 0 ⟨i, hi⟩ ⟨j, hj⟩ := by
  set sb := regions.scratch.1
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb_lt := env.scratch_end_lt
  have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_186
    (by rw [hs6, hs1]; exact bge_lt_false (by omega) (by omega) hj)
  set s1 := s.setPC (pcAddr 187)
  have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_187
  set s2 := (s1.setReg .x11 (s1.getReg .x0 + signExtend12 0)).setPC (pcAddr 188)
  have h2 := step_ADDI (regions := regions) (s := s2) (by decide) rfl decode_188
  set s3 := (s2.setReg .x23 (s2.getReg .x0 + signExtend12 0)).setPC (pcAddr 189)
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
  -- PC 203..209: x10 := mSlot sb i j; bi_from_s64(x10, x11)
  have h3 := step_SLLI (regions := regions) (s := s4) (by decide) hpc4 decode_203
  set s5 := (s4.setReg .x10 (s4.getReg .x21 <<< (3 : Nat))).setPC (pcAddr 204)
  have h4 := step_ADD (regions := regions) (s := s5) (by decide) rfl decode_204
  set s6 := (s5.setReg .x10 (s5.getReg .x10 + s5.getReg .x22)).setPC (pcAddr 205)
  have h5 := step_ADDI (regions := regions) (s := s6) (by decide) rfl decode_205
  set s7 := (s6.setReg .x5 (s6.getReg .x0 + signExtend12 80)).setPC (pcAddr 206)
  have h6 := step_MUL (regions := regions) (s := s7) (by decide) rfl decode_206
  set s8 := (s7.setReg .x10 (s7.getReg .x10 * s7.getReg .x5)).setPC (pcAddr 207)
  have h7 := step_ADD (regions := regions) (s := s8) (by decide) rfl decode_207
  set s9 := (s8.setReg .x10 (s8.getReg .x8 + s8.getReg .x10)).setPC (pcAddr 208)
  have h8 := step_ADDI (regions := regions) (s := s9) (by decide) rfl decode_208
  set s10 := (s9.setReg .x10 (s9.getReg .x10 + signExtend12 560)).setPC (pcAddr 209)
  have h9 := step_JAL (regions := regions) (s := s10) (target := PC_bi_from_s64) (by decide) (by decide) rfl decode_209 (by decide)
  set s11 := (s10.setReg .x1 (pcAddr 210)).setPC (pcAddr PC_bi_from_s64)
  have hpre2 := (((((h3.trans h4).trans h5).trans h6).trans h7).trans h8).trans h9
  have hs4_s0 : s4.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg4 .x8 (by decide), hreg_s3 .x8 (by decide), hs0]
  have hs4_x21 : s4.getReg .x21 = BitVec.ofNat 64 i := by
    rw [hreg4 .x21 (by decide)]; simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5]
  have hs4_x22 : s4.getReg .x22 = BitVec.ofNat 64 j := by
    rw [hreg4 .x22 (by decide)]; simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6]
  have hs11_ra : s11.getReg .x1 = pcAddr 210 := by simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hs11_x10 : s11.getReg .x10 = BitVec.ofNat 64 (mSlot sb i j) := by
    simp only [s11, s10, s9, s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true,
      getReg_x0, hs4_s0, hs4_x21, hs4_x22]
    exact mSlot_addr_calc hsb_lt (by omega) (by omega)
  have hs11_x11 : s11.getReg .x11 = BitVec.ofInt 64 (bareissInt B 0 ⟨i, hi⟩ ⟨j, hj⟩) := by
    have heq : s11.getReg .x11 = s4.getReg .x11 := by
      simp only [s11, s10, s9, s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [heq, hx11_4, hs3_x11, show (0 : Word) = 0#64 from rfl, BitVec.zero_add, bareissInt_zero]
    apply congrArg (BitVec.ofInt 64)
    simp only [Nat.sub_self, ← Finset.range_eq_Ico]
    have hf : ∑ r : Fin k, B r ⟨i, hi⟩ * B r ⟨j, hj⟩ =
        ∑ r : Fin k, (if hr : r.val < k then B ⟨r.val, hr⟩ ⟨i, hi⟩ * B ⟨r.val, hr⟩ ⟨j, hj⟩ else 0) :=
      Finset.sum_congr rfl fun r _ => by simp [r.isLt]
    rw [hf, Fin.sum_univ_eq_sum_range (fun r => if hr : r < k then B ⟨r, hr⟩ ⟨i, hi⟩ * B ⟨r, hr⟩ ⟨j, hj⟩ else 0) k]
  have hreg_s411 : RegsEqOutside ClobBareiss s4 s11 := by
    intro r hr
    have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    have h5 : r ≠ .x5 := fun h => hr (by subst h; decide)
    have h10 : r ≠ .x10 := fun h => hr (by subst h; decide)
    simp only [s11, s10, s9, s8, s7, s6, s5, getReg_setPC, getReg_setReg_ne _ _ h1,
      getReg_setReg_ne _ _ h10, getReg_setReg_ne _ _ h5]
  have hmem_s411 : MemEq s4 s11 := fun _ => by simp only [s11, s10, s9, s8, s7, s6, s5, getMem_setPC, getMem_setReg]
  obtain ⟨s12, hfrom, hpc12, hreg12, hmem12, hm_val⟩ :=
    bi_from_s64_spec env (valid_mSlot env (by omega) (by omega)) (by decide) rfl hs11_ra hs11_x10 hs11_x11
  -- PC 210..211: j := j + 1, JAL x0, -100 (-> 186)
  have h10 := step_ADDI (regions := regions) (s := s12) (by decide) hpc12 decode_210
  set s13 := (s12.setReg .x22 (s12.getReg .x22 + signExtend12 1)).setPC (pcAddr 211)
  have h11 := step_JAL (regions := regions) (s := s13) (target := 186) (by decide) (by decide) rfl decode_211 (by decide)
  set t := (s13.setReg .x0 (pcAddr 212)).setPC (pcAddr 186)
  have hreg_all : RegsEqOutside ClobBareiss s t := by
    have h1' := ((hreg_s3.trans (hreg4.mono (by decide))).trans hreg_s411).trans (hreg12.mono ClobLeaf_sub_Bareiss)
    intro r hr
    have h22 : r ≠ .x22 := fun h => hr (by subst h; decide)
    have hx0 : (s13.setReg .x0 (pcAddr 212)).getReg r = s13.getReg r := rfl
    simp only [t, getReg_setPC, hx0, s13, getReg_setReg_ne _ _ h22]; exact h1' r hr
  have hmem_all : MemEqOutside (mSlot sb i j) (mSlot sb i j + 80) s t := by
    intro a ha
    have hm1 : s11.getMem a = s.getMem a := (hmem_s411 a).trans ((hmem4 a).trans (hmem_s3 a))
    have hm2 : s12.getMem a = s11.getMem a := hmem12 a ha
    have hm3 : t.getMem a = s12.getMem a := by simp only [t, s13, getMem_setPC, getMem_setReg]
    exact hm3.trans (hm2.trans hm1)
  have hs12_x21 : s12.getReg .x21 = BitVec.ofNat 64 i := by
    rw [hreg12 .x21 (by decide)]; simp only [s11, s10, s9, s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_x21]
  have hs12_x22 : s12.getReg .x22 = BitVec.ofNat 64 j := by
    rw [hreg12 .x22 (by decide)]; simp only [s11, s10, s9, s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_x22]
  have ht_x21 : t.getReg .x21 = BitVec.ofNat 64 i := by
    have hx0 : (s13.setReg .x0 (pcAddr 212)).getReg .x21 = s13.getReg .x21 := rfl
    simp only [t, getReg_setPC, hx0, s13, getReg_setReg_eq, reduceCtorEq, ite_false, hs12_x21]
  have ht_x22 : t.getReg .x22 = BitVec.ofNat 64 (j + 1) := by
    have hx0 : (s13.setReg .x0 (pcAddr 212)).getReg .x22 = s13.getReg .x22 := rfl
    simp only [t, getReg_setPC, hx0, s13, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs12_x22]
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
    rw [show readBigS t (mSlot sb i j) = readBigS s12 (mSlot sb i j) from
          readBigS_eq_of_limbs fun _ _ => by simp only [t, s13, slotLimb, getMem_setPC, getMem_setReg],
        hm_val, htoInt]
  have hruns := ((((hpre1.trans hgr).trans hpre2).trans hfrom).trans h10).trans h11
  exact ⟨t, hruns.weaken (by omega), rfl, hreg_all, hmem_all, ht_x21, ht_x22, hval⟩

/-- Full `cb_gj_loop` for fixed row `i`: fills `M[i, j] = bareissInt B 0 i j` for `j ∈ [j0, k)`. -/
private lemma cb_gj_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hcol : ∀ l : Fin k, normSq (col B l) < (2 : ℝ) ^ 41)
    {i : Nat} (hi : i < k) :
    ∀ (rem : Nat), rem ≤ k → ∀ (s : State),
      HoldsBasis s B →
      s.pc = pcAddr 186 →
      s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) →
      s.getReg .x21 = BitVec.ofNat 64 i →
      s.getReg .x22 = BitVec.ofNat 64 (k - rem) →
      ∃ t : State,
        RunsLe regions s t (230 * rem + 1) ∧
        t.pc = pcAddr 212 ∧
        RegsEqOutside ClobBareiss s t ∧
        MemEqOutsideBareiss regions.scratch.1 s t ∧
        t.getReg .x21 = BitVec.ofNat 64 i ∧
        (∀ i' j', i' < k → j' < k → (i' ≠ i ∨ j' < k - rem) →
          readBigS t (mSlot regions.scratch.1 i' j') = readBigS s (mSlot regions.scratch.1 i' j')) ∧
        (∀ j', k - rem ≤ j' → (hj' : j' < k) →
          readBigS t (mSlot regions.scratch.1 i j') = bareissInt B 0 ⟨i, hi⟩ ⟨j', hj'⟩) := by
  intro rem
  induction rem with
  | zero =>
    intro _ s _ hpc _ hs1 _ hs5 hs6
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 212) (by decide) (by decide) hpc decode_186 (by decide)
      (by rw [hs6, hs1]; simp only [Nat.sub_zero]; exact bge_ge_true (by omega) (by omega) le_rfl)
    exact ⟨s.setPC (pcAddr 212), h0.weaken (by omega), rfl,
      (RegsEqOutside.refl _ _).setPC_right, (MemEqOutsideBareiss.refl _ _).setPC_right,
      by simp only [getReg_setPC, hs5],
      fun _ _ _ _ _ => rfl, fun _ h1 h2 => by omega⟩
  | succ rem' ih =>
    intro hrem s hB hpc hs0 hs1 hs2 hs5 hs6
    set sb := regions.scratch.1
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have hsb_lt := env.scratch_end_lt
    have hj : k - (rem' + 1) < k := by omega
    obtain ⟨s1, hstep, hpc1, hreg1, hmem1, hx21_1, hx22_1, hm1⟩ :=
      cb_gj_step env hcol hi hj hB hpc hs0 hs1 hs2 hs5 hs6
    have hmb1 : MemEqOutsideBareiss sb s s1 :=
      MemEqOutsideBareiss.ofSlot (base := mSlot sb i (k - (rem' + 1)))
        (Or.inr ⟨by unfold mSlot; omega, by unfold mSlot SCRATCH_BYTES; omega⟩) hmem1
    have hB1 := holdsBasis_of_memEqOutsideBareiss env hB hmb1
    have hx22_1' : s1.getReg .x22 = BitVec.ofNat 64 (k - rem') := by
      rw [hx22_1]; exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨t, hrest, hpc_t, hreg_t, hmb_t, hx21_t, hpres_t, hfill_t⟩ :=
      ih (by omega) s1 hB1 hpc1 (by rw [hreg1 .x8 (by decide), hs0])
        (by rw [hreg1 .x9 (by decide), hs1]) (by rw [hreg1 .x18 (by decide), hs2]) hx21_1 hx22_1'
    refine ⟨t, (hstep.trans hrest).weaken (by omega), hpc_t, hreg1.trans hreg_t, hmb1.trans hmb_t,
      hx21_t, ?_, ?_⟩
    · intro i' j' hi' hj' hcond
      have hne : i' ≠ i ∨ j' ≠ k - (rem' + 1) := by rcases hcond with h | h; exact Or.inl h; exact Or.inr (by omega)
      have hcond' : i' ≠ i ∨ j' < k - rem' := by rcases hcond with h | h; exact Or.inl h; exact Or.inr (by omega)
      rw [hpres_t i' j' hi' hj' hcond']
      exact readBigS_frame (by unfold mSlot SCRATCH_BYTES at *; omega)
        (mSlot_disj_mSlot (by omega) (by omega) (by omega) (by omega) hne) hmem1
    · intro j' hj'1 hj'2
      by_cases heq : j' = k - (rem' + 1)
      · subst heq
        rw [hpres_t i (k - (rem' + 1)) hi hj (Or.inr (by omega)), hm1]
      · exact hfill_t j' (by omega) hj'2

/-- Full `cb_gi_loop` (PC 183..214): computes entire Gram matrix `M[i, j] = bareissInt B 0 i j`. -/
private lemma cb_gram_phase {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hcol : ∀ l : Fin k, normSq (col B l) < (2 : ℝ) ^ 41) :
    ∀ (rem : Nat), rem ≤ k → ∀ (s : State),
      HoldsBasis s B →
      s.pc = pcAddr 184 →
      s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) →
      s.getReg .x21 = BitVec.ofNat 64 (k - rem) →
      ∃ t : State,
        RunsLe regions s t (1850 * rem + 1) ∧
        t.pc = pcAddr 214 ∧
        RegsEqOutside ClobBareiss s t ∧
        MemEqOutsideBareiss regions.scratch.1 s t ∧
        (∀ i' j', i' < k - rem → j' < k →
          readBigS t (mSlot regions.scratch.1 i' j') = readBigS s (mSlot regions.scratch.1 i' j')) ∧
        (∀ i' j', k - rem ≤ i' → (hi' : i' < k) → (hj' : j' < k) →
          readBigS t (mSlot regions.scratch.1 i' j') = bareissInt B 0 ⟨i', hi'⟩ ⟨j', hj'⟩) := by
  intro rem
  induction rem with
  | zero =>
    intro _ s _ hpc _ hs1 _ hs5
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 214) (by decide) (by decide) hpc decode_184 (by decide)
      (by rw [hs5, hs1]; simp only [Nat.sub_zero]; exact bge_ge_true (by omega) (by omega) le_rfl)
    exact ⟨s.setPC (pcAddr 214), h0.weaken (by omega), rfl,
      (RegsEqOutside.refl _ _).setPC_right, (MemEqOutsideBareiss.refl _ _).setPC_right,
      fun _ _ _ _ => rfl, fun _ _ h1 h2 => by omega⟩
  | succ rem' ih =>
    intro hrem s hB hpc hs0 hs1 hs2 hs5
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have hi : k - (rem' + 1) < k := by omega
    have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_184
      (by rw [hs5, hs1]; exact bge_lt_false (by omega) (by omega) hi)
    set s1 := s.setPC (pcAddr 185)
    have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_185
    set s2 := (s1.setReg .x22 (s1.getReg .x0 + signExtend12 0)).setPC (pcAddr 186)
    have hreg_s2 : RegsEqOutside ClobBareiss s s2 := by
      intro r hr; have h22 : r ≠ .x22 := fun h => hr (by subst h; decide)
      simp only [s2, s1, getReg_setPC, getReg_setReg_ne _ _ h22]
    have hmb_s2 : MemEqOutsideBareiss regions.scratch.1 s s2 :=
      MemEqOutsideBareiss.ofMemEq fun _ => by simp only [s2, s1, getMem_setPC, getMem_setReg]
    obtain ⟨s3, hgj, hpc3, hreg3, hmb3, hx21_3, hpres3, hfill3⟩ :=
      cb_gj_loop env hcol hi k le_rfl s2 (holdsBasis_of_memEqOutsideBareiss env hB hmb_s2) rfl
        (by rw [hreg_s2 .x8 (by decide), hs0]) (by rw [hreg_s2 .x9 (by decide), hs1])
        (by rw [hreg_s2 .x18 (by decide), hs2])
        (by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5])
        (by simp only [Nat.sub_self, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
    have h2 := step_ADDI (regions := regions) (s := s3) (by decide) hpc3 decode_212
    set s4 := (s3.setReg .x21 (s3.getReg .x21 + signExtend12 1)).setPC (pcAddr 213)
    have h3 := step_JAL (regions := regions) (s := s4) (target := 184) (by decide) (by decide) rfl decode_213 (by decide)
    set s5 := (s4.setReg .x0 (pcAddr 214)).setPC (pcAddr 184)
    have hreg_s35 : RegsEqOutside ClobBareiss s3 s5 := by
      intro r hr; have h21 : r ≠ .x21 := fun h => hr (by subst h; decide)
      have hx0 : (s4.setReg .x0 (pcAddr 214)).getReg r = s4.getReg r := rfl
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
      by_cases heq : i' = k - (rem' + 1)
      · subst heq
        rw [hpres_t _ j' (by omega) hj'2]
        have heq53 : readBigS s5 (mSlot regions.scratch.1 (k - (rem' + 1)) j') =
            readBigS s3 (mSlot regions.scratch.1 (k - (rem' + 1)) j') :=
          readBigS_eq_of_limbs fun _ _ => by simp only [s5, s4, slotLimb, getMem_setPC, getMem_setReg]
        rw [heq53]
        exact hfill3 j' (by omega) hj'2
      · exact hfill_t i' j' (by omega) hi'2 hj'2

private lemma bareiss_num_neg_fits10 {k : Nat} (hk8 : k ≤ 8) (B : Basis k) (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hcol : ∀ l : Fin k, normSq (col B l) < (2 : ℝ) ^ 41)
    {pv : Nat} (hpv : pv + 1 < k) (i j : Fin k) :
    Fits10 (-(bareissInt B pv ⟨pv, by omega⟩ ⟨pv, by omega⟩ * bareissInt B pv i j -
              bareissInt B pv i ⟨pv, by omega⟩ * bareissInt B pv ⟨pv, by omega⟩ j)) := by
  have hp6 : pv ≤ 6 := by omega
  have hle : 39 * pv + 41 ≤ 275 := by omega
  have h1 := lt_of_lt_of_le (bareissInt_abs_lt B hdet hgs hcol (by omega) ⟨pv, by omega⟩ ⟨pv, by omega⟩) (pow_le_pow_right₀ (by norm_num) hle)
  have h2 := lt_of_lt_of_le (bareissInt_abs_lt B hdet hgs hcol (by omega) i j) (pow_le_pow_right₀ (by norm_num) hle)
  have h3 := lt_of_lt_of_le (bareissInt_abs_lt B hdet hgs hcol (by omega) i ⟨pv, by omega⟩) (pow_le_pow_right₀ (by norm_num) hle)
  have h4 := lt_of_lt_of_le (bareissInt_abs_lt B hdet hgs hcol (by omega) ⟨pv, by omega⟩ j) (pow_le_pow_right₀ (by norm_num) hle)
  have hp1 : |bareissInt B pv ⟨pv, by omega⟩ ⟨pv, by omega⟩ * bareissInt B pv i j| < (2 : Int) ^ 550 := by
    rw [abs_mul, show (550 : Nat) = 275 + 275 by decide, pow_add]; exact mul_lt_mul'' h1 h2 (abs_nonneg _) (abs_nonneg _)
  have hp2 : |bareissInt B pv i ⟨pv, by omega⟩ * bareissInt B pv ⟨pv, by omega⟩ j| < (2 : Int) ^ 550 := by
    rw [abs_mul, show (550 : Nat) = 275 + 275 by decide, pow_add]; exact mul_lt_mul'' h3 h4 (abs_nonneg _) (abs_nonneg _)
  have h551 : |bareissInt B pv ⟨pv, by omega⟩ ⟨pv, by omega⟩ * bareissInt B pv i j -
      bareissInt B pv i ⟨pv, by omega⟩ * bareissInt B pv ⟨pv, by omega⟩ j| < (2 : Int) ^ 551 := by
    calc _ ≤ _ + _ := abs_sub _ _
      _ < (2 : Int) ^ 550 + (2 : Int) ^ 550 := add_lt_add hp1 hp2
      _ = (2 : Int) ^ 551 := by rw [← mul_two, ← pow_succ]
  exact fits10_of_abs_lt_pow (e := 551) (by decide) (by rwa [abs_neg])

/-! ## Loop 2: Exact Integer Bareiss Elimination (PC 214..277) -/

/-- One inner `(p, i, j)` Bareiss update (PC 220..272):
    replaces `M[i, j]` with `(M[p,p] * M[i,j] - M[i,p] * M[p,j]) / d_p = bareissInt B (p+1) i j`. -/
private lemma cb_j_step {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hcol : ∀ l : Fin k, normSq (col B l) < (2 : ℝ) ^ 41)
    {s : State} {pv i j : Nat}
    (hpv : pv + 1 < k) (hi1 : pv < i) (hi2 : i < k) (hj1 : pv < j) (hj2 : j < k)
    (hpc : s.pc = pcAddr 220)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 pv)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 i)
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 j)
    (ht4 : readBigS s (tSlot regions.scratch.1 4) = 1)
    (hMpp : readBigS s (mSlot regions.scratch.1 pv pv) = bareissInt B pv ⟨pv, by omega⟩ ⟨pv, by omega⟩)
    (hMij : readBigS s (mSlot regions.scratch.1 i j) = bareissInt B pv ⟨i, hi2⟩ ⟨j, hj2⟩)
    (hMip : readBigS s (mSlot regions.scratch.1 i pv) = bareissInt B pv ⟨i, hi2⟩ ⟨pv, by omega⟩)
    (hMpj : readBigS s (mSlot regions.scratch.1 pv j) = bareissInt B pv ⟨pv, by omega⟩ ⟨j, hj2⟩)
    (hDprev : pv > 0 → readBigS s (mSlot regions.scratch.1 (pv - 1) (pv - 1)) = gramDet B pv) :
    ∃ t : State,
      RunsLe regions s t 258500 ∧
      t.pc = pcAddr 220 ∧
      RegsEqOutside ClobBareiss s t ∧
      MemEqOutsideSlots [mSlot regions.scratch.1 i j, tSlot regions.scratch.1 0,
        tSlot regions.scratch.1 1, tSlot regions.scratch.1 5, tSlot regions.scratch.1 6] s t ∧
      t.getReg .x21 = BitVec.ofNat 64 pv ∧
      t.getReg .x22 = BitVec.ofNat 64 i ∧
      t.getReg .x23 = BitVec.ofNat 64 (j + 1) ∧
      readBigS t (mSlot regions.scratch.1 i j) = bareissInt B (pv + 1) ⟨i, hi2⟩ ⟨j, hj2⟩ := by
  set sb := regions.scratch.1
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb_lt := env.scratch_end_lt
  have hfit := bareiss_num_fits10 hk8 B hdet hgs hcol hpv ⟨i, hi2⟩ ⟨j, hj2⟩
  -- PC 220..234: T0 := M[pv, pv] * M[i, j]
  have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_220
    (by rw [hs7, hs1]; exact bge_lt_false (by omega) (by omega) hj2)
  set s1 := s.setPC (pcAddr 221)
  have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_221
  set s2 := (s1.setReg .x10 (s1.getReg .x8 + signExtend12 0)).setPC (pcAddr 222)
  have hs2_s0 : s2.getReg .x8 = BitVec.ofNat 64 sb := by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs0]
  have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs0]
    unfold tSlot; simp only [mul_zero, Nat.add_zero]; exact addr_add_zero sb (by unfold SCRATCH_BYTES at hsb_lt; omega)
  have hs2_x21 : s2.getReg .x21 = BitVec.ofNat 64 pv := by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5]
  have hs2_x22 : s2.getReg .x22 = BitVec.ofNat 64 i := by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6]
  have hs2_x23 : s2.getReg .x23 = BitVec.ofNat 64 j := by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs7]
  obtain ⟨s8, hm_pp, hpc8, hreg8, hmem8, hs8_x11⟩ :=
    step_load_mSlot env (pc0 := 222) (i := pv) (j := pv) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      rfl decode_222 decode_223 decode_224 decode_225 decode_226 decode_227 hs2_s0 hs2_x21 hs2_x21
  obtain ⟨s14, hm_ij, hpc14, hreg14, hmem14, hs14_x12⟩ :=
    step_load_mSlot env (pc0 := 228) (i := i) (j := j) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      hpc8 decode_228 decode_229 decode_230 decode_231 decode_232 decode_233
      (by rw [hreg8 .x8 (by decide), hs2_s0]) (by rw [hreg8 .x22 (by decide), hs2_x22]) (by rw [hreg8 .x23 (by decide), hs2_x23])
  have h14 := step_JAL (regions := regions) (s := s14) (target := PC_bi_mul) (by decide) (by decide) hpc14 decode_234 (by decide)
  set s15 := (s14.setReg .x1 (pcAddr 235)).setPC (pcAddr PC_bi_mul)
  have hpre1 := (((h0.trans h1).trans hm_pp).trans hm_ij).trans h14
  have hreg_s2 : RegsEqOutside ClobBareiss s s2 := by
    intro r hr; have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    simp only [s2, s1, getReg_setPC, getReg_setReg_ne _ _ h10']
  have hreg_s1415 : RegsEqOutside ClobBareiss s14 s15 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide)
    simp only [s15, getReg_setPC, getReg_setReg_ne _ _ h1']
  have hreg_s15 : RegsEqOutside ClobBareiss s s15 :=
    ((hreg_s2.trans (hreg8.mono (by decide))).trans (hreg14.mono (by decide))).trans hreg_s1415
  have hmem_s15 : MemEq s s15 := fun a =>
    (show s15.getMem a = s14.getMem a from rfl).trans ((hmem14 a).trans ((hmem8 a).trans (show s2.getMem a = s.getMem a from rfl)))
  have hs15_ra : s15.getReg .x1 = pcAddr 235 := by simp only [s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hs15_x10 : s15.getReg .x10 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg14 .x10 (by decide), hreg8 .x10 (by decide), hs2_x10]
  have hs15_x11 : s15.getReg .x11 = BitVec.ofNat 64 (mSlot sb pv pv) := by
    simp only [s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg14 .x11 (by decide), hs8_x11]
  have hs15_x12 : s15.getReg .x12 = BitVec.ofNat 64 (mSlot sb i j) := by
    simp only [s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs14_x12]; rfl
  obtain ⟨s16, hmul1, hpc16, hreg16, hmem16, ht0_16_u⟩ :=
    bi_mul_spec env (valid_tSlot env (by decide)) (valid_mSlot env (by omega) (by omega))
      (valid_mSlot env (by omega) (by omega))
      (tSlot_disj_mSlot (by decide)) (tSlot_disj_mSlot (by decide)) (by decide)
      rfl hs15_ra hs15_x10 hs15_x11 hs15_x12
  have ht0_16_s : readBigS s16 (tSlot sb 0) =
      bareissInt B pv ⟨pv, by omega⟩ ⟨pv, by omega⟩ * bareissInt B pv ⟨i, hi2⟩ ⟨j, hj2⟩ := by
    have h15a : readBigS s15 (mSlot sb pv pv) = bareissInt B pv ⟨pv, by omega⟩ ⟨pv, by omega⟩ :=
      (readBigS_eq_of_limbs fun _ _ => hmem_s15 _).trans hMpp
    have h15b : readBigS s15 (mSlot sb i j) = bareissInt B pv ⟨i, hi2⟩ ⟨j, hj2⟩ :=
      (readBigS_eq_of_limbs fun _ _ => hmem_s15 _).trans hMij
    have hf : Fits10 (readBigS s15 (mSlot sb pv pv) * readBigS s15 (mSlot sb i j)) := by rw [h15a, h15b]; exact hfit.1
    rw [bi_mul_signed ht0_16_u hf, h15a, h15b]
  -- PC 235..248: T1 := M[i, pv] * M[pv, j]
  have hs16_s0 : s16.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg16 .x8 (by decide), hreg_s15 .x8 (by decide), hs0]
  have hs16_x21 : s16.getReg .x21 = BitVec.ofNat 64 pv := by
    rw [hreg16 .x21 (by decide)]; simp only [s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg14 .x21 (by decide), hreg8 .x21 (by decide), hs2_x21]
  have hs16_x22 : s16.getReg .x22 = BitVec.ofNat 64 i := by
    rw [hreg16 .x22 (by decide)]; simp only [s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg14 .x22 (by decide), hreg8 .x22 (by decide), hs2_x22]
  have hs16_x23 : s16.getReg .x23 = BitVec.ofNat 64 j := by
    rw [hreg16 .x23 (by decide)]; simp only [s15, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg14 .x23 (by decide), hreg8 .x23 (by decide), hs2_x23]
  have h15 := step_ADDI (regions := regions) (s := s16) (by decide) hpc16 decode_235
  set s17 := (s16.setReg .x10 (s16.getReg .x8 + signExtend12 80)).setPC (pcAddr 236)
  have hs17_s0 : s17.getReg .x8 = BitVec.ofNat 64 sb := by simp only [s17, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs16_s0]
  have hs17_x10 : s17.getReg .x10 = BitVec.ofNat 64 (tSlot sb 1) := by
    simp only [s17, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs16_s0]
    unfold tSlot; exact addr_add_imm (base := sb) (off := 80) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)
  have hs17_x21 : s17.getReg .x21 = BitVec.ofNat 64 pv := by simp only [s17, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs16_x21]
  have hs17_x22 : s17.getReg .x22 = BitVec.ofNat 64 i := by simp only [s17, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs16_x22]
  have hs17_x23 : s17.getReg .x23 = BitVec.ofNat 64 j := by simp only [s17, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs16_x23]
  obtain ⟨s23, hm_ip, hpc23, hreg23, hmem23, hs23_x11⟩ :=
    step_load_mSlot env (pc0 := 236) (i := i) (j := pv) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      rfl decode_236 decode_237 decode_238 decode_239 decode_240 decode_241 hs17_s0 hs17_x22 hs17_x21
  obtain ⟨s29, hm_pj, hpc29, hreg29, hmem29, hs29_x12⟩ :=
    step_load_mSlot env (pc0 := 242) (i := pv) (j := j) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      hpc23 decode_242 decode_243 decode_244 decode_245 decode_246 decode_247
      (by rw [hreg23 .x8 (by decide), hs17_s0]) (by rw [hreg23 .x21 (by decide), hs17_x21]) (by rw [hreg23 .x23 (by decide), hs17_x23])
  have h28 := step_JAL (regions := regions) (s := s29) (target := PC_bi_mul) (by decide) (by decide) hpc29 decode_248 (by decide)
  set s30 := (s29.setReg .x1 (pcAddr 249)).setPC (pcAddr PC_bi_mul)
  have hpre2 := ((h15.trans hm_ip).trans hm_pj).trans h28
  have hreg_s1617 : RegsEqOutside ClobBareiss s16 s17 := by
    intro r hr; have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    simp only [s17, getReg_setPC, getReg_setReg_ne _ _ h10']
  have hreg_s2930 : RegsEqOutside ClobBareiss s29 s30 := by
    intro r hr; have h1' : r ≠ .x1 := fun h => hr (by subst h; decide)
    simp only [s30, getReg_setPC, getReg_setReg_ne _ _ h1']
  have hreg_s1630 : RegsEqOutside ClobBareiss s16 s30 :=
    ((hreg_s1617.trans (hreg23.mono (by decide))).trans (hreg29.mono (by decide))).trans hreg_s2930
  have hmem_s1630 : MemEq s16 s30 := fun a =>
    (show s30.getMem a = s29.getMem a from rfl).trans ((hmem29 a).trans ((hmem23 a).trans (show s17.getMem a = s16.getMem a from rfl)))
  have hs30_ra : s30.getReg .x1 = pcAddr 249 := by simp only [s30, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hs30_x10 : s30.getReg .x10 = BitVec.ofNat 64 (tSlot sb 1) := by
    simp only [s30, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg29 .x10 (by decide), hreg23 .x10 (by decide), hs17_x10]
  have hs30_x11 : s30.getReg .x11 = BitVec.ofNat 64 (mSlot sb i pv) := by
    simp only [s30, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg29 .x11 (by decide), hs23_x11]
  have hs30_x12 : s30.getReg .x12 = BitVec.ofNat 64 (mSlot sb pv j) := by
    simp only [s30, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs29_x12]; rfl
  obtain ⟨s31, hmul2, hpc31, hreg31, hmem31, ht1_31_u⟩ :=
    bi_mul_spec env (valid_tSlot env (by decide)) (valid_mSlot env (by omega) (by omega))
      (valid_mSlot env (by omega) (by omega))
      (tSlot_disj_mSlot (by decide)) (tSlot_disj_mSlot (by decide)) (by decide)
      rfl hs30_ra hs30_x10 hs30_x11 hs30_x12
  have ht1_31_s : readBigS s31 (tSlot sb 1) =
      bareissInt B pv ⟨i, hi2⟩ ⟨pv, by omega⟩ * bareissInt B pv ⟨pv, by omega⟩ ⟨j, hj2⟩ := by
    have h30a : readBigS s30 (mSlot sb i pv) = bareissInt B pv ⟨i, hi2⟩ ⟨pv, by omega⟩ := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s1630 _,
          readBigS_frame (by unfold mSlot SCRATCH_BYTES at *; omega) (tSlot_disj_mSlot (by decide)).symm hmem16,
          readBigS_eq_of_limbs fun _ _ => hmem_s15 _, hMip]
    have h30b : readBigS s30 (mSlot sb pv j) = bareissInt B pv ⟨pv, by omega⟩ ⟨j, hj2⟩ := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s1630 _,
          readBigS_frame (by unfold mSlot SCRATCH_BYTES at *; omega) (tSlot_disj_mSlot (by decide)).symm hmem16,
          readBigS_eq_of_limbs fun _ _ => hmem_s15 _, hMpj]
    have hf : Fits10 (readBigS s30 (mSlot sb i pv) * readBigS s30 (mSlot sb pv j)) := by rw [h30a, h30b]; exact hfit.2.1
    rw [bi_mul_signed ht1_31_u hf, h30a, h30b]
  -- PC 249..252: T0 := T0 - T1
  have hs31_s0 : s31.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg31 .x8 (by decide), hreg_s1630 .x8 (by decide), hs16_s0]
  have hs31_x21 : s31.getReg .x21 = BitVec.ofNat 64 pv := by
    rw [hreg31 .x21 (by decide)]; simp only [s30, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg29 .x21 (by decide), hreg23 .x21 (by decide), hs17_x21]
  have hs31_x22 : s31.getReg .x22 = BitVec.ofNat 64 i := by
    rw [hreg31 .x22 (by decide)]; simp only [s30, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg29 .x22 (by decide), hreg23 .x22 (by decide), hs17_x22]
  have hs31_x23 : s31.getReg .x23 = BitVec.ofNat 64 j := by
    rw [hreg31 .x23 (by decide)]; simp only [s30, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg29 .x23 (by decide), hreg23 .x23 (by decide), hs17_x23]
  have h29 := step_ADDI (regions := regions) (s := s31) (by decide) hpc31 decode_249
  set s32 := (s31.setReg .x10 (s31.getReg .x8 + signExtend12 0)).setPC (pcAddr 250)
  have h30 := step_ADDI (regions := regions) (s := s32) (by decide) rfl decode_250
  set s33 := (s32.setReg .x11 (s32.getReg .x10 + signExtend12 0)).setPC (pcAddr 251)
  have h31 := step_ADDI (regions := regions) (s := s33) (by decide) rfl decode_251
  set s34 := (s33.setReg .x12 (s33.getReg .x8 + signExtend12 80)).setPC (pcAddr 252)
  have h32 := step_JAL (regions := regions) (s := s34) (target := PC_bi_sub) (by decide) (by decide) rfl decode_252 (by decide)
  set s35 := (s34.setReg .x1 (pcAddr 253)).setPC (pcAddr PC_bi_sub)
  have hpre3 := ((h29.trans h30).trans h31).trans h32
  have hreg_s3135 : RegsEqOutside ClobBareiss s31 s35 := by
    intro r hr
    have h1' : r ≠ .x1 := fun h => hr (by subst h; decide)
    have h10' : r ≠ .x10 := fun h => hr (by subst h; decide)
    have h11' : r ≠ .x11 := fun h => hr (by subst h; decide)
    have h12' : r ≠ .x12 := fun h => hr (by subst h; decide)
    simp only [s35, s34, s33, s32, getReg_setPC, getReg_setReg_ne _ _ h1',
      getReg_setReg_ne _ _ h12', getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h10']
  have hmem_s3135 : MemEq s31 s35 := fun _ => by simp only [s35, s34, s33, s32, getMem_setPC, getMem_setReg]
  have hs32_x10 : s32.getReg .x10 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s32, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs31_s0]
    unfold tSlot; simp only [mul_zero, Nat.add_zero]; exact addr_add_zero sb (by unfold SCRATCH_BYTES at hsb_lt; omega)
  have hs35_ra : s35.getReg .x1 = pcAddr 253 := by simp only [s35, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hs35_x10 : s35.getReg .x10 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s35, s34, s33, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs32_x10]
  have hs35_x11 : s35.getReg .x11 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s35, s34, s33, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs32_x10]
    exact addr_add_zero (tSlot sb 0) (by unfold tSlot SCRATCH_BYTES at *; omega)
  have hs35_x12 : s35.getReg .x12 = BitVec.ofNat 64 (tSlot sb 1) := by
    simp only [s35, s34, s33, s32, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs31_s0]
    unfold tSlot; exact addr_add_imm (base := sb) (off := 80) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)
  obtain ⟨s36, hsub, hpc36, hreg36, hmem36, ht0_36_u⟩ :=
    bi_sub_spec env (valid_tSlot env (by decide)) (valid_tSlot env (by decide)) (valid_tSlot env (by decide))
      (SlotAliasOrDisj.refl _) (SlotAliasOrDisj.ofDisj (tSlot_disj_tSlot (by decide))) (by decide)
      rfl hs35_ra hs35_x10 hs35_x11 hs35_x12
  have ht0_36_s : readBigS s36 (tSlot sb 0) =
      bareissInt B pv ⟨pv, by omega⟩ ⟨pv, by omega⟩ * bareissInt B pv ⟨i, hi2⟩ ⟨j, hj2⟩ -
      bareissInt B pv ⟨i, hi2⟩ ⟨pv, by omega⟩ * bareissInt B pv ⟨pv, by omega⟩ ⟨j, hj2⟩ := by
    have h35a : readBigS s35 (tSlot sb 0) =
        bareissInt B pv ⟨pv, by omega⟩ ⟨pv, by omega⟩ * bareissInt B pv ⟨i, hi2⟩ ⟨j, hj2⟩ := by
      rw [readBigS_eq_of_limbs fun _ _ => hmem_s3135 _,
          readBigS_frame (by unfold tSlot SCRATCH_BYTES at *; omega) (tSlot_disj_tSlot (by decide)) hmem31,
          readBigS_eq_of_limbs fun _ _ => hmem_s1630 _, ht0_16_s]
    have h35b : readBigS s35 (tSlot sb 1) =
        bareissInt B pv ⟨i, hi2⟩ ⟨pv, by omega⟩ * bareissInt B pv ⟨pv, by omega⟩ ⟨j, hj2⟩ :=
      (readBigS_eq_of_limbs fun _ _ => hmem_s3135 _).trans ht1_31_s
    have hf : Fits10 (readBigS s35 (tSlot sb 0) - readBigS s35 (tSlot sb 1)) := by rw [h35a, h35b]; exact hfit.2.2
    rw [bi_sub_signed ht0_36_u hf, h35a, h35b]
  -- PC 253..263: select divisor slot denAddr (T4 if pv = 0 else M[pv-1, pv-1])
  have hs36_s0 : s36.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg36 .x8 (by decide), hreg_s3135 .x8 (by decide), hs31_s0]
  have hs36_x21 : s36.getReg .x21 = BitVec.ofNat 64 pv := by
    rw [hreg36 .x21 (by decide)]; simp only [s35, s34, s33, s32, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs31_x21]
  have hs36_x22 : s36.getReg .x22 = BitVec.ofNat 64 i := by
    rw [hreg36 .x22 (by decide)]; simp only [s35, s34, s33, s32, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs31_x22]
  have hs36_x23 : s36.getReg .x23 = BitVec.ofNat 64 j := by
    rw [hreg36 .x23 (by decide)]; simp only [s35, s34, s33, s32, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs31_x23]
  have hmem_s36_slots : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1] s s36 := by
    have hm1 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1] s s16 :=
      (MemEqOutsideSlots.ofMemEq hmem_s15).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem16)
    have hm2 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1] s16 s31 :=
      (MemEqOutsideSlots.ofMemEq hmem_s1630).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem31)
    have hm3 : MemEqOutsideSlots [tSlot sb 0, tSlot sb 1] s31 s36 :=
      (MemEqOutsideSlots.ofMemEq hmem_s3135).trans (MemEqOutsideSlots.ofSingle (by simp [sb]) hmem36)
    exact (hm1.trans hm2).trans hm3
  set denAddr := if pv = 0 then tSlot sb 4 else mSlot sb (pv - 1) (pv - 1)
  have hden_valid : ValidSlot regions denAddr := by
    dsimp only [denAddr]; split
    · exact valid_tSlot env (by decide)
    · exact valid_mSlot env (by omega) (by omega)
  have hden_disj_mij : SlotDisj (mSlot sb i j) denAddr := by
    dsimp only [denAddr]; split
    · exact (tSlot_disj_mSlot (by decide)).symm
    · exact mSlot_disj_mSlot (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
  have hden_disj_t5 : SlotDisj denAddr (sb + 400) := by
    change SlotDisj denAddr (tSlot sb 5)
    dsimp only [denAddr]; split
    · exact tSlot_disj_tSlot (by decide)
    · exact (tSlot_disj_mSlot (by decide)).symm
  have hden_disj_t6 : SlotDisj denAddr (sb + 480) := by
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
  have hden_val36 : readBigS s36 denAddr = gramDet B pv := by
    rw [readBigS_frame_slots (lt_trans (hden_valid.base_lt env) (by decide)) hden_disj_t01 hmem_s36_slots]
    dsimp only [denAddr]; split
    · rename_i hp0; subst hp0; rw [ht4, gramDet_zero]
    · rename_i hp0; exact hDprev (by omega)
  -- Execute PC 253..263 to set x12 := denAddr
  have hsel : ∃ s37 : State,
      RunsLe regions s36 s37 11 ∧
      s37.pc = pcAddr 263 ∧
      RegsEqOutside [.x5, .x6, .x12] s36 s37 ∧
      MemEq s36 s37 ∧
      s37.getReg .x12 = BitVec.ofNat 64 denAddr := by
    by_cases hp0 : pv = 0
    · have hbeq : s36.getReg .x21 = s36.getReg .x0 := by
        rw [hs36_x21, hp0, getReg_x0]; rfl
      have ha := step_BEQ_taken (regions := regions) (s := s36) (target := 262) (by decide) (by decide) hpc36 decode_253 (by decide) hbeq
      set u1 := s36.setPC (pcAddr 262)
      have hb := step_ADDI (regions := regions) (s := u1) (by decide) rfl decode_262
      set u2 := (u1.setReg .x12 (u1.getReg .x8 + signExtend12 320)).setPC (pcAddr 263)
      refine ⟨u2, (ha.trans hb).weaken (by decide), rfl, ?_,
        fun _ => by simp only [u2, u1, getMem_setPC, getMem_setReg], ?_⟩
      · intro r hr; have h12 : r ≠ .x12 := fun h => hr (by subst h; decide)
        simp only [u2, u1, getReg_setPC, getReg_setReg_ne _ _ h12]
      · simp only [u2, u1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs36_s0, denAddr, hp0, ite_true]
        unfold tSlot; exact addr_add_imm (base := sb) (off := 320) (by unfold SCRATCH_BYTES at hsb_lt; omega) (by decide)
    · have hbne : s36.getReg .x21 ≠ s36.getReg .x0 := by
        rw [hs36_x21, getReg_x0]
        intro hc
        have := congrArg BitVec.toNat hc
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        exact hp0 this
      have ha := step_BEQ_notTaken (regions := regions) (s := s36) (by decide) hpc36 decode_253 hbne
      set u1 := s36.setPC (pcAddr 254)
      have hb := step_ADDI (regions := regions) (s := u1) (by decide) rfl decode_254
      set u2 := (u1.setReg .x6 (u1.getReg .x21 + signExtend12 (-1))).setPC (pcAddr 255)
      have hu2_x6 : u2.getReg .x6 = BitVec.ofNat 64 (pv - 1) := by
        simp only [u2, u1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs36_x21]
        exact bv_sub_one (by omega) (by omega)
      have hu2_s0 : u2.getReg .x8 = BitVec.ofNat 64 sb := by
        simp only [u2, u1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs36_s0]
      obtain ⟨u8, hm_d, hpc_u8, hreg_u8, hmem_u8, hu8_x12⟩ :=
        step_load_mSlot env (pc0 := 255) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
          rfl decode_255 decode_256 decode_257 decode_258 decode_259 decode_260 hu2_s0 hu2_x6 hu2_x6
      have hi' := step_JAL (regions := regions) (s := u8) (target := 263) (by decide) (by decide) hpc_u8 decode_261 (by decide)
      set u9 := (u8.setReg .x0 (pcAddr 262)).setPC (pcAddr 263)
      have hu9_eq : u9 = u8.setPC (pcAddr 263) := rfl
      refine ⟨u9, (((ha.trans hb).trans hm_d).trans hi').weaken (by decide), rfl, ?_,
        fun a => (show u9.getMem a = u8.getMem a from rfl).trans ((hmem_u8 a).trans (show u2.getMem a = s36.getMem a from rfl)), ?_⟩
      · intro r hr
        have h6' : r ≠ .x6 := fun h => hr (by subst h; decide)
        rw [hu9_eq, getReg_setPC, hreg_u8 r (fun h => hr (by simp at h; rcases h with rfl | rfl <;> decide))]
        simp only [u2, u1, getReg_setPC, getReg_setReg_ne _ _ h6']
      · rw [hu9_eq, getReg_setPC, hu8_x12]; simp only [denAddr, hp0, ite_false]; rfl
  obtain ⟨s37, hsel_run, hpc37, hreg37, hmem37, hs37_x12⟩ := hsel
  -- PC 263..270: x10 := mSlot sb i j; x11 := T0; bi_sdiv_exact(x10, x11, x12)
  have hs37_s0 : s37.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg37 .x8 (by decide), hs36_s0]
  have hs37_x21 : s37.getReg .x21 = BitVec.ofNat 64 pv := by rw [hreg37 .x21 (by decide), hs36_x21]
  have hs37_x22 : s37.getReg .x22 = BitVec.ofNat 64 i := by rw [hreg37 .x22 (by decide), hs36_x22]
  have hs37_x23 : s37.getReg .x23 = BitVec.ofNat 64 j := by rw [hreg37 .x23 (by decide), hs36_x23]
  obtain ⟨s43, hm_dst, hpc43, hreg43, hmem43, hs43_x10⟩ :=
    step_load_mSlot env (pc0 := 263) (i := i) (j := j) (by decide) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
      hpc37 decode_263 decode_264 decode_265 decode_266 decode_267 decode_268 hs37_s0 hs37_x22 hs37_x23
  have h39 := step_ADDI (regions := regions) (s := s43) (by decide) hpc43 decode_269
  set s44 := (s43.setReg .x11 (s43.getReg .x8 + signExtend12 0)).setPC (pcAddr 270)
  have h40 := step_JAL (regions := regions) (s := s44) (target := PC_bi_sdiv_exact) (by decide) (by decide) rfl decode_270 (by decide)
  set s45 := (s44.setReg .x4 (pcAddr 271)).setPC (pcAddr PC_bi_sdiv_exact)
  have hpre4 := (hm_dst.trans h39).trans h40
  have hreg_s4345 : RegsEqOutside ClobBareiss s43 s45 := by
    intro r hr
    have h4' : r ≠ .x4 := fun h => hr (by subst h; decide)
    have h11' : r ≠ .x11 := fun h => hr (by subst h; decide)
    simp only [s45, s44, getReg_setPC, getReg_setReg_ne _ _ h4', getReg_setReg_ne _ _ h11']
  have hreg_s3745 : RegsEqOutside ClobBareiss s37 s45 :=
    (hreg43.mono (by decide)).trans hreg_s4345
  have hmem_s3745 : MemEq s37 s45 := fun a =>
    (show s45.getMem a = s43.getMem a from rfl).trans (hmem43 a)
  have hs45_tp : s45.getReg .x4 = pcAddr 271 := by simp only [s45, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
  have hs45_s0 : s45.getReg .x8 = BitVec.ofNat 64 sb := by rw [hreg_s3745 .x8 (by decide), hs37_s0]
  have hs45_x10 : s45.getReg .x10 = BitVec.ofNat 64 (mSlot sb i j) := by
    simp only [s45, s44, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs43_x10]; rfl
  have hs45_x11 : s45.getReg .x11 = BitVec.ofNat 64 (tSlot sb 0) := by
    simp only [s45, s44, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
    rw [hreg43 .x8 (by decide), hs37_s0]
    unfold tSlot; simp only [mul_zero, Nat.add_zero]; exact addr_add_zero sb (by unfold SCRATCH_BYTES at hsb_lt; omega)
  have hs45_x12 : s45.getReg .x12 = BitVec.ofNat 64 denAddr := by
    simp only [s45, s44, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg43 .x12 (by decide), hs37_x12]
  have hnum45 : readBigS s45 (tSlot sb 0) =
      bareissInt B pv ⟨pv, by omega⟩ ⟨pv, by omega⟩ * bareissInt B pv ⟨i, hi2⟩ ⟨j, hj2⟩ -
      bareissInt B pv ⟨i, hi2⟩ ⟨pv, by omega⟩ * bareissInt B pv ⟨pv, by omega⟩ ⟨j, hj2⟩ :=
    (readBigS_eq_of_limbs fun _ _ => (hmem_s3745 _).trans (hmem37 _)).trans ht0_36_s
  have hden45 : readBigS s45 denAddr = gramDet B pv :=
    (readBigS_eq_of_limbs fun _ _ => (hmem_s3745 _).trans (hmem37 _)).trans hden_val36
  have hstep_eq := bareissInt_step B hdet (by omega : pv < k) ⟨i, hi2⟩ ⟨j, hj2⟩
  have hDpos : 0 < readBigS s45 denAddr := by rw [hden45]; exact gramDet_pos B hdet (by omega)
  have hdvd : readBigS s45 denAddr ∣ readBigS s45 (tSlot sb 0) := by
    rw [hden45, hnum45]; exact ⟨bareissInt B (pv + 1) ⟨i, hi2⟩ ⟨j, hj2⟩, hstep_eq.symm⟩
  have hNnegFit : Fits10 (-readBigS s45 (tSlot sb 0)) := by
    rw [hnum45]; exact bareiss_num_neg_fits10 hk8 B hdet hgs hcol hpv ⟨i, hi2⟩ ⟨j, hj2⟩
  obtain ⟨s46, hsdiv, hpc46, hreg46, hmem46, hm46_val⟩ :=
    bi_sdiv_exact_spec env (valid_mSlot env (by omega) (by omega)) (valid_tSlot env (by decide)) hden_valid
      (tSlot_disj_mSlot (by decide)).symm hden_disj_mij
      (tSlot_disj_mSlot (idx := 5) (by decide)).symm (tSlot_disj_mSlot (idx := 6) (by decide)).symm
      (tSlot_disj_tSlot (i1 := 0) (i2 := 5) (by decide)) (tSlot_disj_tSlot (i1 := 0) (i2 := 6) (by decide))
      hden_disj_t5 hden_disj_t6 (by decide) hDpos hNnegFit hdvd rfl hs45_tp hs45_s0 hs45_x10 hs45_x11 hs45_x12
  -- PC 271..272: j := j + 1, JAL x0, -208 (-> 220)
  have h41 := step_ADDI (regions := regions) (s := s46) (by decide) hpc46 decode_271
  set s47 := (s46.setReg .x23 (s46.getReg .x23 + signExtend12 1)).setPC (pcAddr 272)
  have h42 := step_JAL (regions := regions) (s := s47) (target := 220) (by decide) (by decide) rfl decode_272 (by decide)
  set t := (s47.setReg .x0 (pcAddr 273)).setPC (pcAddr 220)
  have hreg_all : RegsEqOutside ClobBareiss s t := by
    have h1' := ((((((hreg_s15.trans (hreg16.mono ClobMul_sub_Bareiss)).trans hreg_s1630).trans
      (hreg31.mono ClobMul_sub_Bareiss)).trans hreg_s3135).trans (hreg36.mono ClobLeaf_sub_Bareiss)).trans
      (hreg37.mono (by decide))).trans hreg_s3745
    have h2' := h1'.trans (hreg46.mono ClobSdiv_sub_Bareiss)
    intro r hr
    have h23 : r ≠ .x23 := fun h => hr (by subst h; decide)
    have hx0 : (s47.setReg .x0 (pcAddr 273)).getReg r = s47.getReg r := rfl
    simp only [t, getReg_setPC, hx0, s47, getReg_setReg_ne _ _ h23]; exact h2' r hr
  have hmem_all : MemEqOutsideSlots [mSlot sb i j, tSlot sb 0, tSlot sb 1, tSlot sb 5, tSlot sb 6] s t := by
    have hm1 : MemEqOutsideSlots [mSlot sb i j, tSlot sb 0, tSlot sb 1, tSlot sb 5, tSlot sb 6] s s45 :=
      (hmem_s36_slots.mono (by
        intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
        rcases hb with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl)))).trans
        (MemEqOutsideSlots.ofMemEq fun a => (hmem_s3745 a).trans (hmem37 a))
    have hm2 : MemEqOutsideSlots [mSlot sb i j, tSlot sb 0, tSlot sb 1, tSlot sb 5, tSlot sb 6] s45 s46 :=
      hmem46.mono (by
        intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
        rcases hb with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by unfold tSlot; rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by unfold tSlot; rfl)))))
    exact (hm1.trans hm2).trans (MemEqOutsideSlots.ofMemEq fun _ => by simp only [t, s47, getMem_setPC, getMem_setReg])
  have hs46_x21 : s46.getReg .x21 = BitVec.ofNat 64 pv := by
    rw [hreg46 .x21 (by decide)]; simp only [s45, s44, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg43 .x21 (by decide), hs37_x21]
  have hs46_x22 : s46.getReg .x22 = BitVec.ofNat 64 i := by
    rw [hreg46 .x22 (by decide)]; simp only [s45, s44, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg43 .x22 (by decide), hs37_x22]
  have hs46_x23 : s46.getReg .x23 = BitVec.ofNat 64 j := by
    rw [hreg46 .x23 (by decide)]; simp only [s45, s44, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    rw [hreg43 .x23 (by decide), hs37_x23]
  have ht_eq : t = s47.setPC (pcAddr 220) := rfl
  have ht_x21 : t.getReg .x21 = BitVec.ofNat 64 pv := by
    simp only [ht_eq, getReg_setPC, s47, getReg_setReg_eq, reduceCtorEq, ite_false, hs46_x21]
  have ht_x22 : t.getReg .x22 = BitVec.ofNat 64 i := by
    simp only [ht_eq, getReg_setPC, s47, getReg_setReg_eq, reduceCtorEq, ite_false, hs46_x22]
  have ht_x23 : t.getReg .x23 = BitVec.ofNat 64 (j + 1) := by
    simp only [ht_eq, getReg_setPC, s47, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs46_x23]
    exact bv_add_one (by omega)
  have hval : readBigS t (mSlot sb i j) = bareissInt B (pv + 1) ⟨i, hi2⟩ ⟨j, hj2⟩ := by
    have ht_eq : readBigS t (mSlot sb i j) = readBigS s46 (mSlot sb i j) :=
      readBigS_eq_of_limbs fun _ _ => by simp only [t, s47, slotLimb, getMem_setPC, getMem_setReg]
    rw [ht_eq, hm46_val, hnum45, hden45, ← hstep_eq, Int.mul_ediv_cancel_left _ (ne_of_gt (gramDet_pos B hdet (by omega)))]
  have hruns := (((((((((hpre1.trans hmul1).trans hpre2).trans hmul2).trans hpre3).trans hsub).trans
    hsel_run).trans hpre4).trans hsdiv).trans h41).trans h42
  exact ⟨t, hruns.weaken (by decide), rfl, hreg_all, hmem_all, ht_x21, ht_x22, ht_x23, hval⟩

/-- Full `cb_j_loop` for fixed `(pv, i)`: updates `M[i, j]` from `bareissInt B pv` to `bareissInt B (pv + 1)`
    for all `j ∈ [k - rem, k)`. -/
private lemma cb_j_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hcol : ∀ l : Fin k, normSq (col B l) < (2 : ℝ) ^ 41)
    {pv i : Nat} (hpv : pv + 1 < k) (hi1 : pv < i) (hi2 : i < k) :
    ∀ (rem : Nat), pv + 1 + rem ≤ k → ∀ (s : State),
      s.pc = pcAddr 220 →
      s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x21 = BitVec.ofNat 64 pv →
      s.getReg .x22 = BitVec.ofNat 64 i →
      s.getReg .x23 = BitVec.ofNat 64 (k - rem) →
      readBigS s (tSlot regions.scratch.1 4) = 1 →
      readBigS s (mSlot regions.scratch.1 pv pv) = bareissInt B pv ⟨pv, by omega⟩ ⟨pv, by omega⟩ →
      readBigS s (mSlot regions.scratch.1 i pv) = bareissInt B pv ⟨i, hi2⟩ ⟨pv, by omega⟩ →
      (∀ j', k - rem ≤ j' → (hj' : j' < k) →
        readBigS s (mSlot regions.scratch.1 pv j') = bareissInt B pv ⟨pv, by omega⟩ ⟨j', hj'⟩ ∧
        readBigS s (mSlot regions.scratch.1 i j') = bareissInt B pv ⟨i, hi2⟩ ⟨j', hj'⟩) →
      (pv > 0 → readBigS s (mSlot regions.scratch.1 (pv - 1) (pv - 1)) = gramDet B pv) →
      ∃ t : State,
        RunsLe regions s t (258500 * rem + 1) ∧
        t.pc = pcAddr 273 ∧
        RegsEqOutside ClobBareiss s t ∧
        MemEqOutsideBareiss regions.scratch.1 s t ∧
        t.getReg .x21 = BitVec.ofNat 64 pv ∧
        t.getReg .x22 = BitVec.ofNat 64 i ∧
        (∀ i' j', i' < k → j' < k → (i' ≠ i ∨ j' < k - rem) →
          readBigS t (mSlot regions.scratch.1 i' j') = readBigS s (mSlot regions.scratch.1 i' j')) ∧
        (∀ j', k - rem ≤ j' → (hj' : j' < k) →
          readBigS t (mSlot regions.scratch.1 i j') = bareissInt B (pv + 1) ⟨i, hi2⟩ ⟨j', hj'⟩) := by
  intro rem
  induction rem with
  | zero =>
    intro _ s hpc _ hs1 hs5 hs6 hs7 _ _ _ _ _
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 273) (by decide) (by decide) hpc decode_220 (by decide)
      (by rw [hs7, hs1]; simp only [Nat.sub_zero]; exact bge_ge_true (by omega) (by omega) le_rfl)
    exact ⟨s.setPC (pcAddr 273), h0.weaken (by omega), rfl,
      (RegsEqOutside.refl _ _).setPC_right, (MemEqOutsideBareiss.refl _ _).setPC_right,
      by simp only [getReg_setPC, hs5], by simp only [getReg_setPC, hs6],
      fun _ _ _ _ _ => rfl, fun _ h1 h2 => by omega⟩
  | succ rem' ih =>
    intro hrem s hpc hs0 hs1 hs5 hs6 hs7 ht4 hMpp hMip hrow hDprev
    set sb := regions.scratch.1
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have hsb_lt := env.scratch_end_lt
    set j := k - (rem' + 1)
    have hj1 : pv < j := by omega
    have hj2 : j < k := by omega
    obtain ⟨hMpj, hMij⟩ := hrow j le_rfl hj2
    obtain ⟨s1, hstep, hpc1, hreg1, hmem1, hx21_1, hx22_1, hx23_1, hval1⟩ :=
      cb_j_step env hdet hgs hcol hpv hi1 hi2 hj1 hj2 hpc hs0 hs1 hs5 hs6 hs7 ht4 hMpp hMij hMip hMpj hDprev
    have hmb1 : MemEqOutsideBareiss sb s s1 :=
      MemEqOutsideBareiss.ofSlots (by
        intro b hb; simp at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr ⟨by unfold mSlot; omega, by unfold mSlot SCRATCH_BYTES; omega⟩
        · exact Or.inl ⟨by unfold tSlot; omega, by unfold tSlot; omega⟩
        · exact Or.inl ⟨by unfold tSlot; omega, by unfold tSlot; omega⟩
        · exact Or.inr ⟨by unfold tSlot; omega, by unfold tSlot SCRATCH_BYTES; omega⟩
        · exact Or.inr ⟨by unfold tSlot; omega, by unfold tSlot SCRATCH_BYTES; omega⟩) hmem1
    have hframe_m : ∀ i' j', i' < k → j' < k → (i' ≠ i ∨ j' ≠ j) →
        readBigS s1 (mSlot sb i' j') = readBigS s (mSlot sb i' j') := by
      intro i' j' hi' hj' hne
      exact readBigS_frame_slots (by unfold mSlot SCRATCH_BYTES at *; omega)
        (by intro b hb; simp at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
            · exact mSlot_disj_mSlot (by omega) (by omega) (by omega) (by omega) hne
            · exact (tSlot_disj_mSlot (by decide)).symm
            · exact (tSlot_disj_mSlot (by decide)).symm
            · exact (tSlot_disj_mSlot (by decide)).symm
            · exact (tSlot_disj_mSlot (by decide)).symm) hmem1
    have hx23_1' : s1.getReg .x23 = BitVec.ofNat 64 (k - rem') := by
      rw [hx23_1]; exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨t, hrest, hpc_t, hreg_t, hmb_t, hx21_t, hx22_t, hpres_t, hfill_t⟩ :=
      ih (by omega) s1 hpc1 (by rw [hreg1 .x8 (by decide), hs0]) (by rw [hreg1 .x9 (by decide), hs1])
        hx21_1 hx22_1 hx23_1'
        (by rw [t4_preserved_of_memEqOutsideBareiss env hmb1, ht4])
        (by rw [hframe_m pv pv (by omega) (by omega) (Or.inl (by omega)), hMpp])
        (by rw [hframe_m i pv hi2 (by omega) (Or.inr (by omega)), hMip])
        (fun j' hj'1 hj'2 => ⟨by rw [hframe_m pv j' (by omega) hj'2 (Or.inl (by omega))]; exact (hrow j' (by omega) hj'2).1,
                              by rw [hframe_m i j' hi2 hj'2 (Or.inr (by omega))]; exact (hrow j' (by omega) hj'2).2⟩)
        (fun hpos => by rw [hframe_m (pv - 1) (pv - 1) (by omega) (by omega) (Or.inl (by omega))]; exact hDprev hpos)
    refine ⟨t, (hstep.trans hrest).weaken (by omega), hpc_t, hreg1.trans hreg_t, hmb1.trans hmb_t,
      hx21_t, hx22_t, ?_, ?_⟩
    · intro i' j' hi' hj' hcond
      have hne : i' ≠ i ∨ j' ≠ j := by rcases hcond with h | h; exact Or.inl h; exact Or.inr (by omega)
      have hcond' : i' ≠ i ∨ j' < k - rem' := by rcases hcond with h | h; exact Or.inl h; exact Or.inr (by omega)
      rw [hpres_t i' j' hi' hj' hcond', hframe_m i' j' hi' hj' hne]
    · intro j' hj'1 hj'2
      by_cases heq : j' = j
      · subst heq
        rw [hpres_t i j hi2 hj2 (Or.inr (by omega)), hval1]
      · exact hfill_t j' (by omega) hj'2

/-- Full `cb_i_loop` for fixed pivot `pv`: updates `M[i, j]` for all `i ∈ [k - rem, k)` and `j ∈ [pv + 1, k)`. -/
private lemma cb_i_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hcol : ∀ l : Fin k, normSq (col B l) < (2 : ℝ) ^ 41)
    {pv : Nat} (hpv : pv + 1 < k) :
    ∀ (rem : Nat), pv + 1 + rem ≤ k → ∀ (s : State),
      s.pc = pcAddr 218 →
      s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x21 = BitVec.ofNat 64 pv →
      s.getReg .x22 = BitVec.ofNat 64 (k - rem) →
      readBigS s (tSlot regions.scratch.1 4) = 1 →
      (∀ i' j', pv ≤ i' → (hi' : i' < k) → pv ≤ j' → (hj' : j' < k) →
        (i' = pv ∨ i' ≥ k - rem ∨ j' = pv) →
        readBigS s (mSlot regions.scratch.1 i' j') = bareissInt B pv ⟨i', hi'⟩ ⟨j', hj'⟩) →
      (pv > 0 → readBigS s (mSlot regions.scratch.1 (pv - 1) (pv - 1)) = gramDet B pv) →
      ∃ t : State,
        RunsLe regions s t ((258500 * (k - 1 - pv) + 10) * rem + 1) ∧
        t.pc = pcAddr 275 ∧
        RegsEqOutside ClobBareiss s t ∧
        MemEqOutsideBareiss regions.scratch.1 s t ∧
        t.getReg .x21 = BitVec.ofNat 64 pv ∧
        (∀ i' j', i' < k → j' < k → (i' < k - rem ∨ j' ≤ pv) →
          readBigS t (mSlot regions.scratch.1 i' j') = readBigS s (mSlot regions.scratch.1 i' j')) ∧
        (∀ i' j', k - rem ≤ i' → (hi' : i' < k) → pv < j' → (hj' : j' < k) →
          readBigS t (mSlot regions.scratch.1 i' j') = bareissInt B (pv + 1) ⟨i', hi'⟩ ⟨j', hj'⟩) := by
  intro rem
  induction rem with
  | zero =>
    intro _ s hpc _ hs1 hs5 hs6 _ _ _
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 275) (by decide) (by decide) hpc decode_218 (by decide)
      (by rw [hs6, hs1]; simp only [Nat.sub_zero]; exact bge_ge_true (by omega) (by omega) le_rfl)
    exact ⟨s.setPC (pcAddr 275), h0.weaken (by omega), rfl,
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
    have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_218
      (by rw [hs6, hs1]; exact bge_lt_false (by omega) (by omega) hi2)
    set s1 := s.setPC (pcAddr 219)
    have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_219
    set s2 := (s1.setReg .x23 (s1.getReg .x21 + signExtend12 1)).setPC (pcAddr 220)
    have hreg_s2 : RegsEqOutside ClobBareiss s s2 := by
      intro r hr; have h23 : r ≠ .x23 := fun h => hr (by subst h; decide)
      simp only [s2, s1, getReg_setPC, getReg_setReg_ne _ _ h23]
    have hmb_s2 : MemEqOutsideBareiss sb s s2 :=
      MemEqOutsideBareiss.ofMemEq fun _ => by simp only [s2, s1, getMem_setPC, getMem_setReg]
    have hs2_x23 : s2.getReg .x23 = BitVec.ofNat 64 (k - (k - 1 - pv)) := by
      simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs5]
      rw [bv_add_one (by omega)]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hread2 : ∀ a, readBigS s2 a = readBigS s a := fun a =>
      readBigS_eq_of_limbs fun _ _ => by simp only [s2, s1, slotLimb, getMem_setPC, getMem_setReg]
    obtain ⟨s3, hjloop, hpc3, hreg3, hmb3, hx21_3, hx22_3, hpres3, hfill3⟩ :=
      cb_j_loop env hdet hgs hcol hpv hi1 hi2 (k - 1 - pv) (by omega) s2 rfl
        (by rw [hreg_s2 .x8 (by decide), hs0]) (by rw [hreg_s2 .x9 (by decide), hs1])
        (by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs5])
        (by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6])
        hs2_x23 (by rw [hread2, ht4])
        (by rw [hread2]; exact hM pv pv le_rfl (by omega) le_rfl (by omega) (Or.inl rfl))
        (by rw [hread2]; exact hM i pv (by omega) hi2 le_rfl (by omega) (Or.inr (Or.inr rfl)))
        (fun j' hj'1 hj'2 =>
          ⟨by rw [hread2]; exact hM pv j' le_rfl (by omega) (by omega) hj'2 (Or.inl rfl),
           by rw [hread2]; exact hM i j' (by omega) hi2 (by omega) hj'2 (Or.inr (Or.inl le_rfl))⟩)
        (fun hpos => by rw [hread2]; exact hDprev hpos)
    -- PC 273..274: i := i + 1, JAL x0, -224 (-> 218)
    have h2 := step_ADDI (regions := regions) (s := s3) (by decide) hpc3 decode_273
    set s4 := (s3.setReg .x22 (s3.getReg .x22 + signExtend12 1)).setPC (pcAddr 274)
    have h3 := step_JAL (regions := regions) (s := s4) (target := 218) (by decide) (by decide) rfl decode_274 (by decide)
    set s5 := (s4.setReg .x0 (pcAddr 275)).setPC (pcAddr 218)
    have hreg_s35 : RegsEqOutside ClobBareiss s3 s5 := by
      intro r hr; have h22 : r ≠ .x22 := fun h => hr (by subst h; decide)
      have hx0 : (s4.setReg .x0 (pcAddr 275)).getReg r = s4.getReg r := rfl
      simp only [s5, getReg_setPC, hx0, s4, getReg_setReg_ne _ _ h22]
    have hmb_s35 : MemEqOutsideBareiss sb s3 s5 :=
      MemEqOutsideBareiss.ofMemEq fun _ => by simp only [s5, s4, getMem_setPC, getMem_setReg]
    have hreg_pre := (hreg_s2.trans hreg3).trans hreg_s35
    have hmb_pre := (hmb_s2.trans hmb3).trans hmb_s35
    have hread53 : ∀ a, readBigS s5 a = readBigS s3 a := fun a =>
      readBigS_eq_of_limbs fun _ _ => by simp only [s5, s4, slotLimb, getMem_setPC, getMem_setReg]
    have hs5_x21 : s5.getReg .x21 = BitVec.ofNat 64 pv := by
      have hx0 : (s4.setReg .x0 (pcAddr 275)).getReg .x21 = s4.getReg .x21 := rfl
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
          have hcond3 : i' ≠ i ∨ j' < k - (k - 1 - pv) := by
            rcases hcond with rfl | hge | rfl
            · exact Or.inl (by omega)
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)
          rw [hpres3 i' j' hi'2 hj'2 hcond3, hread2]
          exact hM i' j' hi'1 hi'2 hj'1 hj'2 (by rcases hcond with h | h | h; exact Or.inl h; exact Or.inr (Or.inl (by omega)); exact Or.inr (Or.inr h)))
        (fun hpos => by
          rw [hread53, hpres3 (pv - 1) (pv - 1) (by omega) (by omega) (Or.inl (by omega)), hread2]
          exact hDprev hpos)
    have hruns := ((((h0.trans h1).trans hjloop).trans h2).trans h3).trans hrest
    refine ⟨t, hruns.weaken (by
      have hmul : (258500 * (k - 1 - pv) + 10) * (rem' + 1) =
          (258500 * (k - 1 - pv) + 10) * rem' + (258500 * (k - 1 - pv) + 10) := by ring
      omega), hpc_t, hreg_pre.trans hreg_t, hmb_pre.trans hmb_t, hx21_t, ?_, ?_⟩
    · intro i' j' hi' hj' hcond
      have hcond_t : i' < k - rem' ∨ j' ≤ pv := by rcases hcond with h | h; exact Or.inl (by omega); exact Or.inr h
      have hcond_3 : i' ≠ i ∨ j' < k - (k - 1 - pv) := by rcases hcond with h | h; exact Or.inl (by omega); exact Or.inr (by omega)
      rw [hpres_t i' j' hi' hj' hcond_t, hread53, hpres3 i' j' hi' hj' hcond_3, hread2]
    · intro i' j' hi'1 hi'2 hj'1 hj'2
      by_cases heq : i' = i
      · subst heq
        rw [hpres_t i j' hi2 hj'2 (Or.inl (by omega)), hread53]
        exact hfill3 j' (by omega) hj'2
      · exact hfill_t i' j' (by omega) hi'2 hj'1 hj'2

/-- Full `cb_p_loop` (PC 215..277): eliminates pivots `pv = k - 1 - rem` through `k - 2`. -/
private lemma cb_p_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hcol : ∀ l : Fin k, normSq (col B l) < (2 : ℝ) ^ 41) :
    ∀ (rem : Nat), rem + 1 ≤ k → ∀ (s : State),
      s.pc = pcAddr 215 →
      s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x21 = BitVec.ofNat 64 (k - 1 - rem) →
      readBigS s (tSlot regions.scratch.1 4) = 1 →
      (∀ i' j', k - 1 - rem ≤ i' → (hi' : i' < k) → k - 1 - rem ≤ j' → (hj' : j' < k) →
        readBigS s (mSlot regions.scratch.1 i' j') = bareissInt B (k - 1 - rem) ⟨i', hi'⟩ ⟨j', hj'⟩) →
      (∀ i' j', (hi' : i' < k) → (hj' : j' < k) → (i' < k - 1 - rem ∨ j' < k - 1 - rem) →
        j' ≤ i' → readBigS s (mSlot regions.scratch.1 i' j') = bareissFinal B ⟨i', hi'⟩ ⟨j', hj'⟩) →
      ∃ t : State,
        RunsLe regions s t (258510 * sumSq rem + 10 * rem + 2) ∧
        t.pc = pcAddr 277 ∧
        RegsEqOutside ClobBareiss s t ∧
        MemEqOutsideBareiss regions.scratch.1 s t ∧
        (∀ i' j' : Fin k, j'.val ≤ i'.val →
          readBigS t (mSlot regions.scratch.1 i'.val j'.val) = bareissFinal B i' j') := by
  intro rem
  induction rem with
  | zero =>
    intro hrem s hpc _ hs1 hs5 _ hcur hfin
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_215
    set s1 := (s.setReg .x5 (s.getReg .x21 + signExtend12 1)).setPC (pcAddr 216)
    have hs1_x5 : s1.getReg .x5 = BitVec.ofNat 64 k := by
      simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs5, Nat.sub_zero]
      rw [bv_add_one (by omega)]; exact congrArg (BitVec.ofNat 64) (by omega)
    have h1 := step_BGE_taken (regions := regions) (s := s1) (target := 277) (by decide) (by decide) rfl decode_216 (by decide)
      (by rw [hs1_x5]; simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs1]
          exact bge_ge_true (by omega) (by omega) le_rfl)
    set t := s1.setPC (pcAddr 277)
    refine ⟨t, (h0.trans h1).weaken (by omega), rfl, ?_,
      MemEqOutsideBareiss.ofMemEq fun _ => by simp only [t, s1, getMem_setPC, getMem_setReg], ?_⟩
    · intro r hr; have h5 : r ≠ .x5 := fun h => hr (by subst h; decide)
      simp only [t, s1, getReg_setPC, getReg_setReg_ne _ _ h5]
    · intro i' j' hji
      have heq : readBigS t (mSlot regions.scratch.1 i'.val j'.val) = readBigS s (mSlot regions.scratch.1 i'.val j'.val) :=
        readBigS_eq_of_limbs fun _ _ => by simp only [t, s1, slotLimb, getMem_setPC, getMem_setReg]
      rw [heq]
      by_cases hlt : i'.val < k - 1 ∨ j'.val < k - 1
      · exact hfin i'.val j'.val i'.isLt j'.isLt (by simpa using hlt) hji
      · have hi_eq : i'.val = k - 1 := by omega
        have hj_eq : j'.val = k - 1 := by omega
        have h1' := hcur i'.val j'.val (by omega) i'.isLt (by omega) j'.isLt
        rw [h1', bareissFinal_lower B hji, show k - 1 - 0 = j'.val by omega]
  | succ rem' ih =>
    intro hrem s hpc hs0 hs1 hs5 ht4 hcur hfin
    set sb := regions.scratch.1
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    set pv := k - 1 - (rem' + 1)
    have hpv : pv + 1 < k := by omega
    have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_215
    set s1 := (s.setReg .x5 (s.getReg .x21 + signExtend12 1)).setPC (pcAddr 216)
    have hs1_x5 : s1.getReg .x5 = BitVec.ofNat 64 (pv + 1) := by
      simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs5]
      exact bv_add_one (by omega)
    have h1 := step_BGE_notTaken (regions := regions) (s := s1) (by decide) rfl decode_216
      (by rw [hs1_x5]; simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs1]
          exact bge_lt_false (by omega) (by omega) hpv)
    set s2 := s1.setPC (pcAddr 217)
    have h2 := step_ADDI (regions := regions) (s := s2) (by decide) rfl decode_217
    set s3 := (s2.setReg .x22 (s2.getReg .x21 + signExtend12 1)).setPC (pcAddr 218)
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
          rw [hread3, hfin (pv - 1) (pv - 1) (by omega) (by omega) (Or.inl (by omega)) le_rfl,
              bareissFinal_diag B ⟨pv - 1, by omega⟩]
          exact congrArg (gramDet B) (by dsimp; omega))
    -- PC 275..276: pv := pv + 1, JAL x0, -244 (-> 215)
    have h3 := step_ADDI (regions := regions) (s := s4) (by decide) hpc4 decode_275
    set s5 := (s4.setReg .x21 (s4.getReg .x21 + signExtend12 1)).setPC (pcAddr 276)
    have h4 := step_JAL (regions := regions) (s := s5) (target := 215) (by decide) (by decide) rfl decode_276 (by decide)
    set s6 := (s5.setReg .x0 (pcAddr 277)).setPC (pcAddr 215)
    have hreg_s46 : RegsEqOutside ClobBareiss s4 s6 := by
      intro r hr; have h21 : r ≠ .x21 := fun h => hr (by subst h; decide)
      have hx0 : (s5.setReg .x0 (pcAddr 277)).getReg r = s5.getReg r := rfl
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
        (fun i' j' hi' hj' hlt hji => by
          rw [hread64]
          by_cases hprev : i' < pv ∨ j' < pv
          · rw [hpres4 i' j' hi' hj' (by rcases hprev with h | h; exact Or.inl (by omega); exact Or.inr (by omega)), hread3]
            exact hfin i' j' hi' hj' hprev hji
          · have hj_eq : j' = pv := by omega
            subst hj_eq
            rw [hpres4 i' pv hi' hj' (Or.inr le_rfl), hread3,
                hcur i' pv (by omega) hi' le_rfl hj', bareissFinal_lower B hji])
    have hruns := (((((h0.trans h1).trans h2).trans hiloop).trans h3).trans h4).trans hrest
    have hk_eq : k - 1 - pv = rem' + 1 := by omega
    refine ⟨t, hruns.weaken ?_, hpc_t, hreg_pre.trans hreg_t, hmb_pre.trans hmb_t, hfin_t⟩
    rw [hk_eq]
    have hsq : sumSq (rem' + 1) = (rem' + 1) * (rem' + 1) + sumSq rem' := rfl
    have hmul : (258500 * (rem' + 1) + 10) * (rem' + 1) ≤ 258510 * ((rem' + 1) * (rem' + 1)) := by
      have : 1 ≤ rem' + 1 := by omega
      nlinarith
    omega

/-! ## Master `compute_bareiss` Specification (PC 183..277) -/

/-- Full specification of `compute_bareiss` (`PC = 183`, returns via `x27 = s11`):
    computes exact final Bareiss minors `M[i, j] = bareissFinal B i j` for all `j ≤ i < k`
    in `≤ 36_500_000` cycles, preserving `B`, `output`, `T2..T4`, and `s0..s4, s11`. -/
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
      RunsLe regions s t 36500000 ∧
      t.pc = pcAddr retIdx ∧
      RegsEqOutside ClobBareiss s t ∧
      MemEqOutsideBareiss regions.scratch.1 s t ∧
      (∀ i j : Fin k, j.val ≤ i.val →
        readBigS t (mSlot regions.scratch.1 i.val j.val) = bareissFinal B i j) := by
  have hk0 := env.hk0
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  -- PC 183: ADDI x21, x0, 0
  have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_183
  set s1 := (s.setReg .x21 (s.getReg .x0 + signExtend12 0)).setPC (pcAddr 184)
  have hreg_s1 : RegsEqOutside ClobBareiss s s1 := by
    intro r hr; have h21 : r ≠ .x21 := fun h => hr (by subst h; decide)
    simp only [s1, getReg_setPC, getReg_setReg_ne _ _ h21]
  have hmb_s1 : MemEqOutsideBareiss regions.scratch.1 s s1 :=
    MemEqOutsideBareiss.ofMemEq fun _ => by simp only [s1, getMem_setPC, getMem_setReg]
  -- Phase 1: Gram matrix (PC 184..214)
  obtain ⟨s2, hgram, hpc2, hreg2, hmb2, _, hfill2⟩ :=
    cb_gram_phase env hcol k le_rfl s1 (holdsBasis_of_memEqOutsideBareiss env hB hmb_s1) rfl
      (by rw [hreg_s1 .x8 (by decide), hs0]) (by rw [hreg_s1 .x9 (by decide), hs1])
      (by rw [hreg_s1 .x18 (by decide), hs2])
      (by simp only [Nat.sub_self, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
  -- PC 214: ADDI x21, x0, 0
  have h1 := step_ADDI (regions := regions) (s := s2) (by decide) hpc2 decode_214
  set s3 := (s2.setReg .x21 (s2.getReg .x0 + signExtend12 0)).setPC (pcAddr 215)
  have hreg_s23 : RegsEqOutside ClobBareiss s2 s3 := by
    intro r hr; have h21 : r ≠ .x21 := fun h => hr (by subst h; decide)
    simp only [s3, getReg_setPC, getReg_setReg_ne _ _ h21]
  have hmb_s23 : MemEqOutsideBareiss regions.scratch.1 s2 s3 :=
    MemEqOutsideBareiss.ofMemEq fun _ => by simp only [s3, getMem_setPC, getMem_setReg]
  have hreg_s3 := (hreg_s1.trans hreg2).trans hreg_s23
  have hmb_s3 := (hmb_s1.trans hmb2).trans hmb_s23
  have hread32 : ∀ a, readBigS s3 a = readBigS s2 a := fun a =>
    readBigS_eq_of_limbs fun _ _ => by simp only [s3, slotLimb, getMem_setPC, getMem_setReg]
  -- Phase 2: Bareiss elimination (PC 215..277)
  obtain ⟨s4, hbar, hpc4, hreg4, hmb4, hfin4⟩ :=
    cb_p_loop env hdet hgs hcol (k - 1) (by omega) s3 rfl
      (by rw [hreg_s3 .x8 (by decide), hs0]) (by rw [hreg_s3 .x9 (by decide), hs1])
      (by simp only [show k - 1 - (k - 1) = 0 by omega, s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
      (by rw [t4_preserved_of_memEqOutsideBareiss env hmb_s3, ht4])
      (fun i' j' _ hi' _ hj' => by
        rw [hread32, show k - 1 - (k - 1) = 0 by omega]; exact hfill2 i' j' (by omega) hi' hj')
      (fun _ _ _ _ hlt _ => by omega)
  have hreg_all := hreg_s3.trans hreg4
  have hmb_all := hmb_s3.trans hmb4
  -- PC 277: JALR x0, x27, 0
  have hret_step := step_JALR_ret (regions := regions) (s := s4) (by decide) hret hpc4 decode_277
    (by rw [hreg_all .x27 (by decide), hs11])
  set t := s4.setPC (pcAddr retIdx)
  have hsq : sumSq (k - 1) ≤ 140 := sumSq_le_140 (by omega)
  have hruns := (((h0.trans hgram).trans h1).trans hbar).trans hret_step
  refine ⟨t, hruns.weaken (by omega), rfl, hreg_all.setPC_right, hmb_all.setPC_right, ?_⟩
  intro i j hji
  rw [show readBigS t (mSlot regions.scratch.1 i.val j.val) = readBigS s4 (mSlot regions.scratch.1 i.val j.val) from rfl]
  exact hfin4 i j hji

end HermiteSVP.LLL.Bareiss
