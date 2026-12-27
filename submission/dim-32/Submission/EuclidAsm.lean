import Submission.CommonDefs
import Submission.EuclidInsert
import Submission.EuclidBridge
import Submission.EuclidBounds
import Submission.EuclidGS
import Submission.Fetch2
import Submission.Labels

/-!
# RV64IM Verification of Primal & Dual Integer Euclid Insertion (`dim-33`)

Verifies the two 92-instruction pure-64-bit integer Euclid insertion routines:
1. `run_primal_euclid_insert` (PCs `1813..1904`, `lbl_primal_euclid_insert`..`lbl_peu_done`):
   reads `best_x[a..c-1]` low64 from `eBase` bank 1, sweeps `j = c - 1` down to `a + 1`
   with unimodular row operations `(R1 += q * R2, swap)` maintaining
   `u * B[j-1] + w * B[j]`, returning `UnimodularOnWindow (of B0)ᵀ (of B')ᵀ a c` and
   `g * B'[a] = ∑_{t ∈ [a, c)} x[t] * B0[t]` (`g ≠ 0`).
2. `run_dual_euclid_insert` (PCs `2627..2718`, `lbl_dual_euclid_insert`..`lbl_deu_done`):
   reads `best_y[a..c-1]` low64 from `eBase` bank 1, sweeps `j = a` up to `c - 2`
   with contragredient unimodular row operations `(R1 -= q * R2, swap)` maintaining
   `Uᵀ * y`, returning `UnimodularOnWindow (of B0)ᵀ (of B')ᵀ a c` and
   `Uᵀ *ᵥ y = g • Pi.single ⟨c - 1, _⟩ 1` (`g ≠ 0`).
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace HermiteSVP.EuclidAsm

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.Gen HermiteSVP.Compose HermiteSVP.EuclidInsert HermiteSVP.EuclidBridge

/-! ## 1. Pure Matrix, PC, and `DIV` Helpers -/

section Helpers

variable {k : ℕ}

/-- Permutation matrix swapping indices `r` and `s`. -/
def swapMat (r s : Fin k) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => if i = Equiv.swap r s j then 1 else 0

theorem swapMat_transpose (r s : Fin k) : (swapMat r s)ᵀ = swapMat r s := by
  ext i j
  simp only [swapMat, Matrix.transpose_apply, Matrix.of_apply]
  have : j = Equiv.swap r s i ↔ i = Equiv.swap r s j := by
    constructor <;> intro h <;> rw [h] <;> simp
  simp [this]

theorem swapMat_det_abs_one {r s : Fin k} (hrs : r ≠ s) : |(swapMat r s).det| = 1 := by
  have heq : swapMat r s = (1 : Matrix (Fin k) (Fin k) ℤ).submatrix id (Equiv.swap r s) := by
    ext i j
    simp [swapMat, Matrix.one_apply]
  rw [heq, Matrix.det_permute', Matrix.det_one, mul_one, Equiv.Perm.sign_swap hrs]
  norm_num

theorem isWU_swapMat {a c : ℕ} {r s : Fin k} (hrs : r ≠ s)
    (hr : a ≤ r.val ∧ r.val < c) (hs : a ≤ s.val ∧ s.val < c) :
    IsWindowUnimodular k a c (swapMat r s) where
  id_outside j hj i := by
    have hjr : j ≠ r := fun h => hj (by rw [h]; exact hr)
    have hjs : j ≠ s := fun h => hj (by rw [h]; exact hs)
    simp [swapMat, Equiv.swap_apply_of_ne_of_ne hjr hjs]
  zero_below j haj hjc i hci := by
    have hsw_lt : (Equiv.swap r s j).val < c := by
      by_cases h1 : j = r
      · rw [h1, Equiv.swap_apply_left]; exact hs.2
      · by_cases h2 : j = s
        · rw [h2, Equiv.swap_apply_right]; exact hr.2
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hjc
    have hne : i ≠ Equiv.swap r s j := fun h => by rw [h] at hci; omega
    simp [swapMat, hne]
  det_abs_one := swapMat_det_abs_one hrs

theorem rowTr_swapMat (B : Fin k → Fin k → ℤ) (r s : Fin k) :
    rowTr B (swapMat r s) = rowSwap B r s := by
  funext i col
  simp only [rowTr, swapMat, Matrix.of_apply, rowSwap, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem rowTr_transvection (B : Fin k → Fin k → ℤ) {r s : Fin k} (_hrs : r ≠ s) (q : ℤ) :
    rowTr B (Matrix.transvection s r q) = fun i col =>
      if i = r then B r col + q * B s col else B i col := by
  funext i col
  unfold rowTr
  have hterm : ∀ t : Fin k, Matrix.transvection s r q t i * B t col =
      (if t = i then B t col else 0) + (if t = s ∧ i = r then q * B s col else 0) := by
    intro t
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    by_cases h1 : t = i <;> by_cases h2 : s = t ∧ r = i
    · rw [if_pos h1, if_pos h2, if_pos h1, if_pos ⟨h2.1.symm, h2.2.symm⟩, h2.1]; ring
    · rw [if_pos h1, if_neg h2, if_pos h1, if_neg (by rintro ⟨ha, hb⟩; exact h2 ⟨ha.symm, hb.symm⟩)]; ring
    · rw [if_neg h1, if_pos h2, if_neg h1, if_pos ⟨h2.1.symm, h2.2.symm⟩, h2.1]; ring
    · rw [if_neg h1, if_neg h2, if_neg h1, if_neg (by rintro ⟨ha, hb⟩; exact h2 ⟨ha.symm, hb.symm⟩)]; ring
  rw [Finset.sum_congr rfl fun t _ => hterm t, Finset.sum_add_distrib]
  by_cases hir : i = r
  · rw [if_pos hir]
    have hA : ∑ t : Fin k, (if t = i then B t col else 0) = B r col := by
      simp [hir]
    have hB : ∑ t : Fin k, (if t = s ∧ i = r then q * B s col else 0) = q * B s col := by
      simp [hir]
    rw [hA, hB]
  · rw [if_neg hir]
    simp [hir]

theorem swapMat_transpose_mulVec (r s : Fin k) (v : Fin k → ℤ) :
    (swapMat r s)ᵀ *ᵥ v = fun i => v (Equiv.swap r s i) := by
  rw [swapMat_transpose]
  funext i
  simp only [Matrix.mulVec, dotProduct, swapMat, Matrix.of_apply]
  calc ∑ j : Fin k, (if i = Equiv.swap r s j then (1 : ℤ) else 0) * v j
      = ∑ j : Fin k, (if j = Equiv.swap r s i then v j else 0) :=
        Finset.sum_congr rfl fun j _ => by
          have : i = Equiv.swap r s j ↔ j = Equiv.swap r s i := by
            constructor <;> intro h <;> rw [h] <;> simp
          simp [this]
    _ = v (Equiv.swap r s i) := by simp

theorem tv_transpose_mulVec_apply (r s : Fin k) (q : ℤ) (v : Fin k → ℤ) (i : Fin k) :
    ((Matrix.transvection s r q)ᵀ *ᵥ v) i = v i + if i = r then q * v s else 0 := by
  rw [tv_transpose, tv_mulVec]

theorem rowTr_mul (B : Fin k → Fin k → ℤ) (U V : Matrix (Fin k) (Fin k) ℤ) :
    rowTr (rowTr B U) V = rowTr B (U * V) := by
  have h : Matrix.of (rowTr (rowTr B U) V) = Matrix.of (rowTr B (U * V)) := by
    rw [ofRowTr, ofRowTr, ofRowTr, Matrix.transpose_mul, Matrix.mul_assoc]
  funext i j
  exact congrArg (fun M => M i j) h

/-- Backward 13-bit signed branch PC helper (`4096 ≤ off < 8192`). -/
theorem pc_branch_bwd {idx off target : Nat} (hlo : 4096 ≤ off) (hhi : off < 8192)
    (hidx : idx < 2 ^ 40 := by omega)
    (ht : 4096 + 4 * idx + off = 4096 + 4 * target + 8192) :
    BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 (BitVec.ofNat 13 off) =
      BitVec.ofNat 64 (4096 + 4 * target) := by
  have hs : (signExtend13 (BitVec.ofNat 13 off)).toNat = 2 ^ 64 - (8192 - off) := by
    unfold signExtend13
    rw [BitVec.toNat_signExtend]
    have hmod : off % 8192 = off := Nat.mod_eq_of_lt hhi
    have hge : 2 ^ 12 ≤ off := by omega
    have hmsb : (BitVec.ofNat 13 off).msb = true := by
      rw [BitVec.msb_eq_decide]; simp [BitVec.toNat_ofNat, hmod]; omega
    simp only [hmsb, ↓reduceIte, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hmod]
    rw [Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hs]
  have hlt1 : 4096 + 4 * idx < 2 ^ 64 := by omega
  have hlt2 : 4096 + 4 * target < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  omega

/-- Signed `BitVec.toInt` of `rv64_div a b` when `b ≠ 0` and no `INT64_MIN / -1` overflow. -/
theorem rv64_div_toInt {a b : BitVec 64} (hb : b.toInt ≠ 0)
    (hnoov : ¬(a.toInt = -(2 ^ 63) ∧ b.toInt = -1)) :
    (rv64_div a b).toInt = a.toInt.tdiv b.toInt := by
  have hbne : (b == 0#64) = false := by
    by_cases h : b = 0#64
    · rw [h] at hb; simp at hb
    · simp [h]
  simp only [rv64_div, hbne, Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.toInt_sdiv]
  have : ¬(a.toInt = -9223372036854775808 ∧ b.toInt = -1) := by simpa using hnoov
  have hdiv_bound : -(2 ^ 63 : ℤ) ≤ a.toInt.tdiv b.toInt ∧ a.toInt.tdiv b.toInt < 2 ^ 63 := by
    have ha : -(2 ^ 63 : ℤ) ≤ a.toInt := by simpa using BitVec.le_toInt a
    have ha' : a.toInt < 2 ^ 63 := by simpa using BitVec.toInt_lt (x := a)
    have hb1 : 1 ≤ b.toInt.natAbs := Int.natAbs_pos.mpr hb
    by_cases hb2 : b.toInt.natAbs = 1
    · rcases Int.natAbs_eq_iff.mp hb2 with h1 | h1
      · rw [h1]; norm_cast; rw [Int.tdiv_one]; exact ⟨ha, ha'⟩
      · rw [show b.toInt = -1 by simpa using h1, Int.tdiv_neg, Int.tdiv_one]
        have hna : a.toInt ≠ -(2 ^ 63) := fun h => hnoov ⟨h, by simpa using h1⟩
        omega
    · have hb_ge2 : 2 ≤ b.toInt.natAbs := by omega
      have hdiv_nat : (a.toInt.tdiv b.toInt).natAbs = a.toInt.natAbs / b.toInt.natAbs :=
        Int.natAbs_tdiv a.toInt b.toInt
      have hdiv_le : (a.toInt.tdiv b.toInt).natAbs ≤ a.toInt.natAbs / 2 := by
        rw [hdiv_nat]
        exact Nat.div_le_div_left hb_ge2 (by decide)
      have ha_abs : a.toInt.natAbs ≤ 2 ^ 63 := by omega
      have hle_half : (a.toInt.tdiv b.toInt).natAbs ≤ 2 ^ 62 := by omega
      omega
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

/-- Compact branch wrapper passing the boilerplate `memAccess`/`CSRS`/`ctrl`/`pseudo`/`cycles` proofs. -/
theorem step_br_simple {regions : MemoryRegions} {s : State} {idx target : Nat} {instr : Instr}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base instr))
    (heq : execInstrBr s instr = s.setPC (BitVec.ofNat 64 (4096 + 4 * target)))
    (hnomem : memAccess s instr = none := by rfl)
    (hnotbad : ¬∃ c r, instr = .CSRS c r := by rintro ⟨_, _, h⟩; cases h)
    (hnotctrl : instr ≠ .ECALL ∧ instr ≠ .EBREAK := by constructor <;> (intro h; cases h))
    (hnotpseudo : (∀ rd imm, instr ≠ .LI rd imm) ∧ (∀ rd rs, instr ≠ .MV rd rs) ∧ instr ≠ .NOP :=
      by exact ⟨by simp, by simp, by simp⟩)
    (hcy : instructionCycles (.base instr) = 1 := by rfl) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * target) ∧
      s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) :=
  step_br_ex hidx hpc hdec hnomem hnotbad hnotctrl hnotpseudo hcy heq

/-- Existential step lemma for `DIV rd rs1 rs2` (`4` cycles, `rd ≠ .x0`). -/
theorem step_div_ex {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg} (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.DIV rd rs1 rs2)))
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 4 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = rv64_div (s.getReg rs1) (s.getReg rs2) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  step_alu_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl hrd

/-- Memory-modification footprint of `primal_euclid_insert` and `dual_euclid_insert`:
only `B` (`[bBase, bBase + 8*k*k)`), `euBuf` (`[euBuf, euBuf + 8*k)`), and
`aepsHdr` slots `sb + 304` (`H_SUB_RA`) and `sb + 328` (`H_LOOP_J`). -/
def EuclidMod (bBase k euBuf sb addr : Nat) : Prop :=
  (bBase ≤ addr ∧ addr < bBase + 8 * k * k) ∨
  (euBuf ≤ addr ∧ addr < euBuf + 8 * k) ∨
  addr = sb + 304 ∨ addr = sb + 328

/-- Memory footprint modified by the inner/outer Euclid loops (excludes `H_SUB_RA`). -/
def EuclidBodyMod (bBase k euBuf sb addr : Nat) : Prop :=
  (bBase ≤ addr ∧ addr < bBase + 8 * k * k) ∨
  (euBuf ≤ addr ∧ addr < euBuf + 8 * k) ∨
  addr = sb + 328

theorem EuclidBodyMod.toEuclidMod {bBase k euBuf sb addr : Nat}
    (h : EuclidBodyMod bBase k euBuf sb addr) : EuclidMod bBase k euBuf sb addr := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))

/-- Helper: memory equality outside `EuclidMod`. -/
def MemAgree (s0 s : State) (bBase k euBuf sb : Nat) : Prop :=
  ∀ addr, addr < 2 ^ 64 → addr % 8 = 0 → ¬EuclidMod bBase k euBuf sb addr → rdW s addr = rdW s0 addr

theorem MemAgree.refl (s0 : State) (bBase k euBuf sb : Nat) :
    MemAgree s0 s0 bBase k euBuf sb := fun _ _ _ _ => rfl

theorem MemAgree.trans {s0 s1 s2 : State} {bBase k euBuf sb : Nat}
    (h1 : MemAgree s0 s1 bBase k euBuf sb) (h2 : MemAgree s1 s2 bBase k euBuf sb) :
    MemAgree s0 s2 bBase k euBuf sb :=
  fun addr hlt ha hn => (h2 addr hlt ha hn).trans (h1 addr hlt ha hn)

theorem readB_eq_of_mem {s1 s2 : State} {bBase k : Nat} (hb8 : bBase % 8 = 0)
    (h : ∀ addr, bBase ≤ addr → addr < bBase + 8 * k * k → addr % 8 = 0 → rdW s2 addr = rdW s1 addr) :
    readB s2 bBase k = readB s1 bBase k := by
  funext i t
  unfold readB
  have hlt : i.val * (8 * k) + 8 * t.val < 8 * k * k := by
    have hi := i.isLt
    have ht := t.isLt
    nlinarith
  have hmod : (bAddr bBase k i.val t.val) % 8 = 0 := by
    unfold bAddr
    rw [show i.val * (8 * k) + 8 * t.val = 8 * (i.val * k + t.val) by ring]
    omega
  exact congrArg BitVec.toInt (h (bAddr bBase k i.val t.val)
    (by unfold bAddr; omega) (by unfold bAddr; omega) hmod)

end Helpers

/-! ## 2. Safe-Bound Arithmetic for `int64` Euclid Steps -/

section EuclidArith

/-- Any pair of integers bounded by `|x| < 2^62` and `|y| < 2^62` avoids `INT64_MIN / -1`
and fits strictly inside signed `int64` (`|x| < 2^63`). -/
theorem tdiv_tmod_safe {u w : ℤ} (hu : u ≠ 0)
    (h_u : |u| < 2 ^ 62) (h_w : |w| < 2 ^ 62) :
    let q := w.tdiv u
    let r := w - q * u
    r = w.tmod u ∧ |r| < |u| ∧ ¬(w = -(2 ^ 63) ∧ u = -1) := by
  intro q r
  have h1 : r = w.tmod u := by
    dsimp only [r, q]
    have := Int.mul_tdiv_add_tmod w u
    linarith
  have h2 : |r| < |u| := by
    rw [h1]
    have hmod_nat : (w.tmod u).natAbs = w.natAbs % u.natAbs := Int.natAbs_tmod w u
    have hlt_nat : w.natAbs % u.natAbs < u.natAbs := Nat.mod_lt _ (Int.natAbs_pos.mpr hu)
    rw [← Int.natCast_natAbs (w.tmod u), ← Int.natCast_natAbs u]
    exact_mod_cast (by omega : (w.tmod u).natAbs < u.natAbs)
  have h3 : ¬(w = -(2 ^ 63) ∧ u = -1) := by
    rintro ⟨hw, _⟩
    rw [hw] at h_w
    norm_num at h_w
  exact ⟨h1, h2, h3⟩

end EuclidArith

/-- Helper: `BitVec.ofNat 64 n` equals `n` as a signed `ℤ` for `n < 2^63`. -/
theorem bv64_ofNat_toInt {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).toInt = (n : ℤ) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), if_pos (by omega)]

/-! ## 3. Generic Loop Helpers (`eu_copy`, `row_swap`, `row_lincomb`) -/

section LoopHelpers

private theorem rdW_mem_eq_of_other {s s' : State} {a : Nat} (h : s'.mem = s.mem) :
    rdW s' a = rdW s a := by
  simp only [rdW, MachineState.getMem, h]

/-- Generic copy loop matching `peu_cp` (`1817..1828`) and `deu_cp` (`2631..2642`):
copies `c - i0` elements from `eBase + (k + i) * stride` into `euBuf + 8 * i`. -/
theorem run_eu_copy_loop {regions : MemoryRegions}
    {baseIdx k c stride eBase euBuf : Nat}
    (hbase : baseIdx + 12 < 2 ^ 40)
    (hd0 : (image.code[baseIdx]?).bind decodeInstruction = some (.base (.BGE .x5 .x6 (48 : BitVec 13))))
    (hd1 : (image.code[baseIdx + 1]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (1 : BitVec 12))))
    (hd2 : (image.code[baseIdx + 2]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x8)))
    (hd3 : (image.code[baseIdx + 3]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x5)))
    (hd4 : (image.code[baseIdx + 4]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x18)))
    (hd5 : (image.code[baseIdx + 5]?).bind decodeInstruction = some (.base (.ADD .x10 .x23 .x28)))
    (hd6 : (image.code[baseIdx + 6]?).bind decodeInstruction = some (.base (.LD .x11 .x10 (0 : BitVec 12))))
    (hd7 : (image.code[baseIdx + 7]?).bind decodeInstruction = some (.base (.SLLI .x12 .x5 (3 : BitVec 6))))
    (hd8 : (image.code[baseIdx + 8]?).bind decodeInstruction = some (.base (.ADD .x12 .x7 .x12)))
    (hd9 : (image.code[baseIdx + 9]?).bind decodeInstruction = some (.base (.SD .x12 .x11 (0 : BitVec 12))))
    (hd10 : (image.code[baseIdx + 10]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))))
    (hd11 : (image.code[baseIdx + 11]?).bind decodeInstruction = some (.base (.JAL .x0 (2097108 : BitVec 21))))
    (hc_lt : c ≤ k) (hk_lt : k < 2 ^ 61)
    (heBuf : BufOk regions euBuf k true) (heu8 : euBuf % 8 = 0)
    (heSrc : ∀ i, i < c →
      eBase + (k + i) * stride + 8 ≤ MEMORY_BYTES ∧
      (eBase + (k + i) * stride) % 8 = 0 ∧
      regions.permits image (eBase + (k + i) * stride) 8 false = true)
    (hsrc_disj : ∀ i, i < c →
      eBase + (k + i) * stride < euBuf ∨ euBuf + 8 * k ≤ eBase + (k + i) * stride)
    (s : State) (i0 : Nat) (hi0 : i0 ≤ c)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * baseIdx))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 i0)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 c)
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 euBuf)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 stride)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 eBase) :
    ∃ s' : State,
      GuardedRunsLe regions s s' (1 + 12 * (c - i0)) (1 + 14 * (c - i0)) ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (baseIdx + 12)) ∧
      (∀ i, i0 ≤ i → i < c →
        rdW s' (euBuf + 8 * i) = rdW s (eBase + (k + i) * stride)) ∧
      (∀ a, a < 2 ^ 64 → (∀ i, i0 ≤ i → i < c → a ≠ euBuf + 8 * i) →
        rdW s' a = rdW s a) ∧
      (∀ r, r ≠ .x5 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x28 →
        s'.getReg r = s.getReg r) := by
  induction hn : c - i0 generalizing s i0 with
  | zero =>
    have hge : c ≤ i0 := by omega
    have hlt_c : c < 2 ^ 63 := by omega
    have hlt_i : i0 < 2 ^ 63 := by omega
    have hbr_t : BitVec.ofNat 64 (4096 + 4 * baseIdx) + signExtend13 (48 : BitVec 13) =
        BitVec.ofNat 64 (4096 + 4 * (baseIdx + 12)) :=
      pc_branch_fwd (idx := baseIdx) (off := 48) (target := baseIdx + 12) (by decide) (by omega)
    obtain ⟨s1, hr1, hpc1, hmem1, hreg1⟩ :=
      step_br_simple (by omega) hpc hd0 (by
        have hcond : (s.getReg .x5).slt (s.getReg .x6) = false := by
          rw [hx5, hx6, BitVec.slt_eq_decide]
          have hi_t := bv64_ofNat_toInt (by omega : i0 < 2 ^ 63)
          have hc_t := bv64_ofNat_toInt (by omega : c < 2 ^ 63)
          rw [hi_t, hc_t]; exact decide_eq_false (by omega)
        dsimp only [execInstrBr]; rw [hcond, hpc, hbr_t]; rfl)
    refine ⟨s1, (GuardedRunsLe.of_exact hr1).mono (by omega) (by omega), hpc1,
      fun i h1 h2 => by omega,
      fun a _ _ => rdW_mem_eq_of_other hmem1,
      fun r _ _ _ _ _ => hreg1 r⟩
  | succ rem ih =>
    have hi_lt : i0 < c := by omega
    have hi_lt_k : i0 < k := by omega
    have hbr_nt : (s.getReg .x5).slt (s.getReg .x6) = true := by
      rw [hx5, hx6, BitVec.slt_eq_decide]
      have hi_t := bv64_ofNat_toInt (by omega : i0 < 2 ^ 63)
      have hc_t := bv64_ofNat_toInt (by omega : c < 2 ^ 63)
      rw [hi_t, hc_t]; simp; omega
    obtain ⟨s1, hr1, hpc1, hmem1, hreg1⟩ :=
      step_br_simple (by omega) hpc hd0 (by dsimp only [execInstrBr]; rw [hbr_nt, hpc, pc_add4]; rfl)
    obtain ⟨s2, hr2, hpc2, hmem2, hx28_2, hreg2⟩ :=
      step_alu_ex (rd := .x28) (val := 1#64) (by omega) hpc1 hd1 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [sext12_one]; rfl) (by decide)
    obtain ⟨s3, hr3, hpc3, hmem3, hx28_3, hreg3⟩ :=
      step_alu_ex (rd := .x28) (val := s2.getReg .x28 * s2.getReg .x8) (by omega) hpc2 hd2 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
    obtain ⟨s4, hr4, hpc4, hmem4, hx28_4, hreg4⟩ :=
      step_alu_ex (rd := .x28) (val := s3.getReg .x28 + s3.getReg .x5) (by omega) hpc3 hd3 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
    obtain ⟨s5, hr5, hpc5, hmem5, hx28_5, hreg5⟩ :=
      step_alu_ex (rd := .x28) (val := s4.getReg .x28 * s4.getReg .x18) (by omega) hpc4 hd4 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
    obtain ⟨s6, hr6, hpc6, hmem6, hx10_6, hreg6⟩ :=
      step_alu_ex (rd := .x10) (val := s5.getReg .x23 + s5.getReg .x28) (by omega) hpc5 hd5 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
    have hsrc_addr : s6.getReg .x10 + signExtend12 (0 : BitVec 12) =
        BitVec.ofNat 64 (eBase + (k + i0) * stride) := by
      have hx28_eq : s5.getReg .x28 = BitVec.ofNat 64 ((k + i0) * stride) := by
        rw [hx28_5, hreg4 .x18 (by decide), hreg3 .x18 (by decide), hreg2 .x18 (by decide),
            hreg1 .x18, hx18, hx28_4, hreg3 .x5 (by decide), hreg2 .x5 (by decide), hreg1 .x5, hx5,
            hx28_3, hreg2 .x8 (by decide), hreg1 .x8, hx8, hx28_2]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_mul, BitVec.toNat_add, Nat.mul_mod, Nat.add_mod]
      rw [sext12_zero, BitVec.add_zero, hx10_6, hreg5 .x23 (by decide), hreg4 .x23 (by decide),
          hreg3 .x23 (by decide), hreg2 .x23 (by decide), hreg1 .x23, hx23, hx28_eq, bv64_add]
    obtain ⟨hsmem, hsalign, hsperm⟩ := heSrc i0 hi_lt
    obtain ⟨s7, hr7, hpc7, hmem7, hx11_7, hreg7⟩ :=
      step_ld_ex (by omega) hpc6 hd6 hsrc_addr hsmem hsalign hsperm (by decide)
    obtain ⟨s8, hr8, hpc8, hmem8, hx12_8, hreg8⟩ :=
      step_alu_ex (rd := .x12) (val := s7.getReg .x5 <<< 3) (by omega) hpc7 hd7 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
    obtain ⟨s9, hr9, hpc9, hmem9, hx12_9, hreg9⟩ :=
      step_alu_ex (rd := .x12) (val := s8.getReg .x7 + s8.getReg .x12) (by omega) hpc8 hd8 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
    have hdst_addr : s9.getReg .x12 + signExtend12 (0 : BitVec 12) =
        BitVec.ofNat 64 (euBuf + 8 * i0) := by
      have hx5_7 : s7.getReg .x5 = BitVec.ofNat 64 i0 := by
        rw [hreg7 .x5 (by decide), hreg6 .x5 (by decide), hreg5 .x5 (by decide),
            hreg4 .x5 (by decide), hreg3 .x5 (by decide), hreg2 .x5 (by decide), hreg1 .x5, hx5]
      have hx7_8 : s8.getReg .x7 = BitVec.ofNat 64 euBuf := by
        rw [hreg8 .x7 (by decide), hreg7 .x7 (by decide), hreg6 .x7 (by decide),
            hreg5 .x7 (by decide), hreg4 .x7 (by decide), hreg3 .x7 (by decide),
            hreg2 .x7 (by decide), hreg1 .x7, hx7]
      rw [sext12_zero, BitVec.add_zero, hx12_9, hx7_8, hx12_8, hx5_7,
          ← show (3 : BitVec 6).toNat = 3 from rfl, slli3_eq_mul8 (by omega : i0 < 2 ^ 61), bv64_add]
    obtain ⟨hdmem, hdperm⟩ := heBuf.word hi_lt_k
    have hdalign : (euBuf + 8 * i0) % 8 = 0 := by omega
    obtain ⟨s10, hr10, hpc10, hsd_eq, hsd_ne, hreg10⟩ :=
      step_sd_ex (by omega) hpc9 hd9 hdst_addr hdmem hdalign hdperm.2
    obtain ⟨s11, hr11, hpc11, hmem11, hx5_11, hreg11⟩ :=
      step_alu_ex (rd := .x5) (val := s10.getReg .x5 + 1#64) (by omega) hpc10 hd10 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [sext12_one]) (by decide)
    have hjal_t : BitVec.ofNat 64 (4096 + 4 * (baseIdx + 11)) + signExtend21 (2097108 : BitVec 21) =
        BitVec.ofNat 64 (4096 + 4 * baseIdx) :=
      pc_jal_bwd (idx := baseIdx + 11) (off := 2097108) (target := baseIdx) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨s12, hr12, hpc12, hmem12, hreg12⟩ :=
      step_j_ex (by omega) hpc11 hd11 hjal_t
    have hreg_keep : ∀ r, r ≠ .x5 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x28 →
        s12.getReg r = s.getReg r := by
      intro r h5 h10 h11 h12 h28
      rw [hreg12 r, hreg11 r h5, hreg10 r, hreg9 r h12, hreg8 r h12, hreg7 r h11,
          hreg6 r h10, hreg5 r h28, hreg4 r h28, hreg3 r h28, hreg2 r h28, hreg1 r]
    have hx5_12 : s12.getReg .x5 = BitVec.ofNat 64 (i0 + 1) := by
      rw [hreg12 .x5, hx5_11, hreg10 .x5, hreg9 .x5 (by decide), hreg8 .x5 (by decide),
          hreg7 .x5 (by decide), hreg6 .x5 (by decide), hreg5 .x5 (by decide),
          hreg4 .x5 (by decide), hreg3 .x5 (by decide), hreg2 .x5 (by decide), hreg1 .x5,
          hx5, bv64_add]
    have hrd_s12_dst : rdW s12 (euBuf + 8 * i0) = rdW s (eBase + (k + i0) * stride) := by
      rw [rdW_mem_eq_of_other hmem12, rdW_mem_eq_of_other hmem11, hsd_eq,
          hreg9 .x11 (by decide), hreg8 .x11 (by decide), hx11_7]
      simp only [rdW, MachineState.getMem, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]
    have hrd_s12_ne : ∀ a, a < 2 ^ 64 → a ≠ euBuf + 8 * i0 → rdW s12 a = rdW s a := by
      intro a ha hne
      rw [rdW_mem_eq_of_other hmem12, rdW_mem_eq_of_other hmem11, hsd_ne a ha hne]
      simp only [rdW, MachineState.getMem, hmem9, hmem8, hmem7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]
    obtain ⟨sf, hrf, hpcf, heq_f, hne_f, hregf⟩ :=
      ih s12 (i0 + 1) (by omega) hpc12 hx5_12
        (by rw [hreg_keep .x6 (by decide) (by decide) (by decide) (by decide) (by decide), hx6])
        (by rw [hreg_keep .x7 (by decide) (by decide) (by decide) (by decide) (by decide), hx7])
        (by rw [hreg_keep .x8 (by decide) (by decide) (by decide) (by decide) (by decide), hx8])
        (by rw [hreg_keep .x18 (by decide) (by decide) (by decide) (by decide) (by decide), hx18])
        (by rw [hreg_keep .x23 (by decide) (by decide) (by decide) (by decide) (by decide), hx23])
        (by omega)
    have hr_step : GuardedRunsLe regions s s12 12 14 :=
      (GuardedRunsLe.of_exact
        (((((((((((hr1.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hr5).thenDo hr6).thenDo
          hr7).thenDo hr8).thenDo hr9).thenDo hr10).thenDo hr11).thenDo hr12)).mono
        (by omega) (by simp only [instructionCycles]; omega)
    refine ⟨sf, (hr_step.thenDo hrf).mono (by omega) (by omega), hpcf, ?_, ?_, ?_⟩
    · intro i h1 h2
      by_cases heq : i = i0
      · subst heq
        have hlt_dst : euBuf + 8 * i < 2 ^ 64 := by unfold MEMORY_BYTES at hdmem; omega
        rw [hne_f _ hlt_dst (by intro j hj _; omega), hrd_s12_dst]
      · have hgt : i0 + 1 ≤ i := by omega
        rw [heq_f i hgt h2]
        have hsrc_lt : eBase + (k + i) * stride < 2 ^ 64 := by
          have := (heSrc i h2).1; unfold MEMORY_BYTES at this; omega
        have hsrc_ne : eBase + (k + i) * stride ≠ euBuf + 8 * i0 := by
          rcases hsrc_disj i h2 with h | h <;> omega
        exact hrd_s12_ne _ hsrc_lt hsrc_ne
    · intro a ha hne
      rw [hne_f a ha (fun i h1 h2 => hne i (by omega) h2)]
      exact hrd_s12_ne a ha (hne i0 (le_refl _) hi_lt)
    · intro r h5 h10 h11 h12 h28
      exact (hregf r h5 h10 h11 h12 h28).trans (hreg_keep r h5 h10 h11 h12 h28)

/-- Generic row-swap loop matching `peu_sw0` (`1853..1862`), `peu_sw1` (`1884..1893`),
`deu_sw0` (`2667..2676`), and `deu_sw1` (`2698..2707`):
swaps `B[r][t] ↔ B[sIdx][t]` for `t = t0 .. k-1` and jumps to `exitIdx`. -/
theorem run_row_swap_loop {regions : MemoryRegions}
    {baseIdx exitIdx k bBase r sIdx : Nat} {brOff : BitVec 13}
    (hbase : baseIdx + 10 < 2 ^ 40)
    (hd0 : (image.code[baseIdx]?).bind decodeInstruction = some (.base (.BGE .x29 .x8 brOff)))
    (hd1 : (image.code[baseIdx + 1]?).bind decodeInstruction = some (.base (.SLLI .x30 .x29 (3 : BitVec 6))))
    (hd2 : (image.code[baseIdx + 2]?).bind decodeInstruction = some (.base (.ADD .x16 .x14 .x30)))
    (hd3 : (image.code[baseIdx + 3]?).bind decodeInstruction = some (.base (.ADD .x17 .x15 .x30)))
    (hd4 : (image.code[baseIdx + 4]?).bind decodeInstruction = some (.base (.LD .x28 .x16 (0 : BitVec 12))))
    (hd5 : (image.code[baseIdx + 5]?).bind decodeInstruction = some (.base (.LD .x31 .x17 (0 : BitVec 12))))
    (hd6 : (image.code[baseIdx + 6]?).bind decodeInstruction = some (.base (.SD .x16 .x31 (0 : BitVec 12))))
    (hd7 : (image.code[baseIdx + 7]?).bind decodeInstruction = some (.base (.SD .x17 .x28 (0 : BitVec 12))))
    (hd8 : (image.code[baseIdx + 8]?).bind decodeInstruction = some (.base (.ADDI .x29 .x29 (1 : BitVec 12))))
    (hd9 : (image.code[baseIdx + 9]?).bind decodeInstruction = some (.base (.JAL .x0 (2097116 : BitVec 21))))
    (hbr_t : BitVec.ofNat 64 (4096 + 4 * baseIdx) + signExtend13 brOff =
      BitVec.ofNat 64 (4096 + 4 * exitIdx))
    (hr : r < k) (hsIdx : sIdx < k) (hrs : r ≠ sIdx) (hk_lt : k < 2 ^ 61)
    (hB : BufOk regions bBase (k * k) true) (hb8 : bBase % 8 = 0)
    (s : State) (t0 : Nat) (ht0 : t0 ≤ k)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * baseIdx))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 (bBase + r * (8 * k)))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (bBase + sIdx * (8 * k)))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 t0) :
    ∃ s' : State,
      GuardedRunsLe regions s s' (1 + 10 * (k - t0)) (1 + 10 * (k - t0)) ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * exitIdx) ∧
      (∀ t, t0 ≤ t → t < k →
        rdW s' (bAddr bBase k r t) = rdW s (bAddr bBase k sIdx t) ∧
        rdW s' (bAddr bBase k sIdx t) = rdW s (bAddr bBase k r t)) ∧
      (∀ a, a < 2 ^ 64 →
        (∀ t, t0 ≤ t → t < k → a ≠ bAddr bBase k r t ∧ a ≠ bAddr bBase k sIdx t) →
        rdW s' a = rdW s a) ∧
      (∀ reg, reg ≠ .x16 → reg ≠ .x17 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 →
        s'.getReg reg = s.getReg reg) := by
  induction hn : k - t0 generalizing s t0 with
  | zero =>
    have hge : k ≤ t0 := by omega
    obtain ⟨s1, hr1, hpc1, hmem1, hreg1⟩ :=
      step_br_simple (by omega) hpc hd0 (by
        have hcond := (show (s.getReg .x29).slt (s.getReg .x8) = false by
          rw [hx29, hx8, BitVec.slt_eq_decide]
          have h1 : (BitVec.ofNat 64 t0).toInt = (t0 : ℤ) := bv64_ofNat_toInt (by omega)
          have h2 : (BitVec.ofNat 64 k).toInt = (k : ℤ) := bv64_ofNat_toInt (by omega)
          rw [h1, h2]; exact decide_eq_false (by omega))
        dsimp only [execInstrBr]; rw [hcond, hpc, hbr_t]; rfl)
    refine ⟨s1, (GuardedRunsLe.of_exact hr1).mono (by omega) (by omega), hpc1,
      fun t h1 h2 => by omega,
      fun a _ _ => rdW_mem_eq_of_other hmem1,
      fun reg _ _ _ _ _ _ => hreg1 reg⟩
  | succ rem ih =>
    have ht_lt : t0 < k := by omega
    obtain ⟨s1, hr1, hpc1, hmem1, hreg1⟩ :=
      step_br_simple (by omega) hpc hd0 (by
        have hcond := (show (s.getReg .x29).slt (s.getReg .x8) = true by
          rw [hx29, hx8, BitVec.slt_eq_decide]
          have h1 : (BitVec.ofNat 64 t0).toInt = (t0 : ℤ) := bv64_ofNat_toInt (by omega)
          have h2 : (BitVec.ofNat 64 k).toInt = (k : ℤ) := bv64_ofNat_toInt (by omega)
          rw [h1, h2]; exact decide_eq_true (by omega))
        dsimp only [execInstrBr]; rw [hcond, hpc, pc_add4]; rfl)
    obtain ⟨s2, hr2, hpc2, hmem2, hx30_2, hreg2⟩ :=
      step_alu_ex (rd := .x30) (by omega) hpc1 hd1 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
    obtain ⟨s3, hr3, hpc3, hmem3, hx16_3, hreg3⟩ :=
      step_alu_ex (rd := .x16) (by omega) hpc2 hd2 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
    obtain ⟨s4, hr4, hpc4, hmem4, hx17_4, hreg4⟩ :=
      step_alu_ex (rd := .x17) (by omega) hpc3 hd3 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
    have haddr1 : s4.getReg .x16 + signExtend12 (0 : BitVec 12) =
        BitVec.ofNat 64 (bAddr bBase k r t0) := by
      have hsh : BitVec.ofNat 64 t0 <<< (3 : BitVec 6).toNat = BitVec.ofNat 64 (t0 * 8) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_mod]
      rw [sext12_zero, BitVec.add_zero, hreg4 .x16 (by decide), hx16_3,
          hreg2 .x14 (by decide), hreg1 .x14, hx14, hx30_2, hreg1 .x29, hx29]
      simp only [hsh]; rw [bv64_add]
      congr 1; unfold bAddr; ring
    have haddr2 : s4.getReg .x17 + signExtend12 (0 : BitVec 12) =
        BitVec.ofNat 64 (bAddr bBase k sIdx t0) := by
      have hsh : BitVec.ofNat 64 t0 <<< (3 : BitVec 6).toNat = BitVec.ofNat 64 (t0 * 8) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_mod]
      rw [sext12_zero, BitVec.add_zero, hx17_4,
          hreg3 .x15 (by decide), hreg2 .x15 (by decide), hreg1 .x15, hx15,
          hreg3 .x30 (by decide), hx30_2, hreg1 .x29, hx29]
      simp only [hsh]; rw [bv64_add]
      congr 1; unfold bAddr; ring
    have hidx1_lt : r * k + t0 < k * k := by nlinarith
    have hidx2_lt : sIdx * k + t0 < k * k := by nlinarith
    obtain ⟨hm1, hp1_w⟩ := hB.word hidx1_lt
    obtain ⟨hm2, hp2_w⟩ := hB.word hidx2_lt
    have hm1' : bAddr bBase k r t0 + 8 ≤ MEMORY_BYTES := by unfold bAddr; linarith
    have hm2' : bAddr bBase k sIdx t0 + 8 ≤ MEMORY_BYTES := by unfold bAddr; linarith
    have hp1_w' : regions.permits image (bAddr bBase k r t0) 8 true = true := by
      convert hp1_w.2 using 2; unfold bAddr; ring
    have hp2_w' : regions.permits image (bAddr bBase k sIdx t0) 8 true = true := by
      convert hp2_w.2 using 2; unfold bAddr; ring
    have ha1 : bAddr bBase k r t0 % 8 = 0 := by
      unfold bAddr; rw [show r * (8 * k) + 8 * t0 = 8 * (r * k + t0) by ring]; omega
    have ha2 : bAddr bBase k sIdx t0 % 8 = 0 := by
      unfold bAddr; rw [show sIdx * (8 * k) + 8 * t0 = 8 * (sIdx * k + t0) by ring]; omega
    have hp1_r := (hB.toRead).word hidx1_lt |>.2
    have hp2_r := (hB.toRead).word hidx2_lt |>.2
    have hp1_r' : regions.permits image (bAddr bBase k r t0) 8 false = true := by
      convert hp1_r.2 using 2; unfold bAddr; ring
    have hp2_r' : regions.permits image (bAddr bBase k sIdx t0) 8 false = true := by
      convert hp2_r.2 using 2; unfold bAddr; ring
    obtain ⟨s5, hr5, hpc5, hmem5, hx28_5, hreg5⟩ :=
      step_ld_ex (by omega) hpc4 hd4 haddr1 hm1' ha1 hp1_r' (by decide)
    have haddr2_5 : s5.getReg .x17 + signExtend12 (0 : BitVec 12) =
        BitVec.ofNat 64 (bAddr bBase k sIdx t0) := by
      rw [hreg5 .x17 (by decide), haddr2]
    obtain ⟨s6, hr6, hpc6, hmem6, hx31_6, hreg6⟩ :=
      step_ld_ex (by omega) hpc5 hd5 haddr2_5 hm2' ha2 hp2_r' (by decide)
    have haddr1_6 : s6.getReg .x16 + signExtend12 (0 : BitVec 12) =
        BitVec.ofNat 64 (bAddr bBase k r t0) := by
      rw [hreg6 .x16 (by decide), hreg5 .x16 (by decide), haddr1]
    obtain ⟨s7, hr7, hpc7, hsd1_eq, hsd1_ne, hreg7⟩ :=
      step_sd_ex (by omega) hpc6 hd6 haddr1_6 hm1' ha1 hp1_w'
    have haddr2_7 : s7.getReg .x17 + signExtend12 (0 : BitVec 12) =
        BitVec.ofNat 64 (bAddr bBase k sIdx t0) := by
      rw [hreg7 .x17, hreg6 .x17 (by decide), haddr2_5]
    obtain ⟨s8, hr8, hpc8, hsd2_eq, hsd2_ne, hreg8⟩ :=
      step_sd_ex (by omega) hpc7 hd7 haddr2_7 hm2' ha2 hp2_w'
    obtain ⟨s9, hr9, hpc9, hmem9, hx29_9, hreg9⟩ :=
      step_alu_ex (rd := .x29) (val := s8.getReg .x29 + 1#64) (by omega) hpc8 hd8 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [sext12_one]) (by decide)
    have hjal_t : BitVec.ofNat 64 (4096 + 4 * (baseIdx + 9)) + signExtend21 (2097116 : BitVec 21) =
        BitVec.ofNat 64 (4096 + 4 * baseIdx) :=
      pc_jal_bwd (idx := baseIdx + 9) (off := 2097116) (target := baseIdx) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨s10, hr10, hpc10, hmem10, hreg10⟩ :=
      step_j_ex (by omega) hpc9 hd9 hjal_t
    have hreg_keep : ∀ reg, reg ≠ .x16 → reg ≠ .x17 → reg ≠ .x28 → reg ≠ .x29 →
        reg ≠ .x30 → reg ≠ .x31 → s10.getReg reg = s.getReg reg := by
      intro reg h16 h17 h28 h29 h30 h31
      rw [hreg10 reg, hreg9 reg h29, hreg8 reg, hreg7 reg, hreg6 reg h31,
          hreg5 reg h28, hreg4 reg h17, hreg3 reg h16, hreg2 reg h30, hreg1 reg]
    have hx29_10 : s10.getReg .x29 = BitVec.ofNat 64 (t0 + 1) := by
      rw [hreg10 .x29, hx29_9, hreg8 .x29, hreg7 .x29, hreg6 .x29 (by decide),
          hreg5 .x29 (by decide), hreg4 .x29 (by decide), hreg3 .x29 (by decide),
          hreg2 .x29 (by decide), hreg1 .x29, hx29, bv64_add]
    have hne_rs : bAddr bBase k r t0 ≠ bAddr bBase k sIdx t0 := by
      unfold bAddr
      intro heq
      have : r * (8 * k) = sIdx * (8 * k) := by omega
      have hpos : 0 < 8 * k := by omega
      exact hrs (Nat.eq_of_mul_eq_mul_right hpos this)
    have hlt1 : bAddr bBase k r t0 < 2 ^ 64 := by unfold MEMORY_BYTES at hm1'; omega
    have hlt2 : bAddr bBase k sIdx t0 < 2 ^ 64 := by unfold MEMORY_BYTES at hm2'; omega
    have hsw1 : rdW s10 (bAddr bBase k r t0) = rdW s (bAddr bBase k sIdx t0) := by
      rw [rdW_mem_eq_of_other hmem10, rdW_mem_eq_of_other hmem9, hsd2_ne _ hlt1 hne_rs,
          hsd1_eq, hx31_6]
      simp only [rdW, MachineState.getMem, hmem5, hmem4, hmem3, hmem2, hmem1]
    have hsw2 : rdW s10 (bAddr bBase k sIdx t0) = rdW s (bAddr bBase k r t0) := by
      rw [rdW_mem_eq_of_other hmem10, rdW_mem_eq_of_other hmem9, hsd2_eq,
          hreg7 .x28, hreg6 .x28 (by decide), hx28_5]
      simp only [rdW, MachineState.getMem, hmem4, hmem3, hmem2, hmem1]
    have hother : ∀ a, a < 2 ^ 64 → a ≠ bAddr bBase k r t0 → a ≠ bAddr bBase k sIdx t0 →
        rdW s10 a = rdW s a := by
      intro a ha h1 h2
      rw [rdW_mem_eq_of_other hmem10, rdW_mem_eq_of_other hmem9, hsd2_ne a ha h2, hsd1_ne a ha h1]
      simp only [rdW, MachineState.getMem, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]
    obtain ⟨sf, hrf, hpcf, hsw_f, hother_f, hregf⟩ :=
      ih s10 (t0 + 1) (by omega) hpc10
        (by rw [hreg_keep .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx8])
        (by rw [hreg_keep .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx14])
        (by rw [hreg_keep .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx15])
        hx29_10 (by omega)
    have hr_step : GuardedRunsLe regions s s10 10 10 :=
      (GuardedRunsLe.of_exact
        (((((((((hr1.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hr5).thenDo
          hr6).thenDo hr7).thenDo hr8).thenDo hr9).thenDo hr10)).mono
        (by omega) (by simp only [instructionCycles]; omega)
    refine ⟨sf, (hr_step.thenDo hrf).mono (by omega) (by omega), hpcf, ?_, ?_, ?_⟩
    · intro t h1 h2
      by_cases heq : t = t0
      · subst heq
        have hne_addr : ∀ r1 r2 t', t + 1 ≤ t' → t' < k → bAddr bBase k r1 t ≠ bAddr bBase k r2 t' := by
          intro r1 r2 t' ht1' ht2' h
          unfold bAddr at h
          have hmod := congrArg (fun x => (x - bBase) % (8 * k)) h
          have hsimp1 : (bBase + (r1 * (8 * k) + 8 * t) - bBase) % (8 * k) = (8 * t) % (8 * k) := by
            rw [Nat.add_sub_cancel_left, Nat.add_comm, Nat.add_mul_mod_self_right]
          have hsimp2 : (bBase + (r2 * (8 * k) + 8 * t') - bBase) % (8 * k) = (8 * t') % (8 * k) := by
            rw [Nat.add_sub_cancel_left, Nat.add_comm, Nat.add_mul_mod_self_right]
          rw [hsimp1, hsimp2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
          omega
        constructor
        · rw [hother_f _ hlt1 (fun t' ht1 ht2 => ⟨hne_addr r r t' ht1 ht2, hne_addr r sIdx t' ht1 ht2⟩), hsw1]
        · rw [hother_f _ hlt2 (fun t' ht1 ht2 => ⟨hne_addr sIdx r t' ht1 ht2, hne_addr sIdx sIdx t' ht1 ht2⟩), hsw2]
      · have hgt : t0 + 1 ≤ t := by omega
        obtain ⟨hf1, hf2⟩ := hsw_f t hgt h2
        have hlt_rt : bAddr bBase k r t < 2 ^ 64 := by
          have : r * k + t < k * k := by nlinarith
          have := (hB.word this).1; unfold bAddr; unfold MEMORY_BYTES at this; linarith
        have hlt_st : bAddr bBase k sIdx t < 2 ^ 64 := by
          have : sIdx * k + t < k * k := by nlinarith
          have := (hB.word this).1; unfold bAddr; unfold MEMORY_BYTES at this; linarith
        have hne_addr : ∀ r1 r2, r1 < k → r2 < k → bAddr bBase k r1 t ≠ bAddr bBase k r2 t0 := by
          intro r1 r2 hr1' hr2' h
          unfold bAddr at h
          have hmod : (8 * t) % (8 * k) = (8 * t0) % (8 * k) := by
            have := congrArg (fun x => (x - bBase) % (8 * k)) h
            have hsimp1 : (bBase + (r1 * (8 * k) + 8 * t) - bBase) % (8 * k) = (8 * t) % (8 * k) := by
              rw [Nat.add_sub_cancel_left, Nat.add_comm, Nat.add_mul_mod_self_right]
            have hsimp2 : (bBase + (r2 * (8 * k) + 8 * t0) - bBase) % (8 * k) = (8 * t0) % (8 * k) := by
              rw [Nat.add_sub_cancel_left, Nat.add_comm, Nat.add_mul_mod_self_right]
            rw [hsimp1, hsimp2] at this; exact this
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
          omega
        exact ⟨hf1.trans (hother _ hlt_st (hne_addr sIdx r hsIdx hr) (hne_addr sIdx sIdx hsIdx hsIdx)),
               hf2.trans (hother _ hlt_rt (hne_addr r r hr hr) (hne_addr r sIdx hr hsIdx))⟩
    · intro a ha hne
      rw [hother_f a ha (fun t h1 h2 => hne t (by omega) h2)]
      exact hother a ha (hne t0 (le_refl _) ht_lt).1 (hne t0 (le_refl _) ht_lt).2
    · intro reg h16 h17 h28 h29 h30 h31
      exact (hregf reg h16 h17 h28 h29 h30 h31).trans (hreg_keep reg h16 h17 h28 h29 h30 h31)

/-- Generic row linear-combination loop matching `peu_add` (`1868..1878`, `isSub = false`)
and `deu_sub` (`2682..2692`, `isSub = true`):
for `t = t0..k-1`, updates `B[r][t] := B[r][t] + q * B[sIdx][t]` (or `-` when `isSub = true`). -/
theorem run_row_lincomb_loop {regions : MemoryRegions}
    {baseIdx k bBase r sIdx : Nat} {isSub : Bool} {q : BitVec 64}
    (hbase : baseIdx + 11 < 2 ^ 40)
    (hd0 : (image.code[baseIdx]?).bind decodeInstruction = some (.base (.BGE .x29 .x8 (44 : BitVec 13))))
    (hd1 : (image.code[baseIdx + 1]?).bind decodeInstruction = some (.base (.SLLI .x30 .x29 (3 : BitVec 6))))
    (hd2 : (image.code[baseIdx + 2]?).bind decodeInstruction = some (.base (.ADD .x17 .x14 .x30)))
    (hd3 : (image.code[baseIdx + 3]?).bind decodeInstruction = some (.base (.LD .x28 .x17 (0 : BitVec 12))))
    (hd4 : (image.code[baseIdx + 4]?).bind decodeInstruction = some (.base (.ADD .x31 .x15 .x30)))
    (hd5 : (image.code[baseIdx + 5]?).bind decodeInstruction = some (.base (.LD .x31 .x31 (0 : BitVec 12))))
    (hd6 : (image.code[baseIdx + 6]?).bind decodeInstruction = some (.base (.MUL .x31 .x16 .x31)))
    (hd7 : (image.code[baseIdx + 7]?).bind decodeInstruction =
      some (.base (if isSub then .SUB .x28 .x28 .x31 else .ADD .x28 .x28 .x31)))
    (hd8 : (image.code[baseIdx + 8]?).bind decodeInstruction = some (.base (.SD .x17 .x28 (0 : BitVec 12))))
    (hd9 : (image.code[baseIdx + 9]?).bind decodeInstruction = some (.base (.ADDI .x29 .x29 (1 : BitVec 12))))
    (hd10 : (image.code[baseIdx + 10]?).bind decodeInstruction = some (.base (.JAL .x0 (2097112 : BitVec 21))))
    (hr : r < k) (hsIdx : sIdx < k) (hrs : r ≠ sIdx) (hk_lt : k < 2 ^ 61)
    (hB : BufOk regions bBase (k * k) true) (hb8 : bBase % 8 = 0)
    (s : State) (t0 : Nat) (ht0 : t0 ≤ k)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * baseIdx))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 (bBase + r * (8 * k)))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (bBase + sIdx * (8 * k)))
    (hx16 : s.getReg .x16 = q)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 t0) :
    ∃ s' : State,
      GuardedRunsLe regions s s' (1 + 11 * (k - t0)) (1 + 12 * (k - t0)) ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (baseIdx + 11)) ∧
      (∀ t, t0 ≤ t → t < k →
        rdW s' (bAddr bBase k r t) =
          if isSub then rdW s (bAddr bBase k r t) - q * rdW s (bAddr bBase k sIdx t)
          else rdW s (bAddr bBase k r t) + q * rdW s (bAddr bBase k sIdx t)) ∧
      (∀ a, a < 2 ^ 64 →
        (∀ t, t0 ≤ t → t < k → a ≠ bAddr bBase k r t) →
        rdW s' a = rdW s a) ∧
      (∀ reg, reg ≠ .x17 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 →
        s'.getReg reg = s.getReg reg) := by
  induction hn : k - t0 generalizing s t0 with
  | zero =>
    have hge : k ≤ t0 := by omega
    have hbr_t : BitVec.ofNat 64 (4096 + 4 * baseIdx) + signExtend13 (44 : BitVec 13) =
        BitVec.ofNat 64 (4096 + 4 * (baseIdx + 11)) :=
      pc_branch_fwd (idx := baseIdx) (off := 44) (target := baseIdx + 11) (by decide) (by omega)
    obtain ⟨s1, hr1, hpc1, hmem1, hreg1⟩ :=
      step_br_simple (by omega) hpc hd0 (by
        have hcond := (show (s.getReg .x29).slt (s.getReg .x8) = false by
          rw [hx29, hx8, BitVec.slt_eq_decide]
          have h1 : (BitVec.ofNat 64 t0).toInt = (t0 : ℤ) := bv64_ofNat_toInt (by omega)
          have h2 : (BitVec.ofNat 64 k).toInt = (k : ℤ) := bv64_ofNat_toInt (by omega)
          rw [h1, h2]; exact decide_eq_false (by omega))
        dsimp only [execInstrBr]; rw [hcond, hpc, hbr_t]; rfl)
    refine ⟨s1, (GuardedRunsLe.of_exact hr1).mono (by omega) (by omega), hpc1,
      fun t h1 h2 => by omega,
      fun a _ _ => rdW_mem_eq_of_other hmem1,
      fun reg _ _ _ _ _ => hreg1 reg⟩
  | succ rem ih =>
    have ht_lt : t0 < k := by omega
    obtain ⟨s1, hr1, hpc1, hmem1, hreg1⟩ :=
      step_br_simple (by omega) hpc hd0 (by
        have hcond := (show (s.getReg .x29).slt (s.getReg .x8) = true by
          rw [hx29, hx8, BitVec.slt_eq_decide]
          have h1 : (BitVec.ofNat 64 t0).toInt = (t0 : ℤ) := bv64_ofNat_toInt (by omega)
          have h2 : (BitVec.ofNat 64 k).toInt = (k : ℤ) := bv64_ofNat_toInt (by omega)
          rw [h1, h2]; exact decide_eq_true (by omega))
        dsimp only [execInstrBr]; rw [hcond, hpc, pc_add4]; rfl)
    obtain ⟨s2, hr2, hpc2, hmem2, hx30_2, hreg2⟩ :=
      step_alu_ex (rd := .x30) (by omega) hpc1 hd1 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
    obtain ⟨s3, hr3, hpc3, hmem3, hx17_3, hreg3⟩ :=
      step_alu_ex (rd := .x17) (by omega) hpc2 hd2 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
    have haddr1 : s3.getReg .x17 + signExtend12 (0 : BitVec 12) =
        BitVec.ofNat 64 (bAddr bBase k r t0) := by
      rw [sext12_zero, BitVec.add_zero, hx17_3,
          hreg2 .x14 (by decide), hreg1 .x14, hx14, hx30_2, hreg1 .x29, hx29,
          show BitVec.ofNat 64 t0 <<< (3 : BitVec 6).toNat = BitVec.ofNat 64 (t0 * 8) by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_mod], bv64_add]
      congr 1; unfold bAddr; ring
    have hidx1_lt : r * k + t0 < k * k := by nlinarith
    have hidx2_lt : sIdx * k + t0 < k * k := by nlinarith
    obtain ⟨hm1, hp1_w⟩ := hB.word hidx1_lt
    obtain ⟨hm2, _⟩ := hB.word hidx2_lt
    have hm1' : bAddr bBase k r t0 + 8 ≤ MEMORY_BYTES := by unfold bAddr; linarith
    have hm2' : bAddr bBase k sIdx t0 + 8 ≤ MEMORY_BYTES := by unfold bAddr; linarith
    have hp1_w' : regions.permits image (bAddr bBase k r t0) 8 true = true := by
      convert hp1_w.2 using 2; unfold bAddr; ring
    have ha1 : bAddr bBase k r t0 % 8 = 0 := by
      unfold bAddr; rw [show r * (8 * k) + 8 * t0 = 8 * (r * k + t0) by ring]; omega
    have ha2 : bAddr bBase k sIdx t0 % 8 = 0 := by
      unfold bAddr; rw [show sIdx * (8 * k) + 8 * t0 = 8 * (sIdx * k + t0) by ring]; omega
    have hp1_r := (hB.toRead).word hidx1_lt |>.2
    have hp2_r := (hB.toRead).word hidx2_lt |>.2
    have hp1_r' : regions.permits image (bAddr bBase k r t0) 8 false = true := by
      convert hp1_r.2 using 2; unfold bAddr; ring
    have hp2_r' : regions.permits image (bAddr bBase k sIdx t0) 8 false = true := by
      convert hp2_r.2 using 2; unfold bAddr; ring
    obtain ⟨s4, hr4, hpc4, hmem4, hx28_4, hreg4⟩ :=
      step_ld_ex (by omega) hpc3 hd3 haddr1 hm1' ha1 hp1_r' (by decide)
    obtain ⟨s5, hr5, hpc5, hmem5, hx31_5, hreg5⟩ :=
      step_alu_ex (rd := .x31) (by omega) hpc4 hd4 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
    have haddr2 : s5.getReg .x31 + signExtend12 (0 : BitVec 12) =
        BitVec.ofNat 64 (bAddr bBase k sIdx t0) := by
      rw [sext12_zero, BitVec.add_zero, hx31_5,
          hreg4 .x15 (by decide), hreg3 .x15 (by decide), hreg2 .x15 (by decide), hreg1 .x15, hx15,
          hreg4 .x30 (by decide), hreg3 .x30 (by decide), hx30_2, hreg1 .x29, hx29,
          show BitVec.ofNat 64 t0 <<< (3 : BitVec 6).toNat = BitVec.ofNat 64 (t0 * 8) by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_mod], bv64_add]
      congr 1; unfold bAddr; ring
    obtain ⟨s6, hr6, hpc6, hmem6, hx31_6, hreg6⟩ :=
      step_ld_ex (by omega) hpc5 hd5 haddr2 hm2' ha2 hp2_r' (by decide)
    obtain ⟨s7, hr7, hpc7, hmem7, hx31_7, hreg7⟩ :=
      step_alu_ex (rd := .x31) (by omega) hpc6 hd6 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
    obtain ⟨s8, hr8, hpc8, hmem8, hx28_8, hreg8⟩ :=
      step_alu_ex (rd := .x28) (by omega) hpc7 hd7
        (by cases isSub <;> rfl)
        (by cases isSub <;> (rintro ⟨_, _, h⟩; cases h))
        (by cases isSub <;> exact ⟨by decide, by decide⟩)
        (by cases isSub <;> exact ⟨by simp, by simp, by simp⟩)
        (val := if isSub then s7.getReg .x28 - s7.getReg .x31 else s7.getReg .x28 + s7.getReg .x31)
        (by cases isSub <;> rfl)
        (by decide)
    have haddr1_8 : s8.getReg .x17 + signExtend12 (0 : BitVec 12) =
        BitVec.ofNat 64 (bAddr bBase k r t0) := by
      rw [hreg8 .x17 (by decide), hreg7 .x17 (by decide), hreg6 .x17 (by decide),
          hreg5 .x17 (by decide), hreg4 .x17 (by decide), haddr1]
    obtain ⟨s9, hr9, hpc9, hsd_eq, hsd_ne, hreg9⟩ :=
      step_sd_ex (by omega) hpc8 hd8 haddr1_8 hm1' ha1 hp1_w'
    obtain ⟨s10, hr10, hpc10, hmem10, hx29_10, hreg10⟩ :=
      step_alu_ex (rd := .x29) (val := s9.getReg .x29 + 1#64) (by omega) hpc9 hd9 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [sext12_one]) (by decide)
    have hjal_t : BitVec.ofNat 64 (4096 + 4 * (baseIdx + 10)) + signExtend21 (2097112 : BitVec 21) =
        BitVec.ofNat 64 (4096 + 4 * baseIdx) :=
      pc_jal_bwd (idx := baseIdx + 10) (off := 2097112) (target := baseIdx) (by decide) (by decide) (by omega) (by omega)
    obtain ⟨s11, hr11, hpc11, hmem11, hreg11⟩ :=
      step_j_ex (by omega) hpc10 hd10 hjal_t
    have hreg_keep : ∀ reg, reg ≠ .x17 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 →
        s11.getReg reg = s.getReg reg := by
      intro reg h17 h28 h29 h30 h31
      rw [hreg11 reg, hreg10 reg h29, hreg9 reg, hreg8 reg h28, hreg7 reg h31,
          hreg6 reg h31, hreg5 reg h31, hreg4 reg h28, hreg3 reg h17, hreg2 reg h30, hreg1 reg]
    have hx29_11 : s11.getReg .x29 = BitVec.ofNat 64 (t0 + 1) := by
      rw [hreg11 .x29, hx29_10, hreg9 .x29, hreg8 .x29 (by decide), hreg7 .x29 (by decide),
          hreg6 .x29 (by decide), hreg5 .x29 (by decide), hreg4 .x29 (by decide),
          hreg3 .x29 (by decide), hreg2 .x29 (by decide), hreg1 .x29, hx29, bv64_add]
    have hval_s11 : rdW s11 (bAddr bBase k r t0) =
        if isSub then rdW s (bAddr bBase k r t0) - q * rdW s (bAddr bBase k sIdx t0)
        else rdW s (bAddr bBase k r t0) + q * rdW s (bAddr bBase k sIdx t0) := by
      rw [rdW_mem_eq_of_other hmem11, rdW_mem_eq_of_other hmem10, hsd_eq, hx28_8,
          hreg7 .x28 (by decide), hreg6 .x28 (by decide), hreg5 .x28 (by decide), hx28_4,
          hx31_7, hreg6 .x16 (by decide), hreg5 .x16 (by decide), hreg4 .x16 (by decide),
          hreg3 .x16 (by decide), hreg2 .x16 (by decide), hreg1 .x16, hx16, hx31_6]
      simp only [rdW, MachineState.getMem, hmem5, hmem4, hmem3, hmem2, hmem1]
    have hother : ∀ a, a < 2 ^ 64 → a ≠ bAddr bBase k r t0 → rdW s11 a = rdW s a := by
      intro a ha hne
      rw [rdW_mem_eq_of_other hmem11, rdW_mem_eq_of_other hmem10, hsd_ne a ha hne]
      simp only [rdW, MachineState.getMem, hmem8, hmem7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]
    obtain ⟨sf, hrf, hpcf, hlc_f, hother_f, hregf⟩ :=
      ih s11 (t0 + 1) (by omega) hpc11
        (by rw [hreg_keep .x8 (by decide) (by decide) (by decide) (by decide) (by decide), hx8])
        (by rw [hreg_keep .x14 (by decide) (by decide) (by decide) (by decide) (by decide), hx14])
        (by rw [hreg_keep .x15 (by decide) (by decide) (by decide) (by decide) (by decide), hx15])
        (by rw [hreg_keep .x16 (by decide) (by decide) (by decide) (by decide) (by decide), hx16])
        hx29_11 (by omega)
    have hr_step : GuardedRunsLe regions s s11 11 12 :=
      (GuardedRunsLe.of_exact
        ((((((((((hr1.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hr5).thenDo
          hr6).thenDo hr7).thenDo hr8).thenDo hr9).thenDo hr10).thenDo hr11)).mono
        (by omega) (by cases isSub <;> simp only [Bool.false_eq_true, ite_false, ite_true, instructionCycles] <;> omega)
    refine ⟨sf, (hr_step.thenDo hrf).mono (by omega) (by omega), hpcf, ?_, ?_, ?_⟩
    · intro t h1 h2
      by_cases heq : t = t0
      · subst heq
        have hlt1 : bAddr bBase k r t < 2 ^ 64 := by unfold MEMORY_BYTES at hm1'; omega
        rw [hother_f _ hlt1 (fun t' ht1 _ => by
            unfold bAddr; intro h
            have hmod := congrArg (fun x => (x - bBase) % (8 * k)) h
            have hsimp1 : (bBase + (r * (8 * k) + 8 * t) - bBase) % (8 * k) = (8 * t) % (8 * k) := by
              rw [Nat.add_sub_cancel_left, Nat.add_comm, Nat.add_mul_mod_self_right]
            have hsimp2 : (bBase + (r * (8 * k) + 8 * t') - bBase) % (8 * k) = (8 * t') % (8 * k) := by
              rw [Nat.add_sub_cancel_left, Nat.add_comm, Nat.add_mul_mod_self_right]
            rw [hsimp1, hsimp2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
            omega), hval_s11]
      · have hgt : t0 + 1 ≤ t := by omega
        have hlt_rt : bAddr bBase k r t < 2 ^ 64 := by
          have : r * k + t < k * k := by nlinarith
          have := (hB.word this).1; unfold bAddr; unfold MEMORY_BYTES at this; linarith
        have hlt_st : bAddr bBase k sIdx t < 2 ^ 64 := by
          have : sIdx * k + t < k * k := by nlinarith
          have := (hB.word this).1; unfold bAddr; unfold MEMORY_BYTES at this; linarith
        have hne_rt : bAddr bBase k r t ≠ bAddr bBase k r t0 := by
          unfold bAddr; intro h
          have hmod := congrArg (fun x => (x - bBase) % (8 * k)) h
          have hsimp1 : (bBase + (r * (8 * k) + 8 * t) - bBase) % (8 * k) = (8 * t) % (8 * k) := by
            rw [Nat.add_sub_cancel_left, Nat.add_comm, Nat.add_mul_mod_self_right]
          have hsimp2 : (bBase + (r * (8 * k) + 8 * t0) - bBase) % (8 * k) = (8 * t0) % (8 * k) := by
            rw [Nat.add_sub_cancel_left, Nat.add_comm, Nat.add_mul_mod_self_right]
          rw [hsimp1, hsimp2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
          omega
        have hne_st : bAddr bBase k sIdx t ≠ bAddr bBase k r t0 := by
          unfold bAddr; intro h
          have hmod := congrArg (fun x => (x - bBase) % (8 * k)) h
          have hsimp1 : (bBase + (sIdx * (8 * k) + 8 * t) - bBase) % (8 * k) = (8 * t) % (8 * k) := by
            rw [Nat.add_sub_cancel_left, Nat.add_comm, Nat.add_mul_mod_self_right]
          have hsimp2 : (bBase + (r * (8 * k) + 8 * t0) - bBase) % (8 * k) = (8 * t0) % (8 * k) := by
            rw [Nat.add_sub_cancel_left, Nat.add_comm, Nat.add_mul_mod_self_right]
          rw [hsimp1, hsimp2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
          omega
        rw [hlc_f t hgt h2, hother _ hlt_rt hne_rt, hother _ hlt_st hne_st]
    · intro a ha hne
      rw [hother_f a ha (fun t h1 h2 => hne t (by omega) h2)]
      exact hother a ha (hne t0 (le_refl _) ht_lt)
    · intro reg h17 h28 h29 h30 h31
      exact (hregf reg h17 h28 h29 h30 h31).trans (hreg_keep reg h17 h28 h29 h30 h31)

end LoopHelpers

/-! ## 4. Primal & Dual Euclid Insertion (`1813..1904` and `2627..2718`) -/

section EuclidInsertion

/-- Signed 64-bit linear combination exactness when the integer result fits in `[-2^63, 2^63)`. -/
theorem bv64_add_mul_toInt {a q b : BitVec 64}
    (hlo : -(2 ^ 63 : ℤ) ≤ a.toInt + q.toInt * b.toInt)
    (hhi : a.toInt + q.toInt * b.toInt < 2 ^ 63) :
    (a + q * b).toInt = a.toInt + q.toInt * b.toInt := by
  rw [BitVec.toInt_add, BitVec.toInt_mul]
  have hmod : (a.toInt + (q.toInt * b.toInt).bmod (2 ^ 64)).bmod (2 ^ 64) =
      (a.toInt + q.toInt * b.toInt).bmod (2 ^ 64) := by
    have heq : (a.toInt + (q.toInt * b.toInt).bmod (2 ^ 64)) % ((2 ^ 64 : ℕ) : ℤ) =
        (a.toInt + q.toInt * b.toInt) % ((2 ^ 64 : ℕ) : ℤ) := by
      rw [Int.add_emod, Int.bmod_emod, ← Int.add_emod]
    rw [Int.bmod_def]
    conv_rhs => rw [Int.bmod_def]
    rw [heq]
  rw [hmod, Int.bmod_eq_of_le (by omega) (by omega)]

/-- Signed 64-bit subtraction-product exactness when the integer result fits in `[-2^63, 2^63)`. -/
theorem bv64_sub_mul_toInt {a q b : BitVec 64}
    (hlo : -(2 ^ 63 : ℤ) ≤ a.toInt - q.toInt * b.toInt)
    (hhi : a.toInt - q.toInt * b.toInt < 2 ^ 63) :
    (a - q * b).toInt = a.toInt - q.toInt * b.toInt := by
  rw [BitVec.toInt_sub, BitVec.toInt_mul]
  have hmod : (a.toInt - (q.toInt * b.toInt).bmod (2 ^ 64)).bmod (2 ^ 64) =
      (a.toInt - q.toInt * b.toInt).bmod (2 ^ 64) := by
    have heq : (a.toInt - (q.toInt * b.toInt).bmod (2 ^ 64)) % ((2 ^ 64 : ℕ) : ℤ) =
        (a.toInt - q.toInt * b.toInt) % ((2 ^ 64 : ℕ) : ℤ) := by
      rw [Int.sub_emod, Int.bmod_emod, ← Int.sub_emod]
    rw [Int.bmod_def]
    conv_rhs => rw [Int.bmod_def]
    rw [heq]
  rw [hmod, Int.bmod_eq_of_le (by omega) (by omega)]

/-- Helper: `BitVec.toInt` of `b == 0#64` check. -/
theorem bv64_eq_zero_iff_toInt (x : BitVec 64) : (x == 0#64) = true ↔ x.toInt = 0 := by
  constructor
  · intro h; have : x = 0#64 := eq_of_beq h; simp [this]
  · intro h
    have : x = 0#64 := BitVec.eq_of_toInt_eq (by simpa using h)
    simp [this]

/-- Helper: `readB` after `run_row_swap_loop` (starting at `t0 = 0`) equals
`rowTr B (swapMat r sIdx)`. -/
theorem readB_after_row_swap {s s' : State} {bBase k r sIdx : Nat}
    (hr : r < k) (hsIdx : sIdx < k) (hrs : r ≠ sIdx)
    (hB_lt : ∀ i t, i < k → t < k → bAddr bBase k i t < 2 ^ 64)
    (hsw : ∀ t, 0 ≤ t → t < k →
      rdW s' (bAddr bBase k r t) = rdW s (bAddr bBase k sIdx t) ∧
      rdW s' (bAddr bBase k sIdx t) = rdW s (bAddr bBase k r t))
    (hother : ∀ a, a < 2 ^ 64 →
      (∀ t, 0 ≤ t → t < k → a ≠ bAddr bBase k r t ∧ a ≠ bAddr bBase k sIdx t) →
      rdW s' a = rdW s a) :
    readB s' bBase k = rowTr (readB s bBase k) (swapMat ⟨r, hr⟩ ⟨sIdx, hsIdx⟩) := by
  rw [rowTr_swapMat]
  funext i col
  unfold readB rowSwap
  by_cases hir : i = ⟨r, hr⟩
  · subst hir; simp only [ite_true, Equiv.swap_apply_left]
    exact congrArg BitVec.toInt (hsw col.val (Nat.zero_le _) col.isLt).1
  · by_cases his : i = ⟨sIdx, hsIdx⟩
    · subst his; simp only [ite_eq_right hir, ite_true, Equiv.swap_apply_right]
      exact congrArg BitVec.toInt (hsw col.val (Nat.zero_le _) col.isLt).2
    · simp only [ite_eq_right hir, ite_eq_right his, Equiv.swap_apply_of_ne_of_ne hir his]
      have hne_addr : ∀ t, t < k →
          bAddr bBase k i.val col.val ≠ bAddr bBase k r t ∧
          bAddr bBase k i.val col.val ≠ bAddr bBase k sIdx t := by
        intro t ht
        constructor <;> (
          unfold bAddr; intro h
          have hdiv := congrArg (fun x => (x - bBase) / (8 * k)) h
          have hd1 : (bBase + (i.val * (8 * k) + 8 * col.val) - bBase) / (8 * k) = i.val := by
            rw [Nat.add_sub_cancel_left, show i.val * (8 * k) = (8 * k) * i.val by ring, Nat.mul_add_div (by omega)]
            rw [Nat.div_eq_of_lt (by have := col.isLt; omega)]; omega
          have hd2 : ∀ row, (bBase + (row * (8 * k) + 8 * t) - bBase) / (8 * k) = row := by
            intro row
            rw [Nat.add_sub_cancel_left, show row * (8 * k) = (8 * k) * row by ring, Nat.mul_add_div (by omega)]
            rw [Nat.div_eq_of_lt (by omega)]; omega
          rw [hd1, hd2] at hdiv
          first | exact hir (Fin.ext hdiv) | exact his (Fin.ext hdiv))
      exact congrArg BitVec.toInt
        (hother _ (hB_lt i.val col.val i.isLt col.isLt) (fun t _ ht => hne_addr t ht))

/-- Helper: `readB` after `run_row_lincomb_loop` (`t0 = 0`) equals
`rowTr B (Matrix.transvection sIdx r (if isSub then -q.toInt else q.toInt))`. -/
theorem readB_after_row_lincomb {s s' : State} {bBase k r sIdx : Nat}
    {isSub : Bool} {q : BitVec 64}
    (hr : r < k) (hsIdx : sIdx < k) (hrs : r ≠ sIdx)
    (hB_lt : ∀ i t, i < k → t < k → bAddr bBase k i t < 2 ^ 64)
    (hfit : ∀ t, t < k →
      let v := (rdW s (bAddr bBase k r t)).toInt +
        (if isSub then -q.toInt else q.toInt) * (rdW s (bAddr bBase k sIdx t)).toInt;
      -(2 ^ 63 : ℤ) ≤ v ∧ v < 2 ^ 63)
    (hlc : ∀ t, 0 ≤ t → t < k →
      rdW s' (bAddr bBase k r t) =
        if isSub then rdW s (bAddr bBase k r t) - q * rdW s (bAddr bBase k sIdx t)
        else rdW s (bAddr bBase k r t) + q * rdW s (bAddr bBase k sIdx t))
    (hother : ∀ a, a < 2 ^ 64 →
      (∀ t, 0 ≤ t → t < k → a ≠ bAddr bBase k r t) →
      rdW s' a = rdW s a) :
    readB s' bBase k =
      rowTr (readB s bBase k)
        (Matrix.transvection ⟨sIdx, hsIdx⟩ ⟨r, hr⟩ (if isSub then -q.toInt else q.toInt)) := by
  have hfin_ne : (⟨r, hr⟩ : Fin k) ≠ ⟨sIdx, hsIdx⟩ := fun h => hrs (congrArg Fin.val h)
  rw [rowTr_transvection _ hfin_ne]
  funext i col
  unfold readB
  by_cases hir : i = ⟨r, hr⟩
  · subst hir; simp only [ite_true]
    rw [hlc col.val (Nat.zero_le _) col.isLt]
    have hf := hfit col.val col.isLt
    cases isSub
    · simp only [Bool.false_eq_true, ↓reduceIte] at hf ⊢
      exact bv64_add_mul_toInt hf.1 hf.2
    · simp only [↓reduceIte] at hf ⊢
      have := bv64_sub_mul_toInt (a := rdW s (bAddr bBase k r col.val)) (q := q)
        (b := rdW s (bAddr bBase k sIdx col.val)) (by linarith [hf.1]) (by linarith [hf.2])
      rw [this]; ring
  · simp only [if_neg hir]
    have hne_addr : ∀ t, t < k → bAddr bBase k i.val col.val ≠ bAddr bBase k r t := by
      intro t ht
      unfold bAddr; intro h
      have hdiv := congrArg (fun x => (x - bBase) / (8 * k)) h
      have hd1 : (bBase + (i.val * (8 * k) + 8 * col.val) - bBase) / (8 * k) = i.val := by
        rw [Nat.add_sub_cancel_left, show i.val * (8 * k) = (8 * k) * i.val by ring, Nat.mul_add_div (by omega)]
        rw [Nat.div_eq_of_lt (by have := col.isLt; omega)]; omega
      have hd2 : (bBase + (r * (8 * k) + 8 * t) - bBase) / (8 * k) = r := by
        rw [Nat.add_sub_cancel_left, show r * (8 * k) = (8 * k) * r by ring, Nat.mul_add_div (by omega)]
        rw [Nat.div_eq_of_lt (by omega)]; omega
      rw [hd1, hd2] at hdiv
      exact hir (Fin.ext hdiv)
    exact congrArg BitVec.toInt
      (hother _ (hB_lt i.val col.val i.isLt col.isLt) (fun t _ ht => hne_addr t ht))

/-- Inner-GCD Lyapunov helper (`#224`/`#225`): for a truncated-division step
`q = w.tdiv u`, `r = w - q * u` with `u ≠ 0` and `w ≠ 0`, the update `(u, w; R, S) ↦ (u, r; R + q*S, S)`
preserves `Φ = |u|·|R| + |w|·|S|` and bounds `|R + q*S|, |S| ≤ Φ`. -/
private theorem euclid_lyapunov_add {u w R S q r : ℤ} {Φ : Nat}
    (hu : u ≠ 0) (hw : w ≠ 0) (hq : q = w.tdiv u) (hr : r = w - q * u)
    (hΦ : u.natAbs * R.natAbs + w.natAbs * S.natAbs ≤ Φ) :
    u.natAbs * (R + q * S).natAbs + r.natAbs * S.natAbs ≤ Φ ∧
    (R + q * S).natAbs ≤ Φ ∧ S.natAbs ≤ Φ := by
  have hu_pos : 1 ≤ u.natAbs := Int.natAbs_pos.mpr hu
  have hw_pos : 1 ≤ w.natAbs := Int.natAbs_pos.mpr hw
  have hrmod : r = w.tmod u := by
    have h := Int.mul_tdiv_add_tmod w u
    rw [hq] at hr; linarith
  have hnat : q.natAbs * u.natAbs + r.natAbs = w.natAbs := by
    rw [hq, hrmod, Int.natAbs_tdiv, Int.natAbs_tmod, mul_comm]
    exact Nat.div_add_mod w.natAbs u.natAbs
  have htri : (R + q * S).natAbs ≤ R.natAbs + q.natAbs * S.natAbs := by
    calc (R + q * S).natAbs ≤ R.natAbs + (q * S).natAbs := Int.natAbs_add_le _ _
      _ = R.natAbs + q.natAbs * S.natAbs := by rw [Int.natAbs_mul]
  have hsum : u.natAbs * (R + q * S).natAbs + r.natAbs * S.natAbs ≤ Φ := by
    calc u.natAbs * (R + q * S).natAbs + r.natAbs * S.natAbs
        ≤ u.natAbs * (R.natAbs + q.natAbs * S.natAbs) + r.natAbs * S.natAbs :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ htri) _
      _ = u.natAbs * R.natAbs + (q.natAbs * u.natAbs + r.natAbs) * S.natAbs := by ring
      _ = u.natAbs * R.natAbs + w.natAbs * S.natAbs := by rw [hnat]
      _ ≤ Φ := hΦ
  have hR' : (R + q * S).natAbs ≤ Φ := by
    have : 1 * (R + q * S).natAbs ≤ u.natAbs * (R + q * S).natAbs := Nat.mul_le_mul_right _ hu_pos
    omega
  have hS' : S.natAbs ≤ Φ := by
    have : 1 * S.natAbs ≤ w.natAbs * S.natAbs := Nat.mul_le_mul_right _ hw_pos
    omega
  exact ⟨hsum, hR', hS'⟩

/-- Logarithmic fuel for the 2-row Euclidean GCD loop: strictly decreases at every recursive call. -/
def euclidFuel (u w : BitVec 64) : Nat :=
  2 * (u.toInt.natAbs * w.toInt.natAbs).log2 + if w.toInt.natAbs < u.toInt.natAbs then 2 else 1

/-- Explicit cycle bound for a single 2-row GCD step (`run_peu_gcd` / `run_deu_gcd`). -/
def cEuclidGcd (k : Nat) : Nat := 250 * (20 + 24 * k)

/-- Explicit cycle bound for `primal_euclid_insert` on dimension `k`, window size `d = c - a`. -/
def cPrimalEuclid (k d : Nat) : Nat := 16 + 14 * d + d * (30 + cEuclidGcd k)

private theorem euclidFuel_lt_250 {u w : BitVec 64}
    (hu : |u.toInt| < 2 ^ 62) (hw : |w.toInt| < 2 ^ 62) :
    euclidFuel u w + 1 ≤ 250 := by
  have huN : u.toInt.natAbs < 2 ^ 62 := by
    rw [← Int.ofNat_lt, Int.natCast_natAbs]; exact_mod_cast hu
  have hwN : w.toInt.natAbs < 2 ^ 62 := by
    rw [← Int.ofNat_lt, Int.natCast_natAbs]; exact_mod_cast hw
  have hprod : u.toInt.natAbs * w.toInt.natAbs < 2 ^ 124 := by
    calc u.toInt.natAbs * w.toInt.natAbs
        < 2 ^ 62 * 2 ^ 62 := Nat.mul_lt_mul_of_lt_of_lt huN hwN
      _ = 2 ^ 124 := by norm_num
  have hlog : (u.toInt.natAbs * w.toInt.natAbs).log2 < 124 := by
    by_cases hp : u.toInt.natAbs * w.toInt.natAbs = 0
    · rw [hp]; decide
    · exact (Nat.log2_lt hp).mpr hprod
  unfold euclidFuel
  split_ifs <;> omega

private theorem euclidFuel_step {a b r : Nat} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hrmod : r = b % a) :
    2 * (r * a).log2 + (if a < r then 2 else 1) <
    2 * (a * b).log2 + (if b < a then 2 else 1) := by
  have hr_lt : r < a := by rw [hrmod]; exact Nat.mod_lt b ha
  rw [if_neg (by omega : ¬a < r)]
  by_cases hba : b < a
  · rw [if_pos hba]
    have hreq : r = b := by rw [hrmod]; exact Nat.mod_eq_of_lt hba
    rw [hreq, Nat.mul_comm b a]
    omega
  · rw [if_neg hba]
    have hq_pos : 1 ≤ b / a := Nat.div_pos (by omega) ha
    have hdiv_add : a * (b / a) + r = b := by rw [hrmod]; exact Nat.div_add_mod b a
    have h2r : 2 * r < b := by
      have ha_le : a ≤ a * (b / a) := Nat.le_mul_of_pos_right a hq_pos
      omega
    have hmul_le : 2 * (r * a) ≤ a * b := by nlinarith
    have hra_pos : r * a ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have hpow : 2 ^ ((r * a).log2 + 1) ≤ a * b := by
      rw [pow_succ', Nat.mul_comm 2]
      have h1 : 2 ^ (r * a).log2 ≤ r * a := Nat.log2_self_le hra_pos
      nlinarith
    have hlog_le : (r * a).log2 + 1 ≤ (a * b).log2 :=
      (Nat.le_log2 (Nat.mul_ne_zero (by omega) (by omega))).mpr hpow
    omega

private theorem tv_swap_mul_apply {k : Nat} {f1 f2 : Fin k} (hne : f1 ≠ f2) (q : ℤ)
    (U2 : Matrix (Fin k) (Fin k) ℤ) (col : Fin k) :
    ((Matrix.transvection f2 f1 q * swapMat f1 f2) * U2) f1 col = U2 f2 col ∧
    ((Matrix.transvection f2 f1 q * swapMat f1 f2) * U2) f2 col =
      U2 f1 col + q * U2 f2 col := by
  have hrow1 : ∀ t : Fin k, (Matrix.transvection f2 f1 q * swapMat f1 f2) f1 t =
      if t = f2 then 1 else 0 := by
    intro t
    simp only [Matrix.mul_apply, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply, swapMat, Matrix.of_apply, hne.symm, false_and, ↓reduceIte, add_zero]
    rw [Finset.sum_eq_single f1]
    · simp only [↓reduceIte, one_mul]
      by_cases ht : t = f2
      · subst ht; simp [Equiv.swap_apply_right]
      · have hne' : f1 ≠ Equiv.swap f1 f2 t := by
          intro h
          have := congrArg (Equiv.swap f1 f2) h
          rw [Equiv.swap_apply_left, Equiv.swap_apply_self] at this
          exact ht this.symm
        simp [ht, hne']
    · intro s _ hs; simp [hs.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrow2 : ∀ t : Fin k, (Matrix.transvection f2 f1 q * swapMat f1 f2) f2 t =
      (if t = f1 then 1 else 0) + q * (if t = f2 then 1 else 0) := by
    intro t
    simp only [Matrix.mul_apply, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply, swapMat, Matrix.of_apply, true_and]
    rw [Finset.sum_eq_add f1 f2 hne]
    · have h1 : (if f1 = Equiv.swap f1 f2 t then (1 : ℤ) else 0) = if t = f2 then 1 else 0 := by
        by_cases ht : t = f2
        · subst ht; simp [Equiv.swap_apply_right]
        · have hne' : f1 ≠ Equiv.swap f1 f2 t := by
            intro h; have := congrArg (Equiv.swap f1 f2) h
            rw [Equiv.swap_apply_left, Equiv.swap_apply_self] at this; exact ht this.symm
          simp [ht, hne']
      have h2 : (if f2 = Equiv.swap f1 f2 t then (1 : ℤ) else 0) = if t = f1 then 1 else 0 := by
        by_cases ht : t = f1
        · subst ht; simp [Equiv.swap_apply_left]
        · have hne' : f2 ≠ Equiv.swap f1 f2 t := by
            intro h; have := congrArg (Equiv.swap f1 f2) h
            rw [Equiv.swap_apply_right, Equiv.swap_apply_self] at this; exact ht this.symm
          simp [ht, hne']
      simp only [hne, hne.symm, ↓reduceIte, zero_add, add_zero, h1, h2]; ring
    · intro s _ ⟨hs1, hs2⟩
      simp only [hs1.symm, hs2.symm, ↓reduceIte, add_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  constructor
  · simp only [Matrix.mul_apply, hrow1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  · simp only [Matrix.mul_apply, hrow2, add_mul, mul_assoc, Finset.sum_add_distrib,
      ← Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem tv_swap_mul_zero_outside {k : ℕ} {f1 f2 : Fin k} (hne : f1 ≠ f2) (q : ℤ)
    (U2 : Matrix (Fin k) (Fin k) ℤ)
    (hU2 : ∀ t col : Fin k, t ≠ f1 → t ≠ f2 → (col = f1 ∨ col = f2) → U2 t col = 0) :
    ∀ t col : Fin k, t ≠ f1 → t ≠ f2 → (col = f1 ∨ col = f2) →
      ((Matrix.transvection f2 f1 q * swapMat f1 f2) * U2) t col = 0 := by
  intro t col ht1 ht2 hcol
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  have h1 : (Matrix.transvection f2 f1 q * swapMat f1 f2) t s = if s = t then 1 else 0 := by
    rw [Matrix.mul_apply]
    have hrow : ∀ r : Fin k, Matrix.transvection f2 f1 q t r = if r = t then 1 else 0 := by
      intro r
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
        ht2.symm, false_and, ↓reduceIte, add_zero, eq_comm]
    simp only [hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      swapMat, Matrix.of_apply]
    by_cases hst : s = t
    · subst hst; simp [Equiv.swap_apply_of_ne_of_ne ht1 ht2]
    · have hne' : t ≠ Equiv.swap f1 f2 s := by
        intro h
        have := congrArg (Equiv.swap f1 f2) h
        rw [Equiv.swap_apply_of_ne_of_ne ht1 ht2, Equiv.swap_apply_self] at this
        exact hst this.symm
      simp [hst, hne']
  rw [h1]
  by_cases hst : s = t
  · subst hst; simp [hU2 s col ht1 ht2 hcol]
  · simp [hst]

/-- Witness of the exact per-step subtractive-Euclid `U1` column bounds along a primal Euclid chain. -/
inductive PrimalEuclidColBnd (k a : ℕ) :
    ℕ → (Fin k → Fin k → ℤ) → (Fin k → Fin k → ℤ) → (ℕ → ℤ) → Prop
  | base (B : Fin k → Fin k → ℤ) (x : ℕ → ℤ) :
      PrimalEuclidColBnd k a a B B x
  | step {j : ℕ} (haj : a < j) (hjk : j < k)
      {B B' : Fin k → Fin k → ℤ} {x x' : ℕ → ℤ}
      (U1 : Matrix (Fin k) (Fin k) ℤ)
      (hU1 : IsWindowUnimodular k (j - 1) (j + 1) U1)
      (g1 : ℤ)
      (hinv : ∀ col : Fin k,
        g1 * rowTr B U1 ⟨j - 1, by omega⟩ col =
          x (j - 1) * B ⟨j - 1, by omega⟩ col + x j * B ⟨j, hjk⟩ col)
      (hgcd : g1.natAbs = Nat.gcd (x (j - 1)).natAbs (x j).natAbs)
      (hw0 : x j = 0 → U1 = 1)
      (hu0 : x (j - 1) = 0 → x j ≠ 0 → U1 = swapMat ⟨j - 1, by omega⟩ ⟨j, hjk⟩)
      (hnz : x (j - 1) ≠ 0 → x j ≠ 0 →
        g1.natAbs * (U1 ⟨j - 1, by omega⟩ ⟨j, hjk⟩).natAbs ≤ (x (j - 1)).natAbs ∧
        g1.natAbs * (U1 ⟨j, hjk⟩ ⟨j, hjk⟩).natAbs ≤ (x j).natAbs)
      (hzero_j : ∀ t : Fin k, t ≠ ⟨j - 1, by omega⟩ → t ≠ ⟨j, hjk⟩ → U1 t ⟨j, hjk⟩ = 0)
      (hx'_eq : x' (j - 1) = g1)
      (hx'_oth : ∀ t, a ≤ t → t < j - 1 → x' t = x t)
      (hrest : PrimalEuclidColBnd k a (j - 1) (rowTr B U1) B' x') :
      PrimalEuclidColBnd k a j B B' x

theorem PrimalEuclidColBnd.congr_x {k a j : ℕ} {B B' : Fin k → Fin k → ℤ} {x1 x2 : ℕ → ℤ}
    (hc : PrimalEuclidColBnd k a j B B' x1)
    (heq : ∀ t, a ≤ t → t ≤ j → x1 t = x2 t) :
    PrimalEuclidColBnd k a j B B' x2 := by
  cases hc with
  | base _ _ => exact PrimalEuclidColBnd.base _ _
  | step haj hjk U1 hU1 g1 hinv hgcd hw0 hu0 hnz hzero_j hx'_eq hx'_oth hrest =>
    have h1 := heq (j - 1) (by omega) (by omega)
    have h2 := heq j (by omega) (le_refl _)
    exact PrimalEuclidColBnd.step haj hjk U1 hU1 g1
      (fun col => by rw [← h1, ← h2]; exact hinv col)
      (by rw [← h1, ← h2]; exact hgcd)
      (by rw [← h2]; exact hw0)
      (by rw [← h1, ← h2]; exact hu0)
      (by rw [← h1, ← h2]; exact hnz)
      hzero_j
      hx'_eq
      (fun t ht1 ht2 => (hx'_oth t ht1 ht2).trans (heq t ht1 (by omega)))
      hrest

/-- Witness of the exact per-step subtractive-Euclid `U1` column bounds along a dual Euclid chain. -/
inductive DualEuclidColBnd (k a c : ℕ) :
    ℕ → (Fin k → Fin k → ℤ) → (Fin k → Fin k → ℤ) → (ℕ → ℤ) → Prop
  | base (B : Fin k → Fin k → ℤ) (y : ℕ → ℤ) :
      DualEuclidColBnd k a c (c - 1) B B y
  | step {j : ℕ} (haj : a ≤ j) (hj1c : j + 1 < c) (hck : c ≤ k)
      {B B' : Fin k → Fin k → ℤ} {y y' : ℕ → ℤ}
      (U1 : Matrix (Fin k) (Fin k) ℤ)
      (hU1 : IsWindowUnimodular k j (j + 2) U1)
      (g1 : ℤ)
      (hgcd : g1.natAbs = Nat.gcd (y j).natAbs (y (j + 1)).natAbs)
      (hcol_j : (U1 ⟨j, by omega⟩ ⟨j, by omega⟩).natAbs ≤ max 1 (y (j + 1)).natAbs ∧
        (U1 ⟨j + 1, by omega⟩ ⟨j, by omega⟩).natAbs ≤ max 1 (y j).natAbs)
      (hcol_j1 : 2 * (U1 ⟨j, by omega⟩ ⟨j + 1, by omega⟩).natAbs ≤ max 2 (y (j + 1)).natAbs ∧
        2 * (U1 ⟨j + 1, by omega⟩ ⟨j + 1, by omega⟩).natAbs ≤ max 2 (y j).natAbs)
      (hzero_j : ∀ t : Fin k, t ≠ ⟨j, by omega⟩ → t ≠ ⟨j + 1, by omega⟩ → U1 t ⟨j, by omega⟩ = 0)
      (hzero_j1 : ∀ t : Fin k, t ≠ ⟨j, by omega⟩ → t ≠ ⟨j + 1, by omega⟩ → U1 t ⟨j + 1, by omega⟩ = 0)
      (hy'_eq : y' (j + 1) = g1)
      (hy'_oth : ∀ t, j + 1 < t → t < c → y' t = y t)
      (hrest : DualEuclidColBnd k a c (j + 1) (rowTr B U1) B' y') :
      DualEuclidColBnd k a c j B B' y

theorem DualEuclidColBnd.congr_y {k a c j : ℕ} {B B' : Fin k → Fin k → ℤ} {y1 y2 : ℕ → ℤ}
    (hc : DualEuclidColBnd k a c j B B' y1)
    (heq : ∀ t, j ≤ t → t < c → y1 t = y2 t) :
    DualEuclidColBnd k a c j B B' y2 := by
  cases hc with
  | base _ _ => exact DualEuclidColBnd.base _ _
  | step haj hj1c hck U1 hU1 g1 hgcd hcol_j hcol_j1 hzero_j hzero_j1 hy'_eq hy'_oth hrest =>
    have h1 := heq j (le_refl _) (by omega)
    have h2 := heq (j + 1) (by omega) hj1c
    exact DualEuclidColBnd.step haj hj1c hck U1 hU1 g1
      (by rw [← h1, ← h2]; exact hgcd)
      (by rw [← h1, ← h2]; exact hcol_j)
      (by rw [← h1, ← h2]; exact hcol_j1)
      hzero_j
      hzero_j1
      hy'_eq
      (fun t ht1 ht2 => (hy'_oth t ht1 ht2).trans (heq t (by omega) ht2))
      hrest

set_option maxHeartbeats 800000 in
/-- Inner primal GCD loop (`1848..1894`):
given `x11 = u`, `x13 = w`, `x14 = bBase + (j-1)*(8*k)`, `x15 = bBase + j*(8*k)`,
reduces `(u, w)` to `(g, 0)` with `g.natAbs = Nat.gcd u.natAbs w.natAbs`, applying
window-unimodular row operations on `{j - 1, j}` preserving `u * B[j-1] + w * B[j]`. -/
theorem run_peu_gcd {regions : MemoryRegions}
    {k a c j bBase : Nat}
    (haj : a + 1 ≤ j) (hjc : j < c) (hck : c ≤ k) (hk_lt : k < 2 ^ 61)
    (hB : BufOk regions bBase (k * k) true) (hb8 : bBase % 8 = 0)
    (s : State) (u w : BitVec 64)
    (hu_bnd : |u.toInt| < 2 ^ 62) (hw_bnd : |w.toInt| < 2 ^ 62)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1848))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx11 : s.getReg .x11 = u)
    (hx13 : s.getReg .x13 = w)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 (bBase + (j - 1) * (8 * k)))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (bBase + j * (8 * k)))
    (Φ : Nat) (hΦ_lt : Φ < 2 ^ 63)
    (hΦ0 : ∀ t : Fin k,
      u.toInt.natAbs * (readB s bBase k ⟨j - 1, by omega⟩ t).natAbs +
      w.toInt.natAbs * (readB s bBase k ⟨j, by omega⟩ t).natAbs ≤ Φ)
    (hR0 : ∀ t : Fin k, (readB s bBase k ⟨j - 1, by omega⟩ t).natAbs ≤ Φ)
    (hS0 : ∀ t : Fin k, (readB s bBase k ⟨j, by omega⟩ t).natAbs ≤ Φ) :
    ∃ (sf : State) (g : BitVec 64) (U : Matrix (Fin k) (Fin k) ℤ),
      GuardedRunsLe regions s sf ((euclidFuel u w + 1) * (20 + 24 * k))
        ((euclidFuel u w + 1) * (20 + 24 * k)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1894) ∧
      sf.getReg .x11 = g ∧
      g.toInt.natAbs = Nat.gcd u.toInt.natAbs w.toInt.natAbs ∧
      (g.toInt = 0 → U = 1) ∧
      IsWindowUnimodular k a c U ∧
      readB sf bBase k = rowTr (readB s bBase k) U ∧
      (∀ col : Fin k,
        g.toInt * readB sf bBase k ⟨j - 1, by omega⟩ col =
          u.toInt * readB s bBase k ⟨j - 1, by omega⟩ col +
          w.toInt * readB s bBase k ⟨j, by omega⟩ col) ∧
      (∀ t : Fin k,
        (readB sf bBase k ⟨j - 1, by omega⟩ t).natAbs ≤ Φ ∧
        (readB sf bBase k ⟨j, by omega⟩ t).natAbs ≤ Φ) ∧
      (∀ i col : Fin k, i ≠ ⟨j - 1, by omega⟩ → i ≠ ⟨j, by omega⟩ →
        readB sf bBase k i col = readB s bBase k i col) ∧
      (∀ addr, addr < 2 ^ 64 →
        ¬(bBase ≤ addr ∧ addr < bBase + 8 * k * k) →
        rdW sf addr = rdW s addr) ∧
      (∀ reg, reg ≠ .x11 → reg ≠ .x13 → reg ≠ .x16 → reg ≠ .x17 →
        reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 →
        sf.getReg reg = s.getReg reg) ∧
      ((w.toInt = 0 → U = 1) ∧
       (u.toInt = 0 → w.toInt ≠ 0 → U = swapMat ⟨j - 1, by omega⟩ ⟨j, by omega⟩) ∧
       (u.toInt ≠ 0 → w.toInt ≠ 0 →
         g.toInt.natAbs * (U ⟨j - 1, by omega⟩ ⟨j, by omega⟩).natAbs ≤ u.toInt.natAbs ∧
         g.toInt.natAbs * (U ⟨j, by omega⟩ ⟨j, by omega⟩).natAbs ≤ w.toInt.natAbs) ∧
       (∀ t col : Fin k, t ≠ ⟨j - 1, by omega⟩ → t ≠ ⟨j, by omega⟩ →
         (col = ⟨j - 1, by omega⟩ ∨ col = ⟨j, by omega⟩) → U t col = 0)) := by
  have hj1_lt : j - 1 < k := by omega
  have hj_lt : j < k := by omega
  have hrs : j - 1 ≠ j := by omega
  have hB_lt : ∀ i t, i < k → t < k → bAddr bBase k i t < 2 ^ 64 := by
    intro i t hi ht
    have hidx : i * k + t < k * k := by nlinarith
    have hm := (hB.word hidx).1
    unfold bAddr; unfold MEMORY_BYTES at hm; linarith
  have hfin_j1 : a ≤ (⟨j - 1, hj1_lt⟩ : Fin k).val ∧ (⟨j - 1, hj1_lt⟩ : Fin k).val < c :=
    ⟨by dsimp; omega, by dsimp; omega⟩
  have hfin_j : a ≤ (⟨j, hj_lt⟩ : Fin k).val ∧ (⟨j, hj_lt⟩ : Fin k).val < c :=
    ⟨by dsimp; omega, by dsimp; omega⟩
  have hfin_ne : (⟨j - 1, hj1_lt⟩ : Fin k) ≠ ⟨j, hj_lt⟩ := by intro h; exact hrs (congrArg Fin.val h)
  induction hmeas : 2 * u.toInt.natAbs + w.toInt.natAbs using Nat.strong_induction_on generalizing s u w with
  | _ meas ih =>
    by_cases hw0 : w.toInt = 0
    · -- Exit at `1848: BEQ x13, x0, +184` → `1894`
      have hbr_t : BitVec.ofNat 64 (4096 + 4 * 1848) + signExtend13 (184 : BitVec 13) =
          BitVec.ofNat 64 (4096 + 4 * 1894) :=
        pc_branch_fwd (idx := 1848) (off := 184) (target := 1894) (by decide) (by omega)
      have hbeq : (s.getReg .x13 == 0#64) = true := by
        rw [hx13]; exact (bv64_eq_zero_iff_toInt w).mpr hw0
      obtain ⟨s1, hr1, hpc1, hmem1, hreg1⟩ :=
        step_br_simple (regions := regions) (by omega) hpc dec_1848
          (by dsimp only [execInstrBr]; rw [show s.getReg .x0 = 0#64 from rfl, hbeq, hpc, hbr_t]; rfl)
      refine ⟨s1, u, 1, (GuardedRunsLe.of_exact hr1).mono (by nlinarith) (by nlinarith), hpc1,
        by rw [hreg1 .x11, hx11],
        by rw [hw0]; simp,
        fun _ => rfl,
        IsWindowUnimodular.one k a c,
        by funext r col; simp only [rowTr, Matrix.one_apply, ite_mul, one_mul, zero_mul,
             Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
             readB, rdW, MachineState.getMem, hmem1],
        by intro col; simp [hw0, readB, rdW, MachineState.getMem, hmem1],
        by intro t; simp only [readB, rdW, MachineState.getMem, hmem1]; exact ⟨hR0 t, hS0 t⟩,
        by intro i col _ _; simp [readB, rdW, MachineState.getMem, hmem1],
        by intro addr _ _; exact rdW_mem_eq_of_other hmem1,
        fun reg _ _ _ _ _ _ _ _ => hreg1 reg,
        ⟨fun _ => rfl, fun _ hw => absurd hw0 hw, fun _ hw => absurd hw0 hw,
         fun t col ht1 ht2 hcol => by
           rcases hcol with rfl | rfl <;> simp [Matrix.one_apply, ht1, ht2]⟩⟩
    · -- `w ≠ 0`: fall through `1848`
      have hbeq_f : (s.getReg .x13 == 0#64) = false := by
        rw [hx13]; cases h : (w == 0#64)
        · rfl
        · exact absurd ((bv64_eq_zero_iff_toInt w).mp h) hw0
      obtain ⟨s1, hr1, hpc1, hmem1, hreg1⟩ :=
        step_br_simple (regions := regions) (by omega) hpc dec_1848
          (by dsimp only [execInstrBr]; rw [show s.getReg .x0 = 0#64 from rfl, hbeq_f, hpc, pc_add4]; rfl)
      by_cases hu0 : u.toInt = 0
      · -- `u == 0`: swap `(u, w)` and rows `j-1, j`, exit to `1894` (`peu_sw0`)
        have hbne_f : (s1.getReg .x11 != 0#64) = false := by
          rw [hreg1 .x11, hx11]
          have : u = 0#64 := BitVec.eq_of_toInt_eq (by simpa using hu0)
          simp [this]
        obtain ⟨s2, hr2, hpc2, hmem2, hreg2⟩ :=
          step_br_simple (regions := regions) (by omega) hpc1 dec_1849
            (by dsimp only [execInstrBr]; rw [show s1.getReg .x0 = 0#64 from rfl, hbne_f, hpc1, pc_add4]; rfl)
        obtain ⟨s3, hr3, hpc3, hmem3, hx11_3, hreg3⟩ :=
          step_alu_ex (regions := regions) (s := s2) (rd := .x11) (val := s2.getReg .x13) (by omega) hpc2 dec_1850
            rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
            (by dsimp only [execInstrBr]; rw [sext12_zero, BitVec.add_zero]) (by decide)
        obtain ⟨s4, hr4, hpc4, hmem4, hx13_4, hreg4⟩ :=
          step_alu_ex (regions := regions) (s := s3) (rd := .x13) (val := 0#64) (by omega) hpc3 dec_1851
            rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
            (by dsimp only [execInstrBr]; rw [show s3.getReg .x0 = 0#64 from rfl, sext12_zero, BitVec.add_zero]) (by decide)
        obtain ⟨s5, hr5, hpc5, hmem5, hx29_5, hreg5⟩ :=
          step_alu_ex (regions := regions) (s := s4) (rd := .x29) (val := 0#64) (by omega) hpc4 dec_1852
            rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
            (by dsimp only [execInstrBr]; rw [show s4.getReg .x0 = 0#64 from rfl, sext12_zero, BitVec.add_zero]) (by decide)
        have hbr_sw0 : BitVec.ofNat 64 (4096 + 4 * 1853) + signExtend13 (164 : BitVec 13) =
            BitVec.ofNat 64 (4096 + 4 * 1894) :=
          pc_branch_fwd (idx := 1853) (off := 164) (target := 1894) (by decide) (by omega)
        obtain ⟨sf, hrf, hpcf, hsw_f, hother_f, hregf⟩ :=
          run_row_swap_loop (baseIdx := 1853) (exitIdx := 1894)
            (k := k) (bBase := bBase) (r := j - 1) (sIdx := j) (brOff := 164)
            (by omega) dec_1853 dec_1854 dec_1855 dec_1856 dec_1857
            dec_1858 dec_1859 dec_1860 dec_1861 dec_1862 hbr_sw0
            hj1_lt hj_lt hrs hk_lt hB hb8 s5 0 (Nat.zero_le _) hpc5
            (by rw [hreg5 .x8 (by decide), hreg4 .x8 (by decide), hreg3 .x8 (by decide), hreg2 .x8, hreg1 .x8, hx8])
            (by rw [hreg5 .x14 (by decide), hreg4 .x14 (by decide), hreg3 .x14 (by decide), hreg2 .x14, hreg1 .x14, hx14])
            (by rw [hreg5 .x15 (by decide), hreg4 .x15 (by decide), hreg3 .x15 (by decide), hreg2 .x15, hreg1 .x15, hx15])
            (by simpa using hx29_5)
        have hreadB_s5 : readB s5 bBase k = readB s bBase k := by
          funext r col; simp only [readB, rdW, MachineState.getMem, hmem5, hmem4, hmem3, hmem2, hmem1]
        have hr_pre : GuardedRunsLe regions s s5 5 5 :=
          (GuardedRunsLe.of_exact ((((hr1.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hr5)).mono
            (by omega) (by simp only [instructionCycles]; omega)
        refine ⟨sf, w, swapMat ⟨j - 1, hj1_lt⟩ ⟨j, hj_lt⟩,
          (hr_pre.thenDo hrf).mono (by simp only [Nat.sub_zero]; nlinarith) (by simp only [Nat.sub_zero]; nlinarith), hpcf,
          by rw [hregf .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                 hreg5 .x11 (by decide), hreg4 .x11 (by decide), hx11_3, hreg2 .x13, hreg1 .x13, hx13],
          by rw [hu0]; simp,
          fun h => absurd h hw0,
          isWU_swapMat hfin_ne hfin_j1 hfin_j,
          by rw [readB_after_row_swap hj1_lt hj_lt hrs hB_lt hsw_f hother_f, hreadB_s5],
          by
            intro col
            rw [readB_after_row_swap hj1_lt hj_lt hrs hB_lt hsw_f hother_f, hreadB_s5, rowTr_swapMat]
            simp only [rowSwap, Equiv.swap_apply_left, hu0, zero_mul, zero_add],
          by
            intro t
            rw [readB_after_row_swap hj1_lt hj_lt hrs hB_lt hsw_f hother_f, hreadB_s5, rowTr_swapMat]
            simp only [rowSwap, Equiv.swap_apply_left, Equiv.swap_apply_right]
            exact ⟨hS0 t, hR0 t⟩,
          by
            intro i col hi1 hi2
            rw [readB_after_row_swap hj1_lt hj_lt hrs hB_lt hsw_f hother_f, hreadB_s5, rowTr_swapMat]
            simp only [rowSwap, Equiv.swap_apply_of_ne_of_ne hi1 hi2],
          by
            intro addr ha hn
            rw [hother_f addr ha (fun t _ ht => by
              constructor <;> (unfold bAddr; intro h; apply hn; constructor <;> nlinarith))]
            simp only [rdW, MachineState.getMem, hmem5, hmem4, hmem3, hmem2, hmem1],
          by
            intro reg h11 h13 h16 h17 h28 h29 h30 h31
            rw [hregf reg h16 h17 h28 h29 h30 h31, hreg5 reg h29, hreg4 reg h13,
                hreg3 reg h11, hreg2 reg, hreg1 reg],
          ⟨fun h => absurd h hw0, fun _ _ => rfl, fun hu _ => absurd hu0 hu,
           fun t col ht1 ht2 hcol => by
             rcases hcol with rfl | rfl <;>
               simp [swapMat, Equiv.swap_apply_left, Equiv.swap_apply_right, ht1, ht2]⟩⟩
      · -- `u ≠ 0`: branch `1849` → `1863`, compute `q = w.tdiv u`, `r = w - q * u`
        have hbne_t : (s1.getReg .x11 != 0#64) = true := by
          rw [hreg1 .x11, hx11]
          cases h : (u == 0#64)
          · simp [bne, h]
          · exact absurd ((bv64_eq_zero_iff_toInt u).mp h) hu0
        have hbr_63 : BitVec.ofNat 64 (4096 + 4 * 1849) + signExtend13 (56 : BitVec 13) =
            BitVec.ofNat 64 (4096 + 4 * 1863) :=
          pc_branch_fwd (idx := 1849) (off := 56) (target := 1863) (by decide) (by omega)
        obtain ⟨s2, hr2, hpc2, hmem2, hreg2⟩ :=
          step_br_simple (regions := regions) (by omega) hpc1 dec_1849
            (by dsimp only [execInstrBr]; rw [show s1.getReg .x0 = 0#64 from rfl, hbne_t, hpc1, hbr_63]; rfl)
        obtain ⟨s3, hr3, hpc3, hmem3, hx16_3, hreg3⟩ :=
          step_div_ex (regions := regions) (by omega) hpc2 dec_1863 (by decide)
        obtain ⟨s4, hr4, hpc4, hmem4, hx17_4, hreg4⟩ :=
          step_alu_ex (regions := regions) (s := s3) (rd := .x17) (val := s3.getReg .x16 * s3.getReg .x11) (by omega) hpc3 dec_1864 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
        obtain ⟨s5, hr5, hpc5, hmem5, hx13_5, hreg5⟩ :=
          step_alu_ex (regions := regions) (s := s4) (rd := .x13) (val := s4.getReg .x13 - s4.getReg .x17) (by omega) hpc4 dec_1865 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
        have hsafe := tdiv_tmod_safe hu0 hu_bnd hw_bnd
        set qbv := rv64_div w u with hqbv
        set rbv := w - qbv * u with hrbv
        have hx16_eq : s3.getReg .x16 = qbv := by
          rw [hx16_3, hreg2 .x13, hreg1 .x13, hx13, hreg2 .x11, hreg1 .x11, hx11]
        have hx13_eq : s5.getReg .x13 = rbv := by
          rw [hx13_5, hreg4 .x13 (by decide), hreg3 .x13 (by decide), hreg2 .x13, hreg1 .x13, hx13,
              hx17_4, hreg3 .x11 (by decide), hreg2 .x11, hreg1 .x11, hx11, hx16_eq]
        have hq_toInt : qbv.toInt = w.toInt.tdiv u.toInt :=
          rv64_div_toInt hu0 hsafe.2.2
        have hr_toInt : rbv.toInt = w.toInt - qbv.toInt * u.toInt := by
          have hr_eq : w.toInt - qbv.toInt * u.toInt = w.toInt.tmod u.toInt := by
            rw [hq_toInt]; exact hsafe.1
          have hr_abs : |w.toInt - qbv.toInt * u.toInt| < 2 ^ 62 := lt_trans (by rw [hr_eq, ← hsafe.1]; exact hsafe.2.1) hu_bnd
          exact bv64_sub_mul_toInt (by linarith [abs_lt.mp hr_abs]) (by linarith [abs_lt.mp hr_abs])
        have hr_natAbs_lt : rbv.toInt.natAbs < u.toInt.natAbs := by
          have hr_abs : |rbv.toInt| < |u.toInt| := by rw [hr_toInt, hq_toInt]; exact hsafe.2.1
          rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]
          exact hr_abs
        -- Step from `1866` (`peu_add` if `q ≠ 0`) to `1879`
        have hreadB_s5 : readB s5 bBase k = readB s bBase k := by
          funext r col; simp only [readB, rdW, MachineState.getMem, hmem5, hmem4, hmem3, hmem2, hmem1]
        have hex_1879 : ∃ (s6 : State) (U1 : Matrix (Fin k) (Fin k) ℤ),
            GuardedRunsLe regions s5 s6 (3 + 12 * k) (3 + 12 * k) ∧
            s6.pc = BitVec.ofNat 64 (4096 + 4 * 1879) ∧
            U1 = Matrix.transvection ⟨j, hj_lt⟩ ⟨j - 1, hj1_lt⟩ qbv.toInt ∧
            IsWindowUnimodular k a c U1 ∧
            readB s6 bBase k = rowTr (readB s bBase k) U1 ∧
            (∀ col : Fin k,
              u.toInt * readB s6 bBase k ⟨j - 1, hj1_lt⟩ col +
                rbv.toInt * readB s6 bBase k ⟨j, hj_lt⟩ col =
              u.toInt * readB s bBase k ⟨j - 1, hj1_lt⟩ col +
                w.toInt * readB s bBase k ⟨j, hj_lt⟩ col) ∧
            (∀ i col : Fin k, i ≠ ⟨j - 1, hj1_lt⟩ → i ≠ ⟨j, hj_lt⟩ →
              readB s6 bBase k i col = readB s bBase k i col) ∧
            (∀ t : Fin k,
              u.toInt.natAbs * (readB s6 bBase k ⟨j - 1, hj1_lt⟩ t).natAbs +
                rbv.toInt.natAbs * (readB s6 bBase k ⟨j, hj_lt⟩ t).natAbs ≤ Φ ∧
              (readB s6 bBase k ⟨j - 1, hj1_lt⟩ t).natAbs ≤ Φ ∧
              (readB s6 bBase k ⟨j, hj_lt⟩ t).natAbs ≤ Φ) ∧
            (∀ addr, addr < 2 ^ 64 → ¬(bBase ≤ addr ∧ addr < bBase + 8 * k * k) →
              rdW s6 addr = rdW s addr) ∧
            (∀ reg, reg ≠ .x17 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 →
              s6.getReg reg = s5.getReg reg) := by
          by_cases hq0 : qbv.toInt = 0
          · have hbeq_q : (s5.getReg .x16 == 0#64) = true := by
              rw [hreg5 .x16 (by decide), hreg4 .x16 (by decide), hx16_eq]
              exact (bv64_eq_zero_iff_toInt qbv).mpr hq0
            have hbr_79 : BitVec.ofNat 64 (4096 + 4 * 1866) + signExtend13 (52 : BitVec 13) =
                BitVec.ofNat 64 (4096 + 4 * 1879) :=
              pc_branch_fwd (idx := 1866) (off := 52) (target := 1879) (by decide) (by omega)
            obtain ⟨s6, hr6, hpc6, hmem6, hreg6⟩ :=
              step_br_simple (regions := regions) (target := 1879) (by omega) hpc5 dec_1866
                (by dsimp only [execInstrBr]; rw [show s5.getReg .x0 = 0#64 from rfl, hbeq_q, hpc5, hbr_79]; rfl)
            refine ⟨s6, 1, (GuardedRunsLe.of_exact hr6).mono (by omega) (by omega), hpc6,
              by simp [hq0, Matrix.transvection],
              IsWindowUnimodular.one k a c,
              by funext r col; simp only [rowTr, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
                   Finset.mem_univ, ite_true, readB, rdW, MachineState.getMem, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1],
              by intro col; simp only [readB, rdW, MachineState.getMem, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1, hr_toInt, hq0]; ring,
              by intro i col _ _; simp only [readB, rdW, MachineState.getMem, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1],
              by
                intro t
                have hrb_eq : rbv.toInt = w.toInt := by rw [hr_toInt, hq0]; ring
                simp only [readB, rdW, MachineState.getMem, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1, hrb_eq]
                exact ⟨hΦ0 t, hR0 t, hS0 t⟩,
              by intro addr _ _; simp only [rdW, MachineState.getMem, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1],
              fun reg _ _ _ _ _ => hreg6 reg⟩
          · have hbeq_qf : (s5.getReg .x16 == 0#64) = false := by
              rw [hreg5 .x16 (by decide), hreg4 .x16 (by decide), hx16_eq]
              cases h : (qbv == 0#64)
              · rfl
              · exact absurd ((bv64_eq_zero_iff_toInt qbv).mp h) hq0
            obtain ⟨s6a, hr6a, hpc6a, hmem6a, hreg6a⟩ :=
              step_br_simple (regions := regions) (target := 1867) (by omega) hpc5 dec_1866
                (by dsimp only [execInstrBr]; rw [show s5.getReg .x0 = 0#64 from rfl, hbeq_qf, hpc5, pc_add4]; rfl)
            obtain ⟨s6b, hr6b, hpc6b, hmem6b, hx29_6b, hreg6b⟩ :=
              step_alu_ex (regions := regions) (s := s6a) (rd := .x29) (val := 0#64) (by omega) hpc6a dec_1867 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
                (by dsimp only [execInstrBr]; rw [show s6a.getReg .x0 = 0#64 from rfl, sext12_zero, BitVec.add_zero]) (by decide)
            obtain ⟨s6, hrf6, hpc6, hlc6, hother6, hreg6⟩ :=
              run_row_lincomb_loop (baseIdx := 1868) (k := k) (bBase := bBase)
                (r := j - 1) (sIdx := j) (isSub := false) (q := qbv)
                (by omega) dec_1868 dec_1869 dec_1870 dec_1871 dec_1872 dec_1873
                dec_1874 dec_1875 dec_1876 dec_1877 dec_1878
                hj1_lt hj_lt hrs hk_lt hB hb8 s6b 0 (Nat.zero_le _) hpc6b
                (by rw [hreg6b .x8 (by decide), hreg6a .x8, hreg5 .x8 (by decide), hreg4 .x8 (by decide),
                        hreg3 .x8 (by decide), hreg2 .x8, hreg1 .x8, hx8])
                (by rw [hreg6b .x14 (by decide), hreg6a .x14, hreg5 .x14 (by decide), hreg4 .x14 (by decide),
                        hreg3 .x14 (by decide), hreg2 .x14, hreg1 .x14, hx14])
                (by rw [hreg6b .x15 (by decide), hreg6a .x15, hreg5 .x15 (by decide), hreg4 .x15 (by decide),
                        hreg3 .x15 (by decide), hreg2 .x15, hreg1 .x15, hx15])
                (by rw [hreg6b .x16 (by decide), hreg6a .x16, hreg5 .x16 (by decide), hreg4 .x16 (by decide), hx16_eq])
                (by simpa using hx29_6b)
            have hreadB_6b : readB s6b bBase k = readB s bBase k := by
              funext r col; simp only [readB, rdW, MachineState.getMem, hmem6b, hmem6a, hmem5, hmem4, hmem3, hmem2, hmem1]
            have hfit_q : ∀ t, t < k →
                let v := (rdW s6b (bAddr bBase k (j - 1) t)).toInt +
                  (if (false : Bool) then -qbv.toInt else qbv.toInt) *
                    (rdW s6b (bAddr bBase k j t)).toInt;
                -(2 ^ 63 : ℤ) ≤ v ∧ v < 2 ^ 63 := by
              intro t ht
              have hly := (euclid_lyapunov_add hu0 hw0 hq_toInt hr_toInt (hΦ0 ⟨t, ht⟩)).2.1
              have hnat : (readB s bBase k ⟨j - 1, hj1_lt⟩ ⟨t, ht⟩ +
                  qbv.toInt * readB s bBase k ⟨j, hj_lt⟩ ⟨t, ht⟩).natAbs < 2 ^ 63 :=
                lt_of_le_of_lt hly hΦ_lt
              have hv_eq : (rdW s6b (bAddr bBase k (j - 1) t)).toInt +
                  (if (false : Bool) then -qbv.toInt else qbv.toInt) *
                    (rdW s6b (bAddr bBase k j t)).toInt =
                  readB s bBase k ⟨j - 1, hj1_lt⟩ ⟨t, ht⟩ +
                  qbv.toInt * readB s bBase k ⟨j, hj_lt⟩ ⟨t, ht⟩ := by
                simp only [Bool.false_eq_true, ↓reduceIte, readB, rdW, MachineState.getMem,
                  hmem6b, hmem6a, hmem5, hmem4, hmem3, hmem2, hmem1]
              rw [hv_eq]; omega
            have hrb_s6 := readB_after_row_lincomb hj1_lt hj_lt hrs hB_lt hfit_q hlc6 hother6
            rw [hreadB_6b] at hrb_s6
            have hr_ab : GuardedRunsLe regions s5 s6b 2 2 :=
              (GuardedRunsLe.of_exact (hr6a.thenDo hr6b)).mono (by omega) (by simp only [instructionCycles]; omega)
            refine ⟨s6, Matrix.transvection ⟨j, hj_lt⟩ ⟨j - 1, hj1_lt⟩ qbv.toInt,
              (hr_ab.thenDo hrf6).mono (by omega) (by omega), hpc6, rfl,
              isWU_tv hfin_ne.symm hfin_j hfin_j1 qbv.toInt,
              by simpa using hrb_s6,
              by
                intro col
                rw [hrb_s6, rowTr_transvection _ hfin_ne]
                simp only [Bool.false_eq_true, ↓reduceIte, ite_true, if_neg hfin_ne.symm, hr_toInt]
                ring,
              by
                intro i col hi1 _
                rw [hrb_s6, rowTr_transvection _ hfin_ne]
                simp only [if_neg hi1],
              by
                intro t
                rw [hrb_s6, rowTr_transvection _ hfin_ne]
                simp only [Bool.false_eq_true, ↓reduceIte, ite_true, if_neg hfin_ne.symm]
                exact euclid_lyapunov_add hu0 hw0 hq_toInt hr_toInt (hΦ0 t),
              by
                intro addr ha hn
                rw [hother6 addr ha (fun t _ ht => by unfold bAddr; intro h; apply hn; constructor <;> nlinarith)]
                simp only [rdW, MachineState.getMem, hmem6b, hmem6a, hmem5, hmem4, hmem3, hmem2, hmem1],
              by
                intro reg h17 h28 h29 h30 h31
                rw [hreg6 reg h17 h28 h29 h30 h31, hreg6b reg h29, hreg6a reg]⟩
        obtain ⟨s6, U1, hrun1, hpc6, hU1_tv, hU1_wu, hU1_eq, hinv1, hkeep1, hly1, hother1, hreg6⟩ := hex_1879
        have hr_pre : GuardedRunsLe regions s s5 5 9 :=
          (GuardedRunsLe.of_exact ((((hr1.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hr5)).mono
            (by omega) (by dsimp only [instructionCycles]; norm_num)
        by_cases hr0 : rbv.toInt = 0
        · -- `rbv == 0`: exit at `1879` → `1894`
          have hbeq_r : (s6.getReg .x13 == 0#64) = true := by
            rw [hreg6 .x13 (by decide) (by decide) (by decide) (by decide) (by decide), hx13_eq]
            exact (bv64_eq_zero_iff_toInt rbv).mpr hr0
          have hbr_94 : BitVec.ofNat 64 (4096 + 4 * 1879) + signExtend13 (60 : BitVec 13) =
              BitVec.ofNat 64 (4096 + 4 * 1894) :=
            pc_branch_fwd (idx := 1879) (off := 60) (target := 1894) (by decide) (by omega)
          obtain ⟨sf, hrf, hpcf, hmemf, hregf⟩ :=
            step_br_simple (regions := regions) (target := 1894) (by omega) hpc6 dec_1879
              (by dsimp only [execInstrBr]; rw [show s6.getReg .x0 = 0#64 from rfl, hbeq_r, hpc6, hbr_94]; rfl)
          have hgcd_eq : u.toInt.natAbs = Nat.gcd u.toInt.natAbs w.toInt.natAbs := by
            have hdvd : u.toInt ∣ w.toInt := by
              have : w.toInt = qbv.toInt * u.toInt := by linarith [hr_toInt, hr0]
              exact ⟨qbv.toInt, by linarith⟩
            have hdvdN : u.toInt.natAbs ∣ w.toInt.natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
            exact (Nat.gcd_eq_left hdvdN).symm
          refine ⟨sf, u, U1,
            ((hr_pre.thenDo hrun1).thenDo (GuardedRunsLe.of_exact hrf)).mono (by nlinarith) (by nlinarith),
            hpcf,
            by rw [hregf .x11, hreg6 .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
                   hreg5 .x11 (by decide), hreg4 .x11 (by decide), hreg3 .x11 (by decide),
                   hreg2 .x11, hreg1 .x11, hx11],
            hgcd_eq,
            fun h => absurd h hu0,
            hU1_wu,
            by rw [show readB sf bBase k = readB s6 bBase k by
                     funext r col; simp only [readB, rdW, MachineState.getMem, hmemf]]; exact hU1_eq,
            by intro col; have := hinv1 col; simp only [readB, rdW, MachineState.getMem, hmemf, hr0, zero_mul, add_zero] at this ⊢; exact this,
            by intro t; simp only [readB, rdW, MachineState.getMem, hmemf]; exact ⟨(hly1 t).2.1, (hly1 t).2.2⟩,
            by intro i col hi1 hi2; simp only [readB, rdW, MachineState.getMem, hmemf]; exact hkeep1 i col hi1 hi2,
            by intro addr ha hn; rw [rdW_mem_eq_of_other hmemf]; exact hother1 addr ha hn,
            by
              intro reg h11 h13 h16 h17 h28 h29 h30 h31
              rw [hregf reg, hreg6 reg h17 h28 h29 h30 h31, hreg5 reg h13, hreg4 reg h17,
                  hreg3 reg h16, hreg2 reg, hreg1 reg],
            ⟨fun h => absurd h hw0, fun h _ => absurd h hu0, fun _ _ => by
              rw [hU1_tv]
              simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
                hfin_ne, hfin_ne.symm, false_and, and_false, ↓reduceIte, add_zero, Int.natAbs_zero,
                Int.natAbs_one, mul_zero, mul_one, Nat.zero_le, true_and]
              have hdvd : u.toInt.natAbs ∣ w.toInt.natAbs := by
                have h1 : w.toInt = qbv.toInt * u.toInt := by linarith [hr_toInt, hr0]
                exact Int.natAbs_dvd_natAbs.mpr ⟨qbv.toInt, by linarith⟩
              exact Nat.le_of_dvd (Int.natAbs_pos.mpr hw0) hdvd,
             fun t col ht1 ht2 hcol => by
               rw [hU1_tv]
               rcases hcol with rfl | rfl <;>
                 simp [Matrix.transvection, Matrix.single_apply, ht1, ht2, ht2.symm]⟩⟩
        · -- `rbv ≠ 0`: swap `(u, rbv)` and rows `j-1, j`, loop back to `1848` (`peu_sw1`)
          have hbeq_rf : (s6.getReg .x13 == 0#64) = false := by
            rw [hreg6 .x13 (by decide) (by decide) (by decide) (by decide) (by decide), hx13_eq]
            cases h : (rbv == 0#64)
            · rfl
            · exact absurd ((bv64_eq_zero_iff_toInt rbv).mp h) hr0
          obtain ⟨s7, hr7, hpc7, hmem7, hreg7⟩ :=
            step_br_simple (regions := regions) (target := 1880) (by omega) hpc6 dec_1879
              (by dsimp only [execInstrBr]; rw [show s6.getReg .x0 = 0#64 from rfl, hbeq_rf, hpc6, pc_add4]; rfl)
          obtain ⟨s8, hr8, hpc8, hmem8, hx16_8, hreg8⟩ :=
            step_alu_ex (regions := regions) (s := s7) (rd := .x16) (val := s7.getReg .x11) (by omega) hpc7 dec_1880 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
              (by dsimp only [execInstrBr]; rw [sext12_zero, BitVec.add_zero]) (by decide)
          obtain ⟨s9, hr9, hpc9, hmem9, hx11_9, hreg9⟩ :=
            step_alu_ex (regions := regions) (s := s8) (rd := .x11) (val := s8.getReg .x13) (by omega) hpc8 dec_1881 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
              (by dsimp only [execInstrBr]; rw [sext12_zero, BitVec.add_zero]) (by decide)
          obtain ⟨s10, hr10, hpc10, hmem10, hx13_10, hreg10⟩ :=
            step_alu_ex (regions := regions) (s := s9) (rd := .x13) (val := s9.getReg .x16) (by omega) hpc9 dec_1882 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
              (by dsimp only [execInstrBr]; rw [sext12_zero, BitVec.add_zero]) (by decide)
          obtain ⟨s11, hr11, hpc11, hmem11, hx29_11, hreg11⟩ :=
            step_alu_ex (regions := regions) (s := s10) (rd := .x29) (val := 0#64) (by omega) hpc10 dec_1883 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
              (by dsimp only [execInstrBr]; rw [show s10.getReg .x0 = 0#64 from rfl, sext12_zero, BitVec.add_zero]) (by decide)
          have hbr_sw1 : BitVec.ofNat 64 (4096 + 4 * 1884) + signExtend13 (8048 : BitVec 13) =
              BitVec.ofNat 64 (4096 + 4 * 1848) :=
            pc_branch_bwd (idx := 1884) (off := 8048) (target := 1848) (by decide) (by decide) (by omega) (by omega)
          obtain ⟨s12, hrf12, hpc12, hsw12, hother12, hreg12⟩ :=
            run_row_swap_loop (baseIdx := 1884) (exitIdx := 1848)
              (k := k) (bBase := bBase) (r := j - 1) (sIdx := j) (brOff := 8048)
              (by omega) dec_1884 dec_1885 dec_1886 dec_1887 dec_1888
              dec_1889 dec_1890 dec_1891 dec_1892 dec_1893 hbr_sw1
              hj1_lt hj_lt hrs hk_lt hB hb8 s11 0 (Nat.zero_le _) hpc11
              (by rw [hreg11 .x8 (by decide), hreg10 .x8 (by decide), hreg9 .x8 (by decide),
                      hreg8 .x8 (by decide), hreg7 .x8, hreg6 .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
                      hreg5 .x8 (by decide), hreg4 .x8 (by decide), hreg3 .x8 (by decide), hreg2 .x8, hreg1 .x8, hx8])
              (by rw [hreg11 .x14 (by decide), hreg10 .x14 (by decide), hreg9 .x14 (by decide),
                      hreg8 .x14 (by decide), hreg7 .x14, hreg6 .x14 (by decide) (by decide) (by decide) (by decide) (by decide),
                      hreg5 .x14 (by decide), hreg4 .x14 (by decide), hreg3 .x14 (by decide), hreg2 .x14, hreg1 .x14, hx14])
              (by rw [hreg11 .x15 (by decide), hreg10 .x15 (by decide), hreg9 .x15 (by decide),
                      hreg8 .x15 (by decide), hreg7 .x15, hreg6 .x15 (by decide) (by decide) (by decide) (by decide) (by decide),
                      hreg5 .x15 (by decide), hreg4 .x15 (by decide), hreg3 .x15 (by decide), hreg2 .x15, hreg1 .x15, hx15])
              (by simpa using hx29_11)
          have hr_mid : GuardedRunsLe regions s6 s11 5 5 :=
            (GuardedRunsLe.of_exact ((((hr7.thenDo hr8).thenDo hr9).thenDo hr10).thenDo hr11)).mono
              (by omega) (by simp only [instructionCycles]; omega)
          have hreadB_s11 : readB s11 bBase k = readB s6 bBase k := by
            funext r col; simp only [readB, rdW, MachineState.getMem, hmem11, hmem10, hmem9, hmem8, hmem7]
          have hrb_12 : readB s12 bBase k =
              rowTr (readB s bBase k) (U1 * swapMat ⟨j - 1, hj1_lt⟩ ⟨j, hj_lt⟩) := by
            rw [readB_after_row_swap hj1_lt hj_lt hrs hB_lt hsw12 hother12, hreadB_s11, hU1_eq]
            exact rowTr_mul _ _ _
          have hsw_wu : IsWindowUnimodular k a c (swapMat ⟨j - 1, hj1_lt⟩ ⟨j, hj_lt⟩) :=
            isWU_swapMat hfin_ne hfin_j1 hfin_j
          have hmeas_lt : 2 * rbv.toInt.natAbs + u.toInt.natAbs < meas := by
            subst hmeas
            by_cases hle : u.toInt.natAbs ≤ w.toInt.natAbs
            · omega
            · have hq0_nat : (w.toInt.tdiv u.toInt).natAbs = 0 := by
                rw [Int.natAbs_tdiv]
                exact Nat.div_eq_of_lt (by omega)
              have hq0_int : w.toInt.tdiv u.toInt = 0 := Int.natAbs_eq_zero.mp hq0_nat
              have hrbv_eq : rbv.toInt = w.toInt := by
                rw [hr_toInt, hq_toInt, hq0_int]; ring
              omega
          have hx11_12 : s12.getReg .x11 = rbv := by
            rw [hreg12 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hreg11 .x11 (by decide), hreg10 .x11 (by decide), hx11_9,
                hreg8 .x13 (by decide), hreg7 .x13,
                hreg6 .x13 (by decide) (by decide) (by decide) (by decide) (by decide), hx13_eq]
          have hx13_12 : s12.getReg .x13 = u := by
            rw [hreg12 .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hreg11 .x13 (by decide), hx13_10, hreg9 .x16 (by decide), hx16_8,
                hreg7 .x11,
                hreg6 .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
                hreg5 .x11 (by decide), hreg4 .x11 (by decide), hreg3 .x11 (by decide),
                hreg2 .x11, hreg1 .x11, hx11]
          have hx8_12 : s12.getReg .x8 = BitVec.ofNat 64 k := by
            rw [hreg12 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hreg11 .x8 (by decide), hreg10 .x8 (by decide), hreg9 .x8 (by decide),
                hreg8 .x8 (by decide), hreg7 .x8,
                hreg6 .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
                hreg5 .x8 (by decide), hreg4 .x8 (by decide), hreg3 .x8 (by decide),
                hreg2 .x8, hreg1 .x8, hx8]
          have hx14_12 : s12.getReg .x14 = BitVec.ofNat 64 (bBase + (j - 1) * (8 * k)) := by
            rw [hreg12 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hreg11 .x14 (by decide), hreg10 .x14 (by decide), hreg9 .x14 (by decide),
                hreg8 .x14 (by decide), hreg7 .x14,
                hreg6 .x14 (by decide) (by decide) (by decide) (by decide) (by decide),
                hreg5 .x14 (by decide), hreg4 .x14 (by decide), hreg3 .x14 (by decide),
                hreg2 .x14, hreg1 .x14, hx14]
          have hx15_12 : s12.getReg .x15 = BitVec.ofNat 64 (bBase + j * (8 * k)) := by
            rw [hreg12 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hreg11 .x15 (by decide), hreg10 .x15 (by decide), hreg9 .x15 (by decide),
                hreg8 .x15 (by decide), hreg7 .x15,
                hreg6 .x15 (by decide) (by decide) (by decide) (by decide) (by decide),
                hreg5 .x15 (by decide), hreg4 .x15 (by decide), hreg3 .x15 (by decide),
                hreg2 .x15, hreg1 .x15, hx15]
          have hrbv_bnd : |rbv.toInt| < 2 ^ 62 := by
            have : |rbv.toInt| < |u.toInt| := by rw [hr_toInt, hq_toInt]; exact hsafe.2.1
            exact lt_trans this hu_bnd
          have hΦ_12 : ∀ t : Fin k,
              rbv.toInt.natAbs * (readB s12 bBase k ⟨j - 1, hj1_lt⟩ t).natAbs +
              u.toInt.natAbs * (readB s12 bBase k ⟨j, hj_lt⟩ t).natAbs ≤ Φ := by
            intro t
            rw [readB_after_row_swap hj1_lt hj_lt hrs hB_lt hsw12 hother12, hreadB_s11, rowTr_swapMat]
            simp only [rowSwap, Equiv.swap_apply_left, Equiv.swap_apply_right]
            simpa [add_comm] using (hly1 t).1
          have hR0_12 : ∀ t : Fin k, (readB s12 bBase k ⟨j - 1, hj1_lt⟩ t).natAbs ≤ Φ := by
            intro t
            rw [readB_after_row_swap hj1_lt hj_lt hrs hB_lt hsw12 hother12, hreadB_s11, rowTr_swapMat]
            simp only [rowSwap, Equiv.swap_apply_left]
            exact (hly1 t).2.2
          have hS0_12 : ∀ t : Fin k, (readB s12 bBase k ⟨j, hj_lt⟩ t).natAbs ≤ Φ := by
            intro t
            rw [readB_after_row_swap hj1_lt hj_lt hrs hB_lt hsw12 hother12, hreadB_s11, rowTr_swapMat]
            simp only [rowSwap, Equiv.swap_apply_right]
            exact (hly1 t).2.1
          obtain ⟨sf, g, U2, hrun2, hpcf, hxg_f, hgcd2, _, hU2_wu, hU2_eq, hinv2, hly2, hkeep2, hother2, hregf, hU2_col⟩ :=
            ih (2 * rbv.toInt.natAbs + u.toInt.natAbs) hmeas_lt s12 rbv u hrbv_bnd hu_bnd
              hpc12 hx8_12 hx11_12 hx13_12 hx14_12 hx15_12 hΦ_12 hR0_12 hS0_12 rfl
          have hgcd_fin : g.toInt.natAbs = Nat.gcd u.toInt.natAbs w.toInt.natAbs := by
            rw [hgcd2, Nat.gcd_comm]
            have : w.toInt = qbv.toInt * u.toInt + rbv.toInt := by linarith [hr_toInt]
            have hd1 : Nat.gcd u.toInt.natAbs w.toInt.natAbs ∣ rbv.toInt.natAbs := by
              have hdu : (Nat.gcd u.toInt.natAbs w.toInt.natAbs : ℤ) ∣ u.toInt :=
                Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
              have hdw : (Nat.gcd u.toInt.natAbs w.toInt.natAbs : ℤ) ∣ w.toInt :=
                Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
              have hdr : (Nat.gcd u.toInt.natAbs w.toInt.natAbs : ℤ) ∣ rbv.toInt := by
                rw [show rbv.toInt = w.toInt - qbv.toInt * u.toInt by linarith]
                exact dvd_sub hdw (dvd_mul_of_dvd_right hdu _)
              exact Int.natCast_dvd.mp hdr
            have hd2 : Nat.gcd u.toInt.natAbs rbv.toInt.natAbs ∣ w.toInt.natAbs := by
              have hdu : (Nat.gcd u.toInt.natAbs rbv.toInt.natAbs : ℤ) ∣ u.toInt :=
                Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
              have hdr : (Nat.gcd u.toInt.natAbs rbv.toInt.natAbs : ℤ) ∣ rbv.toInt :=
                Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
              have hdw : (Nat.gcd u.toInt.natAbs rbv.toInt.natAbs : ℤ) ∣ w.toInt := by
                rw [this]; exact dvd_add (dvd_mul_of_dvd_right hdu _) hdr
              exact Int.natCast_dvd.mp hdw
            exact Nat.dvd_antisymm
              (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hd2)
              (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hd1)
          have hfuel_lt : euclidFuel rbv u < euclidFuel u w := by
            have hrmod : rbv.toInt.natAbs = w.toInt.natAbs % u.toInt.natAbs := by
              have h1 : rbv.toInt = w.toInt.tmod u.toInt := by rw [hr_toInt, hq_toInt]; exact hsafe.1
              rw [h1, Int.natAbs_tmod]
            exact euclidFuel_step (Int.natAbs_pos.mpr hu0) (Int.natAbs_pos.mpr hw0)
              (Int.natAbs_pos.mpr hr0) hrmod
          have hrun_all : GuardedRunsLe regions s sf ((euclidFuel u w + 1) * (20 + 24 * k))
              ((euclidFuel u w + 1) * (20 + 24 * k)) :=
            ((((hr_pre.thenDo hrun1).thenDo hr_mid).thenDo hrf12).thenDo hrun2).mono
              (by simp only [Nat.sub_zero]; nlinarith) (by simp only [Nat.sub_zero]; nlinarith)
          refine ⟨sf, g, (U1 * swapMat ⟨j - 1, hj1_lt⟩ ⟨j, hj_lt⟩) * U2,
            hrun_all, hpcf, hxg_f, hgcd_fin,
            fun hg0 => absurd (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp (by rw [← hgcd_fin, hg0]; rfl)).2) hw0,
            (hU1_wu.mul hsw_wu).mul hU2_wu,
            by rw [hU2_eq, hrb_12, rowTr_mul],
            by
              intro col
              rw [hinv2 col, readB_after_row_swap hj1_lt hj_lt hrs hB_lt hsw12 hother12,
                  hreadB_s11, rowTr_swapMat]
              simp only [rowSwap, Equiv.swap_apply_left, Equiv.swap_apply_right]
              have := hinv1 col
              linarith,
            hly2,
            by
              intro i col hi1 hi2
              rw [hkeep2 i col hi1 hi2,
                  readB_after_row_swap hj1_lt hj_lt hrs hB_lt hsw12 hother12,
                  hreadB_s11, rowTr_swapMat]
              simp only [rowSwap, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
              exact hkeep1 i col hi1 hi2,
            by
              intro addr ha hn
              rw [hother2 addr ha hn,
                  hother12 addr ha (fun t _ ht => by
                    constructor <;> (unfold bAddr; intro h; apply hn; constructor <;> nlinarith))]
              have h11_6 : rdW s11 addr = rdW s6 addr := by
                simp only [rdW, MachineState.getMem, hmem11, hmem10, hmem9, hmem8, hmem7]
              rw [h11_6]; exact hother1 addr ha hn,
            by
              intro reg h11 h13 h16 h17 h28 h29 h30 h31
              rw [hregf reg h11 h13 h16 h17 h28 h29 h30 h31,
                  hreg12 reg h16 h17 h28 h29 h30 h31,
                  hreg11 reg h29, hreg10 reg h13, hreg9 reg h11, hreg8 reg h16, hreg7 reg,
                  hreg6 reg h17 h28 h29 h30 h31, hreg5 reg h13, hreg4 reg h17, hreg3 reg h16,
                  hreg2 reg, hreg1 reg],
            ⟨fun h => absurd h hw0, fun h _ => absurd h hu0, fun _ _ => by
              rw [hU1_tv]
              obtain ⟨he1, he2⟩ := tv_swap_mul_apply hfin_ne qbv.toInt U2 ⟨j, hj_lt⟩
              obtain ⟨hU2_1, hU2_2⟩ := hU2_col.2.2.1 hr0 hu0
              rw [he1, he2]
              refine ⟨hU2_2, ?_⟩
              have hnat : qbv.toInt.natAbs * u.toInt.natAbs + rbv.toInt.natAbs = w.toInt.natAbs := by
                have hrmod : rbv.toInt = w.toInt.tmod u.toInt := by rw [hr_toInt, hq_toInt]; exact hsafe.1
                rw [hq_toInt, hrmod, Int.natAbs_tdiv, Int.natAbs_tmod, Nat.mul_comm]
                exact Nat.div_add_mod w.toInt.natAbs u.toInt.natAbs
              have htri : (U2 ⟨j - 1, hj1_lt⟩ ⟨j, hj_lt⟩ + qbv.toInt * U2 ⟨j, hj_lt⟩ ⟨j, hj_lt⟩).natAbs ≤
                  (U2 ⟨j - 1, hj1_lt⟩ ⟨j, hj_lt⟩).natAbs +
                    qbv.toInt.natAbs * (U2 ⟨j, hj_lt⟩ ⟨j, hj_lt⟩).natAbs := by
                calc _ ≤ (U2 ⟨j - 1, hj1_lt⟩ ⟨j, hj_lt⟩).natAbs +
                        (qbv.toInt * U2 ⟨j, hj_lt⟩ ⟨j, hj_lt⟩).natAbs := Int.natAbs_add_le _ _
                  _ = _ := by rw [Int.natAbs_mul]
              calc g.toInt.natAbs * (U2 ⟨j - 1, hj1_lt⟩ ⟨j, hj_lt⟩ + qbv.toInt * U2 ⟨j, hj_lt⟩ ⟨j, hj_lt⟩).natAbs
                  ≤ g.toInt.natAbs * ((U2 ⟨j - 1, hj1_lt⟩ ⟨j, hj_lt⟩).natAbs +
                      qbv.toInt.natAbs * (U2 ⟨j, hj_lt⟩ ⟨j, hj_lt⟩).natAbs) := Nat.mul_le_mul_left _ htri
                _ = g.toInt.natAbs * (U2 ⟨j - 1, hj1_lt⟩ ⟨j, hj_lt⟩).natAbs +
                      qbv.toInt.natAbs * (g.toInt.natAbs * (U2 ⟨j, hj_lt⟩ ⟨j, hj_lt⟩).natAbs) := by ring
                _ ≤ rbv.toInt.natAbs + qbv.toInt.natAbs * u.toInt.natAbs :=
                      Nat.add_le_add hU2_1 (Nat.mul_le_mul_left _ hU2_2)
                _ = w.toInt.natAbs := by omega,
             by rw [hU1_tv]; exact tv_swap_mul_zero_outside hfin_ne qbv.toInt U2 hU2_col.2.2.2⟩⟩

/-- Helper: `bv64` `ADDI x, y, 4095` computes `y - 1` (for `1 ≤ y < 2^64`). -/
private theorem bv64_add_neg1 {n : Nat} (hn : 1 ≤ n) :
    BitVec.ofNat 64 n + signExtend12 (4095 : BitVec 12) = BitVec.ofNat 64 (n - 1) := by
  rw [sext12_neg1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hneg1 : (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 := by decide
  rw [hneg1]
  omega

/-- Helper: `rdW` preservation across `bAddr` vs `euBuf` / `sb` header slots. -/
private theorem bAddr_ne_of_disj {bBase k i t addr : Nat} (hi : i < k) (ht : t < k)
    (h : addr < bBase ∨ bBase + 8 * k * k ≤ addr) : addr ≠ bAddr bBase k i t := by
  intro heq; subst heq; unfold bAddr at h
  rcases h with h | h <;> nlinarith

set_option maxHeartbeats 400000 in
/-- Helper: `peu_outer_setup` (`1832..1847 → 1848`): loads `u, w` and row pointers for `run_peu_gcd`. -/
private theorem peu_outer_setup {regions : MemoryRegions}
    {k a c bBase euBuf sb : Nat}
    (hck : c ≤ k) (hk_lt : k < 2 ^ 61)
    (heBuf : BufOk regions euBuf k true)
    (hsb_a : sb + 264 + 8 ≤ MEMORY_BYTES ∧ (sb + 264) % 8 = 0 ∧
      regions.permits image (sb + 264) 8 false = true)
    (hsb_j : sb + 328 + 8 ≤ MEMORY_BYTES ∧ (sb + 328) % 8 = 0 ∧
      regions.permits image (sb + 328) 8 true = true ∧
      regions.permits image (sb + 328) 8 false = true)
    (hsb_eu : sb + 368 + 8 ≤ MEMORY_BYTES ∧ (sb + 368) % 8 = 0 ∧
      regions.permits image (sb + 368) 8 false = true)
    (s : State) (j : Nat) (hj_gt : a + 1 ≤ j) (hjc : j < c)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1832))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 bBase)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (8 * k))
    (ha_val : rdW s (sb + 264) = BitVec.ofNat 64 a)
    (hj_val : rdW s (sb + 328) = BitVec.ofNat 64 j)
    (heu_val : rdW s (sb + 368) = BitVec.ofNat 64 euBuf) :
    ∃ s16 : State,
      GuardedRunsLe regions s s16 16 18 ∧
      s16.pc = BitVec.ofNat 64 (4096 + 4 * 1848) ∧
      s16.mem = s.mem ∧
      (∀ reg, IsCalleeSaved reg → reg ≠ .x1 → s16.getReg reg = s.getReg reg) ∧
      s16.getReg .x11 = rdW s (euBuf + 8 * (j - 1)) ∧
      s16.getReg .x13 = rdW s (euBuf + 8 * j) ∧
      s16.getReg .x14 = BitVec.ofNat 64 (bBase + (j - 1) * (8 * k)) ∧
      s16.getReg .x15 = BitVec.ofNat 64 (bBase + j * (8 * k)) := by
  have hj1_lt : j - 1 < k := by omega
  have hj_lt : j < k := by omega
  obtain ⟨s1, hr1, hpc1, hmem1, hx5_1, hreg1⟩ :=
    step_ld_ex (by omega) hpc dec_1832
      (by rw [hx21]; exact bv64_add_sext12_nat (by decide)) hsb_j.1 hsb_j.2.1 hsb_j.2.2.2 (by decide)
  obtain ⟨s2, hr2, hpc2, hmem2, hx6_2, hreg2⟩ :=
    step_ld_ex (by omega) hpc1 dec_1833
      (by rw [hreg1 .x21 (by decide), hx21]; exact bv64_add_sext12_nat (by decide))
      hsb_a.1 hsb_a.2.1 hsb_a.2.2 (by decide)
  have hlt_aj : (s2.getReg .x6).slt (s2.getReg .x5) = true := by
    rw [hx6_2, hreg2 .x5 (by decide), hx5_1,
        show rdW s1 (sb + 264) = rdW s (sb + 264) by simp only [rdW, MachineState.getMem, hmem1],
        ha_val, hj_val, BitVec.slt_eq_decide]
    rw [bv64_ofNat_toInt (by omega : a < 2 ^ 63), bv64_ofNat_toInt (by omega : j < 2 ^ 63)]
    exact decide_eq_true (by omega)
  obtain ⟨s3, hr3, hpc3, hmem3, hreg3⟩ :=
    step_br_simple (regions := regions) (target := 1835) (by omega) hpc2 dec_1834
      (by dsimp only [execInstrBr]; rw [hlt_aj, hpc2, pc_add4]; rfl)
  have hx5_3 : s3.getReg .x5 = BitVec.ofNat 64 j := by
    rw [hreg3 .x5, hreg2 .x5 (by decide), hx5_1, hj_val]
  have hx21_3 : s3.getReg .x21 = BitVec.ofNat 64 sb := by
    rw [hreg3 .x21, hreg2 .x21 (by decide), hreg1 .x21 (by decide), hx21]
  obtain ⟨s4, hr4, hpc4, hmem4, hx7_4, hreg4⟩ :=
    step_ld_ex (by omega) hpc3 dec_1835
      (by rw [hx21_3]; exact bv64_add_sext12_nat (by decide)) hsb_eu.1 hsb_eu.2.1 hsb_eu.2.2 (by decide)
  obtain ⟨s5, hr5, hpc5, hmem5, hx10_5, hreg5⟩ :=
    step_alu_ex (rd := .x10) (by omega) hpc4 dec_1836 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
  obtain ⟨s6, hr6, hpc6, hmem6, hx10_6, hreg6⟩ :=
    step_alu_ex (rd := .x10) (by omega) hpc5 dec_1837 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
  obtain ⟨s7, hr7, hpc7, hmem7, hx10_7, hreg7⟩ :=
    step_alu_ex (rd := .x10) (by omega) hpc6 dec_1838 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
  have haddr_u : s7.getReg .x10 + signExtend12 (0 : BitVec 12) =
      BitVec.ofNat 64 (euBuf + 8 * (j - 1)) := by
    rw [sext12_zero, BitVec.add_zero, hx10_7,
        hreg6 .x7 (by decide), hreg5 .x7 (by decide), hx7_4,
        show rdW s3 (sb + 368) = BitVec.ofNat 64 euBuf by simp only [rdW, MachineState.getMem, hmem3, hmem2, hmem1]; exact heu_val,
        hx10_6, hx10_5, hreg4 .x5 (by decide), hx5_3,
        bv64_add_neg1 (by omega), slli3_eq_mul8 (by omega : j - 1 < 2 ^ 61), bv64_add]
  obtain ⟨hu_m, _⟩ := heBuf.word hj1_lt
  have hu_pr := (heBuf.toRead).word hj1_lt |>.2
  obtain ⟨s8, hr8, hpc8, hmem8, hx11_8, hreg8⟩ :=
    step_ld_ex (regions := regions) (by omega) hpc7 dec_1839 haddr_u hu_m (by omega) hu_pr.2 (by decide)
  obtain ⟨s9, hr9, hpc9, hmem9, hx12_9, hreg9⟩ :=
    step_alu_ex (rd := .x12) (by omega) hpc8 dec_1840 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
  obtain ⟨s10, hr10, hpc10, hmem10, hx12_10, hreg10⟩ :=
    step_alu_ex (rd := .x12) (by omega) hpc9 dec_1841 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
  have haddr_w : s10.getReg .x12 + signExtend12 (0 : BitVec 12) =
      BitVec.ofNat 64 (euBuf + 8 * j) := by
    rw [sext12_zero, BitVec.add_zero, hx12_10,
        hreg9 .x7 (by decide), hreg8 .x7 (by decide), hreg7 .x7 (by decide),
        hreg6 .x7 (by decide), hreg5 .x7 (by decide), hx7_4,
        show rdW s3 (sb + 368) = BitVec.ofNat 64 euBuf by simp only [rdW, MachineState.getMem, hmem3, hmem2, hmem1]; exact heu_val,
        hx12_9, hreg8 .x5 (by decide), hreg7 .x5 (by decide), hreg6 .x5 (by decide),
        hreg5 .x5 (by decide), hreg4 .x5 (by decide), hx5_3,
        slli3_eq_mul8 (by omega : j < 2 ^ 61), bv64_add]
  obtain ⟨hw_m, _⟩ := heBuf.word hj_lt
  have hw_pr := (heBuf.toRead).word hj_lt |>.2
  obtain ⟨s11, hr11, hpc11, hmem11, hx13_11, hreg11⟩ :=
    step_ld_ex (regions := regions) (by omega) hpc10 dec_1842 haddr_w hw_m (by omega) hw_pr.2 (by decide)
  obtain ⟨s12, hr12, hpc12, hmem12, hx14_12, hreg12⟩ :=
    step_alu_ex (rd := .x14) (by omega) hpc11 dec_1843 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
  obtain ⟨s13, hr13, hpc13, hmem13, hx14_13, hreg13⟩ :=
    step_alu_ex (rd := .x14) (by omega) hpc12 dec_1844 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
  obtain ⟨s14, hr14, hpc14, hmem14, hx14_14, hreg14⟩ :=
    step_alu_ex (rd := .x14) (by omega) hpc13 dec_1845 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
  obtain ⟨s15, hr15, hpc15, hmem15, hx15_15, hreg15⟩ :=
    step_alu_ex (rd := .x15) (by omega) hpc14 dec_1846 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
  obtain ⟨s16, hr16, hpc16, hmem16, hx15_16, hreg16⟩ :=
    step_alu_ex (rd := .x15) (by omega) hpc15 dec_1847 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
  refine ⟨s16,
    (GuardedRunsLe.of_exact
      (((((((((((((((hr1.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hr5).thenDo
        hr6).thenDo hr7).thenDo hr8).thenDo hr9).thenDo hr10).thenDo hr11).thenDo
        hr12).thenDo hr13).thenDo hr14).thenDo hr15).thenDo hr16)).mono
      (by omega) (by simp only [instructionCycles]; omega),
    hpc16,
    by simp only [hmem16, hmem15, hmem14, hmem13, hmem12, hmem11, hmem10, hmem9,
                  hmem8, hmem7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1],
    by
      intro reg hr hne1
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne1
      all_goals
        simp only [hreg16, hreg15, hreg14, hreg13, hreg12, hreg11, hreg10, hreg9,
                   hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1,
                   ne_eq, reduceCtorEq, not_false_eq_true],
    by simp only [hreg16, hreg15, hreg14, hreg13, hreg12, hreg11, hreg10, hreg9,
                  ne_eq, reduceCtorEq, not_false_eq_true, hx11_8, rdW, MachineState.getMem,
                  hmem7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1],
    by simp only [hreg16, hreg15, hreg14, hreg13, hreg12, ne_eq, reduceCtorEq, not_false_eq_true,
                  hx13_11, rdW, MachineState.getMem, hmem10, hmem9, hmem8, hmem7, hmem6, hmem5, hmem4, hmem3,
                  hmem2, hmem1],
    by
      rw [hreg16 .x14 (by decide), hreg15 .x14 (by decide), hx14_14,
          hreg13 .x19 (by decide), hreg12 .x19 (by decide), hreg11 .x19 (by decide),
          hreg10 .x19 (by decide), hreg9 .x19 (by decide), hreg8 .x19 (by decide),
          hreg7 .x19 (by decide), hreg6 .x19 (by decide), hreg5 .x19 (by decide),
          hreg4 .x19 (by decide), hreg3 .x19, hreg2 .x19 (by decide), hreg1 .x19 (by decide), hx19,
          hx14_13,
          hreg12 .x27 (by decide), hreg11 .x27 (by decide), hreg10 .x27 (by decide),
          hreg9 .x27 (by decide), hreg8 .x27 (by decide), hreg7 .x27 (by decide),
          hreg6 .x27 (by decide), hreg5 .x27 (by decide), hreg4 .x27 (by decide),
          hreg3 .x27, hreg2 .x27 (by decide), hreg1 .x27 (by decide), hx27,
          hx14_12,
          hreg11 .x5 (by decide), hreg10 .x5 (by decide), hreg9 .x5 (by decide),
          hreg8 .x5 (by decide), hreg7 .x5 (by decide), hreg6 .x5 (by decide),
          hreg5 .x5 (by decide), hreg4 .x5 (by decide), hx5_3,
          bv64_add_neg1 (by omega)]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_mul, Nat.add_mod, Nat.mul_mod],
    by
      rw [hx15_16,
          hreg15 .x19 (by decide), hreg14 .x19 (by decide), hreg13 .x19 (by decide),
          hreg12 .x19 (by decide), hreg11 .x19 (by decide), hreg10 .x19 (by decide),
          hreg9 .x19 (by decide), hreg8 .x19 (by decide), hreg7 .x19 (by decide),
          hreg6 .x19 (by decide), hreg5 .x19 (by decide), hreg4 .x19 (by decide),
          hreg3 .x19, hreg2 .x19 (by decide), hreg1 .x19 (by decide), hx19,
          hx15_15,
          hreg14 .x27 (by decide), hreg13 .x27 (by decide), hreg12 .x27 (by decide),
          hreg11 .x27 (by decide), hreg10 .x27 (by decide), hreg9 .x27 (by decide),
          hreg8 .x27 (by decide), hreg7 .x27 (by decide), hreg6 .x27 (by decide),
          hreg5 .x27 (by decide), hreg4 .x27 (by decide), hreg3 .x27, hreg2 .x27 (by decide),
          hreg1 .x27 (by decide), hx27,
          hreg14 .x5 (by decide), hreg13 .x5 (by decide), hreg12 .x5 (by decide),
          hreg11 .x5 (by decide), hreg10 .x5 (by decide), hreg9 .x5 (by decide),
          hreg8 .x5 (by decide), hreg7 .x5 (by decide), hreg6 .x5 (by decide),
          hreg5 .x5 (by decide), hreg4 .x5 (by decide), hx5_3]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_mul, Nat.add_mod, Nat.mul_mod]⟩

private theorem peu_sum_Ico_step_le {a j : Nat} (haj : a + 1 ≤ j) (f g : Nat → Nat)
    (hpref : ∀ t, a ≤ t → t < j - 1 → f t = g t)
    (htop : f (j - 1) ≤ g (j - 1) + g j) :
    (∑ t ∈ Finset.Ico a (j - 1 + 1), f t) ≤ ∑ t ∈ Finset.Ico a (j + 1), g t := by
  have hIco_eq : Finset.Ico a j = Finset.Ico a (j - 1 + 1) := by congr 1; omega
  rw [Finset.sum_Ico_succ_top (by omega : a ≤ j - 1),
      Finset.sum_Ico_succ_top (by omega : a ≤ j),
      hIco_eq,
      Finset.sum_Ico_succ_top (by omega : a ≤ j - 1)]
  have hs : (∑ t ∈ Finset.Ico a (j - 1), f t) = ∑ t ∈ Finset.Ico a (j - 1), g t :=
    Finset.sum_congr rfl fun t ht => hpref t (Finset.mem_Ico.mp ht).1 (Finset.mem_Ico.mp ht).2
  rw [hs]; omega

set_option maxHeartbeats 1200000 in
/-- Outer primal Euclid loop (`1832..1903`):
sweeps `j` down to `a`, maintaining `∑_{t ∈ [a, j+1)} euBuf[t] * B[t]` constant
and applying window-unimodular row operations on `[a, c)`. -/
theorem run_peu_outer {regions : MemoryRegions}
    {k a c bBase euBuf sb : Nat}
    (hac : a < c) (hck : c ≤ k) (hk_lt : k < 2 ^ 61)
    (hB : BufOk regions bBase (k * k) true) (hb8 : bBase % 8 = 0)
    (heBuf : BufOk regions euBuf k true) (heu8 : euBuf % 8 = 0)
    (hsb_a : sb + 264 + 8 ≤ MEMORY_BYTES ∧ (sb + 264) % 8 = 0 ∧
      regions.permits image (sb + 264) 8 false = true)
    (hsb_j : sb + 328 + 8 ≤ MEMORY_BYTES ∧ (sb + 328) % 8 = 0 ∧
      regions.permits image (sb + 328) 8 true = true ∧
      regions.permits image (sb + 328) 8 false = true)
    (hsb_eu : sb + 368 + 8 ≤ MEMORY_BYTES ∧ (sb + 368) % 8 = 0 ∧
      regions.permits image (sb + 368) 8 false = true)
    (hdisj_eu_B : euBuf + 8 * k ≤ bBase ∨ bBase + 8 * k * k ≤ euBuf)
    (hdisj_sb_B : ∀ off ∈ [264, 328, 368], sb + off + 8 ≤ bBase ∨ bBase + 8 * k * k ≤ sb + off)
    (hdisj_sb_eu : ∀ off ∈ [264, 328, 368], sb + off + 8 ≤ euBuf ∨ euBuf + 8 * k ≤ sb + off)
    (hdisj_sb_j : sb + 328 ≠ sb + 264 ∧ sb + 328 ≠ sb + 368)
    (Φ : Nat) (hΦ_lt : Φ < 2 ^ 63)
    (s : State) (j : Nat) (haj : a ≤ j) (hjc : j < c)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1832))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 bBase)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (8 * k))
    (ha_val : rdW s (sb + 264) = BitVec.ofNat 64 a)
    (hj_val : rdW s (sb + 328) = BitVec.ofNat 64 j)
    (heu_val : rdW s (sb + 368) = BitVec.ofNat 64 euBuf)
    (heu_bnd : ∀ t, a ≤ t → t ≤ j → |(rdW s (euBuf + 8 * t)).toInt| < 2 ^ 62)
    (hsum_inv : ∀ col : Fin k,
      (∑ t ∈ Finset.Ico a (j + 1),
        if h : t < k then (rdW s (euBuf + 8 * t)).toInt.natAbs * (readB s bBase k ⟨t, h⟩ col).natAbs else 0) ≤ Φ)
    (hB_bnd : ∀ r col : Fin k, a ≤ r.val → r.val < c → (readB s bBase k r col).natAbs ≤ Φ) :
    ∃ (sf : State) (g : BitVec 64) (U : Matrix (Fin k) (Fin k) ℤ),
      GuardedRunsLe regions s sf ((j - a) * (30 + cEuclidGcd k) + 4)
        ((j - a) * (30 + cEuclidGcd k) + 4) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1903) ∧
      IsWindowUnimodular k a c U ∧
      readB sf bBase k = rowTr (readB s bBase k) U ∧
      (∀ col : Fin k,
        g.toInt * readB sf bBase k ⟨a, by omega⟩ col =
          ∑ t ∈ Finset.Ico a (j + 1),
            if h : t < k then (rdW s (euBuf + 8 * t)).toInt * readB s bBase k ⟨t, h⟩ col else 0) ∧
      (g.toInt.natAbs = (Finset.Ico a (j + 1)).gcd fun t => (rdW s (euBuf + 8 * t)).toInt.natAbs) ∧
      (∀ r col : Fin k, a ≤ r.val → r.val < c → (readB sf bBase k r col).natAbs ≤ Φ) ∧
      (∀ addr, addr < 2 ^ 64 → ¬EuclidBodyMod bBase k euBuf sb addr → rdW sf addr = rdW s addr) ∧
      (∀ reg, IsCalleeSaved reg → reg ≠ .x1 → sf.getReg reg = s.getReg reg) ∧
      HermiteSVP.EuclidGS.IsPrimalEuclidChain k a j (readB s bBase k) (readB sf bBase k)
        (fun t => (rdW s (euBuf + 8 * t)).toInt) ∧
      PrimalEuclidColBnd k a j (readB s bBase k) (readB sf bBase k)
        (fun t => (rdW s (euBuf + 8 * t)).toInt) := by
  induction hrem : j - a generalizing s j with
  | zero =>
    have hjeq : j = a := by omega
    subst j
    obtain ⟨s1, hr1, hpc1, hmem1, hx5_1, hreg1⟩ :=
      step_ld_ex (by omega) hpc dec_1832
        (by rw [hx21]; exact bv64_add_sext12_nat (by decide)) hsb_j.1 hsb_j.2.1 hsb_j.2.2.2 (by decide)
    obtain ⟨s2, hr2, hpc2, hmem2, hx6_2, hreg2⟩ :=
      step_ld_ex (by omega) hpc1 dec_1833
        (by rw [hreg1 .x21 (by decide), hx21]; exact bv64_add_sext12_nat (by decide))
        hsb_a.1 hsb_a.2.1 hsb_a.2.2 (by decide)
    have hbr_t : BitVec.ofNat 64 (4096 + 4 * 1834) + signExtend13 (276 : BitVec 13) =
        BitVec.ofNat 64 (4096 + 4 * 1903) :=
      pc_branch_fwd (idx := 1834) (off := 276) (target := 1903) (by decide) (by omega)
    have hge : (s2.getReg .x6).slt (s2.getReg .x5) = false := by
      rw [hx6_2, hreg2 .x5 (by decide), hx5_1,
          show rdW s1 (sb + 264) = rdW s (sb + 264) by simp only [rdW, MachineState.getMem, hmem1],
          ha_val, hj_val, BitVec.slt_eq_decide]
      simp
    obtain ⟨s3, hr3, hpc3, hmem3, hreg3⟩ :=
      step_br_simple (regions := regions) (target := 1903) (by omega) hpc2 dec_1834
        (by dsimp only [execInstrBr]; rw [hge, hpc2, hbr_t]; rfl)
    have hr_all : GuardedRunsLe regions s s3 3 3 :=
      (GuardedRunsLe.of_exact ((hr1.thenDo hr2).thenDo hr3)).mono (by omega) (by omega)
    have ha_lt : a < k := by omega
    refine ⟨s3, rdW s (euBuf + 8 * a), 1, hr_all.mono (by omega) (by omega), hpc3,
      IsWindowUnimodular.one k a c,
      by funext r col; simp only [rowTr, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
           Finset.sum_ite_eq', Finset.mem_univ, ite_true, readB, rdW, MachineState.getMem, hmem3, hmem2, hmem1],
      by
        intro col
        have hIco : Finset.Ico a (a + 1) = {a} := Nat.Ico_succ_singleton a
        rw [hIco, Finset.sum_singleton, dif_pos ha_lt]
        simp only [readB, rdW, MachineState.getMem, hmem3, hmem2, hmem1],
      by
        have hIco : Finset.Ico a (a + 1) = {a} := Nat.Ico_succ_singleton a
        rw [hIco, Finset.gcd_singleton]; simp [normalize],
      by intro r col h1 h2; simpa only [readB, rdW, MachineState.getMem, hmem3, hmem2, hmem1] using hB_bnd r col h1 h2,
      by intro addr _ _; simp only [rdW, MachineState.getMem, hmem3, hmem2, hmem1],
      by
        intro reg hr hne1
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hne1
        all_goals simp only [hreg3, hreg2, hreg1, ne_eq, reduceCtorEq, not_false_eq_true],
      by
        have hrb3 : readB s3 bBase k = readB s bBase k := by
          funext r col; simp only [readB, rdW, MachineState.getMem, hmem3, hmem2, hmem1]
        rw [hrb3]
        exact HermiteSVP.EuclidGS.IsPrimalEuclidChain.base _ _,
      by
        have hrb3 : readB s3 bBase k = readB s bBase k := by
          funext r col; simp only [readB, rdW, MachineState.getMem, hmem3, hmem2, hmem1]
        rw [hrb3]
        exact PrimalEuclidColBnd.base _ _⟩
  | succ rem ih =>
    have hj_gt : a + 1 ≤ j := by omega
    have hj1_lt : j - 1 < k := by omega
    have hj_lt : j < k := by omega
    obtain ⟨s16, hr_setup, hpc16, hmem_s16, hreg_keep_s16, hx11_16, hx13_16, hx14_16, hx15_16⟩ :=
      peu_outer_setup hck hk_lt heBuf hsb_a hsb_j hsb_eu s j hj_gt hjc hpc hx19 hx21 hx27 ha_val hj_val heu_val
    obtain ⟨hu_m, hu_pw⟩ := heBuf.word hj1_lt
    set ubv := rdW s (euBuf + 8 * (j - 1)) with hubv
    set wbv := rdW s (euBuf + 8 * j) with hwbv
    have hΦ_16 : ∀ col : Fin k,
        ubv.toInt.natAbs * (readB s16 bBase k ⟨j - 1, hj1_lt⟩ col).natAbs +
        wbv.toInt.natAbs * (readB s16 bBase k ⟨j, hj_lt⟩ col).natAbs ≤ Φ := by
      intro col
      have hpair_le : ubv.toInt.natAbs * (readB s bBase k ⟨j - 1, hj1_lt⟩ col).natAbs +
          wbv.toInt.natAbs * (readB s bBase k ⟨j, hj_lt⟩ col).natAbs ≤
          ∑ t ∈ Finset.Ico a (j + 1),
            if h : t < k then (rdW s (euBuf + 8 * t)).toInt.natAbs * (readB s bBase k ⟨t, h⟩ col).natAbs else 0 := by
        rw [Finset.sum_Ico_succ_top (by omega : a ≤ j)]
        have hIco_eq : Finset.Ico a j = Finset.Ico a (j - 1 + 1) := by congr 1; omega
        rw [hIco_eq, Finset.sum_Ico_succ_top (by omega : a ≤ j - 1)]
        simp only [dif_pos hj1_lt, dif_pos hj_lt, hubv, hwbv]
        omega
      have hrb16 : readB s16 bBase k = readB s bBase k := by
        funext r col; simp only [readB, rdW, MachineState.getMem, hmem_s16]
      rw [hrb16]; exact le_trans hpair_le (hsum_inv col)
    obtain ⟨s17, g1, U1, hrun1, hpc17, hxg1, hgcd1, hg0_1, hU1_adj, hU1_eq, hinv1, hly1, hkeep1, hother1, hreg17, hU1_col⟩ :=
      run_peu_gcd (a := j - 1) (c := j + 1) (by omega) (by omega) (by omega) hk_lt hB hb8 s16 ubv wbv
        (heu_bnd (j - 1) (by omega) (by omega)) (heu_bnd j (by omega) (le_refl _))
        hpc16 (by rw [hreg_keep_s16 .x8 (by simp [IsCalleeSaved]) (by decide), hx8]) hx11_16 hx13_16 hx14_16 hx15_16
        Φ hΦ_lt hΦ_16
        (fun col => by simpa only [readB, rdW, MachineState.getMem, hmem_s16] using hB_bnd ⟨j - 1, hj1_lt⟩ col (by dsimp only; omega) (by dsimp only; omega))
        (fun col => by simpa only [readB, rdW, MachineState.getMem, hmem_s16] using hB_bnd ⟨j, hj_lt⟩ col (by dsimp only; omega) hjc)
    have hU1_wu : IsWindowUnimodular k a c U1 :=
      HermiteSVP.EuclidGS.isWindowUnimodular_mono hU1_adj (by omega) (by omega)
    -- Store `g1` to `euBuf + 8 * (j - 1)`, decrement `j`, store `j - 1` to `sb + 328`, jump to `1832`
    have hx21_17 : s17.getReg .x21 = BitVec.ofNat 64 sb := by
      rw [hreg17 .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hreg_keep_s16 .x21 (by simp [IsCalleeSaved]) (by decide), hx21]
    have hdisj_sb_328_B : ¬(bBase ≤ sb + 328 ∧ sb + 328 < bBase + 8 * k * k) := by
      have := hdisj_sb_B 328 (by simp); omega
    have hdisj_sb_368_B : ¬(bBase ≤ sb + 368 ∧ sb + 368 < bBase + 8 * k * k) := by
      have := hdisj_sb_B 368 (by simp); omega
    have hdisj_sb_264_B : ¬(bBase ≤ sb + 264 ∧ sb + 264 < bBase + 8 * k * k) := by
      have := hdisj_sb_B 264 (by simp); omega
    have hsb328_lt : sb + 328 < 2 ^ 64 := by unfold MEMORY_BYTES at hsb_j; omega
    have hsb368_lt : sb + 368 < 2 ^ 64 := by unfold MEMORY_BYTES at hsb_eu; omega
    have hsb264_lt : sb + 264 < 2 ^ 64 := by unfold MEMORY_BYTES at hsb_a; omega
    obtain ⟨s18, hr18, hpc18, hmem18, hx5_18, hreg18⟩ :=
      step_ld_ex (by omega) hpc17 dec_1894
        (by rw [hx21_17]; exact bv64_add_sext12_nat (by decide)) hsb_j.1 hsb_j.2.1 hsb_j.2.2.2 (by decide)
    obtain ⟨s19, hr19, hpc19, hmem19, hx7_19, hreg19⟩ :=
      step_ld_ex (by omega) hpc18 dec_1895
        (by rw [hreg18 .x21 (by decide), hx21_17]; exact bv64_add_sext12_nat (by decide))
        hsb_eu.1 hsb_eu.2.1 hsb_eu.2.2 (by decide)
    obtain ⟨s20, hr20, hpc20, hmem20, hx10_20, hreg20⟩ :=
      step_alu_ex (rd := .x10) (by omega) hpc19 dec_1896 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
    obtain ⟨s21, hr21, hpc21, hmem21, hx10_21, hreg21⟩ :=
      step_alu_ex (rd := .x10) (by omega) hpc20 dec_1897 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
    obtain ⟨s22, hr22, hpc22, hmem22, hx10_22, hreg22⟩ :=
      step_alu_ex (rd := .x10) (by omega) hpc21 dec_1898 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
    have haddr_g : s22.getReg .x10 + signExtend12 (0 : BitVec 12) =
        BitVec.ofNat 64 (euBuf + 8 * (j - 1)) := by
      have hj17 : rdW s17 (sb + 328) = BitVec.ofNat 64 j := by
        rw [hother1 _ hsb328_lt hdisj_sb_328_B]; simp only [rdW, MachineState.getMem, hmem_s16]; exact hj_val
      have heu17 : rdW s17 (sb + 368) = BitVec.ofNat 64 euBuf := by
        rw [hother1 _ hsb368_lt hdisj_sb_368_B]; simp only [rdW, MachineState.getMem, hmem_s16]; exact heu_val
      rw [sext12_zero, BitVec.add_zero, hx10_22,
          hreg21 .x7 (by decide), hreg20 .x7 (by decide), hx7_19,
          show rdW s18 (sb + 368) = BitVec.ofNat 64 euBuf by simp only [rdW, MachineState.getMem, hmem18]; exact heu17,
          hx10_21, hx10_20, hreg19 .x5 (by decide), hx5_18, hj17,
          bv64_add_neg1 (by omega), slli3_eq_mul8 (by omega : j - 1 < 2 ^ 61), bv64_add]
    obtain ⟨s23, hr23, hpc23, hsd_g_eq, hsd_g_ne, hreg23⟩ :=
      step_sd_ex (regions := regions) (by omega) hpc22 dec_1899 haddr_g hu_m (by omega) hu_pw.2
    obtain ⟨s24, hr24, hpc24, hmem24, hx5_24, hreg24⟩ :=
      step_alu_ex (regions := regions) (s := s23) (rd := .x5) (val := s23.getReg .x5 + signExtend12 4095#12) (by omega) hpc23 dec_1900 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
    obtain ⟨s25, hr25, hpc25, hsd_j_eq, hsd_j_ne, hreg25⟩ :=
      step_sd_ex (regions := regions) (by omega) hpc24 dec_1901
        (by rw [hreg24 .x21 (by decide), hreg23 .x21, hreg22 .x21 (by decide), hreg21 .x21 (by decide),
                hreg20 .x21 (by decide), hreg19 .x21 (by decide), hreg18 .x21 (by decide), hx21_17]
            exact bv64_add_sext12_nat (by decide))
        hsb_j.1 hsb_j.2.1 hsb_j.2.2.1
    have hjal_loop : BitVec.ofNat 64 (4096 + 4 * 1902) + signExtend21 (2096872 : BitVec 21) =
        BitVec.ofNat 64 (4096 + 4 * 1832) :=
      pc_jal_bwd (idx := 1902) (off := 2096872) (target := 1832) (by decide) (by decide) (by decide) (by omega)
    obtain ⟨s26, hr26, hpc26, hmem26, hreg26⟩ :=
      step_j_ex (by omega) hpc25 dec_1902 hjal_loop
    have hr_tail : GuardedRunsLe regions s17 s26 9 9 :=
      (GuardedRunsLe.of_exact
        ((((((((hr18.thenDo hr19).thenDo hr20).thenDo hr21).thenDo hr22).thenDo
          hr23).thenDo hr24).thenDo hr25).thenDo hr26)).mono
        (by omega) (by simp only [instructionCycles]; omega)
    have hreg_s26 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 →
        s26.getReg reg = s.getReg reg := by
      intro reg hr hne1
      have h1 : s26.getReg reg = s17.getReg reg := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hne1
        all_goals
          simp only [hreg26, hreg25, hreg24, hreg23, hreg22, hreg21, hreg20, hreg19, hreg18,
                     ne_eq, reduceCtorEq, not_false_eq_true]
      have h2 : s17.getReg reg = s16.getReg reg := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hne1
        all_goals
          exact hreg17 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      exact h1.trans (h2.trans (hreg_keep_s16 reg hr hne1))
    have hreadB_s26 : readB s26 bBase k = readB s17 bBase k := by
      apply readB_eq_of_mem hb8
      intro addr ha1 ha2 _
      have ha_lt : addr < 2 ^ 64 := by
        have hB64 := hB.lt_pow64
        have hmul : 8 * k * k = 8 * (k * k) := by ring
        omega
      have hne_j : addr ≠ sb + 328 := by have := hdisj_sb_B 328 (by simp); omega
      have hne_g : addr ≠ euBuf + 8 * (j - 1) := by
        rcases hdisj_eu_B with h | h <;> omega
      rw [rdW_mem_eq_of_other hmem26, hsd_j_ne addr ha_lt hne_j, rdW_mem_eq_of_other hmem24,
          hsd_g_ne addr ha_lt hne_g]
      simp only [rdW, MachineState.getMem, hmem22, hmem21, hmem20, hmem19, hmem18]
    have hrb_s26 : readB s26 bBase k = rowTr (readB s bBase k) U1 := by
      rw [hreadB_s26, hU1_eq]
      congr 1; funext r col; simp only [readB, rdW, MachineState.getMem, hmem_s16]
    have hg1_val : rdW s26 (euBuf + 8 * (j - 1)) = g1 := by
      have hlt_g : euBuf + 8 * (j - 1) < 2 ^ 64 := by unfold MEMORY_BYTES at hu_m; omega
      have hne_gj : euBuf + 8 * (j - 1) ≠ sb + 328 := by have := hdisj_sb_eu 328 (by simp); omega
      rw [rdW_mem_eq_of_other hmem26, hsd_j_ne _ hlt_g hne_gj, rdW_mem_eq_of_other hmem24,
          hsd_g_eq]
      simp only [hreg22, hreg21, hreg20, hreg19, hreg18, ne_eq, reduceCtorEq, not_false_eq_true, hxg1]
    have heu_other_s26 : ∀ t, t < k → t ≠ j - 1 → rdW s26 (euBuf + 8 * t) = rdW s (euBuf + 8 * t) := by
      intro t ht hne
      have ht_m := (heBuf.word ht).1
      have ht_lt : euBuf + 8 * t < 2 ^ 64 := by unfold MEMORY_BYTES at ht_m; omega
      have hne_j : euBuf + 8 * t ≠ sb + 328 := by have := hdisj_sb_eu 328 (by simp); omega
      have hne_g : euBuf + 8 * t ≠ euBuf + 8 * (j - 1) := by omega
      have hne_B : ¬(bBase ≤ euBuf + 8 * t ∧ euBuf + 8 * t < bBase + 8 * k * k) := by
        rcases hdisj_eu_B with h | h <;> omega
      rw [rdW_mem_eq_of_other hmem26, hsd_j_ne _ ht_lt hne_j, rdW_mem_eq_of_other hmem24,
          hsd_g_ne _ ht_lt hne_g]
      simp only [MachineState.getMem, hmem22, hmem21, hmem20, hmem19, hmem18]
      change rdW s17 (euBuf + 8 * t) = rdW s (euBuf + 8 * t)
      rw [hother1 _ ht_lt hne_B]; simp only [rdW, MachineState.getMem, hmem_s16]
    have heu_bnd_26 : ∀ t, a ≤ t → t ≤ j - 1 → |(rdW s26 (euBuf + 8 * t)).toInt| < 2 ^ 62 := by
      intro t ht1 ht2
      by_cases heq : t = j - 1
      · subst heq; rw [hg1_val]
        have hle_max : g1.toInt.natAbs ≤ max ubv.toInt.natAbs wbv.toInt.natAbs := by
          rw [hgcd1]
          by_cases hu0 : ubv.toInt.natAbs = 0
          · rw [hu0, Nat.gcd_zero_left]; exact le_max_right _ _
          · exact le_trans (Nat.gcd_le_left _ (Nat.pos_of_ne_zero hu0)) (le_max_left _ _)
        have h1 : ubv.toInt.natAbs < 2 ^ 62 := by
          rw [← Int.ofNat_lt, Int.natCast_natAbs]
          exact heu_bnd (j - 1) (by omega) (by omega)
        have h2 : wbv.toInt.natAbs < 2 ^ 62 := by
          rw [← Int.ofNat_lt, Int.natCast_natAbs]
          exact heu_bnd j (by omega) (le_refl _)
        have hg_lt : g1.toInt.natAbs < 2 ^ 62 := lt_of_le_of_lt hle_max (max_lt h1 h2)
        rw [← Int.natCast_natAbs]
        exact Int.ofNat_lt.mpr hg_lt
      · rw [heu_other_s26 t (by omega) heq]; exact heu_bnd t ht1 (by omega)
    have ha_s26 : rdW s26 (sb + 264) = BitVec.ofNat 64 a := by
      rw [rdW_mem_eq_of_other hmem26, hsd_j_ne _ hsb264_lt hdisj_sb_j.1.symm,
          rdW_mem_eq_of_other hmem24,
          hsd_g_ne _ hsb264_lt (by have := hdisj_sb_eu 264 (by simp); omega)]
      simp only [MachineState.getMem, hmem22, hmem21, hmem20, hmem19, hmem18]
      change rdW s17 (sb + 264) = BitVec.ofNat 64 a
      rw [hother1 _ hsb264_lt hdisj_sb_264_B]; simp only [rdW, MachineState.getMem, hmem_s16]; exact ha_val
    have hj_s26 : rdW s26 (sb + 328) = BitVec.ofNat 64 (j - 1) := by
      have hj17 : rdW s17 (sb + 328) = BitVec.ofNat 64 j := by
        rw [hother1 _ hsb328_lt hdisj_sb_328_B]; simp only [rdW, MachineState.getMem, hmem_s16]; exact hj_val
      rw [rdW_mem_eq_of_other hmem26, hsd_j_eq, hx5_24,
          hreg23 .x5, hreg22 .x5 (by decide), hreg21 .x5 (by decide), hreg20 .x5 (by decide),
          hreg19 .x5 (by decide), hx5_18, hj17,
          show (4095#12 : BitVec 12) = (4095 : BitVec 12) from rfl, bv64_add_neg1 (n := j) (by omega)]
    have heu_s26 : rdW s26 (sb + 368) = BitVec.ofNat 64 euBuf := by
      rw [rdW_mem_eq_of_other hmem26, hsd_j_ne _ hsb368_lt hdisj_sb_j.2.symm,
          rdW_mem_eq_of_other hmem24,
          hsd_g_ne _ hsb368_lt (by have := hdisj_sb_eu 368 (by simp); omega)]
      simp only [MachineState.getMem, hmem22, hmem21, hmem20, hmem19, hmem18]
      change rdW s17 (sb + 368) = BitVec.ofNat 64 euBuf
      rw [hother1 _ hsb368_lt hdisj_sb_368_B]; simp only [rdW, MachineState.getMem, hmem_s16]; exact heu_val
    have hother_s26 : ∀ addr, addr < 2 ^ 64 → ¬EuclidBodyMod bBase k euBuf sb addr → rdW s26 addr = rdW s addr := by
      intro addr ha hn
      have hne_B : ¬(bBase ≤ addr ∧ addr < bBase + 8 * k * k) := fun h => hn (Or.inl h)
      have hne_eu : addr ≠ euBuf + 8 * (j - 1) := by
        intro heq; apply hn; right; left; subst heq; omega
      have hne_j : addr ≠ sb + 328 := fun heq => hn (Or.inr (Or.inr heq))
      rw [rdW_mem_eq_of_other hmem26, hsd_j_ne addr ha hne_j, rdW_mem_eq_of_other hmem24,
          hsd_g_ne addr ha hne_eu]
      simp only [MachineState.getMem, hmem22, hmem21, hmem20, hmem19, hmem18]
      change rdW s17 addr = rdW s addr
      rw [show rdW s17 addr = rdW s16 addr from hother1 addr ha hne_B]
      simp only [rdW, MachineState.getMem, hmem_s16]
    clear s18 hr18 hpc18 hmem18 hx5_18 hreg18 s19 hr19 hpc19 hmem19 hx7_19 hreg19
      s20 hr20 hpc20 hmem20 hx10_20 hreg20 s21 hr21 hpc21 hmem21 hx10_21 hreg21
      s22 hr22 hpc22 hmem22 hx10_22 hreg22 haddr_g s23 hr23 hpc23 hsd_g_eq hsd_g_ne hreg23
      s24 hr24 hpc24 hmem24 hx5_24 hreg24 s25 hr25 hpc25 hsd_j_eq hsd_j_ne hreg25
      hjal_loop hr26 hmem26 hreg26
    have hsum_inv_26 : ∀ col : Fin k,
        (∑ t ∈ Finset.Ico a (j - 1 + 1),
          if h : t < k then (rdW s26 (euBuf + 8 * t)).toInt.natAbs * (readB s26 bBase k ⟨t, h⟩ col).natAbs else 0) ≤ Φ := by
      intro col
      have htri : g1.toInt.natAbs * (readB s17 bBase k ⟨j - 1, hj1_lt⟩ col).natAbs ≤
          ubv.toInt.natAbs * (readB s bBase k ⟨j - 1, hj1_lt⟩ col).natAbs +
          wbv.toInt.natAbs * (readB s bBase k ⟨j, hj_lt⟩ col).natAbs := by
        have hin := hinv1 col
        have hrb16 : readB s16 bBase k = readB s bBase k := by
          funext r col; simp only [readB, rdW, MachineState.getMem, hmem_s16]
        rw [hrb16] at hin
        have h1 : (g1.toInt * readB s17 bBase k ⟨j - 1, hj1_lt⟩ col).natAbs =
            g1.toInt.natAbs * (readB s17 bBase k ⟨j - 1, hj1_lt⟩ col).natAbs := Int.natAbs_mul _ _
        rw [← h1, hin]
        calc (ubv.toInt * readB s bBase k ⟨j - 1, hj1_lt⟩ col +
              wbv.toInt * readB s bBase k ⟨j, hj_lt⟩ col).natAbs
            ≤ (ubv.toInt * readB s bBase k ⟨j - 1, hj1_lt⟩ col).natAbs +
              (wbv.toInt * readB s bBase k ⟨j, hj_lt⟩ col).natAbs := Int.natAbs_add_le _ _
          _ = _ := by rw [Int.natAbs_mul, Int.natAbs_mul]
      have hstep_le :
          (∑ t ∈ Finset.Ico a (j - 1 + 1),
            if h : t < k then (rdW s26 (euBuf + 8 * t)).toInt.natAbs * (readB s26 bBase k ⟨t, h⟩ col).natAbs else 0) ≤
          ∑ t ∈ Finset.Ico a (j + 1),
            if h : t < k then (rdW s (euBuf + 8 * t)).toInt.natAbs * (readB s bBase k ⟨t, h⟩ col).natAbs else 0 := by
        refine peu_sum_Ico_step_le hj_gt _ _ (fun t _ ht_hi => ?_) ?_
        · have ht_lt : t < k := by omega
          simp only [dif_pos ht_lt, hreadB_s26]
          rw [heu_other_s26 t ht_lt (by omega)]
          have hk := hkeep1 ⟨t, ht_lt⟩ col (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          have hrb16 : readB s16 bBase k = readB s bBase k := by
            funext r col; simp only [readB, rdW, MachineState.getMem, hmem_s16]
          rw [hrb16] at hk; rw [hk]
        · simp only [dif_pos hj1_lt, dif_pos hj_lt, hg1_val, hreadB_s26]
          rw [hubv, hwbv] at htri; exact htri
      exact le_trans hstep_le (hsum_inv col)
    have hB_bnd_26 : ∀ r col : Fin k, a ≤ r.val → r.val < c → (readB s26 bBase k r col).natAbs ≤ Φ := by
      intro r col hr1 hr2
      rw [hreadB_s26]
      by_cases h1 : r = ⟨j - 1, hj1_lt⟩
      · subst h1; exact (hly1 col).1
      · by_cases h2 : r = ⟨j, hj_lt⟩
        · subst h2; exact (hly1 col).2
        · rw [hkeep1 r col h1 h2]; simpa only [readB, rdW, MachineState.getMem, hmem_s16] using hB_bnd r col hr1 hr2
    obtain ⟨sf, g, U2, hrun2, hpcf, hU2_wu, hU2_eq, hsum2, hgcd2, hB_f, hother2, hregf, hchain2, hcol2⟩ :=
      ih s26 (j - 1) (by omega) (by omega) hpc26
        (by rw [hreg_s26 .x8 (by simp [IsCalleeSaved]) (by decide), hx8])
        (by rw [hreg_s26 .x19 (by simp [IsCalleeSaved]) (by decide), hx19])
        (by rw [hreg_s26 .x21 (by simp [IsCalleeSaved]) (by decide), hx21])
        (by rw [hreg_s26 .x27 (by simp [IsCalleeSaved]) (by decide), hx27])
        ha_s26 hj_s26 heu_s26 heu_bnd_26 hsum_inv_26 hB_bnd_26 (by omega)
    have hrun1_cap : GuardedRunsLe regions s16 s17 (cEuclidGcd k) (cEuclidGcd k) := by
      have hle := Nat.mul_le_mul_right (20 + 24 * k)
        (euclidFuel_lt_250 (heu_bnd (j - 1) (by omega) (by omega)) (heu_bnd j (by omega) (le_refl _)))
      exact hrun1.mono hle hle
    have hstep_cy1 : 16 + cEuclidGcd k + 9 + (rem * (30 + cEuclidGcd k) + 4) ≤
        (rem + 1) * (30 + cEuclidGcd k) + 4 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hstep_cy2 : 18 + cEuclidGcd k + 9 + (rem * (30 + cEuclidGcd k) + 4) ≤
        (rem + 1) * (30 + cEuclidGcd k) + 4 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    refine ⟨sf, g, U1 * U2,
      (((hr_setup.thenDo hrun1_cap).thenDo hr_tail).thenDo hrun2).mono hstep_cy1 hstep_cy2,
      hpcf, hU1_wu.mul hU2_wu,
      by rw [hU2_eq, hrb_s26, rowTr_mul],
      by
        intro col
        rw [hsum2 col]
        have hstep : ∑ t ∈ Finset.Ico a (j - 1 + 1),
              (if h : t < k then (rdW s26 (euBuf + 8 * t)).toInt * readB s26 bBase k ⟨t, h⟩ col else 0) =
            ∑ t ∈ Finset.Ico a (j + 1),
              (if h : t < k then (rdW s (euBuf + 8 * t)).toInt * readB s bBase k ⟨t, h⟩ col else 0) := by
          have hj_eq : j - 1 + 1 = j := by omega
          have hIco_j : Finset.Ico a j = Finset.Ico a (j - 1 + 1) := by congr 1; omega
          rw [hj_eq, hIco_j]
          rw [Finset.sum_Ico_succ_top (by omega : a ≤ j - 1)]
          have hpair : ∑ t ∈ Finset.Ico a (j + 1),
                (if h : t < k then (rdW s (euBuf + 8 * t)).toInt * readB s bBase k ⟨t, h⟩ col else 0) =
              (∑ t ∈ Finset.Ico a (j - 1),
                (if h : t < k then (rdW s (euBuf + 8 * t)).toInt * readB s bBase k ⟨t, h⟩ col else 0)) +
              ((rdW s (euBuf + 8 * (j - 1))).toInt * readB s bBase k ⟨j - 1, hj1_lt⟩ col +
               (rdW s (euBuf + 8 * j)).toInt * readB s bBase k ⟨j, hj_lt⟩ col) := by
            rw [Finset.sum_Ico_succ_top (by omega : a ≤ j),
                hIco_j,
                Finset.sum_Ico_succ_top (by omega : a ≤ j - 1)]
            simp only [dif_pos hj1_lt, dif_pos hj_lt]
            ring
          rw [hpair, dif_pos hj1_lt, hg1_val, hreadB_s26]
          have hinv_s := hinv1 col
          simp only [readB, rdW, MachineState.getMem, hmem_s16] at hinv_s
          simp only [readB, rdW, MachineState.getMem]
          rw [hinv_s]
          congr 1
          refine Finset.sum_congr rfl fun t ht => ?_
          have ht_lo : a ≤ t := (Finset.mem_Ico.mp ht).1
          have ht_hi : t < j - 1 := (Finset.mem_Ico.mp ht).2
          have ht_lt : t < k := by omega
          simp only [dif_pos ht_lt]
          rw [show s26.mem (BitVec.ofNat 64 (euBuf + 8 * t)) = s.mem (BitVec.ofNat 64 (euBuf + 8 * t))
                from heu_other_s26 t ht_lt (by omega)]
          congr 1
          have := hkeep1 ⟨t, ht_lt⟩ col (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          simpa [readB, rdW, MachineState.getMem, hmem_s16] using this
        exact hstep,
      by
        rw [hgcd2]
        -- `gcd` over `Ico a j` with `g1` at `j - 1` equals `gcd` over `Ico a (j + 1)`
        have hstep_g : ((Finset.Ico a (j - 1 + 1)).gcd fun t => (rdW s26 (euBuf + 8 * t)).toInt.natAbs) =
            (Finset.Ico a (j + 1)).gcd fun t => (rdW s (euBuf + 8 * t)).toInt.natAbs := by
          have hIco_succ : ∀ {p q : Nat}, p ≤ q → Finset.Ico p (q + 1) = insert q (Finset.Ico p q) :=
            fun hpq => by ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hj_eq : j - 1 + 1 = j := by omega
          have hIco_j : Finset.Ico a j = Finset.Ico a (j - 1 + 1) := by congr 1; omega
          rw [hj_eq, hIco_j, hIco_succ (by omega : a ≤ j - 1),
              hIco_succ (by omega : a ≤ j), hIco_j,
              hIco_succ (by omega : a ≤ j - 1)]
          simp only [Finset.gcd_insert, hg1_val, hgcd1]
          have hcongr : (Finset.Ico a (j - 1)).gcd (fun t => (rdW s26 (euBuf + 8 * t)).toInt.natAbs) =
              (Finset.Ico a (j - 1)).gcd (fun t => (rdW s (euBuf + 8 * t)).toInt.natAbs) :=
            Finset.gcd_congr rfl fun t ht => by
              have ht_hi := (Finset.mem_Ico.mp ht).2
              rw [heu_other_s26 t (by omega) (by omega)]
          rw [hcongr, hubv, hwbv, Nat.gcd_comm (rdW s (euBuf + 8 * (j - 1))).toInt.natAbs]
          exact Nat.gcd_assoc _ _ _
        exact hstep_g,
      hB_f,
      by
        intro addr ha hn
        rw [hother2 addr ha hn]
        exact hother_s26 addr ha hn,
      by
        intro reg hr hne1
        exact (hregf reg hr hne1).trans (hreg_s26 reg hr hne1),
      by
        have hrb16 : readB s16 bBase k = readB s bBase k := by
          funext r col; simp only [readB, rdW, MachineState.getMem, hmem_s16]
        exact HermiteSVP.EuclidGS.IsPrimalEuclidChain.step (by omega) hj_lt
          (x' := fun t => (rdW s26 (euBuf + 8 * t)).toInt) U1 hU1_adj g1.toInt
          (fun col => by
            have h := hinv1 col
            rw [hU1_eq, hrb16, hubv, hwbv] at h
            exact h)
          (by rw [hubv, hwbv] at hgcd1; exact hgcd1)
          hg0_1
          (by rw [hg1_val])
          (fun t ht1 ht2 => by rw [heu_other_s26 t (by omega) (by omega)])
          (by rwa [hrb_s26] at hchain2),
      by
        have hrb16 : readB s16 bBase k = readB s bBase k := by
          funext r col; simp only [readB, rdW, MachineState.getMem, hmem_s16]
        exact PrimalEuclidColBnd.step (by omega) hj_lt
          (x' := fun t => (rdW s26 (euBuf + 8 * t)).toInt) U1 hU1_adj g1.toInt
          (fun col => by
            have h := hinv1 col
            rw [hU1_eq, hrb16, hubv, hwbv] at h
            exact h)
          (by rw [hubv, hwbv] at hgcd1; exact hgcd1)
          (by rw [hwbv] at hU1_col; exact hU1_col.1)
          (by rw [hubv, hwbv] at hU1_col; exact hU1_col.2.1)
          (by rw [hubv, hwbv] at hU1_col; exact hU1_col.2.2.1)
          (fun t ht1 ht2 => hU1_col.2.2.2 t ⟨j, hj_lt⟩ ht1 ht2 (Or.inr rfl))
          (by rw [hg1_val])
          (fun t ht1 ht2 => by rw [heu_other_s26 t (by omega) (by omega)])
          (by rwa [hrb_s26] at hcol2)⟩

set_option maxHeartbeats 800000 in
/-- Top-level RV64IM specification of `primal_euclid_insert` (`1813..1904`). -/
theorem run_primal_euclid_insert {regions : MemoryRegions}
    {retIdx k a c stride bBase eBase euBuf sb : Nat}
    (hret : 4096 + 4 * retIdx < 2 ^ 64)
    (hac : a < c) (hck : c ≤ k) (hk_lt : k < 2 ^ 61)
    (hB : BufOk regions bBase (k * k) true) (hb8 : bBase % 8 = 0)
    (heBuf : BufOk regions euBuf k true) (heu8 : euBuf % 8 = 0)
    (heSrc : ∀ i, i < c →
      eBase + (k + i) * stride + 8 ≤ MEMORY_BYTES ∧
      (eBase + (k + i) * stride) % 8 = 0 ∧
      regions.permits image (eBase + (k + i) * stride) 8 false = true)
    (hsrc_disj_eu : ∀ i, i < c →
      eBase + (k + i) * stride < euBuf ∨ euBuf + 8 * k ≤ eBase + (k + i) * stride)
    (hsrc_ne_ra : ∀ i, i < c → eBase + (k + i) * stride ≠ sb + 304)
    (hsb_a : sb + 264 + 8 ≤ MEMORY_BYTES ∧ (sb + 264) % 8 = 0 ∧
      regions.permits image (sb + 264) 8 false = true)
    (hsb_c : sb + 272 + 8 ≤ MEMORY_BYTES ∧ (sb + 272) % 8 = 0 ∧
      regions.permits image (sb + 272) 8 false = true)
    (hsb_ra : sb + 304 + 8 ≤ MEMORY_BYTES ∧ (sb + 304) % 8 = 0 ∧
      regions.permits image (sb + 304) 8 true = true ∧
      regions.permits image (sb + 304) 8 false = true)
    (hsb_j : sb + 328 + 8 ≤ MEMORY_BYTES ∧ (sb + 328) % 8 = 0 ∧
      regions.permits image (sb + 328) 8 true = true ∧
      regions.permits image (sb + 328) 8 false = true)
    (hsb_eu : sb + 368 + 8 ≤ MEMORY_BYTES ∧ (sb + 368) % 8 = 0 ∧
      regions.permits image (sb + 368) 8 false = true)
    (hdisj_eu_B : euBuf + 8 * k ≤ bBase ∨ bBase + 8 * k * k ≤ euBuf)
    (hdisj_sb_B : ∀ off ∈ [264, 272, 304, 328, 368],
      sb + off + 8 ≤ bBase ∨ bBase + 8 * k * k ≤ sb + off)
    (hdisj_sb_eu : ∀ off ∈ [264, 272, 304, 328, 368],
      sb + off + 8 ≤ euBuf ∨ euBuf + 8 * k ≤ sb + off)
    (hdisj_sb_ra : sb + 304 ≠ sb + 264 ∧ sb + 304 ≠ sb + 272 ∧
      sb + 304 ≠ sb + 328 ∧ sb + 304 ≠ sb + 368)
    (hdisj_sb_j : sb + 328 ≠ sb + 264 ∧ sb + 328 ≠ sb + 272 ∧ sb + 328 ≠ sb + 368)
    (M_B S_x : Nat) (hS_pos : 1 ≤ S_x) (hΦ_lt : S_x * M_B < 2 ^ 63)
    (s : State)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1813))
    (hx1 : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * retIdx))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 stride)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 bBase)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 eBase)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (8 * k))
    (ha_val : rdW s (sb + 264) = BitVec.ofNat 64 a)
    (hc_val : rdW s (sb + 272) = BitVec.ofNat 64 c)
    (heu_val : rdW s (sb + 368) = BitVec.ofNat 64 euBuf)
    (hx_bnd : ∀ t, a ≤ t → t < c → |(rdW s (eBase + (k + t) * stride)).toInt| < 2 ^ 62)
    (hsum_x : (∑ t ∈ Finset.Ico a c, (rdW s (eBase + (k + t) * stride)).toInt.natAbs) ≤ S_x)
    (hB_bnd : ∀ r col : Fin k, a ≤ r.val → r.val < c → (readB s bBase k r col).natAbs ≤ M_B) :
    ∃ (sf : State) (g : BitVec 64) (U : Matrix (Fin k) (Fin k) ℤ),
      GuardedRunsLe regions s sf (cPrimalEuclid k (c - a)) (cPrimalEuclid k (c - a)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * retIdx) ∧
      IsWindowUnimodular k a c U ∧
      readB sf bBase k = rowTr (readB s bBase k) U ∧
      (∀ col : Fin k,
        g.toInt * readB sf bBase k ⟨a, by omega⟩ col =
          ∑ t ∈ Finset.Ico a c,
            if h : t < k then (rdW s (eBase + (k + t) * stride)).toInt * readB s bBase k ⟨t, h⟩ col else 0) ∧
      (g.toInt.natAbs = (Finset.Ico a c).gcd fun t => (rdW s (eBase + (k + t) * stride)).toInt.natAbs) ∧
      (∀ r col : Fin k, a ≤ r.val → r.val < c → (readB sf bBase k r col).natAbs ≤ S_x * M_B) ∧
      MemExcept s sf (EuclidMod bBase k euBuf sb) ∧
      (∀ reg, IsCalleeSaved reg → reg ≠ .x1 → sf.getReg reg = s.getReg reg) ∧
      HermiteSVP.EuclidGS.IsPrimalEuclidChain k a (c - 1) (readB s bBase k) (readB sf bBase k)
        (fun t => (rdW s (eBase + (k + t) * stride)).toInt) ∧
      PrimalEuclidColBnd k a (c - 1) (readB s bBase k) (readB sf bBase k)
        (fun t => (rdW s (eBase + (k + t) * stride)).toInt) := by
  have hsb264_lt : sb + 264 < 2 ^ 64 := by unfold MEMORY_BYTES at hsb_a; omega
  have hsb272_lt : sb + 272 < 2 ^ 64 := by unfold MEMORY_BYTES at hsb_c; omega
  have hsb304_lt : sb + 304 < 2 ^ 64 := by unfold MEMORY_BYTES at hsb_ra; omega
  have hsb328_lt : sb + 328 < 2 ^ 64 := by unfold MEMORY_BYTES at hsb_j; omega
  have hsb368_lt : sb + 368 < 2 ^ 64 := by unfold MEMORY_BYTES at hsb_eu; omega
  -- Prologue `1813..1816`
  obtain ⟨s1, hr1, hpc1, hsd_ra_eq, hsd_ra_ne, hreg1⟩ :=
    step_sd_ex (by omega) hpc dec_1813
      (by rw [hx21]; exact bv64_add_sext12_nat (by decide)) hsb_ra.1 hsb_ra.2.1 hsb_ra.2.2.1
  obtain ⟨s2, hr2, hpc2, hmem2, hx5_2, hreg2⟩ :=
    step_ld_ex (by omega) hpc1 dec_1814
      (by rw [hreg1 .x21, hx21]; exact bv64_add_sext12_nat (by decide))
      hsb_a.1 hsb_a.2.1 hsb_a.2.2 (by decide)
  obtain ⟨s3, hr3, hpc3, hmem3, hx6_3, hreg3⟩ :=
    step_ld_ex (by omega) hpc2 dec_1815
      (by rw [hreg2 .x21 (by decide), hreg1 .x21, hx21]; exact bv64_add_sext12_nat (by decide))
      hsb_c.1 hsb_c.2.1 hsb_c.2.2 (by decide)
  obtain ⟨s4, hr4, hpc4, hmem4, hx7_4, hreg4⟩ :=
    step_ld_ex (by omega) hpc3 dec_1816
      (by rw [hreg3 .x21 (by decide), hreg2 .x21 (by decide), hreg1 .x21, hx21]
          exact bv64_add_sext12_nat (by decide))
      hsb_eu.1 hsb_eu.2.1 hsb_eu.2.2 (by decide)
  have hkeep4 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 →
      s4.getReg reg = s.getReg reg := by
    intro reg hr hne1
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne1
    all_goals simp only [hreg4, hreg3, hreg2, hreg1, ne_eq, reduceCtorEq, not_false_eq_true]
  -- Copy loop `1817..1828`
  obtain ⟨s5, hr5, hpc5, hcp_eq, hcp_ne, hreg5⟩ :=
    run_eu_copy_loop (baseIdx := 1817) (k := k) (c := c) (stride := stride)
      (eBase := eBase) (euBuf := euBuf)
      (by omega) dec_1817 dec_1818 dec_1819 dec_1820 dec_1821 dec_1822
      dec_1823 dec_1824 dec_1825 dec_1826 dec_1827 dec_1828
      hck hk_lt heBuf heu8 heSrc hsrc_disj_eu s4 a (Nat.le_of_lt hac) hpc4
      (by rw [hreg4 .x5 (by decide), hreg3 .x5 (by decide), hx5_2,
              hsd_ra_ne _ hsb264_lt hdisj_sb_ra.1.symm, ha_val])
      (by rw [hreg4 .x6 (by decide), hx6_3, rdW_mem_eq_of_other hmem2,
              hsd_ra_ne _ hsb272_lt hdisj_sb_ra.2.1.symm, hc_val])
      (by rw [hx7_4, rdW_mem_eq_of_other hmem3, rdW_mem_eq_of_other hmem2,
              hsd_ra_ne _ hsb368_lt hdisj_sb_ra.2.2.2.symm, heu_val])
      (by rw [hkeep4 .x8 (by simp [IsCalleeSaved]) (by decide), hx8])
      (by rw [hkeep4 .x18 (by simp [IsCalleeSaved]) (by decide), hx18])
      (by rw [hkeep4 .x23 (by simp [IsCalleeSaved]) (by decide), hx23])
  -- Set `j = c - 1` (`1829..1831`)
  have hx21_5 : s5.getReg .x21 = BitVec.ofNat 64 sb := by
    rw [hreg5 .x21 (by decide) (by decide) (by decide) (by decide) (by decide),
        hkeep4 .x21 (by simp [IsCalleeSaved]) (by decide), hx21]
  obtain ⟨s6, hr6, hpc6, hmem6, hx5_6, hreg6⟩ :=
    step_ld_ex (by omega) hpc5 dec_1829
      (by rw [hx21_5]; exact bv64_add_sext12_nat (by decide))
      hsb_c.1 hsb_c.2.1 hsb_c.2.2 (by decide)
  obtain ⟨s7, hr7, hpc7, hmem7, hx5_7, hreg7⟩ :=
    step_alu_ex (rd := .x5) (by omega) hpc6 dec_1830 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl (by decide)
  obtain ⟨s8, hr8, hpc8, hsd_j_eq, hsd_j_ne, hreg8⟩ :=
    step_sd_ex (by omega) hpc7 dec_1831
      (by rw [hreg7 .x21 (by decide), hreg6 .x21 (by decide), hx21_5]
          exact bv64_add_sext12_nat (by decide))
      hsb_j.1 hsb_j.2.1 hsb_j.2.2.1
  have hkeep8 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 →
      s8.getReg reg = s.getReg reg := by
    intro reg hr hne1
    have h1 : s8.getReg reg = s5.getReg reg := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne1
      all_goals simp only [hreg8, hreg7, hreg6, ne_eq, reduceCtorEq, not_false_eq_true]
    have h2 : s5.getReg reg = s4.getReg reg := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne1
      all_goals exact hreg5 _ (by decide) (by decide) (by decide) (by decide) (by decide)
    exact h1.trans (h2.trans (hkeep4 reg hr hne1))
  have hne_sb_eu : ∀ off ∈ [264, 272, 304, 328, 368], ∀ i, i < c → sb + off ≠ euBuf + 8 * i := by
    intro off hoff i hi; have := hdisj_sb_eu off hoff; omega
  have heu_s8 : ∀ t, a ≤ t → t < c → rdW s8 (euBuf + 8 * t) = rdW s (eBase + (k + t) * stride) := by
    intro t ht1 ht2
    have htm := (heBuf.word (by omega : t < k)).1
    have ht_lt : euBuf + 8 * t < 2 ^ 64 := by unfold MEMORY_BYTES at htm; omega
    have hne_j : euBuf + 8 * t ≠ sb + 328 := (hne_sb_eu 328 (by simp) t ht2).symm
    rw [hsd_j_ne _ ht_lt hne_j, rdW_mem_eq_of_other hmem7, rdW_mem_eq_of_other hmem6,
        hcp_eq t ht1 ht2]
    simp only [MachineState.getMem, hmem4, hmem3, hmem2]
    change rdW s1 (eBase + (k + t) * stride) = rdW s (eBase + (k + t) * stride)
    exact hsd_ra_ne _ (by have := (heSrc t ht2).1; unfold MEMORY_BYTES at this; omega)
      (hsrc_ne_ra t ht2)
  have hreadB_s8 : readB s8 bBase k = readB s bBase k := by
    apply readB_eq_of_mem hb8
    intro addr ha1 ha2 _
    have ha_lt : addr < 2 ^ 64 := by
      have hB64 := hB.lt_pow64
      have hmul : 8 * k * k = 8 * (k * k) := by ring
      omega
    rw [hsd_j_ne addr ha_lt (by have := hdisj_sb_B 328 (by simp); omega),
        rdW_mem_eq_of_other hmem7, rdW_mem_eq_of_other hmem6,
        hcp_ne addr ha_lt (fun i _ hi => by rcases hdisj_eu_B with h | h <;> omega)]
    simp only [MachineState.getMem, hmem4, hmem3, hmem2]
    change rdW s1 addr = rdW s addr
    exact hsd_ra_ne addr ha_lt (by have := hdisj_sb_B 304 (by simp); omega)
  have hc_s5 : rdW s5 (sb + 272) = BitVec.ofNat 64 c := by
    rw [hcp_ne _ hsb272_lt (fun i _ hi => hne_sb_eu 272 (by simp) i hi)]
    simp only [MachineState.getMem, hmem4, hmem3, hmem2]
    change rdW s1 (sb + 272) = BitVec.ofNat 64 c
    rw [hsd_ra_ne _ hsb272_lt hdisj_sb_ra.2.1.symm, hc_val]
  -- Outer loop `1832..1903`
  have hsum_s8 : ∀ col : Fin k,
      (∑ t ∈ Finset.Ico a (c - 1 + 1),
        if h : t < k then (rdW s8 (euBuf + 8 * t)).toInt.natAbs * (readB s8 bBase k ⟨t, h⟩ col).natAbs else 0) ≤
      S_x * M_B := by
    intro col
    rw [show c - 1 + 1 = c by omega]
    calc ∑ t ∈ Finset.Ico a c,
            (if h : t < k then (rdW s8 (euBuf + 8 * t)).toInt.natAbs * (readB s8 bBase k ⟨t, h⟩ col).natAbs else 0)
        ≤ ∑ t ∈ Finset.Ico a c, (rdW s (eBase + (k + t) * stride)).toInt.natAbs * M_B := by
          refine Finset.sum_le_sum fun t ht => ?_
          have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
          have htk : t < k := by omega
          rw [dif_pos htk, heu_s8 t ht1 ht2, hreadB_s8]
          exact Nat.mul_le_mul_left _ (hB_bnd ⟨t, htk⟩ col ht1 ht2)
      _ = (∑ t ∈ Finset.Ico a c, (rdW s (eBase + (k + t) * stride)).toInt.natAbs) * M_B :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ S_x * M_B := Nat.mul_le_mul_right _ hsum_x
  have hB_bnd_s8 : ∀ r col : Fin k, a ≤ r.val → r.val < c → (readB s8 bBase k r col).natAbs ≤ S_x * M_B := by
    intro r col hr1 hr2
    rw [hreadB_s8]
    exact le_trans (hB_bnd r col hr1 hr2) (by simpa using Nat.mul_le_mul_right M_B hS_pos)
  obtain ⟨s9, g, U, hrun9, hpc9, hU_wu, hU_eq, hsum9, hgcd9, hB_f, hother9, hreg9, hchain9, hcol9⟩ :=
    run_peu_outer hac hck hk_lt hB hb8 heBuf heu8 hsb_a hsb_j hsb_eu
      hdisj_eu_B (fun off hoff => hdisj_sb_B off (by simp at hoff ⊢; tauto))
      (fun off hoff => hdisj_sb_eu off (by simp at hoff ⊢; tauto))
      ⟨hdisj_sb_j.1, hdisj_sb_j.2.2⟩ (S_x * M_B) hΦ_lt s8 (c - 1) (by omega) (by omega) hpc8
      (by rw [hkeep8 .x8 (by simp [IsCalleeSaved]) (by decide), hx8])
      (by rw [hkeep8 .x19 (by simp [IsCalleeSaved]) (by decide), hx19])
      (by rw [hkeep8 .x21 (by simp [IsCalleeSaved]) (by decide), hx21])
      (by rw [hkeep8 .x27 (by simp [IsCalleeSaved]) (by decide), hx27])
      (by rw [hsd_j_ne _ hsb264_lt hdisj_sb_j.1.symm, rdW_mem_eq_of_other hmem7,
              rdW_mem_eq_of_other hmem6,
              hcp_ne _ hsb264_lt (fun i _ hi => hne_sb_eu 264 (by simp) i hi)]
          simp only [MachineState.getMem, hmem4, hmem3, hmem2]
          change rdW s1 (sb + 264) = BitVec.ofNat 64 a
          rw [hsd_ra_ne _ hsb264_lt hdisj_sb_ra.1.symm, ha_val])
      (by rw [hsd_j_eq, hx5_7, hx5_6, hc_s5, bv64_add_neg1 (n := c) (by omega)])
      (by rw [hsd_j_ne _ hsb368_lt hdisj_sb_j.2.2.symm, rdW_mem_eq_of_other hmem7,
              rdW_mem_eq_of_other hmem6,
              hcp_ne _ hsb368_lt (fun i _ hi => hne_sb_eu 368 (by simp) i hi)]
          simp only [MachineState.getMem, hmem4, hmem3, hmem2]
          change rdW s1 (sb + 368) = BitVec.ofNat 64 euBuf
          rw [hsd_ra_ne _ hsb368_lt hdisj_sb_ra.2.2.2.symm, heu_val])
      (by intro t ht1 ht2; rw [heu_s8 t ht1 (by omega)]; exact hx_bnd t ht1 (by omega))
      hsum_s8 hB_bnd_s8
  -- Epilogue `1903..1904`
  have hx21_9 : s9.getReg .x21 = BitVec.ofNat 64 sb := by
    rw [hreg9 .x21 (by simp [IsCalleeSaved]) (by decide), hkeep8 .x21 (by simp [IsCalleeSaved]) (by decide), hx21]
  obtain ⟨s10, hr10, hpc10, hmem10, hx1_10, hreg10⟩ :=
    step_ld_ex (by omega) hpc9 dec_1903
      (by rw [hx21_9]; exact bv64_add_sext12_nat (by decide)) hsb_ra.1 hsb_ra.2.1 hsb_ra.2.2.2 (by decide)
  have hret_val : s10.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * retIdx) := by
    have hnot_mod : ¬EuclidBodyMod bBase k euBuf sb (sb + 304) := by
      unfold EuclidBodyMod
      rintro (h | h | h)
      · have := hdisj_sb_B 304 (by simp); omega
      · have := hdisj_sb_eu 304 (by simp); omega
      · exact hdisj_sb_ra.2.2.1 h
    rw [hx1_10, hother9 _ hsb304_lt hnot_mod,
        hsd_j_ne _ hsb304_lt hdisj_sb_ra.2.2.1, rdW_mem_eq_of_other hmem7,
        rdW_mem_eq_of_other hmem6,
        hcp_ne _ hsb304_lt (fun i _ hi => hne_sb_eu 304 (by simp) i hi)]
    simp only [MachineState.getMem, hmem4, hmem3, hmem2]
    change rdW s1 (sb + 304) = BitVec.ofNat 64 (4096 + 4 * retIdx)
    rw [hsd_ra_eq, hx1]
  obtain ⟨sf, hrf, hpcf, hmemf, hregf⟩ :=
    step_ret_ex (regions := regions) (by omega) hpc10 dec_1904 (by rw [hret_val]) hret
  have hr_pre : GuardedRunsLe regions s s8 (7 + (1 + 14 * (c - a))) (7 + (1 + 14 * (c - a))) :=
    (((((((GuardedRunsLe.of_exact hr1).thenDo (GuardedRunsLe.of_exact hr2)).thenDo
      (GuardedRunsLe.of_exact hr3)).thenDo (GuardedRunsLe.of_exact hr4)).thenDo hr5).thenDo
      (GuardedRunsLe.of_exact hr6)).thenDo (GuardedRunsLe.of_exact hr7)).thenDo
      (GuardedRunsLe.of_exact hr8) |>.mono (by omega) (by simp only [instructionCycles]; omega)
  have hr_epi : GuardedRunsLe regions s9 sf 2 2 :=
    (GuardedRunsLe.of_exact (hr10.thenDo hrf)).mono (by omega) (by omega)
  have hce : c - 1 + 1 = c := by omega
  have hpe_cy : (7 + (1 + 14 * (c - a))) + ((c - 1 - a) * (30 + cEuclidGcd k) + 4) + 2 ≤
      cPrimalEuclid k (c - a) := by
    unfold cPrimalEuclid
    have hle : (c - 1 - a) * (30 + cEuclidGcd k) ≤ (c - a) * (30 + cEuclidGcd k) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨sf, g, U,
    ((hr_pre.thenDo hrun9).thenDo hr_epi).mono hpe_cy hpe_cy,
    hpcf, hU_wu,
    by rw [show readB sf bBase k = readB s9 bBase k by
             funext r col; simp only [readB, rdW, MachineState.getMem, hmemf, hmem10],
           hU_eq, hreadB_s8],
    by
      intro col
      have hs := hsum9 col
      rw [hce] at hs
      simp only [readB, rdW, MachineState.getMem, hmemf, hmem10] at hs ⊢
      rw [hs]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht1 := (Finset.mem_Ico.mp ht).1
      have ht2 := (Finset.mem_Ico.mp ht).2
      split_ifs with htk
      · rw [show s8.mem (BitVec.ofNat 64 (euBuf + 8 * t)) = s.mem (BitVec.ofNat 64 (eBase + (k + t) * stride))
                from heu_s8 t ht1 ht2]
        have := congrArg (fun M => M ⟨t, htk⟩ col) hreadB_s8
        exact congrArg _ this
      · rfl,
    by
      rw [hgcd9, hce]
      exact Finset.gcd_congr rfl fun t ht => by
        rw [heu_s8 t (Finset.mem_Ico.mp ht).1 (Finset.mem_Ico.mp ht).2],
    by intro r col hr1 hr2; simpa only [readB, rdW, MachineState.getMem, hmemf, hmem10] using hB_f r col hr1 hr2,
    by
      intro addr hlt hn
      have hne_eu : ∀ i, a ≤ i → i < c → addr ≠ euBuf + 8 * i := fun i _ hi heq => by
        apply hn; right; left; subst heq; omega
      have hne_ra : addr ≠ sb + 304 := fun heq => hn (Or.inr (Or.inr (Or.inl heq)))
      have hne_j : addr ≠ sb + 328 := fun heq => hn (Or.inr (Or.inr (Or.inr heq)))
      simp only [MachineState.getMem, hmemf, hmem10]
      change rdW s9 addr = rdW s addr
      rw [hother9 addr hlt (fun h => hn h.toEuclidMod), hsd_j_ne addr hlt hne_j,
          rdW_mem_eq_of_other hmem7, rdW_mem_eq_of_other hmem6,
          hcp_ne addr hlt hne_eu]
      simp only [MachineState.getMem, hmem4, hmem3, hmem2]
      exact hsd_ra_ne addr hlt hne_ra,
    by
      intro reg hr hne1
      have h1 : sf.getReg reg = s9.getReg reg := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hne1
        all_goals simp only [hregf, hreg10, ne_eq, reduceCtorEq, not_false_eq_true]
      exact h1.trans ((hreg9 reg hr hne1).trans (hkeep8 reg hr hne1)),
    by
      have hrb_sf : readB sf bBase k = readB s9 bBase k := by
        funext r col; simp only [readB, rdW, MachineState.getMem, hmemf, hmem10]
      rw [hrb_sf, ← hreadB_s8]
      exact hchain9.congr_x (fun t ht1 ht2 => by rw [heu_s8 t ht1 (by omega)]),
    by
      have hrb_sf : readB sf bBase k = readB s9 bBase k := by
        funext r col; simp only [readB, rdW, MachineState.getMem, hmemf, hmem10]
      rw [hrb_sf, ← hreadB_s8]
      exact hcol9.congr_x (fun t ht1 ht2 => by rw [heu_s8 t ht1 (by omega)])⟩

end EuclidInsertion

end HermiteSVP.EuclidAsm
