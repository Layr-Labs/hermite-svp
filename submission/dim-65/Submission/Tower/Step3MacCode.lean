import Submission.Tower.Step3VecNormCode

/-!
# Step 3 Exact 6-Limb Signed Multiply-Accumulate (`Step3MacCode`, `B8`)

100% relocatable 34-instruction RV64IM leaf routine `mac4x1SignedCode` (`≤ 150` cycles,
zero hardcoded PCs, zero `DIVU`/`REMU`, zero scratch buffers, preserves `IsBabaiSaved`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace Submission.Tower

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai

private theorem pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

-- =====================================================================
-- Section 4: Relocatable `mac4x1SignedCode` (34 Instrs, `≤ 156` Cyc, `B8`)
-- =====================================================================

/-- Sign-extended limb `t` (`0 ≤ t < 6`) of a 4-limb signed integer at `xPtr`. -/
def signExtLimb4 (s : State) (xPtr t : Nat) : BitVec 64 :=
  if t < 4 then rdW s (xPtr + 8 * t) else BitVec.sshiftRight (rdW s (xPtr + 24)) 63

/-- Partial unsigned value of the lowest `t` limbs of sign-extended 4-limb `X`. -/
def signExtU4 (s : State) (xPtr : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => signExtU4 s xPtr t + (signExtLimb4 s xPtr t).toNat * 2 ^ (64 * t)

private theorem signExtU4_succ (s : State) (xPtr t : Nat) :
    signExtU4 s xPtr (t + 1) = signExtU4 s xPtr t + (signExtLimb4 s xPtr t).toNat * 2 ^ (64 * t) := rfl

private theorem signExtU4_six_eq (s : State) (xPtr : Nat) :
    signExtU4 s xPtr 6 =
      getU s xPtr 4 + (BitVec.sshiftRight (rdW s (xPtr + 24)) 63).toNat * (2 ^ 256 + 2 ^ 320) := by
  have h4all : ∀ L, L ≤ 4 → signExtU4 s xPtr L = getU s xPtr L := by
    intro L; induction L with
    | zero => intro _; rw [getU_zero]; rfl
    | succ t ih =>
      intro ht; rw [signExtU4_succ, getU_succ, ih (by omega)]
      simp only [signExtLimb4, show t < 4 by omega, ↓reduceIte]
  have h4 : signExtU4 s xPtr 4 = getU s xPtr 4 := h4all 4 (le_refl _)
  have hsx4 : signExtLimb4 s xPtr 4 = BitVec.sshiftRight (rdW s (xPtr + 24)) 63 := by
    unfold signExtLimb4; simp only [show ¬(4 < 4) by decide, ↓reduceIte]
  have hsx5 : signExtLimb4 s xPtr 5 = BitVec.sshiftRight (rdW s (xPtr + 24)) 63 := by
    unfold signExtLimb4; simp only [show ¬(5 < 4) by decide, ↓reduceIte]
  rw [signExtU4_succ s xPtr 5, signExtU4_succ s xPtr 4, hsx5, hsx4, h4,
      show 64 * 4 = 256 by decide, show 64 * 5 = 320 by decide, Nat.add_assoc, ← Nat.mul_add]

private theorem getS4_eq (s : State) (xPtr : Nat) :
    getS s xPtr 4 =
      if (rdW s (xPtr + 24)).toNat < 2 ^ 63 then (getU s xPtr 4 : Int)
      else (getU s xPtr 4 : Int) - ((2 ^ 256 : Nat) : Int) := by
  unfold getS
  have htop : getU s xPtr 4 < 2 ^ 255 ↔ (rdW s (xPtr + 24)).toNat < 2 ^ 63 := by
    have h3 := getU_lt s xPtr 3
    have h4u : getU s xPtr 4 = getU s xPtr 3 + (rdW s (xPtr + 24)).toNat * 2 ^ 192 := by
      simpa only [show 8 * 3 = 24 by decide, show 64 * 3 = 192 by decide] using getU_succ s xPtr 3
    have h255 : 2 ^ 255 = 2 ^ 63 * 2 ^ 192 := by
      rw [show (255 : Nat) = 63 + 192 by decide, Nat.pow_add]
    rw [h4u, h255]
    constructor
    · intro hlt
      by_contra hge
      have h1 : 2 ^ 63 * 2 ^ 192 ≤ (rdW s (xPtr + 24)).toNat * 2 ^ 192 :=
        Nat.mul_le_mul_right _ (Nat.le_of_not_lt hge)
      exact Nat.not_lt.mpr (h1.trans (Nat.le_add_left _ _)) hlt
    · intro hlt
      have h1 : ((rdW s (xPtr + 24)).toNat + 1) * 2 ^ 192 ≤ 2 ^ 63 * 2 ^ 192 :=
        Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at h1
      have h3' : getU s xPtr 3 < 2 ^ 192 := by simpa only [show 64 * 3 = 192 by decide] using h3
      exact lt_of_lt_of_le (by rw [Nat.add_comm]; exact Nat.add_lt_add_left h3' _) h1
  rw [show 64 * 4 - 1 = 255 by decide, show 64 * 4 = 256 by decide]
  by_cases h : (rdW s (xPtr + 24)).toNat < 2 ^ 63
  · have h1 : getU s xPtr 4 < 2 ^ 255 := htop.mpr h
    simp only [h, h1, ↓reduceIte]
  · have h1 : ¬(getU s xPtr 4 < 2 ^ 255) := fun hc => h (htop.mp hc)
    simp only [h, h1, ↓reduceIte]

private theorem sshift63_eq (x : BitVec 64) :
    BitVec.sshiftRight x 63 = if x.toNat < 2 ^ 63 then 0#64 else BitVec.allOnes 64 := by
  have hbit63 : x.getLsbD 63 = decide (2 ^ 63 ≤ x.toNat) := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have hlt := x.isLt
    by_cases h : 2 ^ 63 ≤ x.toNat
    · have hdiv : x.toNat / 2 ^ 63 = 1 := by
        have hd : x.toNat = (x.toNat - 2 ^ 63) + 1 * 2 ^ 63 := by omega
        rw [hd, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [hdiv, show decide (1 % 2 = 1) = true by decide, decide_eq_true h]
    · rw [Nat.div_eq_of_lt (by omega), show decide (0 % 2 = 1) = false by decide, decide_eq_false h]
  have hmsb : x.msb = decide (2 ^ 63 ≤ x.toNat) := by
    rw [BitVec.msb_eq_getLsbD_last]; exact hbit63
  by_cases h : x.toNat < 2 ^ 63
  · simp only [h, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_sshiftRight, show decide (64 ≤ i) = false from decide_eq_false (by omega),
        Bool.not_false, Bool.true_and, BitVec.getLsbD_zero]
    have hmsbf : x.msb = false := by rw [hmsb]; exact decide_eq_false (by omega)
    by_cases hi0 : i = 0
    · subst hi0
      simp only [show 63 + 0 < 64 by decide, ↓reduceIte, Nat.add_zero, hbit63]
      exact decide_eq_false (by omega)
    · simp only [show ¬(63 + i < 64) by omega, ↓reduceIte, hmsbf]
  · simp only [h, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_sshiftRight, show decide (64 ≤ i) = false from decide_eq_false (by omega),
        Bool.not_false, Bool.true_and, BitVec.getLsbD_allOnes, decide_eq_true hi]
    have hmsbt : x.msb = true := by rw [hmsb]; exact decide_eq_true (by omega)
    by_cases hi0 : i = 0
    · subst hi0
      simp only [show 63 + 0 < 64 by decide, ↓reduceIte, Nat.add_zero, hbit63]
      exact decide_eq_true (by omega)
    · simp only [show ¬(63 + i < 64) by omega, ↓reduceIte, hmsbt]

private theorem pow_sub_one_ident (A B : Nat) (hA : 1 ≤ A) :
    (A - 1) * (B + A * B) + B = A * (A * B) := by
  cases A with
  | zero => exact absurd hA (by decide)
  | succ k => simp only [Nat.add_sub_cancel]; ring

private theorem sub_sub_eq_add_int (U A B : Nat) :
    (((U + A : Nat) : Int) - ((U : Int) - (B : Int))) = ((A + B : Nat) : Int) := by
  simp only [Nat.cast_add]; ring

private theorem pow_sub_one_exp (e : Nat) :
    (2 ^ e - 1) * (2 ^ (4 * e) + 2 ^ (5 * e)) + 2 ^ (4 * e) = 2 ^ (6 * e) := by
  have h5 : 2 ^ (5 * e) = 2 ^ e * 2 ^ (4 * e) := by
    rw [← Nat.pow_add, show e + 4 * e = 5 * e by omega]
  have h6 : 2 ^ (6 * e) = 2 ^ e * (2 ^ e * 2 ^ (4 * e)) := by
    rw [← Nat.pow_add, ← Nat.pow_add, show e + (e + 4 * e) = 6 * e by omega]
  rw [h5, h6]
  exact pow_sub_one_ident (2 ^ e) (2 ^ (4 * e)) Nat.one_le_two_pow

private theorem pow_sub_one_64 :
    (2 ^ 64 - 1) * (2 ^ 256 + 2 ^ 320) + 2 ^ 256 = 2 ^ 384 := by
  simpa only [show 4 * 64 = 256 by decide, show 5 * 64 = 320 by decide, show 6 * 64 = 384 by decide]
    using pow_sub_one_exp 64

private theorem sub_sub_mod_eq_zero (U A B M : Nat) (h : A + B = M) :
    (((U + A : Nat) : Int) - ((U : Int) - (B : Int))) % (M : Int) = 0 := by
  rw [sub_sub_eq_add_int U A B, h, Int.emod_self]

private theorem signExtU4_six_mod (s : State) (xPtr : Nat) :
    ((signExtU4 s xPtr 6 : Int) - getS s xPtr 4) % ((2 ^ 384 : Nat) : Int) = 0 := by
  rw [signExtU4_six_eq, getS4_eq, sshift63_eq]
  by_cases hneg : (rdW s (xPtr + 24)).toNat < 2 ^ 63
  · rw [ite_eq_left_iff.mpr (fun h => absurd hneg h), ite_eq_left_iff.mpr (fun h => absurd hneg h),
        show (0#64).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero, sub_self, Int.zero_emod]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hneg), ite_eq_right_iff.mpr (fun h => absurd h hneg),
        BitVec.toNat_allOnes]
    exact sub_sub_mod_eq_zero _ _ _ _ pow_sub_one_64

/-- Relocatable 34-instruction exact 6-limb signed multiply-accumulate (`B8`).
Inputs: `x10 = accPtr` (6 signed limbs, writable), `x11 = xPtr` (4 signed limbs, readable,
disjoint from `accPtr`), `x12 = w` (signed `int64`), `x1 = pcAt ret`.
Updates `accPtr[0..5]` in place so `getS sf accPtr 6 ≡ getS s accPtr 6 + getS s xPtr 4 * w.toInt (mod 2^384)`. -/
def mac4x1SignedCode : List Instruction :=
  [ .base (.SRLI  .x13 .x12 (63 : BitVec 6))         -- 0:  addCarry = sgnBit ∈ {0, 1}
  , .base (.SUB   .x14 .x0  .x13)                    -- 1:  sw = 0 - sgnBit ∈ {0, -1}
  , .base (.XOR   .x12 .x12 .x14)                    -- 2:  w ^ sw
  , .base (.SUB   .x12 .x12 .x14)                    -- 3:  absW = |w|
  , .base (.LD    .x15 .x11 (BitVec.ofNat 12 24))    -- 4:  x3 = xPtr[3]
  , .base (.SRAI  .x15 .x15 (63 : BitVec 6))         -- 5:  sx = x3 >>>_a 63
  , .base (.ADDI  .x16 .x0  (0 : BitVec 12))         -- 6:  mulCarry = 0
  , .base (.ADDI  .x17 .x0  (0 : BitVec 12))         -- 7:  t = 0
  , .base (.ADDI  .x30 .x0  (BitVec.ofNat 12 4))     -- 8:  4
  , .base (.ADDI  .x31 .x0  (BitVec.ofNat 12 6))     -- 9:  6
  -- loop [10..32] (t = 0..5, ≤ 22 steps / ≤ 24 cycles per limb):
  , .base (.BLTU  .x17 .x30 (relBranchOff 10 13))    -- 10: if t < 4 goto load_xt (13)
  , .base (.ADDI  .x5  .x15 (0 : BitVec 12))         -- 11: xt = sx
  , .base (.JAL   .x0  (relJalOff 12 16))            -- 12: goto mul_xt (16)
  , .base (.SLLI  .x5  .x17 (3 : BitVec 6))          -- 13: 8 * t
  , .base (.ADD   .x5  .x11 .x5)                     -- 14: xPtr + 8 * t
  , .base (.LD    .x5  .x5  (0 : BitVec 12))         -- 15: xt = xPtr[t]
  -- mul_xt [16..32]:
  , .base (.MUL   .x6  .x5  .x12)                    -- 16: lo = xt * absW
  , .base (.MULHU .x7  .x5  .x12)                    -- 17: hi = mulhu(xt, absW)
  , .base (.ADD   .x6  .x6  .x16)                    -- 18: p_t = lo + mulCarry
  , .base (.SLTU  .x5  .x6  .x16)                    -- 19: mc1 = carry(lo + mulCarry)
  , .base (.ADD   .x16 .x7  .x5)                     -- 20: mulCarry' = hi + mc1
  , .base (.XOR   .x6  .x6  .x14)                    -- 21: term_t = p_t ^ sw
  , .base (.SLLI  .x28 .x17 (3 : BitVec 6))          -- 22: 8 * t
  , .base (.ADD   .x28 .x10 .x28)                    -- 23: accPtr + 8 * t
  , .base (.LD    .x29 .x28 (0 : BitVec 12))         -- 24: a = accPtr[t]
  , .base (.ADD   .x7  .x29 .x6)                     -- 25: s1 = a + term_t
  , .base (.SLTU  .x5  .x7  .x29)                    -- 26: c1 = carry(a + term_t)
  , .base (.ADD   .x29 .x7  .x13)                    -- 27: s2 = s1 + addCarry
  , .base (.SLTU  .x6  .x29 .x7)                     -- 28: c2 = carry(s1 + addCarry)
  , .base (.OR    .x13 .x5  .x6)                     -- 29: addCarry' = c1 | c2
  , .base (.SD    .x28 .x29 (0 : BitVec 12))         -- 30: accPtr[t] = s2
  , .base (.ADDI  .x17 .x17 (BitVec.ofNat 12 1))     -- 31: t += 1
  , .base (.BLTU  .x17 .x31 (relBranchOff 32 10))    -- 32: if t < 6 goto 10
  , .base (.JALR  .x0  .x1  (0 : BitVec 12))         -- 33: ret
  ]

theorem mac4x1SignedCode_length : mac4x1SignedCode.length = 34 := rfl

theorem mac4x1SignedCode_encodable : mac4x1SignedCode.all isEncodable = true := by
  simp only [mac4x1SignedCode, List.all_cons, List.all_nil, Bool.and_true, isEncodable,
    encodeInstr?, relBranchOff_even, relJalOff_even]
  rfl

/-- Helper A: setup `[0..9]` of `mac4x1SignedCode` (`10` steps). -/
private theorem mac4x1_setup {regions : MemoryRegions} {image : Image}
    {base accPtr xPtr : Nat} {w : BitVec 64} {s : State}
    (hslice : SliceAt image base mac4x1SignedCode)
    (hxBuf : BufOk regions image xPtr 4 false)
    (hpc : s.pc = pcAt base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 accPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 xPtr)
    (hx12 : s.getReg .x12 = w) :
    let sgnBit := w >>> 63
    let sw := 0#64 - sgnBit
    let absW := (w ^^^ sw) - sw
    ∃ s' : State, GuardedRuns regions image s s' 10 10 ∧
      s'.pc = pcAt (base + 10) ∧ s'.mem = s.mem ∧
      s'.getReg .x10 = BitVec.ofNat 64 accPtr ∧
      s'.getReg .x11 = BitVec.ofNat 64 xPtr ∧
      s'.getReg .x12 = absW ∧
      s'.getReg .x13 = sgnBit ∧
      s'.getReg .x14 = sw ∧
      s'.getReg .x15 = BitVec.sshiftRight (rdW s (xPtr + 24)) 63 ∧
      s'.getReg .x16 = 0#64 ∧ s'.getReg .x17 = 0#64 ∧
      s'.getReg .x30 = 4#64 ∧ s'.getReg .x31 = 6#64 ∧
      (∀ r, IsBabaiSaved r → s'.getReg r = s.getReg r) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx13_1, hr1⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx14_2, hr2⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx12_3, hr3⟩ :=
    step_xor_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx12_4, hr4⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 (by decide)
  have haddr : s4.getReg .x11 + signExtend12 (BitVec.ofNat 12 24) = BitVec.ofNat 64 (xPtr + 8 * 3) := by
    rw [hr4 .x11 (by decide), hr3 .x11 (by decide), hr2 .x11 (by decide), hr1 .x11 (by decide),
        hx11, bv64_add_sext12_nat (by decide)]
  obtain ⟨s5, r5, hpc5, hm5, hx15_5, hr5⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4)
      hpc4 hxBuf (by decide) haddr (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx15_6, hr6⟩ :=
    step_srai_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx16_7, hr7⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx17_8, hr8⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc7) hpc7 (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx30_9, hr9⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc8) hpc8 (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx31_10, hr10⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc9) hpc9 (by decide)
  have r110 := ((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10
  have hm10s : s10.mem = s.mem :=
    hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))
  have hm4s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hx13_1eq : s1.getReg .x13 = w >>> 63 := by
    rw [hx13_1, hx12]; rfl
  have hx14_2eq : s2.getReg .x14 = 0#64 - (w >>> 63) := by
    rw [hx14_2, getReg_x0, hx13_1eq]
  have hx12_4eq : s4.getReg .x12 = (w ^^^ (0#64 - (w >>> 63))) - (0#64 - (w >>> 63)) := by
    rw [hx12_4, hx12_3, hr2 .x12 (by decide), hr1 .x12 (by decide), hx12, hr3 .x14 (by decide), hx14_2eq]
  have hx15_6eq : s6.getReg .x15 = BitVec.sshiftRight (rdW s (xPtr + 24)) 63 := by
    rw [hx15_6, hx15_5]; unfold rdW MachineState.getMem; rw [hm4s]; rfl
  refine ⟨s10, r110, hpc10, hm10s,
    (hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans
      ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans
        ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans
          ((hr1 .x10 (by decide)).trans hx10))))))))),
    (hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans
      ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans
        ((hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans
          ((hr1 .x11 (by decide)).trans hx11))))))))),
    (hr10 .x12 (by decide)).trans ((hr9 .x12 (by decide)).trans ((hr8 .x12 (by decide)).trans
      ((hr7 .x12 (by decide)).trans ((hr6 .x12 (by decide)).trans ((hr5 .x12 (by decide)).trans hx12_4eq))))),
    (hr10 .x13 (by decide)).trans ((hr9 .x13 (by decide)).trans ((hr8 .x13 (by decide)).trans
      ((hr7 .x13 (by decide)).trans ((hr6 .x13 (by decide)).trans ((hr5 .x13 (by decide)).trans
        ((hr4 .x13 (by decide)).trans ((hr3 .x13 (by decide)).trans ((hr2 .x13 (by decide)).trans hx13_1eq)))))))),
    (hr10 .x14 (by decide)).trans ((hr9 .x14 (by decide)).trans ((hr8 .x14 (by decide)).trans
      ((hr7 .x14 (by decide)).trans ((hr6 .x14 (by decide)).trans ((hr5 .x14 (by decide)).trans
        ((hr4 .x14 (by decide)).trans ((hr3 .x14 (by decide)).trans hx14_2eq))))))),
    (hr10 .x15 (by decide)).trans ((hr9 .x15 (by decide)).trans ((hr8 .x15 (by decide)).trans
      ((hr7 .x15 (by decide)).trans hx15_6eq))),
    by rw [hr10 .x16 (by decide), hr9 .x16 (by decide), hr8 .x16 (by decide), hx16_7, sext12_zero],
    by rw [hr10 .x17 (by decide), hr9 .x17 (by decide), hx17_8, sext12_zero],
    by rw [hr10 .x30 (by decide), hx30_9, sext12_ofNat (by decide)],
    by rw [hx31_10, sext12_ofNat (by decide)],
    fun r hr => by
      have hne := isBabaiSaved_ne_s3Temps hr
      exact (hr10 r hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2).trans
        ((hr9 r hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans
          ((hr8 r hne.2.2.2.2.2.2.2.2.2.2.1).trans
            ((hr7 r hne.2.2.2.2.2.2.2.2.2.1).trans
              ((hr6 r hne.2.2.2.2.2.2.2.2.1).trans
                ((hr5 r hne.2.2.2.2.2.2.2.2.1).trans
                  ((hr4 r hne.2.2.2.2.2.1).trans
                    ((hr3 r hne.2.2.2.2.2.1).trans
                      ((hr2 r hne.2.2.2.2.2.2.2.1).trans
                        (hr1 r hne.2.2.2.2.2.2.1)))))))))⟩

/-- Helper B: limb-fetch `[10..15] → 16` (`≤ 4` steps). -/
private theorem mac4x1_fetchLimb {regions : MemoryRegions} {image : Image}
    {base xPtr t : Nat} {s st : State}
    (hslice : SliceAt image base mac4x1SignedCode)
    (hxBuf : BufOk regions image xPtr 4 false)
    (ht : t < 6) (hXeq : ∀ j, j < 4 → rdW st (xPtr + 8 * j) = rdW s (xPtr + 8 * j))
    (hpc : st.pc = pcAt (base + 10))
    (hx11 : st.getReg .x11 = BitVec.ofNat 64 xPtr)
    (hx15 : st.getReg .x15 = BitVec.sshiftRight (rdW s (xPtr + 24)) 63)
    (hx17 : st.getReg .x17 = BitVec.ofNat 64 t)
    (hx30 : st.getReg .x30 = 4#64) :
    ∃ u : State, GuardedRunsLe regions image st u 4 4 ∧
      u.pc = pcAt (base + 16) ∧ u.mem = st.mem ∧
      u.getReg .x5 = signExtLimb4 s xPtr t ∧
      (∀ r, r ≠ .x5 → u.getReg r = st.getReg r) := by
  by_cases ht4 : t < 4
  · obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ :=
      step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc) hpc
        (by rw [hx17, hx30, bv64_toNat_eq (by omega), show (4#64).toNat = 4 from rfl]; exact ht4)
        (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨u2, ru2, hpcu2, hmu2, hx5_2, hru2⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpcu1) hpcu1 (by decide)
    obtain ⟨u3, ru3, hpcu3, hmu3, hx5_3, hru3⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpcu2) hpcu2 (by decide)
    have haddr : u3.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (xPtr + 8 * t) := by
      rw [sext12_zero, BitVec.add_zero, hx5_3, hru2 .x11 (by decide), hru1 .x11, hx11,
          hx5_2, hru1 .x17, hx17, slli3_eq_mul8 (by omega), bv64_add]
    obtain ⟨u4, ru4, hpcu4, hmu4, hx5_4, hru4⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpcu3)
        hpcu3 hxBuf ht4 haddr (by decide)
    refine ⟨u4, GuardedRunsLe.of_exact (((ru1.thenDo ru2).thenDo ru3).thenDo ru4),
      hpcu4, hmu4.trans (hmu3.trans (hmu2.trans hmu1)), ?_,
      fun r hr => (hru4 r hr).trans ((hru3 r hr).trans ((hru2 r hr).trans (hru1 r)))⟩
    unfold signExtLimb4; simp only [ht4, ↓reduceIte]
    rw [hx5_4]; unfold rdW MachineState.getMem; rw [hmu3, hmu2, hmu1]
    exact hXeq t ht4
  · obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ :=
      step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc) hpc
        (by rw [hx17, hx30, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
    obtain ⟨u2, ru2, hpcu2, hmu2, hx5_2, hru2⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpcu1) hpcu1 (by decide)
    obtain ⟨u3, ru3, hpcu3, hmu3, hru3⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpcu2) hpcu2
        (pcAt_jl base (by omega) (by decide) (by decide))
    refine ⟨u3, (GuardedRunsLe.of_exact ((ru1.thenDo ru2).thenDo ru3)).mono (by decide) (by decide),
      hpcu3, hmu3.trans (hmu2.trans hmu1), ?_,
      fun r hr => (hru3 r).trans ((hru2 r hr).trans (hru1 r))⟩
    unfold signExtLimb4; simp only [ht4, ↓reduceIte]
    rw [hru3 .x5, hx5_2, hru1 .x15, hx15]

/-- Helper C: multiply-xor-add-store step `[16..31] → 32` (`16` steps, `18` cycles). -/
private theorem mac4x1_limbStep {regions : MemoryRegions} {image : Image}
    {base accPtr t : Nat} {xt absW sw mulCarry addCarry : BitVec 64} {u : State}
    (hslice : SliceAt image base mac4x1SignedCode)
    (hAccBuf : BufOk regions image accPtr 6 true)
    (ht : t < 6) (hacLe : addCarry.toNat ≤ 1)
    (hpc : u.pc = pcAt (base + 16))
    (hx5 : u.getReg .x5 = xt) (hx10 : u.getReg .x10 = BitVec.ofNat 64 accPtr)
    (hx12 : u.getReg .x12 = absW) (hx13 : u.getReg .x13 = addCarry)
    (hx14 : u.getReg .x14 = sw) (hx16 : u.getReg .x16 = mulCarry)
    (hx17 : u.getReg .x17 = BitVec.ofNat 64 t) :
    let pt := xt * absW + mulCarry
    let mc1 := if BitVec.ult pt mulCarry then 1#64 else 0#64
    let mc' := rv64_mulhu xt absW + mc1
    let term := pt ^^^ sw
    let a := rdW u (accPtr + 8 * t)
    let s1 := a + term
    let c1 := if BitVec.ult s1 a then 1#64 else 0#64
    let s2 := s1 + addCarry
    let c2 := if BitVec.ult s2 s1 then 1#64 else 0#64
    let ac' := c1 ||| c2
    ∃ v : State, GuardedRuns regions image u v 16 18 ∧
      v.pc = pcAt (base + 32) ∧
      rdW v (accPtr + 8 * t) = s2 ∧
      (∀ addr, addr < 2 ^ 64 → addr ≠ accPtr + 8 * t → rdW v addr = rdW u addr) ∧
      v.getReg .x13 = ac' ∧ v.getReg .x16 = mc' ∧
      v.getReg .x17 = BitVec.ofNat 64 (t + 1) ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x13 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x28 ∧ r ≠ .x29 →
        v.getReg r = u.getReg r) := by
  have _ := hacLe
  obtain ⟨v1, rv1, hpc1, hm1, hx6_1, hr1⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpc) hpc (by decide)
  obtain ⟨v2, rv2, hpc2, hm2, hx7_2, hr2⟩ :=
    step_mulhu_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨v3, rv3, hpc3, hm3, hx6_3, hr3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨v4, rv4, hpc4, hm4, hx5_4, hr4⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨v5, rv5, hpc5, hm5, hx16_5, hr5⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨v6, rv6, hpc6, hm6, hx6_6, hr6⟩ :=
    step_xor_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨v7, rv7, hpc7, hm7, hx28_7, hr7⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨v8, rv8, hpc8, hm8, hx28_8, hr8⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpc7) hpc7 (by decide)
  have r18 := ((((((rv1.thenDo rv2).thenDo rv3).thenDo rv4).thenDo rv5).thenDo rv6).thenDo rv7).thenDo rv8
  have hm8u : v8.mem = u.mem :=
    hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
  have hoth8 : ∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x16 ∧ r ≠ .x28 → v8.getReg r = u.getReg r := fun r hr =>
    (hr8 r hr.2.2.2.2).trans ((hr7 r hr.2.2.2.2).trans ((hr6 r hr.2.1).trans ((hr5 r hr.2.2.2.1).trans
      ((hr4 r hr.1).trans ((hr3 r hr.2.1).trans ((hr2 r hr.2.2.1).trans (hr1 r hr.2.1)))))))
  have hx6_3eq : v3.getReg .x6 = xt * absW + mulCarry := by
    rw [hx6_3, hr2 .x6 (by decide), hx6_1, hx5, hx12, hr2 .x16 (by decide), hr1 .x16 (by decide), hx16]
  have hx16_5eq : v5.getReg .x16 =
      rv64_mulhu xt absW + (if BitVec.ult (xt * absW + mulCarry) mulCarry then 1#64 else 0#64) := by
    rw [hx16_5, hr4 .x7 (by decide), hr3 .x7 (by decide), hx7_2, hr1 .x5 (by decide), hx5,
        hr1 .x12 (by decide), hx12, hx5_4, hx6_3eq, hr3 .x16 (by decide), hr2 .x16 (by decide),
        hr1 .x16 (by decide), hx16]
  have hx6_8eq : v8.getReg .x6 = (xt * absW + mulCarry) ^^^ sw := by
    rw [hr8 .x6 (by decide), hr7 .x6 (by decide), hx6_6, hr5 .x6 (by decide), hr4 .x6 (by decide),
        hx6_3eq, hr5 .x14 (by decide), hr4 .x14 (by decide), hr3 .x14 (by decide), hr2 .x14 (by decide),
        hr1 .x14 (by decide), hx14]
  have hx28_8eq : v8.getReg .x28 = BitVec.ofNat 64 (accPtr + 8 * t) := by
    rw [hx28_8, hr7 .x10 (by decide), hr6 .x10 (by decide), hr5 .x10 (by decide), hr4 .x10 (by decide),
        hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide), hx10,
        hx28_7, hr6 .x17 (by decide), hr5 .x17 (by decide), hr4 .x17 (by decide), hr3 .x17 (by decide),
        hr2 .x17 (by decide), hr1 .x17 (by decide), hx17, slli3_eq_mul8 (by omega), bv64_add]
  have haddr : v8.getReg .x28 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (accPtr + 8 * t) := by
    rw [sext12_zero, BitVec.add_zero, hx28_8eq]
  obtain ⟨v9, rv9, hpc9, hm9, hx29_9, hr9⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpc8)
      hpc8 hAccBuf.toRead ht haddr (by decide)
  obtain ⟨v10, rv10, hpc10, hm10, hx7_10, hr10⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hpc9) hpc9 (by decide)
  obtain ⟨v11, rv11, hpc11, hm11, hx5_11, hr11⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hpc10) hpc10 (by decide)
  obtain ⟨v12, rv12, hpc12, hm12, hx29_12, hr12⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hpc11) hpc11 (by decide)
  obtain ⟨v13, rv13, hpc13, hm13, hx6_13, hr13⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) hpc12) hpc12 (by decide)
  obtain ⟨v14, rv14, hpc14, hm14, hx13_14, hr14⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by decide) hpc13) hpc13 (by decide)
  have haddr14 : v14.getReg .x28 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (accPtr + 8 * t) := by
    rw [sext12_zero, BitVec.add_zero, hr14 .x28 (by decide), hr13 .x28 (by decide),
        hr12 .x28 (by decide), hr11 .x28 (by decide), hr10 .x28 (by decide), hr9 .x28 (by decide), hx28_8eq]
  obtain ⟨v15, rv15, hpc15, hrd15, hoth15, hr15⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by decide) hpc14)
      hpc14 hAccBuf ht haddr14
  obtain ⟨v16, rv16, hpc16, hm16, hx17_16, hr16⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 31) (by decide) hpc15) hpc15 (by decide)
  have r916 := ((((((rv9.thenDo rv10).thenDo rv11).thenDo rv12).thenDo rv13).thenDo rv14).thenDo rv15).thenDo rv16
  have hm14u : v14.mem = u.mem :=
    hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8u)))))
  have hx29_9eq : v9.getReg .x29 = rdW u (accPtr + 8 * t) := by
    rw [hx29_9]; unfold rdW MachineState.getMem; rw [hm8u]
  set a := rdW u (accPtr + 8 * t)
  set term := (xt * absW + mulCarry) ^^^ sw
  have hx7_10eq : v10.getReg .x7 = a + term := by
    rw [hx7_10, hx29_9eq, hr9 .x6 (by decide), hx6_8eq]
  have hx5_11eq : v11.getReg .x5 = if BitVec.ult (a + term) a then 1#64 else 0#64 := by
    rw [hx5_11, hx7_10eq, hr10 .x29 (by decide), hx29_9eq]
  have hx29_12eq : v12.getReg .x29 = (a + term) + addCarry := by
    rw [hx29_12, hr11 .x7 (by decide), hx7_10eq, hr11 .x13 (by decide), hr10 .x13 (by decide),
        hr9 .x13 (by decide), hoth8 .x13 (by decide), hx13]
  have hx6_13eq : v13.getReg .x6 = if BitVec.ult ((a + term) + addCarry) (a + term) then 1#64 else 0#64 := by
    rw [hx6_13, hx29_12eq, hr12 .x7 (by decide), hr11 .x7 (by decide), hx7_10eq]
  have hx13_14eq : v14.getReg .x13 =
      (if BitVec.ult (a + term) a then 1#64 else 0#64) |||
      (if BitVec.ult ((a + term) + addCarry) (a + term) then 1#64 else 0#64) := by
    rw [hx13_14, hr13 .x5 (by decide), hr12 .x5 (by decide), hx5_11eq, hx6_13eq]
  refine ⟨v16, r18.thenDo r916, hpc16, ?_, ?_,
    (hr16 .x13 (by decide)).trans ((hr15 .x13).trans hx13_14eq),
    (hr16 .x16 (by decide)).trans ((hr15 .x16).trans ((hr14 .x16 (by decide)).trans
      ((hr13 .x16 (by decide)).trans ((hr12 .x16 (by decide)).trans ((hr11 .x16 (by decide)).trans
        ((hr10 .x16 (by decide)).trans ((hr9 .x16 (by decide)).trans ((hr8 .x16 (by decide)).trans
          ((hr7 .x16 (by decide)).trans ((hr6 .x16 (by decide)).trans hx16_5eq)))))))))),
    ?_,
    fun r hr => (hr16 r hr.2.2.2.2.2.1).trans ((hr15 r).trans ((hr14 r hr.2.2.2.1).trans
      ((hr13 r hr.2.1).trans ((hr12 r hr.2.2.2.2.2.2.2).trans ((hr11 r hr.1).trans
        ((hr10 r hr.2.2.1).trans ((hr9 r hr.2.2.2.2.2.2.2).trans
          (hoth8 r ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.2.1⟩))))))))⟩
  · have h1 : rdW v16 (accPtr + 8 * t) = rdW v15 (accPtr + 8 * t) := by
      unfold rdW MachineState.getMem; rw [hm16]
    rw [h1, hrd15, hr14 .x29 (by decide), hr13 .x29 (by decide), hx29_12eq]
  · intro addr haddrLt hne
    have h1 : rdW v16 addr = rdW v15 addr := by unfold rdW MachineState.getMem; rw [hm16]
    rw [h1, hoth15 addr haddrLt hne]; unfold rdW MachineState.getMem; rw [hm14u]
  · rw [hx17_16, hr15 .x17, hr14 .x17 (by decide), hr13 .x17 (by decide), hr12 .x17 (by decide),
        hr11 .x17 (by decide), hr10 .x17 (by decide), hr9 .x17 (by decide),
        hoth8 .x17 (by decide), hx17, bv64_add_sext12_nat (by decide)]

/-- **Exact Specification of `mac4x1SignedCode` (`B8`):**
Runs in `≤ 156` cycles, touches ONLY `[accPtr, accPtr + 48)`, preserves `IsBabaiSaved`, and computes
exact `getS sf accPtr 6 ≡ getS s accPtr 6 + getS s xPtr 4 * w.toInt (mod 2^384)` for ALL 4-limb
signed `X` and ALL 64-bit signed `w`! -/
theorem mac4x1Signed_spec {regions : MemoryRegions} {image : Image}
    {base accPtr xPtr ret : Nat} {w : BitVec 64} {s : State}
    (hslice : SliceAt image base mac4x1SignedCode)
    (hAccBuf : BufOk regions image accPtr 6 true)
    (hxBuf : BufOk regions image xPtr 4 false)
    (hdisj : accPtr + 48 ≤ xPtr ∨ xPtr + 32 ≤ accPtr)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 accPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 xPtr)
    (hx12 : s.getReg .x12 = w) :
    ∃ sf : State, GuardedRunsLe regions image s sf 138 150 ∧
      sf.pc = pcAt ret ∧
      MemOnlyIn s sf accPtr (accPtr + 48) ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
      ((getS sf accPtr 6 - (getS s accPtr 6 + getS s xPtr 4 * w.toInt)) % ((2 ^ 384 : Nat) : Int) = 0) := by
  have hAccLt := hAccBuf.lt_pow64
  have hxLt := hxBuf.lt_pow64
  obtain ⟨s0, r0, hpc0, hm0, hx10_0, hx11_0, hx12_0, hx13_0, hx14_0, hx15_0,
      hx16_0, hx17_0, hx30_0, hx31_0, hsav0⟩ :=
    mac4x1_setup (regions := regions) hslice hxBuf hpc hx10 hx11 hx12
  set sgnBit := w >>> 63
  set sw := 0#64 - sgnBit
  set absW := (w ^^^ sw) - sw
  have hsgn_le : sgnBit.toNat ≤ 1 := by
    dsimp only [sgnBit]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := w.isLt; omega
  have hsw_val : sw = if sgnBit.toNat = 1 then BitVec.allOnes 64 else 0#64 := by
    have hcases : sgnBit = 0#64 ∨ sgnBit = 1#64 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsgn_le with h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
      · exact Or.inr (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    rcases hcases with h | h
    · rw [show sw = 0#64 - sgnBit from rfl, h]
      simp only [show (0#64).toNat = 0 from rfl, show ¬(0 = 1) by decide, ↓reduceIte]
      decide
    · rw [show sw = 0#64 - sgnBit from rfl, h]
      simp only [show (1#64).toNat = 1 from rfl, ↓reduceIte]
      decide
  have habs_val : absW.toNat = w.toInt.natAbs ∧
      (if sgnBit.toNat = 1 then -(absW.toNat : Int) else (absW.toNat : Int)) = w.toInt := by
    have hsgn_eq : sgnBit.toNat = if w.toNat < 2 ^ 63 then 0 else 1 := by
      dsimp only [sgnBit]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have := w.isLt; by_cases h : w.toNat < 2 ^ 63 <;> simp only [h, ↓reduceIte] <;> omega
    have hsw_srai : sw = BitVec.sshiftRight w 63 := by
      rw [hsw_val, hsgn_eq, sshift63_eq]
      by_cases h : w.toNat < 2 ^ 63 <;> simp only [h, ↓reduceIte, show ¬(0 = 1) by decide]
    have ha : absW.toNat = w.toInt.natAbs := by
      dsimp only [absW]; rw [hsw_srai]; exact bv64_abs_exact w
    refine ⟨ha, ?_⟩
    rw [ha, hsgn_eq, bv64_toInt_eq]
    have := w.isLt
    by_cases h : w.toNat < 2 ^ 63
    · simp only [h, ↓reduceIte, show ¬(0 = 1) by decide]; omega
    · simp only [h, ↓reduceIte]; omega
  -- Loop invariant `t = 0..6`: track exact signed equation
  -- `getU st accPtr t + addCarry * 2^(64*t) - (getU s accPtr t + sgnBit)
  --   = (if sgnBit = 1 then (2^(64*t) - 1) - (signExtU4 s xPtr t * absW - mulCarry * 2^(64*t))
  --      else (signExtU4 s xPtr t * absW - mulCarry * 2^(64*t)))`
  let Inv : Nat → State → Prop := fun t st =>
    st.pc = (if t < 6 then pcAt (base + 10) else pcAt (base + 33)) ∧
    MemOnlyIn s st accPtr (accPtr + 48) ∧
    (∀ j, t ≤ j → j < 6 → rdW st (accPtr + 8 * j) = rdW s (accPtr + 8 * j)) ∧
    st.getReg .x10 = BitVec.ofNat 64 accPtr ∧
    st.getReg .x11 = BitVec.ofNat 64 xPtr ∧
    st.getReg .x12 = absW ∧ st.getReg .x14 = sw ∧
    st.getReg .x15 = BitVec.sshiftRight (rdW s (xPtr + 24)) 63 ∧
    st.getReg .x17 = BitVec.ofNat 64 t ∧
    st.getReg .x30 = 4#64 ∧ st.getReg .x31 = 6#64 ∧
    (st.getReg .x13).toNat ≤ 1 ∧
    ((getU st accPtr t : Int) + ((st.getReg .x13).toNat : Int) * ((2 ^ (64 * t) : Nat) : Int) -
      (getU s accPtr t : Int) =
      if sgnBit.toNat = 1 then
        ((2 ^ (64 * t) : Nat) : Int) - ((signExtU4 s xPtr t * absW.toNat : Int) -
          ((st.getReg .x16).toNat : Int) * ((2 ^ (64 * t) : Nat) : Int))
      else
        (signExtU4 s xPtr t * absW.toNat : Int) -
          ((st.getReg .x16).toNat : Int) * ((2 ^ (64 * t) : Nat) : Int)) ∧
    (∀ r, IsBabaiSaved r → st.getReg r = s.getReg r)
  obtain ⟨s6, r6, hInv6⟩ :=
    loop_iter_le (regions := regions) (image := image) (Inv := Inv) (cSt := 21) (cCy := 23) 6
      (fun t ht st ⟨hpct, hmot, hremt, hx10t, hx11t, hx12t, hx14t, hx15t, hx17t,
          hx30t, hx31t, hacle, heqt, hsavt⟩ => by
        have hpc10 : st.pc = pcAt (base + 10) := by simpa only [ht, ↓reduceIte] using hpct
        have hXeq : ∀ j, j < 4 → rdW st (xPtr + 8 * j) = rdW s (xPtr + 8 * j) := fun j hj =>
          hmot (xPtr + 8 * j) (by omega) (by omega)
        obtain ⟨u, ru, hpcu, hmu, hx5u, hothu⟩ :=
          mac4x1_fetchLimb (regions := regions) hslice hxBuf ht hXeq hpc10 hx11t hx15t hx17t hx30t
        set xt := signExtLimb4 s xPtr t
        set mulCarry := st.getReg .x16
        set addCarry := st.getReg .x13
        obtain ⟨v, rv, hpcv, hrdv, hothv, hx13v, hx16v, hx17v, hothregv⟩ :=
          mac4x1_limbStep (regions := regions) hslice hAccBuf ht hacle hpcu hx5u
            ((hothu .x10 (by decide)).trans hx10t) ((hothu .x12 (by decide)).trans hx12t)
            ((hothu .x13 (by decide)).trans rfl) ((hothu .x14 (by decide)).trans hx14t)
            ((hothu .x16 (by decide)).trans rfl) ((hothu .x17 (by decide)).trans hx17t)
        have hmov : MemOnlyIn s v accPtr (accPtr + 48) :=
          hmot.trans ((MemOnlyIn.of_mem_eq hmu _ _).trans (fun a ha hd => hothv a ha (by omega)))
        have hremv : ∀ j, t + 1 ≤ j → j < 6 → rdW v (accPtr + 8 * j) = rdW s (accPtr + 8 * j) := fun j hj1 hj2 => by
          rw [hothv (accPtr + 8 * j) (by omega) (by omega)]
          have : rdW u (accPtr + 8 * j) = rdW st (accPtr + 8 * j) := by unfold rdW MachineState.getMem; rw [hmu]
          rw [this]; exact hremt j (by omega) hj2
        have hgetUv_t : getU v accPtr t = getU st accPtr t := by
          apply getU_congr; intro j hj
          rw [hothv (accPtr + 8 * j) (by omega) (by omega)]
          unfold rdW MachineState.getMem; rw [hmu]
        have ha_eq : rdW u (accPtr + 8 * t) = rdW s (accPtr + 8 * t) := by
          have : rdW u (accPtr + 8 * t) = rdW st (accPtr + 8 * t) := by unfold rdW MachineState.getMem; rw [hmu]
          rw [this]; exact hremt t (le_refl _) ht
        have hmc := mul_carry_step xt absW mulCarry
        have hac := add3_carry_step (rdW u (accPtr + 8 * t)) ((xt * absW + mulCarry) ^^^ sw) addCarry hacle
        have hx13v_le : (v.getReg .x13).toNat ≤ 1 := by rw [hx13v]; exact hac.1
        have heqv : (getU v accPtr (t + 1) : Int) + ((v.getReg .x13).toNat : Int) * ((2 ^ (64 * (t + 1)) : Nat) : Int) -
            (getU s accPtr (t + 1) : Int) =
            if sgnBit.toNat = 1 then
              ((2 ^ (64 * (t + 1)) : Nat) : Int) - ((signExtU4 s xPtr (t + 1) * absW.toNat : Int) -
                ((v.getReg .x16).toNat : Int) * ((2 ^ (64 * (t + 1)) : Nat) : Int))
            else
              (signExtU4 s xPtr (t + 1) * absW.toNat : Int) -
                ((v.getReg .x16).toNat : Int) * ((2 ^ (64 * (t + 1)) : Nat) : Int) := by
          have hpow : ((2 ^ (64 * (t + 1)) : Nat) : Int) = ((2 ^ 64 : Nat) : Int) * ((2 ^ (64 * t) : Nat) : Int) := by
            rw [show 64 * (t + 1) = 64 + 64 * t by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm],
                Nat.pow_add, Nat.cast_mul]
          have hgetUv_s : getU v accPtr (t + 1) = getU st accPtr t + (rdW v (accPtr + 8 * t)).toNat * 2 ^ (64 * t) := by
            rw [getU_succ, hgetUv_t]
          have hgetUs_s : getU s accPtr (t + 1) = getU s accPtr t + (rdW s (accPtr + 8 * t)).toNat * 2 ^ (64 * t) :=
            getU_succ s accPtr t
          have hse_s : signExtU4 s xPtr (t + 1) = signExtU4 s xPtr t + xt.toNat * 2 ^ (64 * t) := rfl
          have hterm_eq : (((xt * absW + mulCarry) ^^^ sw).toNat : Int) =
              if sgnBit.toNat = 1 then ((2 ^ 64 : Nat) : Int) - 1 - ((xt * absW + mulCarry).toNat : Int)
              else ((xt * absW + mulCarry).toNat : Int) := by
            rw [hsw_val]; set pt := xt * absW + mulCarry
            by_cases hs : sgnBit.toNat = 1
            · simp only [hs, ↓reduceIte]
              have hnot : (pt ^^^ BitVec.allOnes 64).toNat = 2 ^ 64 - 1 - pt.toNat := by
                rw [BitVec.xor_allOnes, BitVec.toNat_not]
              have hpt : pt.toNat + 1 ≤ 2 ^ 64 := pt.isLt
              rw [hnot]
              have hcast : ((2 ^ 64 - 1 - pt.toNat : Nat) : Int) + (pt.toNat : Int) + 1 = ((2 ^ 64 : Nat) : Int) := by
                have hn : (2 ^ 64 - 1 - pt.toNat) + pt.toNat + 1 = 2 ^ 64 := by clear * - hpt; omega
                exact_mod_cast hn
              linarith only [hcast]
            · simp only [hs, ↓reduceIte, BitVec.xor_zero]
          have hmcZ : ((xt * absW + mulCarry).toNat : Int) + ((v.getReg .x16).toNat : Int) * ((2 ^ 64 : Nat) : Int) =
              (xt.toNat : Int) * (absW.toNat : Int) + (mulCarry.toNat : Int) := by
            rw [hx16v]; exact_mod_cast hmc.2
          have hacZ : ((rdW v (accPtr + 8 * t)).toNat : Int) + ((v.getReg .x13).toNat : Int) * ((2 ^ 64 : Nat) : Int) =
              ((rdW s (accPtr + 8 * t)).toNat : Int) + (((xt * absW + mulCarry) ^^^ sw).toNat : Int) + (addCarry.toNat : Int) := by
            rw [hrdv, hx13v, ← ha_eq]; exact_mod_cast hac.2
          have ha'Z : ((rdW v (accPtr + 8 * t)).toNat : Int) =
              ((rdW s (accPtr + 8 * t)).toNat : Int) + (((xt * absW + mulCarry) ^^^ sw).toNat : Int) +
                (addCarry.toNat : Int) - ((v.getReg .x13).toNat : Int) * ((2 ^ 64 : Nat) : Int) := by
            linarith only [hacZ]
          have hptZ : ((xt * absW + mulCarry).toNat : Int) =
              (xt.toNat : Int) * (absW.toNat : Int) + (mulCarry.toNat : Int) -
                ((v.getReg .x16).toNat : Int) * ((2 ^ 64 : Nat) : Int) := by
            linarith only [hmcZ]
          rw [hgetUv_s, hgetUs_s, hse_s]
          simp only [Nat.cast_add, Nat.cast_mul]
          rw [hpow, ha'Z]
          have hringNeg : ∀ (guS acOld seT absW_ mcOld rsT xtT acNew mcNew P B : Int),
              (guS - acOld * P + (P - (seT * absW_ - mcOld * P)) +
                (rsT + (B - 1 - (xtT * absW_ + mcOld - mcNew * B)) + acOld - acNew * B) * P +
                acNew * (B * P) - (guS + rsT * P)) =
              B * P - ((seT + xtT * P) * absW_ - mcNew * (B * P)) := fun _ _ _ _ _ _ _ _ _ _ _ => by ring
          have hringPos : ∀ (guS acOld seT absW_ mcOld rsT xtT acNew mcNew P B : Int),
              (guS - acOld * P + (seT * absW_ - mcOld * P) +
                (rsT + (xtT * absW_ + mcOld - mcNew * B) + acOld - acNew * B) * P +
                acNew * (B * P) - (guS + rsT * P)) =
              (seT + xtT * P) * absW_ - mcNew * (B * P) := fun _ _ _ _ _ _ _ _ _ _ _ => by ring
          by_cases hs : sgnBit.toNat = 1
          · simp only [hs, ↓reduceIte] at heqt hterm_eq ⊢
            have hgu : (getU st accPtr t : Int) = (getU s accPtr t : Int) -
                (addCarry.toNat : Int) * ((2 ^ (64 * t) : Nat) : Int) +
                (((2 ^ (64 * t) : Nat) : Int) - ((signExtU4 s xPtr t * absW.toNat : Int) -
                  (mulCarry.toNat : Int) * ((2 ^ (64 * t) : Nat) : Int))) := by
              linarith only [heqt]
            rw [hterm_eq, hptZ, hgu]
            exact hringNeg _ _ _ _ _ _ _ _ _ _ _
          · simp only [hs, ↓reduceIte] at heqt hterm_eq ⊢
            have hgu : (getU st accPtr t : Int) = (getU s accPtr t : Int) -
                (addCarry.toNat : Int) * ((2 ^ (64 * t) : Nat) : Int) +
                ((signExtU4 s xPtr t * absW.toNat : Int) -
                  (mulCarry.toNat : Int) * ((2 ^ (64 * t) : Nat) : Int)) := by
              linarith only [heqt]
            rw [hterm_eq, hptZ, hgu]
            exact hringPos _ _ _ _ _ _ _ _ _ _ _
        have hsavv : ∀ r, IsBabaiSaved r → v.getReg r = s.getReg r := fun r hr => by
          have hne := isBabaiSaved_ne_s3Temps hr
          exact (hothregv r ⟨hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.1,
            hne.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.1⟩).trans
            ((hothu r hne.1).trans (hsavt r hr))
        have hx31v : v.getReg .x31 = 6#64 := (hothregv .x31 (by decide)).trans ((hothu .x31 (by decide)).trans hx31t)
        by_cases hnext : t + 1 < 6
        · obtain ⟨v2, rv2, hpcv2, hmv2, hrv2⟩ :=
            step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 32) (by decide) hpcv) hpcv
              (by rw [hx17v, hx31v, bv64_toNat_eq (by omega), show (6#64).toNat = 6 from rfl]; exact hnext)
              (pcAt_br base (by omega) (by decide) (by decide))
          refine ⟨v2, ((ru.thenDo (GuardedRunsLe.of_exact rv)).thenDo (GuardedRunsLe.of_exact rv2)).mono
              (by decide) (by decide),
            by simp only [hnext, ↓reduceIte]; exact hpcv2,
            hmov.trans (MemOnlyIn.of_mem_eq hmv2 _ _),
            fun j hj1 hj2 => by
              have : rdW v2 (accPtr + 8 * j) = rdW v (accPtr + 8 * j) := by unfold rdW MachineState.getMem; rw [hmv2]
              rw [this]; exact hremv j hj1 hj2,
            (hrv2 .x10).trans ((hothregv .x10 (by decide)).trans ((hothu .x10 (by decide)).trans hx10t)),
            (hrv2 .x11).trans ((hothregv .x11 (by decide)).trans ((hothu .x11 (by decide)).trans hx11t)),
            (hrv2 .x12).trans ((hothregv .x12 (by decide)).trans ((hothu .x12 (by decide)).trans hx12t)),
            (hrv2 .x14).trans ((hothregv .x14 (by decide)).trans ((hothu .x14 (by decide)).trans hx14t)),
            (hrv2 .x15).trans ((hothregv .x15 (by decide)).trans ((hothu .x15 (by decide)).trans hx15t)),
            (hrv2 .x17).trans hx17v,
            (hrv2 .x30).trans ((hothregv .x30 (by decide)).trans ((hothu .x30 (by decide)).trans hx30t)),
            (hrv2 .x31).trans hx31v, by rw [hrv2 .x13]; exact hx13v_le,
            by have hgv : getU v2 accPtr (t + 1) = getU v accPtr (t + 1) :=
                 getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmv2]
               rw [hgv, hrv2 .x13, hrv2 .x16]; exact heqv,
            fun r hr => (hrv2 r).trans (hsavv r hr)⟩
        · obtain ⟨v2, rv2, hpcv2, hmv2, hrv2⟩ :=
            step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 32) (by decide) hpcv) hpcv
              (by rw [hx17v, hx31v, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
          refine ⟨v2, ((ru.thenDo (GuardedRunsLe.of_exact rv)).thenDo (GuardedRunsLe.of_exact rv2)).mono
              (by decide) (by decide),
            by simp only [hnext, ↓reduceIte]; exact hpcv2,
            hmov.trans (MemOnlyIn.of_mem_eq hmv2 _ _),
            fun j hj1 hj2 => by
              have : rdW v2 (accPtr + 8 * j) = rdW v (accPtr + 8 * j) := by unfold rdW MachineState.getMem; rw [hmv2]
              rw [this]; exact hremv j hj1 hj2,
            (hrv2 .x10).trans ((hothregv .x10 (by decide)).trans ((hothu .x10 (by decide)).trans hx10t)),
            (hrv2 .x11).trans ((hothregv .x11 (by decide)).trans ((hothu .x11 (by decide)).trans hx11t)),
            (hrv2 .x12).trans ((hothregv .x12 (by decide)).trans ((hothu .x12 (by decide)).trans hx12t)),
            (hrv2 .x14).trans ((hothregv .x14 (by decide)).trans ((hothu .x14 (by decide)).trans hx14t)),
            (hrv2 .x15).trans ((hothregv .x15 (by decide)).trans ((hothu .x15 (by decide)).trans hx15t)),
            (hrv2 .x17).trans hx17v,
            (hrv2 .x30).trans ((hothregv .x30 (by decide)).trans ((hothu .x30 (by decide)).trans hx30t)),
            (hrv2 .x31).trans hx31v, by rw [hrv2 .x13]; exact hx13v_le,
            by have hgv : getU v2 accPtr (t + 1) = getU v accPtr (t + 1) :=
                 getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmv2]
               rw [hgv, hrv2 .x13, hrv2 .x16]; exact heqv,
            fun r hr => (hrv2 r).trans (hsavv r hr)⟩)
      ⟨by simp only [show 0 < 6 by decide, ↓reduceIte]; exact hpc0,
       MemOnlyIn.of_mem_eq hm0 _ _, fun j _ _ => by unfold rdW MachineState.getMem; rw [hm0],
       hx10_0, hx11_0, hx12_0, hx14_0, hx15_0, hx17_0, hx30_0, hx31_0,
       by rw [hx13_0]; exact hsgn_le,
       by rw [hx13_0, hx16_0, getU_zero, getU_zero]; unfold signExtU4
          by_cases hs : sgnBit.toNat = 1
          · simp only [hs, ↓reduceIte, show (0#64).toNat = 0 from rfl, Nat.mul_zero, pow_zero,
              Nat.cast_one, Nat.cast_zero, zero_mul, sub_zero, one_mul, zero_add]
          · simp only [hs, ↓reduceIte, show (0#64).toNat = 0 from rfl, Nat.mul_zero, pow_zero,
              Nat.cast_one, Nat.cast_zero, zero_mul, sub_zero, mul_one]
            have h0 : sgnBit.toNat = 0 := by clear * - hs hsgn_le; omega
            rw [h0]; rfl,
       hsav0⟩
  rcases hInv6 with ⟨hpc6, hmo6, _, _, _, _, _, _, _, _, _, _, heq6, hsav6⟩
  have hpc33 : s6.pc = pcAt (base + 33) := by simpa only [Nat.lt_irrefl, ↓reduceIte] using hpc6
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 33) (by decide) hpc33) hpc33
      ((hsav6 .x1 (by decide)).trans hra) hret
  refine ⟨sf, (((GuardedRunsLe.of_exact r0).thenDo r6).thenDo (GuardedRunsLe.of_exact rf)).mono
      (by decide) (by decide),
    hpcf, hmo6.trans (MemOnlyIn.of_mem_eq hmf _ _), fun r hr => (hrf r).trans (hsav6 r hr), ?_⟩
  have hgetUf : getU sf accPtr 6 = getU s6 accPtr 6 :=
    getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf]
  have hsub_mod : ∀ (U M : Int), (U - M - U) % M = 0 := fun U M => by
    rw [show U - M - U = -M by ring]
    exact Int.emod_eq_zero_of_dvd ⟨-1, (mul_neg_one _).symm⟩
  have hgetS_mod : ∀ st', ((getS st' accPtr 6 - (getU st' accPtr 6 : Int)) % ((2 ^ 384 : Nat) : Int)) = 0 := fun st' => by
    dsimp only [getS]
    split_ifs
    · rw [sub_self, Int.zero_emod]
    · rw [show (64 * 6 : Nat) = 384 by decide]
      exact hsub_mod _ _
  have hse_dvd : ((2 ^ 384 : Nat) : Int) ∣ (signExtU4 s xPtr 6 : Int) - getS s xPtr 4 :=
    Int.dvd_of_emod_eq_zero (signExtU4_six_mod s xPtr)
  obtain ⟨qX, hqX⟩ := hse_dvd
  have hsf_dvd : ((2 ^ 384 : Nat) : Int) ∣ getS sf accPtr 6 - (getU sf accPtr 6 : Int) :=
    Int.dvd_of_emod_eq_zero (hgetS_mod sf)
  have hs_dvd : ((2 ^ 384 : Nat) : Int) ∣ getS s accPtr 6 - (getU s accPtr 6 : Int) :=
    Int.dvd_of_emod_eq_zero (hgetS_mod s)
  obtain ⟨q1, hq1⟩ := hsf_dvd
  obtain ⟨q2, hq2⟩ := hs_dvd
  rw [hgetUf] at hq1
  have hqXW : ((signExtU4 s xPtr 6 : Int) - getS s xPtr 4) * (absW.toNat : Int) =
      ((2 ^ 384 : Nat) : Int) * (qX * (absW.toNat : Int)) := by rw [hqX, mul_assoc]
  apply Int.emod_eq_zero_of_dvd
  rw [show (64 * 6 : Nat) = 384 by decide] at heq6
  have hfin : ∀ (M384 : Int),
      getS sf accPtr 6 - (getU s6 accPtr 6 : Int) = M384 * q1 →
      getS s accPtr 6 - (getU s accPtr 6 : Int) = M384 * q2 →
      ((signExtU4 s xPtr 6 : Int) - getS s xPtr 4) * (absW.toNat : Int) = M384 * (qX * (absW.toNat : Int)) →
      ((getU s6 accPtr 6 : Int) + ((s6.getReg .x13).toNat : Int) * M384 - (getU s accPtr 6 : Int) =
        if sgnBit.toNat = 1 then
          M384 - ((signExtU4 s xPtr 6 : Int) * (absW.toNat : Int) - ((s6.getReg .x16).toNat : Int) * M384)
        else
          (signExtU4 s xPtr 6 : Int) * (absW.toNat : Int) - ((s6.getReg .x16).toNat : Int) * M384) →
      M384 ∣ getS sf accPtr 6 - (getS s accPtr 6 + getS s xPtr 4 * w.toInt) := by
    intro M384 h1 h2 hXW h6
    by_cases hs : sgnBit.toNat = 1
    · simp only [hs, ↓reduceIte] at h6 habs_val
      refine ⟨q1 - q2 + 1 - ((s6.getReg .x13).toNat : Int) + ((s6.getReg .x16).toNat : Int) - qX * (absW.toNat : Int), ?_⟩
      rw [← habs_val.2]
      have hcomb : getS sf accPtr 6 - (getS s accPtr 6 + getS s xPtr 4 * -(absW.toNat : Int)) =
          (getS sf accPtr 6 - (getU s6 accPtr 6 : Int)) - (getS s accPtr 6 - (getU s accPtr 6 : Int)) +
          ((getU s6 accPtr 6 : Int) + ((s6.getReg .x13).toNat : Int) * M384 - (getU s accPtr 6 : Int)) -
          ((signExtU4 s xPtr 6 : Int) - getS s xPtr 4) * (absW.toNat : Int) +
          (signExtU4 s xPtr 6 : Int) * (absW.toNat : Int) -
          ((s6.getReg .x13).toNat : Int) * M384 := by ring
      rw [hcomb, h1, h2, h6, hXW]; ring
    · simp only [hs, ↓reduceIte] at h6 habs_val
      refine ⟨q1 - q2 - ((s6.getReg .x13).toNat : Int) - ((s6.getReg .x16).toNat : Int) + qX * (absW.toNat : Int), ?_⟩
      rw [← habs_val.2]
      have hcomb : getS sf accPtr 6 - (getS s accPtr 6 + getS s xPtr 4 * (absW.toNat : Int)) =
          (getS sf accPtr 6 - (getU s6 accPtr 6 : Int)) - (getS s accPtr 6 - (getU s accPtr 6 : Int)) +
          ((getU s6 accPtr 6 : Int) + ((s6.getReg .x13).toNat : Int) * M384 - (getU s accPtr 6 : Int)) +
          ((signExtU4 s xPtr 6 : Int) - getS s xPtr 4) * (absW.toNat : Int) -
          (signExtU4 s xPtr 6 : Int) * (absW.toNat : Int) -
          ((s6.getReg .x13).toNat : Int) * M384 := by ring
      rw [hcomb, h1, h2, h6, hXW]; ring
  exact hfin ((2 ^ 384 : Nat) : Int) hq1 hq2 hqXW heq6

end Submission.Tower
