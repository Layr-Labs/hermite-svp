import Submission.Step0.GenFPGramShift
import Submission.Step0Base.FPDualMath

/-!
# Verified Relocatable Fixed-Point Reversed Inverse Cholesky Setup (`GenFPDualSetup`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(myBase : Nat)`
and `Step0LeafBases`, preserving ALL `IsCalleeSaved` registers, ZERO hardcoded PCs, ZERO `sp`,
ZERO bare `by simp`, and ZERO `RiscvArtifact` imports:
- Computes `dualMU[m, t] = HermiteSVP.Gen.fpDualMU 384 q MU a m t` (7-limb signed lower-tri,
  stride `56` B) at `dualBuf + 56 * (m * (m - 1) / 2 + t)` for `0 ≤ t < m < q` (`2 ≤ q ≤ 28`).
- Computes `dualD[r] = HermiteSVP.Gen.fpDualD 384 q D a r` (14-limb signed, stride `112` B)
  at `dualBuf + 0x6000 + 112 * r` for `0 ≤ r < q`.
- Uses `dualBuf + 0x8000` (`115` words = `920` B) as scratch + save frame, leaving `muBase`,
  `dBase`, and all memory outside `[dualBuf, dualBuf + 8 * 16384)` untouched!
-/

set_option autoImplicit false

namespace Submission.Step0

open scoped BigOperators
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

-- =====================================================================
-- Section 1: Preconditions, Cycle Bound, and Pure Arithmetic Helpers
-- =====================================================================

/-- Overflow-freedom preconditions for `fpDualSetupCode` on block `[a, a + q)` (`FP_P = 384`). -/
structure DualSetupArithOk (q a : Nat) (MU : Nat → Nat → Int) (D : Nat → Int) : Prop where
  hD_pos     : ∀ r < q, 0 < D (a + r)
  hDualD_fit : ∀ r < q, HermiteSVP.Gen.fpDualD 384 q D a r < (2 : Int) ^ 895
  hLInv_fit  : ∀ i < q, ∀ j < i, |HermiteSVP.Gen.fpDualLInv 384 MU a i j| < (2 : Int) ^ 447
  hAcc_fit   : ∀ i < q, ∀ j < i, ∀ m, j + 1 ≤ m → m ≤ i →
    |MU (a + i) (a + j) + ∑ t ∈ Finset.Ico (j + 1) m,
      (HermiteSVP.Gen.fpDualLInv 384 MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ 384| < (2 : Int) ^ 511

/-- Explicit cycle/step bound for `fpDualSetupCode` on block size `q`. -/
def cyDualSetup (q : Nat) : Nat :=
  300 + q * (10 + q * (265 + q * 1610)) + q * 956800

private abbrev triIdx (u v : Nat) : Nat := u * (u - 1) / 2 + v

private theorem triIdx_lt {u v k : Nat} (hu : u < k) (hv : v < u) :
    triIdx u v < k * (k - 1) / 2 := by
  have h1 : (u + 1) * u ≤ k * (k - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : u * (u - 1) + 2 * u = (u + 1) * u := by
    cases u with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; ring
  unfold triIdx; omega

private theorem triIdx_inj {u1 v1 u2 v2 : Nat} (hv1 : v1 < u1) (hv2 : v2 < u2)
    (heq : triIdx u1 v1 = triIdx u2 v2) : u1 = u2 ∧ v1 = v2 := by
  by_cases h : u1 = u2
  · subst h; exact ⟨rfl, by unfold triIdx at heq; omega⟩
  · exfalso
    rcases Nat.lt_or_gt_of_ne h with hlt | hgt
    · have := triIdx_lt hlt hv1; unfold triIdx at heq this; omega
    · have := triIdx_lt hgt hv2; unfold triIdx at heq this; omega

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

private theorem isCalleeSaved_isNotTemp {r : Reg} (h : IsCalleeSaved r) : IsNotTemp r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem cs_ne_arg {r : Reg} (h : IsCalleeSaved r) :
    r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x28 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem rdW_mem_eq {s s' : State} (h : s'.mem = s.mem) (a : Nat) : rdW s' a = rdW s a := by
  unfold rdW MachineState.getMem; rw [h]

private theorem getS_mem_eq {s s' : State} (h : s'.mem = s.mem) (p L : Nat) : getS s' p L = getS s p L :=
  getS_congr fun _ _ => rdW_mem_eq h _

private theorem getU_mem_eq {s s' : State} (h : s'.mem = s.mem) (p L : Nat) : getU s' p L = getU s p L :=
  getU_congr fun _ _ => rdW_mem_eq h _

private theorem dualBuf_sub {regions : MemoryRegions} {image : Image} {dualBuf byteOff n : Nat}
    (hdual : BufOk regions image dualBuf 16384 true) (hal : byteOff % 8 = 0)
    (hb : byteOff + 8 * n ≤ 8 * 16384) :
    BufOk regions image (dualBuf + byteOff) n true := by
  have h := hdual.sub (off := byteOff / 8) (n := n) (by omega)
  rwa [show dualBuf + 8 * (byteOff / 8) = dualBuf + byteOff by omega] at h

private theorem scrBuf_sub {regions : MemoryRegions} {image : Image} {dualBuf off n : Nat}
    (hdual : BufOk regions image dualBuf 16384 true) (hal : off % 8 = 0) (hb : off + 8 * n ≤ 0x18000) :
    BufOk regions image (dualBuf + 0x8000 + off) n true := by
  have h := dualBuf_sub hdual (byteOff := 0x8000 + off) (n := n) (by omega) (by omega)
  rwa [show dualBuf + (0x8000 + off) = dualBuf + 0x8000 + off by omega] at h

private theorem muBuf_sub {regions : MemoryRegions} {image : Image} {muBase k u v : Nat}
    (hmu : BufOk regions image muBase (7 * (k * (k - 1) / 2)) false) (hu : u < k) (hv : v < u) :
    BufOk regions image (muBase + 56 * triIdx u v) 7 false := by
  have htri := triIdx_lt hu hv
  have h := hmu.sub (off := 7 * triIdx u v) (n := 7) (by omega)
  rwa [show muBase + 8 * (7 * triIdx u v) = muBase + 56 * triIdx u v by omega] at h

private theorem dBuf_sub {regions : MemoryRegions} {image : Image} {dBase k idx : Nat}
    (hd : BufOk regions image dBase (14 * k) false) (hidx : idx < k) :
    BufOk regions image (dBase + 112 * idx) 14 false := by
  have h := hd.sub (off := 14 * idx) (n := 14) (by omega)
  rwa [show dBase + 8 * (14 * idx) = dBase + 112 * idx by omega] at h

private theorem bv64_sub_ofNat {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv64_toNat_eq ha, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega

private theorem bv64_mul_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hab : a * b < 2 ^ 64) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, bv64_toNat_eq ha, bv64_toNat_eq hb, bv64_toNat_eq hab, Nat.mod_eq_of_lt hab]

private theorem srli1_eq_div2 {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> (1 : BitVec 6).toNat = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv64_toNat_eq hn, bv64_toNat_eq (by omega),
      show (1 : BitVec 6).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]

/-- Exact signed two's-complement negation from `biNeg_spec`. -/
private theorem getS_neg_of_biNeg {s s' : State} {dst pa L : Nat} (hL : 0 < L)
    (hmod : ((getU s' dst L : Int) + (getU s pa L : Int)) % (2 ^ (64 * L) : Int) = 0)
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ -getS s pa L)
    (hhi : -getS s pa L < (2 ^ (64 * L - 1) : Int)) :
    getS s' dst L = -getS s pa L := by
  refine getS_eq_val_of_getU hL hlo hhi ?_
  rw [sub_neg_eq_add, getS_eq_getU_sub_sign s pa L hL]
  split_ifs
  · simpa only [Int.sub_zero] using hmod
  · have hrew : (getU s' dst L : Int) + ((getU s pa L : Int) - (2 ^ (64 * L) : Int)) =
        ((getU s' dst L : Int) + (getU s pa L : Int)) + (-1 : Int) * (2 ^ (64 * L) : Int) := by ring
    rw [hrew, Int.add_mul_emod_self_right, hmod]

/-- A strictly positive signed `L`-limb integer has unsigned value equal to its signed value. -/
private theorem getU_eq_getS_of_pos {s : State} {ptr L : Nat} (_hL : 0 < L)
    (hpos : 0 < getS s ptr L) :
    (getU s ptr L : Int) = getS s ptr L ∧ 0 < getU s ptr L := by
  unfold getS at hpos ⊢; dsimp only at hpos ⊢
  by_cases h : getU s ptr L < 2 ^ (64 * L - 1)
  · simp only [h, ↓reduceIte] at hpos ⊢; exact ⟨trivial, by exact_mod_cast hpos⟩
  · simp only [h, ↓reduceIte] at hpos
    have hlt : (getU s ptr L : Int) < ((2 ^ (64 * L) : Nat) : Int) := by exact_mod_cast getU_lt s ptr L
    omega

-- =====================================================================
-- Section 2: Relocatable `fpDualSetupCode` (134 instrs)
-- =====================================================================

private def tri56Code (rd baseReg : Reg) : List Instruction :=
  [ .base (.ADDI .x6 .x5 (BitVec.ofInt 12 (-1))), .base (.MUL .x6 .x5 .x6),
    .base (.SRLI .x6 .x6 (1 : BitVec 6)), .base (.ADD .x6 .x6 .x28),
    .base (.ADDI .x7 .x0 (56 : BitVec 12)), .base (.MUL .x6 .x6 .x7), .base (.ADD rd baseReg .x6) ]

private def mul112Code (rs rd baseReg : Reg) : List Instruction :=
  [ .base (.ADDI .x6 .x0 (112 : BitVec 12)), .base (.MUL .x5 rs .x6), .base (.ADD rd baseReg .x5) ]

private theorem tri56Code_len (rd baseReg : Reg) : (tri56Code rd baseReg).length = 7 := rfl

private theorem mul112Code_len (rs rd baseReg : Reg) : (mul112Code rs rd baseReg).length = 3 := rfl

/-- Relocatable `fpDualSetupCode` (134 instrs): computes `dualMU` (`7`-limb signed lower-tri at
`dualBuf + 0`) and `dualD` (`14`-limb signed at `dualBuf + 0x6000`) using `dualBuf + 0x8000`
(`920` B) as scratch + save frame.
Args: `x10 = muBase`, `x11 = dBase`, `x12 = a`, `x13 = q` (`2 ≤ q ≤ 28`), `x14 = dualBuf`,
`ra = pcAt ret`. Preserves ALL `IsCalleeSaved` registers! -/
def fpDualSetupCode (myBase : Nat) (B : Step0LeafBases) : List Instruction :=
  [ -- Prologue: save x1, x8, x9, x18..x25 at scr = dualBuf + 0x8000 & init regs (0..19)
    .base (.LUI  .x5  (8 : BitVec 20)), .base (.ADD .x5 .x14 .x5)
  , .base (.SD .x5 .x1  (BitVec.ofNat 12 0)),  .base (.SD .x5 .x8  (BitVec.ofNat 12 8))
  , .base (.SD .x5 .x9  (BitVec.ofNat 12 16)), .base (.SD .x5 .x18 (BitVec.ofNat 12 24))
  , .base (.SD .x5 .x19 (BitVec.ofNat 12 32)), .base (.SD .x5 .x20 (BitVec.ofNat 12 40))
  , .base (.SD .x5 .x21 (BitVec.ofNat 12 48)), .base (.SD .x5 .x22 (BitVec.ofNat 12 56))
  , .base (.SD .x5 .x23 (BitVec.ofNat 12 64)), .base (.SD .x5 .x24 (BitVec.ofNat 12 72))
  , .base (.SD .x5 .x25 (BitVec.ofNat 12 80))
  , .base (.ADDI .x8  .x5  (0 : BitVec 12)), .base (.ADDI .x9  .x14 (0 : BitVec 12))
  , .base (.ADDI .x18 .x10 (0 : BitVec 12)), .base (.ADDI .x19 .x11 (0 : BitVec 12))
  , .base (.ADDI .x20 .x12 (0 : BitVec 12)), .base (.ADDI .x21 .x13 (0 : BitVec 12))
  , .base (.ADDI .x25 .x13 (BitVec.ofInt 12 (-1)))
    -- Phase 1: dualMU[q-1-j, q-1-i] = fpDualLInv 384 MU a i j (20..86)
  , .base (.ADDI .x22 .x0  (1 : BitVec 12)), .base (.BGEU .x22 .x21 (relBranchOff 21 87))
  , .base (.ADDI .x23 .x22 (0 : BitVec 12)), .base (.BEQ  .x23 .x0  (relBranchOff 23 85))
  , .base (.ADDI .x23 .x23 (BitVec.ofInt 12 (-1)))
  , .base (.ADD  .x5  .x20 .x22), .base (.ADD  .x28 .x20 .x23)
    -- 27..33: tri56 .x11 .x18 (&MU[a+i, a+j])
  , .base (.ADDI .x6 .x5 (BitVec.ofInt 12 (-1))), .base (.MUL .x6 .x5 .x6), .base (.SRLI .x6 .x6 (1 : BitVec 6))
  , .base (.ADD .x6 .x6 .x28), .base (.ADDI .x7 .x0 (56 : BitVec 12)), .base (.MUL .x6 .x6 .x7), .base (.ADD .x11 .x18 .x6)
    -- 34..41: biSext(acc, &MU, 7, 8); t = j + 1; if t >= i goto 68; q-1-t, q-1-i
  , .base (.ADDI .x10 .x8 (BitVec.ofNat 12 96)), .base (.ADDI .x12 .x0 (BitVec.ofNat 12 7))
  , .base (.ADDI .x13 .x0 (BitVec.ofNat 12 8)),  .base (.JAL .x1 (relJalOff (myBase + 37) B.bSext))
  , .base (.ADDI .x24 .x23 (BitVec.ofNat 12 1)), .base (.BGEU .x24 .x22 (relBranchOff 39 68))
  , .base (.SUB  .x5  .x25 .x24), .base (.SUB .x28 .x25 .x22)
    -- 42..48: tri56 .x11 .x9 (&dualMU[q-1-t, q-1-i])
  , .base (.ADDI .x6 .x5 (BitVec.ofInt 12 (-1))), .base (.MUL .x6 .x5 .x6), .base (.SRLI .x6 .x6 (1 : BitVec 6))
  , .base (.ADD .x6 .x6 .x28), .base (.ADDI .x7 .x0 (56 : BitVec 12)), .base (.MUL .x6 .x6 .x7), .base (.ADD .x11 .x9 .x6)
  , .base (.ADD  .x5  .x20 .x24), .base (.ADD .x28 .x20 .x23)
    -- 51..57: tri56 .x12 .x18 (&MU[a+t, a+j])
  , .base (.ADDI .x6 .x5 (BitVec.ofInt 12 (-1))), .base (.MUL .x6 .x5 .x6), .base (.SRLI .x6 .x6 (1 : BitVec 6))
  , .base (.ADD .x6 .x6 .x28), .base (.ADDI .x7 .x0 (56 : BitVec 12)), .base (.MUL .x6 .x6 .x7), .base (.ADD .x12 .x18 .x6)
    -- 58..67: biMulS; biAdd(acc, acc, prod+48, 8); t++; goto 39
  , .base (.ADDI .x10 .x8 (BitVec.ofNat 12 160)), .base (.ADDI .x13 .x0 (7 : BitVec 12))
  , .base (.JAL  .x1 (relJalOff (myBase + 60) B.bMulS))
  , .base (.ADDI .x10 .x8 (BitVec.ofNat 12 96)),  .base (.ADDI .x11 .x8 (BitVec.ofNat 12 96))
  , .base (.ADDI .x12 .x8 (BitVec.ofNat 12 208)), .base (.ADDI .x13 .x0 (8 : BitVec 12))
  , .base (.JAL  .x1 (relJalOff (myBase + 65) B.bAdd))
  , .base (.ADDI .x24 .x24 (BitVec.ofNat 12 1)), .base (.JAL .x0 (relJalOff 67 39))
    -- 68..73: biNeg(acc, acc, 8); q-1-j, q-1-i
  , .base (.ADDI .x10 .x8 (BitVec.ofNat 12 96)), .base (.ADDI .x11 .x8 (BitVec.ofNat 12 96))
  , .base (.ADDI .x12 .x0 (8 : BitVec 12)),      .base (.JAL .x1 (relJalOff (myBase + 71) B.bNeg))
  , .base (.SUB  .x5  .x25 .x23), .base (.SUB .x28 .x25 .x22)
    -- 74..80: tri56 .x10 .x9 (&dualMU[q-1-j, q-1-i])
  , .base (.ADDI .x6 .x5 (BitVec.ofInt 12 (-1))), .base (.MUL .x6 .x5 .x6), .base (.SRLI .x6 .x6 (1 : BitVec 6))
  , .base (.ADD .x6 .x6 .x28), .base (.ADDI .x7 .x0 (56 : BitVec 12)), .base (.MUL .x6 .x6 .x7), .base (.ADD .x10 .x9 .x6)
    -- 81..86: biCopy(dst, acc, 7); goto 23; i++; goto 21
  , .base (.ADDI .x11 .x8 (BitVec.ofNat 12 96)), .base (.ADDI .x12 .x0 (BitVec.ofNat 12 7))
  , .base (.JAL  .x1 (relJalOff (myBase + 83) B.bCopy)), .base (.JAL .x0 (relJalOff 84 23))
  , .base (.ADDI .x22 .x22 (BitVec.ofNat 12 1)), .base (.JAL .x0 (relJalOff 86 21))
    -- Phase 2: dualD[r] = (D[a+q-1] * 2^384) / D[a+q-1-r] (87..121)
  , .base (.ADD  .x5  .x20 .x25)
  , .base (.ADDI .x6 .x0 (112 : BitVec 12)), .base (.MUL .x5 .x5 .x6), .base (.ADD .x11 .x19 .x5)
  , .base (.ADDI .x10 .x8 (BitVec.ofNat 12 272)), .base (.ADDI .x12 .x0 (14 : BitVec 12))
  , .base (.ADDI .x13 .x0 (6 : BitVec 12)), .base (.JAL .x1 (relJalOff (myBase + 94) B.bShlW))
  , .base (.LUI  .x5  (6 : BitVec 20)), .base (.ADD .x23 .x9 .x5)
  , .base (.ADDI .x22 .x0 (0 : BitVec 12)), .base (.BGEU .x22 .x21 (relBranchOff 98 122))
  , .base (.SUB  .x5  .x25 .x22), .base (.ADD .x5 .x20 .x5)
  , .base (.ADDI .x6 .x0 (112 : BitVec 12)), .base (.MUL .x5 .x5 .x6), .base (.ADD .x11 .x19 .x5)
  , .base (.ADDI .x10 .x8 (BitVec.ofNat 12 432)), .base (.ADDI .x12 .x0 (BitVec.ofNat 12 14))
  , .base (.ADDI .x13 .x0 (BitVec.ofNat 12 20)),  .base (.JAL .x1 (relJalOff (myBase + 107) B.bSext))
  , .base (.ADDI .x10 .x8 (BitVec.ofNat 12 592)), .base (.ADDI .x11 .x8 (BitVec.ofNat 12 752))
  , .base (.ADDI .x12 .x8 (BitVec.ofNat 12 272)), .base (.ADDI .x13 .x8 (BitVec.ofNat 12 432))
  , .base (.ADDI .x14 .x0 (20 : BitVec 12)), .base (.JAL .x1 (relJalOff (myBase + 113) B.bDivU))
  , .base (.ADDI .x6 .x0 (112 : BitVec 12)), .base (.MUL .x5 .x22 .x6), .base (.ADD .x10 .x23 .x5)
  , .base (.ADDI .x11 .x8 (BitVec.ofNat 12 592)), .base (.ADDI .x12 .x0 (BitVec.ofNat 12 14))
  , .base (.JAL  .x1 (relJalOff (myBase + 119) B.bCopy))
  , .base (.ADDI .x22 .x22 (BitVec.ofNat 12 1)), .base (.JAL .x0 (relJalOff 121 98))
    -- Epilogue: restore x1, x25..x18, x9, x8 & ret (122..133)
  , .base (.LD .x1  .x8 (BitVec.ofNat 12 0)),  .base (.LD .x25 .x8 (BitVec.ofNat 12 80))
  , .base (.LD .x24 .x8 (BitVec.ofNat 12 72)), .base (.LD .x23 .x8 (BitVec.ofNat 12 64))
  , .base (.LD .x22 .x8 (BitVec.ofNat 12 56)), .base (.LD .x21 .x8 (BitVec.ofNat 12 48))
  , .base (.LD .x20 .x8 (BitVec.ofNat 12 40)), .base (.LD .x19 .x8 (BitVec.ofNat 12 32))
  , .base (.LD .x18 .x8 (BitVec.ofNat 12 24)), .base (.LD .x9  .x8 (BitVec.ofNat 12 16))
  , .base (.LD .x8  .x8 (BitVec.ofNat 12 8)),  .base (.JALR .x0 .x1 (0 : BitVec 12)) ]

theorem fpDualSetupCode_len (myBase : Nat) (B : Step0LeafBases) :
    (fpDualSetupCode myBase B).length = 134 := by
  simp only [fpDualSetupCode, List.length_cons, List.length_nil]

-- =====================================================================
-- Section 3: Context Bundle, Register State, and Micro-Block Lemmas
-- =====================================================================

private structure DualEnv (regions : MemoryRegions) (image : Image)
    (myBase muBase dBase a q dualBuf k : Nat) (B : Step0LeafBases)
    (MU : Nat → Nat → Int) (D : Nat → Int) : Prop where
  hslice   : SliceAt image myBase (fpDualSetupCode myBase B)
  hB       : B.SlicesOk image
  hmy      : myBase + 134 < 2 ^ 17
  hmu      : BufOk regions image muBase (7 * (k * (k - 1) / 2)) false
  hd       : BufOk regions image dBase (14 * k) false
  hdual    : BufOk regions image dualBuf 16384 true
  hdisj_md : dualBuf + 8 * 16384 ≤ muBase ∨ muBase + 56 * (k * (k - 1) / 2) ≤ dualBuf
  hdisj_dd : dualBuf + 8 * 16384 ≤ dBase ∨ dBase + 112 * k ≤ dualBuf
  haq      : a + q ≤ k
  hk       : k < 2 ^ 20
  hq2      : 2 ≤ q
  hq28     : q ≤ 28
  harith   : DualSetupArithOk q a MU D

private structure DualRegs (muBase dBase a q dualBuf : Nat) (s : State) : Prop where
  hx8  : s.getReg .x8  = BitVec.ofNat 64 (dualBuf + 0x8000)
  hx9  : s.getReg .x9  = BitVec.ofNat 64 dualBuf
  hx18 : s.getReg .x18 = BitVec.ofNat 64 muBase
  hx19 : s.getReg .x19 = BitVec.ofNat 64 dBase
  hx20 : s.getReg .x20 = BitVec.ofNat 64 a
  hx21 : s.getReg .x21 = BitVec.ofNat 64 q
  hx25 : s.getReg .x25 = BitVec.ofNat 64 (q - 1)

private theorem DualRegs.of_eq {muBase dBase a q dualBuf : Nat} {s s' : State}
    (h : DualRegs muBase dBase a q dualBuf s)
    (heq : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x22 → r ≠ .x23 → r ≠ .x24 → s'.getReg r = s.getReg r) :
    DualRegs muBase dBase a q dualBuf s' :=
  ⟨(heq .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.hx8,
   (heq .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.hx9,
   (heq .x18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.hx18,
   (heq .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.hx19,
   (heq .x20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.hx20,
   (heq .x21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.hx21,
   (heq .x25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.hx25⟩

private def saveRegAt (i : Nat) : Reg :=
  match i with
  | 0 => .x1  | 1 => .x8  | 2 => .x9  | 3 => .x18 | 4 => .x19 | 5 => .x20
  | 6 => .x21 | 7 => .x22 | 8 => .x23 | 9 => .x24 | _ => .x25

private def restSlotAt (i : Nat) : Nat :=
  match i with
  | 0 => 0 | 1 => 10 | 2 => 9 | 3 => 8 | 4 => 7 | 5 => 6
  | 6 => 5 | 7 => 4  | 8 => 3 | 9 => 2 | _ => 1

private theorem save_instr_at (myBase : Nat) (B : Step0LeafBases) (i : Nat) (hi : i < 11) :
    (fpDualSetupCode myBase B)[2 + i]'(by rw [fpDualSetupCode_len]; omega) =
      .base (.SD .x5 (saveRegAt i) (BitVec.ofNat 12 (8 * i))) := by
  match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => rfl

private theorem rest_instr_at (myBase : Nat) (B : Step0LeafBases) (i : Nat) (hi : i < 11) :
    (fpDualSetupCode myBase B)[122 + i]'(by rw [fpDualSetupCode_len]; omega) =
      .base (.LD (saveRegAt (restSlotAt i)) .x8 (BitVec.ofNat 12 (8 * restSlotAt i))) := by
  match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => rfl

private theorem rest_props :
    (∀ i : Fin 11, saveRegAt i.val ≠ .x5) ∧
    (∀ i : Fin 11, restSlotAt i.val < 11 ∧ saveRegAt (restSlotAt i.val) ≠ .x0 ∧
      .x26 ≠ saveRegAt (restSlotAt i.val) ∧ .x27 ≠ saveRegAt (restSlotAt i.val)) ∧
    (∀ i : Fin 10, .x8 ≠ saveRegAt (restSlotAt i.val)) ∧
    (∀ i j : Fin 11, i ≠ j → saveRegAt (restSlotAt i.val) ≠ saveRegAt (restSlotAt j.val)) := by
  decide

private structure DualSaveOk (s0 s : State) (dualBuf : Nat) : Prop where
  ws  : ∀ i < 11, rdW s (dualBuf + 0x8000 + 8 * i) = s0.getReg (saveRegAt i)
  r26 : s.getReg .x26 = s0.getReg .x26
  r27 : s.getReg .x27 = s0.getReg .x27

private theorem DualSaveOk.preserve {s0 s s' : State} {dualBuf : Nat} (h : DualSaveOk s0 s dualBuf)
    (hm : ∀ i < 11, rdW s' (dualBuf + 0x8000 + 8 * i) = rdW s (dualBuf + 0x8000 + 8 * i))
    (h26 : s'.getReg .x26 = s.getReg .x26) (h27 : s'.getReg .x27 = s.getReg .x27) :
    DualSaveOk s0 s' dualBuf :=
  ⟨fun i hi => (hm i hi).trans (h.ws i hi), h26.trans h.r26, h27.trans h.r27⟩

/-- 7-instruction lower-triangular 56-byte address helper (`base + 56 * triIdx u v`). -/
private theorem step_tri56_ex {regions : MemoryRegions} {image : Image}
    {idx u v base : Nat} {rd baseReg : Reg} {s : State}
    (hsl : SliceAt image idx (tri56Code rd baseReg))
    (hrd : rd ≠ .x0) (hb6 : baseReg ≠ .x6) (hb7 : baseReg ≠ .x7)
    (hpc : s.pc = pcAt idx) (hx5 : s.getReg .x5 = BitVec.ofNat 64 u)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 v) (hbase : s.getReg baseReg = BitVec.ofNat 64 base)
    (hu1 : 1 ≤ u) (hvu : v < u) (hu20 : u < 2 ^ 20) :
    ∃ s' : State, GuardedRuns regions image s s' 7 9 ∧ s'.pc = pcAt (idx + 7) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (base + 56 * triIdx u v) ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ rd → s'.getReg r = s.getReg r) := by
  have hu1_lt : u - 1 < 2 ^ 20 := by omega
  have hprod_lt : u * (u - 1) < 2 ^ 40 := by nlinarith
  have htri_lt : triIdx u v < 2 ^ 40 := by unfold triIdx; omega
  obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 0) (by rw [tri56Code_len]; decide) hpc) hpc (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by rw [tri56Code_len]; decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_srli_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by rw [tri56Code_len]; decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by rw [tri56Code_len]; decide) hpc3) hpc3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by rw [tri56Code_len]; decide) hpc4) hpc4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by rw [tri56Code_len]; decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hrd_7, hr7⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 6) (by rw [tri56Code_len]; decide) hpc6) hpc6 hrd
  have hv1 : s1.getReg .x6 = BitVec.ofNat 64 (u - 1) := by rw [hx6_1, hx5, bv64_sub_one (by omega) (by omega)]
  have hv2 : s2.getReg .x6 = BitVec.ofNat 64 (u * (u - 1)) := by
    rw [hx6_2, hr1 .x5 (by decide), hx5, hv1, bv64_mul_ofNat (by omega) (by omega) (by omega)]
  have hv3 : s3.getReg .x6 = BitVec.ofNat 64 (u * (u - 1) / 2) := by rw [hx6_3, hv2, srli1_eq_div2 (by omega)]
  have hv4 : s4.getReg .x6 = BitVec.ofNat 64 (triIdx u v) := by
    rw [hx6_4, hv3, hr3 .x28 (by decide), hr2 .x28 (by decide), hr1 .x28 (by decide), hx28, bv64_add]
  have hv6 : s6.getReg .x6 = BitVec.ofNat 64 (56 * triIdx u v) := by
    rw [hx6_6, hr5 .x6 (by decide), hv4, hx7_5, show signExtend12 (56 : BitVec 12) = BitVec.ofNat 64 56 by decide,
        bv64_mul_ofNat (by omega) (by decide) (by omega), Nat.mul_comm]
  refine ⟨s7, (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7,
    hpc7, hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))),
    by rw [hrd_7, hr6 baseReg hb6, hr5 baseReg hb7, hr4 baseReg hb6, hr3 baseReg hb6,
           hr2 baseReg hb6, hr1 baseReg hb6, hbase, hv6, bv64_add],
    fun r h6 h7' hrd' => (hr7 r hrd').trans ((hr6 r h6).trans ((hr5 r h7').trans
      ((hr4 r h6).trans ((hr3 r h6).trans ((hr2 r h6).trans (hr1 r h6))))))⟩

/-- 3-instruction stride-112 address helper (`base + 112 * n`). -/
private theorem step_mul112_ex {regions : MemoryRegions} {image : Image}
    {idx n base : Nat} {rs rd baseReg : Reg} {s : State}
    (hsl : SliceAt image idx (mul112Code rs rd baseReg))
    (hrd : rd ≠ .x0) (hrs6 : rs ≠ .x6) (hb5 : baseReg ≠ .x5) (hb6 : baseReg ≠ .x6)
    (hpc : s.pc = pcAt idx) (hrs : s.getReg rs = BitVec.ofNat 64 n)
    (hbase : s.getReg baseReg = BitVec.ofNat 64 base) (hn : n < 2 ^ 20) :
    ∃ s' : State, GuardedRuns regions image s s' 3 4 ∧ s'.pc = pcAt (idx + 3) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (base + 112 * n) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ rd → s'.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 0) (by rw [mul112Code_len]; decide) hpc) hpc (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by rw [mul112Code_len]; decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hrd_3, hr3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by rw [mul112Code_len]; decide) hpc2) hpc2 hrd
  have hv2 : s2.getReg .x5 = BitVec.ofNat 64 (112 * n) := by
    rw [hx5_2, hr1 rs hrs6, hrs, hx6_1, show signExtend12 (112 : BitVec 12) = BitVec.ofNat 64 112 by decide,
        bv64_mul_ofNat (by omega) (by decide) (by omega), Nat.mul_comm]
  refine ⟨s3, (r1.thenDo r2).thenDo r3, hpc3, hm3.trans (hm2.trans hm1),
    by rw [hrd_3, hr2 baseReg hb5, hr1 baseReg hb6, hbase, hv2, bv64_add],
    fun r h5 h6 hrd' => (hr3 r hrd').trans ((hr2 r h5).trans (hr1 r h6))⟩

/-- 4-instruction `biSext(scr + dstOff, x11, L1, L2)` call helper (`34..37` & `104..107`). -/
private theorem step_call_sext_scr {regions : MemoryRegions} {image : Image}
    {idx jalIdx dualBuf dstOff src L1 L2 : Nat} {B : Step0LeafBases} {s : State}
    (hB : B.SlicesOk image) (hidx : idx + 4 < 2 ^ 17) (hdual : BufOk regions image dualBuf 16384 true)
    (hsrc : BufOk regions image src L1 false) (hdst_al : dstOff % 8 = 0) (hdst_lt : dstOff < 2048)
    (hdst_b : dstOff + 8 * L2 ≤ 0x18000) (h1 : 1 ≤ L1) (h12 : L1 ≤ L2) (hL2 : L2 < 2048)
    (hdisj : dualBuf + 0x8000 + dstOff + 8 * L2 ≤ src ∨ src + 8 * L1 ≤ dualBuf + 0x8000 + dstOff)
    (hsl : SliceAt image idx
      [ .base (.ADDI .x10 .x8 (BitVec.ofNat 12 dstOff)), .base (.ADDI .x12 .x0 (BitVec.ofNat 12 L1)),
        .base (.ADDI .x13 .x0 (BitVec.ofNat 12 L2)), .base (.JAL .x1 (relJalOff jalIdx B.bSext)) ])
    (hjal : jalIdx = idx + 3) (hpc : s.pc = pcAt idx)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 (dualBuf + 0x8000))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src) :
    ∃ s' : State, GuardedRuns regions image s s' (8 * L1 + 6 * (L2 - L1) + 9) (8 * L1 + 6 * (L2 - L1) + 9) ∧
      s'.pc = pcAt (idx + 4) ∧ (∀ r, IsCalleeSaved r → r ≠ .x1 → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' (dualBuf + 0x8000 + dstOff) (dualBuf + 0x8000 + dstOff + 8 * L2) ∧
      getS s' (dualBuf + 0x8000 + dstOff) L2 = getS s src L1 := by
  subst hjal
  obtain ⟨t1, r1, hpc1, hm1, hx10_1, hr1⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 0) (by change 0 < 4; decide) hpc) hpc (by decide) hx8 hdst_lt
  obtain ⟨t2, r2, hpc2, hm2, hx12_2, hr2⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by change 1 < 4; decide) hpc1) hpc1 (by decide)
  obtain ⟨t3, r3, hpc3, hm3, hx13_3, hr3⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by change 2 < 4; decide) hpc2) hpc2 (by decide)
  obtain ⟨ts0, rjs, hpc_s0, hm_s0, hx1_s0, hr_s0⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by change 3 < 4; decide) hpc3) hpc3
      (pcAt_jl_small (by omega) hB.hbSext) (by decide)
  have hm_pre : ts0.mem = s.mem := hm_s0.trans (hm3.trans (hm2.trans hm1))
  obtain ⟨sf, rsext, hpcf, hmem, hreg, hval⟩ :=
    biSext_spec hB.hSext (scrBuf_sub hdual hdst_al hdst_b) hsrc h1 h12 (by omega) (Or.inr hdisj)
      (ret_lt_pow64_of_small (by omega)) hpc_s0 hx1_s0
      ((hr_s0 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans hx10_1)))
      ((hr_s0 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans
        ((hr1 .x11 (by decide)).trans hx11))))
      ((hr_s0 .x12 (by decide)).trans ((hr3 .x12 (by decide)).trans (hx12_2.trans (sext12_ofNat (by omega)))))
      ((hr_s0 .x13 (by decide)).trans (hx13_3.trans (sext12_ofNat hL2)))
  have rtot := (((r1.thenDo r2).thenDo r3).thenDo rjs).thenDo rsext
  refine ⟨sf, by simpa only [show 1 + 1 + 1 + 1 + (8 * L1 + 6 * (L2 - L1) + 5) = 8 * L1 + 6 * (L2 - L1) + 9 by omega] using rtot,
    by simpa only [show idx + 3 + 1 = idx + 4 by omega] using hpcf,
    fun r hcs h1' => (hreg r hcs).trans ((hr_s0 r h1').trans ((hr3 r (cs_ne_arg hcs).2.2.2.2.2.2.1).trans
      ((hr2 r (cs_ne_arg hcs).2.2.2.2.2.1).trans (hr1 r (cs_ne_arg hcs).2.2.2.1)))),
    fun a ha hd => by rw [hmem a ha hd, rdW_mem_eq hm_pre], by rw [hval, getS_mem_eq hm_pre]⟩

/-- 3-instruction `biCopy(x10, scr + srcOff, L)` call helper (`81..83` & `117..119`). -/
private theorem step_call_copy_from_scr {regions : MemoryRegions} {image : Image}
    {idx jalIdx dualBuf dst srcOff L : Nat} {B : Step0LeafBases} {s : State}
    (hB : B.SlicesOk image) (hidx : idx + 3 < 2 ^ 17) (hdual : BufOk regions image dualBuf 16384 true)
    (hdst : BufOk regions image dst L true) (hsrc_al : srcOff % 8 = 0) (hsrc_lt : srcOff < 2048)
    (hsrc_b : srcOff + 8 * L ≤ 0x18000) (hL : L < 2048)
    (hdisj : dst + 8 * L ≤ dualBuf + 0x8000 + srcOff ∨ dualBuf + 0x8000 + srcOff + 8 * L ≤ dst)
    (hsl : SliceAt image idx
      [ .base (.ADDI .x11 .x8 (BitVec.ofNat 12 srcOff)), .base (.ADDI .x12 .x0 (BitVec.ofNat 12 L)),
        .base (.JAL .x1 (relJalOff jalIdx B.bCopy)) ])
    (hjal : jalIdx = idx + 2) (hpc : s.pc = pcAt idx)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 (dualBuf + 0x8000))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst) :
    ∃ s' : State, GuardedRunsLe regions image s s' (6 + 8 * L) (6 + 8 * L) ∧
      s'.pc = pcAt (idx + 3) ∧ (∀ r, IsCalleeSaved r → r ≠ .x1 → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst (dst + 8 * L) ∧
      (∀ j < L, rdW s' (dst + 8 * j) = rdW s (dualBuf + 0x8000 + srcOff + 8 * j)) := by
  subst hjal
  obtain ⟨t1, r1, hpc1, hm1, hx11_1, hr1⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 0) (by change 0 < 3; decide) hpc) hpc (by decide) hx8 hsrc_lt
  obtain ⟨t2, r2, hpc2, hm2, hx12_2, hr2⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by change 1 < 3; decide) hpc1) hpc1 (by decide)
  obtain ⟨tc0, rjc, hpc_c0, hm_c0, hx1_c0, hr_c0⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by change 2 < 3; decide) hpc2) hpc2
      (pcAt_jl_small (by omega) hB.hbCopy) (by decide)
  have hm_pre : tc0.mem = s.mem := hm_c0.trans (hm2.trans hm1)
  obtain ⟨sf, rcopy, hpcf, hreg, hmem, hwr⟩ :=
    biCopy_spec hB.hCopy hdst (scrBuf_sub hdual hsrc_al hsrc_b).toRead (Or.inr hdisj) (by omega)
      (ret_lt_pow64_of_small (by omega)) hpc_c0 hx1_c0
      ((hr_c0 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10)))
      ((hr_c0 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans hx11_1))
      ((hr_c0 .x12 (by decide)).trans (hx12_2.trans (sext12_ofNat hL)))
  refine ⟨sf, ((GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo rjc)).thenDo rcopy).mono (by omega) (by omega),
    by simpa only [show idx + 2 + 1 = idx + 3 by omega] using hpcf,
    fun r hcs h1' => (hreg r (isCalleeSaved_isNotTemp hcs)).trans ((hr_c0 r h1').trans
      ((hr2 r (cs_ne_arg hcs).2.2.2.2.2.1).trans (hr1 r (cs_ne_arg hcs).2.2.2.2.1))),
    fun a ha hd => by rw [hmem a ha hd, rdW_mem_eq hm_pre],
    fun j hj => by rw [hwr j hj, rdW_mem_eq hm_pre]⟩

-- =====================================================================
-- Section 4: Prologue & Epilogue (Inductive Save/Restore — 13 + 7 + 12 steps)
-- =====================================================================

private theorem fpDualSetup_prologue_save {regions : MemoryRegions} {image : Image}
    {myBase dualBuf : Nat} {B : Step0LeafBases} {s0 : State}
    (hslice : SliceAt image myBase (fpDualSetupCode myBase B))
    (hdual : BufOk regions image dualBuf 16384 true)
    (hpc : s0.pc = pcAt myBase) (hx14 : s0.getReg .x14 = BitVec.ofNat 64 dualBuf) :
    ∃ s1 : State, GuardedRuns regions image s0 s1 13 13 ∧
      s1.pc = pcAt (myBase + 13) ∧ s1.getReg .x5 = BitVec.ofNat 64 (dualBuf + 0x8000) ∧
      (∀ r, r ≠ .x5 → s1.getReg r = s0.getReg r) ∧
      MemOnlyIn s0 s1 (dualBuf + 0x8000) (dualBuf + 0x8000 + 88) ∧ DualSaveOk s0 s1 dualBuf := by
  have hdual_lt := hdual.lt_pow64
  have hscr : BufOk regions image (dualBuf + 0x8000) 11 true := dualBuf_sub hdual (by decide) (by decide)
  obtain ⟨t1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by rw [fpDualSetupCode_len]; decide) hpc) hpc (by decide)
  obtain ⟨t2, r2, hpc2, hm2, hx5_2, hr2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by rw [fpDualSetupCode_len]; decide) hpc1) hpc1 (by decide)
  have hscr5 : t2.getReg .x5 = BitVec.ofNat 64 (dualBuf + 0x8000) := by
    rw [hx5_2, hr1 .x14 (by decide), hx14, hx5_1,
        show (((8 : BitVec 20).zeroExtend 32 <<< 12).signExtend 64) = BitVec.ofNat 64 0x8000 by decide, bv64_add]
  have hr_pre : ∀ r, r ≠ .x5 → t2.getReg r = s0.getReg r := fun r hr => (hr2 r hr).trans (hr1 r hr)
  have hsave : ∀ n ≤ 11, ∃ sn : State, GuardedRuns regions image t2 sn n n ∧
      sn.pc = pcAt (myBase + (2 + n)) ∧ (∀ r, sn.getReg r = t2.getReg r) ∧
      MemOnlyIn s0 sn (dualBuf + 0x8000) (dualBuf + 0x8000 + 8 * n) ∧
      (∀ j < n, rdW sn (dualBuf + 0x8000 + 8 * j) = s0.getReg (saveRegAt j)) := by
    intro n; induction n with
    | zero =>
      intro _; exact ⟨t2, GuardedRuns.zero _ _ _, hpc2, fun _ => rfl,
        MemOnlyIn.of_mem_eq (hm2.trans hm1) _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro hn; obtain ⟨sn, rn, hpcn, hregn, hmemn, hwn⟩ := ih (by omega)
      have hf : fetch image sn = some (.base (.SD .x5 (saveRegAt n) (BitVec.ofNat 12 (8 * n)))) := by
        have := fetch_of_slice hslice (k := 2 + n) (by rw [fpDualSetupCode_len]; omega) hpcn
        rwa [save_instr_at myBase B n (by omega)] at this
      obtain ⟨sn1, rstep, hpcn1, hwr, hfr, hrstep⟩ :=
        step_sd_buf_ex (regions := regions) (i := n) hf hpcn hscr (by omega)
          (by rw [hregn .x5, hscr5, bv64_add_sext12_nat (by omega)])
      refine ⟨sn1, rn.thenDo rstep, by rwa [show myBase + (2 + n) + 1 = myBase + (2 + (n + 1)) by omega] at hpcn1,
        fun r => (hrstep r).trans (hregn r),
        fun a ha hd => by rw [hfr a ha (by omega)]; exact hmemn a ha (by omega),
        fun j hj => by
          by_cases hjn : j = n
          · subst hjn; rw [hwr, hregn _, hr_pre _ (rest_props.1 ⟨j, by omega⟩)]
          · rw [hfr _ (by omega) (by omega)]; exact hwn j (by omega)⟩
  obtain ⟨sf, rsf, hpcf, hregf, hmemf, hwf⟩ := hsave 11 le_rfl
  refine ⟨sf, by simpa only [show 1 + 1 + 11 = 13 by decide] using (r1.thenDo r2).thenDo rsf,
    hpcf, (hregf .x5).trans hscr5, fun r hr => (hregf r).trans (hr_pre r hr), hmemf,
    ⟨hwf, (hregf .x26).trans (hr_pre .x26 (by decide)), (hregf .x27).trans (hr_pre .x27 (by decide))⟩⟩

private theorem fpDualSetup_prologue_init {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q dualBuf : Nat} {B : Step0LeafBases} {s0 s1 : State}
    (hslice : SliceAt image myBase (fpDualSetupCode myBase B))
    (hq2 : 2 ≤ q) (hq28 : q ≤ 28) (hpc : s1.pc = pcAt (myBase + 13))
    (hx5 : s1.getReg .x5 = BitVec.ofNat 64 (dualBuf + 0x8000))
    (hx10 : s1.getReg .x10 = BitVec.ofNat 64 muBase) (hx11 : s1.getReg .x11 = BitVec.ofNat 64 dBase)
    (hx12 : s1.getReg .x12 = BitVec.ofNat 64 a) (hx13 : s1.getReg .x13 = BitVec.ofNat 64 q)
    (hx14 : s1.getReg .x14 = BitVec.ofNat 64 dualBuf) (hsave : DualSaveOk s0 s1 dualBuf) :
    ∃ s2 : State, GuardedRuns regions image s1 s2 7 7 ∧ s2.pc = pcAt (myBase + 20) ∧ s2.mem = s1.mem ∧
      DualRegs muBase dBase a q dualBuf s2 ∧ DualSaveOk s0 s2 dualBuf := by
  obtain ⟨t1, r1, hpc1, hm1, hx8_1, hr1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by rw [fpDualSetupCode_len]; decide) hpc) hpc (by decide)
  obtain ⟨t2, r2, hpc2, hm2, hx9_2, hr2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by rw [fpDualSetupCode_len]; decide) hpc1) hpc1 (by decide)
  obtain ⟨t3, r3, hpc3, hm3, hx18_3, hr3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by rw [fpDualSetupCode_len]; decide) hpc2) hpc2 (by decide)
  obtain ⟨t4, r4, hpc4, hm4, hx19_4, hr4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by rw [fpDualSetupCode_len]; decide) hpc3) hpc3 (by decide)
  obtain ⟨t5, r5, hpc5, hm5, hx20_5, hr5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by rw [fpDualSetupCode_len]; decide) hpc4) hpc4 (by decide)
  obtain ⟨t6, r6, hpc6, hm6, hx21_6, hr6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by rw [fpDualSetupCode_len]; decide) hpc5) hpc5 (by decide)
  obtain ⟨t7, r7, hpc7, hm7, hx25_7, hr7⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by rw [fpDualSetupCode_len]; decide) hpc6) hpc6 (by decide)
  have hmt : t7.mem = s1.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
  have hkeep : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x25 →
      t7.getReg r = s1.getReg r := fun r h8 h9 h18 h19 h20 h21 h25 =>
    (hr7 r h25).trans ((hr6 r h21).trans ((hr5 r h20).trans ((hr4 r h19).trans ((hr3 r h18).trans ((hr2 r h9).trans (hr1 r h8))))))
  refine ⟨t7, (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7, hpc7, hmt,
    ⟨by rw [hr7 .x8 (by decide), hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide), hr2 .x8 (by decide), hx8_1, hx5],
     by rw [hr7 .x9 (by decide), hr6 .x9 (by decide), hr5 .x9 (by decide), hr4 .x9 (by decide), hr3 .x9 (by decide), hx9_2, hr1 .x14 (by decide), hx14],
     by rw [hr7 .x18 (by decide), hr6 .x18 (by decide), hr5 .x18 (by decide), hr4 .x18 (by decide), hx18_3, hr2 .x10 (by decide), hr1 .x10 (by decide), hx10],
     by rw [hr7 .x19 (by decide), hr6 .x19 (by decide), hr5 .x19 (by decide), hx19_4, hr3 .x11 (by decide), hr2 .x11 (by decide), hr1 .x11 (by decide), hx11],
     by rw [hr7 .x20 (by decide), hr6 .x20 (by decide), hx20_5, hr4 .x12 (by decide), hr3 .x12 (by decide), hr2 .x12 (by decide), hr1 .x12 (by decide), hx12],
     by rw [hr7 .x21 (by decide), hx21_6, hr5 .x13 (by decide), hr4 .x13 (by decide), hr3 .x13 (by decide), hr2 .x13 (by decide), hr1 .x13 (by decide), hx13],
     by rw [hx25_7, hr6 .x13 (by decide), hr5 .x13 (by decide), hr4 .x13 (by decide), hr3 .x13 (by decide), hr2 .x13 (by decide), hr1 .x13 (by decide), hx13, bv64_sub_one (by omega) (by omega)]⟩,
    hsave.preserve (fun _ _ => rdW_mem_eq hmt _)
      (hkeep .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hkeep .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))⟩

private theorem fpDualSetup_epilogue {regions : MemoryRegions} {image : Image}
    {myBase dualBuf ret : Nat} {B : Step0LeafBases} {s0 s : State}
    (hslice : SliceAt image myBase (fpDualSetupCode myBase B))
    (hdual : BufOk regions image dualBuf 16384 true) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt (myBase + 122)) (hra : s0.getReg .x1 = pcAt ret)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 (dualBuf + 0x8000)) (hsave : DualSaveOk s0 s dualBuf) :
    ∃ sf : State, GuardedRuns regions image s sf 12 12 ∧
      sf.pc = pcAt ret ∧ sf.mem = s.mem ∧ (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) := by
  have hscr : BufOk regions image (dualBuf + 0x8000) 11 false := (dualBuf_sub hdual (by decide) (by decide)).toRead
  have hload : ∀ n ≤ 11, ∃ sn : State, GuardedRuns regions image s sn n n ∧
      sn.pc = pcAt (myBase + (122 + n)) ∧ sn.mem = s.mem ∧
      (n < 11 → sn.getReg .x8 = BitVec.ofNat 64 (dualBuf + 0x8000)) ∧
      (∀ j < n, sn.getReg (saveRegAt (restSlotAt j)) = s0.getReg (saveRegAt (restSlotAt j))) ∧
      sn.getReg .x26 = s0.getReg .x26 ∧ sn.getReg .x27 = s0.getReg .x27 := by
    intro n; induction n with
    | zero =>
      intro _; exact ⟨s, GuardedRuns.zero _ _ _, hpc, rfl, fun _ => hx8,
        fun _ h => absurd h (Nat.not_lt_zero _), hsave.r26, hsave.r27⟩
    | succ n ih =>
      intro hn; obtain ⟨sn, rn, hpcn, hmn, hx8n, hrestn, h26n, h27n⟩ := ih (by omega)
      have hf : fetch image sn = some (.base (.LD (saveRegAt (restSlotAt n)) .x8 (BitVec.ofNat 12 (8 * restSlotAt n)))) := by
        have := fetch_of_slice hslice (k := 122 + n) (by rw [fpDualSetupCode_len]; omega) hpcn
        rwa [rest_instr_at myBase B n (by omega)] at this
      have hp := rest_props.2.1 ⟨n, by omega⟩
      have hslot : restSlotAt n < 11 := hp.1
      obtain ⟨sn1, rstep, hpcn1, hmstep, hld, hrstep⟩ :=
        step_ld_buf_ex (regions := regions) hf hpcn hscr hslot
          (by rw [hx8n (by omega), bv64_add_sext12_nat (by omega)]) hp.2.1
      refine ⟨sn1, rn.thenDo rstep, by rwa [show myBase + (122 + n) + 1 = myBase + (122 + (n + 1)) by omega] at hpcn1,
        hmstep.trans hmn,
        fun hlt11 => (hrstep .x8 (rest_props.2.2.1 ⟨n, by omega⟩)).trans (hx8n (by omega)),
        fun j hj => by
          by_cases hjn : j = n
          · subst hjn; rw [hld, rdW_mem_eq hmn, hsave.ws _ hp.1]
          · rw [hrstep _ (rest_props.2.2.2 ⟨j, by omega⟩ ⟨n, by omega⟩ (fun h => hjn (congrArg Fin.val h)))]
            exact hrestn j (by omega),
        (hrstep .x26 hp.2.2.1).trans h26n, (hrstep .x27 hp.2.2.2).trans h27n⟩
  obtain ⟨s11, r11, hpc11, hm11, _, hrest11, h26, h27⟩ := hload 11 le_rfl
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 133) (by rw [fpDualSetupCode_len]; decide) hpc11) hpc11
      ((hrest11 0 (by decide)).trans hra) hret
  refine ⟨sf, r11.thenDo rf, hpcf, hmf.trans hm11, fun r hcs => by
    rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hrf .x1).trans (hrest11 0 (by decide))
    · exact (hrf .x8).trans (hrest11 10 (by decide))
    · exact (hrf .x9).trans (hrest11 9 (by decide))
    · exact (hrf .x18).trans (hrest11 8 (by decide))
    · exact (hrf .x19).trans (hrest11 7 (by decide))
    · exact (hrf .x20).trans (hrest11 6 (by decide))
    · exact (hrf .x21).trans (hrest11 5 (by decide))
    · exact (hrf .x22).trans (hrest11 4 (by decide))
    · exact (hrf .x23).trans (hrest11 3 (by decide))
    · exact (hrf .x24).trans (hrest11 2 (by decide))
    · exact (hrf .x25).trans (hrest11 1 (by decide))
    · exact (hrf .x26).trans h26
    · exact (hrf .x27).trans h27⟩

-- =====================================================================
-- Section 5: Phase 1 — `dualMU` Triple Loop (`20..86`)
-- =====================================================================

/-- One inner `t`-loop iteration (`39..67`):
`acc += (dualMU[q-1-t, q-1-i] * MU[a+t, a+j]) / 2^384`, `t++`. -/
private theorem fpDualSetup_t_step {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q dualBuf k i j t : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {st : State}
    (env : DualEnv regions image myBase muBase dBase a q dualBuf k B MU D)
    (hiq : i < q) (hjt : j < t) (hti : t < i) (hpc : st.pc = pcAt (myBase + 39))
    (hregs : DualRegs muBase dBase a q dualBuf st)
    (hx22 : st.getReg .x22 = BitVec.ofNat 64 i) (hx23 : st.getReg .x23 = BitVec.ofNat 64 j)
    (hx24 : st.getReg .x24 = BitVec.ofNat 64 t)
    (hdmu_t : getS st (dualBuf + 56 * triIdx (q - 1 - t) (q - 1 - i)) 7 = HermiteSVP.Gen.fpDualLInv 384 MU a i t)
    (hmu_tj : getS st (muBase + 56 * triIdx (a + t) (a + j)) 7 = MU (a + t) (a + j))
    (hacc : getS st (dualBuf + 0x8000 + 96) 8 = MU (a + i) (a + j) + ∑ u ∈ Finset.Ico (j + 1) t,
      (HermiteSVP.Gen.fpDualLInv 384 MU a i u * MU (a + u) (a + j)) / (2 : Int) ^ 384) :
    ∃ st' : State, GuardedRunsLe regions image st st' 1610 1610 ∧
      st'.pc = pcAt (myBase + 39) ∧ DualRegs muBase dBase a q dualBuf st' ∧
      st'.getReg .x22 = BitVec.ofNat 64 i ∧ st'.getReg .x23 = BitVec.ofNat 64 j ∧
      st'.getReg .x24 = BitVec.ofNat 64 (t + 1) ∧
      st'.getReg .x26 = st.getReg .x26 ∧ st'.getReg .x27 = st.getReg .x27 ∧
      MemOnlyIn st st' (dualBuf + 0x8000 + 96) (dualBuf + 0x8000 + 272) ∧
      getS st' (dualBuf + 0x8000 + 96) 8 = MU (a + i) (a + j) + ∑ u ∈ Finset.Ico (j + 1) (t + 1),
        (HermiteSVP.Gen.fpDualLInv 384 MU a i u * MU (a + u) (a + j)) / (2 : Int) ^ 384 := by
  have hdual_lt := env.hdual.lt_pow64; have hmy := env.hmy; have haq := env.haq; have hk := env.hk; have hq28 := env.hq28
  have hlt_ti : (st.getReg .x24).toNat < (st.getReg .x22).toNat := by
    rw [hx24, hx22, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hti
  obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice env.hslice (k := 39) (by rw [fpDualSetupCode_len]; decide) hpc) hpc hlt_ti
  obtain ⟨t2, rt2, hpct2, hmt2, hx5_2, hrt2⟩ := step_sub_ex (regions := regions) (fetch_of_slice env.hslice (k := 40) (by rw [fpDualSetupCode_len]; decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx28_3, hrt3⟩ := step_sub_ex (regions := regions) (fetch_of_slice env.hslice (k := 41) (by rw [fpDualSetupCode_len]; decide) hpct2) hpct2 (by decide)
  obtain ⟨t4, rt4, hpct4, hmt4, hx11_4, hrt4⟩ :=
    step_tri56_ex (u := q - 1 - t) (v := q - 1 - i)
      (env.hslice.of_subslice_eq (off := 42) (by rw [fpDualSetupCode_len]; decide) rfl)
      (by decide) (by decide) (by decide) hpct3
      (by rw [hrt3 .x5 (by decide), hx5_2, hrt1 .x25, hregs.hx25, hrt1 .x24, hx24, bv64_sub_ofNat (by omega) (by omega)])
      (by rw [hx28_3, hrt2 .x25 (by decide), hrt1 .x25, hregs.hx25, hrt2 .x22 (by decide), hrt1 .x22, hx22, bv64_sub_ofNat (by omega) (by omega)])
      (by rw [hrt3 .x9 (by decide), hrt2 .x9 (by decide), hrt1 .x9, hregs.hx9]) (by omega) (by omega) (by omega)
  have hcs4 : ∀ r, IsCalleeSaved r → t4.getReg r = st.getReg r := fun r hcs =>
    (hrt4 r (cs_ne_arg hcs).2.1 (cs_ne_arg hcs).2.2.1 (cs_ne_arg hcs).2.2.2.2.1).trans
      ((hrt3 r (cs_ne_arg hcs).2.2.2.2.2.2.2.2).trans ((hrt2 r (cs_ne_arg hcs).1).trans (hrt1 r)))
  obtain ⟨t5, rt5, hpct5, hmt5, hx5_5, hrt5⟩ := step_add_ex (regions := regions) (fetch_of_slice env.hslice (k := 49) (by rw [fpDualSetupCode_len]; decide) hpct4) hpct4 (by decide)
  obtain ⟨t6, rt6, hpct6, hmt6, hx28_6, hrt6⟩ := step_add_ex (regions := regions) (fetch_of_slice env.hslice (k := 50) (by rw [fpDualSetupCode_len]; decide) hpct5) hpct5 (by decide)
  obtain ⟨t7, rt7, hpct7, hmt7, hx12_7, hrt7⟩ :=
    step_tri56_ex (u := a + t) (v := a + j)
      (env.hslice.of_subslice_eq (off := 51) (by rw [fpDualSetupCode_len]; decide) rfl)
      (by decide) (by decide) (by decide) hpct6
      (by rw [hrt6 .x5 (by decide), hx5_5, hcs4 .x20 (by decide), hregs.hx20, hcs4 .x24 (by decide), hx24, bv64_add])
      (by rw [hx28_6, hrt5 .x20 (by decide), hcs4 .x20 (by decide), hregs.hx20, hrt5 .x23 (by decide), hcs4 .x23 (by decide), hx23, bv64_add])
      (by rw [hrt6 .x18 (by decide), hrt5 .x18 (by decide), hcs4 .x18 (by decide), hregs.hx18]) (by omega) (by omega) (by omega)
  have hcs7 : ∀ r, IsCalleeSaved r → t7.getReg r = st.getReg r := fun r hcs =>
    (hrt7 r (cs_ne_arg hcs).2.1 (cs_ne_arg hcs).2.2.1 (cs_ne_arg hcs).2.2.2.2.2.1).trans
      ((hrt6 r (cs_ne_arg hcs).2.2.2.2.2.2.2.2).trans ((hrt5 r (cs_ne_arg hcs).1).trans (hcs4 r hcs)))
  obtain ⟨t8, rt8, hpct8, hmt8, hx10_8, hrt8⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice env.hslice (k := 58) (by rw [fpDualSetupCode_len]; decide) hpct7) hpct7 (by decide) ((hcs7 .x8 (by decide)).trans hregs.hx8) (by decide)
  obtain ⟨t9, rt9, hpct9, hmt9, hx13_9, hrt9⟩ := step_li12_ex (regions := regions) (fetch_of_slice env.hslice (k := 59) (by rw [fpDualSetupCode_len]; decide) hpct8) hpct8 (by decide)
  obtain ⟨tm0, rjm, hpc_m0, hm_m0, hx1_m0, hr_m0⟩ := step_jal_ex (regions := regions) (fetch_of_slice env.hslice (k := 60) (by rw [fpDualSetupCode_len]; decide) hpct9) hpct9 (pcAt_jl_small (by omega) env.hB.hbMulS) (by decide)
  have hm_m0_st : tm0.mem = st.mem :=
    hm_m0.trans (hmt9.trans (hmt8.trans (hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1))))))))
  have hcs_m0 : ∀ r, IsCalleeSaved r → r ≠ .x1 → tm0.getReg r = st.getReg r := fun r hcs h1 =>
    (hr_m0 r h1).trans ((hrt9 r (cs_ne_arg hcs).2.2.2.2.2.2.1).trans
      ((hrt8 r (cs_ne_arg hcs).2.2.2.1).trans (hcs7 r hcs)))
  have htri_dm : triIdx (q - 1 - t) (q - 1 - i) < 378 :=
    (triIdx_lt (k := 28) (by omega) (by omega)).trans_le (by decide)
  have htri_mu : triIdx (a + t) (a + j) < k * (k - 1) / 2 := triIdx_lt (by omega) (by omega)
  obtain ⟨u1, rmul, hpcu1, hreg_u1, hmem_u1, hmul_val⟩ :=
    biMulS_spec env.hB.hMulS (scrBuf_sub env.hdual (off := 160) (n := 2 * 7) (by decide) (by decide))
      (dualBuf_sub env.hdual (by omega) (by omega)).toRead (muBuf_sub env.hmu (by omega) (by omega))
      (Or.inr (by omega))
      (env.hdisj_md.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (by decide) (by decide) (ret_lt_pow64_of_small (by omega)) hpc_m0 hx1_m0
      ((hr_m0 .x10 (by decide)).trans ((hrt9 .x10 (by decide)).trans hx10_8))
      ((hr_m0 .x11 (by decide)).trans ((hrt9 .x11 (by decide)).trans ((hrt8 .x11 (by decide)).trans
        ((hrt7 .x11 (by decide) (by decide) (by decide)).trans ((hrt6 .x11 (by decide)).trans
          ((hrt5 .x11 (by decide)).trans hx11_4))))))
      ((hr_m0 .x12 (by decide)).trans ((hrt9 .x12 (by decide)).trans ((hrt8 .x12 (by decide)).trans hx12_7)))
      ((hr_m0 .x13 (by decide)).trans (hx13_9.trans (by decide)))
  have hcs_u1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → u1.getReg r = st.getReg r := fun r hcs h1 =>
    (hreg_u1 r (Or.inl hcs)).trans (hcs_m0 r hcs h1)
  have hx8_u1 : u1.getReg .x8 = BitVec.ofNat 64 (dualBuf + 0x8000) := (hcs_u1 .x8 (by decide) (by decide)).trans hregs.hx8
  obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice env.hslice (k := 61) (by rw [fpDualSetupCode_len]; decide) hpcu1) hpcu1 (by decide) hx8_u1 (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx11_a2, hra2⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice env.hslice (k := 62) (by rw [fpDualSetupCode_len]; decide) hpca1) hpca1 (by decide) ((hra1 .x8 (by decide)).trans hx8_u1) (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx12_a3, hra3⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice env.hslice (k := 63) (by rw [fpDualSetupCode_len]; decide) hpca2) hpca2 (by decide) ((hra2 .x8 (by decide)).trans ((hra1 .x8 (by decide)).trans hx8_u1)) (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx13_a4, hra4⟩ := step_li12_ex (regions := regions) (fetch_of_slice env.hslice (k := 64) (by rw [fpDualSetupCode_len]; decide) hpca3) hpca3 (by decide)
  obtain ⟨as0, rja, hpc_a0, hm_a0, hx1_a0, hr_a0⟩ := step_jal_ex (regions := regions) (fetch_of_slice env.hslice (k := 65) (by rw [fpDualSetupCode_len]; decide) hpca4) hpca4 (pcAt_jl_small (by omega) env.hB.hbAdd) (by decide)
  have hm_a0_u1 : as0.mem = u1.mem := hm_a0.trans (hma4.trans (hma3.trans (hma2.trans hma1)))
  have hcs_a0 : ∀ r, IsCalleeSaved r → r ≠ .x1 → as0.getReg r = st.getReg r := fun r hcs h1 =>
    (hr_a0 r h1).trans ((hra4 r (cs_ne_arg hcs).2.2.2.2.2.2.1).trans ((hra3 r (cs_ne_arg hcs).2.2.2.2.2.1).trans
      ((hra2 r (cs_ne_arg hcs).2.2.2.2.1).trans ((hra1 r (cs_ne_arg hcs).2.2.2.1).trans (hcs_u1 r hcs h1)))))
  have hacc8 := scrBuf_sub env.hdual (off := 96) (n := 8) (by decide) (by decide)
  obtain ⟨u2, radd, hpcu2, hreg_u2, hmem_u2, _, hsum_u2⟩ :=
    biAdd_spec env.hB.hAdd hacc8 hacc8.toRead
      (scrBuf_sub env.hdual (off := 208) (n := 8) (by decide) (by decide)).toRead
      (Or.inl rfl) (Or.inr (Or.inl (by omega))) (by decide) (ret_lt_pow64_of_small (by omega)) hpc_a0 hx1_a0
      ((hr_a0 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans ((hra3 .x10 (by decide)).trans
        ((hra2 .x10 (by decide)).trans hx10_a1))))
      ((hr_a0 .x11 (by decide)).trans ((hra4 .x11 (by decide)).trans ((hra3 .x11 (by decide)).trans hx11_a2)))
      ((hr_a0 .x12 (by decide)).trans ((hra4 .x12 (by decide)).trans hx12_a3))
      ((hr_a0 .x13 (by decide)).trans (hx13_a4.trans (by decide)))
  obtain ⟨u3, r66, hpcu3, hmu3, hx24_3, hru3⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice env.hslice (k := 66) (by rw [fpDualSetupCode_len]; decide) hpcu2) hpcu2
      (by decide) ((hreg_u2 .x24 (by decide)).trans ((hcs_a0 .x24 (by decide) (by decide)).trans hx24)) (by decide)
  obtain ⟨sf, r67, hpcf, hmf, hrf⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice env.hslice (k := 67) (by rw [fpDualSetupCode_len]; decide) hpcu3) hpcu3
      (pcAt_jl myBase (by omega) (by decide) (by decide))
  have hhi_val : getS as0 (dualBuf + 0x8000 + 208) 8 =
      (HermiteSVP.Gen.fpDualLInv 384 MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ 384 := by
    have hws := getS_word_shift u1 (dualBuf + 0x8000 + 160) 14 6 (by decide)
    rw [show dualBuf + 0x8000 + 160 + 8 * 6 = dualBuf + 0x8000 + 208 by omega] at hws
    rw [getS_mem_eq hm_a0_u1, hws, hmul_val, getS_mem_eq hm_m0_st, getS_mem_eq hm_m0_st, hdmu_t, hmu_tj]
  have hacc_as0 : getS as0 (dualBuf + 0x8000 + 96) 8 = MU (a + i) (a + j) + ∑ u ∈ Finset.Ico (j + 1) t,
      (HermiteSVP.Gen.fpDualLInv 384 MU a i u * MU (a + u) (a + j)) / (2 : Int) ^ 384 := by
    rw [← hacc]; exact getS_congr fun l hl => by
      rw [rdW_mem_eq hm_a0_u1, hmem_u1 _ (by omega) (by omega), rdW_mem_eq hm_m0_st]
  have hsum_step : MU (a + i) (a + j) + ∑ u ∈ Finset.Ico (j + 1) (t + 1),
        (HermiteSVP.Gen.fpDualLInv 384 MU a i u * MU (a + u) (a + j)) / (2 : Int) ^ 384 =
      (MU (a + i) (a + j) + ∑ u ∈ Finset.Ico (j + 1) t,
        (HermiteSVP.Gen.fpDualLInv 384 MU a i u * MU (a + u) (a + j)) / (2 : Int) ^ 384) +
        (HermiteSVP.Gen.fpDualLInv 384 MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ 384 := by
    rw [Finset.sum_Ico_succ_top (by omega)]; ring
  have hfit := env.harith.hAcc_fit i hiq j (by omega) (t + 1) (by omega) (by omega)
  have hcs_sf : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → sf.getReg r = st.getReg r := fun r hcs h1 h24 =>
    (hrf r).trans ((hru3 r h24).trans ((hreg_u2 r hcs).trans (hcs_a0 r hcs h1)))
  have r1 := ((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo
    rt7).thenDo rt8).thenDo rt9).thenDo rjm
  have r2 := (((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo rja
  have rtot := ((((GuardedRunsLe.of_exact r1).thenDo rmul).thenDo
    (GuardedRunsLe.of_exact r2)).thenDo radd).thenDo (GuardedRunsLe.of_exact (r66.thenDo r67))
  refine ⟨sf, rtot.mono (by omega) (by omega), hpcf, hregs.of_eq (fun r hcs h1 _ _ h24 => hcs_sf r hcs h1 h24),
    (hcs_sf .x22 (by decide) (by decide) (by decide)).trans hx22,
    (hcs_sf .x23 (by decide) (by decide) (by decide)).trans hx23,
    (hrf .x24).trans hx24_3, hcs_sf .x26 (by decide) (by decide) (by decide),
    hcs_sf .x27 (by decide) (by decide) (by decide),
    fun addr ha hd => by
      rw [rdW_mem_eq (hmf.trans hmu3), hmem_u2 addr ha (by omega),
          rdW_mem_eq hm_a0_u1, hmem_u1 addr ha (by omega), rdW_mem_eq hm_m0_st],
    by
      rw [getS_mem_eq (hmf.trans hmu3)]
      have hadd := getS_add_of_biAdd (hL := by decide) hsum_u2
        (by rw [hacc_as0, hhi_val, ← hsum_step]; exact (abs_lt.mp hfit).1.le)
        (by rw [hacc_as0, hhi_val, ← hsum_step]; exact (abs_lt.mp hfit).2)
      rw [hadd, hacc_as0, hhi_val, ← hsum_step]⟩

/-- Entry to `j`-loop iteration (`23..38`): decrement `j1 → j`, sign-extend `MU[a+i, a+j]` to `acc[0..7]`. -/
private theorem fpDualSetup_j_init {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q dualBuf k i j : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {st : State}
    (env : DualEnv regions image myBase muBase dBase a q dualBuf k B MU D)
    (hiq : i < q) (hji : j < i) (hpc : st.pc = pcAt (myBase + 23))
    (hregs : DualRegs muBase dBase a q dualBuf st)
    (hx22 : st.getReg .x22 = BitVec.ofNat 64 i) (hx23 : st.getReg .x23 = BitVec.ofNat 64 (j + 1))
    (hmu_ij : getS st (muBase + 56 * triIdx (a + i) (a + j)) 7 = MU (a + i) (a + j)) :
    ∃ st' : State, GuardedRunsLe regions image st st' 90 90 ∧
      st'.pc = pcAt (myBase + 39) ∧ DualRegs muBase dBase a q dualBuf st' ∧
      st'.getReg .x22 = BitVec.ofNat 64 i ∧ st'.getReg .x23 = BitVec.ofNat 64 j ∧
      st'.getReg .x24 = BitVec.ofNat 64 (j + 1) ∧
      st'.getReg .x26 = st.getReg .x26 ∧ st'.getReg .x27 = st.getReg .x27 ∧
      MemOnlyIn st st' (dualBuf + 0x8000 + 96) (dualBuf + 0x8000 + 160) ∧
      getS st' (dualBuf + 0x8000 + 96) 8 = MU (a + i) (a + j) := by
  have hmy := env.hmy; have haq := env.haq; have hk := env.hk; have hq28 := env.hq28
  have hnz : st.getReg .x23 ≠ st.getReg .x0 := by
    rw [hx23, getReg_x0]; intro h; have := congrArg BitVec.toNat h
    rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
  obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
    step_beq_nt_ex (regions := regions) (fetch_of_slice env.hslice (k := 23) (by rw [fpDualSetupCode_len]; decide) hpc) hpc hnz
  obtain ⟨t2, rt2, hpct2, hmt2, hx23_2, hrt2⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice env.hslice (k := 24) (by rw [fpDualSetupCode_len]; decide) hpct1) hpct1 (by decide)
  have hj2 : t2.getReg .x23 = BitVec.ofNat 64 j := by
    rw [hx23_2, hrt1 .x23, hx23, bv64_sub_one (by omega) (by omega), Nat.add_sub_cancel]
  obtain ⟨t3, rt3, hpct3, hmt3, hx5_3, hrt3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice env.hslice (k := 25) (by rw [fpDualSetupCode_len]; decide) hpct2) hpct2 (by decide)
  obtain ⟨t4, rt4, hpct4, hmt4, hx28_4, hrt4⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice env.hslice (k := 26) (by rw [fpDualSetupCode_len]; decide) hpct3) hpct3 (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx11_5, hrt5⟩ :=
    step_tri56_ex (u := a + i) (v := a + j)
      (env.hslice.of_subslice_eq (off := 27) (by rw [fpDualSetupCode_len]; decide) rfl)
      (by decide) (by decide) (by decide) hpct4
      (by rw [hrt4 .x5 (by decide), hx5_3, hrt2 .x20 (by decide), hrt1 .x20, hregs.hx20,
              hrt2 .x22 (by decide), hrt1 .x22, hx22, bv64_add])
      (by rw [hx28_4, hrt3 .x20 (by decide), hrt2 .x20 (by decide), hrt1 .x20, hregs.hx20,
              hrt3 .x23 (by decide), hj2, bv64_add])
      (by rw [hrt4 .x18 (by decide), hrt3 .x18 (by decide), hrt2 .x18 (by decide), hrt1 .x18, hregs.hx18]) (by omega) (by omega) (by omega)
  have hm5 : t5.mem = st.mem := hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1)))
  have hcs5 : ∀ r, IsCalleeSaved r → r ≠ .x23 → t5.getReg r = st.getReg r := fun r hcs h23 =>
    (hrt5 r (cs_ne_arg hcs).2.1 (cs_ne_arg hcs).2.2.1 (cs_ne_arg hcs).2.2.2.2.1).trans
      ((hrt4 r (cs_ne_arg hcs).2.2.2.2.2.2.2.2).trans ((hrt3 r (cs_ne_arg hcs).1).trans ((hrt2 r h23).trans (hrt1 r))))
  have hj5 : t5.getReg .x23 = BitVec.ofNat 64 j := by
    rw [hrt5 .x23 (by decide) (by decide) (by decide), hrt4 .x23 (by decide), hrt3 .x23 (by decide), hj2]
  have htri_mu : triIdx (a + i) (a + j) < k * (k - 1) / 2 := triIdx_lt (by omega) (by omega)
  obtain ⟨u1, rsext, hpcu1, hreg_u1, hmem_u1, hsext_val⟩ :=
    step_call_sext_scr env.hB (by omega) env.hdual (muBuf_sub env.hmu (by omega) (by omega))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (env.hdisj_md.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (env.hslice.of_subslice_eq (off := 34) (by rw [fpDualSetupCode_len]; change 34 + 4 ≤ 134; decide) rfl)
      (by omega) hpct5 ((hcs5 .x8 (by decide) (by decide)).trans hregs.hx8) hx11_5
  obtain ⟨sf, r38, hpcf, hmf, hx24_f, hrf⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice env.hslice (k := 38) (by rw [fpDualSetupCode_len]; decide) hpcu1) hpcu1
      (by decide) ((hreg_u1 .x23 (by decide) (by decide)).trans hj5) (by decide)
  have rtot := ((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo (rsext.thenDo r38)
  have hcs_f : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x23 → r ≠ .x24 → sf.getReg r = st.getReg r :=
    fun r hcs h1 h23 h24 => (hrf r h24).trans ((hreg_u1 r hcs h1).trans (hcs5 r hcs h23))
  refine ⟨sf, (GuardedRunsLe.of_exact rtot).mono (by omega) (by omega), hpcf,
    hregs.of_eq (fun r hcs h1 _ h23 h24 => hcs_f r hcs h1 h23 h24),
    (hcs_f .x22 (by decide) (by decide) (by decide) (by decide)).trans hx22,
    (hrf .x23 (by decide)).trans ((hreg_u1 .x23 (by decide) (by decide)).trans hj5), hx24_f,
    hcs_f .x26 (by decide) (by decide) (by decide) (by decide),
    hcs_f .x27 (by decide) (by decide) (by decide) (by decide),
    fun addr ha hd => by rw [rdW_mem_eq hmf, hmem_u1 addr ha (by omega), rdW_mem_eq hm5],
    by rw [getS_mem_eq hmf, hsext_val, getS_mem_eq hm5, hmu_ij]⟩

/-- Tail of `j`-loop iteration (`68..84`): negate `acc`, copy low 7 limbs to `dualMU[q-1-j, q-1-i]`, jump to `23`. -/
private theorem fpDualSetup_j_store {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q dualBuf k i j : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {st : State}
    (env : DualEnv regions image myBase muBase dBase a q dualBuf k B MU D)
    (hiq : i < q) (hji : j < i) (hpc : st.pc = pcAt (myBase + 68))
    (hregs : DualRegs muBase dBase a q dualBuf st)
    (hx22 : st.getReg .x22 = BitVec.ofNat 64 i) (hx23 : st.getReg .x23 = BitVec.ofNat 64 j)
    (hacc : getS st (dualBuf + 0x8000 + 96) 8 = -HermiteSVP.Gen.fpDualLInv 384 MU a i j) :
    let dst := dualBuf + 56 * triIdx (q - 1 - j) (q - 1 - i)
    ∃ sf : State, GuardedRunsLe regions image st sf 170 170 ∧
      sf.pc = pcAt (myBase + 23) ∧ DualRegs muBase dBase a q dualBuf sf ∧
      sf.getReg .x22 = BitVec.ofNat 64 i ∧ sf.getReg .x23 = BitVec.ofNat 64 j ∧
      sf.getReg .x26 = st.getReg .x26 ∧ sf.getReg .x27 = st.getReg .x27 ∧
      MemExcept st sf (fun addr => InRange addr dst (dst + 56) ∨
        InRange addr (dualBuf + 0x8000 + 96) (dualBuf + 0x8000 + 160)) ∧
      getS sf dst 7 = HermiteSVP.Gen.fpDualLInv 384 MU a i j := by
  dsimp only
  have hmy := env.hmy; have hq28 := env.hq28
  set dst := dualBuf + 56 * triIdx (q - 1 - j) (q - 1 - i)
  have htri_dm : triIdx (q - 1 - j) (q - 1 - i) < 378 :=
    (triIdx_lt (k := 28) (by omega) (by omega)).trans_le (by decide)
  obtain ⟨n1, rn1, hpcn1, hmn1, hx10_n1, hrn1⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice env.hslice (k := 68) (by rw [fpDualSetupCode_len]; decide) hpc) hpc (by decide) hregs.hx8 (by decide)
  obtain ⟨n2, rn2, hpcn2, hmn2, hx11_n2, hrn2⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice env.hslice (k := 69) (by rw [fpDualSetupCode_len]; decide) hpcn1) hpcn1 (by decide) ((hrn1 .x8 (by decide)).trans hregs.hx8) (by decide)
  obtain ⟨n3, rn3, hpcn3, hmn3, hx12_n3, hrn3⟩ := step_li12_ex (regions := regions) (fetch_of_slice env.hslice (k := 70) (by rw [fpDualSetupCode_len]; decide) hpcn2) hpcn2 (by decide)
  obtain ⟨ns0, rjn, hpc_n0, hm_n0, hx1_n0, hr_n0⟩ := step_jal_ex (regions := regions) (fetch_of_slice env.hslice (k := 71) (by rw [fpDualSetupCode_len]; decide) hpcn3) hpcn3 (pcAt_jl_small (by omega) env.hB.hbNeg) (by decide)
  have hm_n0_st : ns0.mem = st.mem := hm_n0.trans (hmn3.trans (hmn2.trans hmn1))
  have hcs_n0 : ∀ r, IsCalleeSaved r → r ≠ .x1 → ns0.getReg r = st.getReg r := fun r hcs h1 =>
    (hr_n0 r h1).trans ((hrn3 r (cs_ne_arg hcs).2.2.2.2.2.1).trans
      ((hrn2 r (cs_ne_arg hcs).2.2.2.2.1).trans (hrn1 r (cs_ne_arg hcs).2.2.2.1)))
  have hacc8 := scrBuf_sub env.hdual (off := 96) (n := 8) (by decide) (by decide)
  obtain ⟨u1, rneg, hpcu1, hreg_u1, hmem_u1, hneg_mod⟩ :=
    biNeg_spec env.hB.hNeg hacc8 hacc8.toRead (Or.inl rfl) (by decide) (ret_lt_pow64_of_small (by omega))
      hpc_n0 hx1_n0
      ((hr_n0 .x10 (by decide)).trans ((hrn3 .x10 (by decide)).trans ((hrn2 .x10 (by decide)).trans hx10_n1)))
      ((hr_n0 .x11 (by decide)).trans ((hrn3 .x11 (by decide)).trans hx11_n2))
      ((hr_n0 .x12 (by decide)).trans (hx12_n3.trans (by decide)))
  have hcs_u1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → u1.getReg r = st.getReg r := fun r hcs h1 =>
    (hreg_u1 r (isCalleeSaved_isNotTemp hcs)).trans (hcs_n0 r hcs h1)
  obtain ⟨c1, rc1, hpcc1, hmc1, hx5_c1, hrc1⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice env.hslice (k := 72) (by rw [fpDualSetupCode_len]; decide) hpcu1) hpcu1 (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx28_c2, hrc2⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice env.hslice (k := 73) (by rw [fpDualSetupCode_len]; decide) hpcc1) hpcc1 (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx10_c3, hrc3⟩ :=
    step_tri56_ex (u := q - 1 - j) (v := q - 1 - i)
      (env.hslice.of_subslice_eq (off := 74) (by rw [fpDualSetupCode_len]; decide) rfl)
      (by decide) (by decide) (by decide) hpcc2
      (by rw [hrc2 .x5 (by decide), hx5_c1, hcs_u1 .x25 (by decide) (by decide), hregs.hx25,
              hcs_u1 .x23 (by decide) (by decide), hx23, bv64_sub_ofNat (by omega) (by omega)])
      (by rw [hx28_c2, hrc1 .x25 (by decide), hcs_u1 .x25 (by decide) (by decide), hregs.hx25,
              hrc1 .x22 (by decide), hcs_u1 .x22 (by decide) (by decide), hx22, bv64_sub_ofNat (by omega) (by omega)])
      (by rw [hrc2 .x9 (by decide), hrc1 .x9 (by decide), hcs_u1 .x9 (by decide) (by decide), hregs.hx9]) (by omega) (by omega) (by omega)
  have hmc3_u1 : c3.mem = u1.mem := hmc3.trans (hmc2.trans hmc1)
  have hcs_c3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → c3.getReg r = st.getReg r := fun r hcs h1 =>
    (hrc3 r (cs_ne_arg hcs).2.1 (cs_ne_arg hcs).2.2.1 (cs_ne_arg hcs).2.2.2.1).trans
      ((hrc2 r (cs_ne_arg hcs).2.2.2.2.2.2.2.2).trans ((hrc1 r (cs_ne_arg hcs).1).trans (hcs_u1 r hcs h1)))
  obtain ⟨u2, rcopy, hpcu2, hreg_u2, hmem_u2, hcopy_wr⟩ :=
    step_call_copy_from_scr env.hB (by omega) env.hdual (dualBuf_sub env.hdual (by omega) (by omega))
      (by decide) (by decide) (by decide) (by decide) (Or.inl (by omega))
      (env.hslice.of_subslice_eq (off := 81) (by rw [fpDualSetupCode_len]; change 81 + 3 ≤ 134; decide) rfl)
      (by omega) hpcc3 ((hcs_c3 .x8 (by decide) (by decide)).trans hregs.hx8) hx10_c3
  obtain ⟨sf, r84, hpcf, hmf, hrf⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice env.hslice (k := 84) (by rw [fpDualSetupCode_len]; decide) hpcu2) hpcu2
      (pcAt_jl myBase (by omega) (by decide) (by decide))
  have hfit := env.harith.hLInv_fit i hiq j hji
  have hpow_lt : (2 : Int) ^ 447 < (2 : Int) ^ (64 * 8 - 1) := pow_lt_pow_right₀ (by decide) (by decide)
  have hacc_neg : getS c3 (dualBuf + 0x8000 + 96) 8 = HermiteSVP.Gen.fpDualLInv 384 MU a i j := by
    have h2 : getS ns0 (dualBuf + 0x8000 + 96) 8 = -HermiteSVP.Gen.fpDualLInv 384 MU a i j := by
      rw [getS_mem_eq hm_n0_st, hacc]
    rw [getS_mem_eq hmc3_u1]
    have hn := getS_neg_of_biNeg (hL := by decide) hneg_mod
      (by rw [h2, neg_neg]; exact le_trans (neg_le_neg hpow_lt.le) (abs_lt.mp hfit).1.le)
      (by rw [h2, neg_neg]; exact lt_trans (abs_lt.mp hfit).2 hpow_lt)
    rw [hn, h2, neg_neg]
  have hcs_sf : ∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = st.getReg r := fun r hcs h1 =>
    (hrf r).trans ((hreg_u2 r hcs h1).trans (hcs_c3 r hcs h1))
  have r1 := ((rn1.thenDo rn2).thenDo rn3).thenDo rjn
  have rtot := ((((GuardedRunsLe.of_exact r1).thenDo rneg).thenDo
    (GuardedRunsLe.of_exact ((rc1.thenDo rc2).thenDo rc3))).thenDo rcopy).thenDo (GuardedRunsLe.of_exact r84)
  refine ⟨sf, rtot.mono (by omega) (by omega), hpcf, hregs.of_eq (fun r hcs h1 _ _ _ => hcs_sf r hcs h1),
    (hcs_sf .x22 (by decide) (by decide)).trans hx22, (hcs_sf .x23 (by decide) (by decide)).trans hx23,
    hcs_sf .x26 (by decide) (by decide), hcs_sf .x27 (by decide) (by decide),
    fun addr ha hnot => by
      have h1 : ¬ InRange addr dst (dst + 56) := fun h => hnot (Or.inl h)
      have h2 : ¬ InRange addr (dualBuf + 0x8000 + 96) (dualBuf + 0x8000 + 160) := fun h => hnot (Or.inr h)
      unfold InRange at h1 h2
      rw [rdW_mem_eq hmf, hmem_u2 addr ha (by omega), rdW_mem_eq hmc3_u1,
          hmem_u1 addr ha (by omega), rdW_mem_eq hm_n0_st],
    by
      rw [getS_mem_eq hmf, ← hacc_neg]
      exact getS_trunc_eq (by decide) (by decide) hcopy_wr
        (by rw [hacc_neg]; exact (abs_lt.mp hfit).1.le) (by rw [hacc_neg]; exact (abs_lt.mp hfit).2)⟩

/-- Complete Phase 1 (`20..86`): computes `dualMU[m, t] = fpDualMU 384 q MU a m t` for all `t < m < q`. -/
private theorem fpDualSetup_phase1 {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q dualBuf k : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {s0 s : State}
    (env : DualEnv regions image myBase muBase dBase a q dualBuf k B MU D)
    (hpc : s.pc = pcAt (myBase + 20)) (hregs : DualRegs muBase dBase a q dualBuf s)
    (hsave : DualSaveOk s0 s dualBuf)
    (hMU_in : ∀ i < q, ∀ j < i, getS s (muBase + 56 * triIdx (a + i) (a + j)) 7 = MU (a + i) (a + j)) :
    ∃ sf : State, GuardedRunsLe regions image s sf
        (2 + q * (10 + q * (265 + q * 1610))) (2 + q * (10 + q * (265 + q * 1610))) ∧
      sf.pc = pcAt (myBase + 87) ∧ DualRegs muBase dBase a q dualBuf sf ∧ DualSaveOk s0 sf dualBuf ∧
      MemExcept s sf (fun addr => InRange addr dualBuf (dualBuf + 0x6000) ∨
        InRange addr (dualBuf + 0x8000 + 96) (dualBuf + 0x8000 + 272)) ∧
      (∀ m t, m < q → t < m → getS sf (dualBuf + 56 * triIdx m t) 7 = HermiteSVP.Gen.fpDualMU 384 q MU a m t) := by
  have hdual_lt := env.hdual.lt_pow64; have hmu_lt := env.hmu.lt_pow64
  have haq := env.haq; have hq2 := env.hq2; have hq28 := env.hq28
  let P1Mod : Nat → Prop := fun addr =>
    InRange addr dualBuf (dualBuf + 0x6000) ∨ InRange addr (dualBuf + 0x8000 + 96) (dualBuf + 0x8000 + 272)
  have hP1_mu : ∀ u v l, u < k → v < u → l < 7 → ¬ P1Mod (muBase + 56 * triIdx u v + 8 * l) := fun u v l hu hv hl hm => by
    have := triIdx_lt hu hv; unfold P1Mod InRange at hm; rcases hm with h | h <;> rcases env.hdisj_md with hmd | hmd <;> omega
  have hP1_save : ∀ j < 11, ¬ P1Mod (dualBuf + 0x8000 + 8 * j) := fun j hj hm => by
    unfold P1Mod InRange at hm; rcases hm with h | h <;> omega
  obtain ⟨s1, r20, hpc1, hm1, hx22_1, hr20⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice env.hslice (k := 20) (by rw [fpDualSetupCode_len]; decide) hpc) hpc (by decide)
  rw [sext12_one] at hx22_1
  let IInv : Nat → State → Prop := fun step st =>
    st.pc = pcAt (myBase + 21) ∧ DualRegs muBase dBase a q dualBuf st ∧ DualSaveOk s0 st dualBuf ∧
    st.getReg .x22 = BitVec.ofNat 64 (step + 1) ∧
    (∀ i' j', i' < step + 1 → j' < i' →
      getS st (dualBuf + 56 * triIdx (q - 1 - j') (q - 1 - i')) 7 = HermiteSVP.Gen.fpDualLInv 384 MU a i' j') ∧
    (∀ i' j', i' < q → j' < i' → getS st (muBase + 56 * triIdx (a + i') (a + j')) 7 = MU (a + i') (a + j'))
  have hi0 : IInv 0 s1 := ⟨hpc1, hregs.of_eq (fun r _ _ h22 _ _ => hr20 r h22),
    hsave.preserve (fun _ _ => rdW_mem_eq hm1 _) (hr20 .x26 (by decide)) (hr20 .x27 (by decide)),
    hx22_1, fun _ _ hi' hj' => by omega, fun i' j' hi' hj' => by rw [getS_mem_eq hm1, hMU_in i' hi' j' hj']⟩
  have histep : ∀ step st, step < q - 1 → IInv step st →
      ∃ st', GuardedRunsLe regions image st st' (10 + q * (265 + q * 1610)) (10 + q * (265 + q * 1610)) ∧
        MemExcept st st' P1Mod ∧ IInv (step + 1) st' := by
    intro step st hstep ⟨hpci, hregi, hsavei, hx22i, hdmui, hmui⟩
    set i := step + 1
    have hiq : i < q := by omega
    have hlt_iq : (st.getReg .x22).toNat < (st.getReg .x21).toNat := by
      rw [hx22i, hregi.hx21, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hiq
    obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice env.hslice (k := 21) (by rw [fpDualSetupCode_len]; decide) hpci) hpci hlt_iq
    obtain ⟨a2, ra2, hpca2, hma2, hx23_2, hra2⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice env.hslice (k := 22) (by rw [fpDualSetupCode_len]; decide) hpca1) hpca1 (by decide)
    have hma2s : a2.mem = st.mem := hma2.trans hma1
    let JInv : Nat → State → Prop := fun j1 jst =>
      j1 ≤ i ∧ jst.pc = pcAt (myBase + 23) ∧ DualRegs muBase dBase a q dualBuf jst ∧ DualSaveOk s0 jst dualBuf ∧
      jst.getReg .x22 = BitVec.ofNat 64 i ∧ jst.getReg .x23 = BitVec.ofNat 64 j1 ∧
      (∀ i' j', i' < i → j' < i' →
        getS jst (dualBuf + 56 * triIdx (q - 1 - j') (q - 1 - i')) 7 = HermiteSVP.Gen.fpDualLInv 384 MU a i' j') ∧
      (∀ u, j1 ≤ u → u < i →
        getS jst (dualBuf + 56 * triIdx (q - 1 - u) (q - 1 - i)) 7 = HermiteSVP.Gen.fpDualLInv 384 MU a i u) ∧
      (∀ i' j', i' < q → j' < i' → getS jst (muBase + 56 * triIdx (a + i') (a + j')) 7 = MU (a + i') (a + j'))
    have hj0 : JInv i a2 := ⟨le_rfl, hpca2, hregi.of_eq (fun r _ _ _ h23 _ => (hra2 r h23).trans (hra1 r)),
      hsavei.preserve (fun _ _ => rdW_mem_eq hma2s _)
        ((hra2 .x26 (by decide)).trans (hra1 .x26)) ((hra2 .x27 (by decide)).trans (hra1 .x27)),
      (hra2 .x22 (by decide)).trans ((hra1 .x22).trans hx22i), hx23_2.trans ((hra1 .x22).trans hx22i),
      fun i' j' hi' hj' => by rw [getS_mem_eq hma2s, hdmui i' j' hi' hj'], fun _ h1 h2 => by omega,
      fun i' j' hi' hj' => by rw [getS_mem_eq hma2s, hmui i' j' hi' hj']⟩
    have hjstep : ∀ j jst, JInv (j + 1) jst →
        ∃ jst', GuardedRunsLe regions image jst jst' (265 + q * 1610) (265 + q * 1610) ∧
          MemExcept jst jst' P1Mod ∧ JInv j jst' := by
      intro j jst ⟨hj1_le, hpcj, hregj, hsavej, hx22j, hx23j, hprevj, hrowj, hmuj⟩
      have hji : j < i := by omega
      obtain ⟨b0, rb0, hpcb0, hregb0, hx22b0, hx23b0, hx24b0, h26b0, h27b0, hmemb0, haccb0⟩ :=
        fpDualSetup_j_init env hiq hji hpcj hregj hx22j hx23j (hmuj i j hiq hji)
      let TInv : Nat → State → Prop := fun kt tst =>
        tst.pc = pcAt (myBase + 39) ∧ DualRegs muBase dBase a q dualBuf tst ∧
        tst.getReg .x22 = BitVec.ofNat 64 i ∧ tst.getReg .x23 = BitVec.ofNat 64 j ∧
        tst.getReg .x24 = BitVec.ofNat 64 (j + 1 + kt) ∧
        tst.getReg .x26 = b0.getReg .x26 ∧ tst.getReg .x27 = b0.getReg .x27 ∧
        getS tst (dualBuf + 0x8000 + 96) 8 = MU (a + i) (a + j) + ∑ u ∈ Finset.Ico (j + 1) (j + 1 + kt),
          (HermiteSVP.Gen.fpDualLInv 384 MU a i u * MU (a + u) (a + j)) / (2 : Int) ^ 384 ∧
        MemOnlyIn b0 tst (dualBuf + 0x8000 + 96) (dualBuf + 0x8000 + 272)
      have ht0 : TInv 0 b0 := ⟨hpcb0, hregb0, hx22b0, hx23b0, by simpa only [Nat.add_zero] using hx24b0, rfl, rfl,
        by rw [Nat.add_zero, Finset.Ico_self, Finset.sum_empty, Int.add_zero]; exact haccb0, MemOnlyIn.refl _ _ _⟩
      obtain ⟨b1, rbt, hmemb1, hpcb1, hregb1, hx22b1, hx23b1, hx24b1, h26b1, h27b1, haccb1, _⟩ :=
        GuardedRunsLe.loop_up (Inv := TInv)
          (R := fun x y => MemOnlyIn x y (dualBuf + 0x8000 + 96) (dualBuf + 0x8000 + 272))
          (fun x => MemOnlyIn.refl x _ _) (fun _ _ _ => MemOnlyIn.trans) (i - (j + 1))
          (fun kt tst hkt ⟨hpct, hregt, hx22t, hx23t, hx24t, h26t, h27t, hacct, hmemt⟩ => by
            set t := j + 1 + kt
            have hti : t < i := by omega
            have htri_dm : triIdx (q - 1 - t) (q - 1 - i) < 378 :=
              (triIdx_lt (k := 28) (by omega) (by omega)).trans_le (by decide)
            have htri_mu : triIdx (a + t) (a + j) < k * (k - 1) / 2 := triIdx_lt (by omega) (by omega)
            obtain ⟨tst', rt, hpct', hregt', hx22t', hx23t', hx24t', h26t', h27t', hmemt', hacct'⟩ :=
              fpDualSetup_t_step env hiq (by omega) hti hpct hregt hx22t hx23t hx24t
                (by rw [← hrowj t (by omega) hti]; exact getS_congr fun l hl => by
                      rw [hmemt _ (by omega) (by omega), hmemb0 _ (by omega) (by omega)])
                (by rw [← hmuj t j (by omega) (by omega)]; exact getS_congr fun l hl => by
                      rw [hmemt _ (by omega) (by rcases env.hdisj_md with h | h <;> omega),
                          hmemb0 _ (by omega) (by rcases env.hdisj_md with h | h <;> omega)]) hacct
            exact ⟨tst', rt, hmemt', hpct', hregt', hx22t', hx23t',
              by rw [show j + 1 + (kt + 1) = t + 1 by omega]; exact hx24t', h26t'.trans h26t, h27t'.trans h27t,
              by rw [show j + 1 + (kt + 1) = t + 1 by omega]; exact hacct', hmemt.trans hmemt'⟩) ht0
      rw [show j + 1 + (i - (j + 1)) = i by omega] at hx24b1 haccb1
      obtain ⟨b2, rb2, hpcb2, hmb2, hrb2⟩ :=
        step_bgeu_taken_ex (regions := regions) (fetch_of_slice env.hslice (k := 39) (by rw [fpDualSetupCode_len]; decide) hpcb1) hpcb1
          (by rw [hx24b1, hx22b1]) (pcAt_br myBase (by omega) (by decide) (by decide))
      obtain ⟨b3, rb3, hpcb3, hregb3, hx22b3, hx23b3, h26b3, h27b3, hmemb3, hdstb3⟩ :=
        fpDualSetup_j_store env hiq hji hpcb2 (hregb1.of_eq (fun r _ _ _ _ _ => hrb2 r))
          ((hrb2 .x22).trans hx22b1) ((hrb2 .x23).trans hx23b1)
          (by rw [getS_mem_eq hmb2, haccb1, HermiteSVP.Gen.fpDualLInv_eq hji, neg_neg])
      set dst := dualBuf + 56 * triIdx (q - 1 - j) (q - 1 - i)
      have htri_dst : triIdx (q - 1 - j) (q - 1 - i) < 378 :=
        (triIdx_lt (k := 28) (by omega) (by omega)).trans_le (by decide)
      have hmem_jst_b3 : MemExcept jst b3 (fun addr => InRange addr dst (dst + 56) ∨
          InRange addr (dualBuf + 0x8000 + 96) (dualBuf + 0x8000 + 272)) :=
        (((MemExcept.of_memOnlyIn hmemb0 fun _ hlo hhi => Or.inr ⟨hlo, by omega⟩).trans
          (MemExcept.of_memOnlyIn hmemb1 fun _ hlo hhi => Or.inr ⟨hlo, hhi⟩)).trans
          (MemExcept.of_mem_eq hmb2 _)).trans
          (hmemb3.mono fun _ h => h.elim Or.inl (fun h => Or.inr ⟨h.1, by have := h.2; omega⟩))
      have hmem_p1 : MemExcept jst b3 P1Mod := hmem_jst_b3.mono fun _ h =>
        h.elim (fun h => Or.inl ⟨by unfold InRange at h; omega, by unfold InRange at h; omega⟩) Or.inr
      have hmul_le : (i - (j + 1)) * 1610 ≤ q * 1610 := Nat.mul_le_mul_right 1610 (by omega)
      refine ⟨b3, (((rb0.thenDo rbt).thenDo (GuardedRunsLe.of_exact rb2)).thenDo rb3).mono (by omega) (by omega),
        hmem_p1, by omega, hpcb3, hregb3,
        hsavej.preserve (fun l hl => hmem_p1 _ (by omega) (hP1_save l hl))
          (h26b3.trans ((hrb2 .x26).trans (h26b1.trans h26b0)))
          (h27b3.trans ((hrb2 .x27).trans (h27b1.trans h27b0))), hx22b3, hx23b3,
        fun i' j' hi' hj' => by
          rw [← hprevj i' j' hi' hj']
          have htri' : triIdx (q - 1 - j') (q - 1 - i') < 378 :=
            (triIdx_lt (k := 28) (by omega) (by omega)).trans_le (by decide)
          have hne_idx : triIdx (q - 1 - j') (q - 1 - i') ≠ triIdx (q - 1 - j) (q - 1 - i) := fun heq => by
            have := (triIdx_inj (by omega) (by omega) heq).2; omega
          exact getS_congr fun l hl => hmem_jst_b3 _ (by omega) fun hm => by
            unfold InRange at hm; rcases hm with h | h <;> omega,
        fun u hu1 hu2 => by
          by_cases huj : u = j
          · subst huj; exact hdstb3
          · rw [← hrowj u (by omega) hu2]
            have htri' : triIdx (q - 1 - u) (q - 1 - i) < 378 :=
              (triIdx_lt (k := 28) (by omega) (by omega)).trans_le (by decide)
            have hne_idx : triIdx (q - 1 - u) (q - 1 - i) ≠ triIdx (q - 1 - j) (q - 1 - i) := fun heq => by
              have := (triIdx_inj (by omega) (by omega) heq).1; omega
            exact getS_congr fun l hl => hmem_jst_b3 _ (by omega) fun hm => by
              unfold InRange at hm; rcases hm with h | h <;> omega,
        fun i' j' hi' hj' => by
          rw [← hmuj i' j' hi' hj']
          have htri' : triIdx (a + i') (a + j') < k * (k - 1) / 2 := triIdx_lt (by omega) (by omega)
          exact getS_congr fun l hl => hmem_p1 _ (by omega) (hP1_mu (a + i') (a + j') l (by omega) (by omega) hl)⟩
    obtain ⟨a3, rjloop, hmemj, _, hpca3, hrega3, hsavea3, hx22a3, hx23a3, hpreva3, hrowa3, hmua3⟩ :=
      GuardedRunsLe.loop_down (R := fun x y => MemExcept x y P1Mod)
        (fun x => MemExcept.refl x P1Mod) (fun _ _ _ => MemExcept.trans) hjstep i a2 hj0
    obtain ⟨a4, ra4, hpca4, hma4, hra4⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice env.hslice (k := 23) (by rw [fpDualSetupCode_len]; decide) hpca3) hpca3
        (by rw [hx23a3, getReg_x0]) (pcAt_br myBase (by omega) (by decide) (by decide))
    obtain ⟨a5, ra5, hpca5, hma5, hx22_a5, hra5⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice env.hslice (k := 85) (by rw [fpDualSetupCode_len]; decide) hpca4) hpca4
        (by decide) ((hra4 .x22).trans hx22a3) (by decide)
    obtain ⟨a6, ra6, hpca6, hma6, hra6⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice env.hslice (k := 86) (by rw [fpDualSetupCode_len]; decide) hpca5) hpca5
        (pcAt_jl myBase (by omega) (by decide) (by decide))
    have hma6_3 : a6.mem = a3.mem := hma6.trans (hma5.trans hma4)
    have hmul_i : i * (265 + q * 1610) ≤ q * (265 + q * 1610) := Nat.mul_le_mul_right _ (by omega)
    refine ⟨a6, (((GuardedRunsLe.of_exact (ra1.thenDo ra2)).thenDo rjloop).thenDo
        (GuardedRunsLe.of_exact ((ra4.thenDo ra5).thenDo ra6))).mono (by omega) (by omega),
      ((MemExcept.of_mem_eq hma2s P1Mod).trans hmemj).trans (MemExcept.of_mem_eq hma6_3 P1Mod),
      hpca6, hrega3.of_eq (fun r _ _ h22 _ _ => (hra6 r).trans ((hra5 r h22).trans (hra4 r))),
      hsavea3.preserve (fun _ _ => rdW_mem_eq hma6_3 _)
        ((hra6 .x26).trans ((hra5 .x26 (by decide)).trans (hra4 .x26)))
        ((hra6 .x27).trans ((hra5 .x27 (by decide)).trans (hra4 .x27))),
      (hra6 .x22).trans hx22_a5,
      fun i' j' hi' hj' => by
        rw [getS_mem_eq hma6_3]; by_cases heq : i' = i
        · subst heq; exact hrowa3 j' (Nat.zero_le _) hj'
        · exact hpreva3 i' j' (by omega) hj',
      fun i' j' hi' hj' => by rw [getS_mem_eq hma6_3, hmua3 i' j' hi' hj']⟩
  obtain ⟨s2, riloop, hmemi, hpc2, hreg2, hsave2, hx22_2, hdmu2, _⟩ :=
    GuardedRunsLe.loop_up (R := fun x y => MemExcept x y P1Mod)
      (fun x => MemExcept.refl x P1Mod) (fun _ _ _ => MemExcept.trans) (q - 1) histep hi0
  rw [show q - 1 + 1 = q by omega] at hx22_2 hdmu2
  obtain ⟨sf, r21, hpcf, hmf, hrf⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice env.hslice (k := 21) (by rw [fpDualSetupCode_len]; decide) hpc2) hpc2
      (by rw [hx22_2, hreg2.hx21]) (pcAt_br myBase (by omega) (by decide) (by decide))
  have hmul_q : (q - 1) * (10 + q * (265 + q * 1610)) ≤ q * (10 + q * (265 + q * 1610)) :=
    Nat.mul_le_mul_right _ (by omega)
  refine ⟨sf, (((GuardedRunsLe.of_exact r20).thenDo riloop).thenDo (GuardedRunsLe.of_exact r21)).mono (by omega) (by omega),
    hpcf, hreg2.of_eq (fun r _ _ _ _ _ => hrf r),
    hsave2.preserve (fun _ _ => rdW_mem_eq hmf _) (hrf .x26) (hrf .x27),
    ((MemExcept.of_mem_eq hm1 P1Mod).trans hmemi).trans (MemExcept.of_mem_eq hmf P1Mod),
    fun m t hm ht => by
      rw [getS_mem_eq hmf]
      have hres := hdmu2 (q - 1 - t) (q - 1 - m) (by omega) (by omega)
      rw [show q - 1 - (q - 1 - m) = m by omega, show q - 1 - (q - 1 - t) = t by omega] at hres; exact hres⟩

-- =====================================================================
-- Section 6: Phase 2 — `dualD` Setup & Loop (`87..121`)
-- =====================================================================

/-- Phase 2 init (`87..97`): precompute `num[0..19] = D[a+q-1] << 384`, set `x23 = dualD`, `x22 = 0`. -/
private theorem fpDualSetup_phase2_init {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q dualBuf k : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {s0 s : State}
    (env : DualEnv regions image myBase muBase dBase a q dualBuf k B MU D)
    (hpc : s.pc = pcAt (myBase + 87)) (hregs : DualRegs muBase dBase a q dualBuf s)
    (hsave : DualSaveOk s0 s dualBuf) (hD_last : getS s (dBase + 112 * (a + (q - 1))) 14 = D (a + (q - 1))) :
    ∃ sf : State, GuardedRunsLe regions image s sf 210 210 ∧
      sf.pc = pcAt (myBase + 98) ∧ DualRegs muBase dBase a q dualBuf sf ∧ DualSaveOk s0 sf dualBuf ∧
      sf.getReg .x22 = BitVec.ofNat 64 0 ∧ sf.getReg .x23 = BitVec.ofNat 64 (dualBuf + 0x6000) ∧
      MemOnlyIn s sf (dualBuf + 0x8000 + 272) (dualBuf + 0x8000 + 432) ∧
      (getU sf (dualBuf + 0x8000 + 272) 20 : Int) = D (a + (q - 1)) * (2 : Int) ^ 384 := by
  have hdual_lt := env.hdual.lt_pow64; have hmy := env.hmy; have haq := env.haq; have hk := env.hk; have hq2 := env.hq2
  obtain ⟨t1, rt1, hpct1, hmt1, hx5_1, hrt1⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice env.hslice (k := 87) (by rw [fpDualSetupCode_len]; decide) hpc) hpc (by decide)
  obtain ⟨t2, rt2, hpct2, hmt2, hx11_2, hrt2⟩ :=
    step_mul112_ex (n := a + (q - 1))
      (env.hslice.of_subslice_eq (off := 88) (by rw [fpDualSetupCode_len]; decide) rfl)
      (by decide) (by decide) (by decide) (by decide) hpct1
      (by rw [hx5_1, hregs.hx20, hregs.hx25, bv64_add]) ((hrt1 .x19 (by decide)).trans hregs.hx19) (by omega)
  have hcs2 : ∀ r, IsCalleeSaved r → t2.getReg r = s.getReg r := fun r hcs =>
    (hrt2 r (cs_ne_arg hcs).1 (cs_ne_arg hcs).2.1 (cs_ne_arg hcs).2.2.2.2.1).trans (hrt1 r (cs_ne_arg hcs).1)
  obtain ⟨t3, rt3, hpct3, hmt3, hx10_3, hrt3⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice env.hslice (k := 91) (by rw [fpDualSetupCode_len]; decide) hpct2) hpct2 (by decide) ((hcs2 .x8 (by decide)).trans hregs.hx8) (by decide)
  obtain ⟨t4, rt4, hpct4, hmt4, hx12_4, hrt4⟩ := step_li12_ex (regions := regions) (fetch_of_slice env.hslice (k := 92) (by rw [fpDualSetupCode_len]; decide) hpct3) hpct3 (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx13_5, hrt5⟩ := step_li12_ex (regions := regions) (fetch_of_slice env.hslice (k := 93) (by rw [fpDualSetupCode_len]; decide) hpct4) hpct4 (by decide)
  obtain ⟨tw0, rjw, hpc_w0, hm_w0, hx1_w0, hr_w0⟩ := step_jal_ex (regions := regions) (fetch_of_slice env.hslice (k := 94) (by rw [fpDualSetupCode_len]; decide) hpct5) hpct5 (pcAt_jl_small (by omega) env.hB.hbShlW) (by decide)
  have hm_w0_s : tw0.mem = s.mem := hm_w0.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1))))
  have hcs_w0 : ∀ r, IsCalleeSaved r → r ≠ .x1 → tw0.getReg r = s.getReg r := fun r hcs h1 =>
    (hr_w0 r h1).trans ((hrt5 r (cs_ne_arg hcs).2.2.2.2.2.2.1).trans
      ((hrt4 r (cs_ne_arg hcs).2.2.2.2.2.1).trans ((hrt3 r (cs_ne_arg hcs).2.2.2.1).trans (hcs2 r hcs))))
  obtain ⟨u1, rshl, hpcu1, hmem_u1, hreg_u1, hshl_u, _⟩ :=
    biShlWords_spec env.hB.hShlW (scrBuf_sub env.hdual (off := 272) (n := 14 + 6) (by decide) (by decide))
      (dBuf_sub env.hd (by omega)) (by decide) (by decide)
      (env.hdisj_dd.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ret_lt_pow64_of_small (by omega)) hpc_w0 hx1_w0
      ((hr_w0 .x10 (by decide)).trans ((hrt5 .x10 (by decide)).trans ((hrt4 .x10 (by decide)).trans hx10_3)))
      ((hr_w0 .x11 (by decide)).trans ((hrt5 .x11 (by decide)).trans ((hrt4 .x11 (by decide)).trans
        ((hrt3 .x11 (by decide)).trans hx11_2))))
      ((hr_w0 .x12 (by decide)).trans ((hrt5 .x12 (by decide)).trans (hx12_4.trans (by decide))))
      ((hr_w0 .x13 (by decide)).trans (hx13_5.trans (by decide)))
  have hcs_u1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → u1.getReg r = s.getReg r := fun r hcs h1 =>
    (hreg_u1 r hcs).trans (hcs_w0 r hcs h1)
  obtain ⟨p1, rp1, hpcp1, hmp1, hx5_p1, hrp1⟩ :=
    step_lui_ex (regions := regions) (fetch_of_slice env.hslice (k := 95) (by rw [fpDualSetupCode_len]; decide) hpcu1) hpcu1 (by decide)
  obtain ⟨p2, rp2, hpcp2, hmp2, hx23_p2, hrp2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice env.hslice (k := 96) (by rw [fpDualSetupCode_len]; decide) hpcp1) hpcp1 (by decide)
  obtain ⟨sf, rp3, hpcf, hmf, hx22_f, hrf⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice env.hslice (k := 97) (by rw [fpDualSetupCode_len]; decide) hpcp2) hpcp2 (by decide)
  rw [sext12_zero] at hx22_f
  have hm_f_u1 : sf.mem = u1.mem := hmf.trans (hmp2.trans hmp1)
  have hcs_f : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x22 → r ≠ .x23 → sf.getReg r = s.getReg r :=
    fun r hcs h1 h22 h23 => (hrf r h22).trans ((hrp2 r h23).trans ((hrp1 r (cs_ne_arg hcs).1).trans (hcs_u1 r hcs h1)))
  have hmem_s_sf : MemOnlyIn s sf (dualBuf + 0x8000 + 272) (dualBuf + 0x8000 + 432) := fun addr ha hd' => by
    rw [rdW_mem_eq hm_f_u1, hmem_u1 addr ha (by omega), rdW_mem_eq hm_w0_s]
  have r1 := ((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rjw
  have rtot := ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact rshl)).thenDo
    (GuardedRunsLe.of_exact ((rp1.thenDo rp2).thenDo rp3))
  refine ⟨sf, rtot.mono (by omega) (by omega), hpcf, hregs.of_eq (fun r hcs h1 h22 h23 _ => hcs_f r hcs h1 h22 h23),
    hsave.preserve (fun j hj => hmem_s_sf _ (by omega) (by omega))
      (hcs_f .x26 (by decide) (by decide) (by decide) (by decide))
      (hcs_f .x27 (by decide) (by decide) (by decide) (by decide)), hx22_f,
    (hrf .x23 (by decide)).trans (by
      rw [hx23_p2, hrp1 .x9 (by decide), hcs_u1 .x9 (by decide) (by decide), hregs.hx9, hx5_p1,
          show (((6 : BitVec 20).zeroExtend 32 <<< 12).signExtend 64) = BitVec.ofNat 64 0x6000 by decide, bv64_add]),
    hmem_s_sf, by
      have hds : getS tw0 (dBase + 112 * (a + (q - 1))) 14 = D (a + (q - 1)) := by rw [getS_mem_eq hm_w0_s, hD_last]
      have hdu := (getU_eq_getS_of_pos (by decide) (hds.symm ▸ env.harith.hD_pos (q - 1) (by omega))).1
      rw [getU_mem_eq hm_f_u1, hshl_u, Nat.cast_mul, hdu, hds, Nat.cast_pow, Nat.cast_ofNat]⟩

/-- One `r`-loop iteration part 1 (`98..113`): sign-extend `D[a + q - 1 - r]` into `den[0..19]`, run `biDivU`. -/
private theorem fpDualSetup_r_div {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q dualBuf k r : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {st : State}
    (env : DualEnv regions image myBase muBase dBase a q dualBuf k B MU D)
    (hrq : r < q) (hpc : st.pc = pcAt (myBase + 98)) (hregs : DualRegs muBase dBase a q dualBuf st)
    (hx22 : st.getReg .x22 = BitVec.ofNat 64 r) (hx23 : st.getReg .x23 = BitVec.ofNat 64 (dualBuf + 0x6000))
    (hnum : (getU st (dualBuf + 0x8000 + 272) 20 : Int) = D (a + (q - 1)) * (2 : Int) ^ 384)
    (hD_r : getS st (dBase + 112 * (a + (q - 1 - r))) 14 = D (a + (q - 1 - r))) :
    ∃ st' : State, GuardedRunsLe regions image st st' 956650 956650 ∧
      st'.pc = pcAt (myBase + 114) ∧ DualRegs muBase dBase a q dualBuf st' ∧
      st'.getReg .x22 = BitVec.ofNat 64 r ∧ st'.getReg .x23 = BitVec.ofNat 64 (dualBuf + 0x6000) ∧
      st'.getReg .x26 = st.getReg .x26 ∧ st'.getReg .x27 = st.getReg .x27 ∧
      MemOnlyIn st st' (dualBuf + 0x8000 + 432) (dualBuf + 0x8000 + 920) ∧
      getS st' (dualBuf + 0x8000 + 592) 20 = HermiteSVP.Gen.fpDualD 384 q D a r := by
  have hdual_lt := env.hdual.lt_pow64; have hmy := env.hmy; have haq := env.haq; have hk := env.hk; have hq28 := env.hq28
  have hlt_rq : (st.getReg .x22).toNat < (st.getReg .x21).toNat := by
    rw [hx22, hregs.hx21, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hrq
  obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
    step_bgeu_nt_ex (regions := regions) (fetch_of_slice env.hslice (k := 98) (by rw [fpDualSetupCode_len]; decide) hpc) hpc hlt_rq
  obtain ⟨t2, rt2, hpct2, hmt2, hx5_2, hrt2⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice env.hslice (k := 99) (by rw [fpDualSetupCode_len]; decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx5_3, hrt3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice env.hslice (k := 100) (by rw [fpDualSetupCode_len]; decide) hpct2) hpct2 (by decide)
  obtain ⟨t4, rt4, hpct4, hmt4, hx11_4, hrt4⟩ :=
    step_mul112_ex (n := a + (q - 1 - r))
      (env.hslice.of_subslice_eq (off := 101) (by rw [fpDualSetupCode_len]; decide) rfl)
      (by decide) (by decide) (by decide) (by decide) hpct3
      (by rw [hx5_3, hrt2 .x20 (by decide), hrt1 .x20, hregs.hx20, hx5_2, hrt1 .x25, hregs.hx25,
              hrt1 .x22, hx22, bv64_sub_ofNat (by omega) (by omega), bv64_add])
      ((hrt3 .x19 (by decide)).trans ((hrt2 .x19 (by decide)).trans ((hrt1 .x19).trans hregs.hx19))) (by omega)
  have hm4 : t4.mem = st.mem := hmt4.trans (hmt3.trans (hmt2.trans hmt1))
  have hcs4 : ∀ r', IsCalleeSaved r' → t4.getReg r' = st.getReg r' := fun r' hcs =>
    (hrt4 r' (cs_ne_arg hcs).1 (cs_ne_arg hcs).2.1 (cs_ne_arg hcs).2.2.2.2.1).trans
      ((hrt3 r' (cs_ne_arg hcs).1).trans ((hrt2 r' (cs_ne_arg hcs).1).trans (hrt1 r')))
  obtain ⟨u1, rsext, hpcu1, hreg_u1, hmem_u1, hsext_val⟩ :=
    step_call_sext_scr env.hB (by omega) env.hdual (dBuf_sub env.hd (by omega))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (env.hdisj_dd.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (env.hslice.of_subslice_eq (off := 104) (by rw [fpDualSetupCode_len]; change 104 + 4 ≤ 134; decide) rfl)
      (by omega) hpct4 ((hcs4 .x8 (by decide)).trans hregs.hx8) hx11_4
  have hcs_u1 : ∀ r', IsCalleeSaved r' → r' ≠ .x1 → u1.getReg r' = st.getReg r' := fun r' hcs h1 =>
    (hreg_u1 r' hcs h1).trans (hcs4 r' hcs)
  have hx8_u1 : u1.getReg .x8 = BitVec.ofNat 64 (dualBuf + 0x8000) := (hcs_u1 .x8 (by decide) (by decide)).trans hregs.hx8
  obtain ⟨d1, rd1, hpcd1, hmd1, hx10_d1, hrd1⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice env.hslice (k := 108) (by rw [fpDualSetupCode_len]; decide) hpcu1) hpcu1 (by decide) hx8_u1 (by decide)
  obtain ⟨d2, rd2, hpcd2, hmd2, hx11_d2, hrd2⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice env.hslice (k := 109) (by rw [fpDualSetupCode_len]; decide) hpcd1) hpcd1 (by decide) ((hrd1 .x8 (by decide)).trans hx8_u1) (by decide)
  obtain ⟨d3, rd3, hpcd3, hmd3, hx12_d3, hrd3⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice env.hslice (k := 110) (by rw [fpDualSetupCode_len]; decide) hpcd2) hpcd2 (by decide) ((hrd2 .x8 (by decide)).trans ((hrd1 .x8 (by decide)).trans hx8_u1)) (by decide)
  obtain ⟨d4, rd4, hpcd4, hmd4, hx13_d4, hrd4⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice env.hslice (k := 111) (by rw [fpDualSetupCode_len]; decide) hpcd3) hpcd3 (by decide) ((hrd3 .x8 (by decide)).trans ((hrd2 .x8 (by decide)).trans ((hrd1 .x8 (by decide)).trans hx8_u1))) (by decide)
  obtain ⟨d5, rd5, hpcd5, hmd5, hx14_d5, hrd5⟩ := step_li12_ex (regions := regions) (fetch_of_slice env.hslice (k := 112) (by rw [fpDualSetupCode_len]; decide) hpcd4) hpcd4 (by decide)
  obtain ⟨ds0, rjd, hpc_d0, hm_d0, hx1_d0, hr_d0⟩ := step_jal_ex (regions := regions) (fetch_of_slice env.hslice (k := 113) (by rw [fpDualSetupCode_len]; decide) hpcd5) hpcd5 (pcAt_jl_small (by omega) env.hB.hbDivU) (by decide)
  have hm_d0_u1 : ds0.mem = u1.mem := hm_d0.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1))))
  have hcs_d0 : ∀ r', IsCalleeSaved r' → r' ≠ .x1 → ds0.getReg r' = st.getReg r' := fun r' hcs h1 =>
    (hr_d0 r' h1).trans ((hrd5 r' (cs_ne_arg hcs).2.2.2.2.2.2.2.1).trans ((hrd4 r' (cs_ne_arg hcs).2.2.2.2.2.2.1).trans
      ((hrd3 r' (cs_ne_arg hcs).2.2.2.2.2.1).trans ((hrd2 r' (cs_ne_arg hcs).2.2.2.2.1).trans
        ((hrd1 r' (cs_ne_arg hcs).2.2.2.1).trans (hcs_u1 r' hcs h1))))))
  have hden_s : getS ds0 (dualBuf + 0x8000 + 432) 20 = D (a + (q - 1 - r)) := by
    rw [getS_mem_eq hm_d0_u1, hsext_val, getS_mem_eq hm4, hD_r]
  have hden_u := getU_eq_getS_of_pos (by decide) (hden_s.symm ▸ env.harith.hD_pos (q - 1 - r) (by omega))
  obtain ⟨sf, rdiv, hpcf, hmem_f, hreg_f, hquot_u, _, _⟩ :=
    biDivU_spec env.hB.hDivU
      (scrBuf_sub env.hdual (off := 592) (n := 20) (by decide) (by decide))
      (scrBuf_sub env.hdual (off := 752) (n := 20 + 1) (by decide) (by decide))
      (scrBuf_sub env.hdual (off := 272) (n := 20) (by decide) (by decide)).toRead
      (scrBuf_sub env.hdual (off := 432) (n := 20) (by decide) (by decide)).toRead
      (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
      (by decide) (by decide) hden_u.2 (ret_lt_pow64_of_small (by omega)) hpc_d0 hx1_d0
      ((hr_d0 .x10 (by decide)).trans ((hrd5 .x10 (by decide)).trans ((hrd4 .x10 (by decide)).trans
        ((hrd3 .x10 (by decide)).trans ((hrd2 .x10 (by decide)).trans hx10_d1)))))
      ((hr_d0 .x11 (by decide)).trans ((hrd5 .x11 (by decide)).trans ((hrd4 .x11 (by decide)).trans
        ((hrd3 .x11 (by decide)).trans hx11_d2))))
      ((hr_d0 .x12 (by decide)).trans ((hrd5 .x12 (by decide)).trans ((hrd4 .x12 (by decide)).trans hx12_d3)))
      ((hr_d0 .x13 (by decide)).trans ((hrd5 .x13 (by decide)).trans hx13_d4))
      ((hr_d0 .x14 (by decide)).trans (hx14_d5.trans (by decide)))
  have hnum_d0 : (getU ds0 (dualBuf + 0x8000 + 272) 20 : Int) = D (a + (q - 1)) * (2 : Int) ^ 384 := by
    have hgu : getU ds0 (dualBuf + 0x8000 + 272) 20 = getU st (dualBuf + 0x8000 + 272) 20 :=
      getU_congr fun j hj => by rw [rdW_mem_eq hm_d0_u1, hmem_u1 _ (by omega) (by omega), rdW_mem_eq hm4]
    rw [hgu, hnum]
  have hcs_f : ∀ r', IsCalleeSaved r' → r' ≠ .x1 → sf.getReg r' = st.getReg r' := fun r' hcs h1 =>
    (hreg_f r' (isCalleeSaved_isDivPreserved hcs)).trans (hcs_d0 r' hcs h1)
  have r1 := (((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rsext
  have r2 := ((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rjd
  refine ⟨sf, ((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rdiv).mono (by omega) (by omega),
    hpcf, hregs.of_eq (fun r' hcs h1 _ _ _ => hcs_f r' hcs h1),
    (hcs_f .x22 (by decide) (by decide)).trans hx22, (hcs_f .x23 (by decide) (by decide)).trans hx23,
    hcs_f .x26 (by decide) (by decide), hcs_f .x27 (by decide) (by decide),
    fun addr ha hd' => by
      rw [hmem_f addr ha (by omega) (by omega), rdW_mem_eq hm_d0_u1, hmem_u1 addr ha (by omega), rdW_mem_eq hm4],
    by
      have hq_int : (getU sf (dualBuf + 0x8000 + 592) 20 : Int) = HermiteSVP.Gen.fpDualD 384 q D a r := by
        rw [hquot_u, Int.natCast_ediv, hnum_d0, hden_u.1, hden_s]; rfl
      have hfit := env.harith.hDualD_fit r hrq
      have hpow_lt : (2 : Int) ^ 895 < (2 : Int) ^ (64 * 20 - 1) := pow_lt_pow_right₀ (by decide) (by decide)
      have hlt_u : getU sf (dualBuf + 0x8000 + 592) 20 < 2 ^ (64 * 20 - 1) := by
        have : (getU sf (dualBuf + 0x8000 + 592) 20 : Int) < (2 : Int) ^ (64 * 20 - 1) := hq_int ▸ lt_trans hfit hpow_lt
        exact_mod_cast this
      unfold getS; dsimp only; simp only [hlt_u, ↓reduceIte]; exact hq_int⟩

/-- One `r`-loop iteration part 2 (`114..121`): copy low 14 limbs of `quot` to `dualD + 112 * r`, `r++`, jump to `98`. -/
private theorem fpDualSetup_r_copy {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q dualBuf k r : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {st : State}
    (env : DualEnv regions image myBase muBase dBase a q dualBuf k B MU D)
    (hrq : r < q) (hpc : st.pc = pcAt (myBase + 114)) (hregs : DualRegs muBase dBase a q dualBuf st)
    (hx22 : st.getReg .x22 = BitVec.ofNat 64 r) (hx23 : st.getReg .x23 = BitVec.ofNat 64 (dualBuf + 0x6000))
    (hquot : getS st (dualBuf + 0x8000 + 592) 20 = HermiteSVP.Gen.fpDualD 384 q D a r) :
    ∃ sf : State, GuardedRunsLe regions image st sf 140 140 ∧
      sf.pc = pcAt (myBase + 98) ∧ DualRegs muBase dBase a q dualBuf sf ∧
      sf.getReg .x22 = BitVec.ofNat 64 (r + 1) ∧ sf.getReg .x23 = BitVec.ofNat 64 (dualBuf + 0x6000) ∧
      sf.getReg .x26 = st.getReg .x26 ∧ sf.getReg .x27 = st.getReg .x27 ∧
      MemOnlyIn st sf (dualBuf + 0x6000 + 112 * r) (dualBuf + 0x6000 + 112 * (r + 1)) ∧
      getS sf (dualBuf + 0x6000 + 112 * r) 14 = HermiteSVP.Gen.fpDualD 384 q D a r := by
  have hmy := env.hmy; have hq28 := env.hq28
  obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ :=
    step_mul112_ex (n := r) (env.hslice.of_subslice_eq (off := 114) (by rw [fpDualSetupCode_len]; decide) rfl)
      (by decide) (by decide) (by decide) (by decide) hpc hx22 hx23 (by omega)
  have hcs1 : ∀ r', IsCalleeSaved r' → c1.getReg r' = st.getReg r' := fun r' hcs =>
    hrc1 r' (cs_ne_arg hcs).1 (cs_ne_arg hcs).2.1 (cs_ne_arg hcs).2.2.2.1
  have hdst14 : BufOk regions image (dualBuf + 0x6000 + 112 * r) 14 true := by
    have h := dualBuf_sub env.hdual (byteOff := 0x6000 + 112 * r) (n := 14) (by omega) (by omega)
    simpa only [show dualBuf + (0x6000 + 112 * r) = dualBuf + 0x6000 + 112 * r by omega] using h
  obtain ⟨u1, rcopy, hpcu1, hreg_u1, hmem_u1, hcopy_wr⟩ :=
    step_call_copy_from_scr env.hB (by omega) env.hdual hdst14 (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by omega))
      (env.hslice.of_subslice_eq (off := 117) (by rw [fpDualSetupCode_len]; change 117 + 3 ≤ 134; decide) rfl)
      (by omega) hpcc1 ((hcs1 .x8 (by decide)).trans hregs.hx8) hx10_c1
  obtain ⟨u2, r120, hpcu2, hmu2, hx22_2, hru2⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice env.hslice (k := 120) (by rw [fpDualSetupCode_len]; decide) hpcu1) hpcu1
      (by decide) ((hreg_u1 .x22 (by decide) (by decide)).trans ((hcs1 .x22 (by decide)).trans hx22)) (by decide)
  obtain ⟨sf, r121, hpcf, hmf, hrf⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice env.hslice (k := 121) (by rw [fpDualSetupCode_len]; decide) hpcu2) hpcu2
      (pcAt_jl myBase (by omega) (by decide) (by decide))
  have hdd_nn : 0 ≤ HermiteSVP.Gen.fpDualD 384 q D a r := by
    unfold HermiteSVP.Gen.fpDualD
    exact Int.ediv_nonneg (mul_nonneg (env.harith.hD_pos (q - 1) (by omega)).le (pow_nonneg (by decide) _))
      (env.harith.hD_pos (q - 1 - r) (by omega)).le
  have hq_c1 : getS c1 (dualBuf + 0x8000 + 592) 20 = HermiteSVP.Gen.fpDualD 384 q D a r := by
    rw [getS_mem_eq hmc1, hquot]
  have hcs_sf : ∀ r', IsCalleeSaved r' → r' ≠ .x1 → r' ≠ .x22 → sf.getReg r' = st.getReg r' :=
    fun r' hcs h1 h22 => (hrf r').trans ((hru2 r' h22).trans ((hreg_u1 r' hcs h1).trans (hcs1 r' hcs)))
  refine ⟨sf, (((GuardedRunsLe.of_exact rc1).thenDo rcopy).thenDo
      (GuardedRunsLe.of_exact (r120.thenDo r121))).mono (by omega) (by omega),
    hpcf, hregs.of_eq (fun r' hcs h1 h22 _ _ => hcs_sf r' hcs h1 h22),
    (hrf .x22).trans hx22_2, (hcs_sf .x23 (by decide) (by decide) (by decide)).trans hx23,
    hcs_sf .x26 (by decide) (by decide) (by decide), hcs_sf .x27 (by decide) (by decide) (by decide),
    fun addr ha hd' => by rw [rdW_mem_eq (hmf.trans hmu2), hmem_u1 addr ha (by omega), rdW_mem_eq hmc1],
    by
      rw [getS_mem_eq (hmf.trans hmu2), ← hq_c1]
      exact getS_trunc_eq (by decide) (by decide) hcopy_wr
        (by rw [hq_c1]; exact le_trans (neg_nonpos.mpr (pow_nonneg (by decide) _)) hdd_nn)
        (by rw [hq_c1]; exact env.harith.hDualD_fit r hrq)⟩

/-- Complete Phase 2 (`87..121`): computes `dualD[r] = fpDualD 384 q D a r` for all `r < q`. -/
private theorem fpDualSetup_phase2 {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q dualBuf k : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {s0 s : State}
    (env : DualEnv regions image myBase muBase dBase a q dualBuf k B MU D)
    (hpc : s.pc = pcAt (myBase + 87)) (hregs : DualRegs muBase dBase a q dualBuf s)
    (hsave : DualSaveOk s0 s dualBuf)
    (hD_in : ∀ r < q, getS s (dBase + 112 * (a + r)) 14 = D (a + r)) :
    ∃ sf : State, GuardedRunsLe regions image s sf (215 + q * 956800) (215 + q * 956800) ∧
      sf.pc = pcAt (myBase + 122) ∧ DualRegs muBase dBase a q dualBuf sf ∧ DualSaveOk s0 sf dualBuf ∧
      MemExcept s sf (fun addr => InRange addr (dualBuf + 0x6000) (dualBuf + 0x8000) ∨
        InRange addr (dualBuf + 0x8000 + 272) (dualBuf + 0x8000 + 920)) ∧
      (∀ r, r < q → getS sf (dualBuf + 0x6000 + 112 * r) 14 = HermiteSVP.Gen.fpDualD 384 q D a r) := by
  have hdual_lt := env.hdual.lt_pow64; have hd_lt := env.hd.lt_pow64; have haq := env.haq; have hq2 := env.hq2; have hq28 := env.hq28
  let P2Mod : Nat → Prop := fun addr =>
    InRange addr (dualBuf + 0x6000) (dualBuf + 0x8000) ∨ InRange addr (dualBuf + 0x8000 + 272) (dualBuf + 0x8000 + 920)
  obtain ⟨s1, rinit, hpc1, hreg1, hsave1, hx22_1, hx23_1, hmem1, hnum1⟩ :=
    fpDualSetup_phase2_init env hpc hregs hsave (hD_in (q - 1) (by omega))
  let RInv : Nat → State → Prop := fun r st =>
    st.pc = pcAt (myBase + 98) ∧ DualRegs muBase dBase a q dualBuf st ∧ DualSaveOk s0 st dualBuf ∧
    st.getReg .x22 = BitVec.ofNat 64 r ∧ st.getReg .x23 = BitVec.ofNat 64 (dualBuf + 0x6000) ∧
    (getU st (dualBuf + 0x8000 + 272) 20 : Int) = D (a + (q - 1)) * (2 : Int) ^ 384 ∧
    (∀ r', r' < q → getS st (dBase + 112 * (a + r')) 14 = D (a + r')) ∧
    (∀ r', r' < r → getS st (dualBuf + 0x6000 + 112 * r') 14 = HermiteSVP.Gen.fpDualD 384 q D a r')
  have hr0 : RInv 0 s1 := ⟨hpc1, hreg1, hsave1, hx22_1, hx23_1, hnum1,
    fun r' hr' => by rw [← hD_in r' hr']; exact getS_congr fun l hl => hmem1 _ (by omega) (by rcases env.hdisj_dd with h | h <;> omega),
    fun _ hr' => absurd hr' (Nat.not_lt_zero _)⟩
  have hrstep : ∀ r st, r < q → RInv r st →
      ∃ st', GuardedRunsLe regions image st st' 956800 956800 ∧ MemExcept st st' P2Mod ∧ RInv (r + 1) st' := by
    intro r st hrq ⟨hpcr, hregr, hsaver, hx22r, hx23r, hnumr, hDr, hddone⟩
    obtain ⟨m1, rm1, hpcm1, hregm1, hx22m1, hx23m1, h26m1, h27m1, hmemm1, hquotm1⟩ :=
      fpDualSetup_r_div env hrq hpcr hregr hx22r hx23r hnumr (hDr (q - 1 - r) (by omega))
    obtain ⟨m2, rm2, hpcm2, hregm2, hx22m2, hx23m2, h26m2, h27m2, hmemm2, hdstm2⟩ :=
      fpDualSetup_r_copy env hrq hpcm1 hregm1 hx22m1 hx23m1 hquotm1
    have hmem_tot : MemExcept st m2 P2Mod :=
      (MemExcept.of_memOnlyIn hmemm1 fun _ hlo hhi => Or.inr ⟨by omega, hhi⟩).trans
        (MemExcept.of_memOnlyIn hmemm2 fun _ hlo hhi => Or.inl ⟨by omega, by omega⟩)
    refine ⟨m2, (rm1.thenDo rm2).mono (by omega) (by omega), hmem_tot, hpcm2, hregm2,
      hsaver.preserve (fun j hj => hmem_tot _ (by omega) (by unfold P2Mod InRange; omega))
        (h26m2.trans h26m1) (h27m2.trans h27m1), hx22m2, hx23m2,
      by
        have hgu : getU m2 (dualBuf + 0x8000 + 272) 20 = getU st (dualBuf + 0x8000 + 272) 20 :=
          getU_congr fun j hj => by rw [hmemm2 _ (by omega) (by omega), hmemm1 _ (by omega) (by omega)]
        rw [hgu, hnumr],
      fun r' hr' => by
        rw [← hDr r' hr']; exact getS_congr fun l hl => hmem_tot _ (by omega) (by unfold P2Mod InRange; rcases env.hdisj_dd with h | h <;> omega),
      fun r' hr' => by
        by_cases heq : r' = r
        · subst heq; exact hdstm2
        · rw [← hddone r' (by omega)]; exact getS_congr fun l hl => by rw [hmemm2 _ (by omega) (by omega), hmemm1 _ (by omega) (by omega)]⟩
  obtain ⟨s2, rloop, hmem2, hpc2, hreg2, hsave2, hx22_2, _, _, _, hdd2⟩ :=
    GuardedRunsLe.loop_up (R := fun x y => MemExcept x y P2Mod)
      (fun x => MemExcept.refl x P2Mod) (fun _ _ _ => MemExcept.trans) q hrstep hr0
  obtain ⟨sf, r98, hpcf, hmf, hrf⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice env.hslice (k := 98) (by rw [fpDualSetupCode_len]; decide) hpc2) hpc2
      (by rw [hx22_2, hreg2.hx21]) (pcAt_br myBase (by omega) (by decide) (by decide))
  refine ⟨sf, ((rinit.thenDo rloop).thenDo (GuardedRunsLe.of_exact r98)).mono (by omega) (by omega),
    hpcf, hreg2.of_eq (fun r _ _ _ _ _ => hrf r),
    hsave2.preserve (fun _ _ => rdW_mem_eq hmf _) (hrf .x26) (hrf .x27),
    ((MemExcept.of_memOnlyIn hmem1 fun _ hlo hhi => Or.inr ⟨hlo, by omega⟩).trans hmem2).trans
      (MemExcept.of_mem_eq hmf P2Mod),
    fun r hr => by rw [getS_mem_eq hmf, hdd2 r hr]⟩

-- =====================================================================
-- Section 7: Master Relocatable Specification (`fpDualSetup_spec`)
-- =====================================================================

/-- Complete relocatable specification of `fpDualSetupCode` (134 instrs, `≤ cyDualSetup q` cycles):
computes exact `dualMU[m, t] = fpDualMU 384 q MU a m t` at `dualBuf + 56 * (m*(m-1)/2 + t)`
and `dualD[r] = fpDualD 384 q D a r` at `dualBuf + 0x6000 + 112 * r`, modifies ONLY
`[dualBuf, dualBuf + 8 * 16384)`, and preserves ALL `IsCalleeSaved` registers! -/
theorem fpDualSetup_spec {regions : MemoryRegions} {image : Image}
    {myBase muBase dBase a q dualBuf k ret : Nat} {B : Step0LeafBases}
    {MU : Nat → Nat → Int} {D : Nat → Int} {s0 : State}
    (hslice : SliceAt image myBase (fpDualSetupCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 134 < 2 ^ 17)
    (hmu : BufOk regions image muBase (7 * (k * (k - 1) / 2)) false)
    (hd : BufOk regions image dBase (14 * k) false)
    (hdual : BufOk regions image dualBuf 16384 true)
    (hdisj_md : dualBuf + 8 * 16384 ≤ muBase ∨ muBase + 56 * (k * (k - 1) / 2) ≤ dualBuf)
    (hdisj_dd : dualBuf + 8 * 16384 ≤ dBase ∨ dBase + 112 * k ≤ dualBuf)
    (haq : a + q ≤ k) (hk : k < 2 ^ 20) (hq2 : 2 ≤ q) (hq28 : q ≤ 28)
    (harith : DualSetupArithOk q a MU D)
    (hMU_in : ∀ i < q, ∀ j < i,
      getS s0 (muBase + 56 * ((a + i) * (a + i - 1) / 2 + (a + j))) 7 = MU (a + i) (a + j))
    (hD_in : ∀ r < q, getS s0 (dBase + 112 * (a + r)) 14 = D (a + r))
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 muBase) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 dBase)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 a) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 q)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 dualBuf) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (cyDualSetup q) (cyDualSetup q) ∧
      sf.pc = pcAt ret ∧ MemOnlyIn s0 sf dualBuf (dualBuf + 8 * 16384) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      (∀ m t, m < q → t < m →
        getS sf (dualBuf + 56 * (m * (m - 1) / 2 + t)) 7 = HermiteSVP.Gen.fpDualMU 384 q MU a m t) ∧
      (∀ r, r < q →
        getS sf (dualBuf + 0x6000 + 112 * r) 14 = HermiteSVP.Gen.fpDualD 384 q D a r) := by
  have env : DualEnv regions image myBase muBase dBase a q dualBuf k B MU D :=
    ⟨hslice, hB, hmy, hmu, hd, hdual, hdisj_md, hdisj_dd, haq, hk, hq2, hq28, harith⟩
  have hdual_lt := hdual.lt_pow64; have hmu_lt := hmu.lt_pow64; have hd_lt := hd.lt_pow64
  obtain ⟨s1, r1, hpc1, hx5_1, hr1, hmem1, hsave1⟩ := fpDualSetup_prologue_save hslice hdual hpc hx14
  obtain ⟨s2, r2, hpc2, hm2, hreg2, hsave2⟩ :=
    fpDualSetup_prologue_init (regions := regions) hslice hq2 hq28 hpc1 hx5_1
      ((hr1 .x10 (by decide)).trans hx10) ((hr1 .x11 (by decide)).trans hx11)
      ((hr1 .x12 (by decide)).trans hx12) ((hr1 .x13 (by decide)).trans hx13)
      ((hr1 .x14 (by decide)).trans hx14) hsave1
  have hmem_s0_s2 : MemOnlyIn s0 s2 (dualBuf + 0x8000) (dualBuf + 0x8000 + 88) :=
    hmem1.trans (MemOnlyIn.of_mem_eq hm2 _ _)
  obtain ⟨s3, r3, hpc3, hreg3, hsave3, hmem3, hdmu3⟩ :=
    fpDualSetup_phase1 env hpc2 hreg2 hsave2 (fun i hi j hj => by
      have htri := triIdx_lt (k := k) (by omega : a + i < k) (by omega : a + j < a + i)
      unfold triIdx at htri ⊢; rw [← hMU_in i hi j hj]
      exact getS_congr fun l hl => hmem_s0_s2 _ (by omega) (by rcases hdisj_md with h | h <;> omega))
  obtain ⟨s4, r4, hpc4, hreg4, hsave4, hmem4, hdd4⟩ :=
    fpDualSetup_phase2 env hpc3 hreg3 hsave3 (fun r hr => by
      rw [← hD_in r hr]; refine getS_congr fun l hl => ?_
      rw [hmem3 _ (by omega) (by unfold InRange; rcases hdisj_dd with h | h <;> omega)]
      exact hmem_s0_s2 _ (by omega) (by rcases hdisj_dd with h | h <;> omega))
  obtain ⟨sf, r5, hpcf, hmf, hcsf⟩ := fpDualSetup_epilogue hslice hdual hret hpc4 hra hreg4.hx8 hsave4
  have rtot := (((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo r3).thenDo r4).thenDo (GuardedRunsLe.of_exact r5)
  refine ⟨sf, rtot.mono (by unfold cyDualSetup; omega) (by unfold cyDualSetup; omega), hpcf,
    fun addr ha hd' => by
      rw [rdW_mem_eq hmf, hmem4 addr ha (by unfold InRange; omega),
          hmem3 addr ha (by unfold InRange; omega), hmem_s0_s2 addr ha (by omega)],
    hcsf,
    fun m t hm ht => by
      have htri : triIdx m t < 378 := (triIdx_lt (k := 28) (by omega) ht).trans_le (by decide)
      unfold triIdx at htri
      rw [getS_mem_eq hmf, ← hdmu3 m t hm ht]
      exact getS_congr fun l hl => hmem4 _ (by omega) (by unfold InRange; omega),
    fun r hr => by rw [getS_mem_eq hmf, hdd4 r hr]⟩

end Submission.Step0
