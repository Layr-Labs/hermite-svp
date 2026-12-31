import Submission.Compressor.Adapters.BlockLiftMath
import Submission.Compressor.Adapters.JalrWrap
import Submission.Compressor.Primal.Lift
import Submission.Compressor.Dual.LiftModeB
import Submission.Compressor.Dual.LiftMatVec

/-!
# Relocatable RV64IM Dual-HKZ Block Lift — Phase 1 (`Compressor.Adapters.BlockLiftFromZred`)

Provides:
- Shared 14-register save/restore helpers (`blSave14Code`, `blEpilogue14Code`) preserving
  **`IsFullCalleeSaved`** (`sp` + all 13 `IsCalleeSaved`: `ra, s0..s11`) with zero stack usage.
- **`dualBlockLiftFromZredCode` (611 instrs, 0 hardware `DIV`/`REM`):**
  Given Mode B upper-triangular `Z'`, black-box reduced basis `Z'_red = Z' * V`, and compact
  `int16_t` `U ∈ SL_k(ℤ)`, chains verified `triBacksubCode` and `dualLiftModeBCode` column-by-column
  to recover `V` and `W_dual = P * U * V` with `JALR x0, ra, 0` return and strict `MemExcept` framing.
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal Compressor.Dual
open Matrix

-- =====================================================================
-- Section 0: Shared Helpers & 14-Reg Save/Restore (`IsFullCalleeSaved`)
-- =====================================================================

theorem blPcAtBr (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

theorem blPcAtJl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

theorem blSlli4 {n : Nat} (hn : n < 2 ^ 60) :
    BitVec.ofNat 64 n <<< (4#6).toNat = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
      show (4#6).toNat = 4 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  ring

theorem blBv64SubNat {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv64_toNat_eq ha, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  omega

theorem blSliceShift {image : Image} {a b : Nat} {code : List Instruction}
    (h : SliceAt image a code) (hab : a = b) : SliceAt image b code := hab ▸ h

theorem blRetLt {base n N : Nat} (h : 0x1000 + 4 * (base + N) < 2 ^ 64) (hn : n ≤ N) :
    0x1000 + 4 * (base + n) < 2 ^ 64 := by omega

theorem blAlignToDwordEq {a : Nat} (_ha : a < 2 ^ 64) :
    alignToDword (BitVec.ofNat 64 a) = BitVec.ofNat 64 ((a / 8) * 8) := by
  unfold alignToDword
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h3 : i < 3
  · have ht7 : Nat.testBit 7 i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    rw [ht7, Bool.not_true, Bool.and_false, Nat.testBit_eq_decide_div_mod_eq]
    have hmul : ((a / 8) * 8) / 2 ^ i % 2 = 0 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    exact (decide_eq_false (by omega)).symm
  · have ht7 : Nat.testBit 7 i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have : 8 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 3 ≤ i by omega)
        exact le_trans (by decide : 8 ≤ 2 ^ 3) this
      exact decide_eq_false (by rw [Nat.div_eq_of_lt (by omega)]; decide)
    rw [ht7, Bool.not_false, Bool.and_true, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 8 * 2 ^ (i - 3) := by
      rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add, show 3 + (i - 3) = i by omega]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm (a / 8) 8,
        Nat.mul_div_mul_left _ _ (show 0 < 8 by decide)]

theorem blRdHOfMemExcept {s0 st : State} {P : Nat → Prop} (hmod : MemExcept s0 st P)
    {addr : Nat} (ha64 : addr < 2 ^ 64) (hnot : ¬P ((addr / 8) * 8)) :
    rdH st addr = rdH s0 addr := by
  have hdw : rdW st ((addr / 8) * 8) = rdW s0 ((addr / 8) * 8) :=
    hmod.rdW_eq (by omega) hnot
  unfold rdH MachineState.getHalfword
  rw [blAlignToDwordEq ha64]
  exact congrArg (fun w => extractHalfword w _) hdw

/-- Read a dense row-major `n × d` signed integer matrix (`L` limbs/entry). -/
def readRowMajorRectMat (s : State) (ptr L n d : Nat) : Matrix (Fin n) (Fin d) Int :=
  Matrix.of fun i j => getS s (ptr + 8 * ((i.val * d + j.val) * L)) L

/-- Registers saved in `scratch[0..13]`: `ra, sp, s0..s11` (all 14 `IsFullCalleeSaved` regs). -/
abbrev blSaveReg14 : Nat → Reg
  | 0 => .x1  | 1 => .x2  | 2 => .x8  | 3 => .x9  | 4 => .x18 | 5 => .x19 | 6 => .x20
  | 7 => .x21 | 8 => .x22 | 9 => .x23 | 10 => .x24 | 11 => .x25 | 12 => .x26 | _ => .x27

/-- Shared 14-instruction register save (`x1, x2, x8, x9, x18..x27` to `0(x5)..104(x5)`). -/
def blSave14Code : List Instruction :=
  [ .base (.SD .x5 .x1  (0   : BitVec 12)), .base (.SD .x5 .x2  (8   : BitVec 12))
  , .base (.SD .x5 .x8  (16  : BitVec 12)), .base (.SD .x5 .x9  (24  : BitVec 12))
  , .base (.SD .x5 .x18 (32  : BitVec 12)), .base (.SD .x5 .x19 (40  : BitVec 12))
  , .base (.SD .x5 .x20 (48  : BitVec 12)), .base (.SD .x5 .x21 (56  : BitVec 12))
  , .base (.SD .x5 .x22 (64  : BitVec 12)), .base (.SD .x5 .x23 (72  : BitVec 12))
  , .base (.SD .x5 .x24 (80  : BitVec 12)), .base (.SD .x5 .x25 (88  : BitVec 12))
  , .base (.SD .x5 .x26 (96  : BitVec 12)), .base (.SD .x5 .x27 (104 : BitVec 12)) ]

/-- Shared 15-instruction epilogue restoring `ra, sp, s0, s2..s11`, `s1` last, then `JALR x0, x1, 0`. -/
def blEpilogue14Code : List Instruction :=
  [ .base (.LD   .x1  .x9 (0   : BitVec 12)), .base (.LD   .x2  .x9 (8   : BitVec 12))
  , .base (.LD   .x8  .x9 (16  : BitVec 12)), .base (.LD   .x18 .x9 (32  : BitVec 12))
  , .base (.LD   .x19 .x9 (40  : BitVec 12)), .base (.LD   .x20 .x9 (48  : BitVec 12))
  , .base (.LD   .x21 .x9 (56  : BitVec 12)), .base (.LD   .x22 .x9 (64  : BitVec 12))
  , .base (.LD   .x23 .x9 (72  : BitVec 12)), .base (.LD   .x24 .x9 (80  : BitVec 12))
  , .base (.LD   .x25 .x9 (88  : BitVec 12)), .base (.LD   .x26 .x9 (96  : BitVec 12))
  , .base (.LD   .x27 .x9 (104 : BitVec 12)), .base (.LD   .x9  .x9 (24  : BitVec 12))
  , .base (.JALR .x0  .x1 (0   : BitVec 12)) ]

theorem blSave14Code_length : blSave14Code.length = 14 := rfl
theorem blEpilogue14Code_length : blEpilogue14Code.length = 15 := rfl
theorem blSave14Code_encodable : blSave14Code.all isEncodable = true := by decide
theorem blEpilogue14Code_encodable : blEpilogue14Code.all isEncodable = true := by decide

theorem blSave14_spec {regions : MemoryRegions} {image : Image}
    {base off scr S : Nat} {s : State}
    (hsl : SliceAt image (base + off) blSave14Code)
    (hscr : BufOk regions image scr S true) (hS : 14 ≤ S)
    (hpc : s.pc = pcAt (base + off)) (hx5 : s.getReg .x5 = BitVec.ofNat 64 scr) :
    ∃ s' : State, GuardedRuns regions image s s' 14 14 ∧
      s'.pc = pcAt (base + (off + 14)) ∧
      MemOnlyIn s s' scr (scr + 112) ∧
      (∀ j < 14, rdW s' (scr + 8 * j) = s.getReg (blSaveReg14 j)) ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  have hlt64 := hscr.lt_pow64
  obtain ⟨a0, r0, p0, e0, n0, g0⟩ := step_sd_off (i := 0) (fetch_sub hsl (k := 0) (by decide) rfl (by omega) hpc) hpc hscr (by omega) hx5 (by decide)
  obtain ⟨a1, r1, p1, e1, n1, g1⟩ := step_sd_off (i := 1) (fetch_sub hsl (k := 1) (by decide) rfl (by omega) p0) p0 hscr (by omega) ((g0 .x5).trans hx5) (by decide)
  obtain ⟨a2, r2, p2, e2, n2, g2⟩ := step_sd_off (i := 2) (fetch_sub hsl (k := 2) (by decide) rfl (by omega) p1) p1 hscr (by omega) ((g1 .x5).trans ((g0 .x5).trans hx5)) (by decide)
  obtain ⟨a3, r3, p3, e3, n3, g3⟩ := step_sd_off (i := 3) (fetch_sub hsl (k := 3) (by decide) rfl (by omega) p2) p2 hscr (by omega) ((g2 .x5).trans ((g1 .x5).trans ((g0 .x5).trans hx5))) (by decide)
  obtain ⟨a4, r4, p4, e4, n4, g4⟩ := step_sd_off (i := 4) (fetch_sub hsl (k := 4) (by decide) rfl (by omega) p3) p3 hscr (by omega) ((g3 .x5).trans ((g2 .x5).trans ((g1 .x5).trans ((g0 .x5).trans hx5)))) (by decide)
  obtain ⟨a5, r5, p5, e5, n5, g5⟩ := step_sd_off (i := 5) (fetch_sub hsl (k := 5) (by decide) rfl (by omega) p4) p4 hscr (by omega) ((g4 .x5).trans ((g3 .x5).trans ((g2 .x5).trans ((g1 .x5).trans ((g0 .x5).trans hx5))))) (by decide)
  obtain ⟨a6, r6, p6, e6, n6, g6⟩ := step_sd_off (i := 6) (fetch_sub hsl (k := 6) (by decide) rfl (by omega) p5) p5 hscr (by omega) ((g5 .x5).trans ((g4 .x5).trans ((g3 .x5).trans ((g2 .x5).trans ((g1 .x5).trans ((g0 .x5).trans hx5)))))) (by decide)
  obtain ⟨a7, r7, p7, e7, n7, g7⟩ := step_sd_off (i := 7) (fetch_sub hsl (k := 7) (by decide) rfl (by omega) p6) p6 hscr (by omega) ((g6 .x5).trans ((g5 .x5).trans ((g4 .x5).trans ((g3 .x5).trans ((g2 .x5).trans ((g1 .x5).trans ((g0 .x5).trans hx5))))))) (by decide)
  obtain ⟨a8, r8, p8, e8, n8, g8⟩ := step_sd_off (i := 8) (fetch_sub hsl (k := 8) (by decide) rfl (by omega) p7) p7 hscr (by omega) ((g7 .x5).trans ((g6 .x5).trans ((g5 .x5).trans ((g4 .x5).trans ((g3 .x5).trans ((g2 .x5).trans ((g1 .x5).trans ((g0 .x5).trans hx5)))))))) (by decide)
  obtain ⟨a9, r9, p9, e9, n9, g9⟩ := step_sd_off (i := 9) (fetch_sub hsl (k := 9) (by decide) rfl (by omega) p8) p8 hscr (by omega) ((g8 .x5).trans ((g7 .x5).trans ((g6 .x5).trans ((g5 .x5).trans ((g4 .x5).trans ((g3 .x5).trans ((g2 .x5).trans ((g1 .x5).trans ((g0 .x5).trans hx5))))))))) (by decide)
  obtain ⟨a10, r10, p10, e10, n10, g10⟩ := step_sd_off (i := 10) (fetch_sub hsl (k := 10) (by decide) rfl (by omega) p9) p9 hscr (by omega) ((g9 .x5).trans ((g8 .x5).trans ((g7 .x5).trans ((g6 .x5).trans ((g5 .x5).trans ((g4 .x5).trans ((g3 .x5).trans ((g2 .x5).trans ((g1 .x5).trans ((g0 .x5).trans hx5)))))))))) (by decide)
  obtain ⟨a11, r11, p11, e11, n11, g11⟩ := step_sd_off (i := 11) (fetch_sub hsl (k := 11) (by decide) rfl (by omega) p10) p10 hscr (by omega) ((g10 .x5).trans ((g9 .x5).trans ((g8 .x5).trans ((g7 .x5).trans ((g6 .x5).trans ((g5 .x5).trans ((g4 .x5).trans ((g3 .x5).trans ((g2 .x5).trans ((g1 .x5).trans ((g0 .x5).trans hx5))))))))))) (by decide)
  obtain ⟨a12, r12, p12, e12, n12, g12⟩ := step_sd_off (i := 12) (fetch_sub hsl (k := 12) (by decide) rfl (by omega) p11) p11 hscr (by omega) ((g11 .x5).trans ((g10 .x5).trans ((g9 .x5).trans ((g8 .x5).trans ((g7 .x5).trans ((g6 .x5).trans ((g5 .x5).trans ((g4 .x5).trans ((g3 .x5).trans ((g2 .x5).trans ((g1 .x5).trans ((g0 .x5).trans hx5)))))))))))) (by decide)
  obtain ⟨a13, r13, p13, e13, n13, g13⟩ := step_sd_off (i := 13) (fetch_sub hsl (k := 13) (by decide) rfl (by omega) p12) p12 hscr (by omega) ((g12 .x5).trans ((g11 .x5).trans ((g10 .x5).trans ((g9 .x5).trans ((g8 .x5).trans ((g7 .x5).trans ((g6 .x5).trans ((g5 .x5).trans ((g4 .x5).trans ((g3 .x5).trans ((g2 .x5).trans ((g1 .x5).trans ((g0 .x5).trans hx5))))))))))))) (by decide)
  have hrun := ((((((((((((r0.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13
  refine ⟨a13, hrun, by rw [p13]; congr 1,
    fun a ha hd => by rw [n13 a ha (by omega), n12 a ha (by omega), n11 a ha (by omega), n10 a ha (by omega), n9 a ha (by omega), n8 a ha (by omega), n7 a ha (by omega), n6 a ha (by omega), n5 a ha (by omega), n4 a ha (by omega), n3 a ha (by omega), n2 a ha (by omega), n1 a ha (by omega), n0 a ha (by omega)],
    fun j hj => ?_,
    fun r => (g13 r).trans ((g12 r).trans ((g11 r).trans ((g10 r).trans ((g9 r).trans ((g8 r).trans ((g7 r).trans ((g6 r).trans ((g5 r).trans ((g4 r).trans ((g3 r).trans ((g2 r).trans ((g1 r).trans (g0 r)))))))))))))⟩
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [n13 _ (by omega) (by omega), n12 _ (by omega) (by omega), n11 _ (by omega) (by omega), n10 _ (by omega) (by omega), n9 _ (by omega) (by omega), n8 _ (by omega) (by omega), n7 _ (by omega) (by omega), n6 _ (by omega) (by omega), n5 _ (by omega) (by omega), n4 _ (by omega) (by omega), n3 _ (by omega) (by omega), n2 _ (by omega) (by omega), n1 _ (by omega) (by omega), e0]; rfl
  · rw [n13 _ (by omega) (by omega), n12 _ (by omega) (by omega), n11 _ (by omega) (by omega), n10 _ (by omega) (by omega), n9 _ (by omega) (by omega), n8 _ (by omega) (by omega), n7 _ (by omega) (by omega), n6 _ (by omega) (by omega), n5 _ (by omega) (by omega), n4 _ (by omega) (by omega), n3 _ (by omega) (by omega), n2 _ (by omega) (by omega), e1, g0 .x2]; rfl
  · rw [n13 _ (by omega) (by omega), n12 _ (by omega) (by omega), n11 _ (by omega) (by omega), n10 _ (by omega) (by omega), n9 _ (by omega) (by omega), n8 _ (by omega) (by omega), n7 _ (by omega) (by omega), n6 _ (by omega) (by omega), n5 _ (by omega) (by omega), n4 _ (by omega) (by omega), n3 _ (by omega) (by omega), e2, g1 .x8, g0 .x8]; rfl
  · rw [n13 _ (by omega) (by omega), n12 _ (by omega) (by omega), n11 _ (by omega) (by omega), n10 _ (by omega) (by omega), n9 _ (by omega) (by omega), n8 _ (by omega) (by omega), n7 _ (by omega) (by omega), n6 _ (by omega) (by omega), n5 _ (by omega) (by omega), n4 _ (by omega) (by omega), e3, g2 .x9, g1 .x9, g0 .x9]; rfl
  · rw [n13 _ (by omega) (by omega), n12 _ (by omega) (by omega), n11 _ (by omega) (by omega), n10 _ (by omega) (by omega), n9 _ (by omega) (by omega), n8 _ (by omega) (by omega), n7 _ (by omega) (by omega), n6 _ (by omega) (by omega), n5 _ (by omega) (by omega), e4, g3 .x18, g2 .x18, g1 .x18, g0 .x18]; rfl
  · rw [n13 _ (by omega) (by omega), n12 _ (by omega) (by omega), n11 _ (by omega) (by omega), n10 _ (by omega) (by omega), n9 _ (by omega) (by omega), n8 _ (by omega) (by omega), n7 _ (by omega) (by omega), n6 _ (by omega) (by omega), e5, g4 .x19, g3 .x19, g2 .x19, g1 .x19, g0 .x19]; rfl
  · rw [n13 _ (by omega) (by omega), n12 _ (by omega) (by omega), n11 _ (by omega) (by omega), n10 _ (by omega) (by omega), n9 _ (by omega) (by omega), n8 _ (by omega) (by omega), n7 _ (by omega) (by omega), e6, g5 .x20, g4 .x20, g3 .x20, g2 .x20, g1 .x20, g0 .x20]; rfl
  · rw [n13 _ (by omega) (by omega), n12 _ (by omega) (by omega), n11 _ (by omega) (by omega), n10 _ (by omega) (by omega), n9 _ (by omega) (by omega), n8 _ (by omega) (by omega), e7, g6 .x21, g5 .x21, g4 .x21, g3 .x21, g2 .x21, g1 .x21, g0 .x21]; rfl
  · rw [n13 _ (by omega) (by omega), n12 _ (by omega) (by omega), n11 _ (by omega) (by omega), n10 _ (by omega) (by omega), n9 _ (by omega) (by omega), e8, g7 .x22, g6 .x22, g5 .x22, g4 .x22, g3 .x22, g2 .x22, g1 .x22, g0 .x22]; rfl
  · rw [n13 _ (by omega) (by omega), n12 _ (by omega) (by omega), n11 _ (by omega) (by omega), n10 _ (by omega) (by omega), e9, g8 .x23, g7 .x23, g6 .x23, g5 .x23, g4 .x23, g3 .x23, g2 .x23, g1 .x23, g0 .x23]; rfl
  · rw [n13 _ (by omega) (by omega), n12 _ (by omega) (by omega), n11 _ (by omega) (by omega), e10, g9 .x24, g8 .x24, g7 .x24, g6 .x24, g5 .x24, g4 .x24, g3 .x24, g2 .x24, g1 .x24, g0 .x24]; rfl
  · rw [n13 _ (by omega) (by omega), n12 _ (by omega) (by omega), e11, g10 .x25, g9 .x25, g8 .x25, g7 .x25, g6 .x25, g5 .x25, g4 .x25, g3 .x25, g2 .x25, g1 .x25, g0 .x25]; rfl
  · rw [n13 _ (by omega) (by omega), e12, g11 .x26, g10 .x26, g9 .x26, g8 .x26, g7 .x26, g6 .x26, g5 .x26, g4 .x26, g3 .x26, g2 .x26, g1 .x26, g0 .x26]; rfl
  · rw [e13, g12 .x27, g11 .x27, g10 .x27, g9 .x27, g8 .x27, g7 .x27, g6 .x27, g5 .x27, g4 .x27, g3 .x27, g2 .x27, g1 .x27, g0 .x27]; rfl

theorem blEpilogue14_spec {regions : MemoryRegions} {image : Image}
    {base off scr S ret : Nat} {s s0 : State}
    (hsl : SliceAt image (base + off) blEpilogue14Code)
    (hscr : BufOk regions image scr S false) (hS : 14 ≤ S)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt (base + off)) (hx9 : s.getReg .x9 = BitVec.ofNat 64 scr)
    (hsave : ∀ j < 14, rdW s (scr + 8 * j) = s0.getReg (blSaveReg14 j))
    (hra : s0.getReg .x1 = pcAt ret) :
    ∃ sf : State, GuardedRuns regions image s sf 15 15 ∧
      sf.pc = pcAt ret ∧ sf.mem = s.mem ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) := by
  obtain ⟨e0, r0, p0, m0, v0, g0⟩ := step_ld_off (i := 0) (fetch_sub hsl (k := 0) (by decide) rfl (by omega) hpc) hpc hscr (by omega) hx9 (by decide) (by decide)
  obtain ⟨e1, r1, p1, m1, v1, g1⟩ := step_ld_off (i := 1) (fetch_sub hsl (k := 1) (by decide) rfl (by omega) p0) p0 hscr (by omega) ((g0 .x9 (by decide)).trans hx9) (by decide) (by decide)
  obtain ⟨e2, r2, p2, m2, v2, g2⟩ := step_ld_off (i := 2) (fetch_sub hsl (k := 2) (by decide) rfl (by omega) p1) p1 hscr (by omega) ((g1 .x9 (by decide)).trans ((g0 .x9 (by decide)).trans hx9)) (by decide) (by decide)
  obtain ⟨e3, r3, p3, m3, v3, g3⟩ := step_ld_off (i := 4) (fetch_sub hsl (k := 3) (by decide) rfl (by omega) p2) p2 hscr (by omega) ((g2 .x9 (by decide)).trans ((g1 .x9 (by decide)).trans ((g0 .x9 (by decide)).trans hx9))) (by decide) (by decide)
  obtain ⟨e4, r4, p4, m4, v4, g4⟩ := step_ld_off (i := 5) (fetch_sub hsl (k := 4) (by decide) rfl (by omega) p3) p3 hscr (by omega) ((g3 .x9 (by decide)).trans ((g2 .x9 (by decide)).trans ((g1 .x9 (by decide)).trans ((g0 .x9 (by decide)).trans hx9)))) (by decide) (by decide)
  obtain ⟨e5, r5, p5, m5, v5, g5⟩ := step_ld_off (i := 6) (fetch_sub hsl (k := 5) (by decide) rfl (by omega) p4) p4 hscr (by omega) ((g4 .x9 (by decide)).trans ((g3 .x9 (by decide)).trans ((g2 .x9 (by decide)).trans ((g1 .x9 (by decide)).trans ((g0 .x9 (by decide)).trans hx9))))) (by decide) (by decide)
  obtain ⟨e6, r6, p6, m6, v6, g6⟩ := step_ld_off (i := 7) (fetch_sub hsl (k := 6) (by decide) rfl (by omega) p5) p5 hscr (by omega) ((g5 .x9 (by decide)).trans ((g4 .x9 (by decide)).trans ((g3 .x9 (by decide)).trans ((g2 .x9 (by decide)).trans ((g1 .x9 (by decide)).trans ((g0 .x9 (by decide)).trans hx9)))))) (by decide) (by decide)
  obtain ⟨e7, r7, p7, m7, v7, g7⟩ := step_ld_off (i := 8) (fetch_sub hsl (k := 7) (by decide) rfl (by omega) p6) p6 hscr (by omega) ((g6 .x9 (by decide)).trans ((g5 .x9 (by decide)).trans ((g4 .x9 (by decide)).trans ((g3 .x9 (by decide)).trans ((g2 .x9 (by decide)).trans ((g1 .x9 (by decide)).trans ((g0 .x9 (by decide)).trans hx9))))))) (by decide) (by decide)
  obtain ⟨e8, r8, p8, m8, v8, g8⟩ := step_ld_off (i := 9) (fetch_sub hsl (k := 8) (by decide) rfl (by omega) p7) p7 hscr (by omega) ((g7 .x9 (by decide)).trans ((g6 .x9 (by decide)).trans ((g5 .x9 (by decide)).trans ((g4 .x9 (by decide)).trans ((g3 .x9 (by decide)).trans ((g2 .x9 (by decide)).trans ((g1 .x9 (by decide)).trans ((g0 .x9 (by decide)).trans hx9)))))))) (by decide) (by decide)
  obtain ⟨e9, r9, p9, m9, v9, g9⟩ := step_ld_off (i := 10) (fetch_sub hsl (k := 9) (by decide) rfl (by omega) p8) p8 hscr (by omega) ((g8 .x9 (by decide)).trans ((g7 .x9 (by decide)).trans ((g6 .x9 (by decide)).trans ((g5 .x9 (by decide)).trans ((g4 .x9 (by decide)).trans ((g3 .x9 (by decide)).trans ((g2 .x9 (by decide)).trans ((g1 .x9 (by decide)).trans ((g0 .x9 (by decide)).trans hx9))))))))) (by decide) (by decide)
  obtain ⟨e10, r10, p10, m10, v10, g10⟩ := step_ld_off (i := 11) (fetch_sub hsl (k := 10) (by decide) rfl (by omega) p9) p9 hscr (by omega) ((g9 .x9 (by decide)).trans ((g8 .x9 (by decide)).trans ((g7 .x9 (by decide)).trans ((g6 .x9 (by decide)).trans ((g5 .x9 (by decide)).trans ((g4 .x9 (by decide)).trans ((g3 .x9 (by decide)).trans ((g2 .x9 (by decide)).trans ((g1 .x9 (by decide)).trans ((g0 .x9 (by decide)).trans hx9)))))))))) (by decide) (by decide)
  obtain ⟨e11, r11, p11, m11, v11, g11⟩ := step_ld_off (i := 12) (fetch_sub hsl (k := 11) (by decide) rfl (by omega) p10) p10 hscr (by omega) ((g10 .x9 (by decide)).trans ((g9 .x9 (by decide)).trans ((g8 .x9 (by decide)).trans ((g7 .x9 (by decide)).trans ((g6 .x9 (by decide)).trans ((g5 .x9 (by decide)).trans ((g4 .x9 (by decide)).trans ((g3 .x9 (by decide)).trans ((g2 .x9 (by decide)).trans ((g1 .x9 (by decide)).trans ((g0 .x9 (by decide)).trans hx9))))))))))) (by decide) (by decide)
  obtain ⟨e12, r12, p12, m12, v12, g12⟩ := step_ld_off (i := 13) (fetch_sub hsl (k := 12) (by decide) rfl (by omega) p11) p11 hscr (by omega) ((g11 .x9 (by decide)).trans ((g10 .x9 (by decide)).trans ((g9 .x9 (by decide)).trans ((g8 .x9 (by decide)).trans ((g7 .x9 (by decide)).trans ((g6 .x9 (by decide)).trans ((g5 .x9 (by decide)).trans ((g4 .x9 (by decide)).trans ((g3 .x9 (by decide)).trans ((g2 .x9 (by decide)).trans ((g1 .x9 (by decide)).trans ((g0 .x9 (by decide)).trans hx9)))))))))))) (by decide) (by decide)
  obtain ⟨e13, r13, p13, m13, v13, g13⟩ := step_ld_off (i := 3) (fetch_sub hsl (k := 13) (by decide) rfl (by omega) p12) p12 hscr (by omega) ((g12 .x9 (by decide)).trans ((g11 .x9 (by decide)).trans ((g10 .x9 (by decide)).trans ((g9 .x9 (by decide)).trans ((g8 .x9 (by decide)).trans ((g7 .x9 (by decide)).trans ((g6 .x9 (by decide)).trans ((g5 .x9 (by decide)).trans ((g4 .x9 (by decide)).trans ((g3 .x9 (by decide)).trans ((g2 .x9 (by decide)).trans ((g1 .x9 (by decide)).trans ((g0 .x9 (by decide)).trans hx9))))))))))))) (by decide) (by decide)
  have hm13 : e13.mem = s.mem := m13.trans (m12.trans (m11.trans (m10.trans (m9.trans (m8.trans (m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans (m1.trans m0))))))))))))
  have he13_ra : e13.getReg .x1 = pcAt ret := by
    rw [g13 .x1 (by decide), g12 .x1 (by decide), g11 .x1 (by decide), g10 .x1 (by decide), g9 .x1 (by decide), g8 .x1 (by decide), g7 .x1 (by decide), g6 .x1 (by decide), g5 .x1 (by decide), g4 .x1 (by decide), g3 .x1 (by decide), g2 .x1 (by decide), g1 .x1 (by decide), v0]
    exact (hsave 0 (by decide)).trans hra
  obtain ⟨sf, rf, pf, mf, gf⟩ := step_ret_ex (regions := regions) (fetch_sub hsl (k := 14) (by decide) rfl (by omega) p13) p13 he13_ra hret
  have hrun := (((((((((((((r0.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo rf
  refine ⟨sf, hrun, pf, mf.trans hm13, fullCalleeSaved_of_callee_and_sp (fun r hcs => ?_) ?_⟩
  · rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (gf .x1).trans (he13_ra.trans hra.symm)
    · rw [gf .x8, g13 .x8 (by decide), g12 .x8 (by decide), g11 .x8 (by decide), g10 .x8 (by decide), g9 .x8 (by decide), g8 .x8 (by decide), g7 .x8 (by decide), g6 .x8 (by decide), g5 .x8 (by decide), g4 .x8 (by decide), g3 .x8 (by decide), v2]; unfold rdW MachineState.getMem; rw [m1, m0]; exact hsave 2 (by decide)
    · rw [gf .x9, v13]; unfold rdW MachineState.getMem; rw [m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, m0]; exact hsave 3 (by decide)
    · rw [gf .x18, g13 .x18 (by decide), g12 .x18 (by decide), g11 .x18 (by decide), g10 .x18 (by decide), g9 .x18 (by decide), g8 .x18 (by decide), g7 .x18 (by decide), g6 .x18 (by decide), g5 .x18 (by decide), g4 .x18 (by decide), v3]; unfold rdW MachineState.getMem; rw [m2, m1, m0]; exact hsave 4 (by decide)
    · rw [gf .x19, g13 .x19 (by decide), g12 .x19 (by decide), g11 .x19 (by decide), g10 .x19 (by decide), g9 .x19 (by decide), g8 .x19 (by decide), g7 .x19 (by decide), g6 .x19 (by decide), g5 .x19 (by decide), v4]; unfold rdW MachineState.getMem; rw [m3, m2, m1, m0]; exact hsave 5 (by decide)
    · rw [gf .x20, g13 .x20 (by decide), g12 .x20 (by decide), g11 .x20 (by decide), g10 .x20 (by decide), g9 .x20 (by decide), g8 .x20 (by decide), g7 .x20 (by decide), g6 .x20 (by decide), v5]; unfold rdW MachineState.getMem; rw [m4, m3, m2, m1, m0]; exact hsave 6 (by decide)
    · rw [gf .x21, g13 .x21 (by decide), g12 .x21 (by decide), g11 .x21 (by decide), g10 .x21 (by decide), g9 .x21 (by decide), g8 .x21 (by decide), g7 .x21 (by decide), v6]; unfold rdW MachineState.getMem; rw [m5, m4, m3, m2, m1, m0]; exact hsave 7 (by decide)
    · rw [gf .x22, g13 .x22 (by decide), g12 .x22 (by decide), g11 .x22 (by decide), g10 .x22 (by decide), g9 .x22 (by decide), g8 .x22 (by decide), v7]; unfold rdW MachineState.getMem; rw [m6, m5, m4, m3, m2, m1, m0]; exact hsave 8 (by decide)
    · rw [gf .x23, g13 .x23 (by decide), g12 .x23 (by decide), g11 .x23 (by decide), g10 .x23 (by decide), g9 .x23 (by decide), v8]; unfold rdW MachineState.getMem; rw [m7, m6, m5, m4, m3, m2, m1, m0]; exact hsave 9 (by decide)
    · rw [gf .x24, g13 .x24 (by decide), g12 .x24 (by decide), g11 .x24 (by decide), g10 .x24 (by decide), v9]; unfold rdW MachineState.getMem; rw [m8, m7, m6, m5, m4, m3, m2, m1, m0]; exact hsave 10 (by decide)
    · rw [gf .x25, g13 .x25 (by decide), g12 .x25 (by decide), g11 .x25 (by decide), v10]; unfold rdW MachineState.getMem; rw [m9, m8, m7, m6, m5, m4, m3, m2, m1, m0]; exact hsave 11 (by decide)
    · rw [gf .x26, g13 .x26 (by decide), g12 .x26 (by decide), v11]; unfold rdW MachineState.getMem; rw [m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, m0]; exact hsave 12 (by decide)
    · rw [gf .x27, g13 .x27 (by decide), v12]; unfold rdW MachineState.getMem; rw [m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, m0]; exact hsave 13 (by decide)
  · rw [gf .x2, g13 .x2 (by decide), g12 .x2 (by decide), g11 .x2 (by decide), g10 .x2 (by decide), g9 .x2 (by decide), g8 .x2 (by decide), g7 .x2 (by decide), g6 .x2 (by decide), g5 .x2 (by decide), g4 .x2 (by decide), g3 .x2 (by decide), g2 .x2 (by decide), v1]; unfold rdW MachineState.getMem; rw [m0]; exact hsave 1 (by decide)

-- =====================================================================
-- Section 1: `dualBlockLiftFromZredCode` (611 instrs) — `Z' V = Z'_red`, `W_dual = P U V`
-- =====================================================================

/-- Configuration for `dualBlockLiftFromZredCode`. -/
structure BlockFromZredCfg where
  k     : Nat
  L_Z   : Nat
  L_v   : Nat
  L_z   : Nat
  L_acc : Nat
  deriving DecidableEq, Repr

namespace BlockFromZredCfg

abbrev L_m (c : BlockFromZredCfg) : Nat := max c.L_Z c.L_z
abbrev tbCfg (c : BlockFromZredCfg) : TriBacksubCfg := ⟨c.k, c.L_Z, c.L_v, c.L_z, c.L_acc⟩
def offVCol : Nat := 33
def offZCol (c : BlockFromZredCfg) : Nat := 33 + c.k * c.L_v
def offYCol (c : BlockFromZredCfg) : Nat := 33 + c.k * c.L_v + c.k * c.L_z
def offTbScr (c : BlockFromZredCfg) : Nat := 33 + c.k * c.L_v + 2 * (c.k * c.L_z)
def scratchWords (c : BlockFromZredCfg) : Nat := c.offTbScr + c.tbCfg.scratchWords

structure Valid (c : BlockFromZredCfg) : Prop where
  hk_pos      : 1 ≤ c.k
  hk_bound    : c.k ≤ 2 ^ 16
  hLZ_pos     : 1 ≤ c.L_Z
  hLv_pos     : 1 ≤ c.L_v
  hLz_pos     : 1 ≤ c.L_z
  hLv_le_acc  : c.L_v ≤ c.L_acc
  hLm_fit     : 2 * c.L_m ≤ c.L_acc
  hLacc_bound : c.L_acc < 2 ^ 20

theorem Valid.toTb {c : BlockFromZredCfg} (h : c.Valid) : c.tbCfg.Valid :=
  ⟨h.hk_pos, h.hk_bound, h.hLZ_pos, h.hLv_pos, h.hLz_pos, h.hLv_le_acc, h.hLm_fit, h.hLacc_bound⟩

end BlockFromZredCfg

/-- Memory pointers for `dualBlockLiftFromZredCode` (`desc[0..11]`). -/
structure BlockFromZredMem where
  desc_ptr    : Nat
  z_mat_ptr   : Nat
  z_red_ptr   : Nat
  u_ptr       : Nat
  v_out_ptr   : Nat
  w_dual_ptr  : Nat
  scratch_ptr : Nat
  deriving DecidableEq, Repr

namespace BlockFromZredMem

def zMatEntry (c : BlockFromZredCfg) (m : BlockFromZredMem) (i j : Nat) : Nat := m.z_mat_ptr + 8 * ((i * c.k + j) * c.L_Z)
def zRedEntry (c : BlockFromZredCfg) (m : BlockFromZredMem) (i j : Nat) : Nat := m.z_red_ptr + 8 * ((i * c.k + j) * c.L_v)
def vOutEntry (c : BlockFromZredCfg) (m : BlockFromZredMem) (i j : Nat) : Nat := m.v_out_ptr + 8 * ((i * c.k + j) * c.L_z)
def wDualEntry (c : BlockFromZredCfg) (m : BlockFromZredMem) (i j : Nat) : Nat := m.w_dual_ptr + 8 * ((i * c.k + j) * c.L_z)
def tbDescPtr (m : BlockFromZredMem) : Nat := m.scratch_ptr + 8 * 14
def liftSavePtr (m : BlockFromZredMem) : Nat := m.scratch_ptr + 8 * 24
def vColPtr (m : BlockFromZredMem) : Nat := m.scratch_ptr + 8 * 33
def zColPtr (c : BlockFromZredCfg) (m : BlockFromZredMem) : Nat := m.scratch_ptr + 8 * c.offZCol
def yColPtr (c : BlockFromZredCfg) (m : BlockFromZredMem) : Nat := m.scratch_ptr + 8 * c.offYCol
def tbScrPtr (c : BlockFromZredCfg) (m : BlockFromZredMem) : Nat := m.scratch_ptr + 8 * c.offTbScr
def tbMem (c : BlockFromZredCfg) (m : BlockFromZredMem) : TriBacksubMem :=
  ⟨m.tbDescPtr, m.z_mat_ptr, m.vColPtr, m.zColPtr c, m.tbScrPtr c⟩

def ModRange (c : BlockFromZredCfg) (m : BlockFromZredMem) (a : Nat) : Prop :=
  InRange a m.v_out_ptr (m.v_out_ptr + 8 * (c.k * c.k * c.L_z)) ∨
  InRange a m.w_dual_ptr (m.w_dual_ptr + 8 * (c.k * c.k * c.L_z)) ∨
  InRange a m.scratch_ptr (m.scratch_ptr + 8 * c.scratchWords)

def DescMatches (c : BlockFromZredCfg) (m : BlockFromZredMem) (s : State) : Prop :=
  rdW s (m.desc_ptr + 0)  = BitVec.ofNat 64 c.k ∧
  rdW s (m.desc_ptr + 8)  = BitVec.ofNat 64 c.L_Z ∧
  rdW s (m.desc_ptr + 16) = BitVec.ofNat 64 c.L_v ∧
  rdW s (m.desc_ptr + 24) = BitVec.ofNat 64 c.L_z ∧
  rdW s (m.desc_ptr + 32) = BitVec.ofNat 64 c.L_acc ∧
  rdW s (m.desc_ptr + 40) = BitVec.ofNat 64 c.L_m ∧
  rdW s (m.desc_ptr + 48) = BitVec.ofNat 64 m.z_mat_ptr ∧
  rdW s (m.desc_ptr + 56) = BitVec.ofNat 64 m.z_red_ptr ∧
  rdW s (m.desc_ptr + 64) = BitVec.ofNat 64 m.u_ptr ∧
  rdW s (m.desc_ptr + 72) = BitVec.ofNat 64 m.v_out_ptr ∧
  rdW s (m.desc_ptr + 80) = BitVec.ofNat 64 m.w_dual_ptr ∧
  rdW s (m.desc_ptr + 88) = BitVec.ofNat 64 m.scratch_ptr

structure Ok (regions : MemoryRegions) (image : Image) (c : BlockFromZredCfg) (m : BlockFromZredMem) : Prop where
  hdesc      : BufOk regions image m.desc_ptr 12 false
  hzmat      : BufOk regions image m.z_mat_ptr (c.k * c.k * c.L_Z) false
  hzred      : BufOk regions image m.z_red_ptr (c.k * c.k * c.L_v) false
  hu         : HalfBufOk regions image m.u_ptr (colUpperCount c.k) false
  hvout      : BufOk regions image m.v_out_ptr (c.k * c.k * c.L_z) true
  hwd        : BufOk regions image m.w_dual_ptr (c.k * c.k * c.L_z) true
  hscr       : BufOk regions image m.scratch_ptr c.scratchWords true
  hd_vw      : CompRoundMem.Disj m.v_out_ptr (8 * (c.k * c.k * c.L_z)) m.w_dual_ptr (8 * (c.k * c.k * c.L_z))
  hd_vs      : CompRoundMem.Disj m.v_out_ptr (8 * (c.k * c.k * c.L_z)) m.scratch_ptr (8 * c.scratchWords)
  hd_ws      : CompRoundMem.Disj m.w_dual_ptr (8 * (c.k * c.k * c.L_z)) m.scratch_ptr (8 * c.scratchWords)
  hd_v_des   : CompRoundMem.Disj m.v_out_ptr (8 * (c.k * c.k * c.L_z)) m.desc_ptr 96
  hd_v_zm    : CompRoundMem.Disj m.v_out_ptr (8 * (c.k * c.k * c.L_z)) m.z_mat_ptr (8 * (c.k * c.k * c.L_Z))
  hd_v_zr    : CompRoundMem.Disj m.v_out_ptr (8 * (c.k * c.k * c.L_z)) m.z_red_ptr (8 * (c.k * c.k * c.L_v))
  hd_v_u     : CompRoundMem.Disj m.v_out_ptr (8 * (c.k * c.k * c.L_z)) m.u_ptr (8 * halfWordsFor (colUpperCount c.k))
  hd_w_des   : CompRoundMem.Disj m.w_dual_ptr (8 * (c.k * c.k * c.L_z)) m.desc_ptr 96
  hd_w_zm    : CompRoundMem.Disj m.w_dual_ptr (8 * (c.k * c.k * c.L_z)) m.z_mat_ptr (8 * (c.k * c.k * c.L_Z))
  hd_w_zr    : CompRoundMem.Disj m.w_dual_ptr (8 * (c.k * c.k * c.L_z)) m.z_red_ptr (8 * (c.k * c.k * c.L_v))
  hd_w_u     : CompRoundMem.Disj m.w_dual_ptr (8 * (c.k * c.k * c.L_z)) m.u_ptr (8 * halfWordsFor (colUpperCount c.k))
  hd_s_des   : CompRoundMem.Disj m.scratch_ptr (8 * c.scratchWords) m.desc_ptr 96
  hd_s_zm    : CompRoundMem.Disj m.scratch_ptr (8 * c.scratchWords) m.z_mat_ptr (8 * (c.k * c.k * c.L_Z))
  hd_s_zr    : CompRoundMem.Disj m.scratch_ptr (8 * c.scratchWords) m.z_red_ptr (8 * (c.k * c.k * c.L_v))
  hd_s_u     : CompRoundMem.Disj m.scratch_ptr (8 * c.scratchWords) m.u_ptr (8 * halfWordsFor (colUpperCount c.k))

theorem Ok.toTbOk {regions image c m} (h : Ok regions image c m) :
    (m.tbMem c).Ok regions image c.tbCfg := by
  have h1 : 14 + 10 ≤ c.scratchWords := by unfold BlockFromZredCfg.scratchWords BlockFromZredCfg.offTbScr; omega
  have h2 : 33 + c.k * c.L_v ≤ c.scratchWords := by unfold BlockFromZredCfg.scratchWords BlockFromZredCfg.offTbScr; omega
  have h3 : c.offZCol + c.k * c.L_z ≤ c.scratchWords := by unfold BlockFromZredCfg.scratchWords BlockFromZredCfg.offTbScr BlockFromZredCfg.offZCol; omega
  have h4 : c.offTbScr + c.tbCfg.scratchWords ≤ c.scratchWords := by unfold BlockFromZredCfg.scratchWords; exact le_rfl
  refine ⟨(h.hscr.sub h1).toRead, h.hzmat, (h.hscr.sub h2).toRead, h.hscr.sub h3, h.hscr.sub h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases h.hd_s_zm with hd | hd <;> [left; right] <;> dsimp only [tbMem, zColPtr, BlockFromZredCfg.offZCol, BlockFromZredCfg.scratchWords, BlockFromZredCfg.offTbScr] at * <;> omega
  · right; dsimp only [tbMem, vColPtr, zColPtr, BlockFromZredCfg.offZCol]; omega
  · right; dsimp only [tbMem, tbDescPtr, zColPtr, BlockFromZredCfg.offZCol]; omega
  · left; dsimp only [tbMem, zColPtr, tbScrPtr, BlockFromZredCfg.offZCol, BlockFromZredCfg.offTbScr]; omega
  · rcases h.hd_s_zm with hd | hd <;> [left; right] <;> dsimp only [tbMem, tbScrPtr, BlockFromZredCfg.scratchWords, BlockFromZredCfg.offTbScr] at * <;> omega
  · right; dsimp only [tbMem, vColPtr, tbScrPtr, BlockFromZredCfg.offTbScr]; omega
  · right; dsimp only [tbMem, tbDescPtr, tbScrPtr, BlockFromZredCfg.offTbScr]; omega

end BlockFromZredMem

def fzOffCopy : Nat := 111
def fzOffTb   : Nat := 121
def fzOffLift : Nat := 497

def fzPro1Code : List Instruction :=
  [ .base (.LD .x5 .x10 (88 : BitVec 12)) ] ++ blSave14Code ++
  [ .base (.ADDI .x8 .x10 (0 : BitVec 12)), .base (.ADDI .x9 .x5 (0 : BitVec 12)) ]

def fzPro2aCode : List Instruction :=
  [ .base (.LD .x18 .x8 (0  : BitVec 12)), .base (.SD .x9 .x18 (112 : BitVec 12))
  , .base (.LD .x5  .x8 (8  : BitVec 12)), .base (.SD .x9 .x5  (120 : BitVec 12))
  , .base (.LD .x19 .x8 (16 : BitVec 12)), .base (.SD .x9 .x19 (128 : BitVec 12))
  , .base (.LD .x20 .x8 (24 : BitVec 12)), .base (.SD .x9 .x20 (136 : BitVec 12))
  , .base (.LD .x5  .x8 (32 : BitVec 12)), .base (.SD .x9 .x5  (144 : BitVec 12))
  , .base (.LD .x5  .x8 (40 : BitVec 12)), .base (.SD .x9 .x5  (152 : BitVec 12))
  , .base (.LD .x5  .x8 (48 : BitVec 12)), .base (.SD .x9 .x5  (160 : BitVec 12)) ]

def fzPro2bCode : List Instruction :=
  [ .base (.MUL  .x23 .x18 .x19),             .base (.SLLI .x23 .x23 (3#6))
  , .base (.MUL  .x24 .x18 .x20),             .base (.SLLI .x24 .x24 (3#6))
  , .base (.ADDI .x25 .x9  (264 : BitVec 12)), .base (.SD .x9 .x25 (168 : BitVec 12))
  , .base (.ADD  .x26 .x25 .x23),             .base (.SD .x9 .x26 (176 : BitVec 12))
  , .base (.ADD  .x27 .x26 .x24),             .base (.ADD .x5 .x27 .x24)
  , .base (.SD   .x9  .x5  (184 : BitVec 12)), .base (.ADDI .x21 .x0 (0 : BitVec 12)) ]

def fzExtractCode : List Instruction :=
  [ .base (.BGEU .x21 .x18 (relBranchOff 43 96))   -- 43 (0):  if j >= k goto epi (96)
  , .base (.ADDI .x22 .x0  (0  : BitVec 12))       -- 44 (1):  i = 0
  , .base (.BGEU .x22 .x18 (relBranchOff 45 59))   -- 45 (2):  if i >= k goto calls (59)
  , .base (.MUL  .x5  .x22 .x19)                   -- 46 (3):  i * L_v
  , .base (.SLLI .x5  .x5  (3#6))                  -- 47 (4):  8 * i * L_v
  , .base (.ADD  .x10 .x25 .x5)                    -- 48 (5):  v_col[i]
  , .base (.MUL  .x5  .x22 .x23)                   -- 49 (6):  i * 8*k*L_v
  , .base (.MUL  .x6  .x21 .x19)                   -- 50 (7):  j * L_v
  , .base (.SLLI .x6  .x6  (3#6))                  -- 51 (8):  8 * j * L_v
  , .base (.ADD  .x5  .x5  .x6)                    -- 52 (9):  8*(i*k+j)*L_v
  , .base (.LD   .x6  .x8  (56 : BitVec 12))       -- 53 (10): z_red_ptr
  , .base (.ADD  .x11 .x6  .x5)                    -- 54 (11): Z'_red[i, j]
  , .base (.ADDI .x12 .x19 (0  : BitVec 12))       -- 55 (12): L_v
  , .base (.JAL  .x1  (relJalOff 56 fzOffCopy))    -- 56 (13): biCopy
  , .base (.ADDI .x22 .x22 (1  : BitVec 12))       -- 57 (14): i++
  , .base (.JAL  .x0  (relJalOff 58 45)) ]         -- 58 (15): goto 45

def fzCallsCode : List Instruction :=
  [ .base (.ADDI .x10 .x9  (112 : BitVec 12))      -- 59 (0): tb_desc
  , .base (.JAL  .x1  (relJalOff 60 fzOffTb))      -- 60 (1): triBacksub
  , .base (.ADDI .x10 .x27 (0   : BitVec 12))      -- 61 (2): y_col
  , .base (.LD   .x11 .x8  (64  : BitVec 12))      -- 62 (3): u_ptr
  , .base (.ADDI .x12 .x26 (0   : BitVec 12))      -- 63 (4): z_col
  , .base (.ADDI .x13 .x18 (0   : BitVec 12))      -- 64 (5): k
  , .base (.ADDI .x14 .x20 (0   : BitVec 12))      -- 65 (6): L_z
  , .base (.ADDI .x15 .x9  (192 : BitVec 12))      -- 66 (7): lift_regSave
  , .base (.JAL  .x1  (relJalOff 67 fzOffLift)) ]  -- 67 (8): dualLiftModeB

def fzScatter1Code : List Instruction :=
  [ .base (.ADDI .x22 .x0  (0  : BitVec 12))       -- 68 (0):  i = 0
  , .base (.BGEU .x22 .x18 (relBranchOff 69 94))   -- 69 (1):  if i >= k goto 94
  , .base (.MUL  .x5  .x22 .x24)                   -- 70 (2):  i * 8*k*L_z
  , .base (.MUL  .x6  .x21 .x20)                   -- 71 (3):  j * L_z
  , .base (.SLLI .x6  .x6  (3#6))                  -- 72 (4):  8 * j * L_z
  , .base (.ADD  .x5  .x5  .x6)                    -- 73 (5):  8*(i*k+j)*L_z
  , .base (.LD   .x6  .x8  (72 : BitVec 12))       -- 74 (6):  v_out_ptr
  , .base (.ADD  .x10 .x6  .x5)                    -- 75 (7):  V[i, j]
  , .base (.MUL  .x6  .x22 .x20)                   -- 76 (8):  i * L_z
  , .base (.SLLI .x6  .x6  (3#6))                  -- 77 (9):  8 * i * L_z
  , .base (.ADD  .x11 .x26 .x6)                    -- 78 (10): z_col[i]
  , .base (.ADDI .x12 .x20 (0  : BitVec 12))       -- 79 (11): L_z
  , .base (.JAL  .x1  (relJalOff 80 fzOffCopy)) ]  -- 80 (12): biCopy

def fzScatter2Code : List Instruction :=
  [ .base (.MUL  .x5  .x22 .x24)                   -- 81 (13): i * 8*k*L_z
  , .base (.MUL  .x6  .x21 .x20)                   -- 82 (14): j * L_z
  , .base (.SLLI .x6  .x6  (3#6))                  -- 83 (15): 8 * j * L_z
  , .base (.ADD  .x5  .x5  .x6)                    -- 84 (16): 8*(i*k+j)*L_z
  , .base (.LD   .x6  .x8  (80 : BitVec 12))       -- 85 (17): w_dual_ptr
  , .base (.ADD  .x10 .x6  .x5)                    -- 86 (18): W_dual[i, j]
  , .base (.MUL  .x6  .x22 .x20)                   -- 87 (19): i * L_z
  , .base (.SLLI .x6  .x6  (3#6))                  -- 88 (20): 8 * i * L_z
  , .base (.ADD  .x11 .x27 .x6)                    -- 89 (21): y_col[i]
  , .base (.ADDI .x12 .x20 (0  : BitVec 12))       -- 90 (22): L_z
  , .base (.JAL  .x1  (relJalOff 91 fzOffCopy))    -- 91 (23): biCopy
  , .base (.ADDI .x22 .x22 (1  : BitVec 12))       -- 92 (24): i++
  , .base (.JAL  .x0  (relJalOff 93 69))           -- 93 (25): goto 69
  , .base (.ADDI .x21 .x21 (1  : BitVec 12))       -- 94 (26): j++
  , .base (.JAL  .x0  (relJalOff 95 43)) ]         -- 95 (27): goto 43

def fzScatterCode : List Instruction := fzScatter1Code ++ fzScatter2Code

def fzMainCode : List Instruction :=
  fzPro1Code ++ fzPro2aCode ++ fzPro2bCode ++ fzExtractCode ++ fzCallsCode ++ fzScatterCode ++ blEpilogue14Code

/-- Full relocatable `dualBlockLiftFromZredCode` (611 instrs): recovers `V` via `triBacksubCode`
and `W_dual = P * U * V` via `dualLiftModeBCode`, preserving `IsFullCalleeSaved` (`sp + ra, s0..s11`). -/
def dualBlockLiftFromZredCode : List Instruction :=
  fzMainCode ++ biCopyCode ++ triBacksubCode ++ dualLiftModeBCode

theorem fzMainCode_length : fzMainCode.length = 111 := rfl
theorem dualBlockLiftFromZredCode_length : dualBlockLiftFromZredCode.length = 611 := by
  unfold dualBlockLiftFromZredCode
  simp only [List.length_append, fzMainCode_length, show biCopyCode.length = 10 from rfl,
    triBacksubCode_length, show dualLiftModeBCode.length = 114 from rfl]
theorem dualBlockLiftFromZredCode_encodable : dualBlockLiftFromZredCode.all isEncodable = true := by
  have hmain : fzMainCode.all isEncodable = true := by
    unfold fzMainCode fzPro1Code fzScatterCode
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨by decide, blSave14Code_encodable⟩, by decide⟩, by decide⟩, by decide⟩,
      by decide⟩, by decide⟩, ⟨by decide, by decide⟩⟩, blEpilogue14Code_encodable⟩
  unfold dualBlockLiftFromZredCode
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨hmain, biCopyCode_encodable⟩, triBacksubCode_encodable⟩, dualLiftModeBCode_encodable⟩

def fzColCyc (c : BlockFromZredCfg) : Nat :=
  20 + c.k * (57 + 8 * c.L_v + 16 * c.L_z) + triBacksubTotalCyc c.tbCfg +
    (30 + c.k * (23 + 8 * c.L_z) + colUpperCount c.k * (25 + 19 * c.L_z))

def fzTotalCyc (c : BlockFromZredCfg) : Nat := 62 + c.k * fzColCyc c

private structure FZCtx (regions : MemoryRegions) (image : Image) (base : Nat)
    (c : BlockFromZredCfg) (m : BlockFromZredMem) (s0 : State) : Prop where
  hslice : SliceAt image base dualBlockLiftFromZredCode
  hc     : c.Valid
  hm     : m.Ok regions image c
  hdesc  : m.DescMatches c s0
  hbase  : 0x1000 + 4 * (base + 611) < 2 ^ 64

private theorem FZCtx.sl_main {regions image base c m s0} (ctx : FZCtx regions image base c m s0) :
    SliceAt image base fzMainCode := ctx.hslice.left.left.left
private theorem FZCtx.sl_copy {regions image base c m s0} (ctx : FZCtx regions image base c m s0) :
    SliceAt image (base + fzOffCopy) biCopyCode :=
  blSliceShift ctx.hslice.left.left.right (by rw [fzMainCode_length]; rfl)
private theorem FZCtx.sl_tb {regions image base c m s0} (ctx : FZCtx regions image base c m s0) :
    SliceAt image (base + fzOffTb) triBacksubCode :=
  blSliceShift ctx.hslice.left.right (by rw [List.length_append, fzMainCode_length]; rfl)
private theorem FZCtx.sl_lift {regions image base c m s0} (ctx : FZCtx regions image base c m s0) :
    SliceAt image (base + fzOffLift) dualLiftModeBCode :=
  blSliceShift ctx.hslice.right (by rw [List.length_append, List.length_append, fzMainCode_length, triBacksubCode_length]; rfl)
private theorem FZCtx.sl_pro1 {regions image base c m s0} (ctx : FZCtx regions image base c m s0) :
    SliceAt image (base + 0) fzPro1Code := blSliceShift ctx.sl_main.left.left.left.left.left.left (Nat.add_zero base).symm
private theorem FZCtx.sl_pro2a {regions image base c m s0} (ctx : FZCtx regions image base c m s0) :
    SliceAt image (base + 17) fzPro2aCode := blSliceShift ctx.sl_main.left.left.left.left.left.right rfl
private theorem FZCtx.sl_pro2b {regions image base c m s0} (ctx : FZCtx regions image base c m s0) :
    SliceAt image (base + 31) fzPro2bCode := blSliceShift ctx.sl_main.left.left.left.left.right rfl
private theorem FZCtx.sl_ext {regions image base c m s0} (ctx : FZCtx regions image base c m s0) :
    SliceAt image (base + 43) fzExtractCode := blSliceShift ctx.sl_main.left.left.left.right rfl
private theorem FZCtx.sl_calls {regions image base c m s0} (ctx : FZCtx regions image base c m s0) :
    SliceAt image (base + 59) fzCallsCode := blSliceShift ctx.sl_main.left.left.right rfl
private theorem FZCtx.sl_scat {regions image base c m s0} (ctx : FZCtx regions image base c m s0) :
    SliceAt image (base + 68) fzScatterCode := blSliceShift ctx.sl_main.left.right rfl
private theorem FZCtx.sl_epi {regions image base c m s0} (ctx : FZCtx regions image base c m s0) :
    SliceAt image (base + 96) blEpilogue14Code := blSliceShift ctx.sl_main.right rfl

private structure FZInv (c : BlockFromZredCfg) (m : BlockFromZredMem) (s0 st : State) : Prop where
  hs0   : st.getReg .x8  = BitVec.ofNat 64 m.desc_ptr
  hs1   : st.getReg .x9  = BitVec.ofNat 64 m.scratch_ptr
  hs2   : st.getReg .x18 = BitVec.ofNat 64 c.k
  hs3   : st.getReg .x19 = BitVec.ofNat 64 c.L_v
  hs4   : st.getReg .x20 = BitVec.ofNat 64 c.L_z
  hs7   : st.getReg .x23 = BitVec.ofNat 64 (8 * (c.k * c.L_v))
  hs8   : st.getReg .x24 = BitVec.ofNat 64 (8 * (c.k * c.L_z))
  hs9   : st.getReg .x25 = BitVec.ofNat 64 m.vColPtr
  hs10  : st.getReg .x26 = BitVec.ofNat 64 (m.zColPtr c)
  hs11  : st.getReg .x27 = BitVec.ofNat 64 (m.yColPtr c)
  hsave : ∀ j < 14, rdW st (m.scratch_ptr + 8 * j) = s0.getReg (blSaveReg14 j)
  htbd  : (m.tbMem c).DescMatches c.tbCfg st
  hmod  : MemExcept s0 st (m.ModRange c)

private theorem FZInv.desc_rdW {regions image base c m s0 st} (inv : FZInv c m s0 st)
    (ctx : FZCtx regions image base c m s0) {idx : Nat} (hidx : idx < 12) :
    rdW st (m.desc_ptr + 8 * idx) = rdW s0 (m.desc_ptr + 8 * idx) :=
  inv.hmod.rdW_eq (by have := ctx.hm.hdesc.lt_pow64; omega) (by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases ctx.hm.hd_v_des with h | h <;> omega
    · rcases ctx.hm.hd_w_des with h | h <;> omega
    · rcases ctx.hm.hd_s_des with h | h <;> omega)

private theorem FZInv.preserve {regions image base c m s0 st st'} (inv : FZInv c m s0 st)
    (ctx : FZCtx regions image base c m s0)
    {P : Nat → Prop} (hmem : MemExcept st st' P) (hsub : ∀ a, P a → m.ModRange c a)
    (hnohdr : ∀ j < 24, ¬P (m.scratch_ptr + 8 * j))
    (hcs : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x21 → r ≠ .x22 → st'.getReg r = st.getReg r) :
    FZInv c m s0 st' := by
  have hsw : 24 ≤ c.scratchWords := by unfold BlockFromZredCfg.scratchWords BlockFromZredCfg.offTbScr; omega
  have hlt : ∀ j < 24, m.scratch_ptr + 8 * j < 2 ^ 64 := fun j hj => by have := ctx.hm.hscr.lt_pow64; omega
  have hhdr : ∀ j < 24, rdW st' (m.scratch_ptr + 8 * j) = rdW st (m.scratch_ptr + 8 * j) :=
    fun j hj => hmem.rdW_eq (hlt j hj) (hnohdr j hj)
  have htbd' : (m.tbMem c).DescMatches c.tbCfg st' := by
    obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := inv.htbd
    exact ⟨(hhdr 14 (by decide)).trans d0, (hhdr 15 (by decide)).trans d1, (hhdr 16 (by decide)).trans d2,
      (hhdr 17 (by decide)).trans d3, (hhdr 18 (by decide)).trans d4, (hhdr 19 (by decide)).trans d5,
      (hhdr 20 (by decide)).trans d6, (hhdr 21 (by decide)).trans d7, (hhdr 22 (by decide)).trans d8,
      (hhdr 23 (by decide)).trans d9⟩
  exact ⟨(hcs .x8 (by decide) (by decide) (by decide) (by decide)).trans inv.hs0,
    (hcs .x9 (by decide) (by decide) (by decide) (by decide)).trans inv.hs1,
    (hcs .x18 (by decide) (by decide) (by decide) (by decide)).trans inv.hs2,
    (hcs .x19 (by decide) (by decide) (by decide) (by decide)).trans inv.hs3,
    (hcs .x20 (by decide) (by decide) (by decide) (by decide)).trans inv.hs4,
    (hcs .x23 (by decide) (by decide) (by decide) (by decide)).trans inv.hs7,
    (hcs .x24 (by decide) (by decide) (by decide) (by decide)).trans inv.hs8,
    (hcs .x25 (by decide) (by decide) (by decide) (by decide)).trans inv.hs9,
    (hcs .x26 (by decide) (by decide) (by decide) (by decide)).trans inv.hs10,
    (hcs .x27 (by decide) (by decide) (by decide) (by decide)).trans inv.hs11,
    fun j hj => (hhdr j (by omega)).trans (inv.hsave j hj), htbd', inv.hmod.trans (hmem.mono hsub)⟩

private theorem fz_prologue_p1 {regions image base c m s0} (ctx : FZCtx regions image base c m s0)
    (hpc : s0.pc = pcAt base) (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr) :
    ∃ p1 : State, GuardedRuns regions image s0 p1 17 17 ∧ p1.pc = pcAt (base + 17) ∧
      p1.getReg .x8 = BitVec.ofNat 64 m.desc_ptr ∧ p1.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr ∧
      MemOnlyIn s0 p1 m.scratch_ptr (m.scratch_ptr + 112) ∧
      (∀ j < 14, rdW p1 (m.scratch_ptr + 8 * j) = s0.getReg (blSaveReg14 j)) := by
  have hsw : 14 ≤ c.scratchWords := by unfold BlockFromZredCfg.scratchWords BlockFromZredCfg.offTbScr; omega
  have hslSave : SliceAt image (base + 1) blSave14Code := blSliceShift ctx.sl_pro1.left.right rfl
  obtain ⟨a0, r0, pa0, ma0, x5_0, g0⟩ := step_ld_off (i := 11) (fetch_sub ctx.sl_pro1 (k := 0) (by decide) rfl (by omega) hpc) hpc ctx.hm.hdesc (by decide) hx10 (by decide) (by decide)
  have hx5s : a0.getReg .x5 = BitVec.ofNat 64 m.scratch_ptr := x5_0.trans ctx.hdesc.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨a1, r1, pa1, hm1, hsv1, g1⟩ := blSave14_spec hslSave ctx.hm.hscr hsw pa0 hx5s
  obtain ⟨a2, r2, pa2, ma2, x8_2, g2⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_pro1 (k := 15) (by decide) rfl (by omega) pa1) pa1 (by decide)
  obtain ⟨a3, r3, pa3, ma3, x9_3, g3⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_pro1 (k := 16) (by decide) rfl (by omega) pa2) pa2 (by decide)
  have hm31 : a3.mem = a1.mem := ma3.trans ma2
  refine ⟨a3, ((r0.thenDo r1).thenDo r2).thenDo r3, by rw [pa3],
    (g3 .x8 (by decide)).trans (x8_2.trans ((g1 .x10).trans ((g0 .x10 (by decide)).trans hx10))),
    x9_3.trans ((g2 .x5 (by decide)).trans ((g1 .x5).trans hx5s)),
    ((MemOnlyIn.of_mem_eq ma0 _ _).trans hm1).trans (MemOnlyIn.of_mem_eq hm31 _ _),
    fun j hj => by
      rw [show rdW a3 _ = rdW a1 _ by unfold rdW MachineState.getMem; rw [hm31], hsv1 j hj]
      have hne : blSaveReg14 j ≠ .x5 := by
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact g0 _ hne⟩

private theorem fz_prologue_p2 {regions image base c m s0 p1} (ctx : FZCtx regions image base c m s0)
    (hpc : p1.pc = pcAt (base + 17))
    (hx8 : p1.getReg .x8 = BitVec.ofNat 64 m.desc_ptr) (hx9 : p1.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr)
    (hmem1 : MemOnlyIn s0 p1 m.scratch_ptr (m.scratch_ptr + 112))
    (hsave1 : ∀ j < 14, rdW p1 (m.scratch_ptr + 8 * j) = s0.getReg (blSaveReg14 j)) :
    ∃ p2 : State, GuardedRuns regions image p1 p2 26 28 ∧ p2.pc = pcAt (base + 43) ∧
      FZInv c m s0 p2 ∧ p2.getReg .x21 = BitVec.ofNat 64 0 := by
  have hsw : 33 ≤ c.scratchWords := by unfold BlockFromZredCfg.scratchWords BlockFromZredCfg.offTbScr; omega
  have hlt := ctx.hm.hscr.lt_pow64
  have hd_eq : ∀ idx < 12, rdW p1 (m.desc_ptr + 8 * idx) = rdW s0 (m.desc_ptr + 8 * idx) := fun idx hi =>
    hmem1 (m.desc_ptr + 8 * idx) (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega)
  have hkv : c.k * c.L_v < 2 ^ 61 := by have := ctx.hc.hk_bound; have := ctx.hc.hLv_le_acc; have := ctx.hc.hLacc_bound; nlinarith
  have hkz : c.k * c.L_z < 2 ^ 61 := by have := ctx.hc.hk_bound; have := ctx.hc.hLm_fit; have := ctx.hc.hLacc_bound; have : c.L_z ≤ c.L_m := le_max_right _ _; nlinarith
  obtain ⟨b0, r0, q0, mb0, v0, g0⟩ := step_ld_off (i := 0) (fetch_sub ctx.sl_pro2a (k := 0) (by decide) rfl (by omega) hpc) hpc ctx.hm.hdesc (by decide) hx8 (by decide) (by decide)
  obtain ⟨b1, r1, q1, e1, n1, g1⟩ := step_sd_off (i := 14) (fetch_sub ctx.sl_pro2a (k := 1) (by decide) rfl (by omega) q0) q0 ctx.hm.hscr (by omega) ((g0 .x9 (by decide)).trans hx9) (by decide)
  obtain ⟨b2, r2, q2, mb2, v2, g2⟩ := step_ld_off (i := 1) (fetch_sub ctx.sl_pro2a (k := 2) (by decide) rfl (by omega) q1) q1 ctx.hm.hdesc (by decide) ((g1 .x8).trans ((g0 .x8 (by decide)).trans hx8)) (by decide) (by decide)
  obtain ⟨b3, r3, q3, e3, n3, g3⟩ := step_sd_off (i := 15) (fetch_sub ctx.sl_pro2a (k := 3) (by decide) rfl (by omega) q2) q2 ctx.hm.hscr (by omega) ((g2 .x9 (by decide)).trans ((g1 .x9).trans ((g0 .x9 (by decide)).trans hx9))) (by decide)
  obtain ⟨b4, r4, q4, mb4, v4, g4⟩ := step_ld_off (i := 2) (fetch_sub ctx.sl_pro2a (k := 4) (by decide) rfl (by omega) q3) q3 ctx.hm.hdesc (by decide) ((g3 .x8).trans ((g2 .x8 (by decide)).trans ((g1 .x8).trans ((g0 .x8 (by decide)).trans hx8)))) (by decide) (by decide)
  obtain ⟨b5, r5, q5, e5, n5, g5⟩ := step_sd_off (i := 16) (fetch_sub ctx.sl_pro2a (k := 5) (by decide) rfl (by omega) q4) q4 ctx.hm.hscr (by omega) ((g4 .x9 (by decide)).trans ((g3 .x9).trans ((g2 .x9 (by decide)).trans ((g1 .x9).trans ((g0 .x9 (by decide)).trans hx9))))) (by decide)
  obtain ⟨b6, r6, q6, mb6, v6, g6⟩ := step_ld_off (i := 3) (fetch_sub ctx.sl_pro2a (k := 6) (by decide) rfl (by omega) q5) q5 ctx.hm.hdesc (by decide) ((g5 .x8).trans ((g4 .x8 (by decide)).trans ((g3 .x8).trans ((g2 .x8 (by decide)).trans ((g1 .x8).trans ((g0 .x8 (by decide)).trans hx8)))))) (by decide) (by decide)
  obtain ⟨b7, r7, q7, e7, n7, g7⟩ := step_sd_off (i := 17) (fetch_sub ctx.sl_pro2a (k := 7) (by decide) rfl (by omega) q6) q6 ctx.hm.hscr (by omega) ((g6 .x9 (by decide)).trans ((g5 .x9).trans ((g4 .x9 (by decide)).trans ((g3 .x9).trans ((g2 .x9 (by decide)).trans ((g1 .x9).trans ((g0 .x9 (by decide)).trans hx9))))))) (by decide)
  obtain ⟨b8, r8, q8, mb8, v8, g8⟩ := step_ld_off (i := 4) (fetch_sub ctx.sl_pro2a (k := 8) (by decide) rfl (by omega) q7) q7 ctx.hm.hdesc (by decide) ((g7 .x8).trans ((g6 .x8 (by decide)).trans ((g5 .x8).trans ((g4 .x8 (by decide)).trans ((g3 .x8).trans ((g2 .x8 (by decide)).trans ((g1 .x8).trans ((g0 .x8 (by decide)).trans hx8)))))))) (by decide) (by decide)
  obtain ⟨b9, r9, q9, e9, n9, g9⟩ := step_sd_off (i := 18) (fetch_sub ctx.sl_pro2a (k := 9) (by decide) rfl (by omega) q8) q8 ctx.hm.hscr (by omega) ((g8 .x9 (by decide)).trans ((g7 .x9).trans ((g6 .x9 (by decide)).trans ((g5 .x9).trans ((g4 .x9 (by decide)).trans ((g3 .x9).trans ((g2 .x9 (by decide)).trans ((g1 .x9).trans ((g0 .x9 (by decide)).trans hx9))))))))) (by decide)
  obtain ⟨b10, r10, q10, mb10, v10, g10⟩ := step_ld_off (i := 5) (fetch_sub ctx.sl_pro2a (k := 10) (by decide) rfl (by omega) q9) q9 ctx.hm.hdesc (by decide) ((g9 .x8).trans ((g8 .x8 (by decide)).trans ((g7 .x8).trans ((g6 .x8 (by decide)).trans ((g5 .x8).trans ((g4 .x8 (by decide)).trans ((g3 .x8).trans ((g2 .x8 (by decide)).trans ((g1 .x8).trans ((g0 .x8 (by decide)).trans hx8)))))))))) (by decide) (by decide)
  obtain ⟨b11, r11, q11, e11, n11, g11⟩ := step_sd_off (i := 19) (fetch_sub ctx.sl_pro2a (k := 11) (by decide) rfl (by omega) q10) q10 ctx.hm.hscr (by omega) ((g10 .x9 (by decide)).trans ((g9 .x9).trans ((g8 .x9 (by decide)).trans ((g7 .x9).trans ((g6 .x9 (by decide)).trans ((g5 .x9).trans ((g4 .x9 (by decide)).trans ((g3 .x9).trans ((g2 .x9 (by decide)).trans ((g1 .x9).trans ((g0 .x9 (by decide)).trans hx9))))))))))) (by decide)
  obtain ⟨b12, r12, q12, mb12, v12, g12⟩ := step_ld_off (i := 6) (fetch_sub ctx.sl_pro2a (k := 12) (by decide) rfl (by omega) q11) q11 ctx.hm.hdesc (by decide) ((g11 .x8).trans ((g10 .x8 (by decide)).trans ((g9 .x8).trans ((g8 .x8 (by decide)).trans ((g7 .x8).trans ((g6 .x8 (by decide)).trans ((g5 .x8).trans ((g4 .x8 (by decide)).trans ((g3 .x8).trans ((g2 .x8 (by decide)).trans ((g1 .x8).trans ((g0 .x8 (by decide)).trans hx8)))))))))))) (by decide) (by decide)
  obtain ⟨b13, r13, q13, e13, n13, g13⟩ := step_sd_off (i := 20) (fetch_sub ctx.sl_pro2a (k := 13) (by decide) rfl (by omega) q12) q12 ctx.hm.hscr (by omega) ((g12 .x9 (by decide)).trans ((g11 .x9).trans ((g10 .x9 (by decide)).trans ((g9 .x9).trans ((g8 .x9 (by decide)).trans ((g7 .x9).trans ((g6 .x9 (by decide)).trans ((g5 .x9).trans ((g4 .x9 (by decide)).trans ((g3 .x9).trans ((g2 .x9 (by decide)).trans ((g1 .x9).trans ((g0 .x9 (by decide)).trans hx9))))))))))))) (by decide)
  have hm_a : MemOnlyIn p1 b13 (m.scratch_ptr + 112) (m.scratch_ptr + 168) := fun a ha hd => by
    rw [n13 a ha (by omega), show rdW b12 a = rdW b11 a by unfold rdW MachineState.getMem; rw [mb12], n11 a ha (by omega),
        show rdW b10 a = rdW b9 a by unfold rdW MachineState.getMem; rw [mb10], n9 a ha (by omega),
        show rdW b8 a = rdW b7 a by unfold rdW MachineState.getMem; rw [mb8], n7 a ha (by omega),
        show rdW b6 a = rdW b5 a by unfold rdW MachineState.getMem; rw [mb6], n5 a ha (by omega),
        show rdW b4 a = rdW b3 a by unfold rdW MachineState.getMem; rw [mb4], n3 a ha (by omega),
        show rdW b2 a = rdW b1 a by unfold rdW MachineState.getMem; rw [mb2], n1 a ha (by omega)]
    unfold rdW MachineState.getMem; rw [mb0]
  have hb13_8 : b13.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (g13 .x8).trans ((g12 .x8 (by decide)).trans ((g11 .x8).trans ((g10 .x8 (by decide)).trans ((g9 .x8).trans ((g8 .x8 (by decide)).trans ((g7 .x8).trans ((g6 .x8 (by decide)).trans ((g5 .x8).trans ((g4 .x8 (by decide)).trans ((g3 .x8).trans ((g2 .x8 (by decide)).trans ((g1 .x8).trans ((g0 .x8 (by decide)).trans hx8)))))))))))))
  have hb13_9 : b13.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr := (g13 .x9).trans ((g12 .x9 (by decide)).trans ((g11 .x9).trans ((g10 .x9 (by decide)).trans ((g9 .x9).trans ((g8 .x9 (by decide)).trans ((g7 .x9).trans ((g6 .x9 (by decide)).trans ((g5 .x9).trans ((g4 .x9 (by decide)).trans ((g3 .x9).trans ((g2 .x9 (by decide)).trans ((g1 .x9).trans ((g0 .x9 (by decide)).trans hx9)))))))))))))
  have hb13_18 : b13.getReg .x18 = BitVec.ofNat 64 c.k := (g13 .x18).trans ((g12 .x18 (by decide)).trans ((g11 .x18).trans ((g10 .x18 (by decide)).trans ((g9 .x18).trans ((g8 .x18 (by decide)).trans ((g7 .x18).trans ((g6 .x18 (by decide)).trans ((g5 .x18).trans ((g4 .x18 (by decide)).trans ((g3 .x18).trans ((g2 .x18 (by decide)).trans ((g1 .x18).trans (v0.trans ((hd_eq 0 (by decide)).trans ctx.hdesc.1))))))))))))))
  have hb13_19 : b13.getReg .x19 = BitVec.ofNat 64 c.L_v := by
    rw [g13 .x19, g12 .x19 (by decide), g11 .x19, g10 .x19 (by decide), g9 .x19, g8 .x19 (by decide), g7 .x19, g6 .x19 (by decide), g5 .x19, v4, n3 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega), show rdW b2 _ = rdW b1 _ by unfold rdW MachineState.getMem; rw [mb2], n1 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega), show rdW b0 _ = rdW p1 _ by unfold rdW MachineState.getMem; rw [mb0], hd_eq 2 (by decide)]; exact ctx.hdesc.2.2.1
  have hb13_20 : b13.getReg .x20 = BitVec.ofNat 64 c.L_z := by
    rw [g13 .x20, g12 .x20 (by decide), g11 .x20, g10 .x20 (by decide), g9 .x20, g8 .x20 (by decide), g7 .x20, v6, n5 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega), show rdW b4 _ = rdW b3 _ by unfold rdW MachineState.getMem; rw [mb4], n3 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega), show rdW b2 _ = rdW b1 _ by unfold rdW MachineState.getMem; rw [mb2], n1 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega), show rdW b0 _ = rdW p1 _ by unfold rdW MachineState.getMem; rw [mb0], hd_eq 3 (by decide)]; exact ctx.hdesc.2.2.2.1
  obtain ⟨c0, t0, s_0, mc0, u0, f0⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_pro2b (k := 0) (by decide) rfl (by omega) q13) q13 (by decide)
  obtain ⟨c1, t1, s_1, mc1, u1, f1⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_pro2b (k := 1) (by decide) rfl (by omega) s_0) s_0 (by decide)
  obtain ⟨c2, t2, s_2, mc2, u2, f2⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_pro2b (k := 2) (by decide) rfl (by omega) s_1) s_1 (by decide)
  obtain ⟨c3, t3, s_3, mc3, u3, f3⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_pro2b (k := 3) (by decide) rfl (by omega) s_2) s_2 (by decide)
  obtain ⟨c4, t4, s_4, mc4, u4, f4⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_pro2b (k := 4) (by decide) rfl (by omega) s_3) s_3 (by decide) ((f3 .x9 (by decide)).trans ((f2 .x9 (by decide)).trans ((f1 .x9 (by decide)).trans ((f0 .x9 (by decide)).trans hb13_9)))) (by decide)
  obtain ⟨c5, t5, s_5, ew5, nw5, f5⟩ := step_sd_off (i := 21) (fetch_sub ctx.sl_pro2b (k := 5) (by decide) rfl (by omega) s_4) s_4 ctx.hm.hscr (by omega) ((f4 .x9 (by decide)).trans ((f3 .x9 (by decide)).trans ((f2 .x9 (by decide)).trans ((f1 .x9 (by decide)).trans ((f0 .x9 (by decide)).trans hb13_9))))) (by decide)
  obtain ⟨c6, t6, s_6, mc6, u6, f6⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_pro2b (k := 6) (by decide) rfl (by omega) s_5) s_5 (by decide)
  obtain ⟨c7, t7, s_7, ew7, nw7, f7⟩ := step_sd_off (i := 22) (fetch_sub ctx.sl_pro2b (k := 7) (by decide) rfl (by omega) s_6) s_6 ctx.hm.hscr (by omega) ((f6 .x9 (by decide)).trans ((f5 .x9).trans ((f4 .x9 (by decide)).trans ((f3 .x9 (by decide)).trans ((f2 .x9 (by decide)).trans ((f1 .x9 (by decide)).trans ((f0 .x9 (by decide)).trans hb13_9))))))) (by decide)
  obtain ⟨c8, t8, s_8, mc8, u8, f8⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_pro2b (k := 8) (by decide) rfl (by omega) s_7) s_7 (by decide)
  obtain ⟨c9, t9, s_9, mc9, u9, f9⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_pro2b (k := 9) (by decide) rfl (by omega) s_8) s_8 (by decide)
  obtain ⟨c10, t10, s_10, ew10, nw10, f10⟩ := step_sd_off (i := 23) (fetch_sub ctx.sl_pro2b (k := 10) (by decide) rfl (by omega) s_9) s_9 ctx.hm.hscr (by omega) ((f9 .x9 (by decide)).trans ((f8 .x9 (by decide)).trans ((f7 .x9).trans ((f6 .x9 (by decide)).trans ((f5 .x9).trans ((f4 .x9 (by decide)).trans ((f3 .x9 (by decide)).trans ((f2 .x9 (by decide)).trans ((f1 .x9 (by decide)).trans ((f0 .x9 (by decide)).trans hb13_9)))))))))) (by decide)
  obtain ⟨c11, t11, s_11, mc11, u11, f11⟩ := step_li12_ex (regions := regions) (fetch_sub ctx.sl_pro2b (k := 11) (by decide) rfl (by omega) s_10) s_10 (by decide)
  rw [sext12_zero] at u11
  have hu1 : c1.getReg .x23 = BitVec.ofNat 64 (8 * (c.k * c.L_v)) := by rw [u1, u0, hb13_18, hb13_19, bv64_mul_nat, slli3_eq_mul8' hkv]
  have hu3 : c3.getReg .x24 = BitVec.ofNat 64 (8 * (c.k * c.L_z)) := by rw [u3, u2, f1 .x18 (by decide), f0 .x18 (by decide), hb13_18, f1 .x20 (by decide), f0 .x20 (by decide), hb13_20, bv64_mul_nat, slli3_eq_mul8' hkz]
  have hu6 : c6.getReg .x26 = BitVec.ofNat 64 (m.zColPtr c) := by rw [u6, f5 .x25, u4, f5 .x23, f4 .x23 (by decide), f3 .x23 (by decide), f2 .x23 (by decide), hu1, bv64_add]; dsimp only [BlockFromZredMem.zColPtr, BlockFromZredCfg.offZCol]; congr 1; omega
  have hu8 : c8.getReg .x27 = BitVec.ofNat 64 (m.yColPtr c) := by rw [u8, f7 .x26, hu6, f7 .x24, f6 .x24 (by decide), f5 .x24, f4 .x24 (by decide), hu3, bv64_add]; dsimp only [BlockFromZredMem.yColPtr, BlockFromZredMem.zColPtr, BlockFromZredCfg.offYCol, BlockFromZredCfg.offZCol]; congr 1; omega
  have hu9 : c9.getReg .x5 = BitVec.ofNat 64 (m.tbScrPtr c) := by rw [u9, hu8, f8 .x24 (by decide), f7 .x24, f6 .x24 (by decide), f5 .x24, f4 .x24 (by decide), hu3, bv64_add]; dsimp only [BlockFromZredMem.tbScrPtr, BlockFromZredMem.yColPtr, BlockFromZredCfg.offTbScr, BlockFromZredCfg.offYCol]; congr 1; omega
  have hm_b : MemOnlyIn b13 c11 (m.scratch_ptr + 168) (m.scratch_ptr + 192) := fun a ha hd => by
    rw [show rdW c11 a = rdW c10 a by unfold rdW MachineState.getMem; rw [mc11], nw10 a ha (by omega),
        show rdW c9 a = rdW c7 a by unfold rdW MachineState.getMem; rw [mc9, mc8], nw7 a ha (by omega),
        show rdW c6 a = rdW c5 a by unfold rdW MachineState.getMem; rw [mc6], nw5 a ha (by omega)]
    unfold rdW MachineState.getMem; rw [mc4, mc3, mc2, mc1, mc0]
  have hm_all : MemOnlyIn s0 c11 m.scratch_ptr (m.scratch_ptr + 192) :=
    (hmem1.mono le_rfl (by omega)).trans ((hm_a.mono (by omega) (by omega)).trans (hm_b.mono (by omega) le_rfl))
  have hrun_a := ((((((((((((r0.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13
  have hrun_b := ((((((((((t0.thenDo t1).thenDo t2).thenDo t3).thenDo t4).thenDo t5).thenDo t6).thenDo t7).thenDo t8).thenDo t9).thenDo t10).thenDo t11
  have htd : (m.tbMem c).DescMatches c.tbCfg c11 := by
    have hb_eq : ∀ j, 14 ≤ j → j < 21 → rdW c11 (m.scratch_ptr + 8 * j) = rdW b13 (m.scratch_ptr + 8 * j) := fun j h1 h2 => hm_b _ (by omega) (by omega)
    dsimp only [TriBacksubMem.DescMatches, BlockFromZredMem.tbMem, BlockFromZredMem.tbDescPtr]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show m.scratch_ptr + 8 * 14 + 0 = m.scratch_ptr + 8 * 14 by omega, hb_eq 14 (by decide) (by decide), n13 _ (by omega) (by omega), show rdW b12 _ = rdW b11 _ by unfold rdW MachineState.getMem; rw [mb12], n11 _ (by omega) (by omega), show rdW b10 _ = rdW b9 _ by unfold rdW MachineState.getMem; rw [mb10], n9 _ (by omega) (by omega), show rdW b8 _ = rdW b7 _ by unfold rdW MachineState.getMem; rw [mb8], n7 _ (by omega) (by omega), show rdW b6 _ = rdW b5 _ by unfold rdW MachineState.getMem; rw [mb6], n5 _ (by omega) (by omega), show rdW b4 _ = rdW b3 _ by unfold rdW MachineState.getMem; rw [mb4], n3 _ (by omega) (by omega), show rdW b2 _ = rdW b1 _ by unfold rdW MachineState.getMem; rw [mb2], e1, v0, hd_eq 0 (by decide)]; exact ctx.hdesc.1
    · rw [show m.scratch_ptr + 8 * 14 + 8 = m.scratch_ptr + 8 * 15 by omega, hb_eq 15 (by decide) (by decide), n13 _ (by omega) (by omega), show rdW b12 _ = rdW b11 _ by unfold rdW MachineState.getMem; rw [mb12], n11 _ (by omega) (by omega), show rdW b10 _ = rdW b9 _ by unfold rdW MachineState.getMem; rw [mb10], n9 _ (by omega) (by omega), show rdW b8 _ = rdW b7 _ by unfold rdW MachineState.getMem; rw [mb8], n7 _ (by omega) (by omega), show rdW b6 _ = rdW b5 _ by unfold rdW MachineState.getMem; rw [mb6], n5 _ (by omega) (by omega), show rdW b4 _ = rdW b3 _ by unfold rdW MachineState.getMem; rw [mb4], e3, v2, n1 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega), show rdW b0 _ = rdW p1 _ by unfold rdW MachineState.getMem; rw [mb0], hd_eq 1 (by decide)]; exact ctx.hdesc.2.1
    · rw [show m.scratch_ptr + 8 * 14 + 16 = m.scratch_ptr + 8 * 16 by omega, hb_eq 16 (by decide) (by decide), n13 _ (by omega) (by omega), show rdW b12 _ = rdW b11 _ by unfold rdW MachineState.getMem; rw [mb12], n11 _ (by omega) (by omega), show rdW b10 _ = rdW b9 _ by unfold rdW MachineState.getMem; rw [mb10], n9 _ (by omega) (by omega), show rdW b8 _ = rdW b7 _ by unfold rdW MachineState.getMem; rw [mb8], n7 _ (by omega) (by omega), show rdW b6 _ = rdW b5 _ by unfold rdW MachineState.getMem; rw [mb6], e5, v4, n3 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega), show rdW b2 _ = rdW b1 _ by unfold rdW MachineState.getMem; rw [mb2], n1 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega), show rdW b0 _ = rdW p1 _ by unfold rdW MachineState.getMem; rw [mb0], hd_eq 2 (by decide)]; exact ctx.hdesc.2.2.1
    · rw [show m.scratch_ptr + 8 * 14 + 24 = m.scratch_ptr + 8 * 17 by omega, hb_eq 17 (by decide) (by decide), n13 _ (by omega) (by omega), show rdW b12 _ = rdW b11 _ by unfold rdW MachineState.getMem; rw [mb12], n11 _ (by omega) (by omega), show rdW b10 _ = rdW b9 _ by unfold rdW MachineState.getMem; rw [mb10], n9 _ (by omega) (by omega), show rdW b8 _ = rdW b7 _ by unfold rdW MachineState.getMem; rw [mb8], e7, v6, n5 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega), show rdW b4 _ = rdW b3 _ by unfold rdW MachineState.getMem; rw [mb4], n3 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega), show rdW b2 _ = rdW b1 _ by unfold rdW MachineState.getMem; rw [mb2], n1 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega), show rdW b0 _ = rdW p1 _ by unfold rdW MachineState.getMem; rw [mb0], hd_eq 3 (by decide)]; exact ctx.hdesc.2.2.2.1
    · rw [show m.scratch_ptr + 8 * 14 + 32 = m.scratch_ptr + 8 * 18 by omega, hb_eq 18 (by decide) (by decide), n13 _ (by omega) (by omega), show rdW b12 _ = rdW b11 _ by unfold rdW MachineState.getMem; rw [mb12], n11 _ (by omega) (by omega), show rdW b10 _ = rdW b9 _ by unfold rdW MachineState.getMem; rw [mb10], e9, v8, n7 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega), show rdW b6 _ = rdW b5 _ by unfold rdW MachineState.getMem; rw [mb6], n5 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega), show rdW b4 _ = rdW b3 _ by unfold rdW MachineState.getMem; rw [mb4], n3 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega), show rdW b2 _ = rdW b1 _ by unfold rdW MachineState.getMem; rw [mb2], n1 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega), show rdW b0 _ = rdW p1 _ by unfold rdW MachineState.getMem; rw [mb0], hd_eq 4 (by decide)]; exact ctx.hdesc.2.2.2.2.1
    · rw [show m.scratch_ptr + 8 * 14 + 40 = m.scratch_ptr + 8 * 19 by omega, hb_eq 19 (by decide) (by decide), n13 _ (by omega) (by omega), show rdW b12 _ = rdW b11 _ by unfold rdW MachineState.getMem; rw [mb12], e11, v10, n9 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega), show rdW b8 _ = rdW b7 _ by unfold rdW MachineState.getMem; rw [mb8], n7 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega), show rdW b6 _ = rdW b5 _ by unfold rdW MachineState.getMem; rw [mb6], n5 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega), show rdW b4 _ = rdW b3 _ by unfold rdW MachineState.getMem; rw [mb4], n3 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega), show rdW b2 _ = rdW b1 _ by unfold rdW MachineState.getMem; rw [mb2], n1 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega), show rdW b0 _ = rdW p1 _ by unfold rdW MachineState.getMem; rw [mb0], hd_eq 5 (by decide)]; exact ctx.hdesc.2.2.2.2.2.1
    · rw [show m.scratch_ptr + 8 * 14 + 48 = m.scratch_ptr + 8 * 20 by omega, hb_eq 20 (by decide) (by decide), e13, v12, n11 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega), show rdW b10 _ = rdW b9 _ by unfold rdW MachineState.getMem; rw [mb10], n9 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega), show rdW b8 _ = rdW b7 _ by unfold rdW MachineState.getMem; rw [mb8], n7 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega), show rdW b6 _ = rdW b5 _ by unfold rdW MachineState.getMem; rw [mb6], n5 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega), show rdW b4 _ = rdW b3 _ by unfold rdW MachineState.getMem; rw [mb4], n3 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega), show rdW b2 _ = rdW b1 _ by unfold rdW MachineState.getMem; rw [mb2], n1 _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hd_s_des with h | h <;> omega), show rdW b0 _ = rdW p1 _ by unfold rdW MachineState.getMem; rw [mb0], hd_eq 6 (by decide)]; exact ctx.hdesc.2.2.2.2.2.2.1
    · rw [show m.scratch_ptr + 8 * 14 + 56 = m.scratch_ptr + 8 * 21 by omega, show rdW c11 _ = rdW c10 _ by unfold rdW MachineState.getMem; rw [mc11], nw10 _ (by omega) (by omega), show rdW c9 _ = rdW c7 _ by unfold rdW MachineState.getMem; rw [mc9, mc8], nw7 _ (by omega) (by omega), show rdW c6 _ = rdW c5 _ by unfold rdW MachineState.getMem; rw [mc6], ew5, u4]; rfl
    · rw [show m.scratch_ptr + 8 * 14 + 64 = m.scratch_ptr + 8 * 22 by omega, show rdW c11 _ = rdW c10 _ by unfold rdW MachineState.getMem; rw [mc11], nw10 _ (by omega) (by omega), show rdW c9 _ = rdW c7 _ by unfold rdW MachineState.getMem; rw [mc9, mc8], ew7, hu6]
    · rw [show m.scratch_ptr + 8 * 14 + 72 = m.scratch_ptr + 8 * 23 by omega, show rdW c11 _ = rdW c10 _ by unfold rdW MachineState.getMem; rw [mc11], ew10, hu9]
  refine ⟨c11, hrun_a.thenDo hrun_b, by rw [s_11],
    ⟨(f11 .x8 (by decide)).trans ((f10 .x8).trans ((f9 .x8 (by decide)).trans ((f8 .x8 (by decide)).trans ((f7 .x8).trans ((f6 .x8 (by decide)).trans ((f5 .x8).trans ((f4 .x8 (by decide)).trans ((f3 .x8 (by decide)).trans ((f2 .x8 (by decide)).trans ((f1 .x8 (by decide)).trans ((f0 .x8 (by decide)).trans hb13_8))))))))))),
     (f11 .x9 (by decide)).trans ((f10 .x9).trans ((f9 .x9 (by decide)).trans ((f8 .x9 (by decide)).trans ((f7 .x9).trans ((f6 .x9 (by decide)).trans ((f5 .x9).trans ((f4 .x9 (by decide)).trans ((f3 .x9 (by decide)).trans ((f2 .x9 (by decide)).trans ((f1 .x9 (by decide)).trans ((f0 .x9 (by decide)).trans hb13_9))))))))))),
     (f11 .x18 (by decide)).trans ((f10 .x18).trans ((f9 .x18 (by decide)).trans ((f8 .x18 (by decide)).trans ((f7 .x18).trans ((f6 .x18 (by decide)).trans ((f5 .x18).trans ((f4 .x18 (by decide)).trans ((f3 .x18 (by decide)).trans ((f2 .x18 (by decide)).trans ((f1 .x18 (by decide)).trans ((f0 .x18 (by decide)).trans hb13_18))))))))))),
     (f11 .x19 (by decide)).trans ((f10 .x19).trans ((f9 .x19 (by decide)).trans ((f8 .x19 (by decide)).trans ((f7 .x19).trans ((f6 .x19 (by decide)).trans ((f5 .x19).trans ((f4 .x19 (by decide)).trans ((f3 .x19 (by decide)).trans ((f2 .x19 (by decide)).trans ((f1 .x19 (by decide)).trans ((f0 .x19 (by decide)).trans hb13_19))))))))))),
     (f11 .x20 (by decide)).trans ((f10 .x20).trans ((f9 .x20 (by decide)).trans ((f8 .x20 (by decide)).trans ((f7 .x20).trans ((f6 .x20 (by decide)).trans ((f5 .x20).trans ((f4 .x20 (by decide)).trans ((f3 .x20 (by decide)).trans ((f2 .x20 (by decide)).trans ((f1 .x20 (by decide)).trans ((f0 .x20 (by decide)).trans hb13_20))))))))))),
     (f11 .x23 (by decide)).trans ((f10 .x23).trans ((f9 .x23 (by decide)).trans ((f8 .x23 (by decide)).trans ((f7 .x23).trans ((f6 .x23 (by decide)).trans ((f5 .x23).trans ((f4 .x23 (by decide)).trans ((f3 .x23 (by decide)).trans ((f2 .x23 (by decide)).trans hu1))))))))),
     (f11 .x24 (by decide)).trans ((f10 .x24).trans ((f9 .x24 (by decide)).trans ((f8 .x24 (by decide)).trans ((f7 .x24).trans ((f6 .x24 (by decide)).trans ((f5 .x24).trans ((f4 .x24 (by decide)).trans hu3))))))),
     (f11 .x25 (by decide)).trans ((f10 .x25).trans ((f9 .x25 (by decide)).trans ((f8 .x25 (by decide)).trans ((f7 .x25).trans ((f6 .x25 (by decide)).trans ((f5 .x25).trans u4)))))),
     (f11 .x26 (by decide)).trans ((f10 .x26).trans ((f9 .x26 (by decide)).trans ((f8 .x26 (by decide)).trans ((f7 .x26).trans hu6)))),
     (f11 .x27 (by decide)).trans ((f10 .x27).trans ((f9 .x27 (by decide)).trans hu8)),
     fun j hj => (hm_b _ (by omega) (by omega)).trans ((hm_a _ (by omega) (by omega)).trans (hsave1 j hj)),
     htd,
     MemExcept.of_memOnlyIn hm_all fun a h1 h2 => Or.inr (Or.inr ⟨h1, by omega⟩)⟩,
    u11⟩

private theorem fz_extract_loop {regions image base c m s0 st j}
    (ctx : FZCtx regions image base c m s0) (inv : FZInv c m s0 st) (hj : j < c.k)
    (hpc : st.pc = pcAt (base + 45))
    (hx21 : st.getReg .x21 = BitVec.ofNat 64 j) (hx22 : st.getReg .x22 = BitVec.ofNat 64 0) :
    ∃ sf : State, GuardedRunsLe regions image st sf (1 + c.k * (17 + 8 * c.L_v)) (1 + c.k * (20 + 8 * c.L_v)) ∧
      sf.pc = pcAt (base + 59) ∧ FZInv c m s0 sf ∧ sf.getReg .x21 = BitVec.ofNat 64 j ∧
      MemOnlyIn st sf m.vColPtr (m.vColPtr + 8 * (c.k * c.L_v)) ∧
      (∀ i < c.k, getS sf (m.vColPtr + 8 * (i * c.L_v)) c.L_v = getS s0 (m.zRedEntry c i j) c.L_v) := by
  have hk_b := ctx.hc.hk_bound; have hLv_b : c.L_v < 2 ^ 20 := by have := ctx.hc.hLv_le_acc; have := ctx.hc.hLacc_bound; omega
  have hvcol_buf : BufOk regions image m.vColPtr (c.k * c.L_v) true :=
    ctx.hm.hscr.sub (by unfold BlockFromZredCfg.scratchWords BlockFromZredCfg.offTbScr; omega)
  let Inv : Nat → State → Prop := fun i u =>
    u.pc = pcAt (base + 45) ∧ FZInv c m s0 u ∧ u.getReg .x21 = BitVec.ofNat 64 j ∧
    u.getReg .x22 = BitVec.ofNat 64 i ∧
    ∀ r < i, getS u (m.vColPtr + 8 * (r * c.L_v)) c.L_v = getS s0 (m.zRedEntry c r j) c.L_v
  have hstep : ∀ i u, i < c.k → Inv i u →
      ∃ u', GuardedRunsLe regions image u u' (17 + 8 * c.L_v) (20 + 8 * c.L_v) ∧
        MemOnlyIn u u' m.vColPtr (m.vColPtr + 8 * (c.k * c.L_v)) ∧ Inv (i + 1) u' := by
    intro i u hi ⟨hp, ui, hj_u, hi_u, hdone⟩
    have hlt : (u.getReg .x22).toNat < (u.getReg .x18).toNat := by rw [hi_u, ui.hs2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hi
    obtain ⟨t0, r0, p0, m0, g0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_sub ctx.sl_ext (k := 2) (by decide) rfl (by omega) hp) hp hlt
    obtain ⟨t1, r1, p1, m1, v1, g1⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_ext (k := 3) (by decide) rfl (by omega) p0) p0 (by decide)
    obtain ⟨t2, r2, p2, m2, v2, g2⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_ext (k := 4) (by decide) rfl (by omega) p1) p1 (by decide)
    obtain ⟨t3, r3, p3, m3, v3, g3⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_ext (k := 5) (by decide) rfl (by omega) p2) p2 (by decide)
    obtain ⟨t4, r4, p4, m4, v4, g4⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_ext (k := 6) (by decide) rfl (by omega) p3) p3 (by decide)
    obtain ⟨t5, r5, p5, m5, v5, g5⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_ext (k := 7) (by decide) rfl (by omega) p4) p4 (by decide)
    obtain ⟨t6, r6, p6, m6, v6, g6⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_ext (k := 8) (by decide) rfl (by omega) p5) p5 (by decide)
    obtain ⟨t7, r7, p7, m7, v7, g7⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_ext (k := 9) (by decide) rfl (by omega) p6) p6 (by decide)
    obtain ⟨t8, r8, p8, m8, v8, g8⟩ := step_ld_off (i := 7) (fetch_sub ctx.sl_ext (k := 10) (by decide) rfl (by omega) p7) p7 ctx.hm.hdesc (by decide) ((g7 .x8 (by decide)).trans ((g6 .x8 (by decide)).trans ((g5 .x8 (by decide)).trans ((g4 .x8 (by decide)).trans ((g3 .x8 (by decide)).trans ((g2 .x8 (by decide)).trans ((g1 .x8 (by decide)).trans ((g0 .x8).trans ui.hs0)))))))) (by decide) (by decide)
    obtain ⟨t9, r9, p9, m9, v9, g9⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_ext (k := 11) (by decide) rfl (by omega) p8) p8 (by decide)
    obtain ⟨t10, r10, p10, m10, v10, g10⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_ext (k := 12) (by decide) rfl (by omega) p9) p9 (by decide)
    obtain ⟨t11, r11, p11, m11, v11, g11⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_ext (k := 13) (by decide) rfl (by omega) p10) p10 (blPcAtJl base (by omega) (by decide) (by decide)) (by decide)
    have hm11 : t11.mem = u.mem := m11.trans (m10.trans (m9.trans (m8.trans (m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans (m1.trans m0))))))))))
    have hiLv : i * c.L_v < 2 ^ 61 := by nlinarith
    have hjLv : j * c.L_v < 2 ^ 61 := by nlinarith
    have hx10_11 : t11.getReg .x10 = BitVec.ofNat 64 (m.vColPtr + 8 * (i * c.L_v)) := by
      rw [g11 .x10 (by decide), g10 .x10 (by decide), g9 .x10 (by decide), g8 .x10 (by decide), g7 .x10 (by decide), g6 .x10 (by decide), g5 .x10 (by decide), g4 .x10 (by decide), v3, g2 .x25 (by decide), g1 .x25 (by decide), g0 .x25, ui.hs9, v2, v1, g0 .x22, hi_u, g0 .x19, ui.hs3, bv64_mul_nat, slli3_eq_mul8' hiLv, bv64_add]
    have hx11_11 : t11.getReg .x11 = BitVec.ofNat 64 (m.zRedEntry c i j) := by
      have hzred_p : rdW t7 (m.desc_ptr + 8 * 7) = BitVec.ofNat 64 m.z_red_ptr := by
        rw [show rdW t7 _ = rdW u _ by unfold rdW MachineState.getMem; rw [m7, m6, m5, m4, m3, m2, m1, m0], ui.desc_rdW ctx (by decide)]; exact ctx.hdesc.2.2.2.2.2.2.2.1
      rw [g11 .x11 (by decide), g10 .x11 (by decide), v9, v8, hzred_p, g8 .x5 (by decide), v7, g6 .x5 (by decide), g5 .x5 (by decide), v4, g3 .x22 (by decide), g2 .x22 (by decide), g1 .x22 (by decide), g0 .x22, hi_u, g3 .x23 (by decide), g2 .x23 (by decide), g1 .x23 (by decide), g0 .x23, ui.hs7, v6, v5, g4 .x21 (by decide), g3 .x21 (by decide), g2 .x21 (by decide), g1 .x21 (by decide), g0 .x21, hj_u, g4 .x19 (by decide), g3 .x19 (by decide), g2 .x19 (by decide), g1 .x19 (by decide), g0 .x19, ui.hs3, bv64_mul_nat, bv64_mul_nat, slli3_eq_mul8' hjLv, bv64_add, bv64_add]
      dsimp only [BlockFromZredMem.zRedEntry]; congr 1; ring
    have hx12_11 : t11.getReg .x12 = BitVec.ofNat 64 c.L_v := by
      rw [g11 .x12 (by decide), v10, g9 .x19 (by decide), g8 .x19 (by decide), g7 .x19 (by decide), g6 .x19 (by decide), g5 .x19 (by decide), g4 .x19 (by decide), g3 .x19 (by decide), g2 .x19 (by decide), g1 .x19 (by decide), g0 .x19, ui.hs3]
    have hvi_buf : BufOk regions image (m.vColPtr + 8 * (i * c.L_v)) c.L_v true :=
      hvcol_buf.sub (by have : (i + 1) * c.L_v ≤ c.k * c.L_v := Nat.mul_le_mul_right c.L_v hi; rw [Nat.succ_mul] at this; omega)
    have hzri_buf : BufOk regions image (m.zRedEntry c i j) c.L_v false :=
      ctx.hm.hzred.sub (by have hik : i * c.k + j + 1 ≤ c.k * c.k := by have : (i + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hi; rw [Nat.succ_mul] at this; omega
                           rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right c.L_v hik)
    have hdisj_cp : m.vColPtr + 8 * (i * c.L_v) = m.zRedEntry c i j ∨ m.vColPtr + 8 * (i * c.L_v) + 8 * c.L_v ≤ m.zRedEntry c i j ∨ m.zRedEntry c i j + 8 * c.L_v ≤ m.vColPtr + 8 * (i * c.L_v) := by
      right
      have h1 : (i + 1) * c.L_v ≤ c.k * c.L_v := Nat.mul_le_mul_right c.L_v hi; rw [Nat.succ_mul] at h1
      have h2 : (i * c.k + j + 1) * c.L_v ≤ c.k * c.k * c.L_v := Nat.mul_le_mul_right c.L_v (by have : (i + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hi; rw [Nat.succ_mul] at this; omega)
      rw [Nat.succ_mul] at h2
      rcases ctx.hm.hd_s_zr with hd | hd <;> [left; right] <;> dsimp only [BlockFromZredMem.vColPtr, BlockFromZredMem.zRedEntry, BlockFromZredCfg.scratchWords, BlockFromZredCfg.offTbScr] at * <;> omega
    obtain ⟨t12, r12, p12, nt12, hmcp, hcp⟩ := biCopy_spec (ret := base + 57) ctx.sl_copy hvi_buf hzri_buf hdisj_cp (by omega) (by have := ctx.hbase; omega) p11 (by rw [v11]) hx10_11 hx11_11 hx12_11
    have hcs_11 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t11.getReg r = u.getReg r := fun r hr h1 => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (g11 r h1).trans ((g10 r hne.2.2.2.2).trans ((g9 r hne.2.2.2.1).trans ((g8 r hne.2.1).trans ((g7 r hne.1).trans ((g6 r hne.2.1).trans ((g5 r hne.2.1).trans ((g4 r hne.1).trans ((g3 r hne.2.2.1).trans ((g2 r hne.1).trans ((g1 r hne.1).trans (g0 r)))))))))))
    obtain ⟨t13, r13, p13, m13, v13, g13⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_ext (k := 14) (by decide) rfl (by omega) p12) p12 (by decide) ((nt12 .x22 (by decide)).trans ((hcs_11 .x22 (by decide) (by decide)).trans hi_u)) (by decide)
    obtain ⟨t14, r14, p14, m14, g14⟩ := step_j_ex (regions := regions) (fetch_sub ctx.sl_ext (k := 15) (by decide) rfl (by omega) p13) p13 (blPcAtJl base (by omega) (by decide) (by decide))
    have hmem_i : MemOnlyIn u t14 (m.vColPtr + 8 * (i * c.L_v)) (m.vColPtr + 8 * (i * c.L_v) + 8 * c.L_v) :=
      ((MemOnlyIn.of_mem_eq hm11 _ _).trans hmcp).trans (MemOnlyIn.of_mem_eq (m14.trans m13) _ _)
    have hmem_v : MemOnlyIn u t14 m.vColPtr (m.vColPtr + 8 * (c.k * c.L_v)) :=
      hmem_i.mono (by omega) (by have : (i + 1) * c.L_v ≤ c.k * c.L_v := Nat.mul_le_mul_right c.L_v hi; rw [Nat.succ_mul] at this; omega)
    have hrun := ((GuardedRunsLe.of_exact (((((((((((r0.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11)).thenDo r12).thenDo (GuardedRunsLe.of_exact (r13.thenDo r14))
    refine ⟨t14, hrun.mono (by omega) (by omega), hmem_v, p14,
      ui.preserve ctx (MemExcept.of_memOnlyIn (P := fun a => InRange a m.vColPtr (m.vColPtr + 8 * (c.k * c.L_v))) hmem_v fun _ h1 h2 => ⟨h1, h2⟩)
        (fun _ ⟨h1, h2⟩ => Or.inr (Or.inr ⟨by dsimp only [BlockFromZredMem.vColPtr] at h1; omega, by have hsw_tb : c.offTbScr ≤ c.scratchWords := (by unfold BlockFromZredCfg.scratchWords; omega); dsimp only [BlockFromZredMem.vColPtr, BlockFromZredCfg.offTbScr] at *; omega⟩))
        (fun idx hidx ⟨h1, _⟩ => by dsimp only [BlockFromZredMem.vColPtr] at h1; omega)
        (fun r hr h1 _ h22 => (g14 r).trans ((g13 r h22).trans ((nt12 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hcs_11 r hr h1)))),
      (g14 .x21).trans ((g13 .x21 (by decide)).trans ((nt12 .x21 (by decide)).trans ((hcs_11 .x21 (by decide) (by decide)).trans hj_u))),
      (g14 .x22).trans v13, fun r hr => ?_⟩
    by_cases hri : r = i
    · subst hri
      have hsr : getS t14 (m.vColPtr + 8 * (r * c.L_v)) c.L_v = getS u (m.zRedEntry c r j) c.L_v :=
        getS_congr_ptr fun w hw => by rw [show rdW t14 _ = rdW t12 _ by unfold rdW MachineState.getMem; rw [m14, m13], hcp w hw]; unfold rdW MachineState.getMem; rw [hm11]
      refine hsr.trans (getS_congr_ptr fun w hw => ui.hmod.rdW_eq (by have := hzri_buf.lt_pow64; omega) (by
        have hle : (r * c.k + j + 1) * c.L_v ≤ c.k * c.k * c.L_v := Nat.mul_le_mul_right c.L_v (by have : (r + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hi; rw [Nat.succ_mul] at this; omega)
        rw [Nat.succ_mul] at hle
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rcases ctx.hm.hd_v_zr with h | h <;> unfold BlockFromZredMem.zRedEntry at * <;> omega
        · rcases ctx.hm.hd_w_zr with h | h <;> unfold BlockFromZredMem.zRedEntry at * <;> omega
        · rcases ctx.hm.hd_s_zr with h | h <;> unfold BlockFromZredMem.zRedEntry at * <;> omega))
    · have hdisj_r : m.vColPtr + 8 * (r * c.L_v) + 8 * c.L_v ≤ m.vColPtr + 8 * (i * c.L_v) := by
        have : (r + 1) * c.L_v ≤ i * c.L_v := Nat.mul_le_mul_right c.L_v (by omega); rw [Nat.succ_mul] at this; omega
      exact (getS_congr_ptr fun w hw => hmem_i _ (by have := hvcol_buf.lt_pow64; have : (r + 1) * c.L_v ≤ c.k * c.L_v := Nat.mul_le_mul_right c.L_v (by omega); rw [Nat.succ_mul] at this; omega) (Or.inl (by omega))).trans (hdone r (by omega))
  obtain ⟨u1, rloop, hmloop, hp1, uinv1, hj1, hi1, hdone1⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b m.vColPtr (m.vColPtr + 8 * (c.k * c.L_v)))
      (fun u => MemOnlyIn.refl u _ _) (fun _ _ _ => MemOnlyIn.trans) c.k hstep
      ⟨hpc, inv, hx21, hx22, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
  have hge : (u1.getReg .x18).toNat ≤ (u1.getReg .x22).toNat := by rw [hi1, uinv1.hs2]
  obtain ⟨sf, re, hpf, hme, hre⟩ := step_bgeu_taken_ex (regions := regions) (fetch_sub ctx.sl_ext (k := 2) (by decide) rfl (by omega) hp1) hp1 hge (blPcAtBr base (by omega) (by decide) (by decide))
  exact ⟨sf, (rloop.thenDo (GuardedRunsLe.of_exact re)).mono (by omega) (by omega), hpf,
    uinv1.preserve ctx (MemExcept.of_mem_eq hme _) (fun _ h => False.elim h) (fun _ _ h => h) (fun r _ _ _ _ => hre r),
    (hre .x21).trans hj1, hmloop.trans (MemOnlyIn.of_mem_eq hme _ _),
    fun i hi => (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hme]).trans (hdone1 i hi)⟩

private theorem fz_scatter_loop {regions image base c m s0 st j}
    (ctx : FZCtx regions image base c m s0) (inv : FZInv c m s0 st) (hj : j < c.k)
    (hpc : st.pc = pcAt (base + 69))
    (hx21 : st.getReg .x21 = BitVec.ofNat 64 j) (hx22 : st.getReg .x22 = BitVec.ofNat 64 0) :
    ∃ sf : State, GuardedRunsLe regions image st sf (1 + c.k * (31 + 16 * c.L_z)) (1 + c.k * (37 + 16 * c.L_z)) ∧
      sf.pc = pcAt (base + 94) ∧ FZInv c m s0 sf ∧ sf.getReg .x21 = BitVec.ofNat 64 j ∧
      MemExcept st sf (fun a => InRange a m.v_out_ptr (m.v_out_ptr + 8 * (c.k * c.k * c.L_z)) ∨
        InRange a m.w_dual_ptr (m.w_dual_ptr + 8 * (c.k * c.k * c.L_z))) ∧
      (∀ i < c.k, getS sf (m.vOutEntry c i j) c.L_z = getS st (m.zColPtr c + 8 * (i * c.L_z)) c.L_z ∧
                  getS sf (m.wDualEntry c i j) c.L_z = getS st (m.yColPtr c + 8 * (i * c.L_z)) c.L_z) ∧
      (∀ i < c.k, ∀ j' < j, getS sf (m.vOutEntry c i j') c.L_z = getS st (m.vOutEntry c i j') c.L_z ∧
                            getS sf (m.wDualEntry c i j') c.L_z = getS st (m.wDualEntry c i j') c.L_z) := by
  have hk_b := ctx.hc.hk_bound; have hLz_b : c.L_z < 2 ^ 20 := by have := ctx.hc.hLm_fit; have := ctx.hc.hLacc_bound; have : c.L_z ≤ c.L_m := le_max_right _ _; omega
  have hzcol_buf : BufOk regions image (m.zColPtr c) (c.k * c.L_z) false :=
    (ctx.hm.hscr.sub (by unfold BlockFromZredCfg.scratchWords BlockFromZredCfg.offTbScr BlockFromZredCfg.offZCol; omega)).toRead
  have hycol_buf : BufOk regions image (m.yColPtr c) (c.k * c.L_z) false :=
    (ctx.hm.hscr.sub (by unfold BlockFromZredCfg.scratchWords BlockFromZredCfg.offTbScr BlockFromZredCfg.offYCol; omega)).toRead
  let Pvw : Nat → Prop := fun a => InRange a m.v_out_ptr (m.v_out_ptr + 8 * (c.k * c.k * c.L_z)) ∨
    InRange a m.w_dual_ptr (m.w_dual_ptr + 8 * (c.k * c.k * c.L_z))
  let Inv : Nat → State → Prop := fun i u =>
    u.pc = pcAt (base + 69) ∧ FZInv c m s0 u ∧ u.getReg .x21 = BitVec.ofNat 64 j ∧ u.getReg .x22 = BitVec.ofNat 64 i ∧
    MemExcept st u Pvw ∧
    (∀ r < i, getS u (m.vOutEntry c r j) c.L_z = getS st (m.zColPtr c + 8 * (r * c.L_z)) c.L_z ∧
              getS u (m.wDualEntry c r j) c.L_z = getS st (m.yColPtr c + 8 * (r * c.L_z)) c.L_z) ∧
    (∀ r < c.k, ∀ j' < j, getS u (m.vOutEntry c r j') c.L_z = getS st (m.vOutEntry c r j') c.L_z ∧
                          getS u (m.wDualEntry c r j') c.L_z = getS st (m.wDualEntry c r j') c.L_z)
  have hstep : ∀ i u, i < c.k → Inv i u →
      ∃ u', GuardedRunsLe regions image u u' (31 + 16 * c.L_z) (37 + 16 * c.L_z) ∧ MemExcept u u' Pvw ∧ Inv (i + 1) u' := by
    intro i u hi ⟨hp, ui, hj_u, hi_u, hmu, hdone, hprev⟩
    have hlt : (u.getReg .x22).toNat < (u.getReg .x18).toNat := by rw [hi_u, ui.hs2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hi
    have hiLz : i * c.L_z < 2 ^ 61 := by nlinarith
    have hjLz : j * c.L_z < 2 ^ 61 := by nlinarith
    have hikj : (i * c.k + j + 1) * c.L_z ≤ c.k * c.k * c.L_z :=
      Nat.mul_le_mul_right c.L_z (by have : (i + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hi; rw [Nat.succ_mul] at this; omega)
    have hvi_buf : BufOk regions image (m.vOutEntry c i j) c.L_z true := ctx.hm.hvout.sub (by rw [Nat.succ_mul] at hikj; exact hikj)
    have hwi_buf : BufOk regions image (m.wDualEntry c i j) c.L_z true := ctx.hm.hwd.sub (by rw [Nat.succ_mul] at hikj; exact hikj)
    have hzci_buf : BufOk regions image (m.zColPtr c + 8 * (i * c.L_z)) c.L_z false :=
      hzcol_buf.sub (by have : (i + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right c.L_z hi; rw [Nat.succ_mul] at this; omega)
    have hyci_buf : BufOk regions image (m.yColPtr c + 8 * (i * c.L_z)) c.L_z false :=
      hycol_buf.sub (by have : (i + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right c.L_z hi; rw [Nat.succ_mul] at this; omega)
    obtain ⟨a0, r0, p0, m0, g0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 1) (by decide) rfl (by omega) hp) hp hlt
    obtain ⟨a1, r1, p1, m1, v1, g1⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 2) (by decide) rfl (by omega) p0) p0 (by decide)
    obtain ⟨a2, r2, p2, m2, v2, g2⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 3) (by decide) rfl (by omega) p1) p1 (by decide)
    obtain ⟨a3, r3, p3, m3, v3, g3⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 4) (by decide) rfl (by omega) p2) p2 (by decide)
    obtain ⟨a4, r4, p4, m4, v4, g4⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 5) (by decide) rfl (by omega) p3) p3 (by decide)
    obtain ⟨a5, r5, p5, m5, v5, g5⟩ := step_ld_off (i := 9) (fetch_sub ctx.sl_scat (k := 6) (by decide) rfl (by omega) p4) p4 ctx.hm.hdesc (by decide) ((g4 .x8 (by decide)).trans ((g3 .x8 (by decide)).trans ((g2 .x8 (by decide)).trans ((g1 .x8 (by decide)).trans ((g0 .x8).trans ui.hs0))))) (by decide) (by decide)
    obtain ⟨a6, r6, p6, m6, v6, g6⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 7) (by decide) rfl (by omega) p5) p5 (by decide)
    obtain ⟨a7, r7, p7, m7, v7, g7⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 8) (by decide) rfl (by omega) p6) p6 (by decide)
    obtain ⟨a8, r8, p8, m8, v8, g8⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 9) (by decide) rfl (by omega) p7) p7 (by decide)
    obtain ⟨a9, r9, p9, m9, v9, g9⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 10) (by decide) rfl (by omega) p8) p8 (by decide)
    obtain ⟨a10, r10, p10, m10, v10, g10⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 11) (by decide) rfl (by omega) p9) p9 (by decide)
    obtain ⟨a11, r11, p11, m11, v11, g11⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 12) (by decide) rfl (by omega) p10) p10 (blPcAtJl base (by omega) (by decide) (by decide)) (by decide)
    have hma11 : a11.mem = u.mem := m11.trans (m10.trans (m9.trans (m8.trans (m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans (m1.trans m0))))))))))
    have ha11_10 : a11.getReg .x10 = BitVec.ofNat 64 (m.vOutEntry c i j) := by
      have hvp : rdW a4 (m.desc_ptr + 8 * 9) = BitVec.ofNat 64 m.v_out_ptr := by
        rw [show rdW a4 _ = rdW u _ by unfold rdW MachineState.getMem; rw [m4, m3, m2, m1, m0], ui.desc_rdW ctx (by decide)]; exact ctx.hdesc.2.2.2.2.2.2.2.2.2.1
      rw [g11 .x10 (by decide), g10 .x10 (by decide), g9 .x10 (by decide), g8 .x10 (by decide), g7 .x10 (by decide), v6, v5, hvp, g5 .x5 (by decide), v4, g3 .x5 (by decide), g2 .x5 (by decide), v1, g0 .x22, hi_u, g0 .x24, ui.hs8, v3, v2, g1 .x21 (by decide), g0 .x21, hj_u, g1 .x20 (by decide), g0 .x20, ui.hs4, bv64_mul_nat, bv64_mul_nat, slli3_eq_mul8' hjLz, bv64_add, bv64_add]
      dsimp only [BlockFromZredMem.vOutEntry]; congr 1; ring
    have ha11_11 : a11.getReg .x11 = BitVec.ofNat 64 (m.zColPtr c + 8 * (i * c.L_z)) := by
      rw [g11 .x11 (by decide), g10 .x11 (by decide), v9, g8 .x26 (by decide), g7 .x26 (by decide), g6 .x26 (by decide), g5 .x26 (by decide), g4 .x26 (by decide), g3 .x26 (by decide), g2 .x26 (by decide), g1 .x26 (by decide), g0 .x26, ui.hs10, v8, v7, g6 .x22 (by decide), g5 .x22 (by decide), g4 .x22 (by decide), g3 .x22 (by decide), g2 .x22 (by decide), g1 .x22 (by decide), g0 .x22, hi_u, g6 .x20 (by decide), g5 .x20 (by decide), g4 .x20 (by decide), g3 .x20 (by decide), g2 .x20 (by decide), g1 .x20 (by decide), g0 .x20, ui.hs4, bv64_mul_nat, slli3_eq_mul8' hiLz, bv64_add]
    have ha11_12 : a11.getReg .x12 = BitVec.ofNat 64 c.L_z := by
      rw [g11 .x12 (by decide), v10, g9 .x20 (by decide), g8 .x20 (by decide), g7 .x20 (by decide), g6 .x20 (by decide), g5 .x20 (by decide), g4 .x20 (by decide), g3 .x20 (by decide), g2 .x20 (by decide), g1 .x20 (by decide), g0 .x20, ui.hs4]
    have hsw_tb : c.offTbScr ≤ c.scratchWords := by unfold BlockFromZredCfg.scratchWords; omega
    have hdvz : m.vOutEntry c i j = m.zColPtr c + 8 * (i * c.L_z) ∨ m.vOutEntry c i j + 8 * c.L_z ≤ m.zColPtr c + 8 * (i * c.L_z) ∨ m.zColPtr c + 8 * (i * c.L_z) + 8 * c.L_z ≤ m.vOutEntry c i j := by
      right; have h1 : (i + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right c.L_z hi; rw [Nat.succ_mul] at h1 hikj
      rcases ctx.hm.hd_vs with hd | hd <;> [left; right] <;> dsimp only [BlockFromZredMem.vOutEntry, BlockFromZredMem.zColPtr, BlockFromZredCfg.offZCol, BlockFromZredCfg.offTbScr] at * <;> omega
    obtain ⟨uM, rcp1, pM, ntM, hmM, hcp1⟩ := biCopy_spec (ret := base + 81) ctx.sl_copy hvi_buf hzci_buf hdvz (by omega) (blRetLt ctx.hbase (by decide)) p11 (by rw [v11]) ha11_10 ha11_11 ha11_12
    have hcs_M : ∀ r, IsCalleeSaved r → r ≠ .x1 → uM.getReg r = u.getReg r := fun r hr h1 => by
      have hnt : IsNotTemp r := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (ntM r hnt).trans ((g11 r h1).trans ((g10 r hne.2.2.2.2).trans ((g9 r hne.2.2.2.1).trans ((g8 r hne.2.1).trans ((g7 r hne.2.1).trans ((g6 r hne.2.2.1).trans ((g5 r hne.2.1).trans ((g4 r hne.1).trans ((g3 r hne.2.1).trans ((g2 r hne.2.1).trans ((g1 r hne.1).trans (g0 r))))))))))))
    have hmem_uM : MemOnlyIn u uM (m.vOutEntry c i j) (m.vOutEntry c i j + 8 * c.L_z) := (MemOnlyIn.of_mem_eq hma11 _ _).trans hmM
    obtain ⟨b0, s0', q0, n0, f0_v, f0⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 13) (by decide) rfl (by omega) pM) pM (by decide)
    obtain ⟨b1, s1', q1, n1, f1_v, f1⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 14) (by decide) rfl (by omega) q0) q0 (by decide)
    obtain ⟨b2, s2', q2, n2, f2_v, f2⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 15) (by decide) rfl (by omega) q1) q1 (by decide)
    obtain ⟨b3, s3', q3, n3, f3_v, f3⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 16) (by decide) rfl (by omega) q2) q2 (by decide)
    obtain ⟨b4, s4', q4, n4, f4_v, f4⟩ := step_ld_off (i := 10) (fetch_sub ctx.sl_scat (k := 17) (by decide) rfl (by omega) q3) q3 ctx.hm.hdesc (by decide) ((f3 .x8 (by decide)).trans ((f2 .x8 (by decide)).trans ((f1 .x8 (by decide)).trans ((f0 .x8 (by decide)).trans ((hcs_M .x8 (by decide) (by decide)).trans ui.hs0))))) (by decide) (by decide)
    obtain ⟨b5, s5', q5, n5, f5_v, f5⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 18) (by decide) rfl (by omega) q4) q4 (by decide)
    obtain ⟨b6, s6', q6, n6, f6_v, f6⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 19) (by decide) rfl (by omega) q5) q5 (by decide)
    obtain ⟨b7, s7', q7, n7, f7_v, f7⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 20) (by decide) rfl (by omega) q6) q6 (by decide)
    obtain ⟨b8, s8', q8, n8, f8_v, f8⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 21) (by decide) rfl (by omega) q7) q7 (by decide)
    obtain ⟨b9, s9', q9, n9, f9_v, f9⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 22) (by decide) rfl (by omega) q8) q8 (by decide)
    obtain ⟨b10, s10', q10, n10, f10_v, f10⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 23) (by decide) rfl (by omega) q9) q9 (blPcAtJl base (by omega) (by decide) (by decide)) (by decide)
    have hmb10 : b10.mem = uM.mem := n10.trans (n9.trans (n8.trans (n7.trans (n6.trans (n5.trans (n4.trans (n3.trans (n2.trans (n1.trans n0)))))))))
    have hb10_10 : b10.getReg .x10 = BitVec.ofNat 64 (m.wDualEntry c i j) := by
      have hwp : rdW b3 (m.desc_ptr + 8 * 10) = BitVec.ofNat 64 m.w_dual_ptr := by
        rw [show rdW b3 _ = rdW uM _ by unfold rdW MachineState.getMem; rw [n3, n2, n1, n0],
            hmem_uM _ (by have := ctx.hm.hdesc.lt_pow64; omega) (by rw [Nat.succ_mul] at hikj; rcases ctx.hm.hd_v_des with h | h <;> unfold BlockFromZredMem.vOutEntry at * <;> omega),
            ui.desc_rdW ctx (by decide)]; exact ctx.hdesc.2.2.2.2.2.2.2.2.2.2.1
      rw [f10 .x10 (by decide), f9 .x10 (by decide), f8 .x10 (by decide), f7 .x10 (by decide), f6 .x10 (by decide), f5_v, f4_v, hwp, f4 .x5 (by decide), f3_v, f2 .x5 (by decide), f1 .x5 (by decide), f0_v, hcs_M .x22 (by decide) (by decide), hi_u, hcs_M .x24 (by decide) (by decide), ui.hs8, f2_v, f1_v, f0 .x21 (by decide), hcs_M .x21 (by decide) (by decide), hj_u, f0 .x20 (by decide), hcs_M .x20 (by decide) (by decide), ui.hs4, bv64_mul_nat, bv64_mul_nat, slli3_eq_mul8' hjLz, bv64_add, bv64_add]
      dsimp only [BlockFromZredMem.wDualEntry]; congr 1; ring
    have hb10_11 : b10.getReg .x11 = BitVec.ofNat 64 (m.yColPtr c + 8 * (i * c.L_z)) := by
      rw [f10 .x11 (by decide), f9 .x11 (by decide), f8_v, f7 .x27 (by decide), f6 .x27 (by decide), f5 .x27 (by decide), f4 .x27 (by decide), f3 .x27 (by decide), f2 .x27 (by decide), f1 .x27 (by decide), f0 .x27 (by decide), hcs_M .x27 (by decide) (by decide), ui.hs11, f7_v, f6_v, f5 .x22 (by decide), f4 .x22 (by decide), f3 .x22 (by decide), f2 .x22 (by decide), f1 .x22 (by decide), f0 .x22 (by decide), hcs_M .x22 (by decide) (by decide), hi_u, f5 .x20 (by decide), f4 .x20 (by decide), f3 .x20 (by decide), f2 .x20 (by decide), f1 .x20 (by decide), f0 .x20 (by decide), hcs_M .x20 (by decide) (by decide), ui.hs4, bv64_mul_nat, slli3_eq_mul8' hiLz, bv64_add]
    have hb10_12 : b10.getReg .x12 = BitVec.ofNat 64 c.L_z := by
      rw [f10 .x12 (by decide), f9_v, f8 .x20 (by decide), f7 .x20 (by decide), f6 .x20 (by decide), f5 .x20 (by decide), f4 .x20 (by decide), f3 .x20 (by decide), f2 .x20 (by decide), f1 .x20 (by decide), f0 .x20 (by decide), hcs_M .x20 (by decide) (by decide), ui.hs4]
    have hdwy : m.wDualEntry c i j = m.yColPtr c + 8 * (i * c.L_z) ∨ m.wDualEntry c i j + 8 * c.L_z ≤ m.yColPtr c + 8 * (i * c.L_z) ∨ m.yColPtr c + 8 * (i * c.L_z) + 8 * c.L_z ≤ m.wDualEntry c i j := by
      right; have h1 : (i + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right c.L_z hi; rw [Nat.succ_mul] at h1 hikj
      rcases ctx.hm.hd_ws with hd | hd <;> [left; right] <;> dsimp only [BlockFromZredMem.wDualEntry, BlockFromZredMem.yColPtr, BlockFromZredCfg.offYCol, BlockFromZredCfg.offTbScr] at * <;> omega
    obtain ⟨uN, rcp2, pN, ntN, hmN, hcp2⟩ := biCopy_spec (ret := base + 92) ctx.sl_copy hwi_buf hyci_buf hdwy (by omega) (blRetLt ctx.hbase (by decide)) q10 (by rw [f10_v]) hb10_10 hb10_11 hb10_12
    have hcs_N : ∀ r, IsCalleeSaved r → r ≠ .x1 → uN.getReg r = u.getReg r := fun r hr h1 => by
      have hnt : IsNotTemp r := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (ntN r hnt).trans ((f10 r h1).trans ((f9 r hne.2.2.2.2).trans ((f8 r hne.2.2.2.1).trans ((f7 r hne.2.1).trans ((f6 r hne.2.1).trans ((f5 r hne.2.2.1).trans ((f4 r hne.2.1).trans ((f3 r hne.1).trans ((f2 r hne.2.1).trans ((f1 r hne.2.1).trans ((f0 r hne.1).trans (hcs_M r hr h1))))))))))))
    obtain ⟨uP, rP, pP, mP, vP, gP⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 24) (by decide) rfl (by omega) pN) pN (by decide) ((hcs_N .x22 (by decide) (by decide)).trans hi_u) (by decide)
    obtain ⟨uQ, rQ, pQ, mQ, gQ⟩ := step_j_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 25) (by decide) rfl (by omega) pP) pP (blPcAtJl base (by omega) (by decide) (by decide))
    have hmem_uN : MemOnlyIn uM uQ (m.wDualEntry c i j) (m.wDualEntry c i j + 8 * c.L_z) := ((MemOnlyIn.of_mem_eq hmb10 _ _).trans hmN).trans (MemOnlyIn.of_mem_eq (mQ.trans mP) _ _)
    have hmem_step : MemExcept u uQ Pvw :=
      (MemExcept.of_memOnlyIn hmem_uM fun _ h1 h2 => Or.inl ⟨by unfold BlockFromZredMem.vOutEntry at h1; omega, by rw [Nat.succ_mul] at hikj; unfold BlockFromZredMem.vOutEntry at h2; omega⟩).trans
      (MemExcept.of_memOnlyIn hmem_uN fun _ h1 h2 => Or.inr ⟨by unfold BlockFromZredMem.wDualEntry at h1; omega, by rw [Nat.succ_mul] at hikj; unfold BlockFromZredMem.wDualEntry at h2; omega⟩)
    have hr1 := (((((((((((r0.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11)
    have hr2 := ((((((((((s0'.thenDo s1').thenDo s2').thenDo s3').thenDo s4').thenDo s5').thenDo s6').thenDo s7').thenDo s8').thenDo s9').thenDo s10')
    have hrun := ((((GuardedRunsLe.of_exact hr1).thenDo rcp1).thenDo (GuardedRunsLe.of_exact hr2)).thenDo rcp2).thenDo (GuardedRunsLe.of_exact (rP.thenDo rQ))
    refine ⟨uQ, hrun.mono (by omega) (by omega), hmem_step, pQ,
      ui.preserve ctx hmem_step (fun _ h => by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
        (fun idx hidx h => by
          have hsw : 24 ≤ c.scratchWords := by unfold BlockFromZredCfg.scratchWords BlockFromZredCfg.offTbScr; omega
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rcases ctx.hm.hd_vs with hd | hd <;> omega
          · rcases ctx.hm.hd_ws with hd | hd <;> omega)
        (fun r hr h1 _ h22 => (gQ r).trans ((gP r h22).trans (hcs_N r hr h1))),
      (gQ .x21).trans ((gP .x21 (by decide)).trans ((hcs_N .x21 (by decide) (by decide)).trans hj_u)),
      (gQ .x22).trans vP, hmu.trans hmem_step, fun r hr => ?_, fun r hr j' hj' => ?_⟩
    · by_cases hri : r = i
      · subst hri
        constructor
        · have hv_eq : getS uQ (m.vOutEntry c r j) c.L_z = getS uM (m.vOutEntry c r j) c.L_z :=
            getS_congr_ptr fun w hw => hmem_uN _ (by have := hvi_buf.lt_pow64; omega) (by rw [Nat.succ_mul] at hikj; rcases ctx.hm.hd_vw with h | h <;> unfold BlockFromZredMem.vOutEntry BlockFromZredMem.wDualEntry at * <;> omega)
          rw [hv_eq]
          exact (getS_congr_ptr fun w hw => (hcp1 w hw).trans (by unfold rdW MachineState.getMem; rw [hma11])).trans
            (getS_congr_ptr fun w hw => hmu.rdW_eq (by have := hzci_buf.lt_pow64; omega) (by
              have h1 : (r + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right c.L_z hi; rw [Nat.succ_mul] at h1
              rintro (⟨h2, h3⟩ | ⟨h2, h3⟩)
              · rcases ctx.hm.hd_vs with h | h <;> dsimp only [BlockFromZredMem.zColPtr, BlockFromZredCfg.offZCol, BlockFromZredCfg.scratchWords, BlockFromZredCfg.offTbScr] at * <;> omega
              · rcases ctx.hm.hd_ws with h | h <;> dsimp only [BlockFromZredMem.zColPtr, BlockFromZredCfg.offZCol, BlockFromZredCfg.scratchWords, BlockFromZredCfg.offTbScr] at * <;> omega))
        · exact (getS_congr_ptr fun w hw => by rw [show rdW uQ _ = rdW uN _ by unfold rdW MachineState.getMem; rw [mQ, mP], hcp2 w hw, show rdW b10 _ = rdW uM _ by unfold rdW MachineState.getMem; rw [hmb10]]).trans
            ((getS_congr_ptr fun w hw => hmem_uM _ (by have := hyci_buf.lt_pow64; omega) (by
              have h1 : (r + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right c.L_z hi; rw [Nat.succ_mul] at h1 hikj
              rcases ctx.hm.hd_vs with h | h <;> dsimp only [BlockFromZredMem.vOutEntry, BlockFromZredMem.yColPtr, BlockFromZredCfg.offYCol, BlockFromZredCfg.scratchWords, BlockFromZredCfg.offTbScr] at * <;> omega)).trans
            (getS_congr_ptr fun w hw => hmu.rdW_eq (by have := hyci_buf.lt_pow64; omega) (by
              have h1 : (r + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right c.L_z hi; rw [Nat.succ_mul] at h1
              rintro (⟨h2, h3⟩ | ⟨h2, h3⟩)
              · rcases ctx.hm.hd_vs with h | h <;> dsimp only [BlockFromZredMem.yColPtr, BlockFromZredCfg.offYCol, BlockFromZredCfg.scratchWords, BlockFromZredCfg.offTbScr] at * <;> omega
              · rcases ctx.hm.hd_ws with h | h <;> dsimp only [BlockFromZredMem.yColPtr, BlockFromZredCfg.offYCol, BlockFromZredCfg.scratchWords, BlockFromZredCfg.offTbScr] at * <;> omega)))
      · have hrlt : r * c.k + j + 1 ≤ i * c.k + j := by
          have : (r + 1) * c.k ≤ i * c.k := Nat.mul_le_mul_right c.k (by omega); rw [Nat.succ_mul] at this; omega
        have hdisj_v : (r * c.k + j) * c.L_z + c.L_z ≤ (i * c.k + j) * c.L_z := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right c.L_z hrlt
        have hlt_r : (r * c.k + j) * c.L_z + c.L_z ≤ c.k * c.k * c.L_z := le_trans hdisj_v (by rw [Nat.succ_mul] at hikj; omega)
        constructor
        · refine (getS_congr_ptr fun w hw => ?_).trans (hdone r (by omega)).1
          rw [hmem_uN _ (by have := ctx.hm.hvout.lt_pow64; unfold BlockFromZredMem.vOutEntry; omega) (by rw [Nat.succ_mul] at hikj; rcases ctx.hm.hd_vw with h | h <;> unfold BlockFromZredMem.vOutEntry BlockFromZredMem.wDualEntry at * <;> omega)]
          exact hmem_uM _ (by have := ctx.hm.hvout.lt_pow64; unfold BlockFromZredMem.vOutEntry; omega) (Or.inl (by unfold BlockFromZredMem.vOutEntry; omega))
        · refine (getS_congr_ptr fun w hw => ?_).trans (hdone r (by omega)).2
          rw [hmem_uN _ (by have := ctx.hm.hwd.lt_pow64; unfold BlockFromZredMem.wDualEntry; omega) (Or.inl (by unfold BlockFromZredMem.wDualEntry; omega))]
          exact hmem_uM _ (by have := ctx.hm.hwd.lt_pow64; unfold BlockFromZredMem.wDualEntry; omega) (by rw [Nat.succ_mul] at hikj; rcases ctx.hm.hd_vw with h | h <;> unfold BlockFromZredMem.vOutEntry BlockFromZredMem.wDualEntry at * <;> omega)
    · have hne_idx : r * c.k + j' + 1 ≤ i * c.k + j ∨ i * c.k + j + 1 ≤ r * c.k + j' := by
        by_cases hri : r < i
        · left; have : (r + 1) * c.k ≤ i * c.k := Nat.mul_le_mul_right c.k hri; rw [Nat.succ_mul] at this; omega
        · by_cases heq : r = i
          · subst heq; left; omega
          · right; have : (i + 1) * c.k ≤ r * c.k := Nat.mul_le_mul_right c.k (by omega); rw [Nat.succ_mul] at this; omega
      have hdisj_idx : (r * c.k + j') * c.L_z + c.L_z ≤ (i * c.k + j) * c.L_z ∨ (i * c.k + j) * c.L_z + c.L_z ≤ (r * c.k + j') * c.L_z := by
        rcases hne_idx with h | h
        · left; rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right c.L_z h
        · right; rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right c.L_z h
      have hlt_r : (r * c.k + j') * c.L_z + c.L_z ≤ c.k * c.k * c.L_z := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right c.L_z (by have : (r + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hr; rw [Nat.succ_mul] at this; omega)
      constructor
      · refine (getS_congr_ptr fun w hw => ?_).trans (hprev r hr j' hj').1
        rw [hmem_uN _ (by have := ctx.hm.hvout.lt_pow64; unfold BlockFromZredMem.vOutEntry; omega) (by rw [Nat.succ_mul] at hikj; rcases ctx.hm.hd_vw with h | h <;> unfold BlockFromZredMem.vOutEntry BlockFromZredMem.wDualEntry at * <;> omega)]
        exact hmem_uM _ (by have := ctx.hm.hvout.lt_pow64; unfold BlockFromZredMem.vOutEntry; omega) (by rcases hdisj_idx with h | h <;> [left; right] <;> unfold BlockFromZredMem.vOutEntry at * <;> omega)
      · refine (getS_congr_ptr fun w hw => ?_).trans (hprev r hr j' hj').2
        rw [hmem_uN _ (by have := ctx.hm.hwd.lt_pow64; unfold BlockFromZredMem.wDualEntry; omega) (by rcases hdisj_idx with h | h <;> [left; right] <;> unfold BlockFromZredMem.wDualEntry at * <;> omega)]
        exact hmem_uM _ (by have := ctx.hm.hwd.lt_pow64; unfold BlockFromZredMem.wDualEntry; omega) (by rw [Nat.succ_mul] at hikj; rcases ctx.hm.hd_vw with h | h <;> unfold BlockFromZredMem.vOutEntry BlockFromZredMem.wDualEntry at * <;> omega)
  obtain ⟨u1, rloop, _, hp1, uinv1, hj1, hi1, hmu1, hdone1, hprev1⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemExcept a b Pvw) (fun u => MemExcept.refl u _) (fun _ _ _ => MemExcept.trans) c.k hstep
      ⟨hpc, inv, hx21, hx22, MemExcept.refl st _, fun _ hr => absurd hr (Nat.not_lt_zero _), fun _ _ _ _ => ⟨rfl, rfl⟩⟩
  have hge : (u1.getReg .x18).toNat ≤ (u1.getReg .x22).toNat := by rw [hi1, uinv1.hs2]
  obtain ⟨sf, re, hpf, hme, hre⟩ := step_bgeu_taken_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 1) (by decide) rfl (by omega) hp1) hp1 hge (blPcAtBr base (by omega) (by decide) (by decide))
  exact ⟨sf, (rloop.thenDo (GuardedRunsLe.of_exact re)).mono (by omega) (by omega), hpf,
    uinv1.preserve ctx (MemExcept.of_mem_eq hme _) (fun _ h => False.elim h) (fun _ _ h => h) (fun r _ _ _ _ => hre r),
    (hre .x21).trans hj1, hmu1.trans (MemExcept.of_mem_eq hme _),
    fun i hi => ⟨(getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hme]).trans (hdone1 i hi).1,
                 (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hme]).trans (hdone1 i hi).2⟩,
    fun i hi j' hj' => ⟨(getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hme]).trans (hprev1 i hi j' hj').1,
                        (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hme]).trans (hprev1 i hi j' hj').2⟩⟩

private theorem fz_col_step {regions image base c m s0 u j}
    (ctx : FZCtx regions image base c m s0) (ui : FZInv c m s0 u)
    (V : IntMat c.k) (hj : j < c.k) (hp : u.pc = pcAt (base + 43))
    (hj_u : u.getReg .x21 = BitVec.ofNat 64 j)
    (hZtri : (readRowMajorIntMat s0 m.z_mat_ptr c.L_Z c.k).IsUpperTriangular)
    (hZpos : ∀ i : Fin c.k, 0 < readRowMajorIntMat s0 m.z_mat_ptr c.L_Z c.k i i)
    (hZred : readRowMajorIntMat s0 m.z_mat_ptr c.L_Z c.k * V = readRowMajorIntMat s0 m.z_red_ptr c.L_v c.k)
    (hfit_rhs : ∀ i < c.k, ∀ m' ≤ c.k - (i + 1),
      let rem := getS s0 (m.zRedEntry c i j) c.L_v -
        ∑ t ∈ Finset.range m', getS s0 (m.zMatEntry c i (i + 1 + t)) c.L_Z * (if h : i + 1 + t < c.k then V ⟨i + 1 + t, h⟩ ⟨j, hj⟩ else 0);
      -(2 ^ (64 * c.L_acc - 1) : Int) < rem ∧ rem < (2 ^ (64 * c.L_acc - 1) : Int))
    (hV_fit : ∀ i : Fin c.k, -(2 ^ (64 * c.L_z - 1) : Int) ≤ V i ⟨j, hj⟩ ∧ V i ⟨j, hj⟩ < (2 ^ (64 * c.L_z - 1) : Int))
    (hW_fit : ∀ i : Fin c.k,
      -(2 ^ (64 * c.L_z - 1) : Int) ≤ dualBlockWdual (readUnitUpperH16Mat s0 m.u_ptr c.k) V i ⟨j, hj⟩ ∧
      dualBlockWdual (readUnitUpperH16Mat s0 m.u_ptr c.k) V i ⟨j, hj⟩ < (2 ^ (64 * c.L_z - 1) : Int))
    (hprev : ∀ i j' : Fin c.k, j'.val < j →
      getS u (m.vOutEntry c i.val j'.val) c.L_z = V i j' ∧
      getS u (m.wDualEntry c i.val j'.val) c.L_z = dualBlockWdual (readUnitUpperH16Mat s0 m.u_ptr c.k) V i j') :
    ∃ u' : State, GuardedRunsLe regions image u u' (fzColCyc c) (fzColCyc c) ∧
      u'.pc = pcAt (base + 43) ∧ FZInv c m s0 u' ∧ u'.getReg .x21 = BitVec.ofNat 64 (j + 1) ∧
      ∀ i j' : Fin c.k, j'.val < j + 1 →
        getS u' (m.vOutEntry c i.val j'.val) c.L_z = V i j' ∧
        getS u' (m.wDualEntry c i.val j'.val) c.L_z = dualBlockWdual (readUnitUpperH16Mat s0 m.u_ptr c.k) V i j' := by
  have hk_b := ctx.hc.hk_bound; have hLz_b : c.L_z < 2 ^ 20 := by have := ctx.hc.hLm_fit; have := ctx.hc.hLacc_bound; have : c.L_z ≤ c.L_m := le_max_right _ _; omega
  have hkz61 : c.k * c.L_z < 2 ^ 61 := by nlinarith
  set U := readUnitUpperH16Mat s0 m.u_ptr c.k
  have hlt_j : (u.getReg .x21).toNat < (u.getReg .x18).toNat := by rw [hj_u, ui.hs2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hj
  obtain ⟨a0, r0, pa0, ma0, g0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_sub ctx.sl_ext (k := 0) (by decide) rfl (by omega) hp) hp hlt_j
  obtain ⟨a1, r1, pa1, ma1, v1, g1⟩ := step_li12_ex (regions := regions) (fetch_sub ctx.sl_ext (k := 1) (by decide) rfl (by omega) pa0) pa0 (by decide)
  rw [sext12_zero] at v1
  have ui1 : FZInv c m s0 a1 := ui.preserve ctx (MemExcept.of_mem_eq (ma1.trans ma0) _) (fun _ h => False.elim h) (fun _ _ h => h) (fun r _ _ _ h22 => (g1 r h22).trans (g0 r))
  obtain ⟨a2, r2, pa2, ui2, hj2', hm2, hvcol⟩ := fz_extract_loop ctx ui1 hj pa1 ((g1 .x21 (by decide)).trans ((g0 .x21).trans hj_u)) v1
  obtain ⟨a3, r3, pa3, ma3, v3, g3⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_calls (k := 0) (by decide) rfl (by omega) pa2) pa2 (by decide) ui2.hs1 (by decide)
  obtain ⟨a4, r4, pa4, ma4, v4, g4⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_calls (k := 1) (by decide) rfl (by omega) pa3) pa3 (blPcAtJl base (by omega) (by decide) (by decide)) (by decide)
  have hma4 : a4.mem = a2.mem := ma4.trans ma3
  have htb_zm : ∀ i < c.k, ∀ l < c.k, getS a4 ((m.tbMem c).zMatEntry c.tbCfg i l) c.L_Z = getS s0 (m.zMatEntry c i l) c.L_Z := fun i hi l hl =>
    getS_congr_ptr fun w hw => by
      rw [show rdW a4 _ = rdW a2 _ by unfold rdW MachineState.getMem; rw [hma4]]
      have hle : (i * c.k + l + 1) * c.L_Z ≤ c.k * c.k * c.L_Z := Nat.mul_le_mul_right c.L_Z (by have : (i + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hi; rw [Nat.succ_mul] at this; omega)
      rw [Nat.succ_mul] at hle
      exact ui2.hmod.rdW_eq (by have := ctx.hm.hzmat.lt_pow64; dsimp only [BlockFromZredMem.tbMem, TriBacksubMem.zMatEntry]; omega) (by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rcases ctx.hm.hd_v_zm with h | h <;> dsimp only [BlockFromZredMem.tbMem, TriBacksubMem.zMatEntry] at * <;> omega
        · rcases ctx.hm.hd_w_zm with h | h <;> dsimp only [BlockFromZredMem.tbMem, TriBacksubMem.zMatEntry] at * <;> omega
        · rcases ctx.hm.hd_s_zm with h | h <;> dsimp only [BlockFromZredMem.tbMem, TriBacksubMem.zMatEntry] at * <;> omega)
  have hsw_tb : c.offTbScr ≤ c.scratchWords := by unfold BlockFromZredCfg.scratchWords; omega
  have htb_v : ∀ i < c.k, getS a4 ((m.tbMem c).vEntry c.tbCfg i) c.L_v = getS s0 (m.zRedEntry c i j) c.L_v := fun i hi =>
    (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hma4]; rfl).trans (hvcol i hi)
  let z_ex : Nat → Int := fun i => if h : i < c.k then V ⟨i, h⟩ ⟨j, hj⟩ else 0
  have hsol_j : ∀ i < c.k, getS a4 ((m.tbMem c).vEntry c.tbCfg i) c.L_v =
      ∑ l ∈ Finset.Ico i c.k, getS a4 ((m.tbMem c).zMatEntry c.tbCfg i l) c.L_Z * z_ex l := fun i hi => by
    rw [htb_v i hi]; dsimp only [BlockFromZredMem.zRedEntry]
    have hmul := congrArg (fun M : IntMat c.k => M ⟨i, hi⟩ ⟨j, hj⟩) hZred
    simp only [Matrix.mul_apply, readRowMajorIntMat, Matrix.of_apply] at hmul
    rw [← hmul]
    have hsplit : ∑ l : Fin c.k, getS s0 (m.z_mat_ptr + 8 * ((i * c.k + l.val) * c.L_Z)) c.L_Z * V l ⟨j, hj⟩ =
        ∑ l ∈ Finset.univ.filter (fun l : Fin c.k => i ≤ l.val),
          getS s0 (m.z_mat_ptr + 8 * ((i * c.k + l.val) * c.L_Z)) c.L_Z * V l ⟨j, hj⟩ := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hle : i ≤ l.val
      · simp only [hle, ↓reduceIte]
      · have h0 := hZtri (show l < ⟨i, hi⟩ by change l.val < i; omega)
        simp only [readRowMajorIntMat, Matrix.of_apply] at h0
        rw [ite_eq_right hle, h0, zero_mul]
    rw [hsplit]; symm
    refine Finset.sum_bij (fun l hl => ⟨l, (Finset.mem_Ico.mp hl).2⟩)
      (fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hl).1⟩)
      (fun _ _ _ _ h => congrArg Fin.val h)
      (fun l hl => ⟨l.val, Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hl).2, l.isLt⟩, rfl⟩)
      (fun l hl => by have hlk : l < c.k := (Finset.mem_Ico.mp hl).2; rw [htb_zm i hi l hlk]; simp only [z_ex, dite_eq_left hlk]; rfl)
  obtain ⟨a5, r5, pa5, hcs5, hmod5, hzcol⟩ := triBacksub_spec (ret := base + 61) (z_ex := z_ex) ctx.sl_tb ctx.hc.toTb ctx.hm.toTbOk
    (by obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := ui2.htbd
        have hme : ∀ a, rdW a4 a = rdW a2 a := fun _ => by unfold rdW MachineState.getMem; rw [hma4]
        exact ⟨(hme _).trans d0, (hme _).trans d1, (hme _).trans d2, (hme _).trans d3, (hme _).trans d4,
               (hme _).trans d5, (hme _).trans d6, (hme _).trans d7, (hme _).trans d8, (hme _).trans d9⟩)
    (by have := ctx.hbase; have hlen := triBacksubCode_length; dsimp only [fzOffTb]; omega) (by have := ctx.hbase; omega) pa4
    (by rw [v4]) (by rw [g4 .x10 (by decide), v3]; rfl)
    (fun i hi => by rw [htb_zm i hi i hi]; exact hZpos ⟨i, hi⟩) hsol_j
    (fun i hi m' hm' => by
      have hsum_eq : ∑ t ∈ Finset.range m', getS a4 ((m.tbMem c).zMatEntry c.tbCfg i (i + 1 + t)) c.L_Z * z_ex (i + 1 + t) =
          ∑ t ∈ Finset.range m', getS s0 (m.zMatEntry c i (i + 1 + t)) c.L_Z * (if h : i + 1 + t < c.k then V ⟨i + 1 + t, h⟩ ⟨j, hj⟩ else 0) :=
        Finset.sum_congr rfl fun t ht => by
          have htm : t < m' := Finset.mem_range.mp ht
          have hik : i < c.k := hi; have hml : m' ≤ c.k - (i + 1) := hm'
          rw [htb_zm i hik (i + 1 + t) (by omega)]
      rw [htb_v i hi, hsum_eq]; exact hfit_rhs i hi m' hm')
    (fun i hi => by simp only [z_ex, dite_eq_left hi]; exact hV_fit ⟨i, hi⟩)
  have htb_in_scr : ∀ a, (m.tbMem c).ModRange c.tbCfg a → InRange a (m.zColPtr c) (m.scratch_ptr + 8 * c.scratchWords) := fun a h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only [BlockFromZredMem.tbMem, BlockFromZredMem.zColPtr, BlockFromZredMem.tbScrPtr, BlockFromZredCfg.offZCol, BlockFromZredCfg.offTbScr, BlockFromZredCfg.scratchWords] at * <;> exact ⟨by omega, by omega⟩
  have ui5 : FZInv c m s0 a5 := ui2.preserve ctx ((MemExcept.of_mem_eq hma4 _).trans (hmod5.mono htb_in_scr))
    (fun _ ⟨h1, h2⟩ => Or.inr (Or.inr ⟨by dsimp only [BlockFromZredMem.zColPtr, BlockFromZredCfg.offZCol] at h1; omega, h2⟩))
    (fun idx hidx ⟨h1, _⟩ => by dsimp only [BlockFromZredMem.zColPtr, BlockFromZredCfg.offZCol] at h1; omega)
    (fun r hr h1 _ _ => (hcs5 r hr).trans ((g4 r h1).trans (g3 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))))
  have hj5 : a5.getReg .x21 = BitVec.ofNat 64 j := (hcs5 .x21 (by decide)).trans ((g4 .x21 (by decide)).trans ((g3 .x21 (by decide)).trans hj2'))
  obtain ⟨b0, t0, q0, mb0, w0, f0⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_calls (k := 2) (by decide) rfl (by omega) pa5) pa5 (by decide)
  obtain ⟨b1, t1, q1, mb1, w1, f1⟩ := step_ld_off (i := 8) (fetch_sub ctx.sl_calls (k := 3) (by decide) rfl (by omega) q0) q0 ctx.hm.hdesc (by decide) ((f0 .x8 (by decide)).trans ui5.hs0) (by decide) (by decide)
  obtain ⟨b2, t2, q2, mb2, w2, f2⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_calls (k := 4) (by decide) rfl (by omega) q1) q1 (by decide)
  obtain ⟨b3, t3, q3, mb3, w3, f3⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_calls (k := 5) (by decide) rfl (by omega) q2) q2 (by decide)
  obtain ⟨b4, t4, q4, mb4, w4, f4⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_calls (k := 6) (by decide) rfl (by omega) q3) q3 (by decide)
  obtain ⟨b5, t5, q5, mb5, w5, f5⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_calls (k := 7) (by decide) rfl (by omega) q4) q4 (by decide) ((f4 .x9 (by decide)).trans ((f3 .x9 (by decide)).trans ((f2 .x9 (by decide)).trans ((f1 .x9 (by decide)).trans ((f0 .x9 (by decide)).trans ui5.hs1))))) (by decide)
  obtain ⟨b6, t6, q6, mb6, w6, f6⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_calls (k := 8) (by decide) rfl (by omega) q5) q5 (blPcAtJl base (by omega) (by decide) (by decide)) (by decide)
  have hmb6 : b6.mem = a5.mem := mb6.trans (mb5.trans (mb4.trans (mb3.trans (mb2.trans (mb1.trans mb0)))))
  have hU_b6 : readUnitUpperH16Mat b6 m.u_ptr c.k = U := by
    ext r l; simp only [U, readUnitUpperH16Mat, Matrix.of_apply]
    split_ifs with heq hlt
    · rfl
    · unfold getH16; congr 1
      have hidx := colUpperIdx_lt hlt l.isLt
      have ha64 : m.u_ptr + 2 * colUpperIdx r.val l.val < 2 ^ 64 := by have := ctx.hm.hu.lt_pow64; unfold halfWordsFor at this; omega
      rw [show rdH b6 _ = rdH a5 _ by unfold rdH MachineState.getHalfword MachineState.getMem; rw [hmb6]]
      exact blRdHOfMemExcept ui5.hmod ha64 (by
        have hu8 := ctx.hm.hu.1
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rcases ctx.hm.hd_v_u with h | h <;> dsimp only [halfWordsFor] at * <;> omega
        · rcases ctx.hm.hd_w_u with h | h <;> dsimp only [halfWordsFor] at * <;> omega
        · rcases ctx.hm.hd_s_u with h | h <;> dsimp only [halfWordsFor] at * <;> omega)
    · rfl
  have hz_b6 : readVecS b6 (m.zColPtr c) c.L_z c.k = fun i => V i ⟨j, hj⟩ := by
    funext i; unfold readVecS
    rw [show getS b6 (m.zColPtr c + 8 * c.L_z * i.val) c.L_z = getS a5 ((m.tbMem c).zVecEntry c.tbCfg i.val) c.L_z by
          dsimp only [BlockFromZredMem.tbMem, TriBacksubMem.zVecEntry]; rw [show 8 * c.L_z * i.val = 8 * (i.val * c.L_z) by ring]; exact getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb6], hzcol i.val i.isLt]
    simp only [z_ex, dite_eq_left i.isLt]
  have hno_ovf_j : ∀ r : Fin c.k, -(2 ^ (64 * c.L_z - 1) : Int) ≤ (U *ᵥ (fun i => V i ⟨j, hj⟩)) r ∧ (U *ᵥ (fun i => V i ⟨j, hj⟩)) r < (2 ^ (64 * c.L_z - 1) : Int) := fun r => by
    have hcol := congrFun (dualBlockWdual_col_eq U V ⟨j, hj⟩) (Fin.rev r); dsimp only [revVec] at hcol; rw [Fin.rev_rev] at hcol; rw [← hcol]; exact hW_fit (Fin.rev r)
  have hy_buf : BufOk regions image (m.yColPtr c) (c.k * c.L_z) true := ctx.hm.hscr.sub (by dsimp only [BlockFromZredCfg.scratchWords, BlockFromZredCfg.offTbScr, BlockFromZredCfg.offYCol]; omega)
  have hz_buf : BufOk regions image (m.zColPtr c) (c.k * c.L_z) false := (ctx.hm.hscr.sub (by dsimp only [BlockFromZredCfg.scratchWords, BlockFromZredCfg.offTbScr, BlockFromZredCfg.offZCol]; omega)).toRead
  have hls_buf : BufOk regions image m.liftSavePtr 9 true := ctx.hm.hscr.sub (by dsimp only [BlockFromZredCfg.scratchWords, BlockFromZredCfg.offTbScr]; omega)
  obtain ⟨b7, r7, qb7, hcs7, hm7, hycol⟩ := dualLiftModeB_spec (ret := base + 68) ctx.sl_lift hy_buf ctx.hm.hu hz_buf hls_buf
    (Or.inr (by dsimp only [BlockFromZredMem.yColPtr, BlockFromZredMem.zColPtr, BlockFromZredCfg.offYCol, BlockFromZredCfg.offZCol]; omega))
    (by rcases ctx.hm.hd_s_u with h | h <;> [left; right] <;> dsimp only [BlockFromZredMem.yColPtr, BlockFromZredCfg.offYCol, BlockFromZredCfg.offTbScr] at * <;> omega)
    (Or.inr (by dsimp only [BlockFromZredMem.yColPtr, BlockFromZredMem.liftSavePtr, BlockFromZredCfg.offYCol]; omega))
    (Or.inr (by dsimp only [BlockFromZredMem.zColPtr, BlockFromZredMem.liftSavePtr, BlockFromZredCfg.offZCol]; omega))
    (by rcases ctx.hm.hd_s_u with h | h <;> [right; left] <;> dsimp only [BlockFromZredMem.liftSavePtr, BlockFromZredCfg.offTbScr] at * <;> omega)
    ctx.hc.hk_pos ctx.hc.hLz_pos hkz61 (blRetLt ctx.hbase (by decide)) (by rw [Nat.add_assoc]; exact blRetLt ctx.hbase (n := fzOffLift + 50) (by decide))
    (by rw [hU_b6, hz_b6]; exact hno_ovf_j) q6 (by rw [w6])
    ((f6 .x10 (by decide)).trans ((f5 .x10 (by decide)).trans ((f4 .x10 (by decide)).trans ((f3 .x10 (by decide)).trans ((f2 .x10 (by decide)).trans ((f1 .x10 (by decide)).trans (w0.trans ui5.hs11)))))))
    (by rw [f6 .x11 (by decide), f5 .x11 (by decide), f4 .x11 (by decide), f3 .x11 (by decide), f2 .x11 (by decide), w1, show rdW b0 _ = rdW a5 _ by unfold rdW MachineState.getMem; rw [mb0], ui5.desc_rdW ctx (by decide)]; exact ctx.hdesc.2.2.2.2.2.2.2.2.1)
    ((f6 .x12 (by decide)).trans ((f5 .x12 (by decide)).trans ((f4 .x12 (by decide)).trans ((f3 .x12 (by decide)).trans (w2.trans ((f1 .x26 (by decide)).trans ((f0 .x26 (by decide)).trans ui5.hs10)))))))
    ((f6 .x13 (by decide)).trans ((f5 .x13 (by decide)).trans ((f4 .x13 (by decide)).trans (w3.trans ((f2 .x18 (by decide)).trans ((f1 .x18 (by decide)).trans ((f0 .x18 (by decide)).trans ui5.hs2)))))))
    ((f6 .x14 (by decide)).trans ((f5 .x14 (by decide)).trans (w4.trans ((f3 .x20 (by decide)).trans ((f2 .x20 (by decide)).trans ((f1 .x20 (by decide)).trans ((f0 .x20 (by decide)).trans ui5.hs4)))))))
    ((f6 .x15 (by decide)).trans w5)
  rw [hU_b6, hz_b6] at hycol
  have hm7_ex : MemExcept a5 b7 (fun a => InRange a (m.yColPtr c) (m.yColPtr c + 8 * (c.k * c.L_z)) ∨ InRange a m.liftSavePtr (m.liftSavePtr + 72)) :=
    (MemExcept.of_mem_eq hmb6 _).trans fun a ha hnot => hm7 a ha
      (by by_cases h : a < m.yColPtr c; exact Or.inl h; right; by_contra h2; exact hnot (Or.inl ⟨by omega, by omega⟩))
      (by by_cases h : a < m.liftSavePtr; exact Or.inl h; right; by_contra h2; exact hnot (Or.inr ⟨by omega, by omega⟩))
  have ui7 : FZInv c m s0 b7 := ui5.preserve ctx hm7_ex
    (fun _ h => Or.inr (Or.inr (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only [BlockFromZredMem.yColPtr, BlockFromZredMem.liftSavePtr, BlockFromZredCfg.offYCol, BlockFromZredCfg.scratchWords, BlockFromZredCfg.offTbScr] at * <;> exact ⟨by omega, by omega⟩)))
    (fun idx hidx h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp only [BlockFromZredMem.yColPtr, BlockFromZredMem.liftSavePtr, BlockFromZredCfg.offYCol] at h1 <;> omega)
    (fun r hr h1 _ _ => (hcs7 r hr).trans ((f6 r h1).trans ((f5 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans ((f4 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans ((f3 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans ((f2 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans ((f1 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (f0 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)))))))))
  have hj7 : b7.getReg .x21 = BitVec.ofNat 64 j := (hcs7 .x21 (by decide)).trans ((f6 .x21 (by decide)).trans ((f5 .x21 (by decide)).trans ((f4 .x21 (by decide)).trans ((f3 .x21 (by decide)).trans ((f2 .x21 (by decide)).trans ((f1 .x21 (by decide)).trans ((f0 .x21 (by decide)).trans hj5)))))))
  obtain ⟨c0, s0', q0', mc0, v0', f0'⟩ := step_li12_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 0) (by decide) rfl (by omega) qb7) qb7 (by decide)
  rw [sext12_zero] at v0'
  have ui7' : FZInv c m s0 c0 := ui7.preserve ctx (MemExcept.of_mem_eq mc0 _) (fun _ h => False.elim h) (fun _ _ h => h) (fun r _ _ _ h22 => f0' r h22)
  obtain ⟨c1, rsc, pc1, uic1, hjc1, _, hcur, hprsc⟩ := fz_scatter_loop ctx ui7' hj q0' ((f0' .x21 (by decide)).trans hj7) v0'
  obtain ⟨c2, s2', pc2, mc2, vc2, fc2⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 26) (by decide) rfl (by omega) pc1) pc1 (by decide) hjc1 (by decide)
  obtain ⟨c3, s3', pc3, mc3, fc3⟩ := step_j_ex (regions := regions) (fetch_sub ctx.sl_scat (k := 27) (by decide) rfl (by omega) pc2) pc2 (blPcAtJl base (by omega) (by decide) (by decide))
  have hmc3 : c3.mem = c1.mem := mc3.trans mc2
  have hrun := (((((((GuardedRunsLe.of_exact (r0.thenDo r1)).thenDo r2).thenDo (GuardedRunsLe.of_exact (r3.thenDo r4))).thenDo r5).thenDo
    (GuardedRunsLe.of_exact ((((((t0.thenDo t1).thenDo t2).thenDo t3).thenDo t4).thenDo t5).thenDo t6))).thenDo r7).thenDo
    (GuardedRunsLe.of_exact s0')).thenDo rsc |>.thenDo (GuardedRunsLe.of_exact (s2'.thenDo s3'))
  refine ⟨c3, hrun.mono (by unfold fzColCyc; nlinarith) (by unfold fzColCyc; nlinarith), pc3,
    uic1.preserve ctx (MemExcept.of_mem_eq hmc3 _) (fun _ h => False.elim h) (fun _ _ h => h) (fun r _ _ h21 _ => (fc3 r).trans (fc2 r h21)),
    (fc3 .x21).trans vc2, fun i j' hj' => ?_⟩
  by_cases hjj : j'.val = j
  · have hj_eq : j' = ⟨j, hj⟩ := Fin.ext hjj; subst hj_eq
    constructor
    · rw [show getS c3 (m.vOutEntry c i.val j) c.L_z = getS c1 (m.vOutEntry c i.val j) c.L_z from getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc3],
          (hcur i.val i.isLt).1, show getS c0 _ _ = getS b7 _ _ from getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [mc0]]
      have hz_eq : getS b7 (m.zColPtr c + 8 * (i.val * c.L_z)) c.L_z = getS a5 ((m.tbMem c).zVecEntry c.tbCfg i.val) c.L_z :=
        getS_congr_ptr fun w hw => hm7_ex.rdW_eq (by have := hz_buf.lt_pow64; have : (i.val + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right c.L_z i.isLt; rw [Nat.succ_mul] at this; omega) (by
          have : (i.val + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right c.L_z i.isLt; rw [Nat.succ_mul] at this
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp only [BlockFromZredMem.zColPtr, BlockFromZredMem.yColPtr, BlockFromZredMem.liftSavePtr, BlockFromZredCfg.offZCol, BlockFromZredCfg.offYCol] at * <;> omega)
      rw [hz_eq, hzcol i.val i.isLt]; simp only [z_ex, dite_eq_left i.isLt]
    · rw [show getS c3 (m.wDualEntry c i.val j) c.L_z = getS c1 (m.wDualEntry c i.val j) c.L_z from getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc3],
          (hcur i.val i.isLt).2, show getS c0 _ _ = getS b7 _ _ from getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [mc0]]
      have hy_i := congrFun hycol i; unfold readVecS at hy_i
      rw [show 8 * (i.val * c.L_z) = 8 * c.L_z * i.val by ring, hy_i, ← congrFun (dualBlockWdual_col_eq U V ⟨j, hj⟩) i]
  · have hj'_lt : j'.val < j := by omega
    have hlt_ij' : (i.val * c.k + j'.val + 1) * c.L_z ≤ c.k * c.k * c.L_z := Nat.mul_le_mul_right c.L_z (by have : (i.val + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k i.isLt; rw [Nat.succ_mul] at this; omega)
    rw [Nat.succ_mul] at hlt_ij'
    have hscr_disj : ∀ a, a < 2 ^ 64 → ¬InRange a m.scratch_ptr (m.scratch_ptr + 8 * c.scratchWords) → rdW c0 a = rdW u a := fun a ha hnot => by
      rw [show rdW c0 a = rdW b7 a by unfold rdW MachineState.getMem; rw [mc0],
          hm7_ex.rdW_eq ha (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> apply hnot <;> dsimp only [BlockFromZredMem.yColPtr, BlockFromZredMem.liftSavePtr, BlockFromZredCfg.offYCol, BlockFromZredCfg.scratchWords, BlockFromZredCfg.offTbScr] at * <;> exact ⟨by omega, by omega⟩),
          (hmod5.mono htb_in_scr).rdW_eq ha (by rintro ⟨h1, h2⟩; apply hnot; dsimp only [BlockFromZredMem.zColPtr, BlockFromZredCfg.offZCol] at h1; exact ⟨by omega, h2⟩),
          show rdW a4 a = rdW a2 a by unfold rdW MachineState.getMem; rw [hma4],
          hm2 a ha (by by_contra hn; apply hnot; dsimp only [BlockFromZredMem.vColPtr, BlockFromZredCfg.scratchWords, BlockFromZredCfg.offTbScr] at *; exact ⟨by omega, by omega⟩)]
      unfold rdW MachineState.getMem; rw [ma1, ma0]
    exact ⟨(getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc3]).trans ((hprsc i.val i.isLt j'.val hj'_lt).1.trans
             ((getS_congr_ptr fun w hw => hscr_disj _ (by have := ctx.hm.hvout.lt_pow64; dsimp only [BlockFromZredMem.vOutEntry]; omega) (by rintro ⟨h1, h2⟩; rcases ctx.hm.hd_vs with h | h <;> dsimp only [BlockFromZredMem.vOutEntry] at * <;> omega)).trans (hprev i j' hj'_lt).1)),
           (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc3]).trans ((hprsc i.val i.isLt j'.val hj'_lt).2.trans
             ((getS_congr_ptr fun w hw => hscr_disj _ (by have := ctx.hm.hwd.lt_pow64; dsimp only [BlockFromZredMem.wDualEntry]; omega) (by rintro ⟨h1, h2⟩; rcases ctx.hm.hd_ws with h | h <;> dsimp only [BlockFromZredMem.wDualEntry] at * <;> omega)).trans (hprev i j' hj'_lt).2))⟩

/-- **Master Relocatable Spec for `dualBlockLiftFromZredCode` (611 instrs):**
Given upper-triangular `Z'` (positive diagonal), reduced basis `Z'_red = Z' * V` (`V : IntMat k`),
and compact `int16_t` `U ∈ SL_k(ℤ)`:
- Recovers `readRowMajorIntMat sf m.v_out_ptr c.L_z c.k = V` via `triBacksubCode`,
- Computes `readRowMajorIntMat sf m.w_dual_ptr c.L_z c.k = dualBlockWdual U V` via `dualLiftModeBCode`,
- Preserves **`IsFullCalleeSaved`** (`sp` + all 13 `IsCalleeSaved`), zero stack, strict `MemExcept`! -/
theorem dualBlockLiftFromZred_spec {regions : MemoryRegions} {image : Image}
    {base ret : Nat} {c : BlockFromZredCfg} {m : BlockFromZredMem} {s0 : State}
    (hslice : SliceAt image base dualBlockLiftFromZredCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hdesc : m.DescMatches c s0)
    (hbase : 0x1000 + 4 * (base + dualBlockLiftFromZredCode.length) < 2 ^ 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64) (hpc : s0.pc = pcAt base)
    (hra : s0.getReg .x1 = pcAt ret) (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (V : IntMat c.k)
    (hZtri : (readRowMajorIntMat s0 m.z_mat_ptr c.L_Z c.k).IsUpperTriangular)
    (hZpos : ∀ i : Fin c.k, 0 < readRowMajorIntMat s0 m.z_mat_ptr c.L_Z c.k i i)
    (hZred : readRowMajorIntMat s0 m.z_mat_ptr c.L_Z c.k * V = readRowMajorIntMat s0 m.z_red_ptr c.L_v c.k)
    (hfit_rhs : ∀ j : Fin c.k, ∀ i < c.k, ∀ m' ≤ c.k - (i + 1),
      let rem := getS s0 (m.zRedEntry c i j.val) c.L_v -
        ∑ t ∈ Finset.range m', getS s0 (m.zMatEntry c i (i + 1 + t)) c.L_Z * (if h : i + 1 + t < c.k then V ⟨i + 1 + t, h⟩ j else 0);
      -(2 ^ (64 * c.L_acc - 1) : Int) < rem ∧ rem < (2 ^ (64 * c.L_acc - 1) : Int))
    (hV_fit : ∀ i j : Fin c.k, -(2 ^ (64 * c.L_z - 1) : Int) ≤ V i j ∧ V i j < (2 ^ (64 * c.L_z - 1) : Int))
    (hW_fit : ∀ i j : Fin c.k,
      -(2 ^ (64 * c.L_z - 1) : Int) ≤ dualBlockWdual (readUnitUpperH16Mat s0 m.u_ptr c.k) V i j ∧
      dualBlockWdual (readUnitUpperH16Mat s0 m.u_ptr c.k) V i j < (2 ^ (64 * c.L_z - 1) : Int)) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (fzTotalCyc c) (fzTotalCyc c) ∧
      sf.pc = pcAt ret ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      readRowMajorIntMat sf m.v_out_ptr c.L_z c.k = V ∧
      readRowMajorIntMat sf m.w_dual_ptr c.L_z c.k =
        dualBlockWdual (readUnitUpperH16Mat s0 m.u_ptr c.k) V := by
  have ctx : FZCtx regions image base c m s0 := ⟨hslice, hc, hm, hdesc, by rw [dualBlockLiftFromZredCode_length] at hbase; exact hbase⟩
  obtain ⟨p1, rp1, hp1, h8_1, h9_1, hm1, hsave1⟩ := fz_prologue_p1 ctx hpc hx10
  obtain ⟨p2, rp2, hp2, inv2, hj2⟩ := fz_prologue_p2 ctx hp1 h8_1 h9_1 hm1 hsave1
  let OuterInv : Nat → State → Prop := fun j u =>
    u.pc = pcAt (base + 43) ∧ FZInv c m s0 u ∧ u.getReg .x21 = BitVec.ofNat 64 j ∧
    ∀ i j' : Fin c.k, j'.val < j →
      getS u (m.vOutEntry c i.val j'.val) c.L_z = V i j' ∧
      getS u (m.wDualEntry c i.val j'.val) c.L_z = dualBlockWdual (readUnitUpperH16Mat s0 m.u_ptr c.k) V i j'
  have hcol_step : ∀ j u, j < c.k → OuterInv j u →
      ∃ u', GuardedRunsLe regions image u u' (fzColCyc c) (fzColCyc c) ∧ True ∧ OuterInv (j + 1) u' := fun j u hj ⟨hp, ui, hj_u, hprev⟩ => by
    obtain ⟨u', ru', hp', ui', hj', hdone'⟩ := fz_col_step ctx ui V hj hp hj_u hZtri hZpos hZred
      (hfit_rhs ⟨j, hj⟩) (fun i => hV_fit i ⟨j, hj⟩) (fun i => hW_fit i ⟨j, hj⟩) hprev
    exact ⟨u', ru', trivial, hp', ui', hj', hdone'⟩
  obtain ⟨pf, rloop, _, hpf, invf, hjf, hdone⟩ :=
    GuardedRunsLe.loop_up (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) c.k hcol_step
      ⟨hp2, inv2, hj2, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  have hge_k : (pf.getReg .x18).toNat ≤ (pf.getReg .x21).toNat := by rw [hjf, invf.hs2]
  obtain ⟨e0, re0, pe0, me0, ge0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_sub ctx.sl_ext (k := 0) (by decide) rfl (by omega) hpf) hpf hge_k (blPcAtBr base (by omega) (by decide) (by decide))
  obtain ⟨sf, repi, psf, msf, hcs_sf⟩ := blEpilogue14_spec ctx.sl_epi hm.hscr.toRead
    (by unfold BlockFromZredCfg.scratchWords BlockFromZredCfg.offTbScr; omega) hret pe0 ((ge0 .x9).trans invf.hs1)
    (fun j hj => by rw [show rdW e0 _ = rdW pf _ by unfold rdW MachineState.getMem; rw [me0]]; exact invf.hsave j hj) hra
  have hrun := (((GuardedRunsLe.of_exact (rp1.thenDo rp2)).thenDo rloop).thenDo (GuardedRunsLe.of_exact re0)).thenDo (GuardedRunsLe.of_exact repi)
  refine ⟨sf, hrun.mono (by unfold fzTotalCyc; omega) (by unfold fzTotalCyc; omega), psf, hcs_sf,
    invf.hmod.trans (MemExcept.of_mem_eq (msf.trans me0) _), ?_, ?_⟩
  · ext i j; simp only [readRowMajorIntMat, Matrix.of_apply]
    exact (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [msf, me0]; rfl).trans (hdone i j j.isLt).1
  · ext i j; simp only [readRowMajorIntMat, Matrix.of_apply]
    exact (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [msf, me0]; rfl).trans (hdone i j j.isLt).2

end Compressor.Adapters
