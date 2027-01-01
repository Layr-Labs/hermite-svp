import Submission.Compressor.Dual.Lift
import Submission.Compressor.Common.BigIntMul

/-!
# Mode A Ambient Dual Matrix-Vector Recovery `y = Zᵀ u` (`Compressor.Dual.LiftMatVec`)

Relocatable RV64IM implementation and verification of `dualMatVecZTCode` (177 instructions):
- Reads upper-triangular `L`-limb signed integer matrix `Z` in the exact row-major `k × k`
  output layout of shared `Compressor.Primal.CompRound` (`Z_ptr + 8 * ((i * k + j) * L)`)
  and `L`-limb signed ambient dual vector `u` (`u_ptr + 8 * (i * L)`).
- Computes exact `2 * L`-limb signed integer vector `y = Zᵀ u` (`y[j] = ∑_{i=0}^{j} Z[i,j] * u[i]`),
  reusing `biZeroCode`, `biMulSCode`, and `biAddCode` from `Compressor.Common`.
- Exploits upper-triangularity of `Z` (`k*(k+1)/2` products), touches ONLY
  `y_ptr`, `prod_ptr`, and 10-dword `regSave`, and preserves `IsCalleeSaved`.
-/

namespace Compressor.Dual

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Matrix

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

private theorem save10_addr {reg : BitVec 64} {base : Nat} (m : Nat)
    (hreg : reg = BitVec.ofNat 64 base) (hm : m < 10) :
    reg + signExtend12 (BitVec.ofNat 12 (8 * m)) = BitVec.ofNat 64 (base + 8 * m) := by
  rw [hreg, sext12_ofNat (by omega), bv64_add]

/-- Read dense row-major `k × k` signed integer matrix (`L` limbs/entry), matching
`Compressor.Primal.CompRoundMem.zEntry` (`ptr + 8 * ((i * k + j) * L)`). -/
def readRowMajorIntMat (s : State) (ptr L k : Nat) : IntMat k :=
  Matrix.of fun i j => getS s (ptr + 8 * ((i.val * k + j.val) * L)) L

-- =====================================================================
-- Section 1: `dualMatVecZTCode` (177 Instructions)
-- =====================================================================

/-- Main driver of `dualMatVecZTCode` (59 instrs, indices `0..58`):
calls `biZeroCode` at `+59`, `biMulSCode` at `+67`, `biAddCode` at `+158`. -/
def dualMatVecZTMain : List Instruction :=
  [ .base (.SD   .x16 .x1  (0 : BitVec 12))          -- 0:  regSave[0] = ra
  , .base (.SD   .x16 .x8  (8 : BitVec 12))          -- 1:  regSave[1] = s0
  , .base (.SD   .x16 .x9  (16 : BitVec 12))         -- 2:  regSave[2] = s1
  , .base (.SD   .x16 .x18 (24 : BitVec 12))         -- 3:  regSave[3] = s2
  , .base (.SD   .x16 .x19 (32 : BitVec 12))         -- 4:  regSave[4] = s3
  , .base (.SD   .x16 .x20 (40 : BitVec 12))         -- 5:  regSave[5] = s4
  , .base (.SD   .x16 .x21 (48 : BitVec 12))         -- 6:  regSave[6] = s5
  , .base (.SD   .x16 .x22 (56 : BitVec 12))         -- 7:  regSave[7] = s6
  , .base (.SD   .x16 .x23 (64 : BitVec 12))         -- 8:  regSave[8] = s7
  , .base (.SD   .x16 .x24 (72 : BitVec 12))         -- 9:  regSave[9] = s8
  , .base (.ADDI .x8  .x16 (0 : BitVec 12))          -- 10: s0 = regSave
  , .base (.ADDI .x9  .x10 (0 : BitVec 12))          -- 11: s1 = y_ptr
  , .base (.ADDI .x18 .x11 (0 : BitVec 12))          -- 12: s2 = Z_ptr
  , .base (.ADDI .x19 .x12 (0 : BitVec 12))          -- 13: s3 = u_ptr
  , .base (.ADDI .x20 .x13 (0 : BitVec 12))          -- 14: s4 = k
  , .base (.ADDI .x21 .x14 (0 : BitVec 12))          -- 15: s5 = L
  , .base (.ADDI .x22 .x15 (0 : BitVec 12))          -- 16: s6 = prod_ptr
  , .base (.ADDI .x23 .x0  (0 : BitVec 12))          -- 17: s7 = j = 0
  -- Outer loop j = 0..k-1
  , .base (.BGEU .x23 .x20 (relBranchOff 18 48))     -- 18: if j >= k goto 48 (epilogue)
  , .base (.SLLI .x11 .x21 (1 : BitVec 6))           -- 19: a1 = 2 * L
  , .base (.MUL  .x5  .x23 .x11)                     -- 20: j * (2 * L)
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))           -- 21: 8 * j * (2 * L)
  , .base (.ADD  .x10 .x9  .x5)                      -- 22: a0 = y_ptr + 8 * (2*L) * j
  , .base (.JAL  .x1  (relJalOff 23 59))             -- 23: call biZeroCode (+59)
  , .base (.ADDI .x24 .x0  (0 : BitVec 12))          -- 24: s8 = i = 0
  -- Inner loop i = 0..j
  , .base (.BLTU .x23 .x24 (relBranchOff 25 46))     -- 25: if j < i goto 46 (j++)
  , .base (.ADDI .x10 .x22 (0 : BitVec 12))          -- 26: dst = prod_ptr
  , .base (.MUL  .x5  .x24 .x20)                     -- 27: i * k
  , .base (.ADD  .x5  .x5  .x23)                     -- 28: i * k + j
  , .base (.MUL  .x5  .x5  .x21)                     -- 29: (i * k + j) * L
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))           -- 30: 8 * (i * k + j) * L
  , .base (.ADD  .x11 .x18 .x5)                      -- 31: pa = Z_ptr + 8 * ((i*k + j)*L)
  , .base (.MUL  .x6  .x24 .x21)                     -- 32: i * L
  , .base (.SLLI .x6  .x6  (3 : BitVec 6))           -- 33: 8 * i * L
  , .base (.ADD  .x12 .x19 .x6)                      -- 34: pb = u_ptr + 8 * i * L
  , .base (.ADDI .x13 .x21 (0 : BitVec 12))          -- 35: L
  , .base (.JAL  .x1  (relJalOff 36 67))             -- 36: call biMulSCode (+67)
  , .base (.SLLI .x13 .x21 (1 : BitVec 6))           -- 37: 2 * L
  , .base (.MUL  .x5  .x23 .x13)                     -- 38: j * (2 * L)
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))           -- 39: 8 * j * (2 * L)
  , .base (.ADD  .x10 .x9  .x5)                      -- 40: dst = y[j]
  , .base (.ADDI .x11 .x10 (0 : BitVec 12))          -- 41: pa = y[j]
  , .base (.ADDI .x12 .x22 (0 : BitVec 12))          -- 42: pb = prod_ptr
  , .base (.JAL  .x1  (relJalOff 43 158))            -- 43: call biAddCode (+158)
  , .base (.ADDI .x24 .x24 (1 : BitVec 12))          -- 44: i++
  , .base (.JAL  .x0  (relJalOff 45 25))             -- 45: goto 25
  , .base (.ADDI .x23 .x23 (1 : BitVec 12))          -- 46: j++
  , .base (.JAL  .x0  (relJalOff 47 18))             -- 47: goto 18
  -- Epilogue (48..58, 11 instrs)
  , .base (.LD   .x1  .x8  (0 : BitVec 12))          -- 48: restore ra
  , .base (.LD   .x9  .x8  (16 : BitVec 12))         -- 49: restore s1
  , .base (.LD   .x18 .x8  (24 : BitVec 12))         -- 50: restore s2
  , .base (.LD   .x19 .x8  (32 : BitVec 12))         -- 51: restore s3
  , .base (.LD   .x20 .x8  (40 : BitVec 12))         -- 52: restore s4
  , .base (.LD   .x21 .x8  (48 : BitVec 12))         -- 53: restore s5
  , .base (.LD   .x22 .x8  (56 : BitVec 12))         -- 54: restore s6
  , .base (.LD   .x23 .x8  (64 : BitVec 12))         -- 55: restore s7
  , .base (.LD   .x24 .x8  (72 : BitVec 12))         -- 56: restore s8
  , .base (.LD   .x8  .x8  (8 : BitVec 12))          -- 57: restore s0 LAST
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 58: ret
  ]

/-- Full relocatable Mode A `y = Zᵀ u` matvec (177 instructions):
`dualMatVecZTMain` (59) + `biZeroCode` (8) + `biMulSCode` (91) + `biAddCode` (19).
Args: `x10 = y_ptr` (`k * (2*L)` limbs), `x11 = Z_ptr` (`k * k * L` limbs),
`x12 = u_ptr` (`k * L` limbs), `x13 = k`, `x14 = L`, `x15 = prod_ptr` (`2*L` limbs),
`x16 = regSave` (10 dwords). -/
def dualMatVecZTCode : List Instruction :=
  dualMatVecZTMain ++ biZeroCode ++ biMulSCode ++ biAddCode

private theorem dualMatVecZTMain_len : dualMatVecZTMain.length = 59 := rfl
private theorem biZero_len : biZeroCode.length = 8 := rfl
private theorem biMulS_len : biMulSCode.length = 91 := rfl
private theorem biAdd_len : biAddCode.length = 19 := rfl

theorem dualMatVecZTMain_encodable : dualMatVecZTMain.all isEncodable = true := by decide
theorem dualMatVecZTCode_length : dualMatVecZTCode.length = 177 := by
  unfold dualMatVecZTCode
  rw [List.length_append, List.length_append, List.length_append,
      dualMatVecZTMain_len, biZero_len, biMulS_len, biAdd_len]
theorem dualMatVecZTCode_encodable : dualMatVecZTCode.all isEncodable = true := by
  unfold dualMatVecZTCode
  simp only [List.all_append, dualMatVecZTMain_encodable, biZeroCode_encodable,
    biMulSCode_encodable, biAddCode_encodable, Bool.and_self]

-- =====================================================================
-- Section 2: Partial Sum Helpers & Prologue/Epilogue Specs
-- =====================================================================

/-- Partial inner-loop sum `∑_{i < i_lim} Z[i, j] * u[i]`. -/
def matVecZTPartialSum {k : Nat} (Z : IntMat k) (u : IntVec k) (j : Fin k) (i_lim : Nat) : Int :=
  ∑ i ∈ Finset.range i_lim, if h : i < k then Z ⟨i, h⟩ j * u ⟨i, h⟩ else 0

private theorem matVecZTPartialSum_zero {k : Nat} (Z : IntMat k) (u : IntVec k) (j : Fin k) :
    matVecZTPartialSum Z u j 0 = 0 := by
  unfold matVecZTPartialSum; simp only [Finset.range_zero, Finset.sum_empty]

private theorem matVecZTPartialSum_succ {k : Nat} (Z : IntMat k) (u : IntVec k) (j : Fin k)
    {i : Nat} (hi : i < k) :
    matVecZTPartialSum Z u j (i + 1) = matVecZTPartialSum Z u j i + Z ⟨i, hi⟩ j * u ⟨i, hi⟩ := by
  unfold matVecZTPartialSum
  rw [Finset.sum_range_succ]; simp only [hi, ↓reduceDIte]

private theorem matVecZTPartialSum_full {k : Nat} {Z : IntMat k} (hZ : Z.IsUpperTriangular)
    (u : IntVec k) (j : Fin k) :
    matVecZTPartialSum Z u j (j.val + 1) = (Zᵀ *ᵥ u) j := by
  unfold matVecZTPartialSum
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∑ i : Fin k, Zᵀ j i * u i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val + 1), Z i j * u i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => i.val < j.val + 1)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬i.val < j.val + 1), Zᵀ j i * u i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hgt : j.val < i.val := by have := (Finset.mem_filter.mp hi).2; omega
      simp only [Matrix.transpose_apply, hZ hgt, zero_mul]
    rw [hzero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by simp only [Matrix.transpose_apply]
  rw [hsplit]
  refine Finset.sum_bij (fun x hx => ⟨x, by have := Finset.mem_range.mp hx; omega⟩) ?_ ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Finset.mem_range.mp hx
  · intro x1 _ x2 _ h; exact congrArg Fin.val h
  · intro i hi
    refine ⟨i.val, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, rfl⟩
  · intro x hx
    have hxk : x < k := by have := Finset.mem_range.mp hx; omega
    simp only [hxk, ↓reduceDIte]

private theorem dualMatVecZT_save {regions : MemoryRegions} {image : Image}
    {base y_ptr Z_ptr u_ptr k L prod_ptr regSave : Nat} {s : State}
    (hslice : SliceAt image base dualMatVecZTMain)
    (hsave : BufOk regions image regSave 10 true)
    (hpc : s.pc = pcAt base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 y_ptr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 Z_ptr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 u_ptr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 k)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 L)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 prod_ptr)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 regSave) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' 18 18 ∧
      s'.pc = pcAt (base + 18) ∧
      MemOnlyIn s s' regSave (regSave + 80) ∧
      rdW s' (regSave + 0) = s.getReg .x1 ∧ rdW s' (regSave + 8) = s.getReg .x8 ∧
      rdW s' (regSave + 16) = s.getReg .x9 ∧ rdW s' (regSave + 24) = s.getReg .x18 ∧
      rdW s' (regSave + 32) = s.getReg .x19 ∧ rdW s' (regSave + 40) = s.getReg .x20 ∧
      rdW s' (regSave + 48) = s.getReg .x21 ∧ rdW s' (regSave + 56) = s.getReg .x22 ∧
      rdW s' (regSave + 64) = s.getReg .x23 ∧ rdW s' (regSave + 72) = s.getReg .x24 ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x8 → r ≠ .x9 → r ≠ .x18 → r ≠ .x19 →
        r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → r ≠ .x24 → s'.getReg r = s.getReg r) ∧
      s'.getReg .x8 = BitVec.ofNat 64 regSave ∧ s'.getReg .x9 = BitVec.ofNat 64 y_ptr ∧
      s'.getReg .x18 = BitVec.ofNat 64 Z_ptr ∧ s'.getReg .x19 = BitVec.ofNat 64 u_ptr ∧
      s'.getReg .x20 = BitVec.ofNat 64 k ∧ s'.getReg .x21 = BitVec.ofNat 64 L ∧
      s'.getReg .x22 = BitVec.ofNat 64 prod_ptr ∧ s'.getReg .x23 = BitVec.ofNat 64 0 := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hw0, hf0, hr1⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 hsave (by decide) (save10_addr 0 hx16 (by decide))
  obtain ⟨s2, r2, hpc2, hw1, hf1, hr2⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 hsave (by decide) (save10_addr 1 ((hr1 .x16).trans hx16) (by decide))
  obtain ⟨s3, r3, hpc3, hw2, hf2, hr3⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 hsave (by decide) (save10_addr 2 ((hr2 .x16).trans ((hr1 .x16).trans hx16)) (by decide))
  obtain ⟨s4, r4, hpc4, hw3, hf3, hr4⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 hsave (by decide) (save10_addr 3 ((hr3 .x16).trans ((hr2 .x16).trans ((hr1 .x16).trans hx16))) (by decide))
  obtain ⟨s5, r5, hpc5, hw4, hf4, hr5⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4) hpc4 hsave (by decide) (save10_addr 4 ((hr4 .x16).trans ((hr3 .x16).trans ((hr2 .x16).trans ((hr1 .x16).trans hx16)))) (by decide))
  obtain ⟨s6, r6, hpc6, hw5, hf5, hr6⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc5) hpc5 hsave (by decide) (save10_addr 5 ((hr5 .x16).trans ((hr4 .x16).trans ((hr3 .x16).trans ((hr2 .x16).trans ((hr1 .x16).trans hx16))))) (by decide))
  obtain ⟨s7, r7, hpc7, hw6, hf6, hr7⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc6) hpc6 hsave (by decide) (save10_addr 6 ((hr6 .x16).trans ((hr5 .x16).trans ((hr4 .x16).trans ((hr3 .x16).trans ((hr2 .x16).trans ((hr1 .x16).trans hx16)))))) (by decide))
  obtain ⟨s8, r8, hpc8, hw7, hf7, hr8⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc7) hpc7 hsave (by decide) (save10_addr 7 ((hr7 .x16).trans ((hr6 .x16).trans ((hr5 .x16).trans ((hr4 .x16).trans ((hr3 .x16).trans ((hr2 .x16).trans ((hr1 .x16).trans hx16))))))) (by decide))
  obtain ⟨s9, r9, hpc9, hw8, hf8, hr9⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc8) hpc8 hsave (by decide) (save10_addr 8 ((hr8 .x16).trans ((hr7 .x16).trans ((hr6 .x16).trans ((hr5 .x16).trans ((hr4 .x16).trans ((hr3 .x16).trans ((hr2 .x16).trans ((hr1 .x16).trans hx16)))))))) (by decide))
  obtain ⟨s10, r10, hpc10, hw9, hf9, hr10⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc9) hpc9 hsave (by decide) (save10_addr 9 ((hr9 .x16).trans ((hr8 .x16).trans ((hr7 .x16).trans ((hr6 .x16).trans ((hr5 .x16).trans ((hr4 .x16).trans ((hr3 .x16).trans ((hr2 .x16).trans ((hr1 .x16).trans hx16))))))))) (by decide))
  have hr_s10 : ∀ r, s10.getReg r = s.getReg r := fun r =>
    (hr10 r).trans ((hr9 r).trans ((hr8 r).trans ((hr7 r).trans ((hr6 r).trans ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r)))))))))
  obtain ⟨s11, r11, hpc11, hm11, hx8_11, hr11⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc10) hpc10 (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx9_12, hr12⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc11) hpc11 (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx18_13, hr13⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpc12) hpc12 (by decide)
  obtain ⟨s14, r14, hpc14, hm14, hx19_14, hr14⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpc13) hpc13 (by decide)
  obtain ⟨s15, r15, hpc15, hm15, hx20_15, hr15⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc14) hpc14 (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx21_16, hr16⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpc15) hpc15 (by decide)
  obtain ⟨s17, r17, hpc17, hm17, hx22_17, hr17⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpc16) hpc16 (by decide)
  obtain ⟨s18, r18, hpc18, hm18, hx23_18, hr18⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpc17) hpc17 (by decide)
  rw [sext12_zero] at hx23_18
  have hm18_10 : s18.mem = s10.mem := hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans hm11))))))
  have hlt64 := hsave.lt_pow64
  have hmem : MemOnlyIn s s18 regSave (regSave + 80) := fun a ha hd => by
    rw [show rdW s18 a = rdW s10 a by unfold rdW MachineState.getMem; rw [hm18_10]]
    rw [hf9 a ha (by omega), hf8 a ha (by omega), hf7 a ha (by omega), hf6 a ha (by omega), hf5 a ha (by omega),
        hf4 a ha (by omega), hf3 a ha (by omega), hf2 a ha (by omega), hf1 a ha (by omega), hf0 a ha (by omega)]
  have hrun := (((((((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15).thenDo r16).thenDo r17).thenDo r18)
  refine ⟨s18, (GuardedRunsLe.of_exact hrun).mono (by omega) (by omega), hpc18, hmem,
    by rw [show rdW s18 _ = rdW s10 _ by unfold rdW MachineState.getMem; rw [hm18_10], hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), hf1 _ (by omega) (by omega)]; exact hw0,
    by rw [show rdW s18 _ = rdW s10 _ by unfold rdW MachineState.getMem; rw [hm18_10], hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), hw1]; exact hr1 .x8,
    by rw [show rdW s18 _ = rdW s10 _ by unfold rdW MachineState.getMem; rw [hm18_10], hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hw2]; exact (hr2 .x9).trans (hr1 .x9),
    by rw [show rdW s18 _ = rdW s10 _ by unfold rdW MachineState.getMem; rw [hm18_10], hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hw3]; exact (hr3 .x18).trans ((hr2 .x18).trans (hr1 .x18)),
    by rw [show rdW s18 _ = rdW s10 _ by unfold rdW MachineState.getMem; rw [hm18_10], hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hw4]; exact (hr4 .x19).trans ((hr3 .x19).trans ((hr2 .x19).trans (hr1 .x19))),
    by rw [show rdW s18 _ = rdW s10 _ by unfold rdW MachineState.getMem; rw [hm18_10], hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hw5]; exact (hr5 .x20).trans ((hr4 .x20).trans ((hr3 .x20).trans ((hr2 .x20).trans (hr1 .x20)))),
    by rw [show rdW s18 _ = rdW s10 _ by unfold rdW MachineState.getMem; rw [hm18_10], hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hw6]; exact (hr6 .x21).trans ((hr5 .x21).trans ((hr4 .x21).trans ((hr3 .x21).trans ((hr2 .x21).trans (hr1 .x21))))),
    by rw [show rdW s18 _ = rdW s10 _ by unfold rdW MachineState.getMem; rw [hm18_10], hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hw7]; exact (hr7 .x22).trans ((hr6 .x22).trans ((hr5 .x22).trans ((hr4 .x22).trans ((hr3 .x22).trans ((hr2 .x22).trans (hr1 .x22)))))),
    by rw [show rdW s18 _ = rdW s10 _ by unfold rdW MachineState.getMem; rw [hm18_10], hf9 _ (by omega) (by omega), hw8]; exact (hr8 .x23).trans ((hr7 .x23).trans ((hr6 .x23).trans ((hr5 .x23).trans ((hr4 .x23).trans ((hr3 .x23).trans ((hr2 .x23).trans (hr1 .x23))))))),
    by rw [show rdW s18 _ = rdW s10 _ by unfold rdW MachineState.getMem; rw [hm18_10], hw9]; exact (hr9 .x24).trans ((hr8 .x24).trans ((hr7 .x24).trans ((hr6 .x24).trans ((hr5 .x24).trans ((hr4 .x24).trans ((hr3 .x24).trans ((hr2 .x24).trans (hr1 .x24)))))))),
    fun r _ _ h8 h9 h18 h19 h20 h21 h22 h23 _ =>
      (hr18 r h23).trans ((hr17 r h22).trans ((hr16 r h21).trans ((hr15 r h20).trans
        ((hr14 r h19).trans ((hr13 r h18).trans ((hr12 r h9).trans ((hr11 r h8).trans (hr_s10 r)))))))),
    (hr18 .x8 (by decide)).trans ((hr17 .x8 (by decide)).trans ((hr16 .x8 (by decide)).trans ((hr15 .x8 (by decide)).trans ((hr14 .x8 (by decide)).trans ((hr13 .x8 (by decide)).trans ((hr12 .x8 (by decide)).trans (hx8_11.trans ((hr_s10 .x16).trans hx16)))))))),
    (hr18 .x9 (by decide)).trans ((hr17 .x9 (by decide)).trans ((hr16 .x9 (by decide)).trans ((hr15 .x9 (by decide)).trans ((hr14 .x9 (by decide)).trans ((hr13 .x9 (by decide)).trans (hx9_12.trans ((hr11 .x10 (by decide)).trans ((hr_s10 .x10).trans hx10)))))))),
    (hr18 .x18 (by decide)).trans ((hr17 .x18 (by decide)).trans ((hr16 .x18 (by decide)).trans ((hr15 .x18 (by decide)).trans ((hr14 .x18 (by decide)).trans (hx18_13.trans ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans ((hr_s10 .x11).trans hx11)))))))),
    (hr18 .x19 (by decide)).trans ((hr17 .x19 (by decide)).trans ((hr16 .x19 (by decide)).trans ((hr15 .x19 (by decide)).trans (hx19_14.trans ((hr13 .x12 (by decide)).trans ((hr12 .x12 (by decide)).trans ((hr11 .x12 (by decide)).trans ((hr_s10 .x12).trans hx12)))))))),
    (hr18 .x20 (by decide)).trans ((hr17 .x20 (by decide)).trans ((hr16 .x20 (by decide)).trans (hx20_15.trans ((hr14 .x13 (by decide)).trans ((hr13 .x13 (by decide)).trans ((hr12 .x13 (by decide)).trans ((hr11 .x13 (by decide)).trans ((hr_s10 .x13).trans hx13)))))))),
    (hr18 .x21 (by decide)).trans ((hr17 .x21 (by decide)).trans (hx21_16.trans ((hr15 .x14 (by decide)).trans ((hr14 .x14 (by decide)).trans ((hr13 .x14 (by decide)).trans ((hr12 .x14 (by decide)).trans ((hr11 .x14 (by decide)).trans ((hr_s10 .x14).trans hx14)))))))),
    (hr18 .x22 (by decide)).trans (hx22_17.trans ((hr16 .x15 (by decide)).trans ((hr15 .x15 (by decide)).trans ((hr14 .x15 (by decide)).trans ((hr13 .x15 (by decide)).trans ((hr12 .x15 (by decide)).trans ((hr11 .x15 (by decide)).trans ((hr_s10 .x15).trans hx15)))))))),
    hx23_18⟩

private theorem dualMatVecZT_epilogue {regions : MemoryRegions} {image : Image}
    {base regSave ret : Nat} {s sInit : State}
    (hslice : SliceAt image base dualMatVecZTMain)
    (hsave : BufOk regions image regSave 10 false)
    (hret : 0x1000 + 4 * ret < 2 ^ 64) (hpc : s.pc = pcAt (base + 48))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 regSave)
    (hs0 : rdW s (regSave + 0) = sInit.getReg .x1) (hra : sInit.getReg .x1 = pcAt ret)
    (hs1 : rdW s (regSave + 8) = sInit.getReg .x8) (hs2 : rdW s (regSave + 16) = sInit.getReg .x9)
    (hs3 : rdW s (regSave + 24) = sInit.getReg .x18) (hs4 : rdW s (regSave + 32) = sInit.getReg .x19)
    (hs5 : rdW s (regSave + 40) = sInit.getReg .x20) (hs6 : rdW s (regSave + 48) = sInit.getReg .x21)
    (hs7 : rdW s (regSave + 56) = sInit.getReg .x22) (hs8 : rdW s (regSave + 64) = sInit.getReg .x23)
    (hs9 : rdW s (regSave + 72) = sInit.getReg .x24)
    (hoth : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x8 → r ≠ .x9 → r ≠ .x18 → r ≠ .x19 →
      r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → r ≠ .x24 → s.getReg r = sInit.getReg r) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' 11 11 ∧ s'.pc = pcAt ret ∧ s'.mem = s.mem ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = sInit.getReg r) := by
  obtain ⟨s1, r1, hpc1, hm1, hx1_1, hr1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 48) (by decide) hpc) hpc hsave (by decide) (save10_addr 0 hx8 (by decide)) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx9_2, hr2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 49) (by decide) hpc1) hpc1 hsave (by decide) (save10_addr 2 ((hr1 .x8 (by decide)).trans hx8) (by decide)) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx18_3, hr3⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 50) (by decide) hpc2) hpc2 hsave (by decide) (save10_addr 3 ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hx8)) (by decide)) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx19_4, hr4⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 51) (by decide) hpc3) hpc3 hsave (by decide) (save10_addr 4 ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hx8))) (by decide)) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx20_5, hr5⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 52) (by decide) hpc4) hpc4 hsave (by decide) (save10_addr 5 ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hx8)))) (by decide)) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx21_6, hr6⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 53) (by decide) hpc5) hpc5 hsave (by decide) (save10_addr 6 ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hx8))))) (by decide)) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx22_7, hr7⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 54) (by decide) hpc6) hpc6 hsave (by decide) (save10_addr 7 ((hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hx8)))))) (by decide)) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx23_8, hr8⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 55) (by decide) hpc7) hpc7 hsave (by decide) (save10_addr 8 ((hr7 .x8 (by decide)).trans ((hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hx8))))))) (by decide)) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx24_9, hr9⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 56) (by decide) hpc8) hpc8 hsave (by decide) (save10_addr 9 ((hr8 .x8 (by decide)).trans ((hr7 .x8 (by decide)).trans ((hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hx8)))))))) (by decide)) (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx8_10, hr10⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 57) (by decide) hpc9) hpc9 hsave (by decide) (save10_addr 1 ((hr9 .x8 (by decide)).trans ((hr8 .x8 (by decide)).trans ((hr7 .x8 (by decide)).trans ((hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hx8))))))))) (by decide)) (by decide)
  have hx1_10 : s10.getReg .x1 = sInit.getReg .x1 :=
    (hr10 .x1 (by decide)).trans ((hr9 .x1 (by decide)).trans ((hr8 .x1 (by decide)).trans ((hr7 .x1 (by decide)).trans
      ((hr6 .x1 (by decide)).trans ((hr5 .x1 (by decide)).trans ((hr4 .x1 (by decide)).trans ((hr3 .x1 (by decide)).trans ((hr2 .x1 (by decide)).trans (hx1_1.trans hs0)))))))))
  obtain ⟨s11, r11, hpc11, hm11, hr11⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 58) (by decide) hpc10) hpc10 (hx1_10.trans hra) hret
  have hrun := (((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11
  refine ⟨s11, (GuardedRunsLe.of_exact hrun).mono (by omega) (by omega), hpc11,
    hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))), fun r hr => ?_⟩
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hr11 .x1).trans hx1_10
  · rw [hr11 .x8, hx8_10]; unfold rdW MachineState.getMem at hs1 ⊢; rw [hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hs1
  · rw [hr11 .x9, hr10 .x9 (by decide), hr9 .x9 (by decide), hr8 .x9 (by decide), hr7 .x9 (by decide), hr6 .x9 (by decide), hr5 .x9 (by decide), hr4 .x9 (by decide), hr3 .x9 (by decide), hx9_2]; unfold rdW MachineState.getMem at hs2 ⊢; rw [hm1]; exact hs2
  · rw [hr11 .x18, hr10 .x18 (by decide), hr9 .x18 (by decide), hr8 .x18 (by decide), hr7 .x18 (by decide), hr6 .x18 (by decide), hr5 .x18 (by decide), hr4 .x18 (by decide), hx18_3]; unfold rdW MachineState.getMem at hs3 ⊢; rw [hm2, hm1]; exact hs3
  · rw [hr11 .x19, hr10 .x19 (by decide), hr9 .x19 (by decide), hr8 .x19 (by decide), hr7 .x19 (by decide), hr6 .x19 (by decide), hr5 .x19 (by decide), hx19_4]; unfold rdW MachineState.getMem at hs4 ⊢; rw [hm3, hm2, hm1]; exact hs4
  · rw [hr11 .x20, hr10 .x20 (by decide), hr9 .x20 (by decide), hr8 .x20 (by decide), hr7 .x20 (by decide), hr6 .x20 (by decide), hx20_5]; unfold rdW MachineState.getMem at hs5 ⊢; rw [hm4, hm3, hm2, hm1]; exact hs5
  · rw [hr11 .x21, hr10 .x21 (by decide), hr9 .x21 (by decide), hr8 .x21 (by decide), hr7 .x21 (by decide), hx21_6]; unfold rdW MachineState.getMem at hs6 ⊢; rw [hm5, hm4, hm3, hm2, hm1]; exact hs6
  · rw [hr11 .x22, hr10 .x22 (by decide), hr9 .x22 (by decide), hr8 .x22 (by decide), hx22_7]; unfold rdW MachineState.getMem at hs7 ⊢; rw [hm6, hm5, hm4, hm3, hm2, hm1]; exact hs7
  · rw [hr11 .x23, hr10 .x23 (by decide), hr9 .x23 (by decide), hx23_8]; unfold rdW MachineState.getMem at hs8 ⊢; rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hs8
  · rw [hr11 .x24, hr10 .x24 (by decide), hx24_9]; unfold rdW MachineState.getMem at hs9 ⊢; rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hs9
  · exact (hr11 .x25).trans ((hr10 .x25 (by decide)).trans ((hr9 .x25 (by decide)).trans ((hr8 .x25 (by decide)).trans ((hr7 .x25 (by decide)).trans ((hr6 .x25 (by decide)).trans ((hr5 .x25 (by decide)).trans ((hr4 .x25 (by decide)).trans ((hr3 .x25 (by decide)).trans ((hr2 .x25 (by decide)).trans ((hr1 .x25 (by decide)).trans (hoth .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))))
  · exact (hr11 .x26).trans ((hr10 .x26 (by decide)).trans ((hr9 .x26 (by decide)).trans ((hr8 .x26 (by decide)).trans ((hr7 .x26 (by decide)).trans ((hr6 .x26 (by decide)).trans ((hr5 .x26 (by decide)).trans ((hr4 .x26 (by decide)).trans ((hr3 .x26 (by decide)).trans ((hr2 .x26 (by decide)).trans ((hr1 .x26 (by decide)).trans (hoth .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))))
  · exact (hr11 .x27).trans ((hr10 .x27 (by decide)).trans ((hr9 .x27 (by decide)).trans ((hr8 .x27 (by decide)).trans ((hr7 .x27 (by decide)).trans ((hr6 .x27 (by decide)).trans ((hr5 .x27 (by decide)).trans ((hr4 .x27 (by decide)).trans ((hr3 .x27 (by decide)).trans ((hr2 .x27 (by decide)).trans ((hr1 .x27 (by decide)).trans (hoth .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))))

-- =====================================================================
-- Section 3: Inner Step & Master `dualMatVecZT_spec`
-- =====================================================================

private theorem dualMatVecZT_inner_mul {regions : MemoryRegions} {image : Image}
    {base Z_ptr u_ptr k L prod_ptr j i : Nat} {s sInit : State}
    (hslM : SliceAt image base dualMatVecZTMain)
    (hslMul : SliceAt image (base + 67) biMulSCode)
    (hZ : BufOk regions image Z_ptr (k * k * L) false)
    (hu : BufOk regions image u_ptr (k * L) false)
    (hprod : BufOk regions image prod_ptr (2 * L) true)
    (hdisj_pZ : prod_ptr + 16 * L ≤ Z_ptr ∨ Z_ptr + 8 * (k * k * L) ≤ prod_ptr)
    (hdisj_pu : prod_ptr + 16 * L ≤ u_ptr ∨ u_ptr + 8 * (k * L) ≤ prod_ptr)
    (hLpos : 0 < L) (hkkL : k * k * L < 2 ^ 59) (hj : j < k) (hij : i ≤ j)
    (hbase : 0x1000 + 4 * (base + 44) < 2 ^ 64)
    (hpc : s.pc = pcAt (base + 25))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 Z_ptr)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 u_ptr)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 k)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 L)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 prod_ptr)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 j)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 i)
    (hZ_eq : getS s (Z_ptr + 8 * ((i * k + j) * L)) L = getS sInit (Z_ptr + 8 * ((i * k + j) * L)) L)
    (hu_eq : getS s (u_ptr + 8 * (i * L)) L = getS sInit (u_ptr + 8 * (i * L)) L) :
    ∃ m1 : State,
      GuardedRunsLe regions image s m1
        (40 + 42 * L + L * (13 + 19 * L)) (43 + 42 * L + L * (13 + 21 * L)) ∧
      m1.pc = pcAt (base + 37) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → m1.getReg r = s.getReg r) ∧
      MemOnlyIn s m1 prod_ptr (prod_ptr + 16 * L) ∧
      getS m1 prod_ptr (2 * L) =
        readRowMajorIntMat sInit Z_ptr L k ⟨i, by omega⟩ ⟨j, hj⟩ * readVecS sInit u_ptr L k ⟨i, by omega⟩ := by
  have hkpos : 0 < k := by omega
  have hL59 : L < 2 ^ 59 := by
    have h1 : 1 * 1 * L ≤ k * k * L := Nat.mul_le_mul_right L (Nat.mul_pos hkpos hkpos); omega
  have hk59 : k < 2 ^ 59 := by
    have h1 : k * 1 ≤ k * k := Nat.mul_le_mul_left k hkpos
    have h2 : k * k * 1 ≤ k * k * L := Nat.mul_le_mul_left (k * k) hLpos; omega
  have hikj_lt : (i * k + j) * L + L ≤ k * k * L := by
    have h1 : (i + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega); rw [Nat.succ_mul] at h1
    have h2 : (i * k + j + 1) * L ≤ k * k * L := Nat.mul_le_mul_right L (by omega); rw [Nat.succ_mul] at h2; exact h2
  have hiL_lt : i * L + L ≤ k * L := by
    have h1 : (i + 1) * L ≤ k * L := Nat.mul_le_mul_right L (by omega); rw [Nat.succ_mul] at h1; exact h1
  have hkL59 : k * L < 2 ^ 59 := by
    have h1 : 1 * k ≤ k * k := Nat.mul_le_mul_right k hkpos
    have h2 := Nat.mul_le_mul_right L h1; rw [Nat.one_mul] at h2; omega
  have hge_ji : (s.getReg .x24).toNat ≤ (s.getReg .x23).toNat := by
    rw [hx24, hx23, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hij
  obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_bltu_nt_ex (regions := regions) (fetch_of_slice hslM (k := 25) (by decide) hpc) hpc hge_ji
  obtain ⟨t2, rt2, hpct2, hmt2, hx10_2, hrt2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslM (k := 26) (by decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx5_3, hrt3⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslM (k := 27) (by decide) hpct2) hpct2 (by decide)
  obtain ⟨t4, rt4, hpct4, hmt4, hx5_4, hrt4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslM (k := 28) (by decide) hpct3) hpct3 (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx5_5, hrt5⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslM (k := 29) (by decide) hpct4) hpct4 (by decide)
  obtain ⟨t6, rt6, hpct6, hmt6, hx5_6, hrt6⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslM (k := 30) (by decide) hpct5) hpct5 (by decide)
  obtain ⟨t7, rt7, hpct7, hmt7, hx11_7, hrt7⟩ := step_add_ex (regions := regions) (fetch_of_slice hslM (k := 31) (by decide) hpct6) hpct6 (by decide)
  obtain ⟨t8, rt8, hpct8, hmt8, hx6_8, hrt8⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslM (k := 32) (by decide) hpct7) hpct7 (by decide)
  obtain ⟨t9, rt9, hpct9, hmt9, hx6_9, hrt9⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslM (k := 33) (by decide) hpct8) hpct8 (by decide)
  obtain ⟨t10, rt10, hpct10, hmt10, hx12_10, hrt10⟩ := step_add_ex (regions := regions) (fetch_of_slice hslM (k := 34) (by decide) hpct9) hpct9 (by decide)
  obtain ⟨t11, rt11, hpct11, hmt11, hx13_11, hrt11⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslM (k := 35) (by decide) hpct10) hpct10 (by decide)
  obtain ⟨t12, rt12, hpct12, hmt12, hx1_12, hrt12⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hslM (k := 36) (by decide) hpct11) hpct11
      (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hcs_t12 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t12.getReg r = s.getReg r := fun r hr h1 => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrt12 r h1).trans ((hrt11 r hne.2.2.2.2.2).trans ((hrt10 r hne.2.2.2.2.1).trans ((hrt9 r hne.2.1).trans
      ((hrt8 r hne.2.1).trans ((hrt7 r hne.2.2.2.1).trans ((hrt6 r hne.1).trans ((hrt5 r hne.1).trans
        ((hrt4 r hne.1).trans ((hrt3 r hne.1).trans ((hrt2 r hne.2.2.1).trans (hrt1 r)))))))))))
  have hm12_s : t12.mem = s.mem :=
    hmt12.trans (hmt11.trans (hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1))))))))))
  have hx10_t12 : t12.getReg .x10 = BitVec.ofNat 64 prod_ptr :=
    (hrt12 .x10 (by decide)).trans ((hrt11 .x10 (by decide)).trans ((hrt10 .x10 (by decide)).trans ((hrt9 .x10 (by decide)).trans
      ((hrt8 .x10 (by decide)).trans ((hrt7 .x10 (by decide)).trans ((hrt6 .x10 (by decide)).trans ((hrt5 .x10 (by decide)).trans
        ((hrt4 .x10 (by decide)).trans ((hrt3 .x10 (by decide)).trans (hx10_2.trans ((hrt1 .x22).trans hx22)))))))))))
  have hx11_t12 : t12.getReg .x11 = BitVec.ofNat 64 (Z_ptr + 8 * ((i * k + j) * L)) := by
    rw [hrt12 .x11 (by decide), hrt11 .x11 (by decide), hrt10 .x11 (by decide), hrt9 .x11 (by decide), hrt8 .x11 (by decide),
        hx11_7, hrt6 .x18 (by decide), hrt5 .x18 (by decide), hrt4 .x18 (by decide), hrt3 .x18 (by decide),
        hrt2 .x18 (by decide), hrt1 .x18, hx18, hx5_6, hx5_5, hx5_4, hx5_3,
        hrt2 .x24 (by decide), hrt1 .x24, hx24, hrt2 .x20 (by decide), hrt1 .x20, hx20,
        hrt3 .x23 (by decide), hrt2 .x23 (by decide), hrt1 .x23, hx23,
        hrt4 .x21 (by decide), hrt3 .x21 (by decide), hrt2 .x21 (by decide), hrt1 .x21, hx21,
        ← BitVec.ofNat_mul, bv64_add, ← BitVec.ofNat_mul, slli3_eq_mul8 (by omega), bv64_add]
  have hx12_t12 : t12.getReg .x12 = BitVec.ofNat 64 (u_ptr + 8 * (i * L)) := by
    rw [hrt12 .x12 (by decide), hrt11 .x12 (by decide), hx12_10, hrt9 .x19 (by decide), hrt8 .x19 (by decide),
        hrt7 .x19 (by decide), hrt6 .x19 (by decide), hrt5 .x19 (by decide), hrt4 .x19 (by decide),
        hrt3 .x19 (by decide), hrt2 .x19 (by decide), hrt1 .x19, hx19, hx6_9, hx6_8,
        hrt7 .x24 (by decide), hrt6 .x24 (by decide), hrt5 .x24 (by decide), hrt4 .x24 (by decide),
        hrt3 .x24 (by decide), hrt2 .x24 (by decide), hrt1 .x24, hx24,
        hrt7 .x21 (by decide), hrt6 .x21 (by decide), hrt5 .x21 (by decide), hrt4 .x21 (by decide),
        hrt3 .x21 (by decide), hrt2 .x21 (by decide), hrt1 .x21, hx21,
        ← BitVec.ofNat_mul, slli3_eq_mul8 (by omega), bv64_add]
  have hx13_t12 : t12.getReg .x13 = BitVec.ofNat 64 L :=
    (hrt12 .x13 (by decide)).trans (hx13_11.trans ((hrt10 .x21 (by decide)).trans ((hrt9 .x21 (by decide)).trans
      ((hrt8 .x21 (by decide)).trans ((hrt7 .x21 (by decide)).trans ((hrt6 .x21 (by decide)).trans
        ((hrt5 .x21 (by decide)).trans ((hrt4 .x21 (by decide)).trans ((hrt3 .x21 (by decide)).trans
          ((hrt2 .x21 (by decide)).trans ((hrt1 .x21).trans hx21)))))))))))
  have hdisj_pZij : prod_ptr + 16 * L ≤ Z_ptr + 8 * ((i * k + j) * L) ∨ Z_ptr + 8 * ((i * k + j) * L) + 8 * L ≤ prod_ptr := by
    rcases hdisj_pZ with h | h <;> [left; right] <;> omega
  have hdisj_pui : prod_ptr + 16 * L ≤ u_ptr + 8 * (i * L) ∨ u_ptr + 8 * (i * L) + 8 * L ≤ prod_ptr := by
    rcases hdisj_pu with h | h <;> [left; right] <;> omega
  obtain ⟨m1, rm1, hpcm1, hmul_reg, hmem_m1, hprod_m1⟩ :=
    biMulS_spec (ret := base + 37) hslMul hprod (hZ.sub hikj_lt) (hu.sub hiL_lt) hdisj_pZij hdisj_pui hLpos hL59 (by omega) hpct12
      (by rw [hx1_12, show base + 25 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = base + 37 by omega])
      hx10_t12 hx11_t12 hx12_t12 hx13_t12
  have r1_12 := (((((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11).thenDo rt12)
  refine ⟨m1, ((GuardedRunsLe.of_exact r1_12).thenDo rm1).mono (by omega) (by omega), hpcm1,
    fun r hr h1 => (hmul_reg r (Or.inl hr)).trans (hcs_t12 r hr h1),
    (MemOnlyIn.of_mem_eq hm12_s _ _).trans hmem_m1, ?_⟩
  rw [hprod_m1]
  have h1 : getS t12 (Z_ptr + 8 * ((i * k + j) * L)) L = getS sInit (Z_ptr + 8 * ((i * k + j) * L)) L := by
    have hu1 : getU t12 (Z_ptr + 8 * ((i * k + j) * L)) L = getU s (Z_ptr + 8 * ((i * k + j) * L)) L :=
      getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm12_s]
    exact (by unfold getS; rw [hu1] : getS t12 _ L = getS s _ L).trans hZ_eq
  have h2 : getS t12 (u_ptr + 8 * (i * L)) L = getS sInit (u_ptr + 8 * (i * L)) L := by
    have hu2 : getU t12 (u_ptr + 8 * (i * L)) L = getU s (u_ptr + 8 * (i * L)) L :=
      getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm12_s]
    exact (by unfold getS; rw [hu2] : getS t12 _ L = getS s _ L).trans hu_eq
  rw [h1, h2]; unfold readRowMajorIntMat readVecS; simp only [Matrix.of_apply, show 8 * L * i = 8 * (i * L) by ring]

private theorem dualMatVecZT_inner_step {regions : MemoryRegions} {image : Image}
    {base y_ptr Z_ptr u_ptr k L prod_ptr j i : Nat} {s sInit : State}
    (hslM : SliceAt image base dualMatVecZTMain)
    (hslMul : SliceAt image (base + 67) biMulSCode)
    (hslAdd : SliceAt image (base + 158) biAddCode)
    (hy : BufOk regions image y_ptr (k * (2 * L)) true)
    (hZ : BufOk regions image Z_ptr (k * k * L) false)
    (hu : BufOk regions image u_ptr (k * L) false)
    (hprod : BufOk regions image prod_ptr (2 * L) true)
    (hdisj_pZ : prod_ptr + 16 * L ≤ Z_ptr ∨ Z_ptr + 8 * (k * k * L) ≤ prod_ptr)
    (hdisj_pu : prod_ptr + 16 * L ≤ u_ptr ∨ u_ptr + 8 * (k * L) ≤ prod_ptr)
    (hdisj_yp : y_ptr + 8 * (k * (2 * L)) ≤ prod_ptr ∨ prod_ptr + 16 * L ≤ y_ptr)
    (hLpos : 0 < L) (hkkL : k * k * L < 2 ^ 59) (hj : j < k) (hij : i ≤ j)
    (hbase : 0x1000 + 4 * (base + 44) < 2 ^ 64)
    (hpc : s.pc = pcAt (base + 25))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 y_ptr)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 Z_ptr)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 u_ptr)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 k)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 L)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 prod_ptr)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 j)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 i)
    (hZ_eq : getS s (Z_ptr + 8 * ((i * k + j) * L)) L = getS sInit (Z_ptr + 8 * ((i * k + j) * L)) L)
    (hu_eq : getS s (u_ptr + 8 * (i * L)) L = getS sInit (u_ptr + 8 * (i * L)) L)
    (hy_mod : ((getU s (y_ptr + 8 * (j * (2 * L))) (2 * L) : Nat) : Int) % (2 ^ (64 * (2 * L)) : Int) =
      matVecZTPartialSum (readRowMajorIntMat sInit Z_ptr L k) (readVecS sInit u_ptr L k) ⟨j, hj⟩ i % (2 ^ (64 * (2 * L)) : Int)) :
    let ModStep : Nat → Prop := fun a =>
      InRange a (y_ptr + 8 * (j * (2 * L))) (y_ptr + 8 * (j * (2 * L)) + 16 * L) ∨
      InRange a prod_ptr (prod_ptr + 16 * L)
    ∃ s' : State,
      GuardedRunsLe regions image s s'
        (54 + 72 * L + L * (13 + 19 * L)) (58 + 72 * L + L * (13 + 21 * L)) ∧
      s'.pc = pcAt (base + 25) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → s'.getReg r = s.getReg r) ∧
      s'.getReg .x24 = BitVec.ofNat 64 (i + 1) ∧
      MemExcept s s' ModStep ∧
      ((getU s' (y_ptr + 8 * (j * (2 * L))) (2 * L) : Nat) : Int) % (2 ^ (64 * (2 * L)) : Int) =
        matVecZTPartialSum (readRowMajorIntMat sInit Z_ptr L k) (readVecS sInit u_ptr L k) ⟨j, hj⟩ (i + 1) % (2 ^ (64 * (2 * L)) : Int) := by
  dsimp only
  have hkpos : 0 < k := by omega
  have hL59 : L < 2 ^ 59 := by
    have h1 : 1 * 1 * L ≤ k * k * L := Nat.mul_le_mul_right L (Nat.mul_pos hkpos hkpos); omega
  have hkL59 : k * L < 2 ^ 59 := by
    have h1 : 1 * k ≤ k * k := Nat.mul_le_mul_right k hkpos
    have h2 := Nat.mul_le_mul_right L h1; rw [Nat.one_mul] at h2; omega
  have hj2L_lt : j * (2 * L) + 2 * L ≤ k * (2 * L) := by
    have h1 : (j + 1) * (2 * L) ≤ k * (2 * L) := Nat.mul_le_mul_right (2 * L) (by omega); rw [Nat.succ_mul] at h1; exact h1
  have hk2L_lt : k * (2 * L) < 2 ^ 60 := by
    have h : k * (2 * L) = 2 * (k * L) := by ring
    omega
  obtain ⟨m1, rm1, hpcm1, hcs_m1, hmem_m1, hprod_eq⟩ :=
    dualMatVecZT_inner_mul hslM hslMul hZ hu hprod hdisj_pZ hdisj_pu hLpos hkkL hj hij hbase
      hpc hx18 hx19 hx20 hx21 hx22 hx23 hx24 hZ_eq hu_eq
  obtain ⟨a1, ra1, hpca1, hma1, hx13_a1, hra1⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslM (k := 37) (by decide) hpcm1) hpcm1 (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx5_a2, hra2⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslM (k := 38) (by decide) hpca1) hpca1 (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx5_a3, hra3⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslM (k := 39) (by decide) hpca2) hpca2 (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx10_a4, hra4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslM (k := 40) (by decide) hpca3) hpca3 (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx11_a5, hra5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslM (k := 41) (by decide) hpca4) hpca4 (by decide)
  obtain ⟨a6, ra6, hpca6, hma6, hx12_a6, hra6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslM (k := 42) (by decide) hpca5) hpca5 (by decide)
  obtain ⟨a7, ra7, hpca7, hma7, hx1_a7, hra7⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hslM (k := 43) (by decide) hpca6) hpca6
      (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hcs_a7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a7.getReg r = s.getReg r := fun r hr h1 => by
    have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hra7 r h1).trans ((hra6 r hne.2.2.2.1).trans ((hra5 r hne.2.2.1).trans ((hra4 r hne.2.1).trans
      ((hra3 r hne.1).trans ((hra2 r hne.1).trans ((hra1 r hne.2.2.2.2).trans (hcs_m1 r hr h1)))))))
  have hma7_m1 : a7.mem = m1.mem := hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))
  have hx13_a1v : a1.getReg .x13 = BitVec.ofNat 64 (2 * L) := by
    rw [hx13_a1, hcs_m1 .x21 (by decide) (by decide), hx21, slli1_eq_mul2 (by omega)]
  have hx10_a4v : a4.getReg .x10 = BitVec.ofNat 64 (y_ptr + 8 * (j * (2 * L))) := by
    rw [hx10_a4, hra3 .x9 (by decide), hra2 .x9 (by decide), hra1 .x9 (by decide), hcs_m1 .x9 (by decide) (by decide), hx9,
        hx5_a3, hx5_a2, hra1 .x23 (by decide), hcs_m1 .x23 (by decide) (by decide), hx23, hx13_a1v,
        ← BitVec.ofNat_mul, slli3_eq_mul8 (by omega), bv64_add]
  have hx10_a7 : a7.getReg .x10 = BitVec.ofNat 64 (y_ptr + 8 * (j * (2 * L))) :=
    (hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans hx10_a4v))
  have hx11_a7 : a7.getReg .x11 = BitVec.ofNat 64 (y_ptr + 8 * (j * (2 * L))) :=
    (hra7 .x11 (by decide)).trans ((hra6 .x11 (by decide)).trans (hx11_a5.trans hx10_a4v))
  have hx12_a7 : a7.getReg .x12 = BitVec.ofNat 64 prod_ptr :=
    (hra7 .x12 (by decide)).trans (hx12_a6.trans ((hra5 .x22 (by decide)).trans ((hra4 .x22 (by decide)).trans
      ((hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans
        ((hcs_m1 .x22 (by decide) (by decide)).trans hx22)))))))
  have hx13_a7 : a7.getReg .x13 = BitVec.ofNat 64 (2 * L) :=
    (hra7 .x13 (by decide)).trans ((hra6 .x13 (by decide)).trans ((hra5 .x13 (by decide)).trans
      ((hra4 .x13 (by decide)).trans ((hra3 .x13 (by decide)).trans ((hra2 .x13 (by decide)).trans hx13_a1v)))))
  have hy_j : BufOk regions image (y_ptr + 8 * (j * (2 * L))) (2 * L) true := hy.sub hj2L_lt
  have hdisj_yjp : y_ptr + 8 * (j * (2 * L)) = prod_ptr ∨
      y_ptr + 8 * (j * (2 * L)) + 8 * (2 * L) ≤ prod_ptr ∨ prod_ptr + 8 * (2 * L) ≤ y_ptr + 8 * (j * (2 * L)) := by
    right; rcases hdisj_yp with h | h <;> [left; right] <;> omega
  obtain ⟨a8, ra8, hpca8, hcs_a8, hmem_a8, _, hadd_a8⟩ :=
    biAdd_spec (ret := base + 44) hslAdd hy_j hy_j.toRead hprod.toRead (Or.inl rfl) hdisj_yjp (by omega) hbase hpca7
      (by rw [hx1_a7, show base + 37 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = base + 44 by omega])
      hx10_a7 hx11_a7 hx12_a7 hx13_a7
  obtain ⟨e1, re1, hpce1, hme1, hx24_e1, hre1⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslM (k := 44) (by decide) hpca8) hpca8 (by decide)
      ((hcs_a8 .x24 (by decide)).trans ((hcs_a7 .x24 (by decide) (by decide)).trans hx24)) (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hre2⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslM (k := 45) (by decide) hpce1) hpce1
      (pcAt_jl base (by omega) (by decide) (by decide))
  let ModStep : Nat → Prop := fun a =>
    InRange a (y_ptr + 8 * (j * (2 * L))) (y_ptr + 8 * (j * (2 * L)) + 16 * L) ∨
    InRange a prod_ptr (prod_ptr + 16 * L)
  have hmem_all : MemExcept s e2 ModStep :=
    (((MemExcept.of_memOnlyIn hmem_m1 fun a h1 h2 => Or.inr ⟨h1, h2⟩).trans
      (MemExcept.of_mem_eq hma7_m1 ModStep)).trans
      (MemExcept.of_memOnlyIn hmem_a8 fun a h1 h2 => Or.inl ⟨h1, by omega⟩)).trans
      (MemExcept.of_mem_eq (hme2.trans hme1) ModStep)
  have ra1_7 := ((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7)
  have hrun := (((rm1.thenDo (GuardedRunsLe.of_exact ra1_7)).thenDo ra8).thenDo (GuardedRunsLe.of_exact (re1.thenDo re2)))
  refine ⟨e2, hrun.mono (by omega) (by omega), hpce2,
    fun r hr h1 h24 => (hre2 r).trans ((hre1 r h24).trans ((hcs_a8 r hr).trans (hcs_a7 r hr h1))),
    (hre2 .x24).trans hx24_e1, hmem_all, ?_⟩
  have hy_a7 : getU a7 (y_ptr + 8 * (j * (2 * L))) (2 * L) = getU s (y_ptr + 8 * (j * (2 * L))) (2 * L) :=
    (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hma7_m1]).trans
      (hmem_m1.getU_eq (by have := hy.lt_pow64; omega) (by rcases hdisj_yp with h | h <;> [left; right] <;> omega))
  have hp_a7 : getU a7 prod_ptr (2 * L) = getU m1 prod_ptr (2 * L) :=
    getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hma7_m1]
  have hy_e2 : getU e2 (y_ptr + 8 * (j * (2 * L))) (2 * L) = getU a8 (y_ptr + 8 * (j * (2 * L))) (2 * L) :=
    getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hme2, hme1]
  rw [hy_e2, matVecZTPartialSum_succ _ _ ⟨j, hj⟩ (by omega)]
  rw [hy_a7, hp_a7] at hadd_a8
  have haddZ : ((getU a8 (y_ptr + 8 * (j * (2 * L))) (2 * L) : Nat) : Int) +
      ((a8.getReg .x10).toNat : Int) * (2 ^ (64 * (2 * L)) : Int) =
      ((getU s (y_ptr + 8 * (j * (2 * L))) (2 * L) : Nat) : Int) + ((getU m1 prod_ptr (2 * L) : Nat) : Int) := by
    exact_mod_cast hadd_a8
  have hmod1 : ((getU a8 (y_ptr + 8 * (j * (2 * L))) (2 * L) : Nat) : Int) % (2 ^ (64 * (2 * L)) : Int) =
      (((getU s (y_ptr + 8 * (j * (2 * L))) (2 * L) : Nat) : Int) + ((getU m1 prod_ptr (2 * L) : Nat) : Int)) %
        (2 ^ (64 * (2 * L)) : Int) := by
    have h1 : ((getU a8 (y_ptr + 8 * (j * (2 * L))) (2 * L) : Nat) : Int) =
        ((getU s (y_ptr + 8 * (j * (2 * L))) (2 * L) : Nat) : Int) + ((getU m1 prod_ptr (2 * L) : Nat) : Int) +
        (-((a8.getReg .x10).toNat : Int)) * (2 ^ (64 * (2 * L)) : Int) := by linarith
    rw [h1, Int.add_mul_emod_self_right]
  rw [hmod1, Int.add_emod, hy_mod, ← getS_modEq_getU m1 prod_ptr (2 * L), hprod_eq, Int.emod_emod, ← Int.add_emod]

private theorem dualMatVecZT_outer_zero {regions : MemoryRegions} {image : Image}
    {base y_ptr k L j : Nat} {st : State}
    (hslM : SliceAt image base dualMatVecZTMain)
    (hslZero : SliceAt image (base + 59) biZeroCode)
    (hy : BufOk regions image y_ptr (k * (2 * L)) true)
    (hLpos : 0 < L) (hkkL : k * k * L < 2 ^ 59) (hj : j < k)
    (hbase : 0x1000 + 4 * (base + 44) < 2 ^ 64)
    (hpc : st.pc = pcAt (base + 18))
    (hx9 : st.getReg .x9 = BitVec.ofNat 64 y_ptr)
    (hx20 : st.getReg .x20 = BitVec.ofNat 64 k)
    (hx21 : st.getReg .x21 = BitVec.ofNat 64 L)
    (hx23 : st.getReg .x23 = BitVec.ofNat 64 j) :
    ∃ p8 : State,
      GuardedRunsLe regions image st p8 (10 + 12 * L) (11 + 12 * L) ∧
      p8.pc = pcAt (base + 25) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → p8.getReg r = st.getReg r) ∧
      p8.getReg .x24 = BitVec.ofNat 64 0 ∧
      MemOnlyIn st p8 (y_ptr + 8 * (j * (2 * L))) (y_ptr + 8 * (j * (2 * L)) + 16 * L) ∧
      getU p8 (y_ptr + 8 * (j * (2 * L))) (2 * L) = 0 := by
  have hkpos : 0 < k := by omega
  have hk59 : k < 2 ^ 59 := by
    have h1 : k * 1 ≤ k * k := Nat.mul_le_mul_left k hkpos
    have h2 : k * k * 1 ≤ k * k * L := Nat.mul_le_mul_left (k * k) hLpos; omega
  have hL59 : L < 2 ^ 59 := by
    have h1 : 1 * 1 * L ≤ k * k * L := Nat.mul_le_mul_right L (Nat.mul_pos hkpos hkpos); omega
  have hkL59 : k * L < 2 ^ 59 := by
    have h1 : 1 * k ≤ k * k := Nat.mul_le_mul_right k hkpos
    have h2 := Nat.mul_le_mul_right L h1; rw [Nat.one_mul] at h2; omega
  have hk2L_lt : k * (2 * L) < 2 ^ 60 := by
    have h : k * (2 * L) = 2 * (k * L) := by ring
    omega
  have hj2L : j * (2 * L) + 2 * L ≤ k * (2 * L) := by
    have h1 := Nat.mul_le_mul_right (2 * L) (show j + 1 ≤ k by omega); rw [Nat.succ_mul] at h1; exact h1
  have hlt_jk : (st.getReg .x23).toNat < (st.getReg .x20).toNat := by
    rw [hx23, hx20, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hj
  obtain ⟨p1, rp1, hpcp1, hmp1, hrp1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslM (k := 18) (by decide) hpc) hpc hlt_jk
  obtain ⟨p2, rp2, hpcp2, hmp2, hx11_p2, hrp2⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslM (k := 19) (by decide) hpcp1) hpcp1 (by decide)
  obtain ⟨p3, rp3, hpcp3, hmp3, hx5_p3, hrp3⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslM (k := 20) (by decide) hpcp2) hpcp2 (by decide)
  obtain ⟨p4, rp4, hpcp4, hmp4, hx5_p4, hrp4⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslM (k := 21) (by decide) hpcp3) hpcp3 (by decide)
  obtain ⟨p5, rp5, hpcp5, hmp5, hx10_p5, hrp5⟩ := step_add_ex (regions := regions) (fetch_of_slice hslM (k := 22) (by decide) hpcp4) hpcp4 (by decide)
  obtain ⟨p6, rp6, hpcp6, hmp6, hx1_p6, hrp6⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hslM (k := 23) (by decide) hpcp5) hpcp5
      (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hcs_p6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → p6.getReg r = st.getReg r := fun r hr h1 => by
    have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrp6 r h1).trans ((hrp5 r hne.2.1).trans ((hrp4 r hne.1).trans ((hrp3 r hne.1).trans ((hrp2 r hne.2.2).trans (hrp1 r)))))
  have hmp6_st : p6.mem = st.mem := hmp6.trans (hmp5.trans (hmp4.trans (hmp3.trans (hmp2.trans hmp1))))
  have hx11_p2v : p2.getReg .x11 = BitVec.ofNat 64 (2 * L) := by
    rw [hx11_p2, hrp1 .x21, hx21, slli1_eq_mul2 (by omega)]
  have hx10_p6 : p6.getReg .x10 = BitVec.ofNat 64 (y_ptr + 8 * (j * (2 * L))) := by
    rw [hrp6 .x10 (by decide), hx10_p5, hrp4 .x9 (by decide), hrp3 .x9 (by decide), hrp2 .x9 (by decide),
        hrp1 .x9, hx9, hx5_p4, hx5_p3, hrp2 .x23 (by decide), hrp1 .x23, hx23, hx11_p2v,
        ← BitVec.ofNat_mul, slli3_eq_mul8 (by omega), bv64_add]
  have hx11_p6 : p6.getReg .x11 = BitVec.ofNat 64 (2 * L) :=
    (hrp6 .x11 (by decide)).trans ((hrp5 .x11 (by decide)).trans ((hrp4 .x11 (by decide)).trans ((hrp3 .x11 (by decide)).trans hx11_p2v)))
  obtain ⟨p7, rp7, hpcp7, hnt_p7, hmem_p7, hzero_p7⟩ :=
    biZero_spec (ret := base + 24) hslZero (hy.sub hj2L) (by omega) (by omega) hpcp6
      (by rw [hx1_p6, show base + 18 + 1 + 1 + 1 + 1 + 1 + 1 = base + 24 by omega]) hx10_p6 hx11_p6
  obtain ⟨p8, rp8, hpcp8, hmp8, hx24_p8, hrp8⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslM (k := 24) (by decide) hpcp7) hpcp7 (by decide)
  rw [sext12_zero] at hx24_p8
  have rp1_6 := (((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5).thenDo rp6)
  refine ⟨p8, (((GuardedRunsLe.of_exact rp1_6).thenDo rp7).thenDo (GuardedRunsLe.of_exact rp8)).mono (by omega) (by omega),
    hpcp8, fun r hr h1 h24 => by
      have hnt : IsNotTemp r := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hrp8 r h24).trans ((hnt_p7 r hnt).trans (hcs_p6 r hr h1)),
    hx24_p8,
    ((MemOnlyIn.of_mem_eq hmp6_st _ _).trans (by rw [show 8 * (2 * L) = 16 * L by omega] at hmem_p7; exact hmem_p7)).trans (MemOnlyIn.of_mem_eq hmp8 _ _),
    (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmp8]).trans hzero_p7⟩

private theorem dualMatVecZT_outer_step {regions : MemoryRegions} {image : Image}
    {base y_ptr Z_ptr u_ptr k L prod_ptr regSave j : Nat} {s s0 st : State}
    (hslM : SliceAt image base dualMatVecZTMain)
    (hslZero : SliceAt image (base + 59) biZeroCode)
    (hslMul : SliceAt image (base + 67) biMulSCode)
    (hslAdd : SliceAt image (base + 158) biAddCode)
    (hy : BufOk regions image y_ptr (k * (2 * L)) true)
    (hZ : BufOk regions image Z_ptr (k * k * L) false)
    (hu : BufOk regions image u_ptr (k * L) false)
    (hprod : BufOk regions image prod_ptr (2 * L) true)
    (hsave : BufOk regions image regSave 10 true)
    (hdisj_yZ : y_ptr + 8 * (k * (2 * L)) ≤ Z_ptr ∨ Z_ptr + 8 * (k * k * L) ≤ y_ptr)
    (hdisj_yu : y_ptr + 8 * (k * (2 * L)) ≤ u_ptr ∨ u_ptr + 8 * (k * L) ≤ y_ptr)
    (hdisj_yp : y_ptr + 8 * (k * (2 * L)) ≤ prod_ptr ∨ prod_ptr + 16 * L ≤ y_ptr)
    (hdisj_yS : y_ptr + 8 * (k * (2 * L)) ≤ regSave ∨ regSave + 80 ≤ y_ptr)
    (hdisj_pZ : prod_ptr + 16 * L ≤ Z_ptr ∨ Z_ptr + 8 * (k * k * L) ≤ prod_ptr)
    (hdisj_pu : prod_ptr + 16 * L ≤ u_ptr ∨ u_ptr + 8 * (k * L) ≤ prod_ptr)
    (hdisj_pS : prod_ptr + 16 * L ≤ regSave ∨ regSave + 80 ≤ prod_ptr)
    (hdisj_ZS : Z_ptr + 8 * (k * k * L) ≤ regSave ∨ regSave + 80 ≤ Z_ptr)
    (hdisj_uS : u_ptr + 8 * (k * L) ≤ regSave ∨ regSave + 80 ≤ u_ptr)
    (hLpos : 0 < L) (hkkL : k * k * L < 2 ^ 59) (hj : j < k)
    (hbase : 0x1000 + 4 * (base + 44) < 2 ^ 64)
    (hZ_tri : (readRowMajorIntMat s Z_ptr L k).IsUpperTriangular)
    (hx9_0 : s0.getReg .x9 = BitVec.ofNat 64 y_ptr)
    (hx18_0 : s0.getReg .x18 = BitVec.ofNat 64 Z_ptr)
    (hx19_0 : s0.getReg .x19 = BitVec.ofNat 64 u_ptr)
    (hx20_0 : s0.getReg .x20 = BitVec.ofNat 64 k)
    (hx21_0 : s0.getReg .x21 = BitVec.ofNat 64 L)
    (hx22_0 : s0.getReg .x22 = BitVec.ofNat 64 prod_ptr)
    (hpc_j : st.pc = pcAt (base + 18))
    (hcs_j : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x23 → r ≠ .x24 → st.getReg r = s0.getReg r)
    (hx23_j : st.getReg .x23 = BitVec.ofNat 64 j)
    (hmem_j : MemExcept s st (fun a =>
      InRange a y_ptr (y_ptr + 8 * (k * (2 * L))) ∨
      InRange a prod_ptr (prod_ptr + 16 * L) ∨
      InRange a regSave (regSave + 80)))
    (hsave_j : ∀ m, m < 10 → rdW st (regSave + 8 * m) = rdW s0 (regSave + 8 * m))
    (hy_j : ∀ j', j' < j → ∀ h : j' < k,
      ((getU st (y_ptr + 8 * (j' * (2 * L))) (2 * L) : Nat) : Int) % (2 ^ (64 * (2 * L)) : Int) =
        ((readRowMajorIntMat s Z_ptr L k)ᵀ *ᵥ readVecS s u_ptr L k) ⟨j', h⟩ % (2 ^ (64 * (2 * L)) : Int)) :
    let ModAll : Nat → Prop := fun a =>
      InRange a y_ptr (y_ptr + 8 * (k * (2 * L))) ∨
      InRange a prod_ptr (prod_ptr + 16 * L) ∨
      InRange a regSave (regSave + 80)
    ∃ st', GuardedRunsLe regions image st st'
      ((13 + 12 * L) + (j + 1) * (54 + 72 * L + L * (13 + 19 * L)))
      ((14 + 12 * L) + (j + 1) * (58 + 72 * L + L * (13 + 21 * L))) ∧
      st'.pc = pcAt (base + 18) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x23 → r ≠ .x24 → st'.getReg r = s0.getReg r) ∧
      st'.getReg .x23 = BitVec.ofNat 64 (j + 1) ∧
      MemExcept s st' ModAll ∧
      (∀ m, m < 10 → rdW st' (regSave + 8 * m) = rdW s0 (regSave + 8 * m)) ∧
      (∀ j', j' < j + 1 → ∀ h : j' < k,
        ((getU st' (y_ptr + 8 * (j' * (2 * L))) (2 * L) : Nat) : Int) % (2 ^ (64 * (2 * L)) : Int) =
          ((readRowMajorIntMat s Z_ptr L k)ᵀ *ᵥ readVecS s u_ptr L k) ⟨j', h⟩ % (2 ^ (64 * (2 * L)) : Int)) := by
  dsimp only
  let ModAll : Nat → Prop := fun a =>
    InRange a y_ptr (y_ptr + 8 * (k * (2 * L))) ∨
    InRange a prod_ptr (prod_ptr + 16 * L) ∨
    InRange a regSave (regSave + 80)
  have hkpos : 0 < k := by omega
  have hk59 : k < 2 ^ 59 := by
    have h1 : k * 1 ≤ k * k := Nat.mul_le_mul_left k hkpos
    have h2 : k * k * 1 ≤ k * k * L := Nat.mul_le_mul_left (k * k) hLpos; omega
  set Zmat := readRowMajorIntMat s Z_ptr L k
  set uvec := readVecS s u_ptr L k
  have hj2L : j * (2 * L) + 2 * L ≤ k * (2 * L) := by
    have h1 := Nat.mul_le_mul_right (2 * L) (show j + 1 ≤ k by omega); rw [Nat.succ_mul] at h1; exact h1
  obtain ⟨p8, rp8, hpcp8, hcs_p8, hx24_p8, hmem_p8, hzero_p8⟩ :=
    dualMatVecZT_outer_zero hslM hslZero hy hLpos hkkL hj hbase hpc_j
      ((hcs_j .x9 (by decide) (by decide) (by decide) (by decide)).trans hx9_0)
      ((hcs_j .x20 (by decide) (by decide) (by decide) (by decide)).trans hx20_0)
      ((hcs_j .x21 (by decide) (by decide) (by decide) (by decide)).trans hx21_0) hx23_j
  let ModJ : Nat → Prop := fun a =>
    InRange a (y_ptr + 8 * (j * (2 * L))) (y_ptr + 8 * (j * (2 * L)) + 16 * L) ∨
    InRange a prod_ptr (prod_ptr + 16 * L)
  let InInv : Nat → State → Prop := fun i ist =>
    ist.pc = pcAt (base + 25) ∧
    (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x23 → r ≠ .x24 → ist.getReg r = s0.getReg r) ∧
    ist.getReg .x23 = BitVec.ofNat 64 j ∧ ist.getReg .x24 = BitVec.ofNat 64 i ∧
    MemExcept st ist ModJ ∧
    ((getU ist (y_ptr + 8 * (j * (2 * L))) (2 * L) : Nat) : Int) % (2 ^ (64 * (2 * L)) : Int) =
      matVecZTPartialSum Zmat uvec ⟨j, hj⟩ i % (2 ^ (64 * (2 * L)) : Int)
  have hIn0 : InInv 0 p8 := ⟨hpcp8,
    fun r hr h1 h23 h24 => (hcs_p8 r hr h1 h24).trans (hcs_j r hr h1 h23 h24),
    (hcs_p8 .x23 (by decide) (by decide) (by decide)).trans hx23_j, hx24_p8,
    MemExcept.of_memOnlyIn hmem_p8 fun a h1 h2 => Or.inl ⟨h1, h2⟩,
    by rw [hzero_p8, matVecZTPartialSum_zero]; rfl⟩
  have hInStep : ∀ i ist, i < j + 1 → InInv i ist →
      ∃ ist', GuardedRunsLe regions image ist ist'
        (54 + 72 * L + L * (13 + 19 * L)) (58 + 72 * L + L * (13 + 21 * L)) ∧ True ∧ InInv (i + 1) ist' := by
    intro i ist hi ⟨hpc_i, hcs_i, hx23_i, hx24_i, hmem_i, hy_i⟩
    have hmem_si : MemExcept s ist ModAll :=
      hmem_j.trans (hmem_i.mono fun a ha => by
        rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inl ⟨h1, h2⟩))
    have hZ_i : getS ist (Z_ptr + 8 * ((i * k + j) * L)) L = getS s (Z_ptr + 8 * ((i * k + j) * L)) L := by
      have hikj : (i * k + j) * L + L ≤ k * k * L := by
        have h1 := Nat.mul_le_mul_right k (show i + 1 ≤ k by omega); rw [Nat.succ_mul] at h1
        have h2 := Nat.mul_le_mul_right L (show i * k + j + 1 ≤ k * k by omega); rw [Nat.succ_mul] at h2; exact h2
      exact hmem_si.getS_eq (by have := hZ.lt_pow64; omega) fun m hm h => by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hdisj_yZ with hd | hd <;> omega
        · rcases hdisj_pZ with hd | hd <;> omega
        · rcases hdisj_ZS with hd | hd <;> omega
    have hu_i : getS ist (u_ptr + 8 * (i * L)) L = getS s (u_ptr + 8 * (i * L)) L := by
      have hiL : i * L + L ≤ k * L := by
        have h1 := Nat.mul_le_mul_right L (show i + 1 ≤ k by omega); rw [Nat.succ_mul] at h1; exact h1
      exact hmem_si.getS_eq (by have := hu.lt_pow64; omega) fun m hm h => by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hdisj_yu with hd | hd <;> omega
        · rcases hdisj_pu with hd | hd <;> omega
        · rcases hdisj_uS with hd | hd <;> omega
    obtain ⟨ist', rt', hpct', hcs', hx24', hmem', hy'⟩ :=
      dualMatVecZT_inner_step hslM hslMul hslAdd hy hZ hu hprod hdisj_pZ hdisj_pu hdisj_yp
        hLpos hkkL hj (by omega) hbase hpc_i
        ((hcs_i .x9 (by decide) (by decide) (by decide) (by decide)).trans hx9_0)
        ((hcs_i .x18 (by decide) (by decide) (by decide) (by decide)).trans hx18_0)
        ((hcs_i .x19 (by decide) (by decide) (by decide) (by decide)).trans hx19_0)
        ((hcs_i .x20 (by decide) (by decide) (by decide) (by decide)).trans hx20_0)
        ((hcs_i .x21 (by decide) (by decide) (by decide) (by decide)).trans hx21_0)
        ((hcs_i .x22 (by decide) (by decide) (by decide) (by decide)).trans hx22_0)
        hx23_i hx24_i hZ_i hu_i hy_i
    exact ⟨ist', rt', trivial, hpct',
      fun r hr h1 h23 h24 => (hcs' r hr h1 h24).trans (hcs_i r hr h1 h23 h24),
      (hcs' .x23 (by decide) (by decide) (by decide)).trans hx23_i, hx24', hmem_i.trans hmem', hy'⟩
  obtain ⟨q1, rq1, _, hpcq1, hcsq1, hx23q1, hx24q1, hmemq1, hyq1⟩ :=
    GuardedRunsLe.loop_up (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) (j + 1) hInStep hIn0
  have hlt_ji : (q1.getReg .x23).toNat < (q1.getReg .x24).toNat := by
    rw [hx23q1, hx24q1, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
  obtain ⟨q2, rq2, hpcq2, hmq2, hrq2⟩ :=
    step_bltu_taken_ex (regions := regions) (fetch_of_slice hslM (k := 25) (by decide) hpcq1) hpcq1 hlt_ji
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨q3, rq3, hpcq3, hmq3, hx23_q3, hrq3⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslM (k := 46) (by decide) hpcq2) hpcq2 (by decide)
      ((hrq2 .x23).trans hx23q1) (by decide)
  obtain ⟨q4, rq4, hpcq4, hmq4, hrq4⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslM (k := 47) (by decide) hpcq3) hpcq3
      (pcAt_jl base (by omega) (by decide) (by decide))
  have hmq4_1 : q4.mem = q1.mem := hmq4.trans (hmq3.trans hmq2)
  have hmem_st_q4 : MemExcept st q4 ModJ := hmemq1.trans (MemExcept.of_mem_eq hmq4_1 ModJ)
  have hrun := (rp8.thenDo rq1).thenDo (GuardedRunsLe.of_exact ((rq2.thenDo rq3).thenDo rq4))
  refine ⟨q4, hrun.mono (by omega) (by omega), hpcq4,
    fun r hr h1 h23 h24 => (hrq4 r).trans ((hrq3 r h23).trans ((hrq2 r).trans (hcsq1 r hr h1 h23 h24))),
    (hrq4 .x23).trans hx23_q3,
    hmem_j.trans (hmem_st_q4.mono fun a ha => by
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)),
    fun m hm => (hmem_st_q4.rdW_eq (by have := hsave.lt_pow64; omega) (by
      intro h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hdisj_yS with hd | hd <;> omega
      · rcases hdisj_pS with hd | hd <;> omega)).trans (hsave_j m hm),
    fun j' hj' hjk' => by
      by_cases heq : j' = j
      · subst heq
        rw [show getU q4 _ (2 * L) = getU q1 _ (2 * L) from getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmq4_1],
            hyq1, matVecZTPartialSum_full hZ_tri uvec ⟨j', hj⟩]
      · have hj'2L : j' * (2 * L) + 2 * L ≤ j * (2 * L) := by
          have h1 := Nat.mul_le_mul_right (2 * L) (show j' + 1 ≤ j by omega); rw [Nat.succ_mul] at h1; exact h1
        have hdisj_j' : ∀ m, m < 2 * L → ¬ModJ (y_ptr + 8 * (j' * (2 * L)) + 8 * m) := fun m hm h => by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · omega
          · rcases hdisj_yp with hd | hd <;> omega
        rw [hmem_st_q4.getU_eq (by have := hy.lt_pow64; omega) hdisj_j']
        exact hy_j j' (by omega) hjk'⟩

/-- **Master Relocatable Spec for `dualMatVecZTCode` (177 instructions):**
Computes exact Mode A ambient dual recovery `y = Zᵀ u` (with `2 * L`-limb signed output entries)
for any upper-triangular `k × k` row-major matrix `Z` and vector `u`, modifying ONLY `y_ptr`,
`prod_ptr`, and 10-dword `regSave`, while preserving `IsCalleeSaved`. -/
theorem dualMatVecZT_spec {regions : MemoryRegions} {image : Image}
    {base y_ptr Z_ptr u_ptr k L prod_ptr regSave ret : Nat} {s : State}
    (hslice : SliceAt image base dualMatVecZTCode)
    (hy : BufOk regions image y_ptr (k * (2 * L)) true)
    (hZ : BufOk regions image Z_ptr (k * k * L) false)
    (hu : BufOk regions image u_ptr (k * L) false)
    (hprod : BufOk regions image prod_ptr (2 * L) true)
    (hsave : BufOk regions image regSave 10 true)
    (hdisj_yZ : y_ptr + 8 * (k * (2 * L)) ≤ Z_ptr ∨ Z_ptr + 8 * (k * k * L) ≤ y_ptr)
    (hdisj_yu : y_ptr + 8 * (k * (2 * L)) ≤ u_ptr ∨ u_ptr + 8 * (k * L) ≤ y_ptr)
    (hdisj_yp : y_ptr + 8 * (k * (2 * L)) ≤ prod_ptr ∨ prod_ptr + 16 * L ≤ y_ptr)
    (hdisj_yS : y_ptr + 8 * (k * (2 * L)) ≤ regSave ∨ regSave + 80 ≤ y_ptr)
    (hdisj_pZ : prod_ptr + 16 * L ≤ Z_ptr ∨ Z_ptr + 8 * (k * k * L) ≤ prod_ptr)
    (hdisj_pu : prod_ptr + 16 * L ≤ u_ptr ∨ u_ptr + 8 * (k * L) ≤ prod_ptr)
    (hdisj_pS : prod_ptr + 16 * L ≤ regSave ∨ regSave + 80 ≤ prod_ptr)
    (hdisj_ZS : Z_ptr + 8 * (k * k * L) ≤ regSave ∨ regSave + 80 ≤ Z_ptr)
    (hdisj_uS : u_ptr + 8 * (k * L) ≤ regSave ∨ regSave + 80 ≤ u_ptr)
    (hkpos : 0 < k) (hLpos : 0 < L) (hkkL : k * k * L < 2 ^ 59)
    (hret : 0x1000 + 4 * ret < 2 ^ 64) (hbase : 0x1000 + 4 * (base + 44) < 2 ^ 64)
    (hZ_tri : (readRowMajorIntMat s Z_ptr L k).IsUpperTriangular)
    (hno_ovf : ∀ j : Fin k,
      -(2 ^ (64 * (2 * L) - 1) : Int) ≤ ((readRowMajorIntMat s Z_ptr L k)ᵀ *ᵥ readVecS s u_ptr L k) j ∧
      ((readRowMajorIntMat s Z_ptr L k)ᵀ *ᵥ readVecS s u_ptr L k) j < (2 ^ (64 * (2 * L) - 1) : Int))
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 y_ptr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 Z_ptr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 u_ptr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 k)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 L)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 prod_ptr)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 regSave) :
    let ModAll : Nat → Prop := fun a =>
      InRange a y_ptr (y_ptr + 8 * (k * (2 * L))) ∨
      InRange a prod_ptr (prod_ptr + 16 * L) ∨
      InRange a regSave (regSave + 80)
    ∃ s' : State,
      GuardedRunsLe regions image s s'
        (30 + k * (13 + 12 * L) + upperTriCount k * (54 + 72 * L + L * (13 + 19 * L)))
        (30 + k * (14 + 12 * L) + upperTriCount k * (58 + 72 * L + L * (13 + 21 * L))) ∧
      s'.pc = pcAt ret ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      MemExcept s s' ModAll ∧
      readVecS s' y_ptr (2 * L) k = (readRowMajorIntMat s Z_ptr L k)ᵀ *ᵥ readVecS s u_ptr L k := by
  dsimp only
  let ModAll : Nat → Prop := fun a =>
    InRange a y_ptr (y_ptr + 8 * (k * (2 * L))) ∨
    InRange a prod_ptr (prod_ptr + 16 * L) ∨
    InRange a regSave (regSave + 80)
  have hsl012 := hslice.left
  have hslAdd : SliceAt image (base + 158) biAddCode := by
    have h := hslice.right; rw [List.length_append, List.length_append, dualMatVecZTMain_len, biZero_len, biMulS_len] at h; exact h
  have hsl01 := hsl012.left
  have hslMul : SliceAt image (base + 67) biMulSCode := by
    have h := hsl012.right; rw [List.length_append, dualMatVecZTMain_len, biZero_len] at h; exact h
  have hslM : SliceAt image base dualMatVecZTMain := hsl01.left
  have hslZero : SliceAt image (base + 59) biZeroCode := by
    have h := hsl01.right; rw [dualMatVecZTMain_len] at h; exact h
  have hk59 : k < 2 ^ 59 := by
    have h1 : k * 1 ≤ k * k := Nat.mul_le_mul_left k hkpos
    have h2 : k * k * 1 ≤ k * k * L := Nat.mul_le_mul_left (k * k) hLpos
    omega
  have hL59 : L < 2 ^ 59 := by
    have h1 : 1 * 1 * L ≤ k * k * L := Nat.mul_le_mul_right L (Nat.mul_pos hkpos hkpos); omega
  have hkL59 : k * L < 2 ^ 59 := by
    have h1 : 1 * k ≤ k * k := Nat.mul_le_mul_right k hkpos
    have h2 := Nat.mul_le_mul_right L h1
    rw [Nat.one_mul] at h2; omega
  have hk2L_lt : k * (2 * L) < 2 ^ 60 := by
    have h1 : k * (2 * L) = 2 * (k * L) := by ring
    omega
  obtain ⟨s0, r0, hpc0, hmem0, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9,
          hoth0, hx8_0, hx9_0, hx18_0, hx19_0, hx20_0, hx21_0, hx22_0, hx23_0⟩ :=
    dualMatVecZT_save hslM hsave hpc hx10 hx11 hx12 hx13 hx14 hx15 hx16
  set Zmat := readRowMajorIntMat s Z_ptr L k
  set uvec := readVecS s u_ptr L k
  let OuterInv : Nat → State → Prop := fun j st =>
    st.pc = pcAt (base + 18) ∧
    (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x23 → r ≠ .x24 → st.getReg r = s0.getReg r) ∧
    st.getReg .x23 = BitVec.ofNat 64 j ∧
    MemExcept s st ModAll ∧
    (∀ m, m < 10 → rdW st (regSave + 8 * m) = rdW s0 (regSave + 8 * m)) ∧
    (∀ j', j' < j → ∀ h : j' < k,
      ((getU st (y_ptr + 8 * (j' * (2 * L))) (2 * L) : Nat) : Int) % (2 ^ (64 * (2 * L)) : Int) =
        (Zmatᵀ *ᵥ uvec) ⟨j', h⟩ % (2 ^ (64 * (2 * L)) : Int))
  have hOut0 : OuterInv 0 s0 := ⟨hpc0, fun _ _ _ _ _ => rfl, hx23_0,
    MemExcept.of_memOnlyIn hmem0 fun a h1 h2 => Or.inr (Or.inr ⟨h1, h2⟩),
    fun _ _ => rfl, fun _ hj' => absurd hj' (Nat.not_lt_zero _)⟩
  have hOutStep : ∀ j st, j < k → OuterInv j st →
      ∃ st', GuardedRunsLe regions image st st'
        ((13 + 12 * L) + (j + 1) * (54 + 72 * L + L * (13 + 19 * L)))
        ((14 + 12 * L) + (j + 1) * (58 + 72 * L + L * (13 + 21 * L))) ∧
        OuterInv (j + 1) st' := fun j st hj ⟨hpc_j, hcs_j, hx23_j, hmem_j, hsave_j, hy_j⟩ =>
    dualMatVecZT_outer_step hslM hslZero hslMul hslAdd hy hZ hu hprod hsave
      hdisj_yZ hdisj_yu hdisj_yp hdisj_yS hdisj_pZ hdisj_pu hdisj_pS hdisj_ZS hdisj_uS
      hLpos hkkL hj hbase hZ_tri hx9_0 hx18_0 hx19_0 hx20_0 hx21_0 hx22_0
      hpc_j hcs_j hx23_j hmem_j hsave_j hy_j
  -- Run outer loop for k steps with exact upperTriCount cycle sum
  have hOutRun : ∀ n, n ≤ k →
      ∃ sf, GuardedRunsLe regions image s0 sf
        (n * (13 + 12 * L) + upperTriCount n * (54 + 72 * L + L * (13 + 19 * L)))
        (n * (14 + 12 * L) + upperTriCount n * (58 + 72 * L + L * (13 + 21 * L))) ∧ OuterInv n sf := by
    intro n
    induction n with
    | zero => intro _; exact ⟨s0, (GuardedRunsLe.zero regions image s0).mono (by omega) (by omega), hOut0⟩
    | succ m ih =>
      intro hm
      obtain ⟨sm, rm, hIm⟩ := ih (by omega)
      obtain ⟨sm', rm', hIm'⟩ := hOutStep m sm (by omega) hIm
      have htri : upperTriCount (m + 1) = upperTriCount m + (m + 1) := by
        unfold upperTriCount; have : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
        rw [this, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      refine ⟨sm', (rm.thenDo rm').mono ?_ ?_, hIm'⟩ <;> (rw [htri]; nlinarith)
  obtain ⟨sf, rOut, hpcf, hcsf, hx23f, hmemf, hsavef, hyf⟩ := hOutRun k le_rfl
  have hge_k : (sf.getReg .x20).toNat ≤ (sf.getReg .x23).toNat := by
    rw [hx23f, hcsf .x20 (by decide) (by decide) (by decide) (by decide), hx20_0]
  obtain ⟨e1, re1, hpce1, hme1, hre1⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslM (k := 18) (by decide) hpcf) hpcf hge_k
      (pcAt_br base (by omega) (by decide) (by decide))
  have hsave_e1 : ∀ m, m < 10 → rdW e1 (regSave + 8 * m) = rdW s0 (regSave + 8 * m) := fun m hm => by
    rw [show rdW e1 _ = rdW sf _ by unfold rdW MachineState.getMem; rw [hme1]]; exact hsavef m hm
  obtain ⟨e2, re2, hpce2, hme2, hcse2⟩ :=
    dualMatVecZT_epilogue hslM hsave.toRead hret hpce1
      ((hre1 .x8).trans ((hcsf .x8 (by decide) (by decide) (by decide) (by decide)).trans hx8_0))
      ((hsave_e1 0 (by decide)).trans hs0) hra ((hsave_e1 1 (by decide)).trans hs1)
      ((hsave_e1 2 (by decide)).trans hs2) ((hsave_e1 3 (by decide)).trans hs3)
      ((hsave_e1 4 (by decide)).trans hs4) ((hsave_e1 5 (by decide)).trans hs5)
      ((hsave_e1 6 (by decide)).trans hs6) ((hsave_e1 7 (by decide)).trans hs7)
      ((hsave_e1 8 (by decide)).trans hs8) ((hsave_e1 9 (by decide)).trans hs9)
      (fun r hr h1 h8 h9 h18 h19 h20 h21 h22 h23 h24 =>
        (hre1 r).trans ((hcsf r hr h1 h23 h24).trans (hoth0 r hr h1 h8 h9 h18 h19 h20 h21 h22 h23 h24)))
  have hrun := ((r0.thenDo rOut).thenDo (GuardedRunsLe.of_exact re1)).thenDo re2
  refine ⟨e2, hrun.mono (by omega) (by omega), hpce2, hcse2,
    hmemf.trans (MemExcept.of_mem_eq (hme2.trans hme1) ModAll), ?_⟩
  funext j
  unfold readVecS
  have hmod_j : ((getU e2 (y_ptr + 8 * (2 * L) * j.val) (2 * L) : Nat) : Int) % (2 ^ (64 * (2 * L)) : Int) =
      (Zmatᵀ *ᵥ uvec) j % (2 ^ (64 * (2 * L)) : Int) := by
    rw [show 8 * (2 * L) * j.val = 8 * (j.val * (2 * L)) by ring,
        show getU e2 _ (2 * L) = getU sf _ (2 * L) from getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hme2, hme1]]
    exact hyf j.val j.isLt j.isLt
  exact getS_eq_of_modEq (by omega) hmod_j (hno_ovf j).1 (hno_ovf j).2

end Compressor.Dual
