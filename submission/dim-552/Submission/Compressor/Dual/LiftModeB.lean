import Submission.Compressor.Dual.Lift

/-!
# Mode B Exact Integer Lift `y = P (U z)` (`Compressor.Dual.LiftModeB`)

Relocatable RV64IM implementation and verification of `dualLiftModeBCode` (114 instructions):
- Reads compact packed column-major `int16_t` strictly upper entries of unimodular `U ∈ SL_k(ℤ)`
  sequentially via native 1-cycle `LH` (`step_lh_ex`).
- Reuses `biCopyCode` (`Compressor.Common.BigIntLeaf`) and `biAddMulSmallCode` /
  `biSubMulSmallCode` (`Compressor.Dual.Lift`), with ZERO divisions and ZERO heap scratch
  beyond 9-dword `regSave`.
- Proves exact correspondence with `Compressor.Dual.revVec (U *ᵥ z)` and bridges directly to
  `Compressor.Dual.modeB_lift_norm_eq`: `‖(A⁻¹)ᵀ y‖ = ‖(reversedDual A * castBasis U) z‖`!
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

/-- Helper: memory writes restricted to the union of two buffers `buf1` and `buf2`. -/
def MemOnlyInPair (s s' : State) (p1 e1 p2 e2 : Nat) : Prop :=
  ∀ a : Nat, a < 2 ^ 64 → (a < p1 ∨ e1 ≤ a) → (a < p2 ∨ e2 ≤ a) → rdW s' a = rdW s a

theorem MemOnlyInPair.trans {s1 s2 s3 : State} {p1 e1 p2 e2 : Nat}
    (h1 : MemOnlyInPair s1 s2 p1 e1 p2 e2) (h2 : MemOnlyInPair s2 s3 p1 e1 p2 e2) :
    MemOnlyInPair s1 s3 p1 e1 p2 e2 :=
  fun a ha h1' h2' => (h2 a ha h1' h2').trans (h1 a ha h1' h2')

theorem MemOnlyInPair.of_mem_eq {s1 s2 : State} (h : s2.mem = s1.mem) (p1 e1 p2 e2 : Nat) :
    MemOnlyInPair s1 s2 p1 e1 p2 e2 :=
  fun _ _ _ _ => by unfold rdW MachineState.getMem; rw [h]

private theorem alignToDword_ofNat {a : Nat} (_ha : a < 2 ^ 64) :
    alignToDword (BitVec.ofNat 64 a) = BitVec.ofNat 64 ((a / 8) * 8) := by
  unfold alignToDword
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
      BitVec.getLsbD_ofNat]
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
      have hpow : 8 ≤ 2 ^ i := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.div_eq_of_lt (by omega)]; decide
    rw [ht7, Bool.not_false, Bool.and_true,
        Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 8 * 2 ^ (i - 3) := by
      rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add, show 3 + (i - 3) = i by omega]
    have hd1 : a / 2 ^ i = (a / 8) / 2 ^ (i - 3) := by rw [hpow, Nat.div_div_eq_div_mul]
    have hd2 : ((a / 8) * 8) / 2 ^ i = (a / 8) / 2 ^ (i - 3) := by
      rw [hpow, Nat.mul_comm (a / 8) 8, Nat.mul_div_mul_left _ _ (by decide : 0 < 8)]
    rw [hd1, hd2]

private theorem save9_addr {reg : BitVec 64} {base : Nat} (m : Nat)
    (hreg : reg = BitVec.ofNat 64 base) (hm : m < 9) :
    reg + signExtend12 (BitVec.ofNat 12 (8 * m)) = BitVec.ofNat 64 (base + 8 * m) := by
  rw [hreg, sext12_ofNat (by omega), bv64_add]

-- =====================================================================
-- Section 1: `dualLiftModeBCode` (114 Instructions)
-- =====================================================================

/-- Main driver of `dualLiftModeBCode` (64 instrs, indices `0..63`):
calls `biAddMulSmallCode` at `+64`, `biSubMulSmallCode` at `+84`, `biCopyCode` at `+104`. -/
def dualLiftModeBMain : List Instruction :=
  [ .base (.SD   .x15 .x1  (0 : BitVec 12))          -- 0:  regSave[0] = ra
  , .base (.SD   .x15 .x8  (8 : BitVec 12))          -- 1:  regSave[1] = s0
  , .base (.SD   .x15 .x9  (16 : BitVec 12))         -- 2:  regSave[2] = s1
  , .base (.SD   .x15 .x18 (24 : BitVec 12))         -- 3:  regSave[3] = s2
  , .base (.SD   .x15 .x19 (32 : BitVec 12))         -- 4:  regSave[4] = s3
  , .base (.SD   .x15 .x20 (40 : BitVec 12))         -- 5:  regSave[5] = s4
  , .base (.SD   .x15 .x21 (48 : BitVec 12))         -- 6:  regSave[6] = s5
  , .base (.SD   .x15 .x22 (56 : BitVec 12))         -- 7:  regSave[7] = s6
  , .base (.SD   .x15 .x23 (64 : BitVec 12))         -- 8:  regSave[8] = s7
  , .base (.ADDI .x8  .x15 (0 : BitVec 12))          -- 9:  s0 = regSave
  , .base (.ADDI .x9  .x10 (0 : BitVec 12))          -- 10: s1 = y_ptr
  , .base (.ADDI .x18 .x11 (0 : BitVec 12))          -- 11: s2 = u_ptr = U_ptr
  , .base (.ADDI .x19 .x12 (0 : BitVec 12))          -- 12: s3 = z_ptr
  , .base (.ADDI .x20 .x13 (0 : BitVec 12))          -- 13: s4 = k
  , .base (.ADDI .x21 .x14 (0 : BitVec 12))          -- 14: s5 = L
  , .base (.ADDI .x22 .x0  (0 : BitVec 12))          -- 15: s6 = i = 0
  -- Init loop: y[k - 1 - i] := z[i] for i = 0..k-1
  , .base (.BGEU .x22 .x20 (relBranchOff 16 29))     -- 16: if i >= k goto 29
  , .base (.SUB  .x5  .x20 .x22)                     -- 17: k - i
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1)))   -- 18: k - 1 - i
  , .base (.MUL  .x5  .x5  .x21)                     -- 19: (k - 1 - i) * L
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))           -- 20: 8 * (k - 1 - i) * L
  , .base (.ADD  .x10 .x9  .x5)                      -- 21: dst = y_ptr + 8*L*(k - 1 - i)
  , .base (.MUL  .x6  .x22 .x21)                     -- 22: i * L
  , .base (.SLLI .x6  .x6  (3 : BitVec 6))           -- 23: 8 * i * L
  , .base (.ADD  .x11 .x19 .x6)                      -- 24: src = z_ptr + 8*L*i
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))          -- 25: L
  , .base (.JAL  .x1  (relJalOff 26 104))            -- 26: call biCopyCode (+104)
  , .base (.ADDI .x22 .x22 (1 : BitVec 12))          -- 27: i++
  , .base (.JAL  .x0  (relJalOff 28 16))             -- 28: goto 16
  -- Accumulate loop: for j = 1..k-1, for i = 0..j-1: y[k-1-i] += U[i, j] * z[j]
  , .base (.ADDI .x22 .x0  (1 : BitVec 12))          -- 29: j = 1
  , .base (.BGEU .x22 .x20 (relBranchOff 30 54))     -- 30: if j >= k goto 54 (epilogue)
  , .base (.ADDI .x23 .x0  (0 : BitVec 12))          -- 31: i = 0
  , .base (.BGEU .x23 .x22 (relBranchOff 32 52))     -- 32: if i >= j goto 52 (j++)
  , .base (.LH   .x13 .x18 (0 : BitVec 12))          -- 33: u = sext16(memH[u_ptr])
  , .base (.ADDI .x18 .x18 (2 : BitVec 12))          -- 34: u_ptr += 2
  , .base (.BEQ  .x13 .x0  (relBranchOff 35 50))     -- 35: if u == 0 goto 50
  , .base (.SUB  .x5  .x20 .x23)                     -- 36: k - i
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1)))   -- 37: k - 1 - i
  , .base (.MUL  .x5  .x5  .x21)                     -- 38: (k - 1 - i) * L
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))           -- 39: 8 * (k - 1 - i) * L
  , .base (.ADD  .x10 .x9  .x5)                      -- 40: py = y_ptr + 8*L*(k - 1 - i)
  , .base (.MUL  .x6  .x22 .x21)                     -- 41: j * L
  , .base (.SLLI .x6  .x6  (3 : BitVec 6))           -- 42: 8 * j * L
  , .base (.ADD  .x11 .x19 .x6)                      -- 43: pz = z_ptr + 8*L*j
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))          -- 44: L
  , .base (.BLT  .x13 .x0  (relBranchOff 45 48))     -- 45: if u <_s 0 goto 48
  , .base (.JAL  .x1  (relJalOff 46 64))             -- 46: call biAddMulSmallCode (+64)
  , .base (.JAL  .x0  (relJalOff 47 50))             -- 47: goto 50
  , .base (.SUB  .x13 .x0  .x13)                     -- 48: au = -u
  , .base (.JAL  .x1  (relJalOff 49 84))             -- 49: call biSubMulSmallCode (+84)
  , .base (.ADDI .x23 .x23 (1 : BitVec 12))          -- 50: i++
  , .base (.JAL  .x0  (relJalOff 51 32))             -- 51: goto 32
  , .base (.ADDI .x22 .x22 (1 : BitVec 12))          -- 52: j++
  , .base (.JAL  .x0  (relJalOff 53 30))             -- 53: goto 30
  -- Epilogue (54..63, 10 instrs)
  , .base (.LD   .x1  .x8  (0 : BitVec 12))          -- 54: restore ra
  , .base (.LD   .x9  .x8  (16 : BitVec 12))         -- 55: restore s1
  , .base (.LD   .x18 .x8  (24 : BitVec 12))         -- 56: restore s2
  , .base (.LD   .x19 .x8  (32 : BitVec 12))         -- 57: restore s3
  , .base (.LD   .x20 .x8  (40 : BitVec 12))         -- 58: restore s4
  , .base (.LD   .x21 .x8  (48 : BitVec 12))         -- 59: restore s5
  , .base (.LD   .x22 .x8  (56 : BitVec 12))         -- 60: restore s6
  , .base (.LD   .x23 .x8  (64 : BitVec 12))         -- 61: restore s7
  , .base (.LD   .x8  .x8  (8 : BitVec 12))          -- 62: restore s0 LAST
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 63: ret
  ]

/-- Full relocatable Mode B exact integer lift `y = P (U z)` (114 instructions):
`dualLiftModeBMain` (64) + `biAddMulSmallCode` (20) + `biSubMulSmallCode` (20) + `biCopyCode` (10).
Args: `x10 = y_ptr` (`k*L` limbs), `x11 = U_ptr` (`colUpperCount k` halfwords),
`x12 = z_ptr` (`k*L` limbs), `x13 = k`, `x14 = L`, `x15 = regSave` (9 dwords). -/
def dualLiftModeBCode : List Instruction :=
  dualLiftModeBMain ++ biAddMulSmallCode ++ biSubMulSmallCode ++ biCopyCode

theorem dualLiftModeBCode_encodable : dualLiftModeBCode.all isEncodable = true := by decide

-- =====================================================================
-- Section 2: Pure Modular Sum Helpers & Prologue/Epilogue Lemmas
-- =====================================================================

/-- Partial column-major sum of `(U *ᵥ z)[r]` using columns `< j_lim`. -/
def modeBPartialSum {k : Nat} (U : IntMat k) (z : IntVec k) (r : Fin k) (j_lim : Nat) : Int :=
  z r + ∑ j ∈ Finset.Ico (r.val + 1) j_lim,
    if h : j < k then U r ⟨j, h⟩ * z ⟨j, h⟩ else 0

private theorem modeBPartialSum_one {k : Nat} (U : IntMat k) (z : IntVec k) (r : Fin k) :
    modeBPartialSum U z r 1 = z r := by
  unfold modeBPartialSum
  rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, add_zero]

private theorem modeBPartialSum_succ_eq {k : Nat} (U : IntMat k) (z : IntVec k)
    (r : Fin k) {j : Nat} (hjk : j < k) (hrj : r.val < j) :
    modeBPartialSum U z r (j + 1) = modeBPartialSum U z r j + U r ⟨j, hjk⟩ * z ⟨j, hjk⟩ := by
  unfold modeBPartialSum
  have hico : Finset.Ico (r.val + 1) (j + 1) = insert j (Finset.Ico (r.val + 1) j) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hico, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
  simp only [hjk, ↓reduceDIte]; ring

private theorem modeBPartialSum_succ_ge {k : Nat} (U : IntMat k) (z : IntVec k)
    (r : Fin k) {j : Nat} (hrj : j ≤ r.val) :
    modeBPartialSum U z r (j + 1) = modeBPartialSum U z r j := by
  unfold modeBPartialSum
  rw [Finset.Ico_eq_empty_of_le (by omega), Finset.Ico_eq_empty_of_le (by omega)]

private theorem modeBPartialSum_full {k : Nat} (s : State) (U_ptr : Nat) (z : IntVec k) (r : Fin k) :
    modeBPartialSum (readUnitUpperH16Mat s U_ptr k) z r k =
      ((readUnitUpperH16Mat s U_ptr k) *ᵥ z) r := by
  unfold modeBPartialSum
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∑ j : Fin k, readUnitUpperH16Mat s U_ptr k r j * z j =
      readUnitUpperH16Mat s U_ptr k r r * z r +
      ∑ j ∈ Finset.univ.filter (fun j : Fin k => r.val < j.val), readUnitUpperH16Mat s U_ptr k r j * z j := by
    have h1 := (Finset.add_sum_erase Finset.univ (fun j : Fin k => readUnitUpperH16Mat s U_ptr k r j * z j) (Finset.mem_univ r)).symm
    rw [h1]; congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase r) (fun j : Fin k => r.val < j.val)]
    have hzero : ∑ j ∈ (Finset.univ.erase r).filter (fun j : Fin k => ¬r.val < j.val),
        readUnitUpperH16Mat s U_ptr k r j * z j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : j ≠ r := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
      have hle : ¬r.val < j.val := (Finset.mem_filter.mp hj).2
      have hlt : j.val < r.val := by have := Fin.val_ne_of_ne hne; omega
      rw [readUnitUpperH16Mat_isUpperTriangular s U_ptr k hlt, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    constructor
    · exact fun ⟨_, h⟩ => h
    · exact fun h => ⟨fun he => by subst he; omega, h⟩
  rw [hsplit, readUnitUpperH16Mat_diag, one_mul]; congr 1
  refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_Ico.mp hx).2⟩) ?_ ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (Finset.mem_Ico.mp hx).1
  · intro x1 _ x2 _ h; exact congrArg Fin.val h
  · intro j hj
    refine ⟨j.val, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hj).2; omega, j.isLt⟩, rfl⟩
  · intro x hx
    have hxk : x < k := (Finset.mem_Ico.mp hx).2
    simp only [hxk, ↓reduceDIte]

private theorem dualLiftModeB_save {regions : MemoryRegions} {image : Image}
    {base y_ptr U_ptr z_ptr k L regSave : Nat} {s : State}
    (hslice : SliceAt image base dualLiftModeBCode)
    (hsave : BufOk regions image regSave 9 true)
    (hpc : s.pc = pcAt base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 y_ptr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 U_ptr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 z_ptr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 k)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 L)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 regSave) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' 16 16 ∧
      s'.pc = pcAt (base + 16) ∧
      MemOnlyIn s s' regSave (regSave + 72) ∧
      rdW s' (regSave + 0) = s.getReg .x1 ∧ rdW s' (regSave + 8) = s.getReg .x8 ∧
      rdW s' (regSave + 16) = s.getReg .x9 ∧ rdW s' (regSave + 24) = s.getReg .x18 ∧
      rdW s' (regSave + 32) = s.getReg .x19 ∧ rdW s' (regSave + 40) = s.getReg .x20 ∧
      rdW s' (regSave + 48) = s.getReg .x21 ∧ rdW s' (regSave + 56) = s.getReg .x22 ∧
      rdW s' (regSave + 64) = s.getReg .x23 ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x8 → r ≠ .x9 → r ≠ .x18 →
        r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → s'.getReg r = s.getReg r) ∧
      s'.getReg .x8 = BitVec.ofNat 64 regSave ∧ s'.getReg .x9 = BitVec.ofNat 64 y_ptr ∧
      s'.getReg .x18 = BitVec.ofNat 64 U_ptr ∧ s'.getReg .x19 = BitVec.ofNat 64 z_ptr ∧
      s'.getReg .x20 = BitVec.ofNat 64 k ∧ s'.getReg .x21 = BitVec.ofNat 64 L ∧
      s'.getReg .x22 = BitVec.ofNat 64 0 := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hw0, hf0, hr1⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 hsave (by decide) (save9_addr 0 hx15 (by decide))
  obtain ⟨s2, r2, hpc2, hw1, hf1, hr2⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 hsave (by decide) (save9_addr 1 ((hr1 .x15).trans hx15) (by decide))
  obtain ⟨s3, r3, hpc3, hw2, hf2, hr3⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 hsave (by decide) (save9_addr 2 ((hr2 .x15).trans ((hr1 .x15).trans hx15)) (by decide))
  obtain ⟨s4, r4, hpc4, hw3, hf3, hr4⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 hsave (by decide) (save9_addr 3 ((hr3 .x15).trans ((hr2 .x15).trans ((hr1 .x15).trans hx15))) (by decide))
  obtain ⟨s5, r5, hpc5, hw4, hf4, hr5⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4) hpc4 hsave (by decide) (save9_addr 4 ((hr4 .x15).trans ((hr3 .x15).trans ((hr2 .x15).trans ((hr1 .x15).trans hx15)))) (by decide))
  obtain ⟨s6, r6, hpc6, hw5, hf5, hr6⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc5) hpc5 hsave (by decide) (save9_addr 5 ((hr5 .x15).trans ((hr4 .x15).trans ((hr3 .x15).trans ((hr2 .x15).trans ((hr1 .x15).trans hx15))))) (by decide))
  obtain ⟨s7, r7, hpc7, hw6, hf6, hr7⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc6) hpc6 hsave (by decide) (save9_addr 6 ((hr6 .x15).trans ((hr5 .x15).trans ((hr4 .x15).trans ((hr3 .x15).trans ((hr2 .x15).trans ((hr1 .x15).trans hx15)))))) (by decide))
  obtain ⟨s8, r8, hpc8, hw7, hf7, hr8⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc7) hpc7 hsave (by decide) (save9_addr 7 ((hr7 .x15).trans ((hr6 .x15).trans ((hr5 .x15).trans ((hr4 .x15).trans ((hr3 .x15).trans ((hr2 .x15).trans ((hr1 .x15).trans hx15))))))) (by decide))
  obtain ⟨s9, r9, hpc9, hw8, hf8, hr9⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc8) hpc8 hsave (by decide) (save9_addr 8 ((hr8 .x15).trans ((hr7 .x15).trans ((hr6 .x15).trans ((hr5 .x15).trans ((hr4 .x15).trans ((hr3 .x15).trans ((hr2 .x15).trans ((hr1 .x15).trans hx15)))))))) (by decide))
  have hr_s9 : ∀ r, s9.getReg r = s.getReg r := fun r =>
    (hr9 r).trans ((hr8 r).trans ((hr7 r).trans ((hr6 r).trans ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r))))))))
  obtain ⟨s10, r10, hpc10, hm10, hx8_10, hr10⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc9) hpc9 (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx9_11, hr11⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc10) hpc10 (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx18_12, hr12⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc11) hpc11 (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx19_13, hr13⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpc12) hpc12 (by decide)
  obtain ⟨s14, r14, hpc14, hm14, hx20_14, hr14⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpc13) hpc13 (by decide)
  obtain ⟨s15, r15, hpc15, hm15, hx21_15, hr15⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc14) hpc14 (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx22_16, hr16⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpc15) hpc15 (by decide)
  rw [sext12_zero] at hx22_16
  have hm16_9 : s16.mem = s9.mem := hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans hm10)))))
  have hlt64 := hsave.lt_pow64
  have hmem : MemOnlyIn s s16 regSave (regSave + 72) := fun a ha hd => by
    rw [show rdW s16 a = rdW s9 a by unfold rdW MachineState.getMem; rw [hm16_9]]
    rw [hf8 a ha (by omega), hf7 a ha (by omega), hf6 a ha (by omega), hf5 a ha (by omega),
        hf4 a ha (by omega), hf3 a ha (by omega), hf2 a ha (by omega), hf1 a ha (by omega), hf0 a ha (by omega)]
  have hrun := (((((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15).thenDo r16)
  refine ⟨s16, (GuardedRunsLe.of_exact hrun).mono (by omega) (by omega), hpc16, hmem,
    by rw [show rdW s16 _ = rdW s9 _ by unfold rdW MachineState.getMem; rw [hm16_9], hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), hf1 _ (by omega) (by omega)]; exact hw0,
    by rw [show rdW s16 _ = rdW s9 _ by unfold rdW MachineState.getMem; rw [hm16_9], hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), hw1]; exact hr1 .x8,
    by rw [show rdW s16 _ = rdW s9 _ by unfold rdW MachineState.getMem; rw [hm16_9], hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hw2]; exact (hr2 .x9).trans (hr1 .x9),
    by rw [show rdW s16 _ = rdW s9 _ by unfold rdW MachineState.getMem; rw [hm16_9], hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hw3]; exact (hr3 .x18).trans ((hr2 .x18).trans (hr1 .x18)),
    by rw [show rdW s16 _ = rdW s9 _ by unfold rdW MachineState.getMem; rw [hm16_9], hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hw4]; exact (hr4 .x19).trans ((hr3 .x19).trans ((hr2 .x19).trans (hr1 .x19))),
    by rw [show rdW s16 _ = rdW s9 _ by unfold rdW MachineState.getMem; rw [hm16_9], hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hw5]; exact (hr5 .x20).trans ((hr4 .x20).trans ((hr3 .x20).trans ((hr2 .x20).trans (hr1 .x20)))),
    by rw [show rdW s16 _ = rdW s9 _ by unfold rdW MachineState.getMem; rw [hm16_9], hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hw6]; exact (hr6 .x21).trans ((hr5 .x21).trans ((hr4 .x21).trans ((hr3 .x21).trans ((hr2 .x21).trans (hr1 .x21))))),
    by rw [show rdW s16 _ = rdW s9 _ by unfold rdW MachineState.getMem; rw [hm16_9], hf8 _ (by omega) (by omega), hw7]; exact (hr7 .x22).trans ((hr6 .x22).trans ((hr5 .x22).trans ((hr4 .x22).trans ((hr3 .x22).trans ((hr2 .x22).trans (hr1 .x22)))))),
    by rw [show rdW s16 _ = rdW s9 _ by unfold rdW MachineState.getMem; rw [hm16_9], hw8]; exact (hr8 .x23).trans ((hr7 .x23).trans ((hr6 .x23).trans ((hr5 .x23).trans ((hr4 .x23).trans ((hr3 .x23).trans ((hr2 .x23).trans (hr1 .x23))))))),
    fun r _ _ h8 h9 h18 h19 h20 h21 h22 _ =>
      (hr16 r h22).trans ((hr15 r h21).trans ((hr14 r h20).trans ((hr13 r h19).trans
        ((hr12 r h18).trans ((hr11 r h9).trans ((hr10 r h8).trans (hr_s9 r))))))),
    (hr16 .x8 (by decide)).trans ((hr15 .x8 (by decide)).trans ((hr14 .x8 (by decide)).trans ((hr13 .x8 (by decide)).trans ((hr12 .x8 (by decide)).trans ((hr11 .x8 (by decide)).trans (hx8_10.trans ((hr_s9 .x15).trans hx15))))))),
    (hr16 .x9 (by decide)).trans ((hr15 .x9 (by decide)).trans ((hr14 .x9 (by decide)).trans ((hr13 .x9 (by decide)).trans ((hr12 .x9 (by decide)).trans (hx9_11.trans ((hr10 .x10 (by decide)).trans ((hr_s9 .x10).trans hx10))))))),
    (hr16 .x18 (by decide)).trans ((hr15 .x18 (by decide)).trans ((hr14 .x18 (by decide)).trans ((hr13 .x18 (by decide)).trans (hx18_12.trans ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans ((hr_s9 .x11).trans hx11))))))),
    (hr16 .x19 (by decide)).trans ((hr15 .x19 (by decide)).trans ((hr14 .x19 (by decide)).trans (hx19_13.trans ((hr12 .x12 (by decide)).trans ((hr11 .x12 (by decide)).trans ((hr10 .x12 (by decide)).trans ((hr_s9 .x12).trans hx12))))))),
    (hr16 .x20 (by decide)).trans ((hr15 .x20 (by decide)).trans (hx20_14.trans ((hr13 .x13 (by decide)).trans ((hr12 .x13 (by decide)).trans ((hr11 .x13 (by decide)).trans ((hr10 .x13 (by decide)).trans ((hr_s9 .x13).trans hx13))))))),
    (hr16 .x21 (by decide)).trans (hx21_15.trans ((hr14 .x14 (by decide)).trans ((hr13 .x14 (by decide)).trans ((hr12 .x14 (by decide)).trans ((hr11 .x14 (by decide)).trans ((hr10 .x14 (by decide)).trans ((hr_s9 .x14).trans hx14))))))),
    hx22_16⟩

private theorem dualLiftModeB_epilogue {regions : MemoryRegions} {image : Image}
    {base regSave ret : Nat} {s sInit : State}
    (hslice : SliceAt image base dualLiftModeBCode)
    (hsave : BufOk regions image regSave 9 false)
    (hret : 0x1000 + 4 * ret < 2 ^ 64) (hpc : s.pc = pcAt (base + 54))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 regSave)
    (hs0 : rdW s (regSave + 0) = sInit.getReg .x1) (hra : sInit.getReg .x1 = pcAt ret)
    (hs1 : rdW s (regSave + 8) = sInit.getReg .x8) (hs2 : rdW s (regSave + 16) = sInit.getReg .x9)
    (hs3 : rdW s (regSave + 24) = sInit.getReg .x18) (hs4 : rdW s (regSave + 32) = sInit.getReg .x19)
    (hs5 : rdW s (regSave + 40) = sInit.getReg .x20) (hs6 : rdW s (regSave + 48) = sInit.getReg .x21)
    (hs7 : rdW s (regSave + 56) = sInit.getReg .x22) (hs8 : rdW s (regSave + 64) = sInit.getReg .x23)
    (hoth : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x8 → r ≠ .x9 → r ≠ .x18 →
      r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → s.getReg r = sInit.getReg r) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' 10 10 ∧ s'.pc = pcAt ret ∧ s'.mem = s.mem ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = sInit.getReg r) := by
  obtain ⟨s1, r1, hpc1, hm1, hx1_1, hr1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 54) (by decide) hpc) hpc hsave (by decide) (save9_addr 0 hx8 (by decide)) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx9_2, hr2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 55) (by decide) hpc1) hpc1 hsave (by decide) (save9_addr 2 ((hr1 .x8 (by decide)).trans hx8) (by decide)) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx18_3, hr3⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 56) (by decide) hpc2) hpc2 hsave (by decide) (save9_addr 3 ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hx8)) (by decide)) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx19_4, hr4⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 57) (by decide) hpc3) hpc3 hsave (by decide) (save9_addr 4 ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hx8))) (by decide)) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx20_5, hr5⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 58) (by decide) hpc4) hpc4 hsave (by decide) (save9_addr 5 ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hx8)))) (by decide)) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx21_6, hr6⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 59) (by decide) hpc5) hpc5 hsave (by decide) (save9_addr 6 ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hx8))))) (by decide)) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx22_7, hr7⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 60) (by decide) hpc6) hpc6 hsave (by decide) (save9_addr 7 ((hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hx8)))))) (by decide)) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx23_8, hr8⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 61) (by decide) hpc7) hpc7 hsave (by decide) (save9_addr 8 ((hr7 .x8 (by decide)).trans ((hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hx8))))))) (by decide)) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx8_9, hr9⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 62) (by decide) hpc8) hpc8 hsave (by decide) (save9_addr 1 ((hr8 .x8 (by decide)).trans ((hr7 .x8 (by decide)).trans ((hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hx8)))))))) (by decide)) (by decide)
  have hx1_9 : s9.getReg .x1 = sInit.getReg .x1 :=
    (hr9 .x1 (by decide)).trans ((hr8 .x1 (by decide)).trans ((hr7 .x1 (by decide)).trans ((hr6 .x1 (by decide)).trans
      ((hr5 .x1 (by decide)).trans ((hr4 .x1 (by decide)).trans ((hr3 .x1 (by decide)).trans ((hr2 .x1 (by decide)).trans (hx1_1.trans hs0))))))))
  obtain ⟨s10, r10, hpc10, hm10, hr10⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 63) (by decide) hpc9) hpc9 (hx1_9.trans hra) hret
  have hrun := ((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10
  refine ⟨s10, (GuardedRunsLe.of_exact hrun).mono (by omega) (by omega), hpc10,
    hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))), fun r hr => ?_⟩
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hr10 .x1).trans hx1_9
  · rw [hr10 .x8, hx8_9]; unfold rdW MachineState.getMem at hs1 ⊢; rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hs1
  · rw [hr10 .x9, hr9 .x9 (by decide), hr8 .x9 (by decide), hr7 .x9 (by decide), hr6 .x9 (by decide), hr5 .x9 (by decide), hr4 .x9 (by decide), hr3 .x9 (by decide), hx9_2]; unfold rdW MachineState.getMem at hs2 ⊢; rw [hm1]; exact hs2
  · rw [hr10 .x18, hr9 .x18 (by decide), hr8 .x18 (by decide), hr7 .x18 (by decide), hr6 .x18 (by decide), hr5 .x18 (by decide), hr4 .x18 (by decide), hx18_3]; unfold rdW MachineState.getMem at hs3 ⊢; rw [hm2, hm1]; exact hs3
  · rw [hr10 .x19, hr9 .x19 (by decide), hr8 .x19 (by decide), hr7 .x19 (by decide), hr6 .x19 (by decide), hr5 .x19 (by decide), hx19_4]; unfold rdW MachineState.getMem at hs4 ⊢; rw [hm3, hm2, hm1]; exact hs4
  · rw [hr10 .x20, hr9 .x20 (by decide), hr8 .x20 (by decide), hr7 .x20 (by decide), hr6 .x20 (by decide), hx20_5]; unfold rdW MachineState.getMem at hs5 ⊢; rw [hm4, hm3, hm2, hm1]; exact hs5
  · rw [hr10 .x21, hr9 .x21 (by decide), hr8 .x21 (by decide), hr7 .x21 (by decide), hx21_6]; unfold rdW MachineState.getMem at hs6 ⊢; rw [hm5, hm4, hm3, hm2, hm1]; exact hs6
  · rw [hr10 .x22, hr9 .x22 (by decide), hr8 .x22 (by decide), hx22_7]; unfold rdW MachineState.getMem at hs7 ⊢; rw [hm6, hm5, hm4, hm3, hm2, hm1]; exact hs7
  · rw [hr10 .x23, hr9 .x23 (by decide), hx23_8]; unfold rdW MachineState.getMem at hs8 ⊢; rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hs8
  · exact (hr10 .x24).trans ((hr9 .x24 (by decide)).trans ((hr8 .x24 (by decide)).trans ((hr7 .x24 (by decide)).trans ((hr6 .x24 (by decide)).trans ((hr5 .x24 (by decide)).trans ((hr4 .x24 (by decide)).trans ((hr3 .x24 (by decide)).trans ((hr2 .x24 (by decide)).trans ((hr1 .x24 (by decide)).trans (hoth .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))))
  · exact (hr10 .x25).trans ((hr9 .x25 (by decide)).trans ((hr8 .x25 (by decide)).trans ((hr7 .x25 (by decide)).trans ((hr6 .x25 (by decide)).trans ((hr5 .x25 (by decide)).trans ((hr4 .x25 (by decide)).trans ((hr3 .x25 (by decide)).trans ((hr2 .x25 (by decide)).trans ((hr1 .x25 (by decide)).trans (hoth .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))))
  · exact (hr10 .x26).trans ((hr9 .x26 (by decide)).trans ((hr8 .x26 (by decide)).trans ((hr7 .x26 (by decide)).trans ((hr6 .x26 (by decide)).trans ((hr5 .x26 (by decide)).trans ((hr4 .x26 (by decide)).trans ((hr3 .x26 (by decide)).trans ((hr2 .x26 (by decide)).trans ((hr1 .x26 (by decide)).trans (hoth .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))))
  · exact (hr10 .x27).trans ((hr9 .x27 (by decide)).trans ((hr8 .x27 (by decide)).trans ((hr7 .x27 (by decide)).trans ((hr6 .x27 (by decide)).trans ((hr5 .x27 (by decide)).trans ((hr4 .x27 (by decide)).trans ((hr3 .x27 (by decide)).trans ((hr2 .x27 (by decide)).trans ((hr1 .x27 (by decide)).trans (hoth .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))))

-- =====================================================================
-- Section 3: Init Loop & Inner/Outer Accumulate Loops
-- =====================================================================

private theorem dualLiftModeB_init_loop {regions : MemoryRegions} {image : Image}
    {base y_ptr z_ptr k L : Nat} {s sInit : State}
    (hslice : SliceAt image base dualLiftModeBCode)
    (hy : BufOk regions image y_ptr (k * L) true)
    (hz : BufOk regions image z_ptr (k * L) false)
    (hdisj_yz : y_ptr + 8 * (k * L) ≤ z_ptr ∨ z_ptr + 8 * (k * L) ≤ y_ptr)
    (hLpos : 0 < L) (hkL : k * L < 2 ^ 61) (hbase27 : 0x1000 + 4 * (base + 27) < 2 ^ 64)
    (hpc : s.pc = pcAt (base + 16))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 y_ptr)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 z_ptr)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 k)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 L)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 0)
    (hz_eq : ∀ j, j < k → getU s (z_ptr + 8 * L * j) L = getU sInit (z_ptr + 8 * L * j) L) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' (1 + k * (16 + 8 * L)) (1 + k * (18 + 8 * L)) ∧
      s'.pc = pcAt (base + 29) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x22 → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' y_ptr (y_ptr + 8 * (k * L)) ∧
      (∀ r : Fin k, getU s' (y_ptr + 8 * L * (k - 1 - r.val)) L = getU sInit (z_ptr + 8 * L * r.val) L) := by
  have hk61 : k < 2 ^ 61 := by have : k * 1 ≤ k * L := Nat.mul_le_mul_left k hLpos; omega
  have hslCopy : SliceAt image (base + 104) biCopyCode := hslice.of_subslice_eq (off := 104) (by decide) rfl
  let Inv : Nat → State → Prop := fun i st =>
    st.pc = pcAt (base + 16) ∧
    (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x22 → st.getReg r = s.getReg r) ∧
    st.getReg .x22 = BitVec.ofNat 64 i ∧
    (∀ r, r < i → getU st (y_ptr + 8 * L * (k - 1 - r)) L = getU sInit (z_ptr + 8 * L * r) L) ∧
    (∀ j, j < k → getU st (z_ptr + 8 * L * j) L = getU sInit (z_ptr + 8 * L * j) L)
  have h0 : Inv 0 s := ⟨hpc, fun _ _ _ _ => rfl, hx22, fun _ hr => absurd hr (Nat.not_lt_zero _), hz_eq⟩
  have hstep : ∀ i st, i < k → Inv i st →
      ∃ st', GuardedRunsLe regions image st st' (16 + 8 * L) (18 + 8 * L) ∧
        MemOnlyIn st st' y_ptr (y_ptr + 8 * (k * L)) ∧ Inv (i + 1) st' := by
    intro i st hi ⟨hpc_i, hcs_i, hx22_i, hdone_i, hz_i⟩
    have hlt_ik : (st.getReg .x22).toNat < (st.getReg .x20).toNat := by
      rw [hx22_i, hcs_i .x20 (by decide) (by decide) (by decide), hx20, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hi
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpc_i) hpc_i hlt_ik
    obtain ⟨t2, rt2, hpct2, hmt2, hx5_2, hrt2⟩ := step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpct1) hpct1 (by decide)
    obtain ⟨t3, rt3, hpct3, hmt3, hx5_3, hrt3⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpct2) hpct2 (by decide)
    obtain ⟨t4, rt4, hpct4, hmt4, hx5_4, hrt4⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpct3) hpct3 (by decide)
    obtain ⟨t5, rt5, hpct5, hmt5, hx5_5, hrt5⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpct4) hpct4 (by decide)
    obtain ⟨t6, rt6, hpct6, hmt6, hx10_6, hrt6⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpct5) hpct5 (by decide)
    obtain ⟨t7, rt7, hpct7, hmt7, hx6_7, hrt7⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpct6) hpct6 (by decide)
    obtain ⟨t8, rt8, hpct8, hmt8, hx6_8, hrt8⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpct7) hpct7 (by decide)
    obtain ⟨t9, rt9, hpct9, hmt9, hx11_9, hrt9⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpct8) hpct8 (by decide)
    obtain ⟨t10, rt10, hpct10, hmt10, hx12_10, hrt10⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hpct9) hpct9 (by decide)
    obtain ⟨t11, rt11, hpct11, hmt11, hx1_11, hrt11⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hpct10) hpct10
        (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
    have hcs_t11 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t11.getReg r = st.getReg r := fun r hr h1 => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hrt11 r h1).trans ((hrt10 r hne.2.2.2.2).trans ((hrt9 r hne.2.2.2.1).trans ((hrt8 r hne.2.1).trans
        ((hrt7 r hne.2.1).trans ((hrt6 r hne.2.2.1).trans ((hrt5 r hne.1).trans ((hrt4 r hne.1).trans
          ((hrt3 r hne.1).trans ((hrt2 r hne.1).trans (hrt1 r))))))))))
    have hx5_ki : t2.getReg .x5 = BitVec.ofNat 64 (k - i) := by
      rw [hx5_2, hrt1 .x20, hcs_i .x20 (by decide) (by decide) (by decide), hx20, hrt1 .x22, hx22_i]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
    have hx5_k1i : t3.getReg .x5 = BitVec.ofNat 64 (k - 1 - i) := by
      rw [hx5_3, hx5_ki, bv64_sub_one (by omega) (by omega), show k - i - 1 = k - 1 - i by omega]
    have hle_k1i : (k - 1 - i) * L < 2 ^ 61 := by
      have : (k - 1 - i) * L ≤ k * L := Nat.mul_le_mul_right L (by omega); omega
    have hle_i : i * L < 2 ^ 61 := by
      have : i * L ≤ k * L := Nat.mul_le_mul_right L (by omega); omega
    have hx10_11 : t11.getReg .x10 = BitVec.ofNat 64 (y_ptr + 8 * L * (k - 1 - i)) := by
      rw [hrt11 .x10 (by decide), hrt10 .x10 (by decide), hrt9 .x10 (by decide), hrt8 .x10 (by decide),
          hrt7 .x10 (by decide), hx10_6, hrt5 .x9 (by decide), hrt4 .x9 (by decide), hrt3 .x9 (by decide),
          hrt2 .x9 (by decide), hrt1 .x9, hcs_i .x9 (by decide) (by decide) (by decide), hx9,
          hx5_5, hx5_4, hx5_k1i, hrt3 .x21 (by decide), hrt2 .x21 (by decide), hrt1 .x21,
          hcs_i .x21 (by decide) (by decide) (by decide), hx21, ← BitVec.ofNat_mul, slli3_eq_mul8 hle_k1i, bv64_add]
      congr 1; ring
    have hx11_11 : t11.getReg .x11 = BitVec.ofNat 64 (z_ptr + 8 * L * i) := by
      rw [hrt11 .x11 (by decide), hrt10 .x11 (by decide), hx11_9, hrt8 .x19 (by decide), hrt7 .x19 (by decide),
          hrt6 .x19 (by decide), hrt5 .x19 (by decide), hrt4 .x19 (by decide), hrt3 .x19 (by decide),
          hrt2 .x19 (by decide), hrt1 .x19, hcs_i .x19 (by decide) (by decide) (by decide), hx19,
          hx6_8, hx6_7, hrt6 .x22 (by decide), hrt5 .x22 (by decide), hrt4 .x22 (by decide),
          hrt3 .x22 (by decide), hrt2 .x22 (by decide), hrt1 .x22, hx22_i,
          hrt6 .x21 (by decide), hrt5 .x21 (by decide), hrt4 .x21 (by decide), hrt3 .x21 (by decide),
          hrt2 .x21 (by decide), hrt1 .x21, hcs_i .x21 (by decide) (by decide) (by decide), hx21,
          ← BitVec.ofNat_mul, slli3_eq_mul8 hle_i, bv64_add]
      congr 1; ring
    have hx12_11 : t11.getReg .x12 = BitVec.ofNat 64 L :=
      (hrt11 .x12 (by decide)).trans (hx12_10.trans ((hrt9 .x21 (by decide)).trans ((hrt8 .x21 (by decide)).trans
        ((hrt7 .x21 (by decide)).trans ((hrt6 .x21 (by decide)).trans ((hrt5 .x21 (by decide)).trans
          ((hrt4 .x21 (by decide)).trans ((hrt3 .x21 (by decide)).trans ((hrt2 .x21 (by decide)).trans
            ((hrt1 .x21).trans ((hcs_i .x21 (by decide) (by decide) (by decide)).trans hx21)))))))))))
    have hy_i : BufOk regions image (y_ptr + 8 * L * (k - 1 - i)) L true := by
      rw [show y_ptr + 8 * L * (k - 1 - i) = y_ptr + 8 * ((k - 1 - i) * L) by ring]
      exact hy.sub (by
        have h1 : k - 1 - i + 1 ≤ k := by omega
        have h2 := Nat.mul_le_mul_right L h1
        rw [Nat.succ_mul] at h2; exact h2)
    have hz_bi : BufOk regions image (z_ptr + 8 * L * i) L false := by
      rw [show z_ptr + 8 * L * i = z_ptr + 8 * (i * L) by ring]
      exact hz.sub (by
        have h1 : i + 1 ≤ k := by omega
        have h2 := Nat.mul_le_mul_right L h1
        rw [Nat.succ_mul] at h2; exact h2)
    have hdisj_i : (y_ptr + 8 * L * (k - 1 - i)) = (z_ptr + 8 * L * i) ∨
        (y_ptr + 8 * L * (k - 1 - i)) + 8 * L ≤ z_ptr + 8 * L * i ∨
        (z_ptr + 8 * L * i) + 8 * L ≤ y_ptr + 8 * L * (k - 1 - i) := by
      right
      have h1 : (k - 1 - i + 1) * L ≤ k * L := Nat.mul_le_mul_right L (by omega)
      have h2 : (i + 1) * L ≤ k * L := Nat.mul_le_mul_right L (by omega)
      rcases hdisj_yz with h | h
      · left; nlinarith
      · right; nlinarith
    obtain ⟨t12, rt12, hpct12, hnt12, hmem12, hcp12⟩ :=
      biCopy_spec hslCopy hy_i hz_bi hdisj_i (by have : 1 * L ≤ k * L := Nat.mul_le_mul_right L (by omega); omega)
        hbase27 hpct11 (by rw [hx1_11, show base + 16 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = base + 27 by omega])
        hx10_11 hx11_11 hx12_11
    have hx22_12 : t12.getReg .x22 = BitVec.ofNat 64 i :=
      (hnt12 .x22 (by decide)).trans ((hcs_t11 .x22 (by decide) (by decide)).trans hx22_i)
    obtain ⟨t13, rt13, hpct13, hmt13, hx22_13, hrt13⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hpct12) hpct12 (by decide) hx22_12 (by decide)
    obtain ⟨t14, rt14, hpct14, hmt14, hrt14⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) hpct13) hpct13
        (pcAt_jl base (by omega) (by decide) (by decide))
    have hm11_st : t11.mem = st.mem :=
      hmt11.trans (hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1)))))))))
    have hmem_one : MemOnlyIn st t14 (y_ptr + 8 * L * (k - 1 - i)) (y_ptr + 8 * L * (k - 1 - i) + 8 * L) :=
      ((MemOnlyIn.of_mem_eq hm11_st _ _).trans hmem12).trans (MemOnlyIn.of_mem_eq (hmt14.trans hmt13) _ _)
    have hmem_all : MemOnlyIn st t14 y_ptr (y_ptr + 8 * (k * L)) :=
      hmem_one.mono (by omega) (by have : (k - 1 - i + 1) * L ≤ k * L := Nat.mul_le_mul_right L (by omega); nlinarith)
    have r1_11 := ((((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11)
    have hrun := ((GuardedRunsLe.of_exact r1_11).thenDo rt12).thenDo (GuardedRunsLe.of_exact (rt13.thenDo rt14))
    refine ⟨t14, hrun.mono (by omega) (by omega), hmem_all, hpct14,
      fun r hcs h1 h22 => by
        have hnt : IsNotTemp r := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact (hrt14 r).trans ((hrt13 r h22).trans ((hnt12 r hnt).trans ((hcs_t11 r hcs h1).trans (hcs_i r hcs h1 h22)))),
      (hrt14 .x22).trans hx22_13,
      fun r hr => by
        by_cases hri : r = i
        · subst hri
          have hu_eq : getU t14 (y_ptr + 8 * L * (k - 1 - r)) L = getU t11 (z_ptr + 8 * L * r) L := by
            unfold getU; refine Finset.sum_congr rfl fun m hm => ?_
            rw [show rdW t14 _ = rdW t12 _ by unfold rdW MachineState.getMem; rw [hmt14, hmt13], hcp12 m (Finset.mem_range.mp hm)]
          exact hu_eq.trans ((getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm11_st]).trans (hz_i r hi))
        · have hdisj_r : y_ptr + 8 * L * (k - 1 - r) + 8 * L ≤ y_ptr + 8 * L * (k - 1 - i) ∨
              y_ptr + 8 * L * (k - 1 - i) + 8 * L ≤ y_ptr + 8 * L * (k - 1 - r) := by
            right; have hle : (k - 1 - i) + 1 ≤ k - 1 - r := by omega
            have := Nat.mul_le_mul_left (8 * L) hle; linarith
          rw [hmem_one.getU_eq (by have := hy.lt_pow64; have : (k - 1 - r + 1) * L ≤ k * L := Nat.mul_le_mul_right L (by omega); nlinarith) hdisj_r]
          exact hdone_i r (by omega),
      fun j hj => by
        have hdisj_j : z_ptr + 8 * L * j + 8 * L ≤ y_ptr ∨ y_ptr + 8 * (k * L) ≤ z_ptr + 8 * L * j := by
          have : (j + 1) * L ≤ k * L := Nat.mul_le_mul_right L (by omega)
          rcases hdisj_yz with h | h
          · right; nlinarith
          · left; nlinarith
        rw [hmem_all.getU_eq (by have := hz.lt_pow64; have : (j + 1) * L ≤ k * L := Nat.mul_le_mul_right L (by omega); nlinarith) hdisj_j]
        exact hz_i j hj⟩
  obtain ⟨sf, rloop, hmem_l, hpcf, hcsf, hx22f, hdonef, _⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b y_ptr (y_ptr + 8 * (k * L)))
      (fun st => MemOnlyIn.refl st y_ptr (y_ptr + 8 * (k * L))) (fun _ _ _ => MemOnlyIn.trans) k hstep h0
  have hge : (sf.getReg .x20).toNat ≤ (sf.getReg .x22).toNat := by
    rw [hx22f, hcsf .x20 (by decide) (by decide) (by decide), hx20]
  obtain ⟨e1, re1, hpce1, hme1, hre1⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpcf) hpcf hge
      (pcAt_br base (by omega) (by decide) (by decide))
  refine ⟨e1, (rloop.thenDo (GuardedRunsLe.of_exact re1)).mono (by omega) (by omega), hpce1,
    fun r hcs h1 h22 => (hre1 r).trans (hcsf r hcs h1 h22),
    hmem_l.trans (MemOnlyIn.of_mem_eq hme1 _ _),
    fun r => (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hme1]).trans (hdonef r.val r.isLt)⟩

private theorem dualLiftModeB_inner_nz {regions : MemoryRegions} {image : Image}
    {base y_ptr U_ptr z_ptr k L j i : Nat} {s sInit u10 : State} {h16 : BitVec 16}
    (hslice : SliceAt image base dualLiftModeBCode)
    (hslAdd : SliceAt image (base + 64) biAddMulSmallCode)
    (hslSub : SliceAt image (base + 84) biSubMulSmallCode)
    (hy_i : BufOk regions image (y_ptr + 8 * L * (k - 1 - i)) L true)
    (hz_j : BufOk regions image (z_ptr + 8 * L * j) L false)
    (hdisj_ij : y_ptr + 8 * L * (k - 1 - i) + 8 * L ≤ z_ptr + 8 * L * j ∨
      z_ptr + 8 * L * j + 8 * L ≤ y_ptr + 8 * L * (k - 1 - i))
    (hL61 : L < 2 ^ 61) (hj : j < k) (hi : i < j)
    (hbase : 0x1000 + 4 * (base + 50) < 2 ^ 64)
    (hU_entry : readUnitUpperH16Mat sInit U_ptr k ⟨i, by omega⟩ ⟨j, hj⟩ = h16.toInt)
    (hmem_eq : u10.mem = s.mem)
    (hpcu10 : u10.pc = pcAt (base + 45))
    (hx10_u10 : u10.getReg .x10 = BitVec.ofNat 64 (y_ptr + 8 * L * (k - 1 - i)))
    (hx11_u10 : u10.getReg .x11 = BitVec.ofNat 64 (z_ptr + 8 * L * j))
    (hx12_u10 : u10.getReg .x12 = BitVec.ofNat 64 L)
    (hx13_u10 : u10.getReg .x13 = h16.signExtend 64)
    (hz_eq : getU s (z_ptr + 8 * L * j) L = getU sInit (z_ptr + 8 * L * j) L)
    (hy_mod : ((getU s (y_ptr + 8 * L * (k - 1 - i)) L : Nat) : Int) % (2 ^ (64 * L) : Int) =
      modeBPartialSum (readUnitUpperH16Mat sInit U_ptr k) (readVecS sInit z_ptr L k) ⟨i, by omega⟩ j % (2 ^ (64 * L) : Int)) :
    ∃ tM : State,
      GuardedRunsLe regions image u10 tM (7 + 17 * L) (7 + 19 * L) ∧
      tM.pc = pcAt (base + 50) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → tM.getReg r = u10.getReg r) ∧
      MemOnlyIn u10 tM (y_ptr + 8 * L * (k - 1 - i)) (y_ptr + 8 * L * (k - 1 - i) + 8 * L) ∧
      ((getU tM (y_ptr + 8 * L * (k - 1 - i)) L : Nat) : Int) % (2 ^ (64 * L) : Int) =
        modeBPartialSum (readUnitUpperH16Mat sInit U_ptr k) (readVecS sInit z_ptr L k) ⟨i, by omega⟩ (j + 1) % (2 ^ (64 * L) : Int) := by
  have htoInt : (h16.signExtend 64).toInt = h16.toInt := signExtend64_toInt_eq_toInt16 h16
  have hlo16 : -(2 ^ 15 : Int) ≤ h16.toInt := by simpa using h16.le_toInt
  have hhi16 : h16.toInt < (2 ^ 15 : Int) := by simpa using h16.toInt_lt
  by_cases hneg : h16.toInt < 0
  · have hlt_s : (u10.getReg .x13).toInt < (u10.getReg .x0).toInt := by
      rw [hx13_u10, getReg_x0, htoInt]; simpa using hneg
    obtain ⟨v1, rv1, hpcv1, hmv1, hrv1⟩ :=
      step_blt_taken_ex (regions := regions) (fetch_of_slice hslice (k := 45) (by decide) hpcu10) hpcu10 hlt_s
        (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨v2, rv2, hpcv2, hmv2, hx13_v2, hrv2⟩ :=
      step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 48) (by decide) hpcv1) hpcv1 (by decide)
    set au : Nat := (-h16.toInt).toNat
    have hau_int : (au : Int) = -h16.toInt := by dsimp only [au]; omega
    have hau_lt : au < 2 ^ 32 := by omega
    have hx13_au : v2.getReg .x13 = BitVec.ofNat 64 au := by
      rw [hx13_v2, getReg_x0, hrv1 .x13, hx13_u10]
      apply BitVec.eq_of_toInt_eq
      have hsub : (0#64 - h16.signExtend 64).toInt = -(h16.signExtend 64).toInt := by
        rw [BitVec.toInt_sub, show (0#64).toInt = 0 from rfl, htoInt, zero_sub]
        exact Int.bmod_eq_of_le (by omega) (by omega)
      rw [hsub, htoInt, bv64_toInt_eq, bv64_toNat_eq (by omega)]
      simp only [show au < 2 ^ 63 by omega, ↓reduceIte]; omega
    obtain ⟨v3, rv3, hpcv3, hmv3, hx1_v3, hrv3⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 49) (by decide) hpcv2) hpcv2
        (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
    obtain ⟨v4, borrow, rv4, hpcv4, hcs_v4, hmem_v4, _, hacc_v4⟩ :=
      biSubMulSmall_spec hslSub hy_i hz_j hdisj_ij hL61 hau_lt hbase hpcv3
        (by rw [hx1_v3, show base + 48 + 1 + 1 = base + 50 by omega])
        ((hrv3 .x10 (by decide)).trans ((hrv2 .x10 (by decide)).trans ((hrv1 .x10).trans hx10_u10)))
        ((hrv3 .x11 (by decide)).trans ((hrv2 .x11 (by decide)).trans ((hrv1 .x11).trans hx11_u10)))
        ((hrv3 .x12 (by decide)).trans ((hrv2 .x12 (by decide)).trans ((hrv1 .x12).trans hx12_u10)))
        ((hrv3 .x13 (by decide)).trans hx13_au)
    have hmv3_s : v3.mem = s.mem := hmv3.trans (hmv2.trans (hmv1.trans hmem_eq))
    have hrun := (GuardedRunsLe.of_exact ((rv1.thenDo rv2).thenDo rv3)).thenDo rv4
    refine ⟨v4, hrun.mono (by omega) (by omega), hpcv4,
      fun r hr h1 => by
        have h13 : r ≠ .x13 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact (hcs_v4 r hr).trans ((hrv3 r h1).trans ((hrv2 r h13).trans (hrv1 r))),
      (MemOnlyIn.of_mem_eq (hmv3.trans (hmv2.trans hmv1)) _ _).trans hmem_v4, ?_⟩
    rw [modeBPartialSum_succ_eq _ _ ⟨i, by omega⟩ hj hi, hU_entry]
    have hu_y : getU v3 (y_ptr + 8 * L * (k - 1 - i)) L = getU s (y_ptr + 8 * L * (k - 1 - i)) L :=
      getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmv3_s]
    have hu_z : getU v3 (z_ptr + 8 * L * j) L = getU sInit (z_ptr + 8 * L * j) L :=
      (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmv3_s]).trans hz_eq
    rw [hu_y, hu_z] at hacc_v4
    have haccZ : ((getU v4 (y_ptr + 8 * L * (k - 1 - i)) L : Nat) : Int) + (au : Int) * ((getU sInit (z_ptr + 8 * L * j) L : Nat) : Int) =
        ((getU s (y_ptr + 8 * L * (k - 1 - i)) L : Nat) : Int) + (borrow : Int) * (2 ^ (64 * L) : Int) := by
      exact_mod_cast hacc_v4
    have hstep_mod : ((getU v4 (y_ptr + 8 * L * (k - 1 - i)) L : Nat) : Int) % (2 ^ (64 * L) : Int) =
        (((getU s (y_ptr + 8 * L * (k - 1 - i)) L : Nat) : Int) + h16.toInt * ((getU sInit (z_ptr + 8 * L * j) L : Nat) : Int)) % (2 ^ (64 * L) : Int) := by
      have h1 : ((getU v4 (y_ptr + 8 * L * (k - 1 - i)) L : Nat) : Int) =
          ((getU s (y_ptr + 8 * L * (k - 1 - i)) L : Nat) : Int) + h16.toInt * ((getU sInit (z_ptr + 8 * L * j) L : Nat) : Int) +
          (borrow : Int) * (2 ^ (64 * L) : Int) := by rw [hau_int] at haccZ; linarith
      rw [h1, Int.add_mul_emod_self_right]
    rw [hstep_mod, Int.add_emod, hy_mod, Int.mul_emod, ← getS_modEq_getU sInit (z_ptr + 8 * L * j) L,
        Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]; rfl
  · have hge_s : (u10.getReg .x0).toInt ≤ (u10.getReg .x13).toInt := by
      rw [hx13_u10, getReg_x0, htoInt]; simpa using (not_lt.mp hneg)
    obtain ⟨v1, rv1, hpcv1, hmv1, hrv1⟩ :=
      step_blt_nt_ex (regions := regions) (fetch_of_slice hslice (k := 45) (by decide) hpcu10) hpcu10 hge_s
    set au : Nat := h16.toInt.toNat
    have hau_int : (au : Int) = h16.toInt := by dsimp only [au]; omega
    have hau_lt : au < 2 ^ 32 := by omega
    have hx13_au : v1.getReg .x13 = BitVec.ofNat 64 au := by
      rw [hrv1 .x13, hx13_u10]
      apply BitVec.eq_of_toInt_eq
      rw [htoInt, bv64_toInt_eq, bv64_toNat_eq (by omega)]
      simp only [show au < 2 ^ 63 by omega, ↓reduceIte]; omega
    obtain ⟨v2, rv2, hpcv2, hmv2, hx1_v2, hrv2⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 46) (by decide) hpcv1) hpcv1
        (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
    obtain ⟨v3, carry, rv3, hpcv3, hcs_v3, hmem_v3, _, hacc_v3⟩ :=
      biAddMulSmall_spec (ret := base + 47) hslAdd hy_i hz_j hdisj_ij hL61 hau_lt (by omega) hpcv2
        (by rw [hx1_v2, show base + 45 + 1 + 1 = base + 47 by omega])
        ((hrv2 .x10 (by decide)).trans ((hrv1 .x10).trans hx10_u10))
        ((hrv2 .x11 (by decide)).trans ((hrv1 .x11).trans hx11_u10))
        ((hrv2 .x12 (by decide)).trans ((hrv1 .x12).trans hx12_u10))
        ((hrv2 .x13 (by decide)).trans hx13_au)
    obtain ⟨v4, rv4, hpcv4, hmv4, hrv4⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 47) (by decide) hpcv3) hpcv3
        (pcAt_jl base (by omega) (by decide) (by decide))
    have hmv2_s : v2.mem = s.mem := hmv2.trans (hmv1.trans hmem_eq)
    have hrun := ((GuardedRunsLe.of_exact (rv1.thenDo rv2)).thenDo rv3).thenDo (GuardedRunsLe.of_exact rv4)
    refine ⟨v4, hrun.mono (by omega) (by omega), hpcv4,
      fun r hr h1 => (hrv4 r).trans ((hcs_v3 r hr).trans ((hrv2 r h1).trans (hrv1 r))),
      ((MemOnlyIn.of_mem_eq (hmv2.trans hmv1) _ _).trans hmem_v3).trans (MemOnlyIn.of_mem_eq hmv4 _ _), ?_⟩
    rw [modeBPartialSum_succ_eq _ _ ⟨i, by omega⟩ hj hi, hU_entry]
    have hu_y : getU v2 (y_ptr + 8 * L * (k - 1 - i)) L = getU s (y_ptr + 8 * L * (k - 1 - i)) L :=
      getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmv2_s]
    have hu_z : getU v2 (z_ptr + 8 * L * j) L = getU sInit (z_ptr + 8 * L * j) L :=
      (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmv2_s]).trans hz_eq
    rw [hu_y, hu_z] at hacc_v3
    have haccZ : ((getU v3 (y_ptr + 8 * L * (k - 1 - i)) L : Nat) : Int) + (carry : Int) * (2 ^ (64 * L) : Int) =
        ((getU s (y_ptr + 8 * L * (k - 1 - i)) L : Nat) : Int) + (au : Int) * ((getU sInit (z_ptr + 8 * L * j) L : Nat) : Int) := by
      exact_mod_cast hacc_v3
    have hstep_mod : ((getU v4 (y_ptr + 8 * L * (k - 1 - i)) L : Nat) : Int) % (2 ^ (64 * L) : Int) =
        (((getU s (y_ptr + 8 * L * (k - 1 - i)) L : Nat) : Int) + h16.toInt * ((getU sInit (z_ptr + 8 * L * j) L : Nat) : Int)) % (2 ^ (64 * L) : Int) := by
      rw [show getU v4 (y_ptr + 8 * L * (k - 1 - i)) L = getU v3 (y_ptr + 8 * L * (k - 1 - i)) L from
        getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmv4]]
      have h1 : ((getU v3 (y_ptr + 8 * L * (k - 1 - i)) L : Nat) : Int) =
          ((getU s (y_ptr + 8 * L * (k - 1 - i)) L : Nat) : Int) + h16.toInt * ((getU sInit (z_ptr + 8 * L * j) L : Nat) : Int) +
          (- (carry : Int)) * (2 ^ (64 * L) : Int) := by rw [hau_int] at haccZ; linarith
      rw [h1, Int.add_mul_emod_self_right]
    rw [hstep_mod, Int.add_emod, hy_mod, Int.mul_emod, ← getS_modEq_getU sInit (z_ptr + 8 * L * j) L,
        Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]; rfl

private theorem dualLiftModeB_inner_step {regions : MemoryRegions} {image : Image}
    {base y_ptr U_ptr z_ptr k L j i : Nat} {s sInit : State}
    (hslice : SliceAt image base dualLiftModeBCode)
    (hy : BufOk regions image y_ptr (k * L) true)
    (hU : HalfBufOk regions image U_ptr (colUpperCount k) false)
    (hz : BufOk regions image z_ptr (k * L) false)
    (hdisj_yz : y_ptr + 8 * (k * L) ≤ z_ptr ∨ z_ptr + 8 * (k * L) ≤ y_ptr)
    (hLpos : 0 < L) (hkL : k * L < 2 ^ 61) (hj : j < k) (hi : i < j)
    (hbase : 0x1000 + 4 * (base + 50) < 2 ^ 64)
    (hpc : s.pc = pcAt (base + 32))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 y_ptr)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (U_ptr + 2 * colUpperIdx i j))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 z_ptr)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 k)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 L)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 j)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 i)
    (hU_eq : rdH s (U_ptr + 2 * colUpperIdx i j) = rdH sInit (U_ptr + 2 * colUpperIdx i j))
    (hz_eq : getU s (z_ptr + 8 * L * j) L = getU sInit (z_ptr + 8 * L * j) L)
    (hy_mod : ((getU s (y_ptr + 8 * L * (k - 1 - i)) L : Nat) : Int) % (2 ^ (64 * L) : Int) =
      modeBPartialSum (readUnitUpperH16Mat sInit U_ptr k) (readVecS sInit z_ptr L k) ⟨i, by omega⟩ j % (2 ^ (64 * L) : Int)) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' (22 + 17 * L) (25 + 19 * L) ∧
      s'.pc = pcAt (base + 32) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x23 → s'.getReg r = s.getReg r) ∧
      s'.getReg .x18 = BitVec.ofNat 64 (U_ptr + 2 * (colUpperIdx i j + 1)) ∧
      s'.getReg .x23 = BitVec.ofNat 64 (i + 1) ∧
      MemOnlyIn s s' (y_ptr + 8 * L * (k - 1 - i)) (y_ptr + 8 * L * (k - 1 - i) + 8 * L) ∧
      ((getU s' (y_ptr + 8 * L * (k - 1 - i)) L : Nat) : Int) % (2 ^ (64 * L) : Int) =
        modeBPartialSum (readUnitUpperH16Mat sInit U_ptr k) (readVecS sInit z_ptr L k) ⟨i, by omega⟩ (j + 1) % (2 ^ (64 * L) : Int) := by
  have hk61 : k < 2 ^ 61 := by have : k * 1 ≤ k * L := Nat.mul_le_mul_left k hLpos; omega
  have hslAdd : SliceAt image (base + 64) biAddMulSmallCode := hslice.of_subslice_eq (off := 64) (by decide) rfl
  have hslSub : SliceAt image (base + 84) biSubMulSmallCode := hslice.of_subslice_eq (off := 84) (by decide) rfl
  have hlt_ij : (s.getReg .x23).toNat < (s.getReg .x22).toNat := by
    rw [hx23, hx22, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hi
  obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 32) (by decide) hpc) hpc hlt_ij
  have hidx_lt := colUpperIdx_lt hi hj
  obtain ⟨hmem_u, halign_u, hperm_u⟩ := hU.half hidx_lt
  have haddr_u : t1.getReg .x18 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (U_ptr + 2 * colUpperIdx i j) := by
    rw [sext12_zero, BitVec.add_zero, hrt1 .x18, hx18]
  obtain ⟨t2, rt2, hpct2, hmt2, hx13_2, hrt2⟩ :=
    step_lh_ex (regions := regions) (fetch_of_slice hslice (k := 33) (by decide) hpct1) hpct1 haddr_u hmem_u halign_u hperm_u (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx18_3, hrt3⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 34) (by decide) hpct2) hpct2 (by decide)
  have hx18_v : t3.getReg .x18 = BitVec.ofNat 64 (U_ptr + 2 * (colUpperIdx i j + 1)) := by
    rw [hx18_3, hrt2 .x18 (by decide), hrt1 .x18, hx18, show signExtend12 (2 : BitVec 12) = BitVec.ofNat 64 2 from rfl, bv64_add]
    congr 1
  set h16 : BitVec 16 := rdH sInit (U_ptr + 2 * colUpperIdx i j)
  have hx13_v : t3.getReg .x13 = h16.signExtend 64 := by
    rw [hrt3 .x13 (by decide), hx13_2]
    have hm_t1 : rdH t1 (U_ptr + 2 * colUpperIdx i j) = rdH s (U_ptr + 2 * colUpperIdx i j) := by
      unfold rdH MachineState.getHalfword MachineState.getMem; rw [hmt1]
    rw [hm_t1, hU_eq]
  have hm3_s : t3.mem = s.mem := hmt3.trans (hmt2.trans hmt1)
  have hcs_t3 : ∀ r, IsCalleeSaved r → r ≠ .x18 → t3.getReg r = s.getReg r := fun r hr h18 => by
    have h13 : r ≠ .x13 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrt3 r h18).trans ((hrt2 r h13).trans (hrt1 r))
  have hU_entry : readUnitUpperH16Mat sInit U_ptr k ⟨i, by omega⟩ ⟨j, hj⟩ = h16.toInt := by
    dsimp only [readUnitUpperH16Mat, Matrix.of_apply, getH16]
    simp only [show i ≠ j by omega, hi, ↓reduceIte]; rfl
  have htoInt : (h16.signExtend 64).toInt = h16.toInt := signExtend64_toInt_eq_toInt16 h16
  have hlo16 : -(2 ^ 15 : Int) ≤ h16.toInt := by simpa using h16.le_toInt
  have hhi16 : h16.toInt < (2 ^ 15 : Int) := by simpa using h16.toInt_lt
  have hstep_mid : ∃ tM, GuardedRunsLe regions image t3 tM (17 + 17 * L) (19 + 19 * L) ∧
      tM.pc = pcAt (base + 50) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → tM.getReg r = t3.getReg r) ∧
      MemOnlyIn t3 tM (y_ptr + 8 * L * (k - 1 - i)) (y_ptr + 8 * L * (k - 1 - i) + 8 * L) ∧
      ((getU tM (y_ptr + 8 * L * (k - 1 - i)) L : Nat) : Int) % (2 ^ (64 * L) : Int) =
        modeBPartialSum (readUnitUpperH16Mat sInit U_ptr k) (readVecS sInit z_ptr L k) ⟨i, by omega⟩ (j + 1) % (2 ^ (64 * L) : Int) := by
    by_cases hu0 : h16.toInt = 0
    · have heq0 : t3.getReg .x13 = t3.getReg .x0 := by
        rw [hx13_v, getReg_x0]; apply BitVec.eq_of_toInt_eq; rw [htoInt, hu0]; rfl
      obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ :=
        step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 35) (by decide) hpct3) hpct3 heq0
          (pcAt_br base (by omega) (by decide) (by decide))
      refine ⟨u1, (GuardedRunsLe.of_exact ru1).mono (by omega) (by omega), hpcu1,
        fun r _ _ => hru1 r, MemOnlyIn.of_mem_eq hmu1 _ _, ?_⟩
      rw [modeBPartialSum_succ_eq _ _ ⟨i, by omega⟩ hj hi, hU_entry, hu0, zero_mul, add_zero,
          show getU u1 (y_ptr + 8 * L * (k - 1 - i)) L = getU s (y_ptr + 8 * L * (k - 1 - i)) L from
            getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmu1, hm3_s]]
      exact hy_mod
    · have hne0 : t3.getReg .x13 ≠ t3.getReg .x0 := by
        rw [hx13_v, getReg_x0]; intro h
        have := congrArg BitVec.toInt h; rw [htoInt] at this; exact hu0 (by simpa using this)
      obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 35) (by decide) hpct3) hpct3 hne0
      obtain ⟨u2, ru2, hpcu2, hmu2, hx5_2, hru2⟩ := step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 36) (by decide) hpcu1) hpcu1 (by decide)
      obtain ⟨u3, ru3, hpcu3, hmu3, hx5_3, hru3⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 37) (by decide) hpcu2) hpcu2 (by decide)
      obtain ⟨u4, ru4, hpcu4, hmu4, hx5_4, hru4⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 38) (by decide) hpcu3) hpcu3 (by decide)
      obtain ⟨u5, ru5, hpcu5, hmu5, hx5_5, hru5⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 39) (by decide) hpcu4) hpcu4 (by decide)
      obtain ⟨u6, ru6, hpcu6, hmu6, hx10_6, hru6⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 40) (by decide) hpcu5) hpcu5 (by decide)
      obtain ⟨u7, ru7, hpcu7, hmu7, hx6_7, hru7⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 41) (by decide) hpcu6) hpcu6 (by decide)
      obtain ⟨u8, ru8, hpcu8, hmu8, hx6_8, hru8⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 42) (by decide) hpcu7) hpcu7 (by decide)
      obtain ⟨u9, ru9, hpcu9, hmu9, hx11_9, hru9⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 43) (by decide) hpcu8) hpcu8 (by decide)
      obtain ⟨u10, ru10, hpcu10, hmu10, hx12_10, hru10⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 44) (by decide) hpcu9) hpcu9 (by decide)
      have hcs_u10 : ∀ r, IsCalleeSaved r → u10.getReg r = t3.getReg r := fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact (hru10 r hne.2.2.2.2).trans ((hru9 r hne.2.2.2.1).trans ((hru8 r hne.2.1).trans ((hru7 r hne.2.1).trans
          ((hru6 r hne.2.2.1).trans ((hru5 r hne.1).trans ((hru4 r hne.1).trans ((hru3 r hne.1).trans ((hru2 r hne.1).trans (hru1 r)))))))))
      have hmu10_t3 : u10.mem = t3.mem :=
        hmu10.trans (hmu9.trans (hmu8.trans (hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1))))))))
      have hx13_u10 : u10.getReg .x13 = h16.signExtend 64 :=
        (hru10 .x13 (by decide)).trans ((hru9 .x13 (by decide)).trans ((hru8 .x13 (by decide)).trans ((hru7 .x13 (by decide)).trans
          ((hru6 .x13 (by decide)).trans ((hru5 .x13 (by decide)).trans ((hru4 .x13 (by decide)).trans ((hru3 .x13 (by decide)).trans
            ((hru2 .x13 (by decide)).trans ((hru1 .x13).trans hx13_v)))))))))
      have hx5_ki : u2.getReg .x5 = BitVec.ofNat 64 (k - i) := by
        rw [hx5_2, hru1 .x20, hcs_t3 .x20 (by decide) (by decide), hx20, hru1 .x23, hcs_t3 .x23 (by decide) (by decide), hx23]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
      have hx5_k1i : u3.getReg .x5 = BitVec.ofNat 64 (k - 1 - i) := by
        rw [hx5_3, hx5_ki, bv64_sub_one (by omega) (by omega), show k - i - 1 = k - 1 - i by omega]
      have hle_k1i : (k - 1 - i) * L < 2 ^ 61 := by
        have : (k - 1 - i) * L ≤ k * L := Nat.mul_le_mul_right L (by omega); omega
      have hle_j : j * L < 2 ^ 61 := by
        have : j * L ≤ k * L := Nat.mul_le_mul_right L (by omega); omega
      have hx10_u10 : u10.getReg .x10 = BitVec.ofNat 64 (y_ptr + 8 * L * (k - 1 - i)) := by
        rw [hru10 .x10 (by decide), hru9 .x10 (by decide), hru8 .x10 (by decide), hru7 .x10 (by decide), hx10_6,
            hru5 .x9 (by decide), hru4 .x9 (by decide), hru3 .x9 (by decide), hru2 .x9 (by decide), hru1 .x9,
            hcs_t3 .x9 (by decide) (by decide), hx9, hx5_5, hx5_4, hx5_k1i,
            hru3 .x21 (by decide), hru2 .x21 (by decide), hru1 .x21, hcs_t3 .x21 (by decide) (by decide), hx21,
            ← BitVec.ofNat_mul, slli3_eq_mul8 hle_k1i, bv64_add]; congr 1; ring
      have hx11_u10 : u10.getReg .x11 = BitVec.ofNat 64 (z_ptr + 8 * L * j) := by
        rw [hru10 .x11 (by decide), hx11_9, hru8 .x19 (by decide), hru7 .x19 (by decide), hru6 .x19 (by decide),
            hru5 .x19 (by decide), hru4 .x19 (by decide), hru3 .x19 (by decide), hru2 .x19 (by decide), hru1 .x19,
            hcs_t3 .x19 (by decide) (by decide), hx19, hx6_8, hx6_7,
            hru6 .x22 (by decide), hru5 .x22 (by decide), hru4 .x22 (by decide), hru3 .x22 (by decide),
            hru2 .x22 (by decide), hru1 .x22, hcs_t3 .x22 (by decide) (by decide), hx22,
            hru6 .x21 (by decide), hru5 .x21 (by decide), hru4 .x21 (by decide), hru3 .x21 (by decide),
            hru2 .x21 (by decide), hru1 .x21, hcs_t3 .x21 (by decide) (by decide), hx21,
            ← BitVec.ofNat_mul, slli3_eq_mul8 hle_j, bv64_add]; congr 1; ring
      have hx12_u10 : u10.getReg .x12 = BitVec.ofNat 64 L :=
        hx12_10.trans ((hru9 .x21 (by decide)).trans ((hru8 .x21 (by decide)).trans ((hru7 .x21 (by decide)).trans
          ((hru6 .x21 (by decide)).trans ((hru5 .x21 (by decide)).trans ((hru4 .x21 (by decide)).trans
            ((hru3 .x21 (by decide)).trans ((hru2 .x21 (by decide)).trans ((hru1 .x21).trans
              ((hcs_t3 .x21 (by decide) (by decide)).trans hx21))))))))))
      have hy_i : BufOk regions image (y_ptr + 8 * L * (k - 1 - i)) L true := by
        rw [show y_ptr + 8 * L * (k - 1 - i) = y_ptr + 8 * ((k - 1 - i) * L) by ring]
        exact hy.sub (by
          have h1 : k - 1 - i + 1 ≤ k := by omega
          have h2 := Nat.mul_le_mul_right L h1
          rw [Nat.succ_mul] at h2; exact h2)
      have hz_j : BufOk regions image (z_ptr + 8 * L * j) L false := by
        rw [show z_ptr + 8 * L * j = z_ptr + 8 * (j * L) by ring]
        exact hz.sub (by
          have h1 : j + 1 ≤ k := by omega
          have h2 := Nat.mul_le_mul_right L h1
          rw [Nat.succ_mul] at h2; exact h2)
      have hdisj_ij : y_ptr + 8 * L * (k - 1 - i) + 8 * L ≤ z_ptr + 8 * L * j ∨
          z_ptr + 8 * L * j + 8 * L ≤ y_ptr + 8 * L * (k - 1 - i) := by
        have h1 : (k - 1 - i + 1) * L ≤ k * L := Nat.mul_le_mul_right L (by omega)
        have h2 : (j + 1) * L ≤ k * L := Nat.mul_le_mul_right L (by omega)
        rcases hdisj_yz with h | h
        · left; nlinarith
        · right; nlinarith
      have hL61 : L < 2 ^ 61 := by have : 1 * L ≤ k * L := Nat.mul_le_mul_right L (by omega); omega
      have r_u10 := (((((((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7).thenDo ru8).thenDo ru9).thenDo ru10)
      obtain ⟨tM, rnz, hpM, hcsM, hmemM, hmodM⟩ :=
        dualLiftModeB_inner_nz hslice hslAdd hslSub hy_i hz_j hdisj_ij hL61 hj hi hbase
          hU_entry (hmu10_t3.trans hm3_s) hpcu10 hx10_u10 hx11_u10 hx12_u10 hx13_u10 hz_eq hy_mod
      exact ⟨tM, ((GuardedRunsLe.of_exact r_u10).thenDo rnz).mono (by omega) (by omega), hpM,
        fun r hr h1 => (hcsM r hr h1).trans (hcs_u10 r hr),
        (MemOnlyIn.of_mem_eq hmu10_t3 _ _).trans hmemM, hmodM⟩
  obtain ⟨tM, rM, hpctM, hcsM, hmemM, hmodM⟩ := hstep_mid
  have hx23_tM : tM.getReg .x23 = BitVec.ofNat 64 i :=
    (hcsM .x23 (by decide) (by decide)).trans ((hcs_t3 .x23 (by decide) (by decide)).trans hx23)
  obtain ⟨tE1, rE1, hpctE1, hmtE1, hx23_E1, hrtE1⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 50) (by decide) hpctM) hpctM (by decide) hx23_tM (by decide)
  obtain ⟨tE2, rE2, hpctE2, hmtE2, hrtE2⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 51) (by decide) hpctE1) hpctE1
      (pcAt_jl base (by omega) (by decide) (by decide))
  have hrun := ((GuardedRunsLe.of_exact ((rt1.thenDo rt2).thenDo rt3)).thenDo rM).thenDo (GuardedRunsLe.of_exact (rE1.thenDo rE2))
  refine ⟨tE2, hrun.mono (by omega) (by omega), hpctE2,
    fun r hr h1 h18 h23 => (hrtE2 r).trans ((hrtE1 r h23).trans ((hcsM r hr h1).trans (hcs_t3 r hr h18))),
    (hrtE2 .x18).trans ((hrtE1 .x18 (by decide)).trans ((hcsM .x18 (by decide) (by decide)).trans hx18_v)),
    (hrtE2 .x23).trans hx23_E1,
    ((MemOnlyIn.of_mem_eq hm3_s _ _).trans hmemM).trans (MemOnlyIn.of_mem_eq (hmtE2.trans hmtE1) _ _), ?_⟩
  rw [show getU tE2 (y_ptr + 8 * L * (k - 1 - i)) L = getU tM (y_ptr + 8 * L * (k - 1 - i)) L from
    getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmtE2, hmtE1]]
  exact hmodM

-- =====================================================================
-- Section 4: Master `dualLiftModeB_spec` & `modeB_lift_norm_eq` Bridge
-- =====================================================================

private theorem dualLiftModeB_outer_step {regions : MemoryRegions} {image : Image}
    {base y_ptr U_ptr z_ptr k L regSave step : Nat} {s s0 st : State}
    (hslice : SliceAt image base dualLiftModeBCode)
    (hy : BufOk regions image y_ptr (k * L) true)
    (hU : HalfBufOk regions image U_ptr (colUpperCount k) false)
    (hz : BufOk regions image z_ptr (k * L) false)
    (hsave : BufOk regions image regSave 9 true)
    (hdisj_yz : y_ptr + 8 * (k * L) ≤ z_ptr ∨ z_ptr + 8 * (k * L) ≤ y_ptr)
    (hdisj_yU : y_ptr + 8 * (k * L) ≤ U_ptr ∨ U_ptr + 8 * halfWordsFor (colUpperCount k) ≤ y_ptr)
    (hdisj_yS : y_ptr + 8 * (k * L) ≤ regSave ∨ regSave + 72 ≤ y_ptr)
    (hdisj_zS : z_ptr + 8 * (k * L) ≤ regSave ∨ regSave + 72 ≤ z_ptr)
    (hdisj_US : U_ptr + 8 * halfWordsFor (colUpperCount k) ≤ regSave ∨ regSave + 72 ≤ U_ptr)
    (hLpos : 0 < L) (hkL : k * L < 2 ^ 61) (hstep_lt : step < k - 1)
    (hbase : 0x1000 + 4 * (base + 50) < 2 ^ 64)
    (hx9_0 : s0.getReg .x9 = BitVec.ofNat 64 y_ptr)
    (hx19_0 : s0.getReg .x19 = BitVec.ofNat 64 z_ptr)
    (hx20_0 : s0.getReg .x20 = BitVec.ofNat 64 k)
    (hx21_0 : s0.getReg .x21 = BitVec.ofNat 64 L)
    (hpc_j : st.pc = pcAt (base + 30))
    (hcs_j : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x22 → r ≠ .x23 → st.getReg r = s0.getReg r)
    (hx18_j : st.getReg .x18 = BitVec.ofNat 64 (U_ptr + 2 * colUpperCount (step + 1)))
    (hx22_j : st.getReg .x22 = BitVec.ofNat 64 (step + 1))
    (hmem_j : MemOnlyInPair s st y_ptr (y_ptr + 8 * (k * L)) regSave (regSave + 72))
    (hsave_j : ∀ m, m < 9 → rdW st (regSave + 8 * m) = rdW s0 (regSave + 8 * m))
    (hy_j : ∀ r : Fin k, ((getU st (y_ptr + 8 * L * (k - 1 - r.val)) L : Nat) : Int) % (2 ^ (64 * L) : Int) =
      modeBPartialSum (readUnitUpperH16Mat s U_ptr k) (readVecS s z_ptr L k) r (step + 1) % (2 ^ (64 * L) : Int)) :
    ∃ st', GuardedRunsLe regions image st st'
      (5 + (step + 1) * (22 + 17 * L)) (5 + (step + 1) * (25 + 19 * L)) ∧
      st'.pc = pcAt (base + 30) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x22 → r ≠ .x23 → st'.getReg r = s0.getReg r) ∧
      st'.getReg .x18 = BitVec.ofNat 64 (U_ptr + 2 * colUpperCount (step + 2)) ∧
      st'.getReg .x22 = BitVec.ofNat 64 (step + 2) ∧
      MemOnlyInPair s st' y_ptr (y_ptr + 8 * (k * L)) regSave (regSave + 72) ∧
      (∀ m, m < 9 → rdW st' (regSave + 8 * m) = rdW s0 (regSave + 8 * m)) ∧
      (∀ r : Fin k, ((getU st' (y_ptr + 8 * L * (k - 1 - r.val)) L : Nat) : Int) % (2 ^ (64 * L) : Int) =
        modeBPartialSum (readUnitUpperH16Mat s U_ptr k) (readVecS s z_ptr L k) r (step + 2) % (2 ^ (64 * L) : Int)) := by
  have hk61 : k < 2 ^ 61 := by have : k * 1 ≤ k * L := Nat.mul_le_mul_left k hLpos; omega
  set Umat := readUnitUpperH16Mat s U_ptr k
  set zvec := readVecS s z_ptr L k
  set j := step + 1
  have hjk : j < k := by omega
  have hU_mem : ∀ u, MemOnlyInPair s u y_ptr (y_ptr + 8 * (k * L)) regSave (regSave + 72) →
      ∀ idx, idx < colUpperCount k → rdH u (U_ptr + 2 * idx) = rdH s (U_ptr + 2 * idx) := fun u hm idx hidx => by
    have hlt64 := hU.lt_pow64
    have hdw_align : ((U_ptr + 2 * idx) / 8) * 8 = U_ptr + 8 * (idx / 4) := by have := hU.1; omega
    have hdw_lt : idx / 4 < halfWordsFor (colUpperCount k) := by unfold halfWordsFor; omega
    have hdw_eq : rdW u (((U_ptr + 2 * idx) / 8) * 8) = rdW s (((U_ptr + 2 * idx) / 8) * 8) := by
      rw [hdw_align]
      exact hm _ (by omega) (by rcases hdisj_yU with h | h <;> [right; left] <;> omega)
        (by rcases hdisj_US with h | h <;> [left; right] <;> omega)
    unfold rdH MachineState.getHalfword
    have ha64 : U_ptr + 2 * idx < 2 ^ 64 := by unfold halfWordsFor at hlt64; omega
    rw [alignToDword_ofNat ha64]
    exact congrArg (fun w => extractHalfword w (byteOffset (BitVec.ofNat 64 (U_ptr + 2 * idx)) / 2)) hdw_eq
  have hlt_jk : (st.getReg .x22).toNat < (st.getReg .x20).toNat := by
    rw [hx22_j, hcs_j .x20 (by decide) (by decide) (by decide) (by decide) (by decide), hx20_0,
        bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hjk
  obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by decide) hpc_j) hpc_j hlt_jk
  obtain ⟨a2, ra2, hpca2, hma2, hx23_a2, hra2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 31) (by decide) hpca1) hpca1 (by decide)
  rw [sext12_zero] at hx23_a2
  have hma2_st : a2.mem = st.mem := hma2.trans hma1
  let InnerInv : Nat → State → Prop := fun i ist =>
    ist.pc = pcAt (base + 32) ∧
    (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x22 → r ≠ .x23 → ist.getReg r = s0.getReg r) ∧
    ist.getReg .x18 = BitVec.ofNat 64 (U_ptr + 2 * (colUpperCount j + i)) ∧
    ist.getReg .x22 = BitVec.ofNat 64 j ∧ ist.getReg .x23 = BitVec.ofNat 64 i ∧
    MemOnlyInPair s ist y_ptr (y_ptr + 8 * (k * L)) regSave (regSave + 72) ∧
    (∀ m, m < 9 → rdW ist (regSave + 8 * m) = rdW s0 (regSave + 8 * m)) ∧
    (∀ r : Fin k, ((getU ist (y_ptr + 8 * L * (k - 1 - r.val)) L : Nat) : Int) % (2 ^ (64 * L) : Int) =
      modeBPartialSum Umat zvec r (if r.val < i then j + 1 else j) % (2 ^ (64 * L) : Int))
  have hIn0 : InnerInv 0 a2 := ⟨hpca2,
    fun r hr h1 h18 h22 h23 => (hra2 r h23).trans ((hra1 r).trans (hcs_j r hr h1 h18 h22 h23)),
    by rw [hra2 .x18 (by decide), hra1 .x18, hx18_j, Nat.add_zero],
    (hra2 .x22 (by decide)).trans ((hra1 .x22).trans hx22_j), hx23_a2,
    hmem_j.trans (MemOnlyInPair.of_mem_eq hma2_st _ _ _ _),
    fun m hm => by rw [show rdW a2 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hma2_st]]; exact hsave_j m hm,
    fun r => by
      simp only [Nat.not_lt_zero, ↓reduceIte]
      rw [show getU a2 (y_ptr + 8 * L * (k - 1 - r.val)) L = getU st (y_ptr + 8 * L * (k - 1 - r.val)) L from
        getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hma2_st]]
      exact hy_j r⟩
  have hInStep : ∀ i ist, i < j → InnerInv i ist →
      ∃ ist', GuardedRunsLe regions image ist ist' (22 + 17 * L) (25 + 19 * L) ∧ True ∧ InnerInv (i + 1) ist' := by
    intro i ist hi ⟨hpc_i, hcs_i, hx18_i, hx22_i, hx23_i, hmem_i, hsave_i, hy_i⟩
    have hidx_eq : colUpperCount j + i = colUpperIdx i j := rfl
    have hjL : j * L + L ≤ k * L := by
      have h1 := Nat.mul_le_mul_right L (show j + 1 ≤ k by omega); rw [Nat.succ_mul] at h1; exact h1
    have hiL : (k - 1 - i) * L + L ≤ k * L := by
      have h1 := Nat.mul_le_mul_right L (show k - 1 - i + 1 ≤ k by omega); rw [Nat.succ_mul] at h1; exact h1
    have hjMul : 8 * L * j = 8 * (j * L) := by ring
    have hiMul : 8 * L * (k - 1 - i) = 8 * ((k - 1 - i) * L) := by ring
    have hz_i : getU ist (z_ptr + 8 * L * j) L = getU s (z_ptr + 8 * L * j) L :=
      getU_congr fun m hm => by
        have ha64 : z_ptr + 8 * L * j + 8 * m < 2 ^ 64 := by have := hz.lt_pow64; omega
        exact hmem_i _ ha64 (by rcases hdisj_yz with h | h <;> [right; left] <;> omega)
          (by rcases hdisj_zS with h | h <;> [left; right] <;> omega)
    have hy_ir := hy_i ⟨i, by omega⟩
    simp only [Nat.lt_irrefl, ↓reduceIte] at hy_ir
    obtain ⟨ist', rt', hpct', hcs', hx18', hx23', hmem', hmod'⟩ :=
      dualLiftModeB_inner_step hslice hy hU hz hdisj_yz hLpos hkL hjk hi hbase hpc_i
        ((hcs_i .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx9_0)
        (by rw [hidx_eq] at hx18_i; exact hx18_i)
        ((hcs_i .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx19_0)
        ((hcs_i .x20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx20_0)
        ((hcs_i .x21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx21_0)
        hx22_i hx23_i (hU_mem ist hmem_i (colUpperIdx i j) (colUpperIdx_lt hi hjk)) hz_i hy_ir
    have hmem_pair' : MemOnlyInPair s ist' y_ptr (y_ptr + 8 * (k * L)) regSave (regSave + 72) := fun a ha h1 h2 => by
      have h1' : a < y_ptr + 8 * L * (k - 1 - i) ∨ y_ptr + 8 * L * (k - 1 - i) + 8 * L ≤ a := by
        rcases h1 with h | h <;> [left; right] <;> omega
      exact (hmem' a ha h1').trans (hmem_i a ha h1 h2)
    refine ⟨ist', rt', trivial, hpct',
      fun r hr h1 h18 h22 h23 => (hcs' r hr h1 h18 h23).trans (hcs_i r hr h1 h18 h22 h23),
      by rw [hx18', ← hidx_eq, Nat.add_assoc], (hcs' .x22 (by decide) (by decide) (by decide) (by decide)).trans hx22_i,
      hx23', hmem_pair',
      fun m hm => (hmem' (regSave + 8 * m) (by have := hsave.lt_pow64; omega)
        (by rcases hdisj_yS with h | h <;> [right; left] <;> omega)).trans (hsave_i m hm),
      fun r => by
        by_cases hri : r.val = i
        · have hr_eq : r = ⟨i, by omega⟩ := Fin.ext hri
          rw [hr_eq]; simp only [Nat.lt_succ_self, ↓reduceIte]; exact hmod'
        · have hrL : (k - 1 - r.val) * L + L ≤ k * L := by
            have h1 := Nat.mul_le_mul_right L (show k - 1 - r.val + 1 ≤ k by omega); rw [Nat.succ_mul] at h1; exact h1
          have hrMul : 8 * L * (k - 1 - r.val) = 8 * ((k - 1 - r.val) * L) := by ring
          have hdisj_r : y_ptr + 8 * L * (k - 1 - r.val) + 8 * L ≤ y_ptr + 8 * L * (k - 1 - i) ∨
              y_ptr + 8 * L * (k - 1 - i) + 8 * L ≤ y_ptr + 8 * L * (k - 1 - r.val) := by
            by_cases hlt : r.val < i
            · right; have := Nat.mul_le_mul_left (8 * L) (show (k - 1 - i) + 1 ≤ k - 1 - r.val by omega); linarith
            · left; have := Nat.mul_le_mul_left (8 * L) (show (k - 1 - r.val) + 1 ≤ k - 1 - i by omega); linarith
          rw [hmem'.getU_eq (by have := hy.lt_pow64; omega) hdisj_r]
          have hiff : (r.val < i + 1) ↔ (r.val < i) := by omega
          simp only [hiff]; exact hy_i r⟩
  obtain ⟨b1, rb1, _, hpcb1, hcsb1, hx18b1, hx22b1, hx23b1, hmemb1, hsaveb1, hyb1⟩ :=
    GuardedRunsLe.loop_up (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) j hInStep hIn0
  have hge_ij : (b1.getReg .x22).toNat ≤ (b1.getReg .x23).toNat := by rw [hx23b1, hx22b1]
  obtain ⟨b2, rb2, hpcb2, hmb2, hrb2⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 32) (by decide) hpcb1) hpcb1 hge_ij
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨b3, rb3, hpcb3, hmb3, hx22_b3, hrb3⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 52) (by decide) hpcb2) hpcb2 (by decide) ((hrb2 .x22).trans hx22b1) (by decide)
  obtain ⟨b4, rb4, hpcb4, hmb4, hrb4⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 53) (by decide) hpcb3) hpcb3
      (pcAt_jl base (by omega) (by decide) (by decide))
  have hmb4_1 : b4.mem = b1.mem := hmb4.trans (hmb3.trans hmb2)
  have hrun := ((GuardedRunsLe.of_exact (ra1.thenDo ra2)).thenDo rb1).thenDo (GuardedRunsLe.of_exact ((rb2.thenDo rb3).thenDo rb4))
  refine ⟨b4, hrun.mono (by omega) (by omega), hpcb4,
    fun r hr h1 h18 h22 h23 => (hrb4 r).trans ((hrb3 r h22).trans ((hrb2 r).trans (hcsb1 r hr h1 h18 h22 h23))),
    by rw [hrb4 .x18, hrb3 .x18 (by decide), hrb2 .x18, hx18b1, ← colUpperCount_succ],
    (hrb4 .x22).trans hx22_b3, hmemb1.trans (MemOnlyInPair.of_mem_eq hmb4_1 _ _ _ _),
    fun m hm => by rw [show rdW b4 _ = rdW b1 _ by unfold rdW MachineState.getMem; rw [hmb4_1]]; exact hsaveb1 m hm,
    fun r => by
      rw [show getU b4 (y_ptr + 8 * L * (k - 1 - r.val)) L = getU b1 (y_ptr + 8 * L * (k - 1 - r.val)) L from
        getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmb4_1]]
      have hr1 := hyb1 r
      by_cases hrj : r.val < j
      · simp only [hrj, ↓reduceIte] at hr1; exact hr1
      · simp only [hrj, ↓reduceIte] at hr1; rw [modeBPartialSum_succ_ge Umat zvec r (by omega)]; exact hr1⟩

/-- **Master Relocatable Theorem for `dualLiftModeBCode` (114 instructions):**
Computes exact Mode B dual lift `y = revVec (U *ᵥ z)` reading compact `int16_t` `U` via 1-cycle `LH`,
with ZERO divisions and ZERO overflow whenever `|(U *ᵥ z) r| < 2^(64*L - 1)` for all `r : Fin k`! -/
theorem dualLiftModeB_spec {regions : MemoryRegions} {image : Image}
    {base y_ptr U_ptr z_ptr k L regSave ret : Nat} {s : State}
    (hslice : SliceAt image base dualLiftModeBCode)
    (hy : BufOk regions image y_ptr (k * L) true)
    (hU : HalfBufOk regions image U_ptr (colUpperCount k) false)
    (hz : BufOk regions image z_ptr (k * L) false)
    (hsave : BufOk regions image regSave 9 true)
    (hdisj_yz : y_ptr + 8 * (k * L) ≤ z_ptr ∨ z_ptr + 8 * (k * L) ≤ y_ptr)
    (hdisj_yU : y_ptr + 8 * (k * L) ≤ U_ptr ∨ U_ptr + 8 * halfWordsFor (colUpperCount k) ≤ y_ptr)
    (hdisj_yS : y_ptr + 8 * (k * L) ≤ regSave ∨ regSave + 72 ≤ y_ptr)
    (hdisj_zS : z_ptr + 8 * (k * L) ≤ regSave ∨ regSave + 72 ≤ z_ptr)
    (hdisj_US : U_ptr + 8 * halfWordsFor (colUpperCount k) ≤ regSave ∨ regSave + 72 ≤ U_ptr)
    (hkpos : 0 < k) (hLpos : 0 < L) (hkL : k * L < 2 ^ 61)
    (hret : 0x1000 + 4 * ret < 2 ^ 64) (hbase : 0x1000 + 4 * (base + 50) < 2 ^ 64)
    (hno_ovf : ∀ r : Fin k,
      -(2 ^ (64 * L - 1) : Int) ≤ ((readUnitUpperH16Mat s U_ptr k) *ᵥ (readVecS s z_ptr L k)) r ∧
      ((readUnitUpperH16Mat s U_ptr k) *ᵥ (readVecS s z_ptr L k)) r < (2 ^ (64 * L - 1) : Int))
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 y_ptr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 U_ptr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 z_ptr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 k)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 L)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 regSave) :
    ∃ s' : State,
      GuardedRunsLe regions image s s'
        (30 + k * (21 + 8 * L) + colUpperCount k * (22 + 17 * L))
        (30 + k * (23 + 8 * L) + colUpperCount k * (25 + 19 * L)) ∧
      s'.pc = pcAt ret ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      MemOnlyInPair s s' y_ptr (y_ptr + 8 * (k * L)) regSave (regSave + 72) ∧
      readVecS s' y_ptr L k = revVec ((readUnitUpperH16Mat s U_ptr k) *ᵥ (readVecS s z_ptr L k)) := by
  have hk61 : k < 2 ^ 61 := by have : k * 1 ≤ k * L := Nat.mul_le_mul_left k hLpos; omega
  obtain ⟨s0, r0, hpc0, hmem0, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8,
          hoth0, hx8_0, hx9_0, hx18_0, hx19_0, hx20_0, hx21_0, hx22_0⟩ :=
    dualLiftModeB_save hslice hsave hpc hx10 hx11 hx12 hx13 hx14 hx15
  have hz_s0 : ∀ j, j < k → getU s0 (z_ptr + 8 * L * j) L = getU s (z_ptr + 8 * L * j) L := fun j hj =>
    hmem0.getU_eq (by
      have := hz.lt_pow64
      have h1 : (j + 1) * L ≤ k * L := Nat.mul_le_mul_right L (by omega)
      have h2 : 8 * L * j = 8 * (j * L) := by ring
      rw [Nat.succ_mul] at h1; omega)
      (by
        have h1 : (j + 1) * L ≤ k * L := Nat.mul_le_mul_right L (by omega)
        have h2 : 8 * L * j = 8 * (j * L) := by ring
        rw [Nat.succ_mul] at h1; rcases hdisj_zS with h | h <;> [left; right] <;> omega)
  obtain ⟨s1, r1, hpc1, hcs1, hmem1, hy_init⟩ :=
    dualLiftModeB_init_loop hslice hy hz hdisj_yz hLpos hkL (by omega) hpc0 hx9_0 hx19_0 hx20_0 hx21_0 hx22_0 hz_s0
  obtain ⟨s2, r2, hpc2, hm2, hx22_2, hr2⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by decide) hpc1) hpc1 (by decide)
  rw [sext12_one] at hx22_2
  have hmem_s2 : MemOnlyInPair s s2 y_ptr (y_ptr + 8 * (k * L)) regSave (regSave + 72) := fun a ha h1 h2 => by
    rw [show rdW s2 a = rdW s1 a by unfold rdW MachineState.getMem; rw [hm2], hmem1 a ha h1, hmem0 a ha h2]
  set Umat := readUnitUpperH16Mat s U_ptr k
  set zvec := readVecS s z_ptr L k
  let OuterInv : Nat → State → Prop := fun step st =>
    let j := step + 1
    st.pc = pcAt (base + 30) ∧
    (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x22 → r ≠ .x23 → st.getReg r = s0.getReg r) ∧
    st.getReg .x18 = BitVec.ofNat 64 (U_ptr + 2 * colUpperCount j) ∧
    st.getReg .x22 = BitVec.ofNat 64 j ∧
    MemOnlyInPair s st y_ptr (y_ptr + 8 * (k * L)) regSave (regSave + 72) ∧
    (∀ m, m < 9 → rdW st (regSave + 8 * m) = rdW s0 (regSave + 8 * m)) ∧
    (∀ r : Fin k, ((getU st (y_ptr + 8 * L * (k - 1 - r.val)) L : Nat) : Int) % (2 ^ (64 * L) : Int) =
      modeBPartialSum Umat zvec r j % (2 ^ (64 * L) : Int))
  have hOuter0 : OuterInv 0 s2 := ⟨hpc2,
    fun r hr h1 h18 h22 _ => (hr2 r h22).trans (hcs1 r hr h1 h22),
    by rw [hr2 .x18 (by decide), hcs1 .x18 (by decide) (by decide) (by decide), hx18_0]; rfl,
    hx22_2, hmem_s2,
    fun m hm => by
      rw [show rdW s2 _ = rdW s1 _ by unfold rdW MachineState.getMem; rw [hm2]]
      exact hmem1 _ (by have := hsave.lt_pow64; omega) (by omega),
    fun r => by
      rw [modeBPartialSum_one, show getU s2 (y_ptr + 8 * L * (k - 1 - r.val)) L = getU s1 (y_ptr + 8 * L * (k - 1 - r.val)) L from
            getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm2],
          hy_init r]
      rw [← getS_modEq_getU s (z_ptr + 8 * L * r.val) L, Int.emod_emod]; rfl⟩
  have hOuterRun : ∀ n, n ≤ k - 1 →
      ∃ sf, GuardedRunsLe regions image s2 sf
        (5 * n + colUpperCount (n + 1) * (22 + 17 * L))
        (5 * n + colUpperCount (n + 1) * (25 + 19 * L)) ∧ OuterInv n sf := by
    intro n
    induction n with
    | zero =>
      intro _; exact ⟨s2, (GuardedRunsLe.zero regions image s2).mono (by omega) (by omega), hOuter0⟩
    | succ m ih =>
      intro hm
      obtain ⟨sm, rm, hpc_m, hcs_m, hx18_m, hx22_m, hmem_m, hsave_m, hy_m⟩ := ih (by omega)
      obtain ⟨sm', rm', hInvm'⟩ :=
        dualLiftModeB_outer_step hslice hy hU hz hsave hdisj_yz hdisj_yU hdisj_yS hdisj_zS hdisj_US
          hLpos hkL (by omega) hbase hx9_0 hx19_0 hx20_0 hx21_0 hpc_m hcs_m hx18_m hx22_m hmem_m hsave_m hy_m
      have htri : colUpperCount (m + 2) = colUpperCount (m + 1) + (m + 1) := colUpperCount_succ (m + 1)
      refine ⟨sm', (rm.thenDo rm').mono ?_ ?_, hInvm'⟩ <;> (rw [htri]; nlinarith)
  obtain ⟨sf, rOuter, hpcf, hcsf, _, hx22f, hmemf, hsavef, hyf⟩ := hOuterRun (k - 1) le_rfl
  have hk_eq : k - 1 + 1 = k := by omega
  have hge_k : (sf.getReg .x20).toNat ≤ (sf.getReg .x22).toNat := by
    rw [hx22f, hk_eq, hcsf .x20 (by decide) (by decide) (by decide) (by decide) (by decide), hx20_0]
  obtain ⟨e1, re1, hpce1, hme1, hre1⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by decide) hpcf) hpcf hge_k
      (pcAt_br base (by omega) (by decide) (by decide))
  have hsave_e1 : ∀ m, m < 9 → rdW e1 (regSave + 8 * m) = rdW s0 (regSave + 8 * m) := fun m hm => by
    rw [show rdW e1 _ = rdW sf _ by unfold rdW MachineState.getMem; rw [hme1]]; exact hsavef m hm
  obtain ⟨e2, re2, hpce2, hme2, hcse2⟩ :=
    dualLiftModeB_epilogue hslice hsave.toRead hret hpce1
      ((hre1 .x8).trans ((hcsf .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx8_0))
      ((hsave_e1 0 (by decide)).trans hs0) hra ((hsave_e1 1 (by decide)).trans hs1)
      ((hsave_e1 2 (by decide)).trans hs2) ((hsave_e1 3 (by decide)).trans hs3)
      ((hsave_e1 4 (by decide)).trans hs4) ((hsave_e1 5 (by decide)).trans hs5)
      ((hsave_e1 6 (by decide)).trans hs6) ((hsave_e1 7 (by decide)).trans hs7)
      ((hsave_e1 8 (by decide)).trans hs8)
      (fun r hr h1 h8 h9 h18 h19 h20 h21 h22 h23 =>
        (hre1 r).trans ((hcsf r hr h1 h18 h22 h23).trans (hoth0 r hr h1 h8 h9 h18 h19 h20 h21 h22 h23)))
  have hrun := ((((r0.thenDo r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo rOuter).thenDo
    (GuardedRunsLe.of_exact re1)).thenDo re2
  refine ⟨e2, hrun.mono (by rw [hk_eq]; nlinarith) (by rw [hk_eq]; nlinarith), hpce2, hcse2,
    hmemf.trans (MemOnlyInPair.of_mem_eq (hme2.trans hme1) _ _ _ _), ?_⟩
  funext m
  unfold readVecS revVec
  set r : Fin k := m.rev
  have hm_eq : m.val = k - 1 - r.val := by dsimp only [r, Fin.rev]; omega
  rw [hm_eq]
  have hmod_r : ((getU e2 (y_ptr + 8 * L * (k - 1 - r.val)) L : Nat) : Int) % (2 ^ (64 * L) : Int) =
      (Umat *ᵥ zvec) r % (2 ^ (64 * L) : Int) := by
    rw [show getU e2 (y_ptr + 8 * L * (k - 1 - r.val)) L = getU sf (y_ptr + 8 * L * (k - 1 - r.val)) L from
      getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hme2, hme1]]
    have h1 := hyf r; rw [hk_eq, modeBPartialSum_full] at h1; exact h1
  exact getS_eq_of_modEq hLpos hmod_r (hno_ovf r).1 (hno_ovf r).2

/-- Direct norm-preservation bridge from RV64IM `dualLiftModeB_spec` output to
`Compressor.Dual.modeB_lift_norm_eq`: `‖(A⁻¹)ᵀ y‖ = ‖(reversedDual A * castBasis U) z‖`! -/
theorem dualLiftModeB_norm_eq {k L : Nat} (A : Square k) (s s' : State)
    (y_ptr U_ptr z_ptr : Nat)
    (hy : readVecS s' y_ptr L k = revVec ((readUnitUpperH16Mat s U_ptr k) *ᵥ (readVecS s z_ptr L k))) :
    ‖action (A⁻¹)ᵀ (intCoords (readVecS s' y_ptr L k))‖ =
      ‖action (reversedDual A * castBasis (readUnitUpperH16Mat s U_ptr k))
        (intCoords (readVecS s z_ptr L k))‖ := by
  rw [hy]
  exact modeB_lift_norm_eq A (readUnitUpperH16Mat s U_ptr k) (readVecS s z_ptr L k)

end Compressor.Dual
