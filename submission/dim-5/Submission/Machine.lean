import Submission.Input
import Submission.Arithmetic
import RiscvArtifact

namespace HermiteSVP.Cramer

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

abbrev program := RiscvArtifact.image
abbrev regions (k : Nat) := dimensionRegions k k program 16224 42084 1
abbrev start {k : Nat} (B : Basis k) := riscvDimensionInitial k program B 16224 42084 1

def Solved {k : Nat} (B : Basis k) (v : Vector k) : Prop :=
  let result := execute program 363 (start B) (some (regions k))
  result.exit = .success ∧ riscvDimensionOutput k k 42084 1 result.state = v ∧
    result.cycles ≤ 363

/-- Every transition checks the word at its actual index, the PC, and both
the region guard and the aligned-access guard in the ordinary step. -/
theorem step {k : Nat} {s t : State} {c : Nat} (idx : Nat) (op : Instr)
    (small : idx < 2 ^ 40) (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (decoded : (program.code[idx]?).bind decodeInstruction = some (.base op))
    (allowed : instructionMemoryAllowed (some (regions k)) program s (.base op) = true)
    (effect : ordinaryStep s (.base op) = some t)
    (cost : instructionCycles (.base op) = c) :
    GuardedRuns (regions k) program s t 1 c := by
  subst c
  exact GuardedRuns.ordinary (fetch_of_code program s idx _ small pc decoded) allowed effect

theorem finish {k n c : Nat} {B : Basis k} {s : State} {v : Vector k}
    (steps : GuardedRuns (regions k) program (start B) s n c)
    (pc : s.pc = 0x1098) (halt : s.getReg .x5 = 1) (status : s.getReg .x10 = 0)
    (fuel : n < 363) (cycles : c + 1 ≤ 363)
    (out : riscvDimensionOutput k k 42084 1 s = v) : Solved B v := by
  have done := steps.halt_success (fetch_of_code program s 38 (.base .ECALL) (by decide) pc rfl)
    halt status (362 - n)
  rw [show n + (362 - n + 1) = 363 by omega] at done
  unfold Solved
  rw [done]
  exact ⟨rfl, out, cycles⟩

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem loaded {k : Nat} (B : Basis k) (hk : k ≤ 5) (i j : Fin k) :
    (start B).getMem (BitVec.ofNat 64 (2097160 + 8 * (k * i.val + j.val))) =
      BitVec.ofInt 64 (B i j) := by
  have hw : inputLimbs k = 1 := by interval_cases k <;> decide
  have limb := dimensionInitial_limb (by omega : k ≤ 1024) (le_refl _) program B 16224 42084 1 i j 0
    (by omega)
  simpa only [hw, Nat.add_zero, Nat.mul_one, signedLimb, DIMENSION_INPUT_BASE, Nat.mul_add,
    show ∀ i : Nat, 2097152 + (i + 8) = 2097160 + i by intro; omega] using limb

theorem written (s : State) (a v : Word) : (s.setMem a v).getMem a = v := by
  simp [MachineState.getMem, MachineState.setMem]

theorem readStep {k : Nat} {B : Basis k} {s : State} {r : Reg} {off : BitVec 12} {a v : Word}
    (addr : s.getReg .x10 + signExtend12 off = a)
    (valid : accessValid a 8 = true) (same : s.getMem = (start B).getMem)
    (value : (start B).getMem a = v) :
    ordinaryStep s (.base (.LD r .x10 off)) = some ((s.setReg r v).setPC (s.pc + 4)) := by
  change (if accessValid (s.getReg .x10 + signExtend12 off) 8 then
    some ((s.setReg r (s.getMem (s.getReg .x10 + signExtend12 off))).setPC (s.pc + 4))
    else none) = _
  rw [addr, valid, same, value]
  rfl

theorem writeStep {s : State} {r : Reg} {off : BitVec 12} {a v : Word}
    (addr : s.getReg .x11 + signExtend12 off = a)
    (valid : accessValid a 8 = true) (value : s.getReg r = v) :
    ordinaryStep s (.base (.SD .x11 r off)) = some ((s.setMem a v).setPC (s.pc + 4)) := by
  change (if accessValid (s.getReg .x11 + signExtend12 off) 8 then
    some ((s.setMem (s.getReg .x11 + signExtend12 off) (s.getReg r)).setPC (s.pc + 4))
    else none) = _
  rw [addr, valid, value]
  rfl

theorem untouched (s : State) {a b : Word} (v : Word) (hne : b ≠ a) :
    (s.setMem a v).getMem b = s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem, hne]

theorem decodeEntry {k : Nat} {B : Basis k} (h : EntriesFit 18 B) (i j : Fin k) :
    (BitVec.ofInt 64 (B i j)).toInt = B i j := by
  have e := h i j
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

theorem taken {s : State} {off : BitVec 13} {pc : Word}
    (cond : s.getReg .x22 = 0#64) (target : s.pc + signExtend13 off = pc) :
    ordinaryStep s (.base (.BEQ .x22 .x0 off)) = some (s.setPC pc) := by
  change some (if s.getReg .x22 == 0#64 then s.setPC (s.pc + signExtend13 off)
    else s.setPC (s.pc + 4)) = _
  rw [cond, target]
  rfl

theorem fallthrough {s : State} {off : BitVec 13} {pc : Word}
    (cond : s.getReg .x22 ≠ 0#64) (target : s.pc + 4 = pc) :
    ordinaryStep s (.base (.BEQ .x22 .x0 off)) = some (s.setPC pc) := by
  change some (if s.getReg .x22 == 0#64 then s.setPC (s.pc + signExtend13 off)
    else s.setPC (s.pc + 4)) = _
  rw [ite_eq_right (by simpa using cond), target]

theorem vacant {k : Nat} (B : Basis k) (a : Word)
    (lo : riscvDimensionOutputBase k k ≤ a.toNat) (hi : a.toNat < dataBase program) :
    (start B).getMem a = 0 := by
  change (if DIMENSION_INPUT_BASE ≤ a.toNat ∧ a.toNat < riscvDimensionOutputBase k k then _
    else if dataBase program ≤ a.toNat then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem jump {s : State} {off : BitVec 13} {pc : Word}
    (target : s.pc + signExtend13 off = pc) :
    ordinaryStep s (.base (.BEQ .x0 .x0 off)) = some (s.setPC pc) := by
  rw [← target]
  rfl

theorem mulStep {s : State} {r p q : Reg} {x y : ℤ}
    (left : s.getReg p = BitVec.ofInt 64 x) (right : s.getReg q = BitVec.ofInt 64 y) :
    ordinaryStep s (.base (.MUL r p q)) =
      some ((s.setReg r (BitVec.ofInt 64 (x * y))).setPC (s.pc + 4)) := by
  change some ((s.setReg r (s.getReg p * s.getReg q)).setPC (s.pc + 4)) = _
  rw [left, right, BitVec.ofInt_mul]

theorem addStep {s : State} {r p q : Reg} {x y : ℤ}
    (left : s.getReg p = BitVec.ofInt 64 x) (right : s.getReg q = BitVec.ofInt 64 y) :
    ordinaryStep s (.base (.ADD r p q)) =
      some ((s.setReg r (BitVec.ofInt 64 (x + y))).setPC (s.pc + 4)) := by
  change some ((s.setReg r (s.getReg p + s.getReg q)).setPC (s.pc + 4)) = _
  rw [left, right, BitVec.ofInt_add]

theorem subStep {s : State} {r p q : Reg} {x y : ℤ}
    (left : s.getReg p = BitVec.ofInt 64 x) (right : s.getReg q = BitVec.ofInt 64 y) :
    ordinaryStep s (.base (.SUB r p q)) =
      some ((s.setReg r (BitVec.ofInt 64 (x - y))).setPC (s.pc + 4)) := by
  change some ((s.setReg r (s.getReg p - s.getReg q)).setPC (s.pc + 4)) = _
  rw [left, right, encode_sub]

/-- The one-dimensional path branches straight to the first-coordinate store. -/
theorem run1 (B : Basis 1) (h : EntriesFit 18 B) : Solved B (fun i => B i 0) := by
  let init := start B
  let pre := init.setPC 0x1004
  have dispatch : GuardedRuns (regions 1) program init pre 1 1 :=
    step 0 (.BEQ .x16 .x0 504) (by decide) rfl rfl rfl rfl rfl
  let s0 := (pre.setReg .x31 (4#64)).setPC 0x1008
  have select4 : GuardedRuns (regions 1) program pre s0 1 1 :=
    step 1 (.ADDI .x31 .x0 4) (by decide) rfl rfl rfl rfl rfl
  let s1 := (s0.setReg .x6 (BitVec.ofInt 64 (B 0 0))).setPC 0x100c
  have r0 : GuardedRuns (regions 1) program s0 s1 1 1 :=
    step 2 (.LD .x6 .x10 8) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097160#64) rfl (by decide) rfl (loaded B (by decide) 0 0)) rfl
  let s2 := s1.setPC 0x108c
  have r1 : GuardedRuns (regions 1) program s1 s2 1 1 :=
    step 3 (.BEQ .x12 .x13 128) (by decide) rfl rfl rfl rfl rfl
  let s34 := (s2.setMem 2097168#64 (BitVec.ofInt 64 (B 0 0))).setPC 0x1090
  have r33 : GuardedRuns (regions 1) program s2 s34 1 1 :=
    step 35 (.SD .x11 .x6 0) (by decide) rfl rfl rfl
      (writeStep rfl (by decide) rfl) rfl
  let s35 := (s34.setReg .x5 (1#64)).setPC 0x1094
  have r34 : GuardedRuns (regions 1) program s34 s35 1 1 :=
    step 36 (.ADDI .x5 .x0 1) (by decide) rfl rfl rfl rfl rfl
  let s36 := (s35.setReg .x10 (0#64)).setPC 0x1098
  have r35 : GuardedRuns (regions 1) program s35 s36 1 1 :=
    step 37 (.ADDI .x10 .x0 0) (by decide) rfl rfl rfl rfl rfl
  refine finish (dispatch.thenDo select4 |>.thenDo r0 |>.thenDo r1 |>.thenDo r33 |>.thenDo r34 |>.thenDo r35)
    rfl rfl rfl (by decide) (by decide) ?_
  have mem : s36.getMem = (s2.setMem 2097168#64 (BitVec.ofInt 64 (B 0 0))).getMem := rfl
  funext i
  fin_cases i
  change (s36.getMem 2097168#64).toInt = B 0 0
  rw [mem, written, decodeEntry h]

/-- The first 4 entries are loaded in row order. Register x20 accumulates
the determinant and x22 holds the unsigned interval test. -/
theorem run2 (B : Basis 2) (h : EntriesFit 18 B) :
    (Small B.det 262144 → Solved B (fun i => if i = 0 then B.det else 0)) ∧
    (¬ Small B.det 262144 → Solved B (fun i => B i 0)) := by
  let init := start B
  let pre := init.setPC 0x1004
  have dispatch : GuardedRuns (regions 2) program init pre 1 1 :=
    step 0 (.BEQ .x16 .x0 504) (by decide) rfl rfl rfl rfl rfl
  let s0 := (pre.setReg .x31 (4#64)).setPC 0x1008
  have select4 : GuardedRuns (regions 2) program pre s0 1 1 :=
    step 1 (.ADDI .x31 .x0 4) (by decide) rfl rfl rfl rfl rfl
  let s1 := (s0.setReg .x6 (BitVec.ofInt 64 (B 0 0))).setPC 0x100c
  have r0 : GuardedRuns (regions 2) program s0 s1 1 1 :=
    step 2 (.LD .x6 .x10 8) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097160#64) rfl (by decide) rfl (loaded B (by decide) 0 0)) rfl
  let s2 := s1.setPC 0x1010
  have r1 : GuardedRuns (regions 2) program s1 s2 1 1 :=
    step 3 (.BEQ .x12 .x13 128) (by decide) rfl rfl rfl rfl rfl
  let s3 := (s2.setReg .x7 (BitVec.ofInt 64 (B 0 1))).setPC 0x1014
  have r2 : GuardedRuns (regions 2) program s2 s3 1 1 :=
    step 4 (.LD .x7 .x10 16) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097168#64) rfl (by decide) rfl (loaded B (by decide) 0 1)) rfl
  let s4 := (s3.setReg .x8 (BitVec.ofInt 64 (B 1 0))).setPC 0x1018
  have r3 : GuardedRuns (regions 2) program s3 s4 1 1 :=
    step 5 (.LD .x8 .x10 24) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097176#64) rfl (by decide) rfl (loaded B (by decide) 1 0)) rfl
  let s5 := (s4.setReg .x9 (BitVec.ofInt 64 (B 1 1))).setPC 0x101c
  have r4 : GuardedRuns (regions 2) program s4 s5 1 1 :=
    step 6 (.LD .x9 .x10 32) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097184#64) rfl (by decide) rfl (loaded B (by decide) 1 1)) rfl
  let s6 := (s5.setReg .x5 (2#64)).setPC 0x1020
  have r5 : GuardedRuns (regions 2) program s5 s6 1 1 :=
    step 7 (.ADDI .x5 .x0 2) (by decide) rfl rfl rfl rfl rfl
  let s7 := s6.setPC 0x10a4
  have r6 : GuardedRuns (regions 2) program s6 s7 1 1 :=
    step 8 (.BEQ .x12 .x5 132) (by decide) rfl rfl rfl rfl rfl
  let v40 := B 0 0 * B 1 1
  let s40 := (s7.setReg .x20 (BitVec.ofInt 64 v40)).setPC 0x10a8
  have r39 : GuardedRuns (regions 2) program s7 s40 1 2 :=
    step 41 (.MUL .x20 .x6 .x9) (by decide) rfl rfl rfl (mulStep rfl rfl) rfl
  let v41 := B 0 1 * B 1 0
  let s41 := (s40.setReg .x19 (BitVec.ofInt 64 v41)).setPC 0x10ac
  have r40 : GuardedRuns (regions 2) program s40 s41 1 2 :=
    step 42 (.MUL .x19 .x7 .x8) (by decide) rfl rfl rfl (mulStep rfl rfl) rfl
  let v42 := v40 - v41
  let s42 := (s41.setReg .x20 (BitVec.ofInt 64 v42)).setPC 0x10b0
  have r41 : GuardedRuns (regions 2) program s41 s42 1 1 :=
    step 43 (.SUB .x20 .x20 .x19) (by decide) rfl rfl rfl (subStep rfl rfl) rfl
  let s43 := (s42.setReg .x22 (262144#64)).setPC 0x10b4
  have r42 : GuardedRuns (regions 2) program s42 s43 1 1 :=
    step 44 (.LUI .x22 64) (by decide) rfl rfl rfl rfl rfl
  let s44 := (s43.setReg .x22 (s43.getReg .x20 + s43.getReg .x22)).setPC 0x10b8
  have r43 : GuardedRuns (regions 2) program s43 s44 1 1 :=
    step 45 (.ADD .x22 .x20 .x22) (by decide) rfl rfl rfl rfl rfl
  let s45 := (s44.setReg .x22 (s44.getReg .x22 >>> 19)).setPC 0x10bc
  have r44 : GuardedRuns (regions 2) program s44 s45 1 1 :=
    step 46 (.SRLI .x22 .x22 19) (by decide) rfl rfl rfl rfl rfl
  have block := dispatch.thenDo select4 |>.thenDo r0 |>.thenDo r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5
      |>.thenDo r6 |>.thenDo r39 |>.thenDo r40 |>.thenDo r41 |>.thenDo r42 |>.thenDo r43
      |>.thenDo r44
  have det : s42.getReg .x20 = BitVec.ofInt 64 B.det := by
    rw [Matrix.det_fin_two]
    rfl
  have test : s45.getReg .x22 = 0#64 ↔ Small B.det 262144 := by
    change (s42.getReg .x20 + BitVec.ofInt 64 262144) >>> 19 = 0#64 ↔ _
    rw [det, test2 (bound2 h)]
  constructor
  · intro branch
    let s46 := s45.setPC 0x109c
    have r45 : GuardedRuns (regions 2) program s45 s46 1 1 :=
      step 47 (.BEQ .x22 .x0 (-32)) (by decide) rfl rfl rfl
        (taken (test.mpr branch) (by change 0x10bc#64 + signExtend13 (-32) = 0x109c#64; decide +kernel)) rfl
    let s38 := (s46.setMem 2097192#64 (BitVec.ofInt 64 B.det)).setPC 0x10a0
    have r37 : GuardedRuns (regions 2) program s46 s38 1 1 :=
      step 39 (.SD .x11 .x20 0) (by decide) rfl rfl rfl
        (writeStep rfl (by decide) det) rfl
    let s39 := s38.setPC 0x1090
    have r38 : GuardedRuns (regions 2) program s38 s39 1 1 :=
      step 40 (.BEQ .x0 .x0 (-16)) (by decide) rfl rfl rfl
        (jump (by change 0x10a0#64 + signExtend13 (-16) = 0x1090#64; decide +kernel)) rfl
    let s35 := (s39.setReg .x5 (1#64)).setPC 0x1094
    have r34 : GuardedRuns (regions 2) program s39 s35 1 1 :=
      step 36 (.ADDI .x5 .x0 1) (by decide) rfl rfl rfl rfl rfl
    let s36 := (s35.setReg .x10 (0#64)).setPC 0x1098
    have r35 : GuardedRuns (regions 2) program s35 s36 1 1 :=
      step 37 (.ADDI .x10 .x0 0) (by decide) rfl rfl rfl rfl rfl
    refine finish (block |>.thenDo r45 |>.thenDo r37 |>.thenDo r38 |>.thenDo r34 |>.thenDo r35)
      rfl rfl rfl (by decide) (by decide) ?_
    have mem : s36.getMem =
        (s46.setMem 2097192#64 (BitVec.ofInt 64 B.det)).getMem := rfl
    funext i
    fin_cases i
    · change (s36.getMem 2097192#64).toInt = B.det
      rw [mem, written]
      have hd := bound2 h
      rw [abs_le] at hd
      apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
    · change (s36.getMem 2097200#64).toInt = 0
      have before : s46.getMem = (start B).getMem := rfl
      rw [mem, untouched _ _ (by decide), before, vacant B _ (by decide) (by decide)]
      rfl
  · intro branch
    let s46 := s45.setPC 0x10c0
    have r45 : GuardedRuns (regions 2) program s45 s46 1 1 :=
      step 47 (.BEQ .x22 .x0 (-32)) (by decide) rfl rfl rfl
        (fallthrough (mt test.mp branch) rfl) rfl
    let s47 := (s46.setMem 2097200#64 (BitVec.ofInt 64 (B 1 0))).setPC 0x10c4
    have r46 : GuardedRuns (regions 2) program s46 s47 1 1 :=
      step 48 (.SD .x11 .x8 8) (by decide) rfl rfl rfl
        (writeStep rfl (by decide) rfl) rfl
    let s48 := s47.setPC 0x108c
    have r47 : GuardedRuns (regions 2) program s47 s48 1 1 :=
      step 49 (.BEQ .x0 .x0 (-56)) (by decide) rfl rfl rfl
        (jump (by change 0x10c4#64 + signExtend13 (-56) = 0x108c#64; decide +kernel)) rfl
    let s34 := (s48.setMem 2097192#64 (BitVec.ofInt 64 (B 0 0))).setPC 0x1090
    have r33 : GuardedRuns (regions 2) program s48 s34 1 1 :=
      step 35 (.SD .x11 .x6 0) (by decide) rfl rfl rfl
        (writeStep rfl (by decide) rfl) rfl
    let s35 := (s34.setReg .x5 (1#64)).setPC 0x1094
    have r34 : GuardedRuns (regions 2) program s34 s35 1 1 :=
      step 36 (.ADDI .x5 .x0 1) (by decide) rfl rfl rfl rfl rfl
    let s36 := (s35.setReg .x10 (0#64)).setPC 0x1098
    have r35 : GuardedRuns (regions 2) program s35 s36 1 1 :=
      step 37 (.ADDI .x10 .x0 0) (by decide) rfl rfl rfl rfl rfl
    refine finish (block |>.thenDo r45 |>.thenDo r46 |>.thenDo r47 |>.thenDo r33 |>.thenDo r34
      |>.thenDo r35)
      rfl rfl rfl (by decide) (by decide) ?_
    have mem : s36.getMem =
        ((s46.setMem 2097200#64 (BitVec.ofInt 64 (B 1 0))).setMem 2097192#64 (BitVec.ofInt 64 (B 0 0))).getMem := rfl
    funext i
    fin_cases i
    · change (s36.getMem 2097192#64).toInt = B 0 0
      rw [mem, written, decodeEntry h]
    · change (s36.getMem 2097200#64).toInt = B 1 0
      rw [mem, untouched _ _ (by decide), written, decodeEntry h]

/-- The first 9 entries are loaded in row order. Register x20 accumulates
the determinant and x22 holds the unsigned interval test. -/
theorem run3 (B : Basis 3) (h : EntriesFit 18 B) :
    (Small B.det 524288 → Solved B (fun i => if i = 0 then B.det else 0)) ∧
    (¬ Small B.det 524288 → Solved B (fun i => B i 0)) := by
  let init := start B
  let pre := init.setPC 0x1004
  have dispatch : GuardedRuns (regions 3) program init pre 1 1 :=
    step 0 (.BEQ .x16 .x0 504) (by decide) rfl rfl rfl rfl rfl
  let s0 := (pre.setReg .x31 (4#64)).setPC 0x1008
  have select4 : GuardedRuns (regions 3) program pre s0 1 1 :=
    step 1 (.ADDI .x31 .x0 4) (by decide) rfl rfl rfl rfl rfl
  let s1 := (s0.setReg .x6 (BitVec.ofInt 64 (B 0 0))).setPC 0x100c
  have r0 : GuardedRuns (regions 3) program s0 s1 1 1 :=
    step 2 (.LD .x6 .x10 8) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097160#64) rfl (by decide) rfl (loaded B (by decide) 0 0)) rfl
  let s2 := s1.setPC 0x1010
  have r1 : GuardedRuns (regions 3) program s1 s2 1 1 :=
    step 3 (.BEQ .x12 .x13 128) (by decide) rfl rfl rfl rfl rfl
  let s3 := (s2.setReg .x7 (BitVec.ofInt 64 (B 0 1))).setPC 0x1014
  have r2 : GuardedRuns (regions 3) program s2 s3 1 1 :=
    step 4 (.LD .x7 .x10 16) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097168#64) rfl (by decide) rfl (loaded B (by decide) 0 1)) rfl
  let s4 := (s3.setReg .x8 (BitVec.ofInt 64 (B 0 2))).setPC 0x1018
  have r3 : GuardedRuns (regions 3) program s3 s4 1 1 :=
    step 5 (.LD .x8 .x10 24) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097176#64) rfl (by decide) rfl (loaded B (by decide) 0 2)) rfl
  let s5 := (s4.setReg .x9 (BitVec.ofInt 64 (B 1 0))).setPC 0x101c
  have r4 : GuardedRuns (regions 3) program s4 s5 1 1 :=
    step 6 (.LD .x9 .x10 32) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097184#64) rfl (by decide) rfl (loaded B (by decide) 1 0)) rfl
  let s6 := (s5.setReg .x5 (2#64)).setPC 0x1020
  have r5 : GuardedRuns (regions 3) program s5 s6 1 1 :=
    step 7 (.ADDI .x5 .x0 2) (by decide) rfl rfl rfl rfl rfl
  let s7 := s6.setPC 0x1024
  have r6 : GuardedRuns (regions 3) program s6 s7 1 1 :=
    step 8 (.BEQ .x12 .x5 132) (by decide) rfl rfl rfl rfl rfl
  let s8 := (s7.setReg .x14 (BitVec.ofInt 64 (B 1 1))).setPC 0x1028
  have r7 : GuardedRuns (regions 3) program s7 s8 1 1 :=
    step 9 (.LD .x14 .x10 40) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097192#64) rfl (by decide) rfl (loaded B (by decide) 1 1)) rfl
  let s9 := (s8.setReg .x15 (BitVec.ofInt 64 (B 1 2))).setPC 0x102c
  have r8 : GuardedRuns (regions 3) program s8 s9 1 1 :=
    step 10 (.LD .x15 .x10 48) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097200#64) rfl (by decide) rfl (loaded B (by decide) 1 2)) rfl
  let s10 := (s9.setReg .x23 (BitVec.ofInt 64 (B 2 0))).setPC 0x1030
  have r9 : GuardedRuns (regions 3) program s9 s10 1 1 :=
    step 11 (.LD .x23 .x10 56) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097208#64) rfl (by decide) rfl (loaded B (by decide) 2 0)) rfl
  let s11 := (s10.setReg .x17 (BitVec.ofInt 64 (B 2 1))).setPC 0x1034
  have r10 : GuardedRuns (regions 3) program s10 s11 1 1 :=
    step 12 (.LD .x17 .x10 64) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097216#64) rfl (by decide) rfl (loaded B (by decide) 2 1)) rfl
  let s12 := (s11.setReg .x18 (BitVec.ofInt 64 (B 2 2))).setPC 0x1038
  have r11 : GuardedRuns (regions 3) program s11 s12 1 1 :=
    step 13 (.LD .x18 .x10 72) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097224#64) rfl (by decide) rfl (loaded B (by decide) 2 2)) rfl
  -- Dimension three falls through the comparison against four.
  let s13 := s12.setPC 0x103c
  have r12 : GuardedRuns (regions 3) program s12 s13 1 1 :=
    step 14 (.BEQ .x12 .x31 144) (by decide) rfl rfl rfl rfl rfl
  let v14 := B 1 1 * B 2 2
  let s14 := (s13.setReg .x19 (BitVec.ofInt 64 v14)).setPC 0x1040
  have r13 : GuardedRuns (regions 3) program s13 s14 1 2 :=
    step 15 (.MUL .x19 .x14 .x18) (by decide) rfl rfl rfl (mulStep rfl rfl) rfl
  let v15 := B 1 2 * B 2 1
  let s15 := (s14.setReg .x21 (BitVec.ofInt 64 v15)).setPC 0x1044
  have r14 : GuardedRuns (regions 3) program s14 s15 1 2 :=
    step 16 (.MUL .x21 .x15 .x17) (by decide) rfl rfl rfl (mulStep rfl rfl) rfl
  let v16 := v14 - v15
  let s16 := (s15.setReg .x19 (BitVec.ofInt 64 v16)).setPC 0x1048
  have r15 : GuardedRuns (regions 3) program s15 s16 1 1 :=
    step 17 (.SUB .x19 .x19 .x21) (by decide) rfl rfl rfl (subStep rfl rfl) rfl
  let v17 := B 0 0 * v16
  let s17 := (s16.setReg .x20 (BitVec.ofInt 64 v17)).setPC 0x104c
  have r16 : GuardedRuns (regions 3) program s16 s17 1 2 :=
    step 18 (.MUL .x20 .x6 .x19) (by decide) rfl rfl rfl (mulStep rfl rfl) rfl
  let v18 := B 1 0 * B 2 2
  let s18 := (s17.setReg .x19 (BitVec.ofInt 64 v18)).setPC 0x1050
  have r17 : GuardedRuns (regions 3) program s17 s18 1 2 :=
    step 19 (.MUL .x19 .x9 .x18) (by decide) rfl rfl rfl (mulStep rfl rfl) rfl
  let v19 := B 1 2 * B 2 0
  let s19 := (s18.setReg .x21 (BitVec.ofInt 64 v19)).setPC 0x1054
  have r18 : GuardedRuns (regions 3) program s18 s19 1 2 :=
    step 20 (.MUL .x21 .x15 .x23) (by decide) rfl rfl rfl (mulStep rfl rfl) rfl
  let v20 := v18 - v19
  let s20 := (s19.setReg .x19 (BitVec.ofInt 64 v20)).setPC 0x1058
  have r19 : GuardedRuns (regions 3) program s19 s20 1 1 :=
    step 21 (.SUB .x19 .x19 .x21) (by decide) rfl rfl rfl (subStep rfl rfl) rfl
  let v21 := B 0 1 * v20
  let s21 := (s20.setReg .x19 (BitVec.ofInt 64 v21)).setPC 0x105c
  have r20 : GuardedRuns (regions 3) program s20 s21 1 2 :=
    step 22 (.MUL .x19 .x7 .x19) (by decide) rfl rfl rfl (mulStep rfl rfl) rfl
  let v22 := v17 - v21
  let s22 := (s21.setReg .x20 (BitVec.ofInt 64 v22)).setPC 0x1060
  have r21 : GuardedRuns (regions 3) program s21 s22 1 1 :=
    step 23 (.SUB .x20 .x20 .x19) (by decide) rfl rfl rfl (subStep rfl rfl) rfl
  let v23 := B 1 0 * B 2 1
  let s23 := (s22.setReg .x19 (BitVec.ofInt 64 v23)).setPC 0x1064
  have r22 : GuardedRuns (regions 3) program s22 s23 1 2 :=
    step 24 (.MUL .x19 .x9 .x17) (by decide) rfl rfl rfl (mulStep rfl rfl) rfl
  let v24 := B 1 1 * B 2 0
  let s24 := (s23.setReg .x21 (BitVec.ofInt 64 v24)).setPC 0x1068
  have r23 : GuardedRuns (regions 3) program s23 s24 1 2 :=
    step 25 (.MUL .x21 .x14 .x23) (by decide) rfl rfl rfl (mulStep rfl rfl) rfl
  let v25 := v23 - v24
  let s25 := (s24.setReg .x19 (BitVec.ofInt 64 v25)).setPC 0x106c
  have r24 : GuardedRuns (regions 3) program s24 s25 1 1 :=
    step 26 (.SUB .x19 .x19 .x21) (by decide) rfl rfl rfl (subStep rfl rfl) rfl
  let v26 := B 0 2 * v25
  let s26 := (s25.setReg .x19 (BitVec.ofInt 64 v26)).setPC 0x1070
  have r25 : GuardedRuns (regions 3) program s25 s26 1 2 :=
    step 27 (.MUL .x19 .x8 .x19) (by decide) rfl rfl rfl (mulStep rfl rfl) rfl
  let v27 := v22 + v26
  let s27 := (s26.setReg .x20 (BitVec.ofInt 64 v27)).setPC 0x1074
  have r26 : GuardedRuns (regions 3) program s26 s27 1 1 :=
    step 28 (.ADD .x20 .x20 .x19) (by decide) rfl rfl rfl (addStep rfl rfl) rfl
  let s28 := (s27.setReg .x22 (524288#64)).setPC 0x1078
  have r27 : GuardedRuns (regions 3) program s27 s28 1 1 :=
    step 29 (.LUI .x22 128) (by decide) rfl rfl rfl rfl rfl
  let s29 := (s28.setReg .x22 (s28.getReg .x20 + s28.getReg .x22)).setPC 0x107c
  have r28 : GuardedRuns (regions 3) program s28 s29 1 1 :=
    step 30 (.ADD .x22 .x20 .x22) (by decide) rfl rfl rfl rfl rfl
  let s30 := (s29.setReg .x22 (s29.getReg .x22 >>> 20)).setPC 0x1080
  have r29 : GuardedRuns (regions 3) program s29 s30 1 1 :=
    step 31 (.SRLI .x22 .x22 20) (by decide) rfl rfl rfl rfl rfl
  have block := dispatch.thenDo select4 |>.thenDo r0 |>.thenDo r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5
      |>.thenDo r6 |>.thenDo r7 |>.thenDo r8 |>.thenDo r9 |>.thenDo r10 |>.thenDo r11
      |>.thenDo r12 |>.thenDo r13 |>.thenDo r14 |>.thenDo r15 |>.thenDo r16 |>.thenDo r17 |>.thenDo r18
      |>.thenDo r19 |>.thenDo r20 |>.thenDo r21 |>.thenDo r22 |>.thenDo r23 |>.thenDo r24
      |>.thenDo r25 |>.thenDo r26 |>.thenDo r27 |>.thenDo r28 |>.thenDo r29
  have det : s27.getReg .x20 = BitVec.ofInt 64 B.det := by
    rw [expansion]
    rfl
  have test : s30.getReg .x22 = 0#64 ↔ Small B.det 524288 := by
    change (s27.getReg .x20 + BitVec.ofInt 64 524288) >>> 20 = 0#64 ↔ _
    rw [det, test3 (bound3 h)]
  constructor
  · intro branch
    let s31 := s30.setPC 0x109c
    have r30 : GuardedRuns (regions 3) program s30 s31 1 1 :=
      step 32 (.BEQ .x22 .x0 28) (by decide) rfl rfl rfl
        (taken (test.mpr branch) rfl) rfl
    let s38 := (s31.setMem 2097232#64 (BitVec.ofInt 64 B.det)).setPC 0x10a0
    have r37 : GuardedRuns (regions 3) program s31 s38 1 1 :=
      step 39 (.SD .x11 .x20 0) (by decide) rfl rfl rfl
        (writeStep rfl (by decide) det) rfl
    let s39 := s38.setPC 0x1090
    have r38 : GuardedRuns (regions 3) program s38 s39 1 1 :=
      step 40 (.BEQ .x0 .x0 (-16)) (by decide) rfl rfl rfl
        (jump (by change 0x10a0#64 + signExtend13 (-16) = 0x1090#64; decide +kernel)) rfl
    let s35 := (s39.setReg .x5 (1#64)).setPC 0x1094
    have r34 : GuardedRuns (regions 3) program s39 s35 1 1 :=
      step 36 (.ADDI .x5 .x0 1) (by decide) rfl rfl rfl rfl rfl
    let s36 := (s35.setReg .x10 (0#64)).setPC 0x1098
    have r35 : GuardedRuns (regions 3) program s35 s36 1 1 :=
      step 37 (.ADDI .x10 .x0 0) (by decide) rfl rfl rfl rfl rfl
    refine finish (block |>.thenDo r30 |>.thenDo r37 |>.thenDo r38 |>.thenDo r34 |>.thenDo r35)
      rfl rfl rfl (by decide) (by decide) ?_
    have mem : s36.getMem =
        (s31.setMem 2097232#64 (BitVec.ofInt 64 B.det)).getMem := rfl
    funext i
    fin_cases i
    · change (s36.getMem 2097232#64).toInt = B.det
      rw [mem, written]
      have hd := bound3 h
      rw [abs_le] at hd
      apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
    · change (s36.getMem 2097240#64).toInt = 0
      have before : s31.getMem = (start B).getMem := rfl
      rw [mem, untouched _ _ (by decide), before, vacant B _ (by decide) (by decide)]
      rfl
    · change (s36.getMem 2097248#64).toInt = 0
      have before : s31.getMem = (start B).getMem := rfl
      rw [mem, untouched _ _ (by decide), before, vacant B _ (by decide) (by decide)]
      rfl
  · intro branch
    let s31 := s30.setPC 0x1084
    have r30 : GuardedRuns (regions 3) program s30 s31 1 1 :=
      step 32 (.BEQ .x22 .x0 28) (by decide) rfl rfl rfl
        (fallthrough (mt test.mp branch) rfl) rfl
    let s32 := (s31.setMem 2097248#64 (BitVec.ofInt 64 (B 2 0))).setPC 0x1088
    have r31 : GuardedRuns (regions 3) program s31 s32 1 1 :=
      step 33 (.SD .x11 .x23 16) (by decide) rfl rfl rfl
        (writeStep rfl (by decide) rfl) rfl
    let s33 := (s32.setMem 2097240#64 (BitVec.ofInt 64 (B 1 0))).setPC 0x108c
    have r32 : GuardedRuns (regions 3) program s32 s33 1 1 :=
      step 34 (.SD .x11 .x9 8) (by decide) rfl rfl rfl
        (writeStep rfl (by decide) rfl) rfl
    let s34 := (s33.setMem 2097232#64 (BitVec.ofInt 64 (B 0 0))).setPC 0x1090
    have r33 : GuardedRuns (regions 3) program s33 s34 1 1 :=
      step 35 (.SD .x11 .x6 0) (by decide) rfl rfl rfl
        (writeStep rfl (by decide) rfl) rfl
    let s35 := (s34.setReg .x5 (1#64)).setPC 0x1094
    have r34 : GuardedRuns (regions 3) program s34 s35 1 1 :=
      step 36 (.ADDI .x5 .x0 1) (by decide) rfl rfl rfl rfl rfl
    let s36 := (s35.setReg .x10 (0#64)).setPC 0x1098
    have r35 : GuardedRuns (regions 3) program s35 s36 1 1 :=
      step 37 (.ADDI .x10 .x0 0) (by decide) rfl rfl rfl rfl rfl
    refine finish (block |>.thenDo r30 |>.thenDo r31 |>.thenDo r32 |>.thenDo r33 |>.thenDo r34
      |>.thenDo r35)
      rfl rfl rfl (by decide) (by decide) ?_
    have mem : s36.getMem =
        (((s31.setMem 2097248#64 (BitVec.ofInt 64 (B 2 0))).setMem 2097240#64 (BitVec.ofInt 64 (B 1 0))).setMem 2097232#64 (BitVec.ofInt 64 (B 0 0))).getMem := rfl
    funext i
    fin_cases i
    · change (s36.getMem 2097232#64).toInt = B 0 0
      rw [mem, written, decodeEntry h]
    · change (s36.getMem 2097240#64).toInt = B 1 0
      rw [mem, untouched _ _ (by decide), written, decodeEntry h]
    · change (s36.getMem 2097248#64).toInt = B 2 0
      rw [mem, untouched _ _ (by decide), untouched _ _ (by decide), written, decodeEntry h]

end HermiteSVP.Cramer
