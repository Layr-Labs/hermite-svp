import Submission.Table
import RiscvCandidate.Execution

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64

set_option maxRecDepth 8000

private abbrev word := BitVec.ofNat 64

private theorem fetch_header {s : State} (i : Nat) (instr : Instruction) (hi : i < 11)
    (pc : s.pc = word (4096 + 4*i)) (hd : header[i]?.bind decodeInstruction = some instr) : fetch image s = some instr := by
  apply fetch_of_code image s i instr (by omega) pc
  change ((header ++ _)[i]?).bind decodeInstruction = _
  rw [List.getElem?_append_left (show i < header.length from hi)]; exact hd

private theorem scaled (a b : Nat) : word a <<< b = word (2^b * a) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  rw [show BitVec.twoPow 64 b = word (2^b) from BitVec.eq_of_toNat_eq (by simp [word, BitVec.toNat_twoPow])]
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private theorem aligned (k : Nat) : word (4096 + 4*k) &&& ~~~1#64 = word (4096 + 4*k) := by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_one]
    by_cases hz : i = 0
    · subst i
      have even : (4096 + 4*k) % 2 = 0 := by omega
      rw [BitVec.getLsbD_ofNat, Nat.testBit_zero]
      simp [even]
    · simp [hi, hz]

private theorem init_arithmetic (o n : Nat) :
    word o + word (8*n) = BitVec.ofInt 64 ((o : Int) + 8*n) := by
  rw [← BitVec.ofNat_add, ← BitVec.ofInt_natCast]
  congr 1

private theorem setup_end {n : Nat} (s : State) (pc : s.pc = 0x1000)
    (dst : s.getReg .x11 = word (riscvDimensionOutputBase n)) (count : s.getReg .x12 = word n) :
    ∃ s2, Runs image s s2 2 2 ∧ s2.pc = 0x1008 ∧ s2.getReg .x12 = word n ∧
      s2.getReg .x6 = word (8*n) ∧ s2.getReg .x10 = s.getReg .x10 ∧
      s2.getReg .x11 = BitVec.ofInt 64 ((riscvDimensionOutputBase n : Int) + 8*n) ∧ s2.mem = s.mem := by
  let s1 := execInstrBr s (.SLLI .x6 .x12 3)
  have r0 : Runs image s s1 1 1 := Runs.ordinary
    (fetch_header (s := s) 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl
  have p1 : s1.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  let s2 := execInstrBr s1 (.ADD .x11 .x11 .x6)
  have r1 : Runs image s1 s2 1 1 := Runs.ordinary
    (fetch_header (s := s1) 1 (.base (.ADD .x11 .x11 .x6)) (by decide) p1 rfl) rfl
  have p2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [p1]; rfl
  have stride : s1.getReg .x6 = word (8*n) := by
    change s.getReg .x12 <<< 3 = _; rw [count, scaled]; rfl
  have outputEnd : s2.getReg .x11 = BitVec.ofInt 64 ((riscvDimensionOutputBase n : Int) + 8*n) := by
    change s.getReg .x11 + s1.getReg .x6 = _
    rw [dst, stride]
    exact init_arithmetic _ _
  exact ⟨s2, r0.thenDo r1, p2, count, stride, rfl, outputEnd, rfl⟩

private theorem preserve_add (s : State) (pc : s.pc = 0x1008) :
    ∃ t, Runs image s t 1 1 ∧ t.pc = 0x100c ∧
      t.getReg .x9 = s.getReg .x11 + signExtend12 (-2048) ∧
      (∀ r, Reg.x9 ≠ r → t.getReg r = s.getReg r) ∧ t.mem = s.mem := by
  let t := execInstrBr s (.ADDI .x9 .x11 (-2048))
  have step : Runs image s t 1 1 := Runs.ordinary
    (fetch_header (s := s) 2 (.base (.ADDI .x9 .x11 (-2048))) (by decide) pc rfl) rfl
  refine ⟨t, step, ?_, ?_, ?_, ?_⟩
  · change s.pc + 4 = _; rw [pc]; rfl
  · rfl
  · intro r hr; simp only [t, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr]
  · rfl

private theorem preserve_lui (s : State) (pc : s.pc = 0x100c) :
    ∃ t, Runs image s t 1 1 ∧ t.pc = 0x1010 ∧ t.getReg .x15 = BitVec.ofInt 64 4096 ∧
      (∀ r, Reg.x15 ≠ r → t.getReg r = s.getReg r) ∧ t.mem = s.mem := by
  let t := execInstrBr s (.LUI .x15 1)
  have step : Runs image s t 1 1 := Runs.ordinary
    (fetch_header (s := s) 3 (.base (.LUI .x15 1)) (by decide) pc rfl) rfl
  refine ⟨t, step, ?_, ?_, ?_, ?_⟩
  · change s.pc + 4 = _; rw [pc]; rfl
  · rfl
  · intro r hr; simp only [t, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr]
  · rfl

private theorem preserve_sub (s : State) (pc : s.pc = 0x1010) :
    ∃ t, Runs image s t 1 1 ∧ t.pc = 0x1014 ∧ t.getReg .x8 = s.getReg .x9 - s.getReg .x15 ∧
      (∀ r, Reg.x8 ≠ r → t.getReg r = s.getReg r) ∧ t.mem = s.mem := by
  let t := execInstrBr s (.SUB .x8 .x9 .x15)
  have step : Runs image s t 1 1 := Runs.ordinary
    (fetch_header (s := s) 4 (.base (.SUB .x8 .x9 .x15)) (by decide) pc rfl) rfl
  refine ⟨t, step, ?_, ?_, ?_, ?_⟩
  · change s.pc + 4 = _; rw [pc]; rfl
  · rfl
  · intro r hr; simp only [t, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr]
  · rfl

private theorem page_address (x : Word) (o : Int) (hx : x = BitVec.ofInt 64 o) :
    x + signExtend12 (-2048) = BitVec.ofInt 64 (o - 2048) := by
  rw [hx, show signExtend12 (-2048) = BitVec.ofInt 64 (-2048) by decide, ← BitVec.ofInt_add]
  exact congrArg (BitVec.ofInt 64) (by omega)

private theorem second_page_address (x y : Word) (o : Int) (hx : x = BitVec.ofInt 64 (o-2048))
    (hy : y = BitVec.ofInt 64 4096) : x-y = BitVec.ofInt 64 (o-6144) := by
  rw [hx, hy, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
  exact congrArg (BitVec.ofInt 64) (by omega)

private theorem setup_offsets {n : Nat} (s2 : State) (p2 : s2.pc = 0x1008)
    (outputEnd : s2.getReg .x11 = BitVec.ofInt 64 ((riscvDimensionOutputBase n : Int) + 8*n)) :
    ∃ s5, Runs image s2 s5 3 3 ∧ s5.pc = 0x1014 ∧ s5.getReg .x12 = s2.getReg .x12 ∧
      s5.getReg .x6 = s2.getReg .x6 ∧ s5.getReg .x10 = s2.getReg .x10 ∧
      s5.getReg .x8 = BitVec.ofInt 64 ((riscvDimensionOutputBase n : Int) + 8*n - 6144) ∧
      s5.getReg .x9 = BitVec.ofInt 64 ((riscvDimensionOutputBase n : Int) + 8*n - 2048) ∧ s5.getReg .x15 = word 4096 ∧ s5.mem = s2.mem := by
  obtain ⟨s3, step2, pc3, written3, keep3, mem3⟩ := preserve_add s2 p2
  obtain ⟨s4, step3, pc4, written4, keep4, mem4⟩ := preserve_lui s3 pc3
  obtain ⟨s5, step4, pc5, written5, keep5, mem5⟩ := preserve_sub s4 pc4
  have keep (r : Reg) (h9 : Reg.x9 ≠ r) (h8 : Reg.x8 ≠ r) (h15 : Reg.x15 ≠ r) := (keep5 r h8).trans ((keep4 r h15).trans (keep3 r h9))
  have nine := (keep4 .x9 (by decide)).trans (written3.trans (page_address _ _ outputEnd))
  exact ⟨s5, (step2.thenDo step3).thenDo step4, pc5, keep _ (by decide) (by decide) (by decide),
    keep _ (by decide) (by decide) (by decide), keep _ (by decide) (by decide) (by decide),
    written5.trans (second_page_address _ _ _ nine written4), (keep5 .x9 (by decide)).trans nine, (keep5 .x15 (by decide)).trans written4, mem5.trans (mem4.trans mem3)⟩

private theorem setup_bases {n : Nat} (s : State) (pc : s.pc = 0x1000)
    (dst : s.getReg .x11 = word (riscvDimensionOutputBase n)) (count : s.getReg .x12 = word n) :
    ∃ s5, Runs image s s5 5 5 ∧ s5.pc = 0x1014 ∧ s5.getReg .x12 = word n ∧
      s5.getReg .x6 = word (8*n) ∧ s5.getReg .x10 = s.getReg .x10 ∧
      s5.getReg .x8 = BitVec.ofInt 64 ((riscvDimensionOutputBase n : Int) + 8*n - 6144) ∧
      s5.getReg .x9 = BitVec.ofInt 64 ((riscvDimensionOutputBase n : Int) + 8*n - 2048) ∧ s5.getReg .x15 = word 4096 ∧ s5.mem = s.mem := by
  obtain ⟨s2, start, pc2, count2, stride2, input2, finish, mem2⟩ := setup_end s pc dst count
  obtain ⟨s5, offsets, pc5, count5, stride5, input5, left, right, page, mem5⟩ := setup_offsets s2 pc2 finish
  exact ⟨s5, start.thenDo offsets, pc5, count5.trans count2, stride5.trans stride2,
    input5.trans input2, left, right, page, mem5.trans mem2⟩

private theorem setup_jump {n : Nat} (s5 : State) (hn : SupportedDimension n) (p5 : s5.pc = 0x1014)
    (count : s5.getReg .x12 = word n) (stride : s5.getReg .x6 = word (8*n)) (page : s5.getReg .x15 = word 4096) :
    ∃ s10, Runs image s5 s10 (if n = 1024 then 2 else 6) (if n = 1024 then 2 else 6) ∧ s10.pc = word (4096 + 4 * (11 + 3 * (1024 - n))) ∧
      s10.getReg .x6 = s5.getReg .x6 ∧ s10.getReg .x10 = s5.getReg .x10 ∧
      s10.getReg .x8 = s5.getReg .x8 ∧ s10.getReg .x9 = s5.getReg .x9 ∧ s10.mem = s5.mem := by
  let s6 := execInstrBr s5 (.SLLI .x7 .x12 2)
  have r5 : Runs image s5 s6 1 1 := Runs.ordinary
    (fetch_header (s := s5) 5 (.base (.SLLI .x7 .x12 2)) (by decide) p5 rfl) rfl
  have p6 : s6.pc = 0x1018 := by change s5.pc + 4 = _; rw [p5]; rfl
  have four : s6.getReg .x7 = word (4*n) := by
    change s5.getReg .x12 <<< 2 = _; rw [count, scaled]; rfl
  let branch := execInstrBr s6 (.BEQ .x7 .x15 20)
  have test : Runs image s6 branch 1 1 := Runs.ordinary
    (fetch_header (s := s6) 6 (.base (.BEQ .x7 .x15 20)) (by decide) p6 rfl) rfl
  have keep (reg : Reg) : branch.getReg reg = s6.getReg reg := by
    dsimp only [branch, execInstrBr]; split <;> exact MachineState.getReg_setPC
  have keepMem : branch.mem = s6.mem := by dsimp only [branch, execInstrBr]; split <;> rfl
  have page6 : s6.getReg .x15 = word 4096 := page
  by_cases endpoint : n = 1024
  · subst n
    rw [if_pos rfl]
    have hitPC : branch.pc = 0x102c := by simp [branch, execInstrBr, four, page6, p6, MachineState.setPC, signExtend13, word]
    exact ⟨branch, r5.thenDo test, hitPC, keep .x6, keep .x10, keep .x8, keep .x9, keepMem⟩
  · rw [if_neg endpoint]
    have distinct : word (4*n) ≠ word 4096 := by
      have nbound := hn.2
      intro same
      have eq := congrArg BitVec.toNat same
      simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 4*n < 2^64),Nat.mod_eq_of_lt (by decide : 4096 < 2^64)] at eq
      omega
    have slowPC : branch.pc = 0x101c := by simp [branch, execInstrBr, four, page6, distinct, p6, MachineState.setPC]
    let s7 := execInstrBr branch (.ADD .x7 .x7 .x6)
    have r6 : Runs image branch s7 1 1 := Runs.ordinary
      (fetch_header (s := branch) 7 (.base (.ADD .x7 .x7 .x6)) (by decide) slowPC rfl) rfl
    have p7 : s7.pc = 0x1020 := by change branch.pc + 4 = _; rw [slowPC]; rfl
    let s8 := execInstrBr s7 (.LUI .x5 4)
    have r7 : Runs image s7 s8 1 1 := Runs.ordinary
      (fetch_header (s := s7) 8 (.base (.LUI .x5 4)) (by decide) p7 rfl) rfl
    have p8 : s8.pc = 0x1024 := by change s7.pc + 4 = _; rw [p7]; rfl
    let s9 := execInstrBr s8 (.SUB .x5 .x5 .x7)
    have r8 : Runs image s8 s9 1 1 := Runs.ordinary
      (fetch_header (s := s8) 9 (.base (.SUB .x5 .x5 .x7)) (by decide) p8 rfl) rfl
    have p9 : s9.pc = 0x1028 := by change s8.pc + 4 = _; rw [p8]; rfl
    let s10 := execInstrBr s9 (.JALR .x0 .x5 44)
    have r9 : Runs image s9 s10 1 1 := Runs.ordinary
      (fetch_header (s := s9) 10 (.base (.JALR .x0 .x5 44)) (by decide) p9 rfl) rfl
    have twelve : s7.getReg .x7 = word (12*n) := by
      change branch.getReg .x7 + branch.getReg .x6 = _
      rw [keep, keep, four, show s6.getReg .x6 = word (8*n) from stride, ← BitVec.ofNat_add]; apply congrArg word; omega
    have constant : s8.getReg .x5 = word 16384 := rfl
    have jump : s9.getReg .x5 + 44 = word (4096 + 4*(11 + 3*(1024-n))) := by
      have left : s9.getReg .x5 = word 16384 - s7.getReg .x7 := by
        change s8.getReg .x5 - s7.getReg .x7 = _
        rw [constant]
      rw [left]
      change word 16384 - s7.getReg .x7 + word 44 = _
      have nmax : n ≤ 1024 := hn.2
      rw [twelve, BitVec.ofNat_sub_ofNat_of_le 16384 (12*n) (by omega) (by omega), ← BitVec.ofNat_add]
      apply congrArg word; omega
    refine ⟨s10, r5.thenDo test |>.thenDo r6 |>.thenDo r7 |>.thenDo r8 |>.thenDo r9, ?_, keep .x6, keep .x10, keep .x8, keep .x9, keepMem⟩
    change (s9.getReg .x5 + 44) &&& ~~~1#64 = _
    rw [jump, aligned]


/-- The maximum dimension branches directly to the first table slot. -/
def setupCost (n : Nat) := 5 + (if n = 1024 then 2 else 6)

/-- Set the two output bases and jump to the first row of the required suffix. -/
theorem «initialize» {n : Nat} (s : State) (hn : SupportedDimension n) (pc : s.pc = 0x1000)
    (src : s.getReg .x10 = word riscvInputBase)
    (dst : s.getReg .x11 = word (riscvDimensionOutputBase n))
    (count : s.getReg .x12 = word n) :
    ∃ next, Runs image s next (setupCost n) (setupCost n) ∧ next.pc = word (4096 + 4 * (11 + 3 * (1024 - n))) ∧
      next.getReg .x6 = word (8*n) ∧ next.getReg .x10 = word riscvInputBase ∧
      next.getReg .x8 = BitVec.ofInt 64 ((riscvDimensionOutputBase n : Int) + 8*n - 6144) ∧
      next.getReg .x9 = BitVec.ofInt 64 ((riscvDimensionOutputBase n : Int) + 8*n - 2048) ∧ next.mem = s.mem := by
  obtain ⟨mid, start, middlePC, dimension, stride, input, left, right, page, mem⟩ := setup_bases s pc dst count
  obtain ⟨next, jump, endPC, stride', input', left', right', mem'⟩ := setup_jump mid hn middlePC dimension stride page
  exact ⟨next, start.thenDo jump, endPC, stride'.trans stride, input'.trans (input.trans src),
    left'.trans left, right'.trans right, mem'.trans mem⟩

end HermiteSVP.FirstColumnCopy
