import Submission.Input
import Submission.Image
import Submission.Lattice

set_option maxRecDepth 100000

namespace HermiteSVP.GaussMachine
open Riscv RiscvZkvm.Rv64 RiscvCandidate Starter

private theorem checked_load (s : State) (rd rs : Reg) (offset : BitVec 12)
    (valid : accessValid (s.getReg rs + signExtend12 offset) 8 = true) :
    ordinaryStep s (.base (.LD rd rs offset)) = some (execInstrBr s (.LD rd rs offset)) := by
  change (if accessValid (s.getReg rs + signExtend12 offset) 8 then some _ else none) = _
  rw [valid]
  rfl

private theorem checked_store (s : State) (rs rt : Reg) (offset : BitVec 12)
    (valid : accessValid (s.getReg rs + signExtend12 offset) 8 = true) :
    ordinaryStep s (.base (.SD rs rt offset)) = some (execInstrBr s (.SD rs rt offset)) := by
  change (if accessValid (s.getReg rs + signExtend12 offset) 8 then some _ else none) = _
  rw [valid]
  rfl

def twoInitial (basis : Basis 2) : State := riscvDimensionInitial 2 image basis 3968 537284965911771 500000000000000
def twoRegions : MemoryRegions := dimensionRegions 2 2 image 3968 537284965911771 500000000000000
def oneInitial (basis : Basis 1) : State := riscvDimensionInitial 1 image basis 3968 537284965911771 500000000000000
def oneRegions : MemoryRegions := dimensionRegions 1 1 image 3968 537284965911771 500000000000000

private theorem two_last (basis : Basis 2) :
    (twoInitial basis).getMem (0x200020 : Word) = BitVec.ofInt 64 (basis 1 1) := by
  have limb := dimensionInitial_limb (p := 2) (k := 2) (by decide) (by decide)
    image basis 3968 537284965911771 500000000000000 (1 : Fin 2) (1 : Fin 2) 0 (by decide)
  exact limb

private theorem one_first (basis : Basis 1) :
    (oneInitial basis).getMem (0x200008 : Word) = BitVec.ofInt 64 (basis 0 0) := by
  have limb := dimensionInitial_limb (p := 1) (k := 1) (by decide) (by decide)
    image basis 3968 537284965911771 500000000000000 (0 : Fin 1) (0 : Fin 1) 0 (by decide)
  exact limb

theorem entry_two (basis : Basis 2) :
    ∃ loaded, GuardedRuns twoRegions image (twoInitial basis) loaded 6 6 ∧
      loaded.pc = 0x1018 ∧
      loaded.getReg .x8 = BitVec.ofInt 64 (basis 0 0) ∧
      loaded.getReg .x9 = BitVec.ofInt 64 (basis 1 0) ∧
      loaded.getReg .x18 = BitVec.ofInt 64 (basis 0 1) ∧
      loaded.getReg .x19 = BitVec.ofInt 64 (basis 1 1) ∧
      loaded.getMem = (twoInitial basis).getMem ∧ loaded.getReg .x11 = 0x200028 := by
  generalize initialEq : twoInitial basis = start
  have startPC : start.pc = 0x1000 := by rw [← initialEq]; rfl
  have src : start.getReg .x10 = 0x200000 := by rw [← initialEq]; rfl
  have dst : start.getReg .x11 = 0x200028 := by rw [← initialEq]; rfl
  have count : start.getReg .x12 = 2 := by rw [← initialEq]; rfl
  have m00 : start.getMem 0x200008 = BitVec.ofInt 64 (basis 0 0) := by
    rw [← initialEq]
    exact dimensionInitial_limb (p := 2) (k := 2) (by decide) (by decide)
      image basis 3968 537284965911771 500000000000000 (0 : Fin 2) (0 : Fin 2) 0 (by decide)
  have m10 : start.getMem 0x200018 = BitVec.ofInt 64 (basis 1 0) := by
    rw [← initialEq]
    exact dimensionInitial_limb (p := 2) (k := 2) (by decide) (by decide)
      image basis 3968 537284965911771 500000000000000 (1 : Fin 2) (0 : Fin 2) 0 (by decide)
  have m01 : start.getMem 0x200010 = BitVec.ofInt 64 (basis 0 1) := by
    rw [← initialEq]
    exact dimensionInitial_limb (p := 2) (k := 2) (by decide) (by decide)
      image basis 3968 537284965911771 500000000000000 (0 : Fin 2) (1 : Fin 2) 0 (by decide)
  have m11 : start.getMem 0x200020 = BitVec.ofInt 64 (basis 1 1) := by
    rw [← initialEq]
    exact two_last basis
  let s1 := execInstrBr start (.LD .x8 .x10 8)
  let s2 := execInstrBr s1 (.ADDI .x31 .x0 1)
  let s3 := s2.setPC 0x100c
  let s4 := execInstrBr s3 (.LD .x9 .x10 24)
  let s5 := execInstrBr s4 (.LD .x18 .x10 16)
  let finish := execInstrBr s5 (.LD .x19 .x10 32)
  have at1 : s1.pc = 0x1004 := by change start.pc + 4 = _; rw [startPC]; rfl
  have at2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [at1]; rfl
  have first : GuardedRuns twoRegions image start s1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image start 0 (.base (.LD .x8 .x10 8)) (by decide) startPC rfl)
    · change twoRegions.permits image (start.getReg .x10 + 8).toNat 8 false = true
      rw [src]
      rfl
    · apply checked_load
      change accessValid (start.getReg .x10 + 8) 8 = true
      rw [src]
      decide
  have second : GuardedRuns twoRegions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 1 (.base (.ADDI .x31 .x0 1)) (by decide) at1 rfl) rfl rfl
  have third : GuardedRuns twoRegions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s2 2 (.base (.BEQ .x12 .x31 152)) (by decide) at2 rfl) rfl
    change some (execInstrBr s2 (.BEQ .x12 .x31 152)) = some s3
    congr 1
    have condition : (s2.getReg .x12 == s2.getReg .x31) = false := by
      change (start.getReg .x12 == (1#64)) = false
      rw [count]
      rfl
    simp only [execInstrBr, condition, ↓reduceIte]
    rw [at2]
    rfl
  have fourth : GuardedRuns twoRegions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s3 3 (.base (.LD .x9 .x10 24)) (by decide) rfl rfl)
    · change twoRegions.permits image (start.getReg .x10 + 24).toNat 8 false = true
      rw [src]
      rfl
    · apply checked_load
      change accessValid (start.getReg .x10 + 24) 8 = true
      rw [src]
      decide
  have fifth : GuardedRuns twoRegions image s4 s5 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s4 4 (.base (.LD .x18 .x10 16)) (by decide) rfl rfl)
    · change twoRegions.permits image (start.getReg .x10 + 16).toNat 8 false = true
      rw [src]
      rfl
    · apply checked_load
      change accessValid (start.getReg .x10 + 16) 8 = true
      rw [src]
      decide
  have sixth : GuardedRuns twoRegions image s5 finish 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s5 5 (.base (.LD .x19 .x10 32)) (by decide) rfl rfl)
    · change twoRegions.permits image (start.getReg .x10 + 32).toNat 8 false = true
      rw [src]
      rfl
    · apply checked_load
      change accessValid (start.getReg .x10 + 32) 8 = true
      rw [src]
      decide
  refine ⟨finish, first.thenDo second |>.thenDo third |>.thenDo fourth |>.thenDo fifth
    |>.thenDo sixth, rfl, ?_, ?_, ?_, ?_, rfl, dst⟩
  · change start.getMem (start.getReg .x10 + 8) = _
    rw [src]
    exact m00
  · change start.getMem (start.getReg .x10 + 24) = _
    rw [src]
    exact m10
  · change start.getMem (start.getReg .x10 + 16) = _
    rw [src]
    exact m01
  · change start.getMem (start.getReg .x10 + 32) = _
    rw [src]
    exact m11

theorem exit_two (s : State) (pc : s.pc = 0x109c) (output : s.getReg .x11 = 0x200028) :
    ∃ finish, GuardedRuns twoRegions image s finish 4 4 ∧
      finish.pc = 0x10ac ∧ finish.getReg .x5 = 1 ∧ finish.getReg .x10 = 0 ∧
      finish.getMem 0x200028 = s.getReg .x8 ∧ finish.getMem 0x200030 = s.getReg .x9 := by
  let s1 := execInstrBr s (.SD .x11 .x9 8)
  let s2 := execInstrBr s1 (.SD .x11 .x8 0)
  let s3 := execInstrBr s2 (.ADDI .x5 .x0 1)
  let finish := execInstrBr s3 (.ADDI .x10 .x0 0)
  have at1 : s1.pc = 0x10a0 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x10a4 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x10a8 := by change s2.pc + 4 = _; rw [at2]; rfl
  have atEnd : finish.pc = 0x10ac := by change s3.pc + 4 = _; rw [at3]; rfl
  have storeHigh : GuardedRuns twoRegions image s s1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 39 (.base (.SD .x11 .x9 8)) (by decide) pc rfl)
    · change twoRegions.permits image (s.getReg .x11 + 8).toNat 8 true = true
      rw [output]
      rfl
    · change (if accessValid (s.getReg .x11 + 8) 8 then some s1 else none) = _
      rw [output]
      rfl
  have storeLow : GuardedRuns twoRegions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s1 40 (.base (.SD .x11 .x8 0)) (by decide) at1 rfl)
    · change twoRegions.permits image (s.getReg .x11 + 0).toNat 8 true = true
      rw [output]
      rfl
    · change (if accessValid (s.getReg .x11 + 0) 8 then some s2 else none) = _
      rw [output]
      rfl
  have haltSelector : GuardedRuns twoRegions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 41 (.base (.ADDI .x5 .x0 1)) (by decide) at2 rfl) rfl rfl
  have exitCode : GuardedRuns twoRegions image s3 finish 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 42 (.base (.ADDI .x10 .x0 0)) (by decide) at3 rfl) rfl rfl
  refine ⟨finish, storeHigh.thenDo storeLow |>.thenDo haltSelector |>.thenDo exitCode,
    atEnd, rfl, rfl, ?_, ?_⟩
  · change ((s.setMem (s.getReg .x11 + 8) (s.getReg .x9)).setMem
      (s.getReg .x11 + 0) (s.getReg .x8)).getMem 0x200028 = _
    rw [output]
    simp [MachineState.getMem, MachineState.setMem]
  · change ((s.setMem (s.getReg .x11 + 8) (s.getReg .x9)).setMem
      (s.getReg .x11 + 0) (s.getReg .x8)).getMem 0x200030 = _
    rw [output]
    simp [MachineState.getMem, MachineState.setMem]

theorem one_prefix (basis : Basis 1) :
    ∃ finish, GuardedRuns oneRegions image (oneInitial basis) finish 6 6 ∧
      finish.pc = 0x10ac ∧ finish.getReg .x5 = 1 ∧ finish.getReg .x10 = 0 ∧
      finish.getMem 0x200010 = BitVec.ofInt 64 (basis 0 0) := by
  generalize initialEq : oneInitial basis = start
  have startPC : start.pc = 0x1000 := by rw [← initialEq]; rfl
  have src : start.getReg .x10 = 0x200000 := by rw [← initialEq]; rfl
  have dst : start.getReg .x11 = 0x200010 := by rw [← initialEq]; rfl
  have count : start.getReg .x12 = 1 := by rw [← initialEq]; rfl
  have inputWord : start.getMem 0x200008 = BitVec.ofInt 64 (basis 0 0) := by
    rw [← initialEq]
    exact one_first basis
  let s1 := execInstrBr start (.LD .x8 .x10 8)
  let s2 := execInstrBr s1 (.ADDI .x31 .x0 1)
  let s3 := s2.setPC 0x10a0
  let s4 := execInstrBr s3 (.SD .x11 .x8 0)
  let s5 := execInstrBr s4 (.ADDI .x5 .x0 1)
  let finish := execInstrBr s5 (.ADDI .x10 .x0 0)
  have at1 : s1.pc = 0x1004 := by change start.pc + 4 = _; rw [startPC]; rfl
  have at2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at4 : s4.pc = 0x10a4 := rfl
  have at5 : s5.pc = 0x10a8 := rfl
  have first : GuardedRuns oneRegions image start s1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image start 0 (.base (.LD .x8 .x10 8)) (by decide) startPC rfl)
    · change oneRegions.permits image (start.getReg .x10 + 8).toNat 8 false = true
      rw [src]
      rfl
    · apply checked_load
      change accessValid (start.getReg .x10 + 8) 8 = true
      rw [src]
      decide
  have second : GuardedRuns oneRegions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 1 (.base (.ADDI .x31 .x0 1)) (by decide) at1 rfl) rfl rfl
  have third : GuardedRuns oneRegions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s2 2 (.base (.BEQ .x12 .x31 152)) (by decide) at2 rfl) rfl
    change some (execInstrBr s2 (.BEQ .x12 .x31 152)) = some s3
    congr 1
    have condition : (s2.getReg .x12 == s2.getReg .x31) = true := by
      change (start.getReg .x12 == (1#64)) = true
      rw [count]
      rfl
    simp only [execInstrBr, condition, ↓reduceIte]
    rw [at2]
    rfl
  have fourth : GuardedRuns oneRegions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s3 40 (.base (.SD .x11 .x8 0)) (by decide) rfl rfl)
    · change oneRegions.permits image (start.getReg .x11 + 0).toNat 8 true = true
      rw [dst]
      rfl
    · apply checked_store
      change accessValid (start.getReg .x11 + 0) 8 = true
      rw [dst]
      decide
  have fifth : GuardedRuns oneRegions image s4 s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 41 (.base (.ADDI .x5 .x0 1)) (by decide) at4 rfl) rfl rfl
  have sixth : GuardedRuns oneRegions image s5 finish 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 42 (.base (.ADDI .x10 .x0 0)) (by decide) at5 rfl) rfl rfl
  refine ⟨finish, first.thenDo second |>.thenDo third |>.thenDo fourth |>.thenDo fifth
    |>.thenDo sixth, rfl, rfl, rfl, ?_⟩
  change (start.setMem (start.getReg .x11 + 0)
    (start.getMem (start.getReg .x10 + 8))).getMem 0x200010 = _
  rw [dst, src]
  simpa using inputWord

private theorem one_first_precision {p : Nat} (positive : 0 < p) (hp : p ≤ 2) (basis : Basis 1) :
    (riscvDimensionInitial p image basis 3968 537284965911771 500000000000000).getMem (0x200008 : Word) =
      BitVec.ofInt 64 (basis 0 0) := by
  have limb := dimensionInitial_limb (p := p) (k := 1) (by omega) (by omega)
    image basis 3968 537284965911771 500000000000000 (0 : Fin 1) (0 : Fin 1) 0 (by interval_cases p <;> decide)
  simpa only [Fin.val_zero, Nat.zero_mul, Nat.zero_add, Nat.mul_zero, Nat.add_zero, signedLimb,
    Nat.mul_one, show BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) = (0x200008 : Word) from rfl] using limb

private theorem one_path (start : State) (regions : MemoryRegions) (value : Word)
    (startPC : start.pc = 0x1000) (src : start.getReg .x10 = 0x200000)
    (dst : start.getReg .x11 = 0x200010) (count : start.getReg .x12 = 1)
    (inputWord : start.getMem 0x200008 = value)
    (permittedLoad : regions.permits image (0x200008 : Word).toNat 8 false = true)
    (permittedStore : regions.permits image (0x200010 : Word).toNat 8 true = true) :
    ∃ finish, GuardedRuns regions image start finish 6 6 ∧
      finish.pc = 0x10ac ∧ finish.getReg .x5 = 1 ∧ finish.getReg .x10 = 0 ∧
      finish.getMem 0x200010 = value := by
  let s1 := execInstrBr start (.LD .x8 .x10 8)
  let s2 := execInstrBr s1 (.ADDI .x31 .x0 1)
  let s3 := s2.setPC 0x10a0
  let s4 := execInstrBr s3 (.SD .x11 .x8 0)
  let s5 := execInstrBr s4 (.ADDI .x5 .x0 1)
  let finish := execInstrBr s5 (.ADDI .x10 .x0 0)
  have at1 : s1.pc = 0x1004 := by change start.pc + 4 = _; rw [startPC]; rfl
  have at2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at4 : s4.pc = 0x10a4 := rfl
  have at5 : s5.pc = 0x10a8 := rfl
  have first : GuardedRuns regions image start s1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image start 0 (.base (.LD .x8 .x10 8)) (by decide) startPC rfl)
    · change regions.permits image (start.getReg .x10 + 8).toNat 8 false = true
      rw [src]
      exact permittedLoad
    · apply checked_load
      change accessValid (start.getReg .x10 + 8) 8 = true
      rw [src]
      decide
  have second : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 1 (.base (.ADDI .x31 .x0 1)) (by decide) at1 rfl) rfl rfl
  have third : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s2 2 (.base (.BEQ .x12 .x31 152)) (by decide) at2 rfl) rfl
    change some (execInstrBr s2 (.BEQ .x12 .x31 152)) = some s3
    congr 1
    have condition : (s2.getReg .x12 == s2.getReg .x31) = true := by
      change (start.getReg .x12 == (1#64)) = true
      rw [count]
      rfl
    simp only [execInstrBr, condition, ↓reduceIte]
    rw [at2]
    rfl
  have fourth : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s3 40 (.base (.SD .x11 .x8 0)) (by decide) rfl rfl)
    · change regions.permits image (start.getReg .x11 + 0).toNat 8 true = true
      rw [dst]
      exact permittedStore
    · apply checked_store
      change accessValid (start.getReg .x11 + 0) 8 = true
      rw [dst]
      decide
  have fifth : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 41 (.base (.ADDI .x5 .x0 1)) (by decide) at4 rfl) rfl rfl
  have sixth : GuardedRuns regions image s5 finish 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 42 (.base (.ADDI .x10 .x0 0)) (by decide) at5 rfl) rfl rfl
  refine ⟨finish, first.thenDo second |>.thenDo third |>.thenDo fourth |>.thenDo fifth
    |>.thenDo sixth, rfl, rfl, rfl, ?_⟩
  change (start.setMem (start.getReg .x11 + 0)
    (start.getMem (start.getReg .x10 + 8))).getMem 0x200010 = _
  rw [dst, src]
  simpa using inputWord

private theorem one_prefix_precision {p : Nat} (positive : 0 < p) (hp : p ≤ 2) (basis : Basis 1) :
    ∃ finish, GuardedRuns (dimensionRegions p 1 image 3968 537284965911771 500000000000000) image
      (riscvDimensionInitial p image basis 3968 537284965911771 500000000000000) finish 6 6 ∧
      finish.pc = 0x10ac ∧ finish.getReg .x5 = 1 ∧ finish.getReg .x10 = 0 ∧
      finish.getMem 0x200010 = BitVec.ofInt 64 (basis 0 0) := by
  apply one_path
  · rfl
  · rfl
  · exact (show (riscvDimensionInitial p image basis 3968 537284965911771 500000000000000).getReg .x11 =
      BitVec.ofNat 64 (riscvDimensionOutputBase p 1) from rfl).trans
        (by interval_cases p <;> rfl)
  · rfl
  · exact one_first_precision positive hp basis
  · interval_cases p <;> rfl
  · interval_cases p <;> rfl

theorem run_one {p : Nat} (positive : 0 < p) (hp : p ≤ 2) (basis : Basis 1)
    (input : RiscvDimensionInput p basis) :
    let result := execute image (1683) (riscvDimensionInitial p image basis 3968 537284965911771 500000000000000)
      (some (dimensionRegions p 1 image 3968 537284965911771 500000000000000))
    result.exit = .success ∧ HermiteShortVector 537284965911771 500000000000000 basis
      (riscvDimensionOutput p 1 537284965911771 500000000000000 result.state) ∧ result.cycles ≤ 1683 := by
  obtain ⟨finish, headRun, pc, halt, status, memory⟩ := one_prefix_precision positive hp basis
  have complete := headRun.halt_success
    (fetch_of_code image finish 43 (.base .ECALL) (by decide) pc rfl) halt status (1683 - 7)
  rw [show 6 + (1683 - 7 + 1) = 1683 by decide] at complete
  have width : outputLimbs p 537284965911771 500000000000000 = 1 := by interval_cases p <;> rfl
  have base : riscvDimensionOutputBase p 1 = 0x200010 := by interval_cases p <;> rfl
  have bits : riscvDimensionEntryBits p = 17 := by interval_cases p <;> rfl
  have entry := input.2 0 0
  rw [bits] at entry
  have decoded : riscvDimensionOutput p 1 537284965911771 500000000000000 finish = fun i => basis i 0 := by
    funext i
    fin_cases i
    simp only [riscvDimensionOutput, width, decodeSigned, Fin.val_zero, Nat.zero_mul,
      Nat.zero_add, Nat.mul_zero, Nat.add_zero, base]
    change (finish.getMem (0x200010 : Word)).toInt = basis 0 0
    rw [memory]
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
  dsimp only
  rw [complete]
  refine ⟨rfl, ?_, by change 7 ≤ 1683; decide⟩
  change HermiteShortVector 537284965911771 500000000000000 basis (riscvDimensionOutput p 1 537284965911771 500000000000000 finish)
  rw [decoded]
  exact Gauss.one_short basis input.1

end HermiteSVP.GaussMachine
