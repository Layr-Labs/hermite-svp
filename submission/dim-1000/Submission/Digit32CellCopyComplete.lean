import Submission.Digit32CellCopyEntry

namespace HermiteSVP.Lll.Digit32CellCopy
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution LimbMemory SignedMemory
open Digit32SignedAdd (Cps pcAt)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def finish (s : State) : State := execInstrBr s (.ADDI .x20 .x19 0)
def run (count : Nat) (s : State) : State := finish (loopState count (entry s))

theorem finish_memory (s : State) : (finish s).mem=s.mem := rfl
theorem finish_register (s : State) (r : Reg) (apart : r≠.x20) : (finish s).getReg r=s.getReg r := by cases r <;> simp at apart <;> rfl
theorem finish_pointer (s : State) : (finish s).getReg .x20=s.getReg .x19 := by
  simp [finish,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,signExtend12]

theorem run_register (count : Nat) (s : State) (r : Reg) (apart : r∉[.x2,.x3,.x18,.x19,.x20,.x21]) :
    (run count s).getReg r=s.getReg r := by
  have f : r≠.x20 := by intro eq;subst r;simp at apart
  have l : r∉[.x2,.x18,.x20,.x21] := by simp only [List.mem_cons,List.mem_singleton,not_or] at *;tauto
  have e : r∉[.x3,.x19,.x21] := by simp only [List.mem_cons,List.mem_singleton,not_or] at *;tauto
  exact (finish_register _ r f).trans ((repeat_register count (entry s) r l).trans (entry_register s r e))

theorem run_pointer (count : Nat) (s : State) : (run count s).getReg .x20=s.getReg .x20 :=
  (finish_pointer _).trans ((repeat_register count (entry s) .x19 (by decide)).trans (entry_fields s).2.2.1)

theorem entry_alias (count : Nat) (s : State) (separation : CellAlias (s.getReg .x20) (s.getReg .x18) count) :
    Alias ((entry s).getReg .x20) ((entry s).getReg .x18) count := by
  rw [(entry_fields s).1,(entry_fields s).2.1]
  exact separation.digits _ _ count

theorem run_effect (count : Nat) (s : State) (separation : CellAlias (s.getReg .x20) (s.getReg .x18) count) :
    (run count s).mem=((entry s).writeWords (s.getReg .x20) (s.readWords (s.getReg .x18) count)).mem := by
  have h := repeat_effect count (entry s) (entry_alias count s separation)
  rw [(entry_fields s).1,(entry_fields s).2.1,entry_source_words count s separation] at h
  exact (finish_memory _).trans h

theorem run_words (count : Nat) (s : State) (separation : CellAlias (s.getReg .x20) (s.getReg .x18) count)
    (space : (s.getReg .x20).toNat+8*count≤2^64) :
    (run count s).readWords (s.getReg .x20) count=s.readWords (s.getReg .x18) count := by
  have h := readWords_of_write_effect (entry s) (run count s) (s.getReg .x20) _
    (run_effect count s separation) (by simpa only [readWords_length] using space)
  simpa only [readWords_length] using h

theorem run_headers (count : Nat) (s : State) (separation : CellAlias (s.getReg .x20) (s.getReg .x18) count)
    (room : 16≤(s.getReg .x20).toNat) (space : (s.getReg .x20).toNat+8*count≤2^64) :
    (run count s).getMem (s.getReg .x20-16)=s.getMem (s.getReg .x18-16) ∧
    (run count s).getMem (s.getReg .x20-8)=s.getMem (s.getReg .x18-8) := by
  have lengthFrame := repeat_frame count (entry s) (entry_alias count s separation) (s.getReg .x20-16) (by
    intro i hi
    rw [(entry_fields s).2.1]
    exact (Digit32TrimBinding.header_apart (s.getReg .x20) count i hi room space).1.symm)
  have signFrame := repeat_frame count (entry s) (entry_alias count s separation) (s.getReg .x20-8) (by
    intro i hi
    rw [(entry_fields s).2.1]
    exact (Digit32TrimBinding.header_apart (s.getReg .x20) count i hi room space).2.symm)
  exact ⟨(congrFun (finish_memory _) _).trans (lengthFrame.trans (entry_headers s).1),
    (congrFun (finish_memory _) _).trans (signFrame.trans (entry_headers s).2)⟩

theorem run_self_memory (count : Nat) (s : State) (same : s.getReg .x20=s.getReg .x18) : (run count s).mem=s.mem := by
  exact (finish_memory _).trans ((repeat_same_memory count (entry s)
    (by rw [(entry_fields s).2.1,(entry_fields s).1,same])).trans (entry_self_memory s same))

theorem run_frame (count : Nat) (s : State) (separation : CellAlias (s.getReg .x20) (s.getReg .x18) count) (address : Word)
    (outside : ∀i<count,address≠s.getReg .x20+BitVec.ofNat 64 (8*i))
    (apartLength : address≠s.getReg .x20-16) (apartSign : address≠s.getReg .x20-8) :
    (run count s).getMem address=s.getMem address := by
  have loop := repeat_frame count (entry s) (entry_alias count s separation) address (by rw [(entry_fields s).2.1];exact outside)
  exact (congrFun (finish_memory _) address).trans (loop.trans (entry_frame s address apartLength apartSign))

theorem run_used (count : Nat) (s : State) (separation : CellAlias (s.getReg .x20) (s.getReg .x18) count)
    (room : 16≤(s.getReg .x20).toNat) (space : (s.getReg .x20).toNat+8*count≤2^64) :
    Digit32Cell.usedLength (run count s) (s.getReg .x20)=Digit32Cell.usedLength s (s.getReg .x18) :=
  congrArg BitVec.toNat (run_headers count s separation room space).1

theorem run_sign (count : Nat) (s : State) (separation : CellAlias (s.getReg .x20) (s.getReg .x18) count)
    (room : 16≤(s.getReg .x20).toNat) (space : (s.getReg .x20).toNat+8*count≤2^64) :
    Digit32Cell.sign (run count s) (s.getReg .x20)=Digit32Cell.sign s (s.getReg .x18) :=
  congrArg (fun w : Word => w != 0) (run_headers count s separation room space).2

theorem run_cell_words (count : Nat) (s : State) (countEq : Digit32Cell.usedLength s (s.getReg .x18)=count)
    (separation : CellAlias (s.getReg .x20) (s.getReg .x18) count)
    (room : 16≤(s.getReg .x20).toNat) (space : (s.getReg .x20).toNat+8*count≤2^64) :
    Digit32Cell.words (run count s) (s.getReg .x20)=Digit32Cell.words s (s.getReg .x18) := by
  rw [Digit32Cell.words,run_used count s separation room space,Digit32Cell.words,countEq,run_words count s separation space]

theorem run_value (count : Nat) (s : State) (countEq : Digit32Cell.usedLength s (s.getReg .x18)=count)
    (separation : CellAlias (s.getReg .x20) (s.getReg .x18) count)
    (room : 16≤(s.getReg .x20).toNat) (space : (s.getReg .x20).toNat+8*count≤2^64) :
    Digit32Cell.value (run count s) (s.getReg .x20)=Digit32Cell.value s (s.getReg .x18) := by
  rw [Digit32Cell.value,run_sign count s separation room space,run_cell_words count s countEq separation room space]
  rfl

theorem run_valid (count sourceCapacity capacity : Nat) (s : State)
    (source : Digit32Cell.Valid s (s.getReg .x18) sourceCapacity)
    (countEq : Digit32Cell.usedLength s (s.getReg .x18)=count) (fits : count≤capacity)
    (separation : CellAlias (s.getReg .x20) (s.getReg .x18) count)
    (room : 16≤(s.getReg .x20).toNat) (space : (s.getReg .x20).toNat+8*count≤2^64) :
    Digit32Cell.Valid (run count s) (s.getReg .x20) capacity := by
  constructor
  · rw [run_used count s separation room space];exact source.positive
  · rw [run_used count s separation room space,countEq];exact fits
  · rw [run_cell_words count s countEq separation room space];exact source.digits
  · rw [run_cell_words count s countEq separation room space];exact source.canonical
  · rw [(run_headers count s separation room space).2];exact source.signBit

theorem finish_cps (whole : Image) (regions : Option MemoryRegions) (start : Nat) (bounded : start+12<2^40)
    (placed : Placed whole start) (s : State) (pc : s.pc=pcAt start 11) : Cps whole regions s (finish s) 1 := by
  intro fuel
  have h := ordinary_step whole s fuel regions (.ADDI .x20 .x19 0)
    (fetch_of_code whole s (start+11) _ (by omega) pc (by rw [placed 11 (by decide)];rfl))
    (by cases regions <;> rfl) rfl
  simpa only [Nat.add_comm,finish,show instructionCycles (.base (.ADDI .x20 .x19 0))=1 from rfl] using h

theorem run_cps (whole : Image) (regions : Option MemoryRegions) (start : Nat) (bounded : start+12<2^40)
    (placed : Placed whole start) (count : Nat) (positive : 0<count) (countBound : count<2^64) (s : State)
    (countEq : Digit32Cell.usedLength s (s.getReg .x18)=count) (pc : s.pc=pcAt start 0)
    (headAccess : HeaderAccess whole regions (s.getReg .x18) (s.getReg .x20))
    (access : Access whole regions (s.getReg .x18) (s.getReg .x20) count) :
    Cps whole regions s (run count s) (6*count+6) ∧ (run count s).pc=pcAt start 12 := by
  have counter : (entry s).getReg .x21=BitVec.ofNat 64 count := by
    rw [(entry_fields s).2.2.2,← countEq]
    simp only [Digit32Cell.usedLength,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have startPC : (entry s).pc=loopPC start count := by
    rw [loopPC,ite_eq_right (by omega)]
    exact entry_pc s start pc
  have mid := loop_cps whole regions start bounded placed count countBound (entry s) counter startPC
    (by rw [(entry_fields s).1,(entry_fields s).2.1];exact access)
  constructor
  · have h := ((entry_cps whole regions start bounded placed s pc headAccess).trans mid.1).trans
      (finish_cps whole regions start bounded placed _ mid.2)
    simpa only [run,show 5+6*count+1=6*count+6 by omega] using h
  · change (loopState count (entry s)).pc+4=_
    rw [mid.2]
    exact Digit32SignedAdd.pcAt_add start 11 1

/-- A complete callable copy of just the used canonical cell, preserving its raw sign. -/
theorem callable (whole : Image) (regions : Option MemoryRegions) (start : Nat) (bounded : start+12<2^40)
    (placed : Placed whole start) (count sourceCapacity capacity : Nat) (s : State)
    (source : Digit32Cell.Valid s (s.getReg .x18) sourceCapacity)
    (countEq : Digit32Cell.usedLength s (s.getReg .x18)=count) (fits : count≤capacity)
    (separation : CellAlias (s.getReg .x20) (s.getReg .x18) count)
    (room : 16≤(s.getReg .x20).toNat) (space : (s.getReg .x20).toNat+8*count≤2^64)
    (pc : s.pc=pcAt start 0)
    (headAccess : HeaderAccess whole regions (s.getReg .x18) (s.getReg .x20))
    (access : Access whole regions (s.getReg .x18) (s.getReg .x20) count) :
    Cps whole regions s (run count s) (6*count+6) ∧ (run count s).pc=pcAt start 12 ∧
    Digit32Cell.value (run count s) (s.getReg .x20)=Digit32Cell.value s (s.getReg .x18) ∧
    Digit32Cell.Valid (run count s) (s.getReg .x20) capacity ∧ (run count s).getReg .x20=s.getReg .x20 ∧
    (∀r,r=.x1 ∨ r=.x29 ∨ r=.x30 → (run count s).getReg r=s.getReg r) ∧
    (∀address,(∀i<count,address≠s.getReg .x20+BitVec.ofNat 64 (8*i)) →
      address≠s.getReg .x20-16 → address≠s.getReg .x20-8 → (run count s).getMem address=s.getMem address) := by
  have positive : 0<count := by rw [← countEq];exact source.positive
  have bound : count<2^64 := by rw [← countEq];exact (s.getMem (s.getReg .x18-16)).isLt
  have execution := run_cps whole regions start bounded placed count positive bound s countEq pc headAccess access
  exact ⟨execution.1,execution.2,run_value count s countEq separation room space,
    run_valid count sourceCapacity capacity s source countEq fits separation room space,run_pointer count s,
    (fun r hr => run_register count s r (by rcases hr with rfl|rfl|rfl <;> simp)),
    run_frame count s separation⟩

end HermiteSVP.Lll.Digit32CellCopy
