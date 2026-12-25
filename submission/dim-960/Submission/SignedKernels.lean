import Submission.MemoryAdd
import Submission.MemorySubtract
import Submission.SignedSeal
import Submission.SignedAdd

/-! A shared refinement interface instantiated by the proved4/8-word machine
kernels. All interface obligations below are supplied by their actual RV blocks. -/
namespace HermiteSVP.Lll.SignedKernels
open RiscvZkvm.Rv64 Riscv WordArithmetic LimbArithmetic LimbMemory SignedMemory SignedSeal

def pointers (s t : State) : Prop :=
  t.getReg .x18=s.getReg .x18 ∧ t.getReg .x19=s.getReg .x19 ∧ t.getReg .x20=s.getReg .x20

structure Kernel (n : Nat) where
  add : State → State
  sub : State → State
  addPointers : ∀ s, pointers s (add s)
  subPointers : ∀ s, pointers s (sub s)
  addMemory : ∀ s, (add s).mem=
    (s.writeWords (s.getReg .x20)
      (addWords (s.readWords (s.getReg .x18) n) (s.readWords (s.getReg .x19) n) (s.getReg .x12)).1).mem
  subMemory : ∀ s, (sub s).mem=
    (s.writeWords (s.getReg .x20)
      (subWords (s.readWords (s.getReg .x18) n) (s.readWords (s.getReg .x19) n) (s.getReg .x12)).1).mem
  subBorrow : ∀ s, (sub s).getReg .x12=
    (subWords (s.readWords (s.getReg .x18) n) (s.readWords (s.getReg .x19) n) (s.getReg .x12)).2

def kernel4 : Kernel 4 where
  add := runBlock MemoryAdd.add4Block
  sub := runBlock MemorySubtract.sub4Block
  addPointers s := ⟨(MemoryAdd.add4_pointers s).2.1,
    (MemoryAdd.add4_pointers s).2.2.1,(MemoryAdd.add4_pointers s).2.2.2.1⟩
  subPointers s := ⟨(MemorySubtract.sub4_pointers s).1,
    (MemorySubtract.sub4_pointers s).2.1,(MemorySubtract.sub4_pointers s).2.2.1⟩
  addMemory := MemoryAdd.add4_memory
  subMemory := MemorySubtract.sub4_memory
  subBorrow := MemorySubtract.sub4_borrow

def kernel8 : Kernel 8 where
  add := runBlock MemoryAdd.add8Block
  sub := runBlock MemorySubtract.sub8Block
  addPointers s := ⟨(MemoryAdd.add8_pointers s).2.1,
    (MemoryAdd.add8_pointers s).2.2.1,(MemoryAdd.add8_pointers s).2.2.2.1⟩
  subPointers s := ⟨(MemorySubtract.sub8_pointers s).1,
    (MemorySubtract.sub8_pointers s).2.1,(MemorySubtract.sub8_pointers s).2.2.1⟩
  addMemory := MemoryAdd.add8_memory
  subMemory := MemorySubtract.sub8_memory
  subBorrow := MemorySubtract.sub8_borrow

def zeroCarry (s : State) : State := execInstrBr s (.ADDI .x12 .x0 0)
def addZero {n : Nat} (k : Kernel n) (s : State) : State := k.add (zeroCarry s)
def subZero {n : Nat} (k : Kernel n) (s : State) : State := k.sub (zeroCarry s)

theorem addZero_pointers {n : Nat} (k : Kernel n) (s : State) : pointers s (addZero k s) :=
  k.addPointers (zeroCarry s)

theorem subZero_pointers {n : Nat} (k : Kernel n) (s : State) : pointers s (subZero k s) :=
  k.subPointers (zeroCarry s)

theorem zeroCarry_reads (s : State) (base : Word) (n : Nat) :
    (zeroCarry s).readWords base n=s.readWords base n :=
  readWords_of_mem_eq (zeroCarry s) s rfl base n

theorem addZero_memory {n : Nat} (k : Kernel n) (s : State) :
    (addZero k s).mem=(s.writeWords (s.getReg .x20)
      (addWords (s.readWords (s.getReg .x18) n) (s.readWords (s.getReg .x19) n) 0).1).mem := by
  have h := k.addMemory (zeroCarry s)
  change (addZero k s).mem=((zeroCarry s).writeWords (s.getReg .x20)
    (addWords ((zeroCarry s).readWords (s.getReg .x18) n)
      ((zeroCarry s).readWords (s.getReg .x19) n) 0).1).mem at h
  rw [zeroCarry_reads, zeroCarry_reads] at h
  exact h.trans (writeWords_mem_congr (zeroCarry s) s rfl _ _)

theorem subZero_memory {n : Nat} (k : Kernel n) (s : State) :
    (subZero k s).mem=(s.writeWords (s.getReg .x20)
      (subWords (s.readWords (s.getReg .x18) n) (s.readWords (s.getReg .x19) n) 0).1).mem := by
  have h := k.subMemory (zeroCarry s)
  change (subZero k s).mem=((zeroCarry s).writeWords (s.getReg .x20)
    (subWords ((zeroCarry s).readWords (s.getReg .x18) n)
      ((zeroCarry s).readWords (s.getReg .x19) n) 0).1).mem at h
  rw [zeroCarry_reads, zeroCarry_reads] at h
  exact h.trans (writeWords_mem_congr (zeroCarry s) s rfl _ _)

theorem subZero_borrow {n : Nat} (k : Kernel n) (s : State) :
    (subZero k s).getReg .x12=
      (subWords (s.readWords (s.getReg .x18) n) (s.readWords (s.getReg .x19) n) 0).2 := by
  have h := k.subBorrow (zeroCarry s)
  change (subZero k s).getReg .x12=
    (subWords ((zeroCarry s).readWords (s.getReg .x18) n)
      ((zeroCarry s).readWords (s.getReg .x19) n) 0).2 at h
  rw [zeroCarry_reads, zeroCarry_reads] at h
  exact h

def swapBlock : List Instr := [.ADDI .x10 .x18 0,.ADDI .x18 .x19 0,.ADDI .x19 .x10 0]
def swapInputs (s : State) : State := runBlock swapBlock s
def reverseSub {n : Nat} (k : Kernel n) (s : State) : State := swapInputs (subZero k (swapInputs s))

theorem swap_registers (s : State) :
    (swapInputs s).getReg .x18=s.getReg .x19 ∧
    (swapInputs s).getReg .x19=s.getReg .x18 ∧
    (swapInputs s).getReg .x20=s.getReg .x20 := by
  simp [swapInputs, runBlock, swapBlock, execInstrBr, MachineState.getReg,
    MachineState.setReg, MachineState.setPC, signExtend12]

theorem reverseSub_pointers {n : Nat} (k : Kernel n) (s : State) : pointers s (reverseSub k s) := by
  have h := subZero_pointers k (swapInputs s)
  have hr := swap_registers (subZero k (swapInputs s))
  have hi := swap_registers s
  exact ⟨hr.1.trans (h.2.1.trans hi.2.1),hr.2.1.trans (h.1.trans hi.1),
    hr.2.2.trans (h.2.2.trans hi.2.2)⟩

theorem reverseSub_memory {n : Nat} (k : Kernel n) (s : State) :
    (reverseSub k s).mem=(s.writeWords (s.getReg .x20)
      (subWords (s.readWords (s.getReg .x19) n) (s.readWords (s.getReg .x18) n) 0).1).mem := by
  have h := subZero_memory k (swapInputs s)
  rw [(swap_registers s).1, (swap_registers s).2.1, (swap_registers s).2.2] at h
  change (reverseSub k s).mem=((swapInputs s).writeWords (s.getReg .x20)
    (subWords ((swapInputs s).readWords (s.getReg .x19) n)
      ((swapInputs s).readWords (s.getReg .x18) n) 0).1).mem at h
  rw [readWords_of_mem_eq (swapInputs s) s rfl, readWords_of_mem_eq (swapInputs s) s rfl] at h
  exact h.trans (writeWords_mem_congr (swapInputs s) s rfl _ _)

end HermiteSVP.Lll.SignedKernels

#print axioms HermiteSVP.Lll.SignedKernels.reverseSub_memory
