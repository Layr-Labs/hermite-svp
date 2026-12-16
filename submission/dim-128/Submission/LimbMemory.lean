import Submission.LimbArithmetic
import RiscvCandidate.Execution

/-! Little-endian fixed-buffer memory views for the exact LLL backend.
All addresses here are byte addresses. The abstract write operation is related
to actual LD/SD instructions below; this module is not a solver certificate. -/

namespace HermiteSVP.Lll.LimbMemory

open RiscvZkvm.Rv64 Riscv RiscvCandidate

def readLimbs (s : State) (base n : Nat) : List Word :=
  (List.range n).map fun i => s.getMem (BitVec.ofNat 64 (base + 8*i))

def writeLimbs (s : State) (base : Nat) : List Word → State
  | [] => s
  | w::ws => writeLimbs (s.setMem (BitVec.ofNat 64 base) w) (base+8) ws

@[simp] theorem readLimbs_length (s : State) (base n : Nat) :
    (readLimbs s base n).length = n := by simp [readLimbs]

@[simp] theorem writeLimbs_regs (s : State) (base : Nat) (ws : List Word) (r : Reg) :
    (writeLimbs s base ws).getReg r = s.getReg r := by
  induction ws generalizing s base with
  | nil => rfl
  | cons w ws ih => rw [writeLimbs, ih]; rfl

@[simp] theorem writeLimbs_pc (s : State) (base : Nat) (ws : List Word) :
    (writeLimbs s base ws).pc = s.pc := by
  induction ws generalizing s base with
  | nil => rfl
  | cons w ws ih => simp only [writeLimbs, ih, MachineState.pc_setMem]

theorem writeLimbs_frame (s : State) (base : Nat) (ws : List Word) (address : Word)
    (apart : ∀ i < ws.length, address ≠ BitVec.ofNat 64 (base+8*i)) :
    (writeLimbs s base ws).getMem address = s.getMem address := by
  induction ws generalizing s base with
  | nil => rfl
  | cons w ws ih =>
    have first : address ≠ BitVec.ofNat 64 base := by simpa using apart 0 (by simp)
    have tail : ∀ i < ws.length, address ≠ BitVec.ofNat 64 (base+8+8*i) := by
      intro i hi
      have h := apart (i+1) (by simp; omega)
      convert h using 1 <;> congr 1 <;> omega
    rw [writeLimbs, ih _ _ tail, MachineState.getMem_setMem_ne first]

private theorem address_ne {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (hne : a ≠ b) :
    (BitVec.ofNat 64 a : Word) ≠ BitVec.ofNat 64 b := by
  intro same
  have values := congrArg BitVec.toNat same
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at values
  exact hne values

theorem writeLimbs_get (s : State) (base : Nat) (ws : List Word)
    (noWrap : base + 8*ws.length ≤ 2^64) (i : Nat) (hi : i < ws.length) :
    (writeLimbs s base ws).getMem (BitVec.ofNat 64 (base+8*i)) = ws[i] := by
  induction ws generalizing s base i with
  | nil => simp at hi
  | cons w ws ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
      rw [writeLimbs]
      have apart : ∀ j < ws.length,
          (BitVec.ofNat 64 base : Word) ≠ BitVec.ofNat 64 (base+8+8*j) := by
        intro j hj
        apply address_ne
        · simp only [List.length_cons] at noWrap; omega
        · simp only [List.length_cons] at noWrap; omega
        · omega
      rw [writeLimbs_frame _ _ _ _ apart, MachineState.getMem_setMem_eq]
    | succ i =>
      have hi' : i < ws.length := by simpa using hi
      have nowrap' : base+8+8*ws.length ≤ 2^64 := by
        simp only [List.length_cons] at noWrap; omega
      have h := ih (s.setMem (BitVec.ofNat 64 base) w) (base+8) nowrap' i hi'
      simpa only [writeLimbs, List.getElem_cons_succ,
        show base+8*(i+1)=base+8+8*i by omega] using h

theorem readLimbs_writeLimbs (s : State) (base : Nat) (ws : List Word)
    (noWrap : base+8*ws.length ≤ 2^64) :
    readLimbs (writeLimbs s base ws) base ws.length = ws := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simpa [readLimbs] using writeLimbs_get s base ws noWrap i hj

theorem readLimbs_frame (s : State) (source destination : Nat) (ws : List Word)
    (n : Nat)
    (apart : ∀ i < n, ∀ j < ws.length,
      (BitVec.ofNat 64 (source+8*i) : Word) ≠ BitVec.ofNat 64 (destination+8*j)) :
    readLimbs (writeLimbs s destination ws) source n = readLimbs s source n := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hin : i < n := by simpa using hi
    simpa [readLimbs] using writeLimbs_frame s destination ws
      (BitVec.ofNat 64 (source+8*i)) (apart i hin)

def copyWord (s : State) : State :=
  execInstrBr (execInstrBr s (.LD .x10 .x18 0)) (.SD .x20 .x10 0)

theorem copyWord_memory (s : State) :
    (copyWord s).mem = (s.setMem (s.getReg .x20) (s.getMem (s.getReg .x18))).mem := by
  simp [copyWord, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, MachineState.setMem, MachineState.getMem, signExtend12]

theorem copyWord_pc (s : State) : (copyWord s).pc = s.pc+8 := by
  simp [copyWord, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, MachineState.setMem]
  bv_omega

theorem copyWord_pointers (s : State) :
    (copyWord s).getReg .x18=s.getReg .x18 ∧
    (copyWord s).getReg .x19=s.getReg .x19 ∧
    (copyWord s).getReg .x20=s.getReg .x20 := by
  simp [copyWord, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, MachineState.setMem]

theorem copyWord_run (image : Image) (s : State) (fuel : Nat)
    (regions : Option MemoryRegions)
    (first : fetch image s = some (.base (.LD .x10 .x18 0)))
    (second : fetch image (execInstrBr s (.LD .x10 .x18 0)) =
      some (.base (.SD .x20 .x10 0)))
    (loadAllowed : instructionMemoryAllowed regions image s (.base (.LD .x10 .x18 0))=true)
    (storeAllowed : instructionMemoryAllowed regions image
      (execInstrBr s (.LD .x10 .x18 0)) (.base (.SD .x20 .x10 0))=true)
    (loadAligned : accessValid (s.getReg .x18) 8=true)
    (storeAligned : accessValid (s.getReg .x20) 8=true) :
    execute image (2+fuel) s regions =
      (execute image fuel (copyWord s) regions).charge 2 := by
  have loadStep : ordinaryStep s (.base (.LD .x10 .x18 0)) =
      some (execInstrBr s (.LD .x10 .x18 0)) := by
    simpa [ordinaryStep, memoryArgumentsValid, memAccess, signExtend12] using
      congrArg (fun b => if b then some (execInstrBr s (.LD .x10 .x18 0)) else none) loadAligned
  have storeStep : ordinaryStep (execInstrBr s (.LD .x10 .x18 0)) (.base (.SD .x20 .x10 0)) =
      some (copyWord s) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.getReg, MachineState.setReg, MachineState.setPC, signExtend12,
      copyWord]
    exact storeAligned
  rw [show 2+fuel=(fuel+1)+1 by omega, execute, first]
  simp only [loadAllowed, loadStep, instructionCycles]
  rw [execute, second]
  simp only [storeAllowed, storeStep, instructionCycles, charge_add]

end HermiteSVP.Lll.LimbMemory

#print axioms HermiteSVP.Lll.LimbMemory.readLimbs_writeLimbs
#print axioms HermiteSVP.Lll.LimbMemory.copyWord_run
