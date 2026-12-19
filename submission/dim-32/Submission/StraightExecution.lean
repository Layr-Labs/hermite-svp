import Submission.RegisterExecution

/-! Composable execution for straight-line instruction fragments, including
loads and stores. Memory safety is required at every intermediate state. -/
namespace HermiteSVP.Lll.StraightExecution
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic

def Safe (image : Image) (regions : Option MemoryRegions) : List Instr → State → Prop
  | [], _ => True
  | i::rest, s =>
      instructionMemoryAllowed regions image s (.base i)=true ∧
      ordinaryStep s (.base i)=some (execInstrBr s i) ∧
      Safe image regions rest (execInstrBr s i)

def Advances (i : Instr) : Prop := ∀ s : State, (execInstrBr s i).pc=s.pc+4

theorem ordinary_step (image : Image) (s : State) (fuel : Nat)
    (regions : Option MemoryRegions) (i : Instr)
    (found : fetch image s=some (.base i))
    (allowed : instructionMemoryAllowed regions image s (.base i)=true)
    (step : ordinaryStep s (.base i)=some (execInstrBr s i)) :
    execute image (fuel+1) s regions =
      (execute image fuel (execInstrBr s i) regions).charge (instructionCycles (.base i)) := by
  cases i <;> try { change none=some _ at step; contradiction }
  all_goals rw [execute, found]; simp only [allowed, step]

theorem block_at (block : List Instr) (advance : ∀ i∈block, Advances i)
    (image : Image) (start : Nat) (bounded : start+block.length<2^40)
    (codeAt : ∀ j (hj : j<block.length),
      (image.code[start+j]?).bind decodeInstruction=some (.base block[j]))
    (s : State) (hpc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions) (safe : Safe image regions block s) :
    execute image (block.length+fuel) s regions =
      (execute image fuel (runBlock block s) regions).charge
        ((block.map fun i => instructionCycles (.base i)).sum) := by
  induction block generalizing start s with
  | nil => simp [runBlock, charge_zero]
  | cons i rest ih =>
    have hi : Advances i := advance i (by simp)
    have hr : ∀ j∈rest, Advances j := by
      intro j hj
      exact advance j (by simp [hj])
    have found : fetch image s=some (.base i) :=
      fetch_of_code image s start _ (by simp only [List.length_cons] at bounded; omega)
        hpc (by
          have hc := codeAt 0 (by simp)
          change (image.code[start+0]?).bind decodeInstruction=some (.base i) at hc
          simpa only [Nat.add_zero] using hc)
    let next := execInstrBr s i
    have pcNext : next.pc=BitVec.ofNat 64 (4096+4*(start+1)) := by
      rw [show next.pc=s.pc+4 from hi s, hpc]
      have he : 4096+4*start+4=4096+4*(start+1) := by omega
      simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
    have tailCode : ∀ j (hj : j<rest.length),
        (image.code[(start+1)+j]?).bind decodeInstruction=some (.base rest[j]) := by
      intro j hj
      have h := codeAt (j+1) (by simp; omega)
      simpa only [List.getElem_cons_succ, Nat.add_right_comm, Nat.add_assoc] using h
    have runTail := ih hr (start+1) (by simp only [List.length_cons] at bounded; omega)
      tailCode next pcNext safe.2.2
    rw [List.length_cons, show rest.length+1+fuel=(rest.length+fuel)+1 by omega,
      ordinary_step image s _ regions i found safe.1 safe.2.1, runTail, charge_add]
    rfl

theorem block_pc (block : List Instr) (advance : ∀ i∈block, Advances i) (s : State) :
    (runBlock block s).pc=s.pc+BitVec.ofNat 64 (4*block.length) := by
  induction block generalizing s with
  | nil => simp [runBlock]
  | cons i rest ih =>
    have hi := advance i (by simp)
    have hr : ∀ j∈rest, Advances j := by
      intro j hj
      exact advance j (by simp [hj])
    change (runBlock rest (execInstrBr s i)).pc=_
    rw [ih hr, hi, List.length_cons]
    simp only [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]
    bv_omega

end HermiteSVP.Lll.StraightExecution

#print axioms HermiteSVP.Lll.StraightExecution.block_at
