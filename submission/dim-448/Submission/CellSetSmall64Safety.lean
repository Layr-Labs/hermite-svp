import Submission.CellSetSmall64

set_option autoImplicit false
namespace HermiteSVP.Lll.CellSetSmall64Safety
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution

def Write (whole : Image) (regions : Option MemoryRegions) (address : Word) : Prop :=
  MemoryCopy.allows regions whole address true=true ∧ accessValid address 8=true
def Access (whole : Image) (regions : Option MemoryRegions) (pointer : Word) : Prop :=
  Write whole regions (pointer-16) ∧ Write whole regions (pointer-8) ∧ Write whole regions pointer

theorem store_ok (whole : Image) (regions : Option MemoryRegions) (s : State)
    (rs rt : Reg) (offset : BitVec 12) (access : Write whole regions (s.getReg rs+signExtend12 offset)) :
    instructionMemoryAllowed regions whole s (.base (.SD rs rt offset))=true ∧
    ordinaryStep s (.base (.SD rs rt offset))=some (execInstrBr s (.SD rs rt offset)) := by
  constructor
  · cases regions <;> exact access.1
  · change (if accessValid (s.getReg rs+signExtend12 offset) 8 then some _ else none)=_
    rw [access.2]
    rfl

theorem safe (whole : Image) (regions : Option MemoryRegions) (s : State)
    (access : Access whole regions (s.getReg .x20)) : Safe whole regions CellSetSmall64.block s := by
  let s1 := execInstrBr s (.ADDI .x2 .x0 1)
  let s2 := execInstrBr s1 (.SD .x20 .x2 (-16))
  let s3 := execInstrBr s2 (.SD .x20 .x0 (-8))
  have h0 := FixedMemorySafety.pure_ok whole regions s (.ADDI .x2 .x0 1) rfl
  have p1 : s1.getReg .x20=s.getReg .x20 := rfl
  have h1 := store_ok whole regions s1 .x20 .x2 (-16)
    (by rw [p1];simpa [signExtend12,BitVec.sub_eq_add_neg] using access.1)
  have p2 : s2.getReg .x20=s.getReg .x20 := rfl
  have h2 := store_ok whole regions s2 .x20 .x0 (-8)
    (by rw [p2];simpa [signExtend12,BitVec.sub_eq_add_neg] using access.2.1)
  have p3 : s3.getReg .x20=s.getReg .x20 := rfl
  have h3 := store_ok whole regions s3 .x20 .x10 0
    (by rw [p3];simpa [signExtend12] using access.2.2)
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,True.intro⟩

end HermiteSVP.Lll.CellSetSmall64Safety
