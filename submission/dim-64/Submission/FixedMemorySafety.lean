import Submission.StraightExecution
import Submission.RegisterState
import Submission.SignedKernels

/-! Memory safety for finite straight arithmetic blocks using fixed source and
output pointers. Permission hypotheses describe only initial buffer addresses. -/
namespace HermiteSVP.Lll.FixedMemorySafety
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution SignedKernels
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

def writtenReg : Instr → Reg
  | .ADD rd .. | .SUB rd .. | .SLTU rd .. | .ADDI rd ..
  | .MUL rd .. | .MULHU rd .. | .SLLI rd .. | .SRLI rd .. | .SRL rd ..
  | .AND rd .. | .OR rd .. | .XOR rd .. | .ANDI rd .. | .ORI rd .. | .XORI rd .. | .SLTIU rd ..
  | .LD rd .. => rd
  | _ => .x0

def protect (i : Instr) : Bool :=
  writtenReg i != .x18 && writtenReg i != .x19 && writtenReg i != .x20

def offsetOK (n : Nat) (offset : BitVec 12) : Bool :=
  (List.range (n+1)).any (fun j => offset==BitVec.ofNat 12 (8*j))

def accessOK (n : Nat) : Instr → Bool
  | .LD _ rs off => (rs==.x18 || rs==.x19) && offsetOK n off
  | .SD rs _ off => rs==.x20 && offsetOK n off
  | i => pureRegister i

def good (n : Nat) (i : Instr) : Bool := protect i && accessOK n i

def Access (image : Image) (regions : Option MemoryRegions) (s : State) (n : Nat) : Prop :=
  (∀ j≤n, MemoryCopy.allows regions image (s.getReg .x18+BitVec.ofNat 64 (8*j)) false=true) ∧
  (∀ j≤n, MemoryCopy.allows regions image (s.getReg .x19+BitVec.ofNat 64 (8*j)) false=true) ∧
  (∀ j≤n, MemoryCopy.allows regions image (s.getReg .x20+BitVec.ofNat 64 (8*j)) true=true) ∧
  (∀ j≤n, accessValid (s.getReg .x18+BitVec.ofNat 64 (8*j)) 8=true) ∧
  (∀ j≤n, accessValid (s.getReg .x19+BitVec.ofNat 64 (8*j)) 8=true) ∧
  (∀ j≤n, accessValid (s.getReg .x20+BitVec.ofNat 64 (8*j)) 8=true)

theorem Access.transfer {image : Image} {regions : Option MemoryRegions} {s t : State} {n : Nat}
    (a : Access image regions s n) (p : pointers s t) : Access image regions t n := by
  simpa only [Access,p.1,p.2.1,p.2.2] using a

private theorem getReg_set_other (s : State) (rd r : Reg) (value : Word) (different : rd≠r) :
    (s.setReg rd value).getReg r=s.getReg r := MachineState.getReg_setReg_ne s rd r value different

theorem written_preserves (i : Instr) (valid : sequentialInstruction i=true) (r : Reg)
    (different : writtenReg i≠r) (nonzero : r≠.x0) (s : State) :
    (execInstrBr s i).getReg r=s.getReg r := by
  cases i <;> simp only [sequentialInstruction,pureRegister,Bool.false_or,Bool.true_or,
    Bool.false_eq_true] at valid
  all_goals simp only [writtenReg] at different
  all_goals simp only [execInstrBr,MachineState.setPC]
  all_goals first
  | exact getReg_set_other s _ r _ different
  | rfl

theorem protect_pointers (i : Instr) (valid : sequentialInstruction i=true)
    (hp : protect i=true) (s : State) : pointers s (execInstrBr s i) := by
  simp only [protect,Bool.and_eq_true,bne_iff_ne] at hp
  exact ⟨written_preserves i valid .x18 hp.1.1 (by decide) s,
    written_preserves i valid .x19 hp.1.2 (by decide) s,
    written_preserves i valid .x20 hp.2 (by decide) s⟩

theorem offset_value (n : Nat) (small : n≤8) (offset : BitVec 12)
    (ok : offsetOK n offset=true) :
    ∃ j≤n, signExtend12 offset=BitVec.ofNat 64 (8*j) := by
  simp only [offsetOK,List.any_eq_true,List.mem_range,beq_iff_eq] at ok
  obtain ⟨j,hj,eq⟩ := ok
  refine ⟨j,by omega,?_⟩
  rw [eq]
  have : j≤8 := by omega
  interval_cases j <;> rfl

theorem pure_ok (image : Image) (regions : Option MemoryRegions) (s : State)
    (i : Instr) (valid : pureRegister i=true) :
    instructionMemoryAllowed regions image s (.base i)=true ∧
    ordinaryStep s (.base i)=some (execInstrBr s i) := by
  cases i <;> simp only [pureRegister,Bool.false_eq_true] at valid
  all_goals constructor
  all_goals first | cases regions <;> rfl | rfl

theorem access_step (image : Image) (regions : Option MemoryRegions) (s : State)
    (n : Nat) (small : n≤8) (a : Access image regions s n)
    (i : Instr) (ok : accessOK n i=true) :
    sequentialInstruction i=true ∧
    instructionMemoryAllowed regions image s (.base i)=true ∧
    ordinaryStep s (.base i)=some (execInstrBr s i) := by
  cases i with
  | LD rd rs off =>
    simp only [accessOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
    obtain ⟨j,hj,he⟩ := offset_value n small off ok.2
    have permit : MemoryCopy.allows regions image (s.getReg rs+signExtend12 off) false=true := by
      rw [he]
      rcases ok.1 with hr|hr <;> subst rs
      · exact a.1 j hj
      · exact a.2.1 j hj
    have align : accessValid (s.getReg rs+signExtend12 off) 8=true := by
      rw [he]
      rcases ok.1 with hr|hr <;> subst rs
      · exact a.2.2.2.1 j hj
      · exact a.2.2.2.2.1 j hj
    refine ⟨rfl,?_,?_⟩
    · cases regions <;> exact permit
    · change (if accessValid (s.getReg rs+signExtend12 off) 8 then some _ else none)=_
      rw [align]
      rfl
  | SD rs rt off =>
    simp only [accessOK,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨j,hj,he⟩ := offset_value n small off ok.2
    have permit : MemoryCopy.allows regions image (s.getReg rs+signExtend12 off) true=true := by
      rw [he,ok.1]
      exact a.2.2.1 j hj
    have align : accessValid (s.getReg rs+signExtend12 off) 8=true := by
      rw [he,ok.1]
      exact a.2.2.2.2.2 j hj
    refine ⟨rfl,?_,?_⟩
    · cases regions <;> exact permit
    · change (if accessValid (s.getReg rs+signExtend12 off) 8 then some _ else none)=_
      rw [align]
      rfl
  | _ =>
    all_goals simp only [accessOK,pureRegister,Bool.false_eq_true] at ok
    all_goals exact ⟨rfl,pure_ok image regions s _ rfl⟩

theorem fixed_safe (image : Image) (regions : Option MemoryRegions) (s : State)
    (n : Nat) (small : n≤8) (a : Access image regions s n)
    (block : List Instr) (valid : block.all (good n)=true) : Safe image regions block s := by
  induction block generalizing s with
  | nil => trivial
  | cons i rest ih =>
    simp only [List.all_cons,Bool.and_eq_true] at valid
    have v := valid.1
    simp only [good,Bool.and_eq_true] at v
    have ok := access_step image regions s n small a i v.2
    exact ⟨ok.2.1,ok.2.2,ih _ (a.transfer (protect_pointers i ok.1 v.1 s)) valid.2⟩

theorem pure_safe (image : Image) (regions : Option MemoryRegions) (s : State)
    (block : List Instr) (valid : block.all pureRegister=true) : Safe image regions block s := by
  induction block generalizing s with
  | nil => trivial
  | cons i rest ih =>
    simp only [List.all_cons,Bool.and_eq_true] at valid
    have ok := pure_ok image regions s i valid.1
    exact ⟨ok.1,ok.2,ih _ valid.2⟩

theorem safe_append (image : Image) (regions : Option MemoryRegions) (s : State)
    (a b : List Instr) (sa : Safe image regions a s)
    (sb : Safe image regions b (runBlock a s)) : Safe image regions (a++b) s := by
  induction a generalizing s with
  | nil => exact sb
  | cons i rest ih => exact ⟨sa.1,sa.2.1,ih _ sa.2.2 sb⟩

end HermiteSVP.Lll.FixedMemorySafety
#print axioms HermiteSVP.Lll.FixedMemorySafety.fixed_safe
