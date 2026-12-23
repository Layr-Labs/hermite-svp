import Submission.CellExpandLoop128

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellExpand128
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution ControlLoop64 CellIo64 CellControl64 CellLayout64
open CellImage64 (image)

def prepare : List Instr := [.LD .x10 .x29 8,.SLLI .x11 .x30 3,.ADD .x11 .x11 .x10]
def arrived (s : State) : State := execInstrBr s (.JAL .x0 1956)
def ready (s : State) : State := runBlock prepare (arrived s)
def checked (s : State) : State := execInstrBr (ready s) (.BEQ .x11 .x29 40)
def positioned (s : State) : State := execInstrBr (checked s) (.ADDI .x12 .x29 0)

theorem check_data (s : State) : MachineData.DataEq (checked s) (ready s) := by
  simp only [checked,execInstrBr]
  split <;> exact ⟨rfl,rfl⟩

theorem checked_memory (s : State) : (checked s).mem=s.mem := (check_data s).mem

theorem front_values (s : State) (base heap n : Nat) (global : s.getReg .x29=BitVec.ofNat 64 heap)
    (size : s.getReg .x30=BitVec.ofNat 64 n) (dest : s.getMem (slotAddress heap 1)=BitVec.ofNat 64 base) :
    (ready s).getReg .x10=compactAddr base 0 ∧ (ready s).getReg .x11=compactAddr base n ∧
    (ready s).getReg .x29=BitVec.ofNat 64 heap := by
  have load : s.getMem (s.getReg .x29+signExtend12 8)=BitVec.ofNat 64 base := by
    rw [show s.getReg .x29+signExtend12 8=slotAddress heap 1 from slot_address s heap 1 global (by decide)]
    exact dest
  refine ⟨load,?_,global⟩
  change (s.getReg .x30 <<< 3)+s.getMem (s.getReg .x29+signExtend12 8)=_
  rw [size,load,BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 n*BitVec.ofNat 64 8+BitVec.ofNat 64 base=_
  rw [←BitVec.ofNat_mul,←BitVec.ofNat_add]
  unfold compactAddr outputAddress
  congr 1
  omega

theorem front (regions : Option MemoryRegions) (s : State) (heap : Nat)
    (pc : s.pc=pcAt 3019) (global : s.getReg .x29=BitVec.ofNat 64 heap)
    (access : CellPorts64.Access image regions heap) :
    Cps image regions s (checked s) 5 5 ∧
      (checked s).pc=if (ready s).getReg .x11=(ready s).getReg .x29 then pcAt 3521 else pcAt 3512 := by
  have jump := instruction_at image regions 3019 (by decide) (.JAL .x0 1956)
    rfl rfl s pc (by cases regions <;> rfl) rfl
  have landed : (arrived s).pc=pcAt 3508 := by
    change s.pc+signExtend21 1956=_
    rw [pc];rfl
  have run : Cps image regions (arrived s) (ready s) 3 3 := by
    intro fuel
    apply block_at prepare (SignedControl.advances_of_all _ (by rfl)) image 3508 (by decide)
      (CellImage64.decoded_slice image 3508 prepare (by rfl)) (arrived s) landed fuel regions
    have load := Digit32FloorEntry.load_ok image regions (arrived s) .x10 .x29 8
      (by rw [show (arrived s).getReg .x29+signExtend12 8=slotAddress heap 1 from slot_address s heap 1 global (by decide)]
          exact control_read access 1 (by decide))
    exact ⟨load.1,load.2,FixedMemorySafety.pure_safe image regions _
      [.SLLI .x11 .x30 3,.ADD .x11 .x11 .x10] rfl⟩
  have entry : (ready s).pc=pcAt 3511 := by
    rw [ready,block_pc _ (SignedControl.advances_of_all _ (by rfl)),landed];rfl
  have test := instruction_at image regions 3511 (by decide) (.BEQ .x11 .x29 40) rfl rfl
    (ready s) entry (by cases regions <;> rfl) rfl
  refine ⟨(jump.trans run).trans test,?_⟩
  simp only [checked,execInstrBr,beq_iff_eq,MachineState.setPC,entry]
  split <;> rfl

theorem expansion (regions : Option MemoryRegions) (s : State) (base heap n limbs : Nat)
    (pc : s.pc=pcAt 3019) (global : s.getReg .x29=BitVec.ofNat 64 heap)
    (size : s.getReg .x30=BitVec.ofNat 64 n) (dest : s.getMem (slotAddress heap 1)=BitVec.ofNat 64 base)
    (access : CellPorts64.Access image regions heap) (positive : 0<n)
    (width : limbs=1 ∨ limbs=2) (address : heap=base+8*n*limbs) (room : heap+scratchBytes≤2^64)
    (ports : Ports regions base (n*limbs)) :
    ∃t steps,Cps image regions s t steps steps ∧ t.pc=pcAt 3521 ∧ steps≤8*n+6 ∧
      ∀i : Fin n,decodeSigned limbs (fun j => t.getMem (outputAddress base (i.val*limbs+j)))=
        (s.getMem (outputAddress base i.val)).toInt := by
  obtain ⟨run,after⟩ := front regions s heap pc global access
  obtain ⟨r10,r11,r29⟩ := front_values s base heap n global size dest
  rw [r11,r29] at after
  rcases width with rfl|rfl
  · have equal : compactAddr base n=BitVec.ofNat 64 heap := by rw [address,Nat.mul_one];rfl
    rw [ite_eq_left equal] at after
    refine ⟨checked s,5,run,after,by omega,?_⟩
    intro i
    simp only [decodeSigned,Nat.mul_one,Nat.add_zero,MachineState.getMem,checked_memory]
  · have space : base+8*(n*2)≤2^64 := by omega
    have diff : compactAddr base n≠BitVec.ofNat 64 heap := by
      intro eq
      have first := congrArg BitVec.toNat eq
      simp only [compactAddr,outputAddress,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : base+8*n<2^64),
        Nat.mod_eq_of_lt (by unfold scratchBytes at room;omega : heap<2^64)] at first
      omega
    rw [ite_eq_right diff] at after
    have begin := instruction_at image regions 3512 (by decide) (.ADDI .x12 .x29 0)
      rfl rfl (checked s) after (by cases regions <;> rfl) rfl
    have loopPc : (positioned s).pc=if n=0 then pcAt 3521 else pcAt 3513 := by
      rw [ite_eq_right (by omega : n≠0)]
      change (checked s).pc+4=_
      rw [after];rfl
    let words := fun i : Fin n => s.getMem (outputAddress base i.val)
    have view : View (positioned s) base n n words := by
      refine ⟨((check_data s).getReg .x10).trans r10,((check_data s).getReg .x11).trans r11,?_,?_,?_⟩
      · change (checked s).getReg .x29+0#64=_
        rw [BitVec.add_zero,(check_data s).getReg,r29,address,pairAddr,outputAddress,Nat.mul_assoc]
      · intro i _
        exact congrArg (fun f => f (outputAddress base i.val)) (checked_memory s)
      · intro i hi;omega
    obtain ⟨t,done,halt,result⟩ := backwards regions (positioned s) base n n words le_rfl space ports view loopPc
    refine ⟨t,5+1+8*n,(run.trans begin).trans done,halt,by omega,?_⟩
    intro i
    have out := result.written i (Nat.zero_le _)
    exact decode_two (words i) _ out.1 out.2

end HermiteSVP.Lll.CellExpand128
