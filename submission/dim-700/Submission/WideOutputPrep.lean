import Submission.WideOutputPack

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
namespace HermiteSVP.Lll.WideOutput
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic ControlLoop64 Digit32MemorySplice StraightExecution
open CellIo64 CellLayout64 CellHeap64 CellControl64

def stride (s : State) : Word := rv64_divu (s.getReg .x29 - s.getMem (s.getReg .x29+8)) (s.getReg .x30)
def firstAddr (s : State) : Word := ((s.getReg .x20 - s.getMem (s.getReg .x29+8)) >>> 3) * stride s + s.getMem (s.getReg .x29+8)

theorem prep_fields (s : State) :
    (prep s).getReg .x4=firstAddr s ∧ (prep s).getReg .x5=firstAddr s+stride s ∧
    (prep s).getReg .x6=s.getMem (s.getReg .x18-16) ∧
    (prep s).getReg .x7=s.getMem (s.getReg .x18-8) ∧
    (prep s).getReg .x8=0-s.getMem (s.getReg .x18-8) ∧
    (prep s).getReg .x9=s.getReg .x18 ∧ (prep s).getReg .x10=0 := by
  simp [prep,prepBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,
    MachineState.getMem,signExtend12,firstAddr,stride,BitVec.sub_eq_add_neg]

theorem stride_eq (s : State) (heap base n limbs : Nat)
    (global : s.getReg .x29=BitVec.ofNat 64 heap)
    (destination : s.getMem (s.getReg .x29+8)=BitVec.ofNat 64 base)
    (dimension : s.getReg .x30=BitVec.ofNat 64 n)
    (small : n≤1024) (pos : 0<n) (width : limbs≤9) (geometry : heap=base+8*(n*limbs))
    (space : heap+scratchBytes≤2^64) : stride s=BitVec.ofNat 64 (8*limbs) := by
  have ns : n<2^64 := by omega
  have count : 8*(n*limbs)<2^64 := by unfold scratchBytes at space;omega
  have nz : BitVec.ofNat 64 n≠0 := by
    intro eq
    have h := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ns] at h
    change n=0 at h
    omega
  rw [stride,destination,global,dimension,geometry,BitVec.ofNat_add,BitVec.add_comm (BitVec.ofNat 64 base),BitVec.add_sub_cancel,rv64_divu,
    ite_eq_right (show ¬(BitVec.ofNat 64 n == 0#64)=true by intro h;exact nz (beq_iff_eq.mp h))]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt count, Nat.mod_eq_of_lt ns, Nat.mod_eq_of_lt (by omega : 8*limbs<2^64),
    show 8*(n*limbs)=(8*limbs)*n by ring, Nat.mul_div_cancel _ pos]

theorem firstAddr_eq (s : State) (base limbs j : Nat)
    (destination : s.getMem (s.getReg .x29+8)=BitVec.ofNat 64 base)
    (pointer : s.getReg .x20=outputAddress base j) (small : j<1024)
    (pitch : stride s=BitVec.ofNat 64 (8*limbs)) : firstAddr s=outputAddress base (j*limbs) := by
  have shift : (BitVec.ofNat 64 (8*j) >>> 3)=BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8*j<2^64),Nat.mod_eq_of_lt (by omega : j<2^64)]
    omega
  rw [firstAddr,destination,pointer,pitch,outputAddress,BitVec.ofNat_add,BitVec.add_comm (BitVec.ofNat 64 base),BitVec.add_sub_cancel,
    shift, ←BitVec.ofNat_mul, ←BitVec.ofNat_add,outputAddress]
  congr 1
  ring

theorem prep_sign (s : State) (valid : s.getMem (s.getReg .x18-8)=0 ∨ s.getMem (s.getReg .x18-8)=1) :
    (prep s).getReg .x7=initialCarry (Digit32Cell.sign s (s.getReg .x18)) ∧
    (prep s).getReg .x8=mask (Digit32Cell.sign s (s.getReg .x18)) := by
  obtain ⟨_,_,_,sign,neg,_⟩ := prep_fields s
  rw [sign,neg,Digit32Cell.sign]
  rcases valid with h|h <;> rw [h] <;> decide

theorem output_succ (base j : Nat) : outputAddress base (j+1)=outputAddress base j+8 := by
  rw [outputAddress,outputAddress,Nat.mul_succ,← Nat.add_assoc,BitVec.ofNat_add]
  rfl

end HermiteSVP.Lll.WideOutput
