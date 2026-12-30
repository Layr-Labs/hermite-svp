import Submission.WideInputExecution

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option Elab.async false
namespace HermiteSVP.Lll.WideInput
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 StraightExecution ControlLoop64
open Digit32FloorEntry (Read Write)
open Digit32MemorySplice (atOffset offset_add)
open SignedMemory LimbMemory

structure Ports (whole : Image) (regions : Option MemoryRegions) (n : Nat) (src : Nat → Word) (dest : Word) : Prop where
  read : ∀i<n,Read whole regions (src i)
  write : ∀i<2*n,Write whole regions (atOffset dest i)
  separate : ∀i<n,∀j<2*n,src i≠atOffset dest j
  distinct : ∀i<2*n,∀j<2*n,i≠j → atOffset dest i ≠ atOffset dest j
  step : ∀i<n,src i+8=src (i+1)
  endAddr : ∀i<n,src i≠src n

structure View (s : State) (start n i : Nat) (src : Nat → Word) (dest : Word)
    (neg : Bool) (c : Word) (xs : List Word) (f : Nat → Word) : Prop where
  pc : s.pc=if i=n then pcAt (start+37) else pcAt (start+18)
  fromAddr : s.getReg .x4=src i
  toAddr : s.getReg .x5=src n
  target : s.getReg .x9=atOffset dest (2*i)
  index : s.getReg .x10=BitVec.ofNat 64 (2*i+1)
  length : s.getReg .x11=used xs
  carryEq : s.getReg .x7=c
  maskEq : s.getReg .x8=mask neg
  data : s.readWords dest (2*i)=xs
  input : ∀j,i+j<n → s.getMem (src (i+j))=f j

theorem at_one (dest : Word) (i : Nat) : atOffset dest i+8=atOffset dest (i+1) :=
  offset_add dest i 1
theorem at_two (dest : Word) (i : Nat) : atOffset dest (2*i)+16=atOffset dest (2*(i+1)) := by
  rw [show 2*(i+1)=2*i+2 by omega]
  exact offset_add dest (2*i) 2

theorem step_footprint (s : State) (word c ptr : Word) (neg : Bool)
    (source : s.getMem (s.getReg .x4)=word) (maskEq : s.getReg .x8=mask neg)
    (carryEq : s.getReg .x7=c) (target : s.getReg .x9=ptr) (apart : ptr≠ptr+8) :
    (advance s).readWords ptr 2=pair (part neg word c) ∧
    ∀a, a≠ptr → a≠ptr+8 → (advance s).getMem a=s.getMem a := by
  have eq := step_mem s word neg c ptr source maskEq carryEq target
  constructor
  · simp only [MachineState.readWords,MachineState.getMem,eq,MachineState.setMem,beq_iff_eq,apart,
      ite_false,ite_true,pair]
  · intro a left right
    simp only [MachineState.getMem,eq,MachineState.setMem,beq_iff_eq,left,right,ite_false]

def Frame (s t : State) (n : Nat) (dest : Word) :=
  ∀a,(∀j<2*n,a≠atOffset dest j) → t.getMem a=s.getMem a

theorem advance_view (whole : Image) (regions : Option MemoryRegions) (start n i : Nat)
    (src : Nat → Word) (dest : Word) (neg : Bool) (c : Word) (xs : List Word) (f : Nat → Word)
    (s : State) (inside : i<n) (ports : Ports whole regions n src dest)
    (view : View s start n i src dest neg c xs f) :
    View (advance s) start n (i+1) src dest neg (next neg (f 0) c)
      (xs++pair (part neg (f 0) c)) (fun k => f (k+1)) ∧ Frame s (advance s) n dest := by
  have read : s.getMem (s.getReg .x4)=f 0 := by rw [view.fromAddr];exact view.input 0 inside
  have source := step_regs s _ _ _ read view.maskEq view.carryEq
  have apart := ports.distinct (2*i) (by omega) (2*i+1) (by omega) (by omega)
  rw [←at_one] at apart
  obtain ⟨pairRead,frame⟩ := step_footprint s _ _ _ _ read view.maskEq view.carryEq view.target apart
  rw [at_one] at frame
  have point := step_inc s
  refine ⟨⟨?_,point.1.trans ?_,?_,?_,?_,?_,source.1,?_,?_,?_⟩,?_⟩
  · have pc := view.pc
    rw [ite_eq_right (by omega : i≠n)] at pc
    rw [step_pc s start pc,view.fromAddr,view.toAddr,ports.step i inside]
    by_cases last : i+1=n
    · rw [last,ite_eq_left rfl,ite_eq_left rfl]
    · rw [ite_eq_right (ports.endAddr (i+1) (by omega)),ite_eq_right last]
  · rw [view.fromAddr,ports.step i inside]
  · exact (step_keep s .x5 (.inr (.inl rfl))).trans view.toAddr
  · rw [point.2.1,view.target,at_two]
  · rw [point.2.2,view.index,show 2*(i+1)+1=2*i+1+2 by omega,BitVec.ofNat_add (2*i+1) 2]
    rfl
  · have len := congrArg List.length view.data
    rw [readWords_length] at len
    rw [source.2,view.length,view.index,len,append_pair]
  · exact (step_keep s .x8 (.inr (.inr rfl))).trans view.maskEq
  · have kept : (advance s).readWords dest (2*i)=s.readWords dest (2*i) := by
      apply readWords_of_frame
      intro j hj
      exact frame _ (ports.distinct j (by omega) _ (by omega) (by omega))
        (ports.distinct j (by omega) _ (by omega) (by omega))
    rw [show 2*(i+1)=2*i+2 by omega,Digit32MemoryLists.readWords_append,kept,view.data]
    exact congrArg (fun tail => xs++tail) pairRead
  · intro j hj
    rw [show i+1+j=i+(j+1) by omega]
    exact (frame _ (ports.separate _ (by omega) _ (by omega)) (ports.separate _ (by omega) _ (by omega))).trans
      (view.input (j+1) (by omega))
  · intro address outside
    exact frame address (outside _ (by omega)) (outside _ (by omega))

theorem loop_at (whole : Image) (regions : Option MemoryRegions) (start n i left : Nat)
    (src : Nat → Word) (dest : Word) (neg : Bool) (c : Word) (xs : List Word) (f : Nat → Word)
    (s : State) (count : i+left=n) (ports : Ports whole regions n src dest)
    (bounded : start+38<2^40) (code : Placed whole start)
    (view : View s start n i src dest neg c xs f) :
    Cps whole regions s (loop left s) (19*left) (20*left) ∧ (loop left s).pc=pcAt (start+37) ∧
    (loop left s).readWords dest (2*n)=xs++magnitude neg left c f ∧
    (loop left s).getReg .x11=used (xs++magnitude neg left c f) ∧ Frame s (loop left s) n dest := by
  induction left generalizing s i c xs f with
  | zero =>
    have eq : i=n := count
    subst i
    rw [show loop 0 s=s from rfl,magnitude,List.append_nil]
    refine ⟨?_,by simpa using view.pc,view.data,view.length,fun _ _ => rfl⟩
    intro fuel
    rw [Nat.mul_zero,Nat.zero_add,charge_zero]
  | succ left ih =>
    have inside : i<n := by omega
    have pc := view.pc
    rw [ite_eq_right (by omega : i≠n)] at pc
    have bodyRun := step_at whole regions start bounded code s pc
      (by rw [view.fromAddr];exact ports.read i inside)
      (by rw [view.target];exact ports.write _ (by omega))
      (by rw [view.target,at_one];exact ports.write _ (by omega))
    obtain ⟨after,frame⟩ := advance_view whole regions start n i src dest neg c xs f s inside ports view
    obtain ⟨rest,halt,mem,reg,unchanged⟩ := ih (i+1) _ _ _ (advance s) (by omega) after
    rw [show loop (left+1) s=loop left (advance s) from Function.iterate_succ_apply _ _ _,
      magnitude,← List.append_assoc,show 19*(left+1)=19+19*left by omega,show 20*(left+1)=20+20*left by omega]
    exact ⟨bodyRun.trans rest,halt,mem,reg,fun a outside => (unchanged a outside).trans (frame a outside)⟩

end HermiteSVP.Lll.WideInput
