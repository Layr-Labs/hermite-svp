import Submission.Digit32AddSubControl

namespace HermiteSVP.Lll.Digit32AddSubControl
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 StraightExecution
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def loopPC (kind : Kind) (start count : Nat) : Word :=
  if count=0 then BitVec.ofNat 64 (4096+4*(start+kind.steps+5))
  else BitVec.ofNat 64 (4096+4*start)

theorem round_counter (kind : Kind) (s : State) (count : Nat)
    (counter : s.getReg .x21=BitVec.ofNat 64 (count+1)) :
    (round kind s).getReg .x21=BitVec.ofNat 64 count := by
  rw [(round_pointers kind s).2.2.2,counter,BitVec.ofNat_add]
  bv_omega

theorem branch_pc (kind : Kind) (s : State) (start count : Nat) (bound : count<2^64)
    (counter : s.getReg .x21=BitVec.ofNat 64 count)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+kind.steps+4))) :
    (execInstrBr s (.BNE .x21 .x0 kind.back)).pc=loopPC kind start count := by
  change (if s.getReg .x21 != 0 then s.setPC (s.pc+signExtend13 kind.back)
    else s.setPC (s.pc+4)).pc=_
  rw [counter]
  by_cases zero : count=0
  · subst count
    change s.pc+4=loopPC kind start 0
    rw [pc,loopPC,ite_eq_left rfl]
    have eq : 4096+4*(start+kind.steps+4)+4=4096+4*(start+kind.steps+5) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) eq
  · have nonzero : (BitVec.ofNat 64 count : Word)≠0 := by
      intro same
      have equal := congrArg BitVec.toNat same
      simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] at equal
      exact zero equal
    have unequal : ((BitVec.ofNat 64 count : Word) != 0)=true := by
      simpa only [bne_iff_ne] using nonzero
    rw [unequal]
    change s.pc+signExtend13 kind.back=loopPC kind start count
    rw [pc,loopPC,ite_eq_right zero]
    cases kind <;> simp only [Kind.steps,Kind.back]
    all_goals simp only [show signExtend13 (-48) = (-48 : Word) from rfl,
      show signExtend13 (-40) = (-40 : Word) from rfl]
    all_goals bv_omega

theorem round_pc (kind : Kind) (s : State) (start count : Nat) (bound : count<2^64)
    (counter : s.getReg .x21=BitVec.ofNat 64 (count+1))
    (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) :
    (round kind s).pc=loopPC kind start count := by
  apply branch_pc kind (advanced kind s) start count bound
  · have eq := round_counter kind s count counter
    simpa only [round,bne_register] using eq
  · exact advanced_pc kind s start pc

def At (kind : Kind) (image : Image) (regions : Option MemoryRegions) (a b out : Word) : Prop :=
  MemoryCopy.allows regions image a false=true ∧
  (kind.binary=true → MemoryCopy.allows regions image b false=true) ∧
  MemoryCopy.allows regions image out true=true ∧ accessValid a 8=true ∧
  (kind.binary=true → accessValid b 8=true) ∧ accessValid out 8=true

def Access (kind : Kind) (image : Image) (regions : Option MemoryRegions) (a b out : Word) (count : Nat) : Prop :=
  ∀i<count,At kind image regions (a+BitVec.ofNat 64 (8*i))
    (b+BitVec.ofNat 64 (8*i)) (out+BitVec.ofNat 64 (8*i))

theorem address_next (base : Word) (i : Nat) :
    (base+8)+BitVec.ofNat 64 (8*i)=base+BitVec.ofNat 64 (8*(i+1)) := by
  have eq : 8+8*i=8*(i+1) := by omega
  simpa [BitVec.ofNat_add,BitVec.add_assoc] using congrArg (fun x => base+BitVec.ofNat 64 x) eq

theorem address_zero (base : Word) : base+BitVec.ofNat 64 (8*0)=base := by bv_omega

theorem At.congr (kind : Kind) (image : Image) (regions : Option MemoryRegions)
    {a b out a' b' out' : Word} (ea : a=a') (eb : b=b') (eo : out=out') :
    At kind image regions a b out=At kind image regions a' b' out' := by
  cases ea;cases eb;cases eo;rfl

theorem Access.congr (kind : Kind) (image : Image) (regions : Option MemoryRegions) (count : Nat)
    {a b out a' b' out' : Word} (ea : a=a') (eb : b=b') (eo : out=out') :
    Access kind image regions a b out count=Access kind image regions a' b' out' count := by
  cases ea;cases eb;cases eo;rfl

theorem Access.tail (kind : Kind) (image : Image) (regions : Option MemoryRegions)
    (a b out : Word) (count : Nat) (access : Access kind image regions a b out (count+1)) :
    Access kind image regions (a+8) (b+8) (out+8) count := by
  intro i hi
  exact (At.congr kind image regions (address_next a i) (address_next b i) (address_next out i)).mpr
    (access (i+1) (Nat.succ_lt_succ hi))

private theorem traversal_cps (image : Image) (regions : Option MemoryRegions) (cost : Nat)
    (step : State → State) (repeater : Nat → State → State)
    (zero : ∀s,repeater 0 s=s) (succ : ∀n s,repeater (n+1) s=repeater n (step s))
    (Ready : Nat → State → Prop)
    (next : ∀n s,Ready (n+1) s → Ready n (step s))
    (one : ∀n s,Ready (n+1) s → ∀fuel,execute image (cost+fuel) s regions=
      (execute image fuel (step s) regions).charge cost)
    (count : Nat) (s : State) (ready : Ready count s) (fuel : Nat) :
    execute image (cost*count+fuel) s regions=
      (execute image fuel (repeater count s) regions).charge (cost*count) := by
  induction count generalizing s with
  | zero => rw [Nat.mul_zero,Nat.zero_add,zero,charge_zero]
  | succ count ih =>
    have recur := ih (step s) (next count s ready)
    calc
      execute image (cost*(count+1)+fuel) s regions=
        (execute image (cost*count+fuel) (step s) regions).charge cost := by
          rw [show cost*(count+1)+fuel=cost+(cost*count+fuel) by rw [Nat.mul_succ];omega]
          exact one count s ready (cost*count+fuel)
      _ = ((execute image fuel (repeater count (step s)) regions).charge (cost*count)).charge cost :=
        congrArg (fun result => result.charge cost) recur
      _ = (execute image fuel (repeater (count+1) s) regions).charge (cost*(count+1)) := by
        rw [succ,charge_add,Nat.mul_succ,Nat.add_comm cost (cost*count)]

theorem loop_at (kind : Kind) (image : Image) (start : Nat) (bounded : start+kind.steps+5<2^40)
    (fragment : Fragment kind image start) (regions : Option MemoryRegions)
    (count : Nat) (countBound : count<2^64) (s : State)
    (counter : s.getReg .x21=BitVec.ofNat 64 count) (pc : s.pc=loopPC kind start count)
    (access : Access kind image regions (s.getReg .x18) (s.getReg .x19) (s.getReg .x20) count) (fuel : Nat) :
    execute image ((kind.steps+5)*count+fuel) s regions=
      (execute image fuel (repeatRounds kind count s) regions).charge ((kind.steps+5)*count) := by
  let Ready : Nat → State → Prop := fun n state => n<2^64 ∧
    state.getReg .x21=BitVec.ofNat 64 n ∧ state.pc=loopPC kind start n ∧
    Access kind image regions (state.getReg .x18) (state.getReg .x19) (state.getReg .x20) n
  apply traversal_cps image regions (kind.steps+5) (round kind) (repeatRounds kind)
    (repeatRounds_zero kind) (repeatRounds_succ kind) Ready ?_ ?_ count s
    (show Ready count s from ⟨countBound,counter,pc,access⟩) fuel
  · intro n state ready
    rcases ready with ⟨bound,counter,pc,access⟩
    have startPC : state.pc=BitVec.ofNat 64 (4096+4*start) := by
      simpa only [loopPC,show n+1≠0 by omega,ite_false] using pc
    refine ⟨by omega,round_counter kind state n counter,round_pc kind state start n (by omega) counter startPC,?_⟩
    have pointers := round_pointers kind state
    exact (Access.congr kind image regions n pointers.1 pointers.2.1 pointers.2.2.1).mpr
      (Access.tail kind image regions _ _ _ n access)
  · intro n state ready rest
    rcases ready with ⟨bound,counter,pc,access⟩
    have startPC : state.pc=BitVec.ofNat 64 (4096+4*start) := by
      simpa only [loopPC,show n+1≠0 by omega,ite_false] using pc
    have first := (At.congr kind image regions (address_zero (state.getReg .x18))
      (address_zero (state.getReg .x19)) (address_zero (state.getReg .x20))).mp (access 0 (Nat.zero_lt_succ n))
    exact round_at kind image start bounded fragment state startPC rest regions
      first.1 first.2.1 first.2.2.1 first.2.2.2.1 first.2.2.2.2.1 first.2.2.2.2.2

theorem repeat_register (kind : Kind) (count : Nat) (s : State) (r : Reg)
    (apart : r∉[.x2,.x3,.x4,.x8,.x11,.x18,.x19,.x20,.x21]) :
    (repeatRounds kind count s).getReg r=s.getReg r := by
  induction count generalizing s with
  | zero => rfl
  | succ count ih =>
    rw [repeatRounds_succ]
    exact (ih (round kind s)).trans (round_register kind s r apart)

theorem repeat_pointers (kind : Kind) (count : Nat) (s : State) :
    (repeatRounds kind count s).getReg .x18=s.getReg .x18+BitVec.ofNat 64 (8*count) ∧
    (repeatRounds kind count s).getReg .x19=s.getReg .x19+BitVec.ofNat 64 (8*count) ∧
    (repeatRounds kind count s).getReg .x20=s.getReg .x20+BitVec.ofNat 64 (8*count) := by
  induction count generalizing s with
  | zero =>
    rw [repeatRounds_zero]
    exact ⟨(address_zero _).symm,(address_zero _).symm,(address_zero _).symm⟩
  | succ count ih =>
    rw [repeatRounds_succ]
    have next := ih (round kind s)
    have pointers := round_pointers kind s
    exact ⟨next.1.trans ((congrArg (fun p => p+BitVec.ofNat 64 (8*count)) pointers.1).trans (address_next _ count)),
      next.2.1.trans ((congrArg (fun p => p+BitVec.ofNat 64 (8*count)) pointers.2.1).trans (address_next _ count)),
      next.2.2.trans ((congrArg (fun p => p+BitVec.ofNat 64 (8*count)) pointers.2.2.1).trans (address_next _ count))⟩

theorem repeat_counter (kind : Kind) (count : Nat) (s : State)
    (counter : s.getReg .x21=BitVec.ofNat 64 count) : (repeatRounds kind count s).getReg .x21=0 := by
  induction count generalizing s with
  | zero => exact counter
  | succ count ih =>
    rw [repeatRounds_succ]
    exact ih (round kind s) (round_counter kind s count counter)

theorem repeat_pc (kind : Kind) (start count : Nat) (bound : count<2^64) (s : State)
    (counter : s.getReg .x21=BitVec.ofNat 64 count) (pc : s.pc=loopPC kind start count) :
    (repeatRounds kind count s).pc=BitVec.ofNat 64 (4096+4*(start+kind.steps+5)) := by
  induction count generalizing s with
  | zero => exact pc
  | succ count ih =>
    rw [repeatRounds_succ]
    have startPC : s.pc=BitVec.ofNat 64 (4096+4*start) := by
      simpa only [loopPC,show count+1≠0 by omega,ite_false] using pc
    exact ih (by omega) (round kind s) (round_counter kind s count counter)
      (round_pc kind s start count (by omega) counter startPC)

private theorem memory_frame (s t : State) (dst val address : Word)
    (memory : t.mem=(s.setMem dst val).mem) (apart : address≠dst) :
    t.getMem address=s.getMem address := by
  change t.mem address=s.mem address
  rw [memory]
  simp [MachineState.setMem,apart]

theorem repeat_frame (kind : Kind) (count : Nat) (s : State) (address : Word)
    (outside : ∀i<count,address≠s.getReg .x20+BitVec.ofNat 64 (8*i)) :
    (repeatRounds kind count s).getMem address=s.getMem address := by
  induction count generalizing s with
  | zero => rfl
  | succ count ih =>
    rw [repeatRounds_succ]
    have nextOutside : ∀i<count,address≠(round kind s).getReg .x20+BitVec.ofNat 64 (8*i) := by
      intro i hi equal
      have eq := (congrArg (fun p => p+BitVec.ofNat 64 (8*i)) (round_pointers kind s).2.2.1).trans
        (address_next (s.getReg .x20) i)
      exact outside (i+1) (Nat.succ_lt_succ hi) (equal.trans eq)
    have tail := ih (round kind s) nextOutside
    have apart : address≠s.getReg .x20 := by
      intro eq
      exact outside 0 (Nat.zero_lt_succ count) (eq.trans (address_zero (s.getReg .x20)).symm)
    exact tail.trans (memory_frame s (round kind s) _ _ address (round_memory kind s) apart)

end HermiteSVP.Lll.Digit32AddSubControl
