import Submission.Digit32FloorBodyInput

namespace HermiteSVP.Lll.Digit32Floor
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbMemory Digit32 SignedMemory Digit32MemorySplice
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def body (n m : Nat) (s : State) : State := Post.run m (n-m+1) (coreState n m s)
def bodySteps (n m : Nat) (s : State) : Nat := Middle.price n m+
  NormalizedCore.steps (Middle.state n m s) n m+Post.steps m (n-m+1) (coreState n m s)
def bodyCycles (n m : Nat) (s : State) : Nat := Middle.price n m+
  NormalizedCore.cycles (Middle.state n m s) n m+Post.steps m (n-m+1) (coreState n m s)

theorem body_value {s : State} {heap n m a d : Nat} {output : Word} {negative : Bool}
    (input : Middle.ValueInput s heap n m a d) (out : OutputInput s heap n m output negative) :
    Digit32Cell.value (body n m s) output=(Digit32FloorMath.signedNat negative a).fdiv (d : Int) := by
  have exact := (post_input input out).run_value
  rw [output_pointer input out] at exact
  exact exact

theorem body_valid {s : State} {heap n m a d : Nat} {output : Word} {negative : Bool}
    (input : Middle.ValueInput s heap n m a d) (out : OutputInput s heap n m output negative) :
    Digit32Cell.Valid (body n m s) output n := by
  have valid := (post_input input out).run_valid
  rw [output_pointer input out] at valid
  exact valid

theorem body_register (n m : Nat) (s : State) (r : Reg) (reserved : r=.x1 ∨ r=.x17 ∨ r=.x29 ∨ r=.x30) :
    (body n m s).getReg r=s.getReg r :=
  (Post.run_register m (n-m+1) (coreState n m s) r reserved).trans (core_register n m s r reserved)

theorem body_pointer {s : State} {heap n m a d : Nat} {output : Word} {negative : Bool}
    (input : Middle.ValueInput s heap n m a d) (out : OutputInput s heap n m output negative) :
    (body n m s).getReg .x20=output := by
  have ptr := (post_input input out).run_pointer
  rw [output_pointer input out] at ptr
  exact ptr

theorem body_cycles_bound {s : State} {heap n m a d : Nat} {output : Word} {negative : Bool}
    (input : Middle.ValueInput s heap n m a d) (out : OutputInput s heap n m output negative) :
    bodyCycles n m s≤11*n+16*m+(n-m+1)*(30*m+87)+55 := by
  have core := NormalizedCore.cycles_bound (Middle.state n m s) n m
  have post := (post_input input out).steps_bound
  have total := Nat.add_le_add (Nat.add_le_add_left core (Middle.price n m)) post
  have bound : Middle.price n m+(13+(n-m+1)*(30*m+65))+(5*m+18*(n-m+1)+27)=
      11*n+16*m+(n-m+1)*(30*m+87)+55 := by unfold Middle.price;ring
  rw [bound] at total
  exact total

theorem body_steps_bound {s : State} {heap n m a d : Nat} {output : Word} {negative : Bool}
    (input : Middle.ValueInput s heap n m a d) (out : OutputInput s heap n m output negative) :
    bodySteps n m s≤11*n+16*m+(n-m+1)*(29*m+81)+55 := by
  have core := NormalizedCore.steps_bound (Middle.state n m s) n m
  have post := (post_input input out).steps_bound
  have total := Nat.add_le_add (Nat.add_le_add_left core (Middle.price n m)) post
  have bound : Middle.price n m+(13+(n-m+1)*(29*m+59))+(5*m+18*(n-m+1)+27)=
      11*n+16*m+(n-m+1)*(29*m+81)+55 := by unfold Middle.price;ring
  rw [bound] at total
  exact total

theorem core_pc {s : State} {heap n m a d : Nat} (input : Middle.ValueInput s heap n m a d)
    (offset : Nat) (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+63))) :
    (coreState n m s).pc=BitVec.ofNat 64 (4096+4*(offset+205)) :=
  NormalizedCore.state_pc input.core_input (offset+104)
    (Middle.state_pc n m offset s input.registers input.positive input.ordered (by have h:=input.capacity;omega) pc)

theorem body_pc {s : State} {heap n m a d : Nat} {output : Word} {negative : Bool}
    (input : Middle.ValueInput s heap n m a d) (out : OutputInput s heap n m output negative)
    (offset : Nat) (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+63))) :
    (body n m s).pc=BitVec.ofNat 64 (4096+4*(offset+251)) :=
  (post_input input out).run_pc offset (by have h:=input.capacity;have ord:=input.ordered;omega) (core_pc input offset pc)

theorem body_at (whole : Image) (offset : Nat) (bounded : offset+251<2^40)
    (placed : ∀j<251,whole.code[offset+j]?=Digit32Floor.image.code[j]?)
    (regions : Option MemoryRegions) (s : State) (heap n m a d : Nat) (output : Word) (negative : Bool)
    (input : Middle.ValueInput s heap n m a d) (out : OutputInput s heap n m output negative)
    (ports : Ports whole regions s heap n m output)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+63))) (fuel : Nat) :
    execute whole (bodySteps n m s+fuel) s regions=(execute whole fuel (body n m s) regions).charge (bodyCycles n m s) := by
  have mid := Middle.run_at whole offset bounded placed regions n m s input.registers input.positive input.ordered
    (by have h:=input.capacity;omega) (middle_ports input ports) pc
    (NormalizedCore.steps (Middle.state n m s) n m+(Post.steps m (n-m+1) (coreState n m s)+fuel))
  have core := NormalizedCore.run_at whole (offset+104) (by omega)
    (by intro j hj;rw [Nat.add_assoc,placed (104+j) (by omega)];interval_cases j <;> rfl)
    regions (Middle.state n m s) (Digit32FloorGeometry.u heap) (Digit32FloorGeometry.v heap) (Digit32FloorGeometry.q heap)
    n m input.core_input (Digit32FloorGeometry.buffers ports.workspace input.positive input.ordered input.capacity)
    (Middle.state_pc n m offset s input.registers input.positive input.ordered (by have h:=input.capacity;omega) pc)
    (Post.steps m (n-m+1) (coreState n m s)+fuel)
  have post := Post.run_at whole offset bounded placed regions (coreState n m s) m (n-m+1) n a d negative
    (post_input input out) (post_ports input out ports) (by have h:=input.capacity;have ord:=input.ordered;omega)
    (core_pc input offset pc) fuel
  rw [bodySteps,Nat.add_assoc,Nat.add_assoc,mid,core,← coreState,post,charge_add,charge_add]
  rfl

theorem body_frame {s : State} {heap n m a d : Nat} {output : Word} {negative : Bool}
    (input : Middle.ValueInput s heap n m a d) (out : OutputInput s heap n m output negative)
    (address : Word) (scratchOutside : address.toNat<heap ∨ heap+Digit32FloorGeometry.bytes≤address.toNat)
    (headerLength : address≠output-16) (headerSign : address≠output-8)
    (outside : ∀i<n,address≠output+BitVec.ofNat 64 (8*i)) :
    (body n m s).getMem address=s.getMem address := by
  have single : Digit32FloorGeometry.OutsideScratch heap address 1 := by
    intro i hi
    have zero : i=0 := by omega
    subst i
    simpa only [atOffset,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] using scratchOutside
  have frame := core_frame input address
    (fun i hi => by simpa only [atOffset,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] using
      (Digit32FloorGeometry.outside_u input.fits single (by have h:=input.capacity;omega) (show 0<1 by decide)).symm)
    (fun i hi => by simpa only [atOffset,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] using
      (Digit32FloorGeometry.outside_q input.fits single (by have h:=input.capacity;have p:=input.positive;have ord:=input.ordered;omega) (show 0<1 by decide)).symm)
  have mid := Middle.outside_scratch_frame input.fits input.workspace input.capacity input.positive input.ordered single (show 0<1 by decide)
  simp only [atOffset,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] at mid
  have post := (post_input input out).run_frame address
    (by rw [output_pointer input out];exact headerLength) (by rw [output_pointer input out];exact headerSign)
    (by rw [output_pointer input out];exact outside)
  exact post.trans (frame.trans mid)

end HermiteSVP.Lll.Digit32Floor
