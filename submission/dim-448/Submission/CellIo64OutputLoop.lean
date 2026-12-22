import Submission.CellIo64LoopFrame
import Submission.CellIo64WideOutputCoordinate
import Submission.ControlLoop64Exists

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellIo64.Loops
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 CellControl64 ControlLoop64

structure OutputData (whole : Image) (regions : Option MemoryRegions) (origin : State)
    (heap base n limbs : Nat) : Prop where
  cutoff : n≤1024
  global : origin.getReg .x29=BitVec.ofNat 64 heap
  dimensionReg : origin.getReg .x30=BitVec.ofNat 64 n
  destination : origin.getMem (slotAddress heap 1)=BitVec.ofNat 64 base
  dimension : origin.getMem (slotAddress heap 2)=BitVec.ofNat 64 n
  space : heap+scratchBytes≤2^64
  positive : 0<limbs
  width : limbs≤9
  geometry : heap=base+8*(n*limbs)
  access : CellPorts64.Access whole regions heap
  write : ∀j<n*limbs,Digit32OutputWord.Write whole regions (outputAddress base j)
  external : ∀j<n*limbs,External heap (outputAddress base j)

structure OutputInvariant (origin s : State) (heap base limbs current : Nat) (values : Heap) : Prop where
  persistent : Persistent origin s heap [7]
  realizes : Realizes s heap values
  written : ∀j<current,∀k<limbs,
    s.getMem (outputAddress base (j*limbs+k))=signedLimb (values (CellStaging64.basis 0 j)) k

theorem limb_before {i j limbs k : Nat} (before : i<j) (within : k<limbs) :
    i*limbs+k<j*limbs := by
  have up := Nat.mul_le_mul_right limbs (show i+1≤j from before)
  rw [Nat.succ_mul] at up
  omega

theorem OutputInvariant.memory {origin s t : State} {heap base limbs current : Nat} {values : Heap}
    (before : OutputInvariant origin s heap base limbs current values) (memory : t.mem=s.mem)
    (registers : ∀r,r=.x29 ∨ r=.x30 → t.getReg r=s.getReg r) : OutputInvariant origin t heap base limbs current values :=
  ⟨before.persistent.trans (Persistent.of_memory memory registers heap [7]),realizes_of_memory before.realizes memory,
    fun j hj k hk => (read_memory memory _).trans (before.written j hj k hk)⟩

theorem OutputInvariant.tail {whole : Image} {regions : Option MemoryRegions} {origin s : State}
    {heap base limbs n current : Nat} {values : Heap}
    (before : OutputInvariant origin s heap base limbs current values) (back : BitVec 21)
    (global : s.getReg .x29=BitVec.ofNat 64 heap) (data : OutputData whole regions origin heap base n limbs)
    (limit : current≤n) :
    OutputInvariant origin (tail 7 back s) heap base limbs current values := by
  have memory := tail_store 7 back s heap global (by decide)
  refine ⟨before.persistent.trans (tail_persistent 7 back s heap global data.space (by decide) [7] (by simp)),
    stored_realizes memory data.space (by decide) before.realizes,?_⟩
  intro j hj k hk
  exact (stored_external memory data.space (by decide) _
    (data.external _ (limb_before (lt_of_lt_of_le hj limit) hk))).trans (before.written j hj k hk)

theorem output_body {whole : Image} {regions : Option MemoryRegions} {origin : State} {heap base n limbs : Nat}
    (data : OutputData whole regions origin heap base n limbs) (head leaf : Nat) (offset exitOffset back : BitVec 21)
    (site : OutputCode whole (head+4) leaf offset) (values : Heap) :
    ExistsBody whole regions heap head (head+24) 7 2 n (34+16*limbs) (39+16*limbs) exitOffset back
      (fun j s => OutputInvariant origin s heap base limbs j values) := by
  constructor
  · intro j s invariant
    exact invariant.memory (header_memory 7 2 s) (fun r kept => header_register 7 2 s r (by rcases kept with rfl|rfl <;> decide))
  · intro j s invariant
    exact invariant.memory (terminal_memory 7 2 exitOffset s) (fun r kept => terminal_register 7 2 exitOffset s r (by rcases kept with rfl|rfl <;> decide))
  intro j s inside invariant input pc
  have global := input.base
  have destination : s.getMem (s.getReg .x29+8)=BitVec.ofNat 64 base := by
    rw [show s.getReg .x29+8=slotAddress heap 1 from control_relative s heap 1 global]
    exact (invariant.persistent.controls 1 (by decide) (by simp)).trans data.destination
  have dimension := (invariant.persistent.registers .x30 (Or.inr rfl)).trans data.dimensionReg
  have column : s.getMem (s.getReg .x29+56)=BitVec.ofNat 64 j := by
    rw [show s.getReg .x29+56=slotAddress heap 7 from control_relative s heap 7 global]
    exact input.indexValue
  obtain ⟨t,steps,cycles,result,stepBound,cycleBound,written,frame⟩ :=
    output_coordinate_at whole regions (head+4) leaf heap base n limbs j offset site s pc global destination
      dimension column data.cutoff inside data.positive data.width data.geometry values invariant.realizes
      data.space data.access (fun _ hk => data.write _ (limb_before inside hk))
      (fun _ hk => data.external _ (limb_before inside hk))
  have nextInput : Input t heap 7 2 j n :=
    ⟨(result.registers .x29 (Or.inl rfl)).trans input.base,
     (result.controls 7 (by decide)).trans input.indexValue,
     (result.controls 2 (by decide)).trans input.boundValue⟩
  have next : OutputInvariant origin t heap base limbs (j+1) values := by
    refine ⟨invariant.persistent.trans (Persistent.of_call result [7]),result.realizes,?_⟩
    intro i hi k hk
    by_cases equal : i=j
    · subst i
      exact written k hk
    have earlier : i<j := by omega
    apply Eq.trans _ (invariant.written i earlier k hk)
    apply frame
    intro l hl
    have space : base+8*(n*limbs)≤2^64 := by rw [← data.geometry];have h:=data.space;omega
    have left := limb_before earlier hk
    exact outputAddress_apart base (n*limbs) _ _ space (limb_before (lt_trans earlier inside) hk)
      (limb_before inside hl) (by omega)
  exact ⟨t,steps,cycles,result.execution,result.pc,nextInput,next.tail back nextInput.base data inside,stepBound,cycleBound⟩

end HermiteSVP.Lll.CellIo64.Loops
