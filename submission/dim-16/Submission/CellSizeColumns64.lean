import Submission.CellSizeIndex64
import Submission.CellDescending64
import Submission.CellControlSet64
import Submission.ControlLoop64Weighted
import Submission.CellImage64Loops

/-! The actual forward u loop performs the physical descending LLL columns.
A per-column execution contract permits precise semantic width profiles. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace HermiteSVP.Lll.CellSizeColumns64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellHeap64 CellControl64 ControlLoop64 CellLayout64
open CellIo64.Loops CellInitializerSafety64 CellDescending64

def changed : List Nat := [4,5,7,12]
structure Invariant (origin s : State) (heap n k : Nat) (values : Heap) (u : Nat) : Prop where
  persistent : Persistent origin s heap changed
  realizes : Realizes s heap (firstColumns values n k u)

theorem Invariant.memory {origin s t : State} {heap n k u : Nat} {values : Heap}
    (before : Invariant origin s heap n k values u) (memory : t.mem=s.mem)
    (registers : ∀r,r=.x29 ∨ r=.x30 → t.getReg r=s.getReg r) :
    Invariant origin t heap n k values u :=
  ⟨before.persistent.trans (Persistent.of_memory memory registers heap changed),realizes_of_memory before.realizes memory⟩

def Contract (regions : Option MemoryRegions) (heap n : Nat)
    (Side : Heap → Nat → Prop) (stepCap cycleCap : Nat → Nat) : Prop :=
  ∀before j t,j<n → Side before j →
      t.pc=pcAt 1091 → t.getReg .x29=BitVec.ofNat 64 heap →
      t.getMem (slotAddress heap 2)=BitVec.ofNat 64 n →
      t.getMem (slotAddress heap 5)=BitVec.ofNat 64 j →
      t.getMem (slotAddress heap 12)=BitVec.ofNat 64 (j+1) →
      Realizes t heap before → AllSafeEff (CellReductionSafety64.selectedCalls before n j) before →
      ∃v steps cycles,CellBody64.Result CellImage64.image regions 1684 heap t v
          (CellReduction64.reducedColumn before n j) steps cycles ∧
        Persistent t v heap [7] ∧ steps ≤ stepCap j ∧ cycles ≤ cycleCap j

theorem run_at (regions : Option MemoryRegions) (heap n k : Nat) (values : Heap) (s : State)
    (small : n ≤ 256) (inside : k<n) (input : Input s heap 4 3 0 k)
    (storedN : s.getMem (slotAddress heap 2)=BitVec.ofNat 64 n)
    (realizes : Realizes s heap values) (space : heap+scratchBytes ≤ 2^64)
    (access : CellPorts64.Access CellImage64.image regions heap) (pc : s.pc=pcAt 1080)
    (safe : AllSafeEff (CellPhaseSafety64.columnsCalls values n k) values)
    (Side : Heap → Nat → Prop) (stepCap cycleCap : Nat → Nat)
    (certified : ∀u,u<k → Side (firstColumns values n k u) (k-u-1))
    (column : Contract regions heap n Side stepCap cycleCap) :
    ∃t steps cycles,CellBody64.Result CellImage64.image regions 1688 heap s t
        (CellReductionRow64.columns values n k) steps cycles ∧
      Persistent s t heap changed ∧ Input t heap 4 3 k k ∧
      steps ≤ weightedCost (fun u => 7+stepCap (k-u-1)) 0 k ∧
      cycles ≤ weightedCost (fun u => 7+cycleCap (k-u-1)) 0 k := by
  have contract : WeightedBody CellImage64.image regions heap 1080 1684 4 3 k
      (fun u => 7+stepCap (k-u-1)) (fun u => 7+cycleCap (k-u-1))
      (BitVec.ofNat 21 2420) (BitVec.ofNat 21 2094724)
      (fun u t => Invariant s t heap n k values u) := by
    constructor
    · intro u t invariant
      exact invariant.memory (header_memory 4 3 t)
        (fun r kept => header_register 4 3 t r (by rcases kept with rfl|rfl <;> decide))
    · intro u t invariant
      exact invariant.memory (terminal_memory 4 3 _ t)
        (fun r kept => terminal_register 4 3 _ t r (by rcases kept with rfl|rfl <;> decide))
    · intro u t active invariant loopInput entryPC
      obtain ⟨indexResult,jValue,nextValue⟩ := CellSizeIndex64.complete_at regions heap k u _ t entryPC loopInput.base
        loopInput.boundValue loopInput.indexValue active invariant.realizes space access
      let indexed := CellSizeIndex64.state t
      have indexFrame := CellSizeIndex64.persistent heap t loopInput.base space
      have indexBase := (indexResult.registers .x29 (Or.inl rfl)).trans loopInput.base
      have dimension : indexed.getMem (slotAddress heap 2)=BitVec.ofNat 64 n :=
        (indexResult.controls 2 (by decide)).trans ((invariant.persistent.controls 2 (by decide) (by decide)).trans storedN)
      have successor : k-u=(k-u-1)+1 := by omega
      have successorValue : indexed.getMem (slotAddress heap 12)=BitVec.ofNat 64 ((k-u-1)+1) := by
        rw [← successor]
        exact nextValue
      obtain ⟨v,steps,cycles,result,frame,stepBound,cycleBound⟩ := column _ (k-u-1) indexed (by omega)
        (certified u active) indexResult.pc indexBase dimension jValue successorValue indexResult.realizes
        (current_safe values n k u active safe)
      have outputBase := (result.registers .x29 (Or.inl rfl)).trans indexBase
      have outputInput : Input v heap 4 3 u k :=
        ⟨outputBase,(frame.controls 4 (by decide) (by decide)).trans
          ((indexFrame.controls 4 (by decide) (by decide)).trans loopInput.indexValue),
          (frame.controls 3 (by decide) (by decide)).trans
          ((indexFrame.controls 3 (by decide) (by decide)).trans loopInput.boundValue)⟩
      have together := invariant.persistent.trans (indexFrame.weaken (by decide))
      have together := together.trans (frame.weaken (by decide))
      have finalPersistent := together.trans (tail_persistent 4 (BitVec.ofNat 21 2094724) v heap outputBase space (by decide) changed (by decide))
      have finalRealizes := stored_realizes (tail_store 4 (BitVec.ofNat 21 2094724) v heap outputBase (by decide))
        space (by decide) result.realizes
      have nextInvariant : Invariant s (tail 4 (BitVec.ofNat 21 2094724) v) heap n k values (u+1) :=
        ⟨finalPersistent,finalRealizes⟩
      exact ⟨v,7+steps,7+cycles,indexResult.execution.trans result.execution,result.pc,outputInput,
        nextInvariant,by omega,by omega⟩
  obtain ⟨t,steps,cycles,execution,finalPC,finalInput,invariant,stepBound,cycleBound⟩ := weighted_at
    CellImage64.loop_size_columns (ports _ _ heap 4 3 access space (by decide) (by decide) (by decide))
    contract (by omega) k 0 (by omega) s input ⟨Persistent.refl s heap changed,realizes⟩ pc
  have finalRealizes : Realizes t heap (CellReductionRow64.columns values n k) := by
    rw [← CellDescending64.complete values n k]
    exact invariant.realizes
  have result : CellBody64.Result CellImage64.image regions 1688 heap s t (CellReductionRow64.columns values n k) steps cycles :=
    ⟨execution,finalPC,finalRealizes,?_,invariant.persistent.registers⟩
  · exact ⟨t,steps,cycles,result,invariant.persistent,finalInput,stepBound,cycleBound⟩
  · intro slot member
    have slotSmall : slot<64 := by simp only [CellBody64.slots,List.mem_cons,List.not_mem_nil,or_false] at member;omega
    have kept : slot∉changed := by simp only [CellBody64.slots,List.mem_cons,List.not_mem_nil,or_false] at member;simp only [changed,List.mem_cons,List.not_mem_nil,or_false];omega
    exact invariant.persistent.controls slot slotSmall kept

end HermiteSVP.Lll.CellSizeColumns64
