import Submission.CellIo64Loops
import Submission.CellStartup64

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellStartup64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellIo64 CellIo64.Loops

theorem inputRow_congr (left right : Nat → Nat → Int) (i count : Nat) (values : Heap)
    (equal : ∀j<count,left i j=right i j) : inputRow left i count values=inputRow right i count values := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [inputRow_succ,inputRow_succ,ih (by intro j hj;exact equal j (by omega)),equal count (by omega)]
theorem inputRows_congr (left right : Nat → Nat → Int) (n count : Nat) (values : Heap)
    (equal : ∀i<count,∀j<n,left i j=right i j) : inputRows left n count values=inputRows right n count values := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [inputRows_succ,inputRows_succ,ih (by intro i hi j hj;exact equal i (by omega) j hj)]
    exact inputRow_congr left right count n _ (equal count (by omega))

structure Data (regions : Option MemoryRegions) (origin : State) (heap base n limbs : Nat) : Prop where
  pc : origin.pc=pcAt 0
  global : origin.getReg .x15=BitVec.ofNat 64 heap
  source : origin.getReg .x10=BitVec.ofNat 64 base
  dimension : origin.getReg .x12=BitVec.ofNat 64 n
  positive : 0<n
  cutoff : n≤1024
  space : heap+scratchBytes≤2^64
  access : CellPorts64.Access CellImage64.image regions heap
  limbPos : 0<limbs
  limbBound : limbs≤5
  before : base+8+8*n*n*limbs≤heap
  destination : origin.getReg .x11=BitVec.ofNat 64 (base+8+8*n*n*limbs)
  read : ∀i<n,∀j<n,∀k<limbs,NormalizedQuotientSafety.Read CellImage64.image regions (inputWideAddress base n limbs i j k)
  external : ∀i<n,∀j<n,∀k<limbs,External heap (inputWideAddress base n limbs i j k)

def inputState (n limbs : Nat) (s : State) : State := inputImageState n limbs (state s)
def loadedValues (s : State) (base n limbs : Nat) : Heap := inputRows (inputValues s base n limbs) n n initialValues

structure InputResult (regions : Option MemoryRegions) (origin : State) (heap base n limbs : Nat) : Prop where
  execution : Cps CellImage64.image regions origin (inputState n limbs origin) ((51+19*limbs)*n*n+13*n+53530021) ((58+20*limbs)*n*n+13*n+56678841)
  pc : (inputState n limbs origin).pc=pcAt 337
  realizes : Realizes (inputState n limbs origin) heap (loadedValues origin base n limbs)
  global : (inputState n limbs origin).getReg .x29=BitVec.ofNat 64 heap
  dimension : (inputState n limbs origin).getReg .x30=BitVec.ofNat 64 n
  source : (inputState n limbs origin).getMem (slotAddress heap 0)=BitVec.ofNat 64 base
  destination : (inputState n limbs origin).getMem (slotAddress heap 1)=origin.getReg .x11
  size : (inputState n limbs origin).getMem (slotAddress heap 2)=BitVec.ofNat 64 n
  row : (inputState n limbs origin).getMem (slotAddress heap 6)=BitVec.ofNat 64 n
  column : (inputState n limbs origin).getMem (slotAddress heap 7)=BitVec.ofNat 64 n
  external : ExternalFrame origin (inputState n limbs origin) heap

theorem Result.inputData {regions : Option MemoryRegions} {origin : State} {heap base n limbs : Nat}
    (ready : Result regions origin heap) (data : Data regions origin heap base n limbs) :
    InputData CellImage64.image regions (state origin) heap base n limbs := by
  refine ⟨data.positive,data.cutoff,ready.global,ready.dimension.trans data.dimension,ready.source.trans data.source,
    ready.size.trans data.dimension,data.space,data.access,data.limbPos,data.limbBound,data.before,
    ready.destination.trans data.destination,data.read,data.external⟩

theorem input_at {regions : Option MemoryRegions} {origin : State} {heap base n limbs : Nat}
    (data : Data regions origin heap base n limbs) : InputResult regions origin heap base n limbs := by
  have ready := complete_at regions origin heap data.pc data.global data.space data.access
  have prepared := ready.inputData data
  have loaded := input_image_at prepared initialValues ready.realizes ready.pc
  have equal : inputRows (inputValues (state origin) base n limbs) n n initialValues=loadedValues origin base n limbs := by
    apply inputRows_congr
    intro i hi j hj
    exact inputValues_congr _ _ base n limbs i j (fun k hk => ready.external _ (data.external i hi j hj k hk))
  have execution := ready.execution.trans loaded.1
  have steps : 53530015+((51+19*limbs)*n*n+13*n+6)=(51+19*limbs)*n*n+13*n+53530021 := by omega
  have cycles : 56678835+((58+20*limbs)*n*n+13*n+6)=(58+20*limbs)*n*n+13*n+56678841 := by omega
  rw [steps,cycles] at execution
  have invariant := loaded.2.2.2
  have persistent := invariant.common.persistent
  refine ⟨execution,loaded.2.1,?_,loaded.2.2.1.base,
    (persistent.registers .x30 (Or.inr rfl)).trans (ready.dimension.trans data.dimension),
    (persistent.controls 0 (by decide) (by simp)).trans (ready.source.trans data.source),
    (persistent.controls 1 (by decide) (by simp)).trans ready.destination,
    (persistent.controls 2 (by decide) (by simp)).trans (ready.size.trans data.dimension),
    loaded.2.2.1.indexValue,invariant.column data.positive,ready.external.trans invariant.common.external⟩
  rw [← equal]
  exact invariant.realizes

theorem loaded_constants (origin : State) (base n limbs : Nat) (i : Fin 4) :
    loadedValues origin base n limbs (constantCell i)=constantValue i := by
  rw [loadedValues,inputRows_frame]
  · rw [initial_values,if_pos]
    · rfl
    · exact ⟨rfl,i.isLt⟩
  · intro row hr col hc same
    have kinds := congrArg Cell.kind same
    cases kinds

end HermiteSVP.Lll.CellStartup64
