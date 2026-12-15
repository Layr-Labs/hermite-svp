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

structure Data (regions : Option MemoryRegions) (origin : State) (heap base n : Nat) : Prop where
  pc : origin.pc=pcAt 0
  global : origin.getReg .x15=BitVec.ofNat 64 heap
  source : origin.getReg .x10=BitVec.ofNat 64 base
  dimension : origin.getReg .x12=BitVec.ofNat 64 n
  positive : 0<n
  cutoff : n≤64
  space : heap+scratchBytes≤2^64
  access : CellPorts64.Access CellImage64.image regions heap
  read : ∀i<n,∀j<n,NormalizedQuotientSafety.Read CellImage64.image regions (inputAddress base n i j)
  external : ∀i<n,∀j<n,External heap (inputAddress base n i j)
  small : ∀i<n,∀j<n,(origin.getMem (inputAddress base n i j)).abs.toNat<Digit32.base

def inputState (n : Nat) (s : State) : State := inputImageState n (state s)
def loadedValues (s : State) (base n : Nat) : Heap := inputRows (inputValues s base n) n n initialValues

structure InputResult (regions : Option MemoryRegions) (origin : State) (heap base n : Nat) : Prop where
  execution : Cps CellImage64.image regions origin (inputState n origin) (41*n*n+13*n+212581) (43*n*n+13*n+225081)
  pc : (inputState n origin).pc=pcAt 337
  realizes : Realizes (inputState n origin) heap (loadedValues origin base n)
  global : (inputState n origin).getReg .x29=BitVec.ofNat 64 heap
  dimension : (inputState n origin).getReg .x30=BitVec.ofNat 64 n
  source : (inputState n origin).getMem (slotAddress heap 0)=BitVec.ofNat 64 base
  destination : (inputState n origin).getMem (slotAddress heap 1)=origin.getReg .x11
  size : (inputState n origin).getMem (slotAddress heap 2)=BitVec.ofNat 64 n
  row : (inputState n origin).getMem (slotAddress heap 6)=BitVec.ofNat 64 n
  column : (inputState n origin).getMem (slotAddress heap 7)=BitVec.ofNat 64 n
  external : ExternalFrame origin (inputState n origin) heap

theorem Result.inputData {regions : Option MemoryRegions} {origin : State} {heap base n : Nat}
    (ready : Result regions origin heap) (data : Data regions origin heap base n) :
    InputData CellImage64.image regions (state origin) heap base n := by
  refine ⟨data.positive,data.cutoff,ready.global,ready.dimension.trans data.dimension,ready.source.trans data.source,
    ready.size.trans data.dimension,data.space,data.access,data.read,data.external,?_⟩
  intro i hi j hj
  rw [ready.external _ (data.external i hi j hj)]
  exact data.small i hi j hj

theorem input_at {regions : Option MemoryRegions} {origin : State} {heap base n : Nat}
    (data : Data regions origin heap base n) : InputResult regions origin heap base n := by
  have ready := complete_at regions origin heap data.pc data.global data.space data.access
  have prepared := ready.inputData data
  have loaded := input_image_at prepared initialValues ready.realizes ready.pc
  have equal : inputRows (inputValues (state origin) base n) n n initialValues=loadedValues origin base n := by
    apply inputRows_congr
    intro i hi j hj
    unfold inputValues
    rw [ready.external _ (data.external i hi j hj)]
  have execution := ready.execution.trans loaded.1
  have steps : 212575+(41*n*n+13*n+6)=41*n*n+13*n+212581 := by omega
  have cycles : 225075+(43*n*n+13*n+6)=43*n*n+13*n+225081 := by omega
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

theorem loaded_stores {n : Nat} (origin : State) (base : Nat) (cutoff : n≤64)
    (matrix : Hex.Matrix Int n n)
    (encoded : ∀i j : Fin n,origin.getMem (inputAddress base n i.val j.val)=BitVec.ofInt 64 ((matrix.row i)[j]))
    (bounded : ∀i j : Fin n,|(matrix.row i)[j]|<(2:Int)^32) :
    Initializer64.StoresBasis (CellPlan64.project (loadedValues origin base n)) matrix :=
  inputRows_encoded_stores origin base initialValues cutoff matrix encoded bounded

theorem loaded_constants (origin : State) (base n : Nat) (i : Fin 4) :
    loadedValues origin base n (constantCell i)=constantValue i := by
  rw [loadedValues,inputRows_frame]
  · rw [initial_values,if_pos]
    · rfl
    · exact ⟨rfl,i.isLt⟩
  · intro row hr col hc same
    have kinds := congrArg Cell.kind same
    cases kinds

theorem input_basis {regions : Option MemoryRegions} {origin : State} {heap base n : Nat}
    (data : Data regions origin heap base n) (matrix : Hex.Matrix Int n n)
    (encoded : ∀i j : Fin n,origin.getMem (inputAddress base n i.val j.val)=BitVec.ofInt 64 ((matrix.row i)[j]))
    (bounded : ∀i j : Fin n,|(matrix.row i)[j]|<(2:Int)^32) (i j : Fin n) :
    CellHeap64.value (inputState n origin) heap (CellStaging64.basis i.val j.val)=(matrix.row i)[j] := by
  have result := input_at data
  have cell := result.realizes (CellStaging64.basis i.val j.val)
    (basis_placed i.val j.val (by have small:=data.cutoff;omega) (by have small:=data.cutoff;omega))
  rw [cell.2]
  exact loaded_stores origin base data.cutoff matrix encoded bounded i j

end HermiteSVP.Lll.CellStartup64
