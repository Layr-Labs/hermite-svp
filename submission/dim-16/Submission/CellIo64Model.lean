import Submission.CellIo64Geometry
import Submission.CellStaging64
import Submission.NativeInput

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace HermiteSVP.Lll.CellIo64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 CellStaging64

theorem word_absolute (word : Word) : (word.abs.toNat : Int)=|word.toInt| := by
  have exactValue := congrArg abs (NativeInput.decoded_exact word)
  cases sign : word.msb <;>
    simpa [NativeInput.decoded,LimbArithmetic.signedValue,LimbArithmetic.value,sign] using exactValue

theorem word_small (word : Word) (bounded : |word.toInt|<(2:Int)^32) : word.abs.toNat<Digit32.base := by
  rw [← word_absolute] at bounded
  change word.abs.toNat<2^32
  exact_mod_cast bounded

theorem encoded_toInt (value : Int) (bounded : |value|<(2:Int)^32) : (BitVec.ofInt 64 value).toInt=value := by
  have bounds := abs_lt.mp bounded
  apply BitVec.toInt_ofInt_eq_self (by decide)
  · norm_num at bounds ⊢
    omega
  · norm_num at bounds ⊢
    omega

theorem encoded_small (value : Int) (bounded : |value|<(2:Int)^32) : (BitVec.ofInt 64 value).abs.toNat<Digit32.base := by
  apply word_small
  rw [encoded_toInt value bounded]
  exact bounded

def inputRow (entries : Nat → Nat → Int) (i count : Nat) (heap : Heap) : Heap :=
  (List.range count).foldl (fun values j => CellHeap64.assign values (basis i j) (entries i j)) heap
def inputRows (entries : Nat → Nat → Int) (n count : Nat) (heap : Heap) : Heap :=
  (List.range count).foldl (fun values i => inputRow entries i n values) heap
def inputValues (initial : State) (base n : Nat) (i j : Nat) : Int :=
  (initial.getMem (inputAddress base n i j)).toInt

theorem inputRow_succ (entries : Nat → Nat → Int) (i count : Nat) (heap : Heap) :
    inputRow entries i (count+1) heap=CellHeap64.assign (inputRow entries i count heap) (basis i count) (entries i count) := by
  simp only [inputRow,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem inputRow_basis (entries : Nat → Nat → Int) (row count i j : Nat) (heap : Heap)
    (small : count ≤ 16) (column : j < 16) :
    inputRow entries row count heap (basis i j)=if i=row ∧ j<count then entries i j else heap (basis i j) := by
  induction count with
  | zero => simp [inputRow]
  | succ count ih =>
    rw [inputRow_succ]
    have sameCell : basis i j=basis row count ↔ i=row ∧ j=count := by
      constructor
      · intro same
        exact matrix_index_injective i j row count column (by omega) (congrArg Cell.index same)
      · rintro ⟨rfl,rfl⟩;rfl
    simp only [CellHeap64.assign,sameCell]
    by_cases same : i=row ∧ j=count
    · rcases same with ⟨rowEq,columnEq⟩
      subst i
      subst j
      simp
    · rw [if_neg same,ih (by omega)]
      split_ifs <;> first | rfl | omega

theorem inputRow_frame (entries : Nat → Nat → Int) (row count : Nat) (heap : Heap) (cell : Cell)
    (apart : ∀j<count,cell≠basis row j) : inputRow entries row count heap cell=heap cell := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [inputRow_succ]
    simp only [CellHeap64.assign,apart count (by omega),ite_false]
    exact ih (by intro j hj;exact apart j (by omega))

theorem inputRows_succ (entries : Nat → Nat → Int) (n count : Nat) (heap : Heap) :
    inputRows entries n (count+1) heap=inputRow entries count n (inputRows entries n count heap) := by
  simp only [inputRows,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem inputRows_basis (entries : Nat → Nat → Int) (n count i j : Nat) (heap : Heap)
    (small : n ≤ 16) (column : j < 16) :
    inputRows entries n count heap (basis i j)=if i<count ∧ j<n then entries i j else heap (basis i j) := by
  induction count with
  | zero => simp [inputRows]
  | succ count ih =>
    rw [inputRows_succ,inputRow_basis entries count n i j _ small column,ih]
    split_ifs <;> first | rfl | omega

theorem inputRows_frame (entries : Nat → Nat → Int) (n count : Nat) (heap : Heap) (cell : Cell)
    (apart : ∀i<count,∀j<n,cell≠basis i j) : inputRows entries n count heap cell=heap cell := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [inputRows_succ,inputRow_frame entries count n _ cell (apart count (by omega))]
    exact ih (by intro i hi j hj;exact apart i (by omega) j hj)

theorem inputRows_stores {n : Nat} (entries : Nat → Nat → Int) (heap : Heap) (small : n ≤ 16)
    (matrix : Hex.Matrix Int n n) (values : ∀i j : Fin n,entries i.val j.val=(matrix.row i)[j]) :
    Initializer64.StoresBasis (CellPlan64.project (inputRows entries n n heap)) matrix := by
  intro i j
  change inputRows entries n n heap (basis i.val j.val)=_
  rw [inputRows_basis entries n n i.val j.val heap small (by omega),if_pos ⟨i.isLt,j.isLt⟩]
  exact values i j

theorem inputValues_encoded {n : Nat} (initial : State) (base : Nat) (matrix : Hex.Matrix Int n n)
    (encoded : ∀i j : Fin n,initial.getMem (inputAddress base n i.val j.val)=BitVec.ofInt 64 ((matrix.row i)[j]))
    (bounded : ∀i j : Fin n,|(matrix.row i)[j]|<(2:Int)^32) (i j : Fin n) :
    inputValues initial base n i.val j.val=(matrix.row i)[j] := by
  unfold inputValues
  rw [encoded i j,encoded_toInt _ (bounded i j)]

theorem inputValues_small {n : Nat} (initial : State) (base : Nat) (matrix : Hex.Matrix Int n n)
    (encoded : ∀i j : Fin n,initial.getMem (inputAddress base n i.val j.val)=BitVec.ofInt 64 ((matrix.row i)[j]))
    (bounded : ∀i j : Fin n,|(matrix.row i)[j]|<(2:Int)^32) (i j : Fin n) :
    (initial.getMem (inputAddress base n i.val j.val)).abs.toNat<Digit32.base := by
  rw [encoded i j]
  exact encoded_small _ (bounded i j)

/-- The generated column-major input loads produce the native row matrix exactly. -/
theorem inputRows_encoded_stores {n : Nat} (initial : State) (base : Nat) (values : Heap) (small : n ≤ 16)
    (matrix : Hex.Matrix Int n n)
    (encoded : ∀i j : Fin n,initial.getMem (inputAddress base n i.val j.val)=BitVec.ofInt 64 ((matrix.row i)[j]))
    (bounded : ∀i j : Fin n,|(matrix.row i)[j]|<(2:Int)^32) :
    Initializer64.StoresBasis (CellPlan64.project (inputRows (inputValues initial base n) n n values)) matrix :=
  inputRows_stores _ values small matrix (inputValues_encoded initial base matrix encoded bounded)

def writeOutput (memory : Word → Word) (base j : Nat) (value : Int) : Word → Word :=
  fun address => if address=outputAddress base j then BitVec.ofInt 64 value else memory address
def outputPrefix (memory : Word → Word) (base count : Nat) (entries : Nat → Int) : Word → Word :=
  (List.range count).foldl (fun memory j => writeOutput memory base j (entries j)) memory

theorem outputPrefix_succ (memory : Word → Word) (base count : Nat) (entries : Nat → Int) :
    outputPrefix memory base (count+1) entries=writeOutput (outputPrefix memory base count entries) base count (entries count) := by
  simp only [outputPrefix,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem outputPrefix_read (memory : Word → Word) (base count j : Nat) (entries : Nat → Int)
    (space : base+8*count≤2^64) (inside : j<count) :
    outputPrefix memory base count entries (outputAddress base j)=BitVec.ofInt 64 (entries j) := by
  induction count with
  | zero => omega
  | succ count ih =>
    rw [outputPrefix_succ]
    by_cases same : j=count
    · subst j
      simp [writeOutput]
    · have apart := outputAddress_apart base (count+1) j count space inside (by omega) same
      simp only [writeOutput,apart,ite_false]
      exact ih (by omega) (by omega)

theorem outputPrefix_frame (memory : Word → Word) (base count : Nat) (entries : Nat → Int) (address : Word)
    (outside : ∀j<count,address≠outputAddress base j) : outputPrefix memory base count entries address=memory address := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [outputPrefix_succ]
    simp only [writeOutput,outside count (by omega),ite_false]
    exact ih (by intro j hj;exact outside j (by omega))

theorem outputPrefix_firstRow (memory : Word → Word) (base n : Nat) (values : Heap)
    (space : base+8*n≤2^64) (j : Fin n) :
    outputPrefix memory base n (fun j => values (basis 0 j)) (outputAddress base j.val)=
      BitVec.ofInt 64 (values (basis 0 j.val)) := outputPrefix_read memory base n j.val _ space j.isLt

theorem outputPrefix_firstRow_toInt (memory : Word → Word) (base n : Nat) (values : Heap)
    (space : base+8*n≤2^64) (j : Fin n) (bounded : |values (basis 0 j.val)|<(2:Int)^38) :
    (outputPrefix memory base n (fun j => values (basis 0 j)) (outputAddress base j.val)).toInt=values (basis 0 j.val) := by
  rw [outputPrefix_firstRow memory base n values space j]
  have bounds := abs_lt.mp bounded
  apply BitVec.toInt_ofInt_eq_self (by decide)
  · norm_num at bounds ⊢
    omega
  · norm_num at bounds ⊢
    omega

/-- A concrete coordinate's written word and outside-word frame determine its full memory effect. -/
theorem output_memory_of_frame (s t : State) (base j : Nat) (value : Int)
    (written : t.getMem (outputAddress base j)=BitVec.ofInt 64 value)
    (frame : ∀address,address≠outputAddress base j → t.getMem address=s.getMem address) :
    t.mem=writeOutput s.mem base j value := by
  funext address
  by_cases same : address=outputAddress base j
  · subst address
    simpa only [writeOutput,ite_true,MachineState.getMem] using written
  · simpa only [writeOutput,same,ite_false,MachineState.getMem] using frame address same

/-- The loop invariant advances after each actual output coordinate. -/
theorem output_memory_advance (s t : State) (memory : Word → Word) (base j : Nat) (entries : Nat → Int)
    (before : s.mem=outputPrefix memory base j entries)
    (written : t.getMem (outputAddress base j)=BitVec.ofInt 64 (entries j))
    (frame : ∀address,address≠outputAddress base j → t.getMem address=s.getMem address) :
    t.mem=outputPrefix memory base (j+1) entries := by
  rw [output_memory_of_frame s t base j (entries j) written frame,before,outputPrefix_succ]

theorem input_realizes_advance (s : State) (heap : Nat) (entries : Nat → Nat → Int) (values : Heap) (i j : Nat)
    (realizes : Realizes s heap (CellHeap64.assign (inputRow entries i j values) (basis i j) (entries i j))) :
    Realizes s heap (inputRow entries i (j+1) values) := by
  rw [inputRow_succ]
  exact realizes

theorem input_realizes_row (s : State) (heap : Nat) (entries : Nat → Nat → Int) (values : Heap) (n i : Nat)
    (realizes : Realizes s heap (inputRow entries i n (inputRows entries n i values))) :
    Realizes s heap (inputRows entries n (i+1) values) := by
  rw [inputRows_succ]
  exact realizes

end HermiteSVP.Lll.CellIo64
