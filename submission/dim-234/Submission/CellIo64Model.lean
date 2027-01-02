import Submission.CellIo64Geometry
import Submission.CellStaging64
import Submission.NativeInput
import InputLayout

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace HermiteSVP.Lll.CellIo64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 CellStaging64

def inputRow (entries : Nat → Nat → Int) (i count : Nat) (heap : Heap) : Heap :=
  (List.range count).foldl (fun values j => CellHeap64.assign values (basis i j) (entries i j)) heap
def inputRows (entries : Nat → Nat → Int) (n count : Nat) (heap : Heap) : Heap :=
  (List.range count).foldl (fun values i => inputRow entries i n values) heap
def inputWideAddress (base n limbs i j k : Nat) : Word :=
  BitVec.ofNat 64 (base+8*(1+(n*j+i)*limbs+k))
def inputValues (initial : State) (base n limbs : Nat) (i j : Nat) : Int :=
  decodeSigned limbs (fun k => initial.getMem (inputWideAddress base n limbs i j k))

theorem decode_congr (limbs : Nat) (f g : Nat → Word) (same : ∀k<limbs,f k=g k) :
    decodeSigned limbs f=decodeSigned limbs g := by
  induction limbs generalizing f g with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rw [decodeSigned,decodeSigned,same 0 (by decide)]
    | succ n =>
      rw [decodeSigned,decodeSigned,same 0 (by omega)]
      exact congrArg (fun z => (g 0).toNat+(2:Int)^64*z) (ih (fun k => f (k+1)) (fun k => g (k+1))
        (fun k hk => same (k+1) (by omega)))

theorem inputValues_congr (s t : State) (base n limbs i j : Nat)
    (same : ∀k<limbs,s.getMem (inputWideAddress base n limbs i j k)=t.getMem (inputWideAddress base n limbs i j k)) :
    inputValues s base n limbs i j=inputValues t base n limbs i j :=
  decode_congr limbs _ _ same

theorem inputRow_succ (entries : Nat → Nat → Int) (i count : Nat) (heap : Heap) :
    inputRow entries i (count+1) heap=CellHeap64.assign (inputRow entries i count heap) (basis i count) (entries i count) := by
  simp only [inputRow,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem inputRow_basis (entries : Nat → Nat → Int) (row count i j : Nat) (heap : Heap)
    (small : count≤1024) (column : j<1024) :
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
    (small : n≤1024) (column : j<1024) :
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

theorem inputRows_stores {n : Nat} (entries : Nat → Nat → Int) (heap : Heap) (small : n≤1024)
    (matrix : Hex.Matrix Int n n) (values : ∀i j : Fin n,entries i.val j.val=(matrix.row i)[j]) :
    Initializer64.StoresBasis (CellPlan64.project (inputRows entries n n heap)) matrix := by
  intro i j
  change inputRows entries n n heap (basis i.val j.val)=_
  rw [inputRows_basis entries n n i.val j.val heap small (by omega),if_pos ⟨i.isLt,j.isLt⟩]
  exact values i j

theorem inputValues_encoded {n : Nat} (initial : State) (base limbs : Nat) (matrix : Hex.Matrix Int n n)
    (encoded : ∀i j : Fin n,∀k<limbs,initial.getMem (inputWideAddress base n limbs i.val j.val k)=
      signedLimb ((matrix.row i)[j]) k)
    (positive : 0<limbs) (bounded : ∀i j:Fin n,-(2:Int)^(64*limbs-1) ≤ (matrix.row i)[j] ∧
      (matrix.row i)[j] < (2:Int)^(64*limbs-1)) (i j : Fin n) :
    inputValues initial base n limbs i.val j.val=(matrix.row i)[j] :=
  (decode_congr limbs _ _ (encoded i j)).trans
    (decodeSigned_signedLimb positive _ (bounded i j).1 (bounded i j).2)

/-- The generated column-major input loads produce the native row matrix exactly. -/
theorem inputRows_encoded_stores {n : Nat} (initial : State) (base limbs : Nat) (values : Heap) (small : n≤1024)
    (matrix : Hex.Matrix Int n n)
    (encoded : ∀i j : Fin n,∀k<limbs,initial.getMem (inputWideAddress base n limbs i.val j.val k)=
      signedLimb ((matrix.row i)[j]) k)
    (positive : 0<limbs) (bounded : ∀i j:Fin n,-(2:Int)^(64*limbs-1) ≤ (matrix.row i)[j] ∧
      (matrix.row i)[j] < (2:Int)^(64*limbs-1)) :
    Initializer64.StoresBasis (CellPlan64.project (inputRows (inputValues initial base n limbs) n n values)) matrix :=
  inputRows_stores _ values small matrix (inputValues_encoded initial base limbs matrix encoded positive bounded)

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
