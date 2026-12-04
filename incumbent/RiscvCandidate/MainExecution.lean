import RiscvCandidate.BaselineAlgorithm
import RiscvCandidate.LLLInitialization
import RiscvCandidate.ProgramCost
import RiscvCandidate.ProgramCopySpec
import RiscvCandidate.ProgramAddSubFrame
import RiscvCandidate.LimbCapacity

/-!
Memory invariants for the exact RV64 LLL image. Each integer is represented by
canonical sign/length/limb cells at the addresses used by Program.code. These
relations connect machine memory to the already verified native integer LLL.
The execution refinement is composed from concrete primitive-call proofs.
-/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout Hex.Internal ProgramNormalize
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def indexedSlot (base index : Nat) : BitVec 64 := BitVec.ofNat 64 (base+4096*index)
def matrixSlot (base row col : Nat) : BitVec 64 := indexedSlot base (8*row+col)
def basisSlot (row col : Nat) : BitVec 64 := matrixSlot Program.basisBase row col
def coefficientSlot (row col : Nat) : BitVec 64 := matrixSlot Program.coefficientsBase row col
def gramSlot (row col : Nat) : BitVec 64 := matrixSlot Program.gramBase row col
def determinantSlot (index : Nat) : BitVec 64 := indexedSlot Program.determinantsBase index
def temporarySlot (index : Nat) : BitVec 64 := indexedSlot Program.temporaryBase index

def StoresInt (state : State) (address : BitVec 64) (value : Int) : Prop :=
  ∃ negative digits,Stores state address negative digits ∧ signedLimbValue negative digits=value

/-- Equality on the whole slot implies equality on its canonical representation. -/
def SlotMemoryEq (start finish : State) (address : BitVec 64) : Prop :=
  ∀ offset<4096,finish.getMem (wordAddress address offset)=start.getMem (wordAddress address offset)

theorem StoresInt.frame {start finish : State} {address : BitVec 64} {value : Int}
    (stored : StoresInt start address value) (frame : SlotMemoryEq start finish address) :
    StoresInt finish address value := by
  obtain ⟨negative,digits,stored,equality⟩:=stored
  refine ⟨negative,digits,?_,equality⟩
  have sign : finish.getMem address=start.getMem address := by simpa [wordAddress] using frame 0 (by decide)
  have length : finish.getMem (address+8#64)=start.getMem (address+8#64) := frame 8 (by decide)
  refine ⟨sign.trans stored.1,length.trans stored.2.1,stored.2.2.1,stored.2.2.2.1,
    stored.2.2.2.2.1,stored.2.2.2.2.2.1,?_⟩
  intro i
  exact (frame (16+8*i.val) (by have h:=stored.2.2.1;change digits.length ≤ 256 at h;omega)).trans
    (stored.2.2.2.2.2.2 i)

theorem StoresInt.length_bound {state : State} {address : BitVec 64} {value : Int}
    (stored : StoresInt state address value) (bits : Nat) (bound : value.natAbs ≤ 2^bits) :
    ∃ negative digits,Stores state address negative digits ∧ signedLimbValue negative digits=value ∧
      digits.length ≤ bits/32+1 := by
  obtain ⟨negative,digits,stored,equality⟩:=stored
  exact ⟨negative,digits,stored,equality,LimbCapacity.stored_length_le state address negative digits bits stored
    (by rw [equality];exact bound)⟩

theorem indexedSlot_safe (base index : Nat) (aligned : base%8=0)
    (bounded : base+4096*(index+1) ≤ 2^36) : SlotSafe (indexedSlot base index) := by
  have small : base+4096*index<2^64 := by nlinarith
  simp only [SlotSafe,RegionSafe,indexedSlot,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  constructor
  · simp [Nat.add_mod,aligned,Nat.mul_mod]
  · change base+4096*index+4096 ≤ 2^36
    nlinarith

theorem indexedSlot_toNat (base index : Nat)
    (bounded : base+4096*(index+1) ≤ 2^36) : (indexedSlot base index).toNat=base+4096*index := by
  simp only [indexedSlot,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by nlinarith)]

theorem indexedSlot_disjoint (base first second : Nat)
    (left : base+4096*(first+1) ≤ 2^36) (right : base+4096*(second+1) ≤ 2^36)
    (different : first≠second) : SlotsDisjoint (indexedSlot base first) (indexedSlot base second) := by
  unfold SlotsDisjoint RegionsDisjoint
  rw [indexedSlot_toNat _ _ left,indexedSlot_toNat _ _ right]
  change base+4096*first+4096 ≤ base+4096*second ∨ base+4096*second+4096 ≤ base+4096*first
  omega

theorem matrixSlot_safe (base row col : Nat) (aligned : base%8=0)
    (baseBound : base ≤ Program.temporaryBase) (rowBound : row<8) (colBound : col<8) :
    SlotSafe (matrixSlot base row col) := by
  apply indexedSlot_safe _ _ aligned
  unfold Program.temporaryBase at baseBound
  omega

theorem matrixSlot_disjoint (base r c r' c' : Nat) (baseBound : base ≤ Program.temporaryBase)
    (rBound : r<8) (cBound : c<8) (rBound' : r'<8) (cBound' : c'<8)
    (different : r≠r' ∨ c≠c') : SlotsDisjoint (matrixSlot base r c) (matrixSlot base r' c') := by
  apply indexedSlot_disjoint
  · unfold Program.temporaryBase at baseBound;omega
  · unfold Program.temporaryBase at baseBound;omega
  · rcases different with h | h <;> omega

def BasisStored {n : Nat} (state : State) (basis : Hex.Matrix Int n n) : Prop :=
  ∀ i j : Fin n,StoresInt state (basisSlot i.val j.val) ((basis.getRow i).get j)

def GramStored {n : Nat} (state : State) (gram : Hex.Matrix Int n n) : Prop :=
  ∀ i j : Fin n,StoresInt state (gramSlot i.val j.val) ((gram.getRow i).get j)

/-- Native LLL only reads coefficients on or below the diagonal. The image
records exactly these cells; no assumption is made about unused upper cells. -/
def CoefficientsStored {n : Nat} (state : State) (native : LLLState n n) : Prop :=
  ∀ i j : Fin n,j.val ≤ i.val  → 
    StoresInt state (coefficientSlot i.val j.val) ((native.ν.getRow i).get j)

def DeterminantsStored {n : Nat} (state : State) (native : LLLState n n) : Prop :=
  ∀ i : Fin (n+1),StoresInt state (determinantSlot i.val) (native.d.get i)

/-- During the LLL loop each basis coordinate is kept as one signed 64-bit word at
offset 0 of its slot. -/
def ShadowStored {n : Nat} (state : State) (basis : Hex.Matrix Int n n) : Prop :=
  ∀ i j : Fin n,state.getMem (basisSlot i.val j.val) = BitVec.ofInt 64 ((basis.getRow i).get j)

theorem shadow_of_frame {a b : State} {address : BitVec 64} (frame : SlotMemoryEq a b address) :
    b.getMem address = a.getMem address := by
  simpa [wordAddress] using frame 0 (by decide)

/-- The square of every leading determinant `d_i` (`i < n`) is cached in work slot `210+i`. -/
def SquaresStored {n : Nat} (state : State) (native : LLLState n n) : Prop :=
  ∀ i : Fin n, StoresInt state (indexedSlot Program.basisBase (210+i.val))
    ((native.d.get ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩ : Int) * (native.d.get ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩ : Int))

/-- Loop-time native state: shadow basis words, canonical coefficients, determinants and
the cached squares of the determinants. -/
structure NativeStored {n : Nat} (state : State) (native : LLLState n n) : Prop where
  basis : ShadowStored state native.b
  coefficients : CoefficientsStored state native
  determinants : DeterminantsStored state native
  squares : SquaresStored state native

/-- Initialization-time native state with the canonical basis representation. -/
structure NativeStoredC {n : Nat} (state : State) (native : LLLState n n) : Prop where
  basis : BasisStored state native.b
  coefficients : CoefficientsStored state native
  determinants : DeterminantsStored state native

/-- Initialization after the last column is copied matches native LLL exactly. -/
theorem eliminationStored_eq_native {n : Nat} (state : State) (basis : Hex.Matrix Int n n)
    (stored : NativeStoredC state (eliminationInitialState basis)) :
    NativeStoredC state (LLLState.ofBasis basis) := by
  rwa [eliminationInitialState_eq] at stored

/-- Partial column-recording invariant at the start of elimination step k. -/
structure EliminationStored {n : Nat} (state : State) (basis : Hex.Matrix Int n n) (k : Nat) : Prop where
  basis_mem : BasisStored state basis
  gram : GramStored state (Hex.Matrix.noPivotLoop k
    (Hex.Matrix.noPivotInitialState (Hex.Matrix.gramMatrix basis))).matrix
  coefficients : ∀ i j : Fin n,j.val<k  →  j.val ≤ i.val  → 
    StoresInt state (coefficientSlot i.val j.val) (((LLLState.ofBasis basis).ν.getRow i).get j)
  determinants : ∀ i : Fin (n+1),i.val ≤ k  → 
    StoresInt state (determinantSlot i.val) ((LLLState.ofBasis basis).d.get i)

/-- The exact coefficient value needed by one initialization copy call. -/
theorem EliminationStored.column {n : Nat} {state : State} {basis : Hex.Matrix Int n n} {k : Nat}
    (stored : EliminationStored state basis k) (independent : basis.independent)
    (hk : k<n) (i : Fin n) (hki : k ≤ i.val) :
    StoresInt state (gramSlot i.val k) (((LLLState.ofBasis basis).ν.getRow i).get ⟨k,hk⟩) := by
  have entry:=stored.gram i ⟨k,hk⟩
  have equality:=elimination_column_eq basis independent ⟨k,hk⟩ i hki
  change ((Hex.Matrix.noPivotLoop k (Hex.Matrix.noPivotInitialState (Hex.Matrix.gramMatrix basis))).matrix.getRow i).get ⟨k,hk⟩ = _ at equality
  rwa [equality] at entry

def entryInstructions (one : Bool) : List Instr :=
  [.ADDI .x5 .x0 1,.BEQ .x12 .x5 8] ++ (if one then [] else [.JAL .x0 24])
def entryEnd (state : State) (one : Bool) : State := (entryInstructions one).foldl execInstrBr state

theorem run_entry (state : State) (one : Bool) (pc : state.pc=4096#64)
    (dimension : (state.getReg .x12=1#64) ↔ one=true) :
    Runs Program.image state (entryEnd state one)
      (entryInstructions one).length (entryInstructions one).length := by
  have raw : (state.regs .x12=1#64) ↔ one=true := dimension
  apply run_path (entryInstructions one) (if one then [0,1] else [0,1,2]) state (by cases one <;> rfl)
  · intro i;cases one <;> fin_cases i <;> rfl
  · intro i;cases one <;> fin_cases i <;>
      simp_all [entryInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,signExtend12]
  · intro i;cases one <;> fin_cases i <;> simp
  · intro i;cases one <;> fin_cases i <;> rfl
  · intro i;cases one <;> fin_cases i <;> rfl

theorem entryEnd_fields (state : State) (one : Bool) (pc : state.pc=4096#64)
    (dimension : (state.getReg .x12=1#64) ↔ one=true) :
    (entryEnd state one).pc=BitVec.ofNat 64 (4096+4*(if one then 3 else 8)) ∧
    (∀ address,(entryEnd state one).getMem address=state.getMem address) ∧
    (∀ (reg : Reg),reg≠.x5 → (entryEnd state one).getReg reg=state.getReg reg) := by
  have raw : (state.regs .x12=1#64) ↔ one=true := dimension
  cases one <;> simp_all [entryEnd,entryInstructions,execInstrBr,MachineState.getReg,
    MachineState.setReg,MachineState.setPC,MachineState.getMem,signExtend12,signExtend13,signExtend21] <;>
    intro reg h5 <;> cases reg <;> simp_all

def stackInstructions : List Instr := [.LUI .x2 12288,.ADDI .x18 .x12 0]
def stackEnd (state : State) : State := stackInstructions.foldl execInstrBr state

theorem run_stack (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*8)) :
    Runs Program.image state (stackEnd state) 2 2 := by
  apply run_path stackInstructions [8,9] state rfl
  · intro i;fin_cases i <;> rfl
  · intro i;fin_cases i <;> simp [stackInstructions,execInstrBr,MachineState.setPC,pc]
  · intro i;fin_cases i <;> decide
  · intro i;fin_cases i <;> rfl
  · intro i;fin_cases i <;> rfl

theorem stackEnd_fields (state : State) :
    (stackEnd state).pc=state.pc+8#64 ∧
    (stackEnd state).getReg .x2=BitVec.ofNat 64 Program.stackTop ∧
    (stackEnd state).getReg .x18=state.getReg .x12 ∧
    (∀ address,(stackEnd state).getMem address=state.getMem address) ∧
    (∀ (reg : Reg),reg≠.x2 → reg≠.x18 → (stackEnd state).getReg reg=state.getReg reg) := by
  simp [stackEnd,stackInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setPC,MachineState.getMem,signExtend12,Program.stackTop,BitVec.add_assoc]
  intro reg h2 h18;cases reg <;> simp_all

def initialConstant (index : Fin 4) : Nat := [1,2,77,96][index.val]'(by have h:=index.isLt;simpa using h)
def constantSetupInstructions (index : Fin 4) : List Instr :=
  [.LUI .x10 (BitVec.ofNat 20 (538+index.val)),.ADDI .x11 .x0 (BitVec.ofNat 12 (initialConstant index)),
   .JAL .x1 (BitVec.ofNat 21 (4*(534-(12+3*index.val))))]
def constantSetupEnd (state : State) (index : Fin 4) : State :=
  (constantSetupInstructions index).foldl execInstrBr state

theorem run_constantSetup (state : State) (index : Fin 4)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*(10+3*index.val))) :
    Runs Program.image state (constantSetupEnd state index) 3 3 := by
  apply run_path (constantSetupInstructions index)
    [10+3*index.val,11+3*index.val,12+3*index.val] state rfl
  · intro i;fin_cases index <;> fin_cases i <;> rfl
  · intro i;fin_cases index <;> fin_cases i <;>
      simp [constantSetupInstructions,execInstrBr,MachineState.setPC,pc]
  · intro i;fin_cases index <;> fin_cases i <;> simp
  · intro i;fin_cases index <;> fin_cases i <;> rfl
  · intro i;fin_cases index <;> fin_cases i <;> rfl

theorem constantSetupEnd_fields (state : State) (index : Fin 4)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*(10+3*index.val))) :
    (constantSetupEnd state index).pc=BitVec.ofNat 64 (4096+4*534) ∧
    (constantSetupEnd state index).getReg .x1=BitVec.ofNat 64 (4096+4*(13+3*index.val)) ∧
    (constantSetupEnd state index).getReg .x10=temporarySlot (26+index.val) ∧
    (constantSetupEnd state index).getReg .x11=BitVec.ofNat 64 (initialConstant index) ∧
    (∀ address,(constantSetupEnd state index).getMem address=state.getMem address) ∧
    (∀ (reg : Reg),reg≠.x1 → reg≠.x10 → reg≠.x11 →
      (constantSetupEnd state index).getReg reg=state.getReg reg) := by
  fin_cases index <;>
    simp [constantSetupEnd,constantSetupInstructions,initialConstant,temporarySlot,indexedSlot,
      Program.temporaryBase,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,
      MachineState.getMem,signExtend12,signExtend21,pc] <;>
    intro reg h1 h10 h11 <;> cases reg <;> simp_all

end HermiteSVP.RiscvCandidate.MainExecution
