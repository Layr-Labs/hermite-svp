import Submission.CellCallChain64
import Submission.CellImage64Calls
import Submission.CellImage64Tests
import Submission.CellOperand64Values

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellController64Calls
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellControl64
open CellMachineCall64 CellCallChain64 CellImage64 CellOperand64Values

def stage : List Call := [call_1045, call_1073]
def stagePlan (k l : Nat) : List CellPlan64.Call := [.copy ⟨.activeBasis,l⟩ ⟨.basis,1024*k+l⟩,
    .copy ⟨.activeNu,l⟩ ⟨.nu,1024*k+l⟩]
theorem stage_span : span stage=56 := rfl
theorem stage_sites : Sites image 1018 stage :=
  ⟨call_1045_site,⟨call_1073_site,True.intro⟩⟩

theorem stage_concrete (s : State) (heap : Nat) (k l : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (kSmall : k<1024)
    (lSmall : l<1024)
    (stored_k : s.getMem (slotAddress heap 3)=BitVec.ofNat 64 k)
    (stored_l : s.getMem (slotAddress heap 7)=BitVec.ofNat 64 l)
    : physicalCalls stage s=stagePlan k l := by
  have value_k := control_zero ⟨3,by decide⟩ s heap k base stored_k
  have value_l := control_zero ⟨7,by decide⟩ s heap l base stored_l
  have op0 : (⟨.activeBasis,.scalar (.control ⟨7,by decide⟩ 0)⟩ : Operand).cell s=⟨.activeBasis,l⟩ := by
    exact scalar_cell .activeBasis (.control ⟨7,by decide⟩ 0) s l (by omega) value_l
  have op1 : (⟨.basis,.matrix (.control ⟨3,by decide⟩ 0) (.control ⟨7,by decide⟩ 0)⟩ : Operand).cell s=⟨.basis,1024*k+l⟩ := by
    apply matrix_cell .basis (.control ⟨3,by decide⟩ 0) (.control ⟨7,by decide⟩ 0) s k l (by omega) (by omega)
    · exact value_k
    · exact value_l
  have op2 : (⟨.activeNu,.scalar (.control ⟨7,by decide⟩ 0)⟩ : Operand).cell s=⟨.activeNu,l⟩ := by
    exact scalar_cell .activeNu (.control ⟨7,by decide⟩ 0) s l (by omega) value_l
  have op3 : (⟨.nu,.matrix (.control ⟨3,by decide⟩ 0) (.control ⟨7,by decide⟩ 0)⟩ : Operand).cell s=⟨.nu,1024*k+l⟩ := by
    apply matrix_cell .nu (.control ⟨3,by decide⟩ 0) (.control ⟨7,by decide⟩ 0) s k l (by omega) (by omega)
    · exact value_k
    · exact value_l
  simp only [stage,stagePlan,physicalCalls,List.map_cons,List.map_nil,call_1045,call_1073,Call.concrete,op0,op1,op2,op3]

def guard : List Call := [call_1127, call_1152, call_1165, call_1202]
def guardPlan (j : Nat) : List CellPlan64.Call := [.add ⟨.wide,0⟩ ⟨.activeNu,j⟩ ⟨.activeNu,j⟩,
    .copy ⟨.wide,1⟩ ⟨.wide,0⟩,
    .abs ⟨.wide,1⟩,
    .sub ⟨.wide,2⟩ ⟨.determinant,(j+1)⟩ ⟨.wide,1⟩]
theorem guard_span : span guard=112 := rfl
theorem guard_sites : Sites image 1091 guard :=
  ⟨call_1127_site,⟨call_1152_site,⟨call_1165_site,⟨call_1202_site,True.intro⟩⟩⟩⟩

theorem guard_concrete (s : State) (heap : Nat) (j : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (jSmall : j<1024)
    (stored_j : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j)
    (stored_j1 : s.getMem (slotAddress heap 12)=BitVec.ofNat 64 (j+1))
    : physicalCalls guard s=guardPlan j := by
  have value_j := control_zero ⟨5,by decide⟩ s heap j base stored_j
  have value_j1 := control_zero ⟨12,by decide⟩ s heap (j+1) base stored_j1
  have op0 : (⟨.wide,.scalar (.literal (0))⟩ : Operand).cell s=⟨.wide,0⟩ := by
    exact literal_cell .wide 0 (by decide) s
  have op1 : (⟨.activeNu,.scalar (.control ⟨5,by decide⟩ 0)⟩ : Operand).cell s=⟨.activeNu,j⟩ := by
    exact scalar_cell .activeNu (.control ⟨5,by decide⟩ 0) s j (by omega) value_j
  have op2 : (⟨.wide,.scalar (.literal (1))⟩ : Operand).cell s=⟨.wide,1⟩ := by
    exact literal_cell .wide 1 (by decide) s
  have op3 : (⟨.wide,.scalar (.literal (2))⟩ : Operand).cell s=⟨.wide,2⟩ := by
    exact literal_cell .wide 2 (by decide) s
  have op4 : (⟨.determinant,.scalar (.control ⟨12,by decide⟩ 0)⟩ : Operand).cell s=⟨.determinant,(j+1)⟩ := by
    exact scalar_cell .determinant (.control ⟨12,by decide⟩ 0) s (j+1) (by omega) value_j1
  simp only [guard,guardPlan,physicalCalls,List.map_cons,List.map_nil,call_1127,call_1152,call_1165,call_1202,Call.concrete,op0,op1,op2,op3,op4]

def quotient : List Call := [call_1260, call_1297, call_1335, call_1360]
def quotientPlan (j : Nat) : List CellPlan64.Call := [.add ⟨.wide,1⟩ ⟨.wide,0⟩ ⟨.determinant,(j+1)⟩,
    .add ⟨.wide,2⟩ ⟨.determinant,(j+1)⟩ ⟨.determinant,(j+1)⟩,
    .floor ⟨.wide,3⟩ ⟨.wide,1⟩ ⟨.wide,2⟩,
    .copy ⟨.quotient,0⟩ ⟨.wide,3⟩]
theorem quotient_span : span quotient=137 := rfl
theorem quotient_sites : Sites image 1224 quotient :=
  ⟨call_1260_site,⟨call_1297_site,⟨call_1335_site,⟨call_1360_site,True.intro⟩⟩⟩⟩

theorem quotient_concrete (s : State) (heap : Nat) (j : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (jSmall : j<1024)
    (stored_j1 : s.getMem (slotAddress heap 12)=BitVec.ofNat 64 (j+1))
    : physicalCalls quotient s=quotientPlan j := by
  have value_j1 := control_zero ⟨12,by decide⟩ s heap (j+1) base stored_j1
  have op0 : (⟨.wide,.scalar (.literal (1))⟩ : Operand).cell s=⟨.wide,1⟩ := by
    exact literal_cell .wide 1 (by decide) s
  have op1 : (⟨.wide,.scalar (.literal (0))⟩ : Operand).cell s=⟨.wide,0⟩ := by
    exact literal_cell .wide 0 (by decide) s
  have op2 : (⟨.determinant,.scalar (.control ⟨12,by decide⟩ 0)⟩ : Operand).cell s=⟨.determinant,(j+1)⟩ := by
    exact scalar_cell .determinant (.control ⟨12,by decide⟩ 0) s (j+1) (by omega) value_j1
  have op3 : (⟨.wide,.scalar (.literal (2))⟩ : Operand).cell s=⟨.wide,2⟩ := by
    exact literal_cell .wide 2 (by decide) s
  have op4 : (⟨.wide,.scalar (.literal (3))⟩ : Operand).cell s=⟨.wide,3⟩ := by
    exact literal_cell .wide 3 (by decide) s
  have op5 : (⟨.quotient,.scalar (.literal (0))⟩ : Operand).cell s=⟨.quotient,0⟩ := by
    exact literal_cell .quotient 0 (by decide) s
  simp only [quotient,quotientPlan,physicalCalls,List.map_cons,List.map_nil,call_1260,call_1297,call_1335,call_1360,Call.concrete,op0,op1,op2,op3,op4,op5]

def basisStep : List Call := [call_1406, call_1443, call_1468]
def basisStepPlan (j l : Nat) : List CellPlan64.Call := [.mul ⟨.wide,0⟩ ⟨.quotient,0⟩ ⟨.basis,1024*j+l⟩,
    .sub ⟨.wide,1⟩ ⟨.activeBasis,l⟩ ⟨.wide,0⟩,
    .copy ⟨.activeBasis,l⟩ ⟨.wide,1⟩]
theorem basisStep_span : span basisStep=102 := rfl
theorem basisStep_sites : Sites image 1367 basisStep :=
  ⟨call_1406_site,⟨call_1443_site,⟨call_1468_site,True.intro⟩⟩⟩

theorem basisStep_concrete (s : State) (heap : Nat) (j l : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (jSmall : j<1024)
    (lSmall : l<1024)
    (stored_j : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j)
    (stored_l : s.getMem (slotAddress heap 7)=BitVec.ofNat 64 l)
    : physicalCalls basisStep s=basisStepPlan j l := by
  have value_j := control_zero ⟨5,by decide⟩ s heap j base stored_j
  have value_l := control_zero ⟨7,by decide⟩ s heap l base stored_l
  have op0 : (⟨.wide,.scalar (.literal (0))⟩ : Operand).cell s=⟨.wide,0⟩ := by
    exact literal_cell .wide 0 (by decide) s
  have op1 : (⟨.quotient,.scalar (.literal (0))⟩ : Operand).cell s=⟨.quotient,0⟩ := by
    exact literal_cell .quotient 0 (by decide) s
  have op2 : (⟨.basis,.matrix (.control ⟨5,by decide⟩ 0) (.control ⟨7,by decide⟩ 0)⟩ : Operand).cell s=⟨.basis,1024*j+l⟩ := by
    apply matrix_cell .basis (.control ⟨5,by decide⟩ 0) (.control ⟨7,by decide⟩ 0) s j l (by omega) (by omega)
    · exact value_j
    · exact value_l
  have op3 : (⟨.wide,.scalar (.literal (1))⟩ : Operand).cell s=⟨.wide,1⟩ := by
    exact literal_cell .wide 1 (by decide) s
  have op4 : (⟨.activeBasis,.scalar (.control ⟨7,by decide⟩ 0)⟩ : Operand).cell s=⟨.activeBasis,l⟩ := by
    exact scalar_cell .activeBasis (.control ⟨7,by decide⟩ 0) s l (by omega) value_l
  simp only [basisStep,basisStepPlan,physicalCalls,List.map_cons,List.map_nil,call_1406,call_1443,call_1468,Call.concrete,op0,op1,op2,op3,op4]

def nuStep : List Call := [call_1518, call_1555, call_1580]
def nuStepPlan (j l : Nat) : List CellPlan64.Call := [.mul ⟨.wide,0⟩ ⟨.quotient,0⟩ ⟨.nu,1024*j+l⟩,
    .sub ⟨.wide,1⟩ ⟨.activeNu,l⟩ ⟨.wide,0⟩,
    .copy ⟨.activeNu,l⟩ ⟨.wide,1⟩]
theorem nuStep_span : span nuStep=102 := rfl
theorem nuStep_sites : Sites image 1479 nuStep :=
  ⟨call_1518_site,⟨call_1555_site,⟨call_1580_site,True.intro⟩⟩⟩

theorem nuStep_concrete (s : State) (heap : Nat) (j l : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (jSmall : j<1024)
    (lSmall : l<1024)
    (stored_j : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j)
    (stored_l : s.getMem (slotAddress heap 7)=BitVec.ofNat 64 l)
    : physicalCalls nuStep s=nuStepPlan j l := by
  have value_j := control_zero ⟨5,by decide⟩ s heap j base stored_j
  have value_l := control_zero ⟨7,by decide⟩ s heap l base stored_l
  have op0 : (⟨.wide,.scalar (.literal (0))⟩ : Operand).cell s=⟨.wide,0⟩ := by
    exact literal_cell .wide 0 (by decide) s
  have op1 : (⟨.quotient,.scalar (.literal (0))⟩ : Operand).cell s=⟨.quotient,0⟩ := by
    exact literal_cell .quotient 0 (by decide) s
  have op2 : (⟨.nu,.matrix (.control ⟨5,by decide⟩ 0) (.control ⟨7,by decide⟩ 0)⟩ : Operand).cell s=⟨.nu,1024*j+l⟩ := by
    apply matrix_cell .nu (.control ⟨5,by decide⟩ 0) (.control ⟨7,by decide⟩ 0) s j l (by omega) (by omega)
    · exact value_j
    · exact value_l
  have op3 : (⟨.wide,.scalar (.literal (1))⟩ : Operand).cell s=⟨.wide,1⟩ := by
    exact literal_cell .wide 1 (by decide) s
  have op4 : (⟨.activeNu,.scalar (.control ⟨7,by decide⟩ 0)⟩ : Operand).cell s=⟨.activeNu,l⟩ := by
    exact scalar_cell .activeNu (.control ⟨7,by decide⟩ 0) s l (by omega) value_l
  simp only [nuStep,nuStepPlan,physicalCalls,List.map_cons,List.map_nil,call_1518,call_1555,call_1580,Call.concrete,op0,op1,op2,op3,op4]

def pivot : List Call := [call_1621, call_1658, call_1683]
def pivotPlan (j : Nat) : List CellPlan64.Call := [.mul ⟨.wide,0⟩ ⟨.quotient,0⟩ ⟨.determinant,(j+1)⟩,
    .sub ⟨.wide,1⟩ ⟨.activeNu,j⟩ ⟨.wide,0⟩,
    .copy ⟨.activeNu,j⟩ ⟨.wide,1⟩]
theorem pivot_span : span pivot=99 := rfl
theorem pivot_sites : Sites image 1585 pivot :=
  ⟨call_1621_site,⟨call_1658_site,⟨call_1683_site,True.intro⟩⟩⟩

theorem pivot_concrete (s : State) (heap : Nat) (j : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (jSmall : j<1024)
    (stored_j : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j)
    (stored_j1 : s.getMem (slotAddress heap 12)=BitVec.ofNat 64 (j+1))
    : physicalCalls pivot s=pivotPlan j := by
  have value_j := control_zero ⟨5,by decide⟩ s heap j base stored_j
  have value_j1 := control_zero ⟨12,by decide⟩ s heap (j+1) base stored_j1
  have op0 : (⟨.wide,.scalar (.literal (0))⟩ : Operand).cell s=⟨.wide,0⟩ := by
    exact literal_cell .wide 0 (by decide) s
  have op1 : (⟨.quotient,.scalar (.literal (0))⟩ : Operand).cell s=⟨.quotient,0⟩ := by
    exact literal_cell .quotient 0 (by decide) s
  have op2 : (⟨.determinant,.scalar (.control ⟨12,by decide⟩ 0)⟩ : Operand).cell s=⟨.determinant,(j+1)⟩ := by
    exact scalar_cell .determinant (.control ⟨12,by decide⟩ 0) s (j+1) (by omega) value_j1
  have op3 : (⟨.wide,.scalar (.literal (1))⟩ : Operand).cell s=⟨.wide,1⟩ := by
    exact literal_cell .wide 1 (by decide) s
  have op4 : (⟨.activeNu,.scalar (.control ⟨5,by decide⟩ 0)⟩ : Operand).cell s=⟨.activeNu,j⟩ := by
    exact scalar_cell .activeNu (.control ⟨5,by decide⟩ 0) s j (by omega) value_j
  simp only [pivot,pivotPlan,physicalCalls,List.map_cons,List.map_nil,call_1621,call_1658,call_1683,Call.concrete,op0,op1,op2,op3,op4]

def commit : List Call := [call_1721, call_1749]
def commitPlan (k l : Nat) : List CellPlan64.Call := [.copy ⟨.basis,1024*k+l⟩ ⟨.activeBasis,l⟩,
    .copy ⟨.nu,1024*k+l⟩ ⟨.activeNu,l⟩]
theorem commit_span : span commit=56 := rfl
theorem commit_sites : Sites image 1694 commit :=
  ⟨call_1721_site,⟨call_1749_site,True.intro⟩⟩

theorem commit_concrete (s : State) (heap : Nat) (k l : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (kSmall : k<1024)
    (lSmall : l<1024)
    (stored_k : s.getMem (slotAddress heap 3)=BitVec.ofNat 64 k)
    (stored_l : s.getMem (slotAddress heap 7)=BitVec.ofNat 64 l)
    : physicalCalls commit s=commitPlan k l := by
  have value_k := control_zero ⟨3,by decide⟩ s heap k base stored_k
  have value_l := control_zero ⟨7,by decide⟩ s heap l base stored_l
  have op0 : (⟨.basis,.matrix (.control ⟨3,by decide⟩ 0) (.control ⟨7,by decide⟩ 0)⟩ : Operand).cell s=⟨.basis,1024*k+l⟩ := by
    apply matrix_cell .basis (.control ⟨3,by decide⟩ 0) (.control ⟨7,by decide⟩ 0) s k l (by omega) (by omega)
    · exact value_k
    · exact value_l
  have op1 : (⟨.activeBasis,.scalar (.control ⟨7,by decide⟩ 0)⟩ : Operand).cell s=⟨.activeBasis,l⟩ := by
    exact scalar_cell .activeBasis (.control ⟨7,by decide⟩ 0) s l (by omega) value_l
  have op2 : (⟨.nu,.matrix (.control ⟨3,by decide⟩ 0) (.control ⟨7,by decide⟩ 0)⟩ : Operand).cell s=⟨.nu,1024*k+l⟩ := by
    apply matrix_cell .nu (.control ⟨3,by decide⟩ 0) (.control ⟨7,by decide⟩ 0) s k l (by omega) (by omega)
    · exact value_k
    · exact value_l
  have op3 : (⟨.activeNu,.scalar (.control ⟨7,by decide⟩ 0)⟩ : Operand).cell s=⟨.activeNu,l⟩ := by
    exact scalar_cell .activeNu (.control ⟨7,by decide⟩ 0) s l (by omega) value_l
  simp only [commit,commitPlan,physicalCalls,List.map_cons,List.map_nil,call_1721,call_1749,Call.concrete,op0,op1,op2,op3]

def lovasz : List Call := [call_1790, call_1833, call_1870, call_1907, call_1944, call_1981, call_2018, call_2055]
def lovaszPlan (k : Nat) : List CellPlan64.Call := [.mul ⟨.wide,0⟩ ⟨.determinant,(k+1)⟩ ⟨.determinant,(k-1)⟩,
    .mul ⟨.wide,1⟩ ⟨.nu,1024*k+(k-1)⟩ ⟨.nu,1024*k+(k-1)⟩,
    .add ⟨.wide,2⟩ ⟨.wide,0⟩ ⟨.wide,1⟩,
    .add ⟨.wide,0⟩ ⟨.wide,2⟩ ⟨.wide,2⟩,
    .mul ⟨.wide,1⟩ ⟨.wide,0⟩ ⟨.constant,2⟩,
    .mul ⟨.wide,0⟩ ⟨.determinant,k⟩ ⟨.determinant,k⟩,
    .mul ⟨.wide,2⟩ ⟨.wide,0⟩ ⟨.constant,3⟩,
    .sub ⟨.wide,3⟩ ⟨.wide,1⟩ ⟨.wide,2⟩]
theorem lovasz_span : span lovasz=302 := rfl
theorem lovasz_sites : Sites image 1754 lovasz :=
  ⟨call_1790_site,⟨call_1833_site,⟨call_1870_site,⟨call_1907_site,⟨call_1944_site,⟨call_1981_site,⟨call_2018_site,⟨call_2055_site,True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem lovasz_concrete (s : State) (heap : Nat) (k : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (kSmall : k<1024)
    (stored_k : s.getMem (slotAddress heap 3)=BitVec.ofNat 64 k)
    (stored_k1 : s.getMem (slotAddress heap 10)=BitVec.ofNat 64 (k+1))
    (stored_km1 : s.getMem (slotAddress heap 11)=BitVec.ofNat 64 (k-1))
    : physicalCalls lovasz s=lovaszPlan k := by
  have value_k := control_zero ⟨3,by decide⟩ s heap k base stored_k
  have value_k1 := control_zero ⟨10,by decide⟩ s heap (k+1) base stored_k1
  have value_km1 := control_zero ⟨11,by decide⟩ s heap (k-1) base stored_km1
  have op0 : (⟨.wide,.scalar (.literal (0))⟩ : Operand).cell s=⟨.wide,0⟩ := by
    exact literal_cell .wide 0 (by decide) s
  have op1 : (⟨.determinant,.scalar (.control ⟨10,by decide⟩ 0)⟩ : Operand).cell s=⟨.determinant,(k+1)⟩ := by
    exact scalar_cell .determinant (.control ⟨10,by decide⟩ 0) s (k+1) (by omega) value_k1
  have op2 : (⟨.determinant,.scalar (.control ⟨11,by decide⟩ 0)⟩ : Operand).cell s=⟨.determinant,(k-1)⟩ := by
    exact scalar_cell .determinant (.control ⟨11,by decide⟩ 0) s (k-1) (by omega) value_km1
  have op3 : (⟨.wide,.scalar (.literal (1))⟩ : Operand).cell s=⟨.wide,1⟩ := by
    exact literal_cell .wide 1 (by decide) s
  have op4 : (⟨.nu,.matrix (.control ⟨3,by decide⟩ 0) (.control ⟨11,by decide⟩ 0)⟩ : Operand).cell s=⟨.nu,1024*k+(k-1)⟩ := by
    apply matrix_cell .nu (.control ⟨3,by decide⟩ 0) (.control ⟨11,by decide⟩ 0) s k (k-1) (by omega) (by omega)
    · exact value_k
    · exact value_km1
  have op5 : (⟨.wide,.scalar (.literal (2))⟩ : Operand).cell s=⟨.wide,2⟩ := by
    exact literal_cell .wide 2 (by decide) s
  have op6 : (⟨.determinant,.scalar (.control ⟨3,by decide⟩ 0)⟩ : Operand).cell s=⟨.determinant,k⟩ := by
    exact scalar_cell .determinant (.control ⟨3,by decide⟩ 0) s k (by omega) value_k
  have op7 : (⟨.constant,.scalar (.literal (3))⟩ : Operand).cell s=⟨.constant,3⟩ := by
    exact literal_cell .constant 3 (by decide) s
  have op8 : (⟨.wide,.scalar (.literal (3))⟩ : Operand).cell s=⟨.wide,3⟩ := by
    exact literal_cell .wide 3 (by decide) s
  have op9 : (⟨.constant,.scalar (.literal (2))⟩ : Operand).cell s=⟨.constant,2⟩ := by
    exact literal_cell .constant 2 (by decide) s
  simp only [lovasz,lovaszPlan,physicalCalls,List.map_cons,List.map_nil,call_1790,call_1833,call_1870,call_1907,call_1944,call_1981,call_2018,call_2055,Call.concrete,op0,op1,op2,op3,op4,op5,op6,op7,op8,op9]

def swapPrepare : List Call := [call_2105, call_2130, call_2155, call_2183, call_2220, call_2257, call_2294, call_2332, call_2357]
def swapPreparePlan (k : Nat) : List CellPlan64.Call := [.copy ⟨.saved,0⟩ ⟨.determinant,(k-1)⟩,
    .copy ⟨.saved,1⟩ ⟨.determinant,k⟩,
    .copy ⟨.saved,2⟩ ⟨.determinant,(k+1)⟩,
    .copy ⟨.saved,3⟩ ⟨.nu,1024*k+(k-1)⟩,
    .mul ⟨.wide,0⟩ ⟨.saved,2⟩ ⟨.saved,0⟩,
    .mul ⟨.wide,1⟩ ⟨.saved,3⟩ ⟨.saved,3⟩,
    .add ⟨.wide,2⟩ ⟨.wide,0⟩ ⟨.wide,1⟩,
    .floor ⟨.wide,0⟩ ⟨.wide,2⟩ ⟨.saved,1⟩,
    .copy ⟨.saved,4⟩ ⟨.wide,0⟩]
theorem swapPrepare_span : span swapPrepare=277 := rfl
theorem swapPrepare_sites : Sites image 2081 swapPrepare :=
  ⟨call_2105_site,⟨call_2130_site,⟨call_2155_site,⟨call_2183_site,⟨call_2220_site,⟨call_2257_site,⟨call_2294_site,⟨call_2332_site,⟨call_2357_site,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem swapPrepare_concrete (s : State) (heap : Nat) (k : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (kSmall : k<1024)
    (stored_k : s.getMem (slotAddress heap 3)=BitVec.ofNat 64 k)
    (stored_k1 : s.getMem (slotAddress heap 10)=BitVec.ofNat 64 (k+1))
    (stored_km1 : s.getMem (slotAddress heap 11)=BitVec.ofNat 64 (k-1))
    : physicalCalls swapPrepare s=swapPreparePlan k := by
  have value_k := control_zero ⟨3,by decide⟩ s heap k base stored_k
  have value_k1 := control_zero ⟨10,by decide⟩ s heap (k+1) base stored_k1
  have value_km1 := control_zero ⟨11,by decide⟩ s heap (k-1) base stored_km1
  have op0 : (⟨.saved,.scalar (.literal (0))⟩ : Operand).cell s=⟨.saved,0⟩ := by
    exact literal_cell .saved 0 (by decide) s
  have op1 : (⟨.determinant,.scalar (.control ⟨11,by decide⟩ 0)⟩ : Operand).cell s=⟨.determinant,(k-1)⟩ := by
    exact scalar_cell .determinant (.control ⟨11,by decide⟩ 0) s (k-1) (by omega) value_km1
  have op2 : (⟨.saved,.scalar (.literal (1))⟩ : Operand).cell s=⟨.saved,1⟩ := by
    exact literal_cell .saved 1 (by decide) s
  have op3 : (⟨.determinant,.scalar (.control ⟨3,by decide⟩ 0)⟩ : Operand).cell s=⟨.determinant,k⟩ := by
    exact scalar_cell .determinant (.control ⟨3,by decide⟩ 0) s k (by omega) value_k
  have op4 : (⟨.saved,.scalar (.literal (2))⟩ : Operand).cell s=⟨.saved,2⟩ := by
    exact literal_cell .saved 2 (by decide) s
  have op5 : (⟨.determinant,.scalar (.control ⟨10,by decide⟩ 0)⟩ : Operand).cell s=⟨.determinant,(k+1)⟩ := by
    exact scalar_cell .determinant (.control ⟨10,by decide⟩ 0) s (k+1) (by omega) value_k1
  have op6 : (⟨.saved,.scalar (.literal (3))⟩ : Operand).cell s=⟨.saved,3⟩ := by
    exact literal_cell .saved 3 (by decide) s
  have op7 : (⟨.nu,.matrix (.control ⟨3,by decide⟩ 0) (.control ⟨11,by decide⟩ 0)⟩ : Operand).cell s=⟨.nu,1024*k+(k-1)⟩ := by
    apply matrix_cell .nu (.control ⟨3,by decide⟩ 0) (.control ⟨11,by decide⟩ 0) s k (k-1) (by omega) (by omega)
    · exact value_k
    · exact value_km1
  have op8 : (⟨.wide,.scalar (.literal (0))⟩ : Operand).cell s=⟨.wide,0⟩ := by
    exact literal_cell .wide 0 (by decide) s
  have op9 : (⟨.wide,.scalar (.literal (1))⟩ : Operand).cell s=⟨.wide,1⟩ := by
    exact literal_cell .wide 1 (by decide) s
  have op10 : (⟨.wide,.scalar (.literal (2))⟩ : Operand).cell s=⟨.wide,2⟩ := by
    exact literal_cell .wide 2 (by decide) s
  have op11 : (⟨.saved,.scalar (.literal (4))⟩ : Operand).cell s=⟨.saved,4⟩ := by
    exact literal_cell .saved 4 (by decide) s
  simp only [swapPrepare,swapPreparePlan,physicalCalls,List.map_cons,List.map_nil,call_2105,call_2130,call_2155,call_2183,call_2220,call_2257,call_2294,call_2332,call_2357,Call.concrete,op0,op1,op2,op3,op4,op5,op6,op7,op8,op9,op10,op11]

def swapBasis : List Call := [call_2391, call_2422, call_2450]
def swapBasisPlan (k l : Nat) : List CellPlan64.Call := [.copy ⟨.wide,0⟩ ⟨.basis,1024*(k-1)+l⟩,
    .copy ⟨.basis,1024*(k-1)+l⟩ ⟨.basis,1024*k+l⟩,
    .copy ⟨.basis,1024*k+l⟩ ⟨.wide,0⟩]
theorem swapBasis_span : span swapBasis=87 := rfl
theorem swapBasis_sites : Sites image 2364 swapBasis :=
  ⟨call_2391_site,⟨call_2422_site,⟨call_2450_site,True.intro⟩⟩⟩

theorem swapBasis_concrete (s : State) (heap : Nat) (k l : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (kSmall : k<1024)
    (lSmall : l<1024)
    (stored_k : s.getMem (slotAddress heap 3)=BitVec.ofNat 64 k)
    (stored_l : s.getMem (slotAddress heap 7)=BitVec.ofNat 64 l)
    (stored_km1 : s.getMem (slotAddress heap 11)=BitVec.ofNat 64 (k-1))
    : physicalCalls swapBasis s=swapBasisPlan k l := by
  have value_k := control_zero ⟨3,by decide⟩ s heap k base stored_k
  have value_l := control_zero ⟨7,by decide⟩ s heap l base stored_l
  have value_km1 := control_zero ⟨11,by decide⟩ s heap (k-1) base stored_km1
  have op0 : (⟨.wide,.scalar (.literal (0))⟩ : Operand).cell s=⟨.wide,0⟩ := by
    exact literal_cell .wide 0 (by decide) s
  have op1 : (⟨.basis,.matrix (.control ⟨11,by decide⟩ 0) (.control ⟨7,by decide⟩ 0)⟩ : Operand).cell s=⟨.basis,1024*(k-1)+l⟩ := by
    apply matrix_cell .basis (.control ⟨11,by decide⟩ 0) (.control ⟨7,by decide⟩ 0) s (k-1) l (by omega) (by omega)
    · exact value_km1
    · exact value_l
  have op2 : (⟨.basis,.matrix (.control ⟨3,by decide⟩ 0) (.control ⟨7,by decide⟩ 0)⟩ : Operand).cell s=⟨.basis,1024*k+l⟩ := by
    apply matrix_cell .basis (.control ⟨3,by decide⟩ 0) (.control ⟨7,by decide⟩ 0) s k l (by omega) (by omega)
    · exact value_k
    · exact value_l
  simp only [swapBasis,swapBasisPlan,physicalCalls,List.map_cons,List.map_nil,call_2391,call_2422,call_2450,Call.concrete,op0,op1,op2]

def swapNu : List Call := [call_2488, call_2519, call_2547]
def swapNuPlan (k l : Nat) : List CellPlan64.Call := [.copy ⟨.wide,0⟩ ⟨.nu,1024*(k-1)+l⟩,
    .copy ⟨.nu,1024*(k-1)+l⟩ ⟨.nu,1024*k+l⟩,
    .copy ⟨.nu,1024*k+l⟩ ⟨.wide,0⟩]
theorem swapNu_span : span swapNu=87 := rfl
theorem swapNu_sites : Sites image 2461 swapNu :=
  ⟨call_2488_site,⟨call_2519_site,⟨call_2547_site,True.intro⟩⟩⟩

theorem swapNu_concrete (s : State) (heap : Nat) (k l : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (kSmall : k<1024)
    (lSmall : l<1024)
    (stored_k : s.getMem (slotAddress heap 3)=BitVec.ofNat 64 k)
    (stored_l : s.getMem (slotAddress heap 7)=BitVec.ofNat 64 l)
    (stored_km1 : s.getMem (slotAddress heap 11)=BitVec.ofNat 64 (k-1))
    : physicalCalls swapNu s=swapNuPlan k l := by
  have value_k := control_zero ⟨3,by decide⟩ s heap k base stored_k
  have value_l := control_zero ⟨7,by decide⟩ s heap l base stored_l
  have value_km1 := control_zero ⟨11,by decide⟩ s heap (k-1) base stored_km1
  have op0 : (⟨.wide,.scalar (.literal (0))⟩ : Operand).cell s=⟨.wide,0⟩ := by
    exact literal_cell .wide 0 (by decide) s
  have op1 : (⟨.nu,.matrix (.control ⟨11,by decide⟩ 0) (.control ⟨7,by decide⟩ 0)⟩ : Operand).cell s=⟨.nu,1024*(k-1)+l⟩ := by
    apply matrix_cell .nu (.control ⟨11,by decide⟩ 0) (.control ⟨7,by decide⟩ 0) s (k-1) l (by omega) (by omega)
    · exact value_km1
    · exact value_l
  have op2 : (⟨.nu,.matrix (.control ⟨3,by decide⟩ 0) (.control ⟨7,by decide⟩ 0)⟩ : Operand).cell s=⟨.nu,1024*k+l⟩ := by
    apply matrix_cell .nu (.control ⟨3,by decide⟩ 0) (.control ⟨7,by decide⟩ 0) s k l (by omega) (by omega)
    · exact value_k
    · exact value_l
  simp only [swapNu,swapNuPlan,physicalCalls,List.map_cons,List.map_nil,call_2488,call_2519,call_2547,Call.concrete,op0,op1,op2]

def swapTail : List Call := [call_2597, call_2637, call_2674, call_2712, call_2737, call_2777, call_2817, call_2854, call_2892, call_2920, call_2948]
def swapTailPlan (i k : Nat) : List CellPlan64.Call := [.mul ⟨.wide,0⟩ ⟨.saved,0⟩ ⟨.nu,1024*i+k⟩,
    .mul ⟨.wide,1⟩ ⟨.saved,3⟩ ⟨.nu,1024*i+(k-1)⟩,
    .add ⟨.wide,2⟩ ⟨.wide,0⟩ ⟨.wide,1⟩,
    .floor ⟨.wide,0⟩ ⟨.wide,2⟩ ⟨.saved,1⟩,
    .copy ⟨.saved,5⟩ ⟨.wide,0⟩,
    .mul ⟨.wide,0⟩ ⟨.saved,2⟩ ⟨.nu,1024*i+(k-1)⟩,
    .mul ⟨.wide,1⟩ ⟨.saved,3⟩ ⟨.nu,1024*i+k⟩,
    .sub ⟨.wide,2⟩ ⟨.wide,0⟩ ⟨.wide,1⟩,
    .floor ⟨.wide,0⟩ ⟨.wide,2⟩ ⟨.saved,1⟩,
    .copy ⟨.nu,1024*i+k⟩ ⟨.wide,0⟩,
    .copy ⟨.nu,1024*i+(k-1)⟩ ⟨.saved,5⟩]
theorem swapTail_span : span swapTail=391 := rfl
theorem swapTail_sites : Sites image 2558 swapTail :=
  ⟨call_2597_site,⟨call_2637_site,⟨call_2674_site,⟨call_2712_site,⟨call_2737_site,⟨call_2777_site,⟨call_2817_site,⟨call_2854_site,⟨call_2892_site,⟨call_2920_site,⟨call_2948_site,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem swapTail_concrete (s : State) (heap : Nat) (i k : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (iSmall : i<1024)
    (kSmall : k<1024)
    (stored_k : s.getMem (slotAddress heap 3)=BitVec.ofNat 64 k)
    (stored_i : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i)
    (stored_km1 : s.getMem (slotAddress heap 11)=BitVec.ofNat 64 (k-1))
    : physicalCalls swapTail s=swapTailPlan i k := by
  have value_k := control_zero ⟨3,by decide⟩ s heap k base stored_k
  have value_i := control_zero ⟨6,by decide⟩ s heap i base stored_i
  have value_km1 := control_zero ⟨11,by decide⟩ s heap (k-1) base stored_km1
  have op0 : (⟨.wide,.scalar (.literal (0))⟩ : Operand).cell s=⟨.wide,0⟩ := by
    exact literal_cell .wide 0 (by decide) s
  have op1 : (⟨.saved,.scalar (.literal (0))⟩ : Operand).cell s=⟨.saved,0⟩ := by
    exact literal_cell .saved 0 (by decide) s
  have op2 : (⟨.nu,.matrix (.control ⟨6,by decide⟩ 0) (.control ⟨3,by decide⟩ 0)⟩ : Operand).cell s=⟨.nu,1024*i+k⟩ := by
    apply matrix_cell .nu (.control ⟨6,by decide⟩ 0) (.control ⟨3,by decide⟩ 0) s i k (by omega) (by omega)
    · exact value_i
    · exact value_k
  have op3 : (⟨.wide,.scalar (.literal (1))⟩ : Operand).cell s=⟨.wide,1⟩ := by
    exact literal_cell .wide 1 (by decide) s
  have op4 : (⟨.saved,.scalar (.literal (3))⟩ : Operand).cell s=⟨.saved,3⟩ := by
    exact literal_cell .saved 3 (by decide) s
  have op5 : (⟨.nu,.matrix (.control ⟨6,by decide⟩ 0) (.control ⟨11,by decide⟩ 0)⟩ : Operand).cell s=⟨.nu,1024*i+(k-1)⟩ := by
    apply matrix_cell .nu (.control ⟨6,by decide⟩ 0) (.control ⟨11,by decide⟩ 0) s i (k-1) (by omega) (by omega)
    · exact value_i
    · exact value_km1
  have op6 : (⟨.wide,.scalar (.literal (2))⟩ : Operand).cell s=⟨.wide,2⟩ := by
    exact literal_cell .wide 2 (by decide) s
  have op7 : (⟨.saved,.scalar (.literal (1))⟩ : Operand).cell s=⟨.saved,1⟩ := by
    exact literal_cell .saved 1 (by decide) s
  have op8 : (⟨.saved,.scalar (.literal (5))⟩ : Operand).cell s=⟨.saved,5⟩ := by
    exact literal_cell .saved 5 (by decide) s
  have op9 : (⟨.saved,.scalar (.literal (2))⟩ : Operand).cell s=⟨.saved,2⟩ := by
    exact literal_cell .saved 2 (by decide) s
  simp only [swapTail,swapTailPlan,physicalCalls,List.map_cons,List.map_nil,call_2597,call_2637,call_2674,call_2712,call_2737,call_2777,call_2817,call_2854,call_2892,call_2920,call_2948,Call.concrete,op0,op1,op2,op3,op4,op5,op6,op7,op8,op9]

def swapFinish : List Call := [call_2977]
def swapFinishPlan (k : Nat) : List CellPlan64.Call := [.copy ⟨.determinant,k⟩ ⟨.saved,4⟩]
theorem swapFinish_span : span swapFinish=25 := rfl
theorem swapFinish_sites : Sites image 2953 swapFinish :=
  ⟨call_2977_site,True.intro⟩

theorem swapFinish_concrete (s : State) (heap : Nat) (k : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (kSmall : k<1024)
    (stored_k : s.getMem (slotAddress heap 3)=BitVec.ofNat 64 k)
    : physicalCalls swapFinish s=swapFinishPlan k := by
  have value_k := control_zero ⟨3,by decide⟩ s heap k base stored_k
  have op0 : (⟨.determinant,.scalar (.control ⟨3,by decide⟩ 0)⟩ : Operand).cell s=⟨.determinant,k⟩ := by
    exact scalar_cell .determinant (.control ⟨3,by decide⟩ 0) s k (by omega) value_k
  have op1 : (⟨.saved,.scalar (.literal (4))⟩ : Operand).cell s=⟨.saved,4⟩ := by
    exact literal_cell .saved 4 (by decide) s
  simp only [swapFinish,swapFinishPlan,physicalCalls,List.map_cons,List.map_nil,call_2977,Call.concrete,op0,op1]

end HermiteSVP.Lll.CellController64Calls
