import Submission.CellClear64Memory
import Submission.CellClear64Execution

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellClear64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 Digit32MemorySplice

def kindSteps (kind : Kind) : Nat := 6+17*kind.count
def kindCycles (kind : Kind) : Nat := 6+18*kind.count
def listSteps (ks : List Kind) : Nat := (ks.map kindSteps).sum
def listCycles (ks : List Kind) : Nat := (ks.map kindCycles).sum

def PlacedList (whole : Image) : Nat → List Kind → Prop
  | _,[] => True
  | start,kind::ks => SetupPlaced whole start kind ∧ BodyPlaced whole (start+6) kind ∧ PlacedList whole (start+23) ks

def listCode (ks : List Kind) : List (BitVec 32) := ks.flatMap (fun kind => (setupImage kind).code++(image kind).code)

theorem listCode_length (ks : List Kind) : (listCode ks).length=23*ks.length := by
  induction ks with
  | nil => rfl
  | cons kind ks ih =>
    simp only [listCode,List.flatMap_cons,List.length_append,setupImage_length,image_length,List.length_cons] at *
    omega

theorem placedList_of_code (whole : Image) (start : Nat) (ks : List Kind)
    (placed : ∀j<23*ks.length,whole.code[start+j]?=(listCode ks)[j]?) : PlacedList whole start ks := by
  induction ks generalizing start with
  | nil => trivial
  | cons kind ks ih =>
    have size : ((setupImage kind).code++(image kind).code).length=23 := by rw [List.length_append,setupImage_length,image_length]
    refine ⟨?_,?_,?_⟩
    · intro j hj
      rw [placed j (by simp only [List.length_cons];omega)]
      change (((setupImage kind).code++(image kind).code)++listCode ks)[j]?=_
      rw [List.getElem?_append_left (by rw [size];omega),List.getElem?_append_left (by rw [setupImage_length];omega)]
    · intro j hj
      rw [Nat.add_assoc,placed (6+j) (by simp only [List.length_cons];omega)]
      change (((setupImage kind).code++(image kind).code)++listCode ks)[6+j]?=_
      rw [List.getElem?_append_left (by rw [size];omega),List.getElem?_append_right (by rw [setupImage_length];omega),
        setupImage_length,show 6+j-6=j by omega]
    · apply ih (start+23)
      intro j hj
      rw [Nat.add_assoc,placed (23+j) (by simp only [List.length_cons];omega)]
      change (((setupImage kind).code++(image kind).code)++listCode ks)[23+j]?=_
      rw [List.getElem?_append_right (by rw [size];omega),size,show 23+j-23=j by omega]

theorem clearKind_run (kind : Kind) (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+23<2^40) (setupPlaced : SetupPlaced whole start kind) (bodyPlaced : BodyPlaced whole (start+6) kind)
    (s : State) (heap : Nat) (base : s.getReg .x29=BitVec.ofNat 64 heap) (pc : s.pc=pcAt start)
    (access : Access whole regions heap) :
    Cps whole regions s (clearKind kind s) (kindSteps kind) (kindCycles kind) ∧
      (clearKind kind s).pc=pcAt (start+23) := by
  have positive := kind_count_positive kind
  have readyPC : (setupState kind s).pc=loopPC (start+6) kind.count := by
    rw [loopPC,ite_eq_right (by omega),setup_pc,pc]
    exact pcAt_add start 6
  have loop := loop_run kind whole regions (start+6) (by omega) bodyPlaced heap kind.count (setupState kind s) 0
    ((setup_register kind s .x29 (by simp)).trans base) (setup_values kind s).1 (setup_values kind s).2
    (by omega) readyPC access
  refine ⟨(setup_at kind whole regions start (by omega) setupPlaced s pc).trans loop.1,?_⟩
  simpa only [clearKind,show start+6+17=start+23 by omega] using loop.2

theorem clearList_run (ks : List Kind) (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+23*ks.length<2^40) (placed : PlacedList whole start ks)
    (s : State) (heap : Nat) (base : s.getReg .x29=BitVec.ofNat 64 heap) (pc : s.pc=pcAt start)
    (access : Access whole regions heap) :
    Cps whole regions s (clearList ks s) (listSteps ks) (listCycles ks) ∧
      (clearList ks s).pc=pcAt (start+23*ks.length) := by
  induction ks generalizing s start with
  | nil =>
    constructor
    · intro fuel
      simpa only [listSteps,listCycles,List.map_nil,List.sum_nil,clearList_nil,Nat.zero_add] using (charge_zero (execute whole fuel s regions)).symm
    · simpa only [clearList_nil,List.length_nil,Nat.mul_zero,Nat.add_zero] using pc
  | cons kind ks ih =>
    have first := clearKind_run kind whole regions start (by simp only [List.length_cons] at bounded;omega) placed.1 placed.2.1 s heap base pc access
    have rest := ih (start+23) (by simp only [List.length_cons] at bounded;omega) placed.2.2
      (clearKind kind s) ((clearKind_register kind s .x29 (by simp)).trans base) first.2
    constructor
    · have full := first.1.trans rest.1
      simpa only [clearList_cons,listSteps,listCycles,List.map_cons,List.sum_cons] using full
    · rw [clearList_cons]
      have next := rest.2
      rw [show start+23+23*ks.length=start+23*(kind::ks).length by simp only [List.length_cons];omega] at next
      exact next

theorem state_at (whole : Image) (regions : Option MemoryRegions) (start : Nat) (bounded : start+230<2^40)
    (placed : ∀j<230,whole.code[start+j]?=allImage.code[j]?) (s : State) (heap : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (pc : s.pc=pcAt start) (access : Access whole regions heap) :
    Cps whole regions s (state s) 53529932 56678748 ∧ (state s).pc=pcAt (start+230) := by
  have result := clearList_run kinds whole regions start bounded (placedList_of_code whole start kinds placed) s heap base pc access
  exact result

theorem state_range_frame (s : State) (heap : Nat) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (space : heap+scratchBytes≤2^64) (address : Word)
    (outside : address.toNat<heap+432538256 ∨ heap+scratchBytes≤address.toNat) :
    (state s).getMem address=s.getMem address := by
  apply state_frame s heap base address
  intro cell placed
  have apart (i : Nat) (hi : i<cell.kind.capacity+2) : address≠cell.wordAddress heap i := by
    intro same
    have bound := cell.bounds placed
    have addressNat := cell.word_nat heap placed space i hi
    rw [← same] at addressNat
    unfold Cell.finish Kind.stride at bound
    omega
  refine ⟨?_,?_,?_⟩
  · have h := apart 2 (by have p:=kind_capacity_positive cell.kind;omega)
    have digit := cell.word_digit heap 0
    simp only [atOffset,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero,Nat.zero_add] at digit
    rw [← digit] at h
    exact h
  · rw [← sign_address]
    exact apart 1 (by omega)
  · rw [← length_address]
    exact apart 0 (by omega)

/-- The linked clear prefix establishes every placed arithmetic cell as a valid canonical zero. -/
theorem complete_at (whole : Image) (regions : Option MemoryRegions) (start : Nat) (bounded : start+230<2^40)
    (placed : ∀j<230,whole.code[start+j]?=allImage.code[j]?) (s : State) (heap : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (zero : s.getReg .x10=0)
    (space : heap+scratchBytes≤2^64) (pc : s.pc=pcAt start) (access : Access whole regions heap) :
    Cps whole regions s (state s) 53529932 56678748 ∧ (state s).pc=pcAt (start+230) ∧
      Realizes (state s) heap (fun _ => 0) ∧
      (∀r,r∉[.x2,.x20,.x21,.x22,.x31] → (state s).getReg r=s.getReg r) ∧
      (∀address,(address.toNat<heap+432538256 ∨ heap+scratchBytes≤address.toNat) → (state s).getMem address=s.getMem address) := by
  have execution := state_at whole regions start bounded placed s heap base pc access
  exact ⟨execution.1,execution.2,state_realizes s heap base zero space,state_register s,state_range_frame s heap base space⟩

end HermiteSVP.Lll.CellClear64
