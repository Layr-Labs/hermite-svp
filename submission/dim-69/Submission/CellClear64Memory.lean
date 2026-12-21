import Submission.CellClear64State

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellClear64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 Digit32MemorySplice

theorem cell_ne_before (cell : Cell) (kind : Kind) (index : Nat)
    (before : cell.kind≠kind ∨ cell.index< index) : cell≠⟨kind,index⟩ := by
  intro same
  subst cell
  change kind≠kind ∨ index < index at before
  rcases before with different|less
  · exact different rfl
  · exact (Nat.lt_irrefl index) less

theorem repeat_frame_before (kind : Kind) (count : Nat) (s : State) (heap index : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (counter : s.getReg .x21=BitVec.ofNat 64 index)
    (inside : index+count≤ kind.count) (space : heap+scratchBytes≤2^64)
    (cell : Cell) (placed : cell.placed) (before : cell.kind≠kind ∨ cell.index< index) :
    Frame s (repeatRounds kind count s) heap cell := by
  induction count generalizing s index with
  | zero => intro i hi;rfl
  | succ count ih =>
    rw [repeat_succ]
    have first := round_cell_frame kind s heap index base counter (by omega) space cell placed (cell_ne_before cell kind index before)
    have later := ih (round kind s) (index+1)
      ((round_register kind s .x29 (by simp)).trans base) (round_index kind s index counter) (by omega)
      (by rcases before with different|less;exact Or.inl different;exact Or.inr (by omega))
    exact frame_trans first later

theorem repeat_ready (kind : Kind) (count : Nat) (s : State) (heap index : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (counter : s.getReg .x21=BitVec.ofNat 64 index)
    (zero : s.getReg .x10=0) (inside : index+count≤ kind.count) (space : heap+scratchBytes≤2^64)
    (cell : Cell) (placed : cell.placed) (sameKind : cell.kind=kind)
    (lower : index≤ cell.index) (upper : cell.index< index+count) : Ready (repeatRounds kind count s) heap cell := by
  induction count generalizing s index with
  | zero => omega
  | succ count ih =>
    rw [repeat_succ]
    have nextBase := (round_register kind s .x29 (by simp)).trans base
    have nextCounter := round_index kind s index counter
    have nextZero := (round_register kind s .x10 (by simp)).trans zero
    by_cases current : cell.index=index
    · have same : cell=Cell.mk kind index := by
        cases cell
        simp only at sameKind current
        subst_vars
        rfl
      have ready : Ready (round kind s) heap cell := by rw [same];exact round_ready kind s heap index base counter zero
      have frame := repeat_frame_before kind count (round kind s) heap (index+1) nextBase nextCounter (by omega)
        space cell placed (Or.inr (by omega))
      exact frame_ready frame ready
    · exact ih (round kind s) (index+1) nextBase nextCounter nextZero (by omega) (by omega) (by omega)

theorem repeat_frame (kind : Kind) (count : Nat) (s : State) (heap index : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (counter : s.getReg .x21=BitVec.ofNat 64 index)
    (address : Word) (outside : ∀i,index≤ i → i< index+count →
      address≠(Cell.mk kind i).pointer heap ∧ address≠(Cell.mk kind i).pointer heap-8 ∧
      address≠(Cell.mk kind i).pointer heap-16) :
    (repeatRounds kind count s).getMem address=s.getMem address := by
  induction count generalizing s index with
  | zero => rfl
  | succ count ih =>
    rw [repeat_succ]
    have first := outside index (by omega) (by omega)
    exact (ih (round kind s) (index+1) ((round_register kind s .x29 (by simp)).trans base)
      (round_index kind s index counter) (by intro i lo hi;exact outside i (by omega) (by omega))).trans
      (round_frame kind s heap index base counter address first.1 first.2.1 first.2.2)

def clearKind (kind : Kind) (s : State) : State := repeatRounds kind kind.count (setupState kind s)

theorem clearKind_register (kind : Kind) (s : State) (r : Reg) (apart : r∉[.x2,.x20,.x21,.x22,.x31]) :
    (clearKind kind s).getReg r=s.getReg r :=
  (repeat_register kind kind.count (setupState kind s) r (by simp_all)).trans
    (setup_register kind s r (by simp_all))

theorem clearKind_ready (kind : Kind) (s : State) (heap : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (zero : s.getReg .x10=0) (space : heap+scratchBytes≤2^64)
    (cell : Cell) (placed : cell.placed) (sameKind : cell.kind=kind) : Ready (clearKind kind s) heap cell := by
  apply repeat_ready kind kind.count (setupState kind s) heap 0
    ((setup_register kind s .x29 (by simp)).trans base) (setup_values kind s).1
    ((setup_register kind s .x10 (by simp)).trans zero) (by omega) space cell placed sameKind (by omega)
  simpa only [Cell.placed,Nat.zero_add,← sameKind] using placed

theorem clearKind_cell_frame (kind : Kind) (s : State) (heap : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (space : heap+scratchBytes≤2^64)
    (cell : Cell) (placed : cell.placed) (different : cell.kind≠kind) : Frame s (clearKind kind s) heap cell :=
  frame_trans (frame_of_memory (setup_memory kind s) heap cell)
    (repeat_frame_before kind kind.count (setupState kind s) heap 0
      ((setup_register kind s .x29 (by simp)).trans base) (setup_values kind s).1 (by omega)
      space cell placed (Or.inl different))

theorem clearKind_preserves_ready (kind : Kind) (s : State) (heap : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (zero : s.getReg .x10=0) (space : heap+scratchBytes≤2^64)
    (cell : Cell) (placed : cell.placed) (ready : Ready s heap cell) : Ready (clearKind kind s) heap cell := by
  by_cases same : cell.kind=kind
  · exact clearKind_ready kind s heap base zero space cell placed same
  · exact frame_ready (clearKind_cell_frame kind s heap base space cell placed same) ready

theorem clearKind_frame (kind : Kind) (s : State) (heap : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (address : Word)
    (outside : ∀i,i< kind.count → address≠(Cell.mk kind i).pointer heap ∧
      address≠(Cell.mk kind i).pointer heap-8 ∧ address≠(Cell.mk kind i).pointer heap-16) :
    (clearKind kind s).getMem address=s.getMem address := by
  have frame := repeat_frame kind kind.count (setupState kind s) heap 0
    ((setup_register kind s .x29 (by simp)).trans base) (setup_values kind s).1 address
    (by intro i lo hi;exact outside i (by omega))
  exact frame.trans (congrFun (setup_memory kind s) address)

def clearList (ks : List Kind) (s : State) : State := ks.foldl (fun st kind => clearKind kind st) s

theorem clearList_nil (s : State) : clearList [] s=s := rfl
theorem clearList_cons (kind : Kind) (ks : List Kind) (s : State) : clearList (kind::ks) s=clearList ks (clearKind kind s) := rfl

theorem clearList_register (ks : List Kind) (s : State) (r : Reg) (apart : r∉[.x2,.x20,.x21,.x22,.x31]) :
    (clearList ks s).getReg r=s.getReg r := by
  induction ks generalizing s with
  | nil => rfl
  | cons kind ks ih =>
    rw [clearList_cons]
    exact (ih (clearKind kind s)).trans (clearKind_register kind s r apart)

theorem clearList_preserves_ready (ks : List Kind) (s : State) (heap : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (zero : s.getReg .x10=0) (space : heap+scratchBytes≤2^64)
    (cell : Cell) (placed : cell.placed) (ready : Ready s heap cell) : Ready (clearList ks s) heap cell := by
  induction ks generalizing s with
  | nil => exact ready
  | cons kind ks ih =>
    rw [clearList_cons]
    exact ih (clearKind kind s) ((clearKind_register kind s .x29 (by simp)).trans base)
      ((clearKind_register kind s .x10 (by simp)).trans zero) (clearKind_preserves_ready kind s heap base zero space cell placed ready)

theorem clearList_ready (ks : List Kind) (s : State) (heap : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (zero : s.getReg .x10=0) (space : heap+scratchBytes≤2^64)
    (cell : Cell) (placed : cell.placed) (included : cell.kind∈ks) : Ready (clearList ks s) heap cell := by
  induction ks generalizing s with
  | nil => simp at included
  | cons kind ks ih =>
    rw [clearList_cons]
    rcases List.mem_cons.mp included with same|later
    · exact clearList_preserves_ready ks (clearKind kind s) heap ((clearKind_register kind s .x29 (by simp)).trans base)
        ((clearKind_register kind s .x10 (by simp)).trans zero) space cell placed
        (clearKind_ready kind s heap base zero space cell placed same)
    · exact ih (clearKind kind s) ((clearKind_register kind s .x29 (by simp)).trans base)
        ((clearKind_register kind s .x10 (by simp)).trans zero) later

def Outside (heap : Nat) (address : Word) : Prop := ∀cell : Cell,cell.placed →
  address≠cell.pointer heap ∧ address≠cell.pointer heap-8 ∧ address≠cell.pointer heap-16

theorem clearList_frame (ks : List Kind) (s : State) (heap : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (address : Word) (outside : Outside heap address) :
    (clearList ks s).getMem address=s.getMem address := by
  induction ks generalizing s with
  | nil => rfl
  | cons kind ks ih =>
    rw [clearList_cons]
    exact (ih (clearKind kind s) ((clearKind_register kind s .x29 (by simp)).trans base)).trans
      (clearKind_frame kind s heap base address (fun i hi => outside ⟨kind,i⟩ hi))

def state (s : State) : State := clearList kinds s

theorem state_realizes (s : State) (heap : Nat) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (zero : s.getReg .x10=0) (space : heap+scratchBytes≤2^64) : Realizes (state s) heap (fun _ => 0) := by
  intro cell placed
  apply clearList_ready kinds s heap base zero space cell placed
  cases cell.kind <;> simp [kinds]

theorem state_register (s : State) (r : Reg) (apart : r∉[.x2,.x20,.x21,.x22,.x31]) :
    (state s).getReg r=s.getReg r := clearList_register kinds s r apart

theorem state_frame (s : State) (heap : Nat) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (address : Word) (outside : Outside heap address) : (state s).getMem address=s.getMem address :=
  clearList_frame kinds s heap base address outside

end HermiteSVP.Lll.CellClear64
