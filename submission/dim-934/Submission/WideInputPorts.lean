import Submission.WideInputFinish

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
namespace HermiteSVP.Lll.WideInput
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellControl64 CellIo64
open Digit32MemorySplice (atOffset)
open Digit32FloorEntry (Read Write)
open CellHeap64 (length_address sign_address)

theorem words_ne {heap : Nat} (cell : Cell) (placed : cell.placed) (space : heap+scratchBytes≤2^64)
    (i j : Nat) (li : i<cell.kind.capacity+2) (lj : j<cell.kind.capacity+2) (ne : i≠j) :
    cell.wordAddress heap i≠cell.wordAddress heap j := by
  intro same
  have equal := congrArg BitVec.toNat same
  rw [cell.word_nat heap placed space i li,cell.word_nat heap placed space j lj] at equal
  omega

theorem read_wide_ports (whole : Image) (regions : Option MemoryRegions) (heap base n limbs i j : Nat)
    (inside : n*j+i<n*n) (before : base+8+8*n*n*limbs≤heap)
    (space : heap+scratchBytes≤2^64) (access : CellPorts64.Access whole regions heap)
    (cell : Cell) (placed : cell.placed) (room : 2*limbs≤cell.kind.capacity)
    (read : ∀k<limbs,NormalizedQuotientSafety.Read whole regions (inputWideAddress base n limbs i j k))
    (external : ∀k<limbs,External heap (inputWideAddress base n limbs i j k)) :
    Ports whole regions limbs (inputWideAddress base n limbs i j) (cell.pointer heap) := by
  refine ⟨read,access.write cell placed _ room,?_,?_,?_,?_⟩
  · intro k hk l hl
    rw [cell.word_digit]
    exact external_cell heap _ (external k hk) space cell placed _ (by omega)
  · intro k hk l hl diff
    rw [cell.word_digit,cell.word_digit]
    exact words_ne cell placed space _ _ (by omega) (by omega) (by omega)
  · intro k _
    unfold inputWideAddress
    rw [show base+8*(1+(n*j+i)*limbs+(k+1))=base+8*(1+(n*j+i)*limbs+k)+8 by omega,
      BitVec.ofNat_add (base+8*(1+(n*j+i)*limbs+k))]
    rfl
  · intro k hk
    have idx := Nat.mul_le_mul_right limbs inside
    change (n*j+i+1)*limbs≤n*n*limbs at idx
    rw [Nat.succ_mul] at idx
    rw [show 8*n*n*limbs=8*(n*n*limbs) by ring] at before
    have heapBound : heap<2^64 := by unfold scratchBytes at space;omega
    have last : base+8*(1+(n*j+i)*limbs+limbs)<2^64 := by omega
    have cur : base+8*(1+(n*j+i)*limbs+k)<2^64 := by omega
    intro same
    have eq := congrArg BitVec.toNat same
    simp only [inputWideAddress,BitVec.toNat_ofNat,Nat.mod_eq_of_lt last,Nat.mod_eq_of_lt cur] at eq
    omega

structure Access (whole : Image) (regions : Option MemoryRegions) (s : State)
    (limbs capacity : Nat) (src : Nat → Word) (dest : Word) : Prop where
  positive : 0<limbs
  small : limbs≤5
  enough : 2*limbs≤capacity
  ports : Ports whole regions limbs src dest
  first : source s=src 0
  last : limit s=src limbs
  topAddr : limit s+signExtend12 (-8)=src (limbs-1)
  ptr : s.getReg .x20=dest
  read0 : Read whole regions (s.getReg .x29)
  read1 : Read whole regions (s.getReg .x29+8)
  sign : Write whole regions (dest-8)
  len : Write whole regions (dest-16)
  signSep : ∀k<limbs,src k≠dest-8
  signApart : ∀k<2*limbs,dest-8≠atOffset dest k
  lenApart : ∀k<2*limbs,dest-16≠atOffset dest k
  headers : dest-8≠dest-16

theorem access_at (whole : Image) (regions : Option MemoryRegions) (s : State)
    (heap base n limbs i j : Nat) (positive : 0<limbs) (small : limbs≤5)
    (cutoff : n≤1024) (row : i<n) (col : j<n) (before : base+8+8*n*n*limbs≤heap)
    (space : heap+scratchBytes≤2^64) (access : CellPorts64.Access whole regions heap)
    (cell : Cell) (placed : cell.placed) (room : 2*limbs≤cell.kind.capacity)
    (global : s.getReg .x29=BitVec.ofNat 64 heap) (size : s.getReg .x30=BitVec.ofNat 64 n)
    (start : s.getMem (s.getReg .x29)=BitVec.ofNat 64 base)
    (stop : s.getMem (slotAddress heap 1)=BitVec.ofNat 64 (base+8+8*n*n*limbs))
    (logical : s.getReg .x18=inputAddress base n i j) (output : s.getReg .x20=cell.pointer heap)
    (read : ∀k<limbs,NormalizedQuotientSafety.Read whole regions (inputWideAddress base n limbs i j k))
    (external : ∀k<limbs,External heap (inputWideAddress base n limbs i j k)) :
    Access whole regions s limbs cell.kind.capacity (inputWideAddress base n limbs i j) (cell.pointer heap) := by
  have inside := inside_index n i j row col
  have strideEq := stride_eq s heap base n limbs global size start stop (by omega) cutoff small
  have first := source_eq s base n limbs i j start logical strideEq inside cutoff
  have last := limit_eq s base n limbs i j first strideEq
  have ports := read_wide_ports whole regions heap base n limbs i j inside before space access cell placed room read external
  refine ⟨positive,small,room,ports,first,last,top_eq s base n limbs i j positive last,output,?_,?_,
    (access.sign cell placed).2,(access.length cell placed).2,?_,?_,?_,?_⟩
  · rw [global]
    exact control_read access 0 (by decide)
  · rw [global,show BitVec.ofNat 64 heap+8=slotAddress heap 1 by rw [slotAddress,BitVec.ofNat_add];rfl]
    exact control_read access 1 (by decide)
  · intro k hk
    rw [←sign_address]
    exact external_cell heap _ (external k hk) space cell placed _ (by omega)
  · intro k hk
    rw [←sign_address,cell.word_digit]
    exact words_ne cell placed space _ _ (by omega) (by omega) (by omega)
  · intro k hk
    rw [←length_address,cell.word_digit]
    exact words_ne cell placed space _ _ (by omega) (by omega) (by omega)
  · rw [←sign_address,←length_address]
    exact words_ne cell placed space _ _ (by omega) (by omega) (by omega)

end HermiteSVP.Lll.WideInput
