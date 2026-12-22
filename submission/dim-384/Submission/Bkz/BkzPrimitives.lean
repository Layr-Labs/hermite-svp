import Submission.Bkz.BkzProgram
import Submission.CellCall64
import Submission.CellInputs64

/-!
# Reusable BKZ Machine-Code Primitives & Unified `AnyCell` Leaf Wrappers

Provides:
1. `AnyCell` unifying `CellLayout64.Cell` and `BkzLayout.BkzCell`, together with
   unified disjointness (`words_apart`, `word_ne_bkzWord`, `word_ne_slot`, `digits_apart`,
   `cellAlias_of_ne`) and `RealizesAll cfg s heap cells words`.
2. Single-instruction (`step_at`, `load_step_at`, `store_step_at`) and macro execution
   theorems: `loadConst5_at`, `loadCellPtrConst_at`, `loadWordAddrConst_at`,
   `loadCellPtrReg_at`, `loadWordAddrReg_at`, `matrixIdx_at`, `isNegativeX20_at`,
   `isPositiveX20_at`.
3. Transported leaf call wrappers on `bkzImage cfg` (`call_set_small_at`, `call_copy_at`,
   `call_mul_at`, `call_add_sub_at`, `call_floor_wide_at`, `call_input_word_at`,
   `call_output_word_at`, `int64ToSmall_at`, `cellX18ToInt64_at`), all preserving
   `RealizesAll`, `ControlFrame`, `x29`, and `x30`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

namespace HermiteSVP.Bkz.Primitives

open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll WordArithmetic StraightExecution ControlLoop64 CellLayout64 CellHeap64
  CellControl64 Digit32MemorySplice SignedMemory
open HermiteSVP.Bkz.Layout HermiteSVP.Bkz.Program

/-! ## Unified Cell Type (`AnyCell`) & Disjointness -/

inductive AnyCell where
  | base (c : Cell)
  | bkz (c : BkzCell)
  deriving DecidableEq, Repr

namespace AnyCell

def placed (cfg : BkzConfig) : AnyCell → Prop
  | .base c => c.placed
  | .bkz c  => c.placed cfg

def capacity (cfg : BkzConfig) : AnyCell → Nat
  | .base c => c.kind.capacity
  | .bkz c  => c.kind.capacity cfg

def offset (cfg : BkzConfig) : AnyCell → Nat
  | .base c => c.offset
  | .bkz c  => c.offset cfg

def pointer (cfg : BkzConfig) (heap : Nat) : AnyCell → Word
  | .base c => c.pointer heap
  | .bkz c  => c.pointer cfg heap

def wordAddress (cfg : BkzConfig) (heap : Nat) : AnyCell → Nat → Word
  | .base c, i => c.wordAddress heap i
  | .bkz c,  i => c.wordAddress cfg heap i

theorem capacity_pos (cfg : BkzConfig) (ac : AnyCell) : 0 < ac.capacity cfg := by
  cases ac with
  | base c => exact CellPorts64.capacity_positive c.kind
  | bkz c  => exact c.kind.capacity_pos cfg

theorem capacity_le {cfg : BkzConfig} (hv : cfg.valid) (ac : AnyCell) : ac.capacity cfg ≤ 18022400 := by
  cases ac with
  | base c => exact CellPorts64.capacity_bound c.kind
  | bkz c  => exact c.kind.capacity_le hv

theorem pointer_nat (cfg : BkzConfig) (heap : Nat) (ac : AnyCell) (hp : ac.placed cfg)
    (space : heap + totalScratchBytes cfg ≤ 2 ^ 64) :
    (ac.pointer cfg heap).toNat = heap + ac.offset cfg + 16 := by
  have hbs : heap + scratchBytes ≤ 2 ^ 64 := by have := scratchBytes_le_total cfg; omega
  cases ac with
  | base c => exact CellLayout64.pointer_nat heap c hp hbs
  | bkz c  => exact c.pointer_nat cfg heap hp space

theorem pointer_space (cfg : BkzConfig) (heap : Nat) (ac : AnyCell) (hp : ac.placed cfg)
    (space : heap + totalScratchBytes cfg ≤ 2 ^ 64) :
    16 ≤ (ac.pointer cfg heap).toNat ∧ (ac.pointer cfg heap).toNat + 8 * ac.capacity cfg ≤ 2 ^ 64 := by
  have hbs : heap + scratchBytes ≤ 2 ^ 64 := by have := scratchBytes_le_total cfg; omega
  cases ac with
  | base c => exact CellLayout64.pointer_space heap c hp hbs
  | bkz c  => exact c.pointer_space cfg heap hp space

theorem room_space (cfg : BkzConfig) (heap : Nat) (ac : AnyCell) (hp : ac.placed cfg)
    (space : heap + totalScratchBytes cfg ≤ 2 ^ 64) (n : Nat) (hn : n ≤ ac.capacity cfg) :
    16 ≤ (ac.pointer cfg heap).toNat ∧ (ac.pointer cfg heap).toNat + 8 * n ≤ 2 ^ 64 := by
  have h := ac.pointer_space cfg heap hp space
  omega

theorem word_nat (cfg : BkzConfig) (heap : Nat) (ac : AnyCell) (hp : ac.placed cfg)
    (space : heap + totalScratchBytes cfg ≤ 2 ^ 64) (i : Nat) (hi : i < ac.capacity cfg + 2) :
    (ac.wordAddress cfg heap i).toNat = heap + ac.offset cfg + 8 * i := by
  have hbs : heap + scratchBytes ≤ 2 ^ 64 := by have := scratchBytes_le_total cfg; omega
  cases ac with
  | base c => exact c.word_nat heap hp hbs i hi
  | bkz c  => exact c.word_nat cfg heap hp space i hi

theorem length_address (cfg : BkzConfig) (heap : Nat) (ac : AnyCell) :
    ac.wordAddress cfg heap 0 = ac.pointer cfg heap - 16 := by
  cases ac with
  | base c => exact CellHeap64.length_address heap c
  | bkz c =>
    change BitVec.ofNat 64 (heap + c.offset cfg + 0) = BitVec.ofNat 64 (heap + c.offset cfg + 16) - 16
    conv_rhs => rw [show heap + c.offset cfg + 16 = (heap + c.offset cfg + 0) + 16 by omega, BitVec.ofNat_add]
    exact (BitVec.add_sub_cancel _ _).symm

theorem sign_address (cfg : BkzConfig) (heap : Nat) (ac : AnyCell) :
    ac.wordAddress cfg heap 1 = ac.pointer cfg heap - 8 := by
  cases ac with
  | base c => exact CellHeap64.sign_address heap c
  | bkz c =>
    change BitVec.ofNat 64 (heap + c.offset cfg + 8) = BitVec.ofNat 64 (heap + c.offset cfg + 16) - 8
    conv_rhs => rw [show heap + c.offset cfg + 16 = (heap + c.offset cfg + 8) + 8 by omega, BitVec.ofNat_add]
    exact (BitVec.add_sub_cancel _ _).symm

theorem word_digit (cfg : BkzConfig) (heap : Nat) (ac : AnyCell) (i : Nat) :
    atOffset (ac.pointer cfg heap) i = ac.wordAddress cfg heap (i + 2) := by
  cases ac with
  | base c => exact c.word_digit heap i
  | bkz c  => exact c.word_digit cfg heap i

theorem words_apart (cfg : BkzConfig) (heap : Nat) (a b : AnyCell)
    (ha : a.placed cfg) (hb : b.placed cfg) (hne : a ≠ b)
    (space : heap + totalScratchBytes cfg ≤ 2 ^ 64)
    (i j : Nat) (hi : i < a.capacity cfg + 2) (hj : j < b.capacity cfg + 2) :
    a.wordAddress cfg heap i ≠ b.wordAddress cfg heap j := by
  have hbs : heap + scratchBytes ≤ 2 ^ 64 := by have := scratchBytes_le_total cfg; omega
  cases a with
  | base c1 =>
    cases b with
    | base c2 => exact c1.words_apart heap c2 ha hb (fun h => hne (congrArg AnyCell.base h)) hbs i j hi hj
    | bkz c2  => exact (c2.word_ne_baseCell cfg heap c1 hb ha space j i hj hi).symm
  | bkz c1 =>
    cases b with
    | base c2 => exact c1.word_ne_baseCell cfg heap c2 ha hb space i j hi hj
    | bkz c2  => exact c1.words_apart cfg heap c2 ha hb (fun h => hne (congrArg AnyCell.bkz h)) space i j hi hj

theorem word_ne_bkzWord (cfg : BkzConfig) (heap : Nat) (ac : AnyCell) (w : BkzWord)
    (hac : ac.placed cfg) (hw : w.placed cfg)
    (space : heap + totalScratchBytes cfg ≤ 2 ^ 64)
    (i : Nat) (hi : i < ac.capacity cfg + 2) :
    ac.wordAddress cfg heap i ≠ w.address cfg heap := by
  cases ac with
  | base c => exact (bkzWord_ne_baseCell cfg heap w c hw hac space i hi).symm
  | bkz c  => exact bkzCell_word_ne_bkzWord cfg heap c w hac hw space i hi

theorem word_ne_slot (cfg : BkzConfig) (heap : Nat) (ac : AnyCell) (slot : Nat)
    (hac : ac.placed cfg) (hslot : slot < 64)
    (space : heap + totalScratchBytes cfg ≤ 2 ^ 64)
    (i : Nat) (hi : i < ac.capacity cfg + 2) :
    ac.wordAddress cfg heap i ≠ slotAddress heap slot := by
  intro heq
  have hn := congrArg BitVec.toNat heq
  rw [ac.word_nat cfg heap hac space i hi] at hn
  have hs_nat : (slotAddress heap slot).toNat = heap + 8 * slot := by
    unfold slotAddress
    have hbs := scratchBytes_le_total cfg
    exact Nat.mod_eq_of_lt (by unfold scratchBytes at *; omega)
  rw [hs_nat] at hn
  cases ac with
  | base c =>
    have hb := c.bounds hac
    dsimp only [AnyCell.offset] at hn
    omega
  | bkz c =>
    have hb := c.bounds cfg hac
    dsimp only [AnyCell.offset] at hn
    unfold scratchBytes at hb
    omega

theorem digits_apart (cfg : BkzConfig) (heap : Nat) (a b : AnyCell)
    (ha : a.placed cfg) (hb : b.placed cfg) (hne : a ≠ b)
    (space : heap + totalScratchBytes cfg ≤ 2 ^ 64) (m n : Nat)
    (hm : m ≤ a.capacity cfg) (hn : n ≤ b.capacity cfg) :
    Digit32MultiplyRow.Apart (a.pointer cfg heap) m (b.pointer cfg heap) n := by
  intro i hi j hj
  change atOffset (a.pointer cfg heap) i ≠ atOffset (b.pointer cfg heap) j
  rw [a.word_digit, b.word_digit]
  exact a.words_apart cfg heap b ha hb hne space (i + 2) (j + 2) (by omega) (by omega)

theorem add_apart (cfg : BkzConfig) (heap : Nat) (a b : AnyCell)
    (ha : a.placed cfg) (hb : b.placed cfg) (hne : a ≠ b)
    (space : heap + totalScratchBytes cfg ≤ 2 ^ 64) (m n : Nat)
    (hm : m ≤ a.capacity cfg) (hn : n ≤ b.capacity cfg) :
    ∀ i < m, ∀ j < n, atOffset (a.pointer cfg heap) i ≠ atOffset (b.pointer cfg heap) j := by
  intro i hi j hj
  rw [a.word_digit, b.word_digit]
  exact a.words_apart cfg heap b ha hb hne space (i + 2) (j + 2) (by omega) (by omega)

theorem cellAlias_of_ne (cfg : BkzConfig) (heap : Nat) (dst src : AnyCell)
    (hdst : dst.placed cfg) (hsrc : src.placed cfg) (hne : dst ≠ src)
    (space : heap + totalScratchBytes cfg ≤ 2 ^ 64) (count : Nat)
    (hd : count ≤ dst.capacity cfg) (hs : count ≤ src.capacity cfg) :
    Digit32CellCopy.CellAlias (dst.pointer cfg heap) (src.pointer cfg heap) count := by
  right
  intro i hi j hj
  have h1 : dst.pointer cfg heap - 16 + BitVec.ofNat 64 (8 * i) = dst.wordAddress cfg heap i := by
    rw [← dst.length_address]
    cases dst with
    | base c =>
      change BitVec.ofNat 64 (heap + c.offset + 0) + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (heap + c.offset + 8 * i)
      rw [← BitVec.ofNat_add]; simp only [Nat.add_zero]
    | bkz c =>
      change BitVec.ofNat 64 (heap + c.offset cfg + 0) + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (heap + c.offset cfg + 8 * i)
      rw [← BitVec.ofNat_add]; simp only [Nat.add_zero]
  have h2 : src.pointer cfg heap - 16 + BitVec.ofNat 64 (8 * j) = src.wordAddress cfg heap j := by
    rw [← src.length_address]
    cases src with
    | base c =>
      change BitVec.ofNat 64 (heap + c.offset + 0) + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (heap + c.offset + 8 * j)
      rw [← BitVec.ofNat_add]; simp only [Nat.add_zero]
    | bkz c =>
      change BitVec.ofNat 64 (heap + c.offset cfg + 0) + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (heap + c.offset cfg + 8 * j)
      rw [← BitVec.ofNat_add]; simp only [Nat.add_zero]
  rw [h1, h2]
  exact dst.words_apart cfg heap src hdst hsrc hne space i j (by omega) (by omega)

end AnyCell

theorem bkzWord_ne_slot (cfg : BkzConfig) (heap : Nat) (w : BkzWord) (slot : Nat)
    (hw : w.placed cfg) (hslot : slot < 64)
    (space : heap + totalScratchBytes cfg ≤ 2 ^ 64) :
    w.address cfg heap ≠ slotAddress heap slot := by
  intro heq
  have hn := congrArg BitVec.toNat heq
  rw [w.address_nat cfg heap hw space] at hn
  have hs_nat : (slotAddress heap slot).toNat = heap + 8 * slot := by
    unfold slotAddress
    have hbs := scratchBytes_le_total cfg
    exact Nat.mod_eq_of_lt (by unfold scratchBytes at *; omega)
  rw [hs_nat] at hn
  have hb := w.bounds cfg hw
  unfold scratchBytes at hb
  omega

/-! ## Access Ports for `AnyCell` -/

theorem _root_.HermiteSVP.Bkz.Layout.BkzAccess.slot {cfg : BkzConfig} {image : Image}
    {regions : Option MemoryRegions} {heap : Nat}
    (acc : BkzAccess cfg image regions heap) (slot : Nat) (hslot : slot < 64) :
    NormalizedQuotientSafety.ReadWrite image regions (slotAddress heap slot) :=
  acc.word (8 * slot) (by have := scratchBytes_le_total cfg; unfold scratchBytes at *; omega) (by omega)

theorem _root_.HermiteSVP.Bkz.Layout.BkzAccess.anyCell_word {cfg : BkzConfig} {image : Image}
    {regions : Option MemoryRegions} {heap : Nat}
    (acc : BkzAccess cfg image regions heap) (ac : AnyCell) (hp : ac.placed cfg)
    (i : Nat) (hi : i < ac.capacity cfg + 2) :
    NormalizedQuotientSafety.ReadWrite image regions (ac.wordAddress cfg heap i) := by
  cases ac with
  | base c => exact acc.toBase.word c hp i hi
  | bkz c  => exact acc.bkzCell_word c hp i hi

theorem _root_.HermiteSVP.Bkz.Layout.BkzAccess.anyCell_length {cfg : BkzConfig} {image : Image}
    {regions : Option MemoryRegions} {heap : Nat}
    (acc : BkzAccess cfg image regions heap) (ac : AnyCell) (hp : ac.placed cfg) :
    NormalizedQuotientSafety.ReadWrite image regions (ac.pointer cfg heap - 16) := by
  rw [← ac.length_address]
  exact acc.anyCell_word ac hp 0 (by omega)

theorem _root_.HermiteSVP.Bkz.Layout.BkzAccess.anyCell_sign {cfg : BkzConfig} {image : Image}
    {regions : Option MemoryRegions} {heap : Nat}
    (acc : BkzAccess cfg image regions heap) (ac : AnyCell) (hp : ac.placed cfg) :
    NormalizedQuotientSafety.ReadWrite image regions (ac.pointer cfg heap - 8) := by
  rw [← ac.sign_address]
  exact acc.anyCell_word ac hp 1 (by omega)

theorem _root_.HermiteSVP.Bkz.Layout.BkzAccess.anyCell_digit {cfg : BkzConfig} {image : Image}
    {regions : Option MemoryRegions} {heap : Nat}
    (acc : BkzAccess cfg image regions heap) (ac : AnyCell) (hp : ac.placed cfg)
    (i : Nat) (hi : i < ac.capacity cfg) :
    NormalizedQuotientSafety.ReadWrite image regions (atOffset (ac.pointer cfg heap) i) := by
  rw [ac.word_digit]
  exact acc.anyCell_word ac hp (i + 2) (by omega)

theorem _root_.HermiteSVP.Bkz.Layout.BkzAccess.anyCell_read {cfg : BkzConfig} {image : Image}
    {regions : Option MemoryRegions} {heap : Nat}
    (acc : BkzAccess cfg image regions heap) (ac : AnyCell) (hp : ac.placed cfg)
    (n : Nat) (hn : n ≤ ac.capacity cfg) :
    ∀ i < n, NormalizedQuotientSafety.Read image regions (atOffset (ac.pointer cfg heap) i) := by
  intro i hi
  have h := acc.anyCell_digit ac hp i (by omega)
  exact ⟨h.1, h.2.2⟩

theorem _root_.HermiteSVP.Bkz.Layout.BkzAccess.anyCell_write {cfg : BkzConfig} {image : Image}
    {regions : Option MemoryRegions} {heap : Nat}
    (acc : BkzAccess cfg image regions heap) (ac : AnyCell) (hp : ac.placed cfg)
    (n : Nat) (hn : n ≤ ac.capacity cfg) :
    ∀ i < n, CellSetSmall64Safety.Write image regions (atOffset (ac.pointer cfg heap) i) := by
  intro i hi
  exact (acc.anyCell_digit ac hp i (by omega)).2

theorem _root_.HermiteSVP.Bkz.Layout.BkzAccess.anyCell_headers {cfg : BkzConfig} {image : Image}
    {regions : Option MemoryRegions} {heap : Nat}
    (acc : BkzAccess cfg image regions heap) (ac : AnyCell) (hp : ac.placed cfg) :
    ∀ offset ∈ [16, 8], NormalizedQuotientSafety.Read image regions (ac.pointer cfg heap - BitVec.ofNat 64 offset) := by
  intro offset member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨(acc.anyCell_length ac hp).1, (acc.anyCell_length ac hp).2.2⟩
  · exact ⟨(acc.anyCell_sign ac hp).1, (acc.anyCell_sign ac hp).2.2⟩

/-! ## Unified State Realization (`RealizesAll`) -/

def updateMap {α β : Type*} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else f x

structure RealizesAll (cfg : BkzConfig) (s : State) (heap : Nat)
    (cells : AnyCell → Int) (words : BkzWord → Word) : Prop where
  cellValid : ∀ ac, ac.placed cfg →
    Digit32Cell.Valid s (ac.pointer cfg heap) (ac.capacity cfg) ∧
    Digit32Cell.value s (ac.pointer cfg heap) = cells ac
  wordVal : ∀ w, w.placed cfg → s.getMem (w.address cfg heap) = words w

theorem RealizesAll.toBase {cfg : BkzConfig} {s : State} {heap : Nat}
    {cells : AnyCell → Int} {words : BkzWord → Word}
    (r : RealizesAll cfg s heap cells words) :
    CellHeap64.Realizes s heap (fun c => cells (.base c)) :=
  fun c hc => r.cellValid (.base c) hc

theorem RealizesAll.of_mem_eq {cfg : BkzConfig} {s t : State} {heap : Nat}
    {cells : AnyCell → Int} {words : BkzWord → Word}
    (r : RealizesAll cfg s heap cells words) (hmem : t.mem = s.mem) :
    RealizesAll cfg t heap cells words := by
  refine ⟨fun ac hp => ?_, fun w hw => (congrFun hmem _).trans (r.wordVal w hw)⟩
  have h := r.cellValid ac hp
  have hfr : ∀ addr, t.getMem addr = s.getMem addr := fun a => congrFun hmem a
  have hused : Digit32Cell.usedLength t (ac.pointer cfg heap) = Digit32Cell.usedLength s (ac.pointer cfg heap) :=
    congrArg BitVec.toNat (hfr _)
  have hwords : Digit32Cell.words t (ac.pointer cfg heap) = Digit32Cell.words s (ac.pointer cfg heap) := by
    unfold Digit32Cell.words; rw [hused]
    exact LimbMemory.readWords_of_mem_eq t s hmem _ _
  have hsign : Digit32Cell.sign t (ac.pointer cfg heap) = Digit32Cell.sign s (ac.pointer cfg heap) :=
    congrArg (fun w => w != 0) (hfr _)
  refine ⟨⟨by rw [hused]; exact h.1.positive, by rw [hused]; exact h.1.fits,
           by rw [hwords]; exact h.1.digits, by rw [hwords]; exact h.1.canonical,
           by rw [hfr]; exact h.1.signBit⟩, ?_⟩
  unfold Digit32Cell.value; rw [hsign, hwords]; exact h.2

private theorem cell_frame_preserves {cfg : BkzConfig} {s t : State} {heap : Nat} {ac : AnyCell}
    (hprior : Digit32Cell.Valid s (ac.pointer cfg heap) (ac.capacity cfg))
    (hcellFrame : ∀ i < ac.capacity cfg + 2,
      t.getMem (ac.wordAddress cfg heap i) = s.getMem (ac.wordAddress cfg heap i)) :
    Digit32Cell.Valid t (ac.pointer cfg heap) (ac.capacity cfg) ∧
    Digit32Cell.value t (ac.pointer cfg heap) = Digit32Cell.value s (ac.pointer cfg heap) := by
  have hlen : t.getMem (ac.pointer cfg heap - 16) = s.getMem (ac.pointer cfg heap - 16) := by
    rw [← ac.length_address]; exact hcellFrame 0 (by omega)
  have hsignW : t.getMem (ac.pointer cfg heap - 8) = s.getMem (ac.pointer cfg heap - 8) := by
    rw [← ac.sign_address]; exact hcellFrame 1 (by omega)
  have hused : Digit32Cell.usedLength t (ac.pointer cfg heap) = Digit32Cell.usedLength s (ac.pointer cfg heap) :=
    congrArg BitVec.toNat hlen
  have hwords : Digit32Cell.words t (ac.pointer cfg heap) = Digit32Cell.words s (ac.pointer cfg heap) := by
    unfold Digit32Cell.words; rw [hused]
    apply readWords_of_frame
    intro i hi
    change t.getMem (atOffset (ac.pointer cfg heap) i) = s.getMem (atOffset (ac.pointer cfg heap) i)
    rw [ac.word_digit]
    exact hcellFrame (i + 2) (by have := hprior.fits; omega)
  refine ⟨⟨by rw [hused]; exact hprior.positive, by rw [hused]; exact hprior.fits,
           by rw [hwords]; exact hprior.digits, by rw [hwords]; exact hprior.canonical,
           by rw [hsignW]; exact hprior.signBit⟩, ?_⟩
  unfold Digit32Cell.value Digit32Cell.sign
  rw [hsignW, hwords]

theorem RealizesAll.of_outside_cell {cfg : BkzConfig} {s t : State} {heap : Nat}
    {cells : AnyCell → Int} {words : BkzWord → Word}
    (r : RealizesAll cfg s heap cells words) (space : heap + totalScratchBytes cfg ≤ 2 ^ 64)
    (target : AnyCell) (htp : target.placed cfg) (newVal : Int)
    (hvalid : Digit32Cell.Valid t (target.pointer cfg heap) (target.capacity cfg))
    (hval : Digit32Cell.value t (target.pointer cfg heap) = newVal)
    (hframe : ∀ addr,
      (∀ i < target.capacity cfg, addr ≠ atOffset (target.pointer cfg heap) i) →
      addr ≠ target.pointer cfg heap - 16 → addr ≠ target.pointer cfg heap - 8 →
      t.getMem addr = s.getMem addr) :
    RealizesAll cfg t heap (updateMap cells target newVal) words := by
  refine ⟨fun ac hp => ?_, fun w hw => ?_⟩
  · by_cases hEq : ac = target
    · subst hEq; simp only [updateMap, ↓reduceIte]; exact ⟨hvalid, hval⟩
    · have hprior := r.cellValid ac hp
      have hpres := cell_frame_preserves hprior.1 (fun i hi => by
        apply hframe
        · intro j hj; rw [target.word_digit]
          exact ac.words_apart cfg heap target hp htp hEq space i (j + 2) hi (by omega)
        · rw [← target.length_address]
          exact ac.words_apart cfg heap target hp htp hEq space i 0 hi (by omega)
        · rw [← target.sign_address]
          exact ac.words_apart cfg heap target hp htp hEq space i 1 hi (by omega))
      simp only [updateMap, hEq, ↓reduceIte]
      exact ⟨hpres.1, hpres.2.trans hprior.2⟩
  · have hwf : t.getMem (w.address cfg heap) = s.getMem (w.address cfg heap) := by
      apply hframe
      · intro i hi; rw [target.word_digit]
        exact (target.word_ne_bkzWord cfg heap w htp hw space (i + 2) (by omega)).symm
      · rw [← target.length_address]
        exact (target.word_ne_bkzWord cfg heap w htp hw space 0 (by omega)).symm
      · rw [← target.sign_address]
        exact (target.word_ne_bkzWord cfg heap w htp hw space 1 (by omega)).symm
    exact hwf.trans (r.wordVal w hw)

theorem RealizesAll.of_outside_word {cfg : BkzConfig} {s t : State} {heap : Nat}
    {cells : AnyCell → Int} {words : BkzWord → Word}
    (r : RealizesAll cfg s heap cells words) (space : heap + totalScratchBytes cfg ≤ 2 ^ 64)
    (target : BkzWord) (htp : target.placed cfg) (newVal : Word)
    (hval : t.getMem (target.address cfg heap) = newVal)
    (hframe : ∀ addr, addr ≠ target.address cfg heap → t.getMem addr = s.getMem addr) :
    RealizesAll cfg t heap cells (updateMap words target newVal) := by
  refine ⟨fun ac hp => ?_, fun w hw => ?_⟩
  · have hprior := r.cellValid ac hp
    have hpres := cell_frame_preserves hprior.1
      (fun i hi => hframe _ (ac.word_ne_bkzWord cfg heap target hp htp space i hi))
    exact ⟨hpres.1, hpres.2.trans hprior.2⟩
  · by_cases hEq : w = target
    · subst hEq; simp only [updateMap, ↓reduceIte]; exact hval
    · simp only [updateMap, hEq, ↓reduceIte]
      exact (hframe _ (w.apart cfg heap target hw htp hEq space)).trans (r.wordVal w hw)

theorem RealizesAll.of_slot_store {cfg : BkzConfig} {s t : State} {heap slot : Nat}
    {cells : AnyCell → Int} {words : BkzWord → Word}
    (r : RealizesAll cfg s heap cells words) (space : heap + totalScratchBytes cfg ≤ 2 ^ 64)
    (hslot : slot < 64)
    (hframe : ∀ addr, addr ≠ slotAddress heap slot → t.getMem addr = s.getMem addr) :
    RealizesAll cfg t heap cells words := by
  refine ⟨fun ac hp => ?_, fun w hw => (hframe _ (bkzWord_ne_slot cfg heap w slot hw hslot space)).trans (r.wordVal w hw)⟩
  have hprior := r.cellValid ac hp
  have hpres := cell_frame_preserves hprior.1
    (fun i hi => hframe _ (ac.word_ne_slot cfg heap slot hp hslot space i hi))
  exact ⟨hpres.1, hpres.2.trans hprior.2⟩

theorem controlFrame_of_outside_cell {cfg : BkzConfig} {s t : State} {heap : Nat}
    (space : heap + totalScratchBytes cfg ≤ 2 ^ 64)
    (target : AnyCell) (htp : target.placed cfg)
    (hframe : ∀ addr,
      (∀ i < target.capacity cfg, addr ≠ atOffset (target.pointer cfg heap) i) →
      addr ≠ target.pointer cfg heap - 16 → addr ≠ target.pointer cfg heap - 8 →
      t.getMem addr = s.getMem addr) :
    ControlFrame s t heap := by
  intro slot hslot
  apply hframe
  · intro i hi; rw [target.word_digit]
    exact (target.word_ne_slot cfg heap slot htp hslot space (i + 2) (by omega)).symm
  · rw [← target.length_address]
    exact (target.word_ne_slot cfg heap slot htp hslot space 0 (by omega)).symm
  · rw [← target.sign_address]
    exact (target.word_ne_slot cfg heap slot htp hslot space 1 (by omega)).symm

theorem controlFrame_of_outside_word {cfg : BkzConfig} {s t : State} {heap : Nat}
    (space : heap + totalScratchBytes cfg ≤ 2 ^ 64)
    (target : BkzWord) (htp : target.placed cfg)
    (hframe : ∀ addr, addr ≠ target.address cfg heap → t.getMem addr = s.getMem addr) :
    ControlFrame s t heap :=
  fun slot hslot => hframe _ (bkzWord_ne_slot cfg heap target slot htp hslot space).symm

/-! ## Single-Instruction & Macro CPS Execution Helpers -/

@[simp] theorem setReg_mem (s : State) (rd : Reg) (v : Word) : (s.setReg rd v).mem = s.mem := by
  unfold MachineState.setReg; split <;> rfl

@[simp] theorem setPC_mem (s : State) (pc : Word) : (s.setPC pc).mem = s.mem := rfl

theorem step_at {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (op : Instr)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base op))
    (s : State) (hpc : s.pc = pcAt idx)
    (hallow : instructionMemoryAllowed regions whole s (.base op) = true)
    (hord : ordinaryStep s (.base op) = some (execInstrBr s op)) :
    Cps whole regions s (execInstrBr s op) 1 (instructionCycles (.base op)) := by
  intro fuel
  have h := ordinary_step whole s fuel regions op
    (fetch_of_code whole s idx (.base op) hb hpc hcode) hallow hord
  simpa only [Nat.add_comm 1 fuel] using h

theorem load_step_at {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs : Reg) (off : BitVec 12)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.LD rd rs off)))
    (s : State) (hpc : s.pc = pcAt idx)
    (hrw : NormalizedQuotientSafety.ReadWrite whole regions (s.getReg rs + signExtend12 off)) :
    Cps whole regions s (execInstrBr s (.LD rd rs off)) 1 1 := by
  apply step_at hb (.LD rd rs off) hcode s hpc
  · cases regions <;> exact hrw.1
  · change (if accessValid (s.getReg rs + signExtend12 off) 8 then some _ else none) = _
    rw [hrw.2.2]; rfl

theorem store_step_at {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rs rt : Reg) (off : BitVec 12)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.SD rs rt off)))
    (s : State) (hpc : s.pc = pcAt idx)
    (hrw : NormalizedQuotientSafety.ReadWrite whole regions (s.getReg rs + signExtend12 off)) :
    Cps whole regions s (execInstrBr s (.SD rs rt off)) 1 1 := by
  apply step_at hb (.SD rs rt off) hcode s hpc
  · cases regions <;> exact hrw.2.1
  · change (if accessValid (s.getReg rs + signExtend12 off) 8 then some _ else none) = _
    rw [hrw.2.2]; rfl

/-! ### `loadConst5` & Address-Calculation Macros -/

private theorem runBlock_append (a b : List Instr) (s : State) :
    runBlock (a ++ b) s = runBlock b (runBlock a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i rest ih => exact ih (execInstrBr s i)

private theorem signExtend12_ofNat_lt2048 (v : Nat) (hv : v < 2048) :
    signExtend12 (BitVec.ofNat 12 v) = BitVec.ofNat 64 v := by
  unfold signExtend12
  have hmsb : (BitVec.ofNat 12 v).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem loadConst5_value (v : Nat) (hv : v < 2 ^ 33) :
    (((BitVec.ofNat 64 (v / 4194304)) <<< 11) + BitVec.ofNat 64 ((v / 2048) % 2048)) <<< 11 +
      BitVec.ofNat 64 (v % 2048) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  have h1 : v / 4194304 < 2048 := by omega
  have h2 : (v / 2048) % 2048 < 2048 := Nat.mod_lt _ (by decide)
  have h3 : v % 2048 < 2048 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (by omega : v / 4194304 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (v / 2048) % 2048 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : v % 2048 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : v < 2 ^ 64)]
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have ha : (v / 4194304) * 2 ^ 11 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt ha]
  have hb : (v / 4194304) * 2 ^ 11 + (v / 2048) % 2048 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hb]
  have hc : ((v / 4194304) * 2 ^ 11 + (v / 2048) % 2048) * 2 ^ 11 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hc]
  have hd : ((v / 4194304) * 2 ^ 11 + (v / 2048) % 2048) * 2 ^ 11 + v % 2048 = v := by omega
  rw [hd, Nat.mod_eq_of_lt (by omega)]

theorem loadConst5_at {whole : Image} {regions : Option MemoryRegions} {start : Nat}
    (hb : start + 5 < 2 ^ 40) (rd : Reg) (hrd : rd ≠ .x0) (v : Nat) (hv : v < 2 ^ 33)
    (hcode : CodeSlice whole start (loadConst5 rd v))
    (s : State) (hpc : s.pc = pcAt start) :
    let t := runBlock (loadConst5 rd v) s
    Cps whole regions s t 5 5 ∧
    t.pc = pcAt (start + 5) ∧
    t.mem = s.mem ∧
    t.getReg rd = BitVec.ofNat 64 v ∧
    (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have hsafe : Safe whole regions (loadConst5 rd v) s :=
    FixedMemorySafety.pure_safe whole regions s (loadConst5 rd v) rfl
  have hadv : ∀ i ∈ loadConst5 rd v, StraightExecution.Advances i :=
    SignedControl.advances_of_all _ rfl
  have hcps : Cps whole regions s (runBlock (loadConst5 rd v) s) 5 5 := by
    intro fuel
    have h := block_at (loadConst5 rd v) hadv whole start hb hcode s hpc fuel regions hsafe
    have hcyc : ((loadConst5 rd v).map fun i => instructionCycles (.base i)).sum = 5 := rfl
    rw [len_loadConst5, hcyc] at h
    exact h
  have hpc_t : (runBlock (loadConst5 rd v) s).pc = pcAt (start + 5) := by
    rw [block_pc (loadConst5 rd v) hadv s, hpc, len_loadConst5]; exact pc_add start 5
  have hhi := signExtend12_ofNat_lt2048 (v / 4194304) (by omega)
  have hmid := signExtend12_ofNat_lt2048 ((v / 2048) % 2048) (Nat.mod_lt _ (by decide))
  have hlo := signExtend12_ofNat_lt2048 (v % 2048) (Nat.mod_lt _ (by decide))
  have hreg_rd : (runBlock (loadConst5 rd v) s).getReg rd = BitVec.ofNat 64 v := by
    have hx0 : s.getReg .x0 = 0#64 := rfl
    simp only [loadConst5, runBlock, List.foldl, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq hrd, hx0, BitVec.zero_add,
      hhi, hmid, hlo, BitVec.toNat_ofNat]
    exact loadConst5_value v hv
  have hreg_other : ∀ r, r ≠ rd → (runBlock (loadConst5 rd v) s).getReg r = s.getReg r := by
    intro r hne
    simp only [loadConst5, runBlock, List.foldl, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ hne.symm]
  have hmem : (runBlock (loadConst5 rd v) s).mem = s.mem := by
    simp only [loadConst5, runBlock, List.foldl, execInstrBr, MachineState.setPC, MachineState.setReg]
  exact ⟨hcps, hpc_t, hmem, hreg_rd, hreg_other⟩

theorem loadConst7_value (v : Nat) (hv : v < 2 ^ 44) :
    (((((BitVec.ofNat 64 (v / 8589934592)) <<< 11) + BitVec.ofNat 64 ((v / 4194304) % 2048)) <<< 11 +
      BitVec.ofNat 64 ((v / 2048) % 2048)) <<< 11) +
      BitVec.ofNat 64 (v % 2048) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  have h0 : v / 8589934592 < 2048 := by omega
  have h1 : (v / 4194304) % 2048 < 2048 := Nat.mod_lt _ (by decide)
  have h2 : (v / 2048) % 2048 < 2048 := Nat.mod_lt _ (by decide)
  have h3 : v % 2048 < 2048 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (by omega : v / 8589934592 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (v / 4194304) % 2048 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (v / 2048) % 2048 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : v % 2048 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : v < 2 ^ 64)]
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have ha : (v / 8589934592) * 2 ^ 11 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt ha]
  have hb : (v / 8589934592) * 2 ^ 11 + (v / 4194304) % 2048 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hb]
  have hc : ((v / 8589934592) * 2 ^ 11 + (v / 4194304) % 2048) * 2 ^ 11 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hc]
  have hd : ((v / 8589934592) * 2 ^ 11 + (v / 4194304) % 2048) * 2 ^ 11 + (v / 2048) % 2048 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hd]
  have he : (((v / 8589934592) * 2 ^ 11 + (v / 4194304) % 2048) * 2 ^ 11 + (v / 2048) % 2048) * 2 ^ 11 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt he]
  have hf : (((v / 8589934592) * 2 ^ 11 + (v / 4194304) % 2048) * 2 ^ 11 + (v / 2048) % 2048) * 2 ^ 11 + v % 2048 = v := by omega
  rw [hf, Nat.mod_eq_of_lt (by omega)]

theorem loadConst7_at {whole : Image} {regions : Option MemoryRegions} {start : Nat}
    (hb : start + 7 < 2 ^ 40) (rd : Reg) (hrd : rd ≠ .x0) (v : Nat) (hv : v < 2 ^ 44)
    (hcode : CodeSlice whole start (loadConst7 rd v))
    (s : State) (hpc : s.pc = pcAt start) :
    let t := runBlock (loadConst7 rd v) s
    Cps whole regions s t 7 7 ∧
    t.pc = pcAt (start + 7) ∧
    t.mem = s.mem ∧
    t.getReg rd = BitVec.ofNat 64 v ∧
    (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have hsafe : Safe whole regions (loadConst7 rd v) s :=
    FixedMemorySafety.pure_safe whole regions s (loadConst7 rd v) rfl
  have hadv : ∀ i ∈ loadConst7 rd v, StraightExecution.Advances i :=
    SignedControl.advances_of_all _ rfl
  have hcps : Cps whole regions s (runBlock (loadConst7 rd v) s) 7 7 := by
    intro fuel
    have h := block_at (loadConst7 rd v) hadv whole start hb hcode s hpc fuel regions hsafe
    have hcyc : ((loadConst7 rd v).map fun i => instructionCycles (.base i)).sum = 7 := rfl
    rw [len_loadConst7, hcyc] at h
    exact h
  have hpc_t : (runBlock (loadConst7 rd v) s).pc = pcAt (start + 7) := by
    rw [block_pc (loadConst7 rd v) hadv s, hpc, len_loadConst7]; exact pc_add start 7
  have h3 := signExtend12_ofNat_lt2048 (v / 8589934592) (by omega)
  have h2 := signExtend12_ofNat_lt2048 ((v / 4194304) % 2048) (Nat.mod_lt _ (by decide))
  have h1 := signExtend12_ofNat_lt2048 ((v / 2048) % 2048) (Nat.mod_lt _ (by decide))
  have h0 := signExtend12_ofNat_lt2048 (v % 2048) (Nat.mod_lt _ (by decide))
  have hreg_rd : (runBlock (loadConst7 rd v) s).getReg rd = BitVec.ofNat 64 v := by
    have hx0 : s.getReg .x0 = 0#64 := rfl
    simp only [loadConst7, runBlock, List.foldl, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq hrd, hx0, BitVec.zero_add,
      h3, h2, h1, h0, BitVec.toNat_ofNat]
    exact loadConst7_value v hv
  have hreg_other : ∀ r, r ≠ rd → (runBlock (loadConst7 rd v) s).getReg r = s.getReg r := by
    intro r hne
    simp only [loadConst7, runBlock, List.foldl, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ hne.symm]
  have hmem : (runBlock (loadConst7 rd v) s).mem = s.mem := by
    simp only [loadConst7, runBlock, List.foldl, execInstrBr, MachineState.setPC, MachineState.setReg]
  exact ⟨hcps, hpc_t, hmem, hreg_rd, hreg_other⟩

theorem loadCellPtrConst_at {whole : Image} {regions : Option MemoryRegions} {start heap : Nat}
    (hb : start + 8 < 2 ^ 40) (rd : Reg) (hrd0 : rd ≠ .x0) (hrd29 : rd ≠ .x29)
    (base stride idx : Nat) (hv : base + 16 + stride * idx < 2 ^ 44)
    (hcode : CodeSlice whole start (loadCellPtrConst rd base stride idx))
    (s : State) (hpc : s.pc = pcAt start) (hbase : s.getReg .x29 = BitVec.ofNat 64 heap) :
    let t := runBlock (loadCellPtrConst rd base stride idx) s
    Cps whole regions s t 8 8 ∧
    t.pc = pcAt (start + 8) ∧
    t.mem = s.mem ∧
    t.getReg rd = BitVec.ofNat 64 (heap + (base + stride * idx) + 16) ∧
    (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have h7 := loadConst7_at (whole := whole) (regions := regions) (start := start) (by omega)
    rd hrd0 (base + 16 + stride * idx) hv hcode.left s hpc
  let s1 := runBlock (loadConst7 rd (base + 16 + stride * idx)) s
  have hcode7 : (whole.code[start + 7]?).bind decodeInstruction = some (.base (.ADD rd .x29 rd)) := by
    simpa [len_loadConst7] using hcode.right.head
  have hstep := step_at (whole := whole) (regions := regions) (by omega) (.ADD rd .x29 rd)
    hcode7 s1 h7.2.1 (by cases regions <;> rfl) rfl
  have hrun : runBlock (loadCellPtrConst rd base stride idx) s = execInstrBr s1 (.ADD rd .x29 rd) := by
    rw [loadCellPtrConst, runBlock_append]; rfl
  rw [hrun]
  refine ⟨h7.1.trans hstep, ?_, (by simp only [execInstrBr, setPC_mem, setReg_mem]; exact h7.2.2.1), ?_, ?_⟩
  · change s1.pc + 4 = pcAt (start + 8); rw [h7.2.1]; exact pc_add (start + 7) 1
  · simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd0]
    rw [(h7.2.2.2.2 .x29 hrd29.symm).trans hbase, h7.2.2.2.1, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · intro r hne
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]
    exact h7.2.2.2.2 r hne

theorem loadWordAddrConst_at {whole : Image} {regions : Option MemoryRegions} {start heap : Nat}
    (hb : start + 8 < 2 ^ 40) (rd : Reg) (hrd0 : rd ≠ .x0) (hrd29 : rd ≠ .x29)
    (base idx : Nat) (hv : base + 8 * idx < 2 ^ 44)
    (hcode : CodeSlice whole start (loadWordAddrConst rd base idx))
    (s : State) (hpc : s.pc = pcAt start) (hbase : s.getReg .x29 = BitVec.ofNat 64 heap) :
    let t := runBlock (loadWordAddrConst rd base idx) s
    Cps whole regions s t 8 8 ∧
    t.pc = pcAt (start + 8) ∧
    t.mem = s.mem ∧
    t.getReg rd = BitVec.ofNat 64 (heap + (base + 8 * idx)) ∧
    (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have h7 := loadConst7_at (whole := whole) (regions := regions) (start := start) (by omega)
    rd hrd0 (base + 8 * idx) hv hcode.left s hpc
  let s1 := runBlock (loadConst7 rd (base + 8 * idx)) s
  have hcode7 : (whole.code[start + 7]?).bind decodeInstruction = some (.base (.ADD rd .x29 rd)) := by
    simpa [len_loadConst7] using hcode.right.head
  have hstep := step_at (whole := whole) (regions := regions) (by omega) (.ADD rd .x29 rd)
    hcode7 s1 h7.2.1 (by cases regions <;> rfl) rfl
  have hrun : runBlock (loadWordAddrConst rd base idx) s = execInstrBr s1 (.ADD rd .x29 rd) := by
    rw [loadWordAddrConst, runBlock_append]; rfl
  rw [hrun]
  refine ⟨h7.1.trans hstep, ?_, (by simp only [execInstrBr, setPC_mem, setReg_mem]; exact h7.2.2.1), ?_, ?_⟩
  · change s1.pc + 4 = pcAt (start + 8); rw [h7.2.1]; exact pc_add (start + 7) 1
  · simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd0]
    rw [(h7.2.2.2.2 .x29 hrd29.symm).trans hbase, h7.2.2.2.1, ← BitVec.ofNat_add]
  · intro r hne
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]
    exact h7.2.2.2.2 r hne

theorem loadCellPtrReg_at {whole : Image} {regions : Option MemoryRegions} {start heap idx : Nat}
    (hb : start + 15 < 2 ^ 40) (rd idxReg : Reg)
    (hrd0 : rd ≠ .x0) (hrd29 : rd ≠ .x29) (hrd31 : rd ≠ .x31) (hidx31 : idxReg ≠ .x31) (hidxRd : idxReg ≠ rd)
    (base stride : Nat) (hbv : base + 16 < 2 ^ 44) (hsv : stride < 2 ^ 33)
    (hcode : CodeSlice whole start (loadCellPtrReg rd idxReg base stride))
    (s : State) (hpc : s.pc = pcAt start) (hbase : s.getReg .x29 = BitVec.ofNat 64 heap)
    (hidx : s.getReg idxReg = BitVec.ofNat 64 idx) :
    let t := runBlock (loadCellPtrReg rd idxReg base stride) s
    Cps whole regions s t 15 16 ∧
    t.pc = pcAt (start + 15) ∧
    t.mem = s.mem ∧
    t.getReg rd = BitVec.ofNat 64 (heap + (base + stride * idx) + 16) ∧
    (∀ r, r ≠ rd → r ≠ .x31 → t.getReg r = s.getReg r) := by
  unfold loadCellPtrReg at hcode
  have h1 := loadConst7_at (whole := whole) (regions := regions) (start := start) (by omega)
    rd hrd0 (base + 16) hbv hcode.left.left s hpc
  let s1 := runBlock (loadConst7 rd (base + 16)) s
  have h2 := loadConst5_at (whole := whole) (regions := regions) (start := start + 7) (by omega)
    .x31 (by decide) stride hsv (hcode.left.right.of_eq (by rw [len_loadConst7])) s1 h1.2.1
  let s2 := runBlock (loadConst5 .x31 stride) s1
  have htail : CodeSlice whole (start + 12)
      [.MUL .x31 idxReg .x31, .ADD .x31 .x29 .x31, .ADD rd rd .x31] :=
    hcode.right.of_eq (by simp only [List.length_append, len_loadConst7, len_loadConst5])
  have hc12 : (whole.code[start + 12]?).bind decodeInstruction = some (.base (.MUL .x31 idxReg .x31)) :=
    htail.head
  have hc13 : (whole.code[start + 13]?).bind decodeInstruction = some (.base (.ADD .x31 .x29 .x31)) :=
    htail.tail.head
  have hc14 : (whole.code[start + 14]?).bind decodeInstruction = some (.base (.ADD rd rd .x31)) :=
    (htail.tail.tail.of_eq (show start + 12 + 1 + 1 = start + 14 by omega)).head
  have h3 := step_at (whole := whole) (regions := regions) (by omega) (.MUL .x31 idxReg .x31)
    hc12 s2 h2.2.1 (by cases regions <;> rfl) rfl
  let s3 := execInstrBr s2 (.MUL .x31 idxReg .x31)
  have hpc3 : s3.pc = pcAt (start + 13) := by
    change s2.pc + 4 = pcAt (start + 13); rw [h2.2.1]; exact pc_add (start + 12) 1
  have h4 := step_at (whole := whole) (regions := regions) (by omega) (.ADD .x31 .x29 .x31)
    hc13 s3 hpc3 (by cases regions <;> rfl) rfl
  let s4 := execInstrBr s3 (.ADD .x31 .x29 .x31)
  have hpc4 : s4.pc = pcAt (start + 14) := by
    change s3.pc + 4 = pcAt (start + 14); rw [hpc3]; exact pc_add (start + 13) 1
  have h5 := step_at (whole := whole) (regions := regions) (by omega) (.ADD rd rd .x31)
    hc14 s4 hpc4 (by cases regions <;> rfl) rfl
  have hrun : runBlock (loadCellPtrReg rd idxReg base stride) s = execInstrBr s4 (.ADD rd rd .x31) := by
    rw [loadCellPtrReg, runBlock_append, runBlock_append]; rfl
  rw [hrun]
  have hs2_idx : s2.getReg idxReg = BitVec.ofNat 64 idx :=
    (h2.2.2.2.2 idxReg hidx31).trans ((h1.2.2.2.2 idxReg hidxRd).trans hidx)
  have hs2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap :=
    (h2.2.2.2.2 .x29 (by decide)).trans ((h1.2.2.2.2 .x29 hrd29.symm).trans hbase)
  have hs2_rd : s2.getReg rd = BitVec.ofNat 64 (base + 16) :=
    (h2.2.2.2.2 rd hrd31).trans h1.2.2.2.1
  have hs2_31 : s2.getReg .x31 = BitVec.ofNat 64 stride := h2.2.2.2.1
  have hs3_31 : s3.getReg .x31 = BitVec.ofNat 64 (idx * stride) := by
    simp only [s3, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0),
      hs2_idx, hs2_31, ← BitVec.ofNat_mul]
  have hs4_31 : s4.getReg .x31 = BitVec.ofNat 64 (heap + idx * stride) := by
    have hs3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := by
      simp only [s3, execInstrBr, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x29)]
      exact hs2_29
    simp only [s4, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0),
      hs3_29, hs3_31, ← BitVec.ofNat_add]
  have hs4_rd : s4.getReg rd = BitVec.ofNat 64 (base + 16) := by
    simp only [s4, s3, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ hrd31.symm]
    exact hs2_rd
  refine ⟨(((h1.1.trans h2.1).trans h3).trans h4).trans h5, ?_,
    (by simp only [execInstrBr, s4, s3, setPC_mem, setReg_mem]; exact h2.2.2.1.trans h1.2.2.1), ?_, ?_⟩
  · change s4.pc + 4 = pcAt (start + 15); rw [hpc4]; exact pc_add (start + 14) 1
  · simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd0,
      hs4_rd, hs4_31, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by rw [Nat.mul_comm]; omega)
  · intro r hr1 hr2
    simp only [s4, s3, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ hr1.symm, MachineState.getReg_setReg_ne _ _ _ _ hr2.symm]
    exact (h2.2.2.2.2 r hr2).trans (h1.2.2.2.2 r hr1)

theorem loadWordAddrReg_at {whole : Image} {regions : Option MemoryRegions} {start heap idx : Nat}
    (hb : start + 10 < 2 ^ 40) (rd idxReg : Reg)
    (hrd0 : rd ≠ .x0) (hrd29 : rd ≠ .x29) (hrd31 : rd ≠ .x31) (hidxRd : idxReg ≠ rd)
    (base : Nat) (hbv : base < 2 ^ 44) (hidxBound : idx < 2 ^ 60)
    (hcode : CodeSlice whole start (loadWordAddrReg rd idxReg base))
    (s : State) (hpc : s.pc = pcAt start) (hbase : s.getReg .x29 = BitVec.ofNat 64 heap)
    (hidx : s.getReg idxReg = BitVec.ofNat 64 idx) :
    let t := runBlock (loadWordAddrReg rd idxReg base) s
    Cps whole regions s t 10 10 ∧
    t.pc = pcAt (start + 10) ∧
    t.mem = s.mem ∧
    t.getReg rd = BitVec.ofNat 64 (heap + (base + 8 * idx)) ∧
    (∀ r, r ≠ rd → r ≠ .x31 → t.getReg r = s.getReg r) := by
  unfold loadWordAddrReg at hcode
  have h1 := loadConst7_at (whole := whole) (regions := regions) (start := start) (by omega)
    rd hrd0 base hbv hcode.left s hpc
  let s1 := runBlock (loadConst7 rd base) s
  have htail := hcode.right.of_eq (by rw [len_loadConst7])
  have hc7 : (whole.code[start + 7]?).bind decodeInstruction = some (.base (.SLLI .x31 idxReg 3#6)) :=
    htail.head
  have hc8 : (whole.code[start + 8]?).bind decodeInstruction = some (.base (.ADD .x31 .x29 .x31)) :=
    (htail.tail.of_eq (by omega)).head
  have hc9 : (whole.code[start + 9]?).bind decodeInstruction = some (.base (.ADD rd rd .x31)) :=
    (htail.tail.tail.of_eq (by omega)).head
  have h2 := step_at (whole := whole) (regions := regions) (by omega) (.SLLI .x31 idxReg 3#6)
    hc7 s1 h1.2.1 (by cases regions <;> rfl) rfl
  let s2 := execInstrBr s1 (.SLLI .x31 idxReg 3#6)
  have hpc2 : s2.pc = pcAt (start + 8) := by
    change s1.pc + 4 = pcAt (start + 8); rw [h1.2.1]; exact pc_add (start + 7) 1
  have h3 := step_at (whole := whole) (regions := regions) (by omega) (.ADD .x31 .x29 .x31)
    hc8 s2 hpc2 (by cases regions <;> rfl) rfl
  let s3 := execInstrBr s2 (.ADD .x31 .x29 .x31)
  have hpc3 : s3.pc = pcAt (start + 9) := by
    change s2.pc + 4 = pcAt (start + 9); rw [hpc2]; exact pc_add (start + 8) 1
  have h4 := step_at (whole := whole) (regions := regions) (by omega) (.ADD rd rd .x31)
    hc9 s3 hpc3 (by cases regions <;> rfl) rfl
  have hrun : runBlock (loadWordAddrReg rd idxReg base) s = execInstrBr s3 (.ADD rd rd .x31) := by
    rw [loadWordAddrReg, runBlock_append]; rfl
  rw [hrun]
  have hs1_idx : s1.getReg idxReg = BitVec.ofNat 64 idx := (h1.2.2.2.2 idxReg hidxRd).trans hidx
  have hs1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (h1.2.2.2.2 .x29 hrd29.symm).trans hbase
  have hshift : (BitVec.ofNat 64 idx) <<< 3 = BitVec.ofNat 64 (8 * idx) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.mod_eq_of_lt (by omega : idx * 2 ^ 3 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 8 * idx < 2 ^ 64)]
    omega
  have hs2_31 : s2.getReg .x31 = BitVec.ofNat 64 (8 * idx) := by
    simp only [s2, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0),
      hs1_idx, BitVec.toNat_ofNat]
    exact hshift
  have hs3_31 : s3.getReg .x31 = BitVec.ofNat 64 (heap + 8 * idx) := by
    have hs2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := by
      simp only [s2, execInstrBr, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x29)]
      exact hs1_29
    simp only [s3, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0),
      hs2_29, hs2_31, ← BitVec.ofNat_add]
  have hs3_rd : s3.getReg rd = BitVec.ofNat 64 base := by
    simp only [s3, s2, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ hrd31.symm]
    exact h1.2.2.2.1
  refine ⟨((h1.1.trans h2).trans h3).trans h4, ?_,
    (by simp only [execInstrBr, s3, s2, setPC_mem, setReg_mem]; exact h1.2.2.1), ?_, ?_⟩
  · change s3.pc + 4 = pcAt (start + 10); rw [hpc3]; exact pc_add (start + 9) 1
  · simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd0,
      hs3_rd, hs3_31, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · intro r hr1 hr2
    simp only [s3, s2, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ hr1.symm, MachineState.getReg_setReg_ne _ _ _ _ hr2.symm]
    exact h1.2.2.2.2 r hr1

theorem matrixIdx_at {whole : Image} {regions : Option MemoryRegions} {start row col : Nat}
    (hb : start + 2 < 2 ^ 40) (rd rowReg colReg : Reg)
    (hrd0 : rd ≠ .x0) (hcolRd : colReg ≠ rd) (hrow : row < 2 ^ 54)
    (hcode : CodeSlice whole start (matrixIdx rd rowReg colReg))
    (s : State) (hpc : s.pc = pcAt start)
    (hr : s.getReg rowReg = BitVec.ofNat 64 row) (hc : s.getReg colReg = BitVec.ofNat 64 col) :
    let t := runBlock (matrixIdx rd rowReg colReg) s
    Cps whole regions s t 2 2 ∧
    t.pc = pcAt (start + 2) ∧
    t.mem = s.mem ∧
    t.getReg rd = BitVec.ofNat 64 (1024 * row + col) ∧
    (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have hc0 : (whole.code[start]?).bind decodeInstruction = some (.base (.SLLI rd rowReg 10#6)) :=
    hcode.head
  have hc1 : (whole.code[start + 1]?).bind decodeInstruction = some (.base (.ADD rd rd colReg)) :=
    hcode.tail.head
  have h1 := step_at (whole := whole) (regions := regions) (by omega) (.SLLI rd rowReg 10#6)
    hc0 s hpc (by cases regions <;> rfl) rfl
  let s1 := execInstrBr s (.SLLI rd rowReg 10#6)
  have hpc1 : s1.pc = pcAt (start + 1) := by
    change s.pc + 4 = pcAt (start + 1); rw [hpc]; exact pc_add start 1
  have h2 := step_at (whole := whole) (regions := regions) (by omega) (.ADD rd rd colReg)
    hc1 s1 hpc1 (by cases regions <;> rfl) rfl
  have hshift : (BitVec.ofNat 64 row) <<< 10 = BitVec.ofNat 64 (1024 * row) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : row < 2 ^ 64), Nat.mod_eq_of_lt (by omega : row * 2 ^ 10 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 1024 * row < 2 ^ 64)]
    omega
  refine ⟨h1.trans h2, ?_, (by simp only [matrixIdx, runBlock, List.foldl, execInstrBr, setPC_mem, setReg_mem]), ?_, ?_⟩
  · change s1.pc + 4 = pcAt (start + 2); rw [hpc1]; exact pc_add (start + 1) 1
  · simp only [matrixIdx, runBlock, List.foldl, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq hrd0, MachineState.getReg_setReg_ne _ _ _ _ hcolRd.symm,
      hr, hc, BitVec.toNat_ofNat, hshift, ← BitVec.ofNat_add]
  · intro r hne
    simp only [matrixIdx, runBlock, List.foldl, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ hne.symm]

/-! ### `isNegativeX20` & `isPositiveX20` Sign Tests on `AnyCell` -/

theorem isNegativeX20_at {cfg : BkzConfig} {regions : Option MemoryRegions} {start heap : Nat}
    {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : start + 7 < 2 ^ 40)
    (hcode : CodeSlice (bkzImage cfg) start isNegativeX20)
    (s : State) (hpc : s.pc = pcAt start)
    (realizes : RealizesAll cfg s heap cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (ac : AnyCell) (hp : ac.placed cfg) (hptr : s.getReg .x20 = ac.pointer cfg heap) :
    let t := runBlock isNegativeX20 s
    Cps (bkzImage cfg) regions s t 7 7 ∧
    t.pc = pcAt (start + 7) ∧
    t.mem = s.mem ∧
    t.getReg .x2 = (if cells ac < 0 then 1 else 0) ∧
    (∀ r, r ∉ [.x2, .x3, .x4] → t.getReg r = s.getReg r) := by
  have hacc : CellNegative64.Access (bkzImage cfg) regions s := by
    refine ⟨?_, ?_⟩
    · intro off hoff
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rw [hptr]
      rcases hoff with rfl | rfl | rfl
      · simpa [atOffset] using (acc.anyCell_digit ac hp 0 (ac.capacity_pos cfg)).1
      · exact (acc.anyCell_sign ac hp).1
      · exact (acc.anyCell_length ac hp).1
    · intro off hoff
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rw [hptr]
      rcases hoff with rfl | rfl | rfl
      · simpa [atOffset] using (acc.anyCell_digit ac hp 0 (ac.capacity_pos cfg)).2.2
      · exact (acc.anyCell_sign ac hp).2.2
      · exact (acc.anyCell_length ac hp).2.2
  have hsafe := CellNegative64.safe (bkzImage cfg) regions s hacc
  have hadv : ∀ i ∈ CellNegative64.block, StraightExecution.Advances i :=
    SignedControl.advances_of_all _ rfl
  have hcps : Cps (bkzImage cfg) regions s (CellNegative64.state s) 7 7 := by
    intro fuel
    have h := block_at CellNegative64.block hadv (bkzImage cfg) start hb hcode s hpc fuel regions hsafe
    exact h
  have hpc_t : (CellNegative64.state s).pc = pcAt (start + 7) := by
    rw [CellNegative64.state_pc, hpc]
    exact pc_add start 7
  have hval : (CellNegative64.state s).getReg .x2 = (if cells ac < 0 then 1 else 0) := by
    have hv := CellNegative64.state_value s (ac.capacity cfg) (by rw [hptr]; exact (realizes.cellValid ac hp).1)
    rw [hptr, (realizes.cellValid ac hp).2] at hv
    exact hv
  exact ⟨hcps, hpc_t, rfl, hval, CellNegative64.state_register s⟩

theorem isPositiveX20_at {cfg : BkzConfig} {regions : Option MemoryRegions} {start heap : Nat}
    {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : start + 8 < 2 ^ 40)
    (hcode : CodeSlice (bkzImage cfg) start isPositiveX20)
    (s : State) (hpc : s.pc = pcAt start)
    (realizes : RealizesAll cfg s heap cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (ac : AnyCell) (hp : ac.placed cfg) (hptr : s.getReg .x20 = ac.pointer cfg heap) :
    let t := runBlock isPositiveX20 s
    Cps (bkzImage cfg) regions s t 8 8 ∧
    t.pc = pcAt (start + 8) ∧
    t.mem = s.mem ∧
    t.getReg .x2 = (if 0 < cells ac then 1 else 0) ∧
    (∀ r, r ∉ [.x2, .x3, .x4] → t.getReg r = s.getReg r) := by
  have hm8 : ac.pointer cfg heap + signExtend12 (-8 : BitVec 12) = ac.pointer cfg heap - 8 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  have hm16 : ac.pointer cfg heap + signExtend12 (-16 : BitVec 12) = ac.pointer cfg heap - 16 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  have hm0 : ac.pointer cfg heap + signExtend12 (0 : BitVec 12) = atOffset (ac.pointer cfg heap) 0 := by
    simp [signExtend12, atOffset]
  have hsafe : Safe (bkzImage cfg) regions isPositiveX20 s := by
    have hrwSign := acc.anyCell_sign ac hp
    have hrwLen := acc.anyCell_length ac hp
    have hrwDig := acc.anyCell_digit ac hp 0 (ac.capacity_pos cfg)
    have h0 : instructionMemoryAllowed regions (bkzImage cfg) s (.base (.LD .x2 .x20 (-8))) = true ∧
        ordinaryStep s (.base (.LD .x2 .x20 (-8))) = some (execInstrBr s (.LD .x2 .x20 (-8))) := by
      refine ⟨?_, ?_⟩
      · cases regions with
        | none => rfl
        | some r => change MemoryCopy.allows (some r) (bkzImage cfg) (s.getReg .x20 + signExtend12 (-8)) false = true
                    rw [hptr, hm8]; exact hrwSign.1
      · change (if accessValid (s.getReg .x20 + signExtend12 (-8)) 8 then some _ else none) = _
        rw [hptr, hm8, hrwSign.2.2]; rfl
    let t1 := execInstrBr s (.LD .x2 .x20 (-8))
    have h1 := FixedMemorySafety.pure_ok (bkzImage cfg) regions t1 (.XORI .x2 .x2 1) rfl
    let t2 := execInstrBr t1 (.XORI .x2 .x2 1)
    have h2 : instructionMemoryAllowed regions (bkzImage cfg) t2 (.base (.LD .x3 .x20 (-16))) = true ∧
        ordinaryStep t2 (.base (.LD .x3 .x20 (-16))) = some (execInstrBr t2 (.LD .x3 .x20 (-16))) := by
      have p2 : t2.getReg .x20 = ac.pointer cfg heap := hptr
      refine ⟨?_, ?_⟩
      · cases regions with
        | none => rfl
        | some r => change MemoryCopy.allows (some r) (bkzImage cfg) (t2.getReg .x20 + signExtend12 (-16)) false = true
                    rw [p2, hm16]; exact hrwLen.1
      · change (if accessValid (t2.getReg .x20 + signExtend12 (-16)) 8 then some _ else none) = _
        rw [p2, hm16, hrwLen.2.2]; rfl
    let t3 := execInstrBr t2 (.LD .x3 .x20 (-16))
    have h3 := FixedMemorySafety.pure_ok (bkzImage cfg) regions t3 (.ADDI .x3 .x3 (-1)) rfl
    let t4 := execInstrBr t3 (.ADDI .x3 .x3 (-1))
    have h4 : instructionMemoryAllowed regions (bkzImage cfg) t4 (.base (.LD .x4 .x20 0)) = true ∧
        ordinaryStep t4 (.base (.LD .x4 .x20 0)) = some (execInstrBr t4 (.LD .x4 .x20 0)) := by
      have p4 : t4.getReg .x20 = ac.pointer cfg heap := hptr
      refine ⟨?_, ?_⟩
      · cases regions with
        | none => rfl
        | some r => change MemoryCopy.allows (some r) (bkzImage cfg) (t4.getReg .x20 + signExtend12 0) false = true
                    rw [p4, hm0]; exact hrwDig.1
      · change (if accessValid (t4.getReg .x20 + signExtend12 0) 8 then some _ else none) = _
        rw [p4, hm0, hrwDig.2.2]; rfl
    let t5 := execInstrBr t4 (.LD .x4 .x20 0)
    have h5 := FixedMemorySafety.pure_ok (bkzImage cfg) regions t5 (.OR .x3 .x3 .x4) rfl
    let t6 := execInstrBr t5 (.OR .x3 .x3 .x4)
    have h6 := FixedMemorySafety.pure_ok (bkzImage cfg) regions t6 (.SLTU .x3 .x0 .x3) rfl
    let t7 := execInstrBr t6 (.SLTU .x3 .x0 .x3)
    have h7 := FixedMemorySafety.pure_ok (bkzImage cfg) regions t7 (.AND .x2 .x2 .x3) rfl
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, trivial⟩
  have hadv : ∀ i ∈ isPositiveX20, StraightExecution.Advances i :=
    SignedControl.advances_of_all _ rfl
  have hcps : Cps (bkzImage cfg) regions s (runBlock isPositiveX20 s) 8 8 := by
    intro fuel
    have h := block_at isPositiveX20 hadv (bkzImage cfg) start hb hcode s hpc fuel regions hsafe
    have hcyc : (isPositiveX20.map fun i => instructionCycles (.base i)).sum = 8 := rfl
    rw [len_isPositiveX20, hcyc] at h
    exact h
  have hpc_t : (runBlock isPositiveX20 s).pc = pcAt (start + 8) := by
    rw [block_pc isPositiveX20 hadv s, hpc, len_isPositiveX20]; exact pc_add start 8
  have hreg_other : ∀ r, r ∉ [.x2, .x3, .x4] → (runBlock isPositiveX20 s).getReg r = s.getReg r := by
    intro r hr; cases r <;> simp at hr <;> rfl
  have hval : (runBlock isPositiveX20 s).getReg .x2 = (if 0 < cells ac then 1 else 0) := by
    have hvalid := (realizes.cellValid ac hp).1
    have hcv := (realizes.cellValid ac hp).2
    have hzeroIff := CellNegative64.marker_zero s (ac.pointer cfg heap) (ac.capacity cfg) hvalid
    have hm1 : ∀ w : Word, w + signExtend12 (-1 : BitVec 12) = w - 1 := fun w => by
      rw [BitVec.sub_eq_add_neg]; rfl
    have hres : (runBlock isPositiveX20 s).getReg .x2 =
        (s.getMem (ac.pointer cfg heap - 8) ^^^ 1#64) &&&
        (if 0 < (CellNegative64.marker s (ac.pointer cfg heap)).toNat then 1 else 0) := by
      have hx0 : s.getReg .x0 = 0#64 := rfl
      simp only [isPositiveX20, runBlock, List.foldl, execInstrBr, MachineState.getReg_setPC,
        MachineState.getReg_setReg_eq (by decide : Reg.x2 ≠ .x0),
        MachineState.getReg_setReg_eq (by decide : Reg.x3 ≠ .x0),
        MachineState.getReg_setReg_eq (by decide : Reg.x4 ≠ .x0),
        MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x2 ≠ .x20),
        MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x2 ≠ .x0),
        MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x3 ≠ .x2),
        MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x3 ≠ .x20),
        MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x3 ≠ .x0),
        MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x4 ≠ .x2),
        MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x4 ≠ .x3),
        MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x4 ≠ .x0),
        hx0, hptr, hm8, hm16, hm1,
        show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero,
        show signExtend12 (1 : BitVec 12) = 1#64 from rfl,
        CellNegative64.marker, BitVec.ult_iff_toNat_lt, BitVec.toNat_zero]
      rfl
    rw [hres, ← hcv]
    by_cases hzero : Digit32.value (Digit32Cell.words s (ac.pointer cfg heap)) = 0
    · have hm0' := hzeroIff.mpr hzero
      simp [hm0', Digit32Cell.value, Digit32Cell.signedValue, hzero]
    · have hne : CellNegative64.marker s (ac.pointer cfg heap) ≠ 0 := fun h => hzero (hzeroIff.mp h)
      have hpos : 0 < (CellNegative64.marker s (ac.pointer cfg heap)).toNat := by
        by_contra hno
        apply hne; apply BitVec.eq_of_toNat_eq; change _ = 0; omega
      have hmagPos : 0 < (Digit32.value (Digit32Cell.words s (ac.pointer cfg heap)) : Int) := by
        exact_mod_cast Nat.pos_of_ne_zero hzero
      rcases hvalid.signBit with hsign | hsign
      · change s.getMem (ac.pointer cfg heap - 8) = 0#64 at hsign
        have h0ne : ((0#64 != (0 : Word)) = true) = False := by decide
        simp only [hpos, ↓reduceIte, hsign, Digit32Cell.value, Digit32Cell.sign, Digit32Cell.signedValue,
          h0ne, hmagPos]
        decide
      · change s.getMem (ac.pointer cfg heap - 8) = 1#64 at hsign
        have h1ne : ((1#64 != (0 : Word)) = true) = True := by decide
        have hnotpos : ¬ (0 : Int) < -(Digit32.value (Digit32Cell.words s (ac.pointer cfg heap)) : Int) := by omega
        simp only [hpos, ↓reduceIte, hsign, Digit32Cell.value, Digit32Cell.sign, Digit32Cell.signedValue,
          h1ne, hnotpos]
        decide
  exact ⟨hcps, hpc_t, rfl, hval, hreg_other⟩

/-! ## Unified Leaf Call Result & All 7 Leaf Wrappers on `bkzImage cfg` -/

structure BkzCallResult (cfg : BkzConfig) (regions : Option MemoryRegions) (caller heap : Nat)
    (s t : State) (cells : AnyCell → Int) (words : BkzWord → Word) (steps cycles : Nat) : Prop where
  execution : Cps (bkzImage cfg) regions s t steps cycles
  pc : t.pc = pcAt (caller + 1)
  realizes : RealizesAll cfg t heap cells words
  controls : ControlFrame s t heap
  registers : ∀ r, r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r

/-- 1. `LEAF_SET_SMALL` (`3025`) on any `target : AnyCell` (`val < 2^32`). -/
theorem call_set_small_at {cfg : BkzConfig} {regions : Option MemoryRegions} {caller heap : Nat}
    {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : caller < 2 ^ 18)
    (hcall : ((bkzImage cfg).code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller LEAF_SET_SMALL))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : RealizesAll cfg s heap cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (target : AnyCell) (htp : target.placed cfg)
    (hptr : s.getReg .x20 = target.pointer cfg heap)
    (hdig : Digit32.Digit (s.getReg .x10)) :
    ∃ t, BkzCallResult cfg regions caller heap s t
      (updateMap cells target (s.getReg .x10).toNat) words 6 6 ∧
      t.getReg .x20 = target.pointer cfg heap := by
  let off := jalOff caller LEAF_SET_SMALL
  let entered := CallExecution.callState off s
  have henc_pc : entered.pc = pcAt LEAF_SET_SMALL :=
    CallExecution.call_pc off s caller LEAF_SET_SMALL hpc (pcAt_add_jalOff hb (by unfold LEAF_SET_SMALL; decide))
  have hsafe : Safe (bkzImage cfg) regions CellSetSmall64.block entered := by
    have h0 := FixedMemorySafety.pure_ok (bkzImage cfg) regions entered (.ADDI .x2 .x0 1) rfl
    let t1 := execInstrBr entered (.ADDI .x2 .x0 1)
    have hp1 : t1.getReg .x20 = target.pointer cfg heap := hptr
    have hm16 : target.pointer cfg heap + signExtend12 (-16 : BitVec 12) = target.pointer cfg heap - 16 := by
      rw [BitVec.sub_eq_add_neg]; rfl
    have hm8 : target.pointer cfg heap + signExtend12 (-8 : BitVec 12) = target.pointer cfg heap - 8 := by
      rw [BitVec.sub_eq_add_neg]; rfl
    have hm0 : target.pointer cfg heap + signExtend12 (0 : BitVec 12) = atOffset (target.pointer cfg heap) 0 := by
      simp [signExtend12, atOffset]
    have hl := acc.anyCell_length target htp
    have hs := acc.anyCell_sign target htp
    have hd := acc.anyCell_digit target htp 0 (target.capacity_pos cfg)
    have h1 : instructionMemoryAllowed regions (bkzImage cfg) t1 (.base (.SD .x20 .x2 (-16))) = true ∧
        ordinaryStep t1 (.base (.SD .x20 .x2 (-16))) = some (execInstrBr t1 (.SD .x20 .x2 (-16))) := by
      refine ⟨?_, ?_⟩
      · cases regions with
        | none => rfl
        | some r => change MemoryCopy.allows (some r) (bkzImage cfg) (t1.getReg .x20 + signExtend12 (-16)) true = true
                    rw [hp1, hm16]; exact hl.2.1
      · change (if accessValid (t1.getReg .x20 + signExtend12 (-16)) 8 then some _ else none) = _
        rw [hp1, hm16, hl.2.2]; rfl
    let t2 := execInstrBr t1 (.SD .x20 .x2 (-16))
    have h2 : instructionMemoryAllowed regions (bkzImage cfg) t2 (.base (.SD .x20 .x0 (-8))) = true ∧
        ordinaryStep t2 (.base (.SD .x20 .x0 (-8))) = some (execInstrBr t2 (.SD .x20 .x0 (-8))) := by
      have hp2 : t2.getReg .x20 = target.pointer cfg heap := hptr
      refine ⟨?_, ?_⟩
      · cases regions with
        | none => rfl
        | some r => change MemoryCopy.allows (some r) (bkzImage cfg) (t2.getReg .x20 + signExtend12 (-8)) true = true
                    rw [hp2, hm8]; exact hs.2.1
      · change (if accessValid (t2.getReg .x20 + signExtend12 (-8)) 8 then some _ else none) = _
        rw [hp2, hm8, hs.2.2]; rfl
    let t3 := execInstrBr t2 (.SD .x20 .x0 (-8))
    have h3 : instructionMemoryAllowed regions (bkzImage cfg) t3 (.base (.SD .x20 .x10 0)) = true ∧
        ordinaryStep t3 (.base (.SD .x20 .x10 0)) = some (execInstrBr t3 (.SD .x20 .x10 0)) := by
      have hp3 : t3.getReg .x20 = target.pointer cfg heap := hptr
      refine ⟨?_, ?_⟩
      · cases regions with
        | none => rfl
        | some r => change MemoryCopy.allows (some r) (bkzImage cfg) (t3.getReg .x20 + signExtend12 0) true = true
                    rw [hp3, hm0]; exact hd.2.1
      · change (if accessValid (t3.getReg .x20 + signExtend12 0) 8 then some _ else none) = _
        rw [hp3, hm0, hd.2.2]; rfl
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, trivial⟩
  let leaf := CellSetSmall64.state entered
  have hleaf_cps : ∀ fuel, execute (bkzImage cfg) (4 + fuel) entered regions =
      (execute (bkzImage cfg) fuel leaf regions).charge 4 :=
    fun fuel => CellSetSmall64.run_at (bkzImage cfg) LEAF_SET_SMALL (by unfold LEAF_SET_SMALL; decide)
      (leaf_set_small_placed cfg) entered henc_pc fuel regions hsafe
  have hleaf_pc : leaf.pc = pcAt (LEAF_SET_SMALL + 4) := by
    rw [CellSetSmall64.state_pc, henc_pc]; exact pc_add LEAF_SET_SMALL 4
  have hframe : ∀ addr,
      (∀ i < target.capacity cfg, addr ≠ atOffset (target.pointer cfg heap) i) →
      addr ≠ target.pointer cfg heap - 16 → addr ≠ target.pointer cfg heap - 8 →
      leaf.getMem addr = entered.getMem addr := by
    intro addr hd hl hs
    have h0 := hd 0 (target.capacity_pos cfg)
    simp only [atOffset, Nat.mul_zero, BitVec.add_zero] at h0
    exact CellSetSmall64.state_frame entered addr
      (by rw [show entered.getReg .x20 = target.pointer cfg heap from hptr]; exact h0)
      (by rw [show entered.getReg .x20 = target.pointer cfg heap from hptr]; exact hs)
      (by rw [show entered.getReg .x20 = target.pointer cfg heap from hptr]; exact hl)
  have hreal_leaf : RealizesAll cfg leaf heap (updateMap cells target (s.getReg .x10).toNat) words := by
    apply (realizes.of_mem_eq rfl).of_outside_cell acc.space target htp _
    · have hv := CellSetSmall64.state_valid entered (target.capacity cfg) (target.capacity_pos cfg) hdig
      rwa [show entered.getReg .x20 = target.pointer cfg heap from hptr] at hv
    · have hv := CellSetSmall64.state_value entered
      rwa [show entered.getReg .x20 = target.pointer cfg heap from hptr] at hv
    · exact hframe
  refine ⟨CallExecution.returnState leaf, ⟨?_, ?_, hreal_leaf.of_mem_eq rfl, ?_, ?_⟩, ?_⟩
  · exact CallExecution.call_at (bkzImage cfg) caller (LEAF_SET_SMALL + 4) (by omega)
      (by unfold LEAF_SET_SMALL; decide) off hcall (leaf_set_small_return cfg) s leaf hpc 4 4 regions
      hleaf_cps hleaf_pc
  · exact CallExecution.call_return_pc off s leaf caller hpc (CellSetSmall64.state_register entered .x1 (by decide))
  · exact CellControl64.call_frame off (controlFrame_of_outside_cell acc.space target htp hframe)
  · intro r hr
    have hne1 : r ≠ .x1 := by rcases hr with rfl | rfl <;> decide
    have hne2 : r ≠ .x2 := by rcases hr with rfl | rfl <;> decide
    exact CallExecution.call_preserved_register off s leaf r hne1 (CellSetSmall64.state_register entered r hne2)
  · exact CallExecution.call_preserved_register off s leaf .x20 (by decide)
      (CellSetSmall64.state_register entered .x20 (by decide)) |>.trans hptr

/-- 2. `LEAF_COPY` (`3052`) from any `src : AnyCell` to any `dst : AnyCell` (`src ≠ dst`). -/
theorem call_copy_at {cfg : BkzConfig} {regions : Option MemoryRegions} {caller heap : Nat}
    {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : caller < 2 ^ 18)
    (hcall : ((bkzImage cfg).code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller LEAF_COPY))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : RealizesAll cfg s heap cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (src dst : AnyCell) (hsp : src.placed cfg) (hdp : dst.placed cfg) (hne : dst ≠ src)
    (hsrc : s.getReg .x18 = src.pointer cfg heap) (hdst : s.getReg .x20 = dst.pointer cfg heap)
    (count : Nat) (hlen : Digit32Cell.usedLength s (src.pointer cfg heap) = count)
    (hfits : count ≤ dst.capacity cfg) :
    ∃ t, BkzCallResult cfg regions caller heap s t
      (updateMap cells dst (cells src)) words (6 * count + 8) (6 * count + 8) ∧
      t.getReg .x20 = dst.pointer cfg heap := by
  let off := jalOff caller LEAF_COPY
  let entered := CallExecution.callState off s
  have hent : RealizesAll cfg entered heap cells words := realizes.of_mem_eq rfl
  have henc_pc : entered.pc = Digit32SignedAdd.pcAt LEAF_COPY 0 := by
    simpa only [Digit32SignedAdd.pcAt, Nat.add_zero] using
      CallExecution.call_pc off s caller LEAF_COPY hpc (pcAt_add_jalOff hb (by unfold LEAF_COPY; decide))
  have hsv := (hent.cellValid src hsp).1
  have hpos : 0 < count := by rw [← hlen]; exact hsv.positive
  have hsfits : count ≤ src.capacity cfg := by rw [← hlen]; exact hsv.fits
  have hcbound : count < 2 ^ 64 := by have := src.pointer_space cfg heap hsp acc.space; omega
  have hhead : Digit32CellCopy.HeaderAccess (bkzImage cfg) regions (src.pointer cfg heap) (dst.pointer cfg heap) := by
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact ⟨(acc.anyCell_length src hsp).1, (acc.anyCell_length dst hdp).2.1,
             (acc.anyCell_length src hsp).2.2, (acc.anyCell_length dst hdp).2.2⟩
    · exact ⟨(acc.anyCell_sign src hsp).1, (acc.anyCell_sign dst hdp).2.1,
             (acc.anyCell_sign src hsp).2.2, (acc.anyCell_sign dst hdp).2.2⟩
  have hacc : Digit32CellCopy.Access (bkzImage cfg) regions (src.pointer cfg heap) (dst.pointer cfg heap) count := by
    intro i hi
    have ar := acc.anyCell_digit src hsp i (by omega)
    have dw := acc.anyCell_digit dst hdp i (by omega)
    exact ⟨ar.1, dw.2.1, ar.2.2, dw.2.2⟩
  have hrun := Digit32CellCopy.run_cps (bkzImage cfg) regions LEAF_COPY (by unfold LEAF_COPY; decide)
    (leaf_copy_placed cfg) count hpos hcbound entered (by rw [show entered.getReg .x18 = src.pointer cfg heap from hsrc]; exact hlen)
    henc_pc (by rw [show entered.getReg .x18 = src.pointer cfg heap from hsrc,
                    show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact hhead)
    (by rw [show entered.getReg .x18 = src.pointer cfg heap from hsrc,
            show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact hacc)
  let leaf := Digit32CellCopy.run count entered
  have hsep : Digit32CellCopy.CellAlias (entered.getReg .x20) (entered.getReg .x18) count := by
    rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst,
        show entered.getReg .x18 = src.pointer cfg heap from hsrc]
    exact dst.cellAlias_of_ne cfg heap src hdp hsp hne acc.space count hfits hsfits
  have hroom := dst.room_space cfg heap hdp acc.space count hfits
  have hframe : ∀ addr,
      (∀ i < dst.capacity cfg, addr ≠ atOffset (dst.pointer cfg heap) i) →
      addr ≠ dst.pointer cfg heap - 16 → addr ≠ dst.pointer cfg heap - 8 →
      leaf.getMem addr = entered.getMem addr := by
    intro addr hd hl hs
    apply Digit32CellCopy.run_frame count entered hsep addr
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]; intro i hi; exact hd i (by omega)
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact hl
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact hs
  have hvalid_leaf : Digit32Cell.Valid leaf (dst.pointer cfg heap) (dst.capacity cfg) := by
    have hv := Digit32CellCopy.run_valid count (src.capacity cfg) (dst.capacity cfg) entered
      (by rw [show entered.getReg .x18 = src.pointer cfg heap from hsrc]; exact hsv)
      (by rw [show entered.getReg .x18 = src.pointer cfg heap from hsrc]; exact hlen)
      hfits hsep (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact hroom.1)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact hroom.2)
    rwa [show entered.getReg .x20 = dst.pointer cfg heap from hdst] at hv
  have hval_leaf : Digit32Cell.value leaf (dst.pointer cfg heap) = cells src := by
    have hv := Digit32CellCopy.run_value count entered
      (by rw [show entered.getReg .x18 = src.pointer cfg heap from hsrc]; exact hlen)
      hsep (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact hroom.1)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact hroom.2)
    rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst,
        show entered.getReg .x18 = src.pointer cfg heap from hsrc] at hv
    exact hv.trans (hent.cellValid src hsp).2
  have hreal_leaf := hent.of_outside_cell acc.space dst hdp (cells src)
    hvalid_leaf hval_leaf hframe
  refine ⟨CallExecution.returnState leaf, ⟨?_, ?_, hreal_leaf.of_mem_eq rfl, ?_, ?_⟩, ?_⟩
  · rw [show 6 * count + 8 = 6 * count + 6 + 2 by omega]
    exact CallExecution.call_at (bkzImage cfg) caller (LEAF_COPY + 12) (by omega)
      (by unfold LEAF_COPY; decide) off hcall (leaf_copy_return cfg) s leaf hpc
      (6 * count + 6) (6 * count + 6) regions hrun.1 hrun.2
  · exact CallExecution.call_return_pc off s leaf caller hpc
      (Digit32CellCopy.run_register count entered .x1 (by decide))
  · exact CellControl64.call_frame off (controlFrame_of_outside_cell acc.space dst hdp hframe)
  · intro r hr
    have hne1 : r ≠ .x1 := by rcases hr with rfl | rfl <;> decide
    exact CallExecution.call_preserved_register off s leaf r hne1
      (Digit32CellCopy.run_register count entered r (by rcases hr with rfl | rfl <;> decide))
  · exact CallExecution.call_preserved_register off s leaf .x20 (by decide)
      (Digit32CellCopy.run_pointer count entered) |>.trans hdst

/-- 3. `LEAF_MUL` (`3065`) on any `a, b, dst : AnyCell` (`dst ≠ a`, `dst ≠ b`, `m + n ≤ dst.capacity`). -/
theorem call_mul_at {cfg : BkzConfig} {regions : Option MemoryRegions} {caller heap : Nat}
    {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : caller < 2 ^ 18)
    (hcall : ((bkzImage cfg).code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller LEAF_MUL))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : RealizesAll cfg s heap cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (a b dst : AnyCell) (hap : a.placed cfg) (hbp : b.placed cfg) (hdp : dst.placed cfg)
    (hneA : dst ≠ a) (hneB : dst ≠ b)
    (ha : s.getReg .x18 = a.pointer cfg heap) (hb' : s.getReg .x19 = b.pointer cfg heap)
    (hd : s.getReg .x20 = dst.pointer cfg heap)
    (m n : Nat) (hm : Digit32Cell.usedLength s (a.pointer cfg heap) = m)
    (hn : Digit32Cell.usedLength s (b.pointer cfg heap) = n)
    (hfits : m + n ≤ dst.capacity cfg) :
    ∃ t steps cycles, BkzCallResult cfg regions caller heap s t
      (updateMap cells dst (cells a * cells b)) words steps cycles ∧
      steps ≤ cycles ∧ cycles ≤ 14 * m * n + 21 * m + 11 * n + 18 := by
  let off := jalOff caller LEAF_MUL
  let entered := CallExecution.callState off s
  have hent : RealizesAll cfg entered heap cells words := realizes.of_mem_eq rfl
  have henc_pc : entered.pc = pcAt LEAF_MUL :=
    CallExecution.call_pc off s caller LEAF_MUL hpc (pcAt_add_jalOff hb (by unfold LEAF_MUL; decide))
  have hav := (hent.cellValid a hap).1
  have hbv := (hent.cellValid b hbp).1
  have hmp : 0 < m := by rw [← hm]; exact hav.positive
  have hnp : 0 < n := by rw [← hn]; exact hbv.positive
  have haf : m ≤ a.capacity cfg := by rw [← hm]; exact hav.fits
  have hbf : n ≤ b.capacity cfg := by rw [← hn]; exact hbv.fits
  have hmn : m + n < 2 ^ 64 := by have := dst.pointer_space cfg heap hdp acc.space; omega
  have ham : entered.getMem (entered.getReg .x18 - 16) = BitVec.ofNat 64 m := by
    rw [show entered.getReg .x18 = a.pointer cfg heap from ha]
    exact CellArithmetic64.header_of_length entered _ m hm
  have hbn : entered.getMem (entered.getReg .x19 - 16) = BitVec.ofNat 64 n := by
    rw [show entered.getReg .x19 = b.pointer cfg heap from hb']
    exact CellArithmetic64.header_of_length entered _ n hn
  have hrows : Digit32MultiplyRow.RowsAccess (bkzImage cfg) regions
      (a.pointer cfg heap) (b.pointer cfg heap) (dst.pointer cfg heap) m n := by
    intro i hi
    have ai := acc.anyCell_digit a hap i (by omega)
    refine ⟨ai.1, ai.2.2, ?_, ?_⟩
    · intro j hj
      have bj := acc.anyCell_digit b hbp j (by omega)
      have out := acc.anyCell_digit dst hdp (i + j) (by omega)
      simpa only [atOffset, Digit32SignedAdd.Arithmetic.offset_add] using
        (show MemoryCopy.allows regions (bkzImage cfg) (atOffset (b.pointer cfg heap) j) false = true ∧
          MemoryCopy.allows regions (bkzImage cfg) (atOffset (dst.pointer cfg heap) (i + j)) false = true ∧
          MemoryCopy.allows regions (bkzImage cfg) (atOffset (dst.pointer cfg heap) (i + j)) true = true ∧
          accessValid (atOffset (b.pointer cfg heap) j) 8 = true ∧
          accessValid (atOffset (dst.pointer cfg heap) (i + j)) 8 = true from
          ⟨bj.1, out.1, out.2.1, bj.2.2, out.2.2⟩)
    · have out := acc.anyCell_digit dst hdp (i + n) (by omega)
      simpa only [atOffset, Digit32SignedAdd.Arithmetic.offset_add] using out.2
  let leaf := Digit32FullMultiply.run m n entered
  have hleaf_cps : ∀ fuel, execute (bkzImage cfg) (Digit32FullMultiply.runSteps m n entered + fuel) entered regions =
      (execute (bkzImage cfg) fuel leaf regions).charge (Digit32FullMultiply.runCycles m n entered) :=
    fun fuel => Digit32FullMultiply.run_at (bkzImage cfg) LEAF_MUL (by unfold LEAF_MUL; decide)
      (leaf_mul_placed cfg) m n hmp hnp hmn entered ham hbn henc_pc fuel regions
      (by rw [show entered.getReg .x18 = a.pointer cfg heap from ha]
          exact ⟨(acc.anyCell_length a hap).1, (acc.anyCell_length a hap).2.2,
                 (acc.anyCell_sign a hap).1, (acc.anyCell_sign a hap).2.2⟩)
      (by rw [show entered.getReg .x19 = b.pointer cfg heap from hb']
          exact ⟨(acc.anyCell_length b hbp).1, (acc.anyCell_length b hbp).2.2,
                 (acc.anyCell_sign b hbp).1, (acc.anyCell_sign b hbp).2.2⟩)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact acc.anyCell_write dst hdp _ hfits)
      (by rw [show entered.getReg .x18 = a.pointer cfg heap from ha,
              show entered.getReg .x19 = b.pointer cfg heap from hb',
              show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hrows)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact acc.anyCell_read dst hdp _ hfits)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact (acc.anyCell_length dst hdp).2.1)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact (acc.anyCell_sign dst hdp).2.1)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact (acc.anyCell_length dst hdp).2.2)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact (acc.anyCell_sign dst hdp).2.2)
  have hleaf_pc : leaf.pc = pcAt (LEAF_MUL + 53) :=
    Digit32FullMultiply.run_pc m n hmp hnp hmn entered ham hbn LEAF_MUL henc_pc
  have hroom := dst.room_space cfg heap hdp acc.space (m + n) hfits
  have hapA : Digit32MultiplyRow.Apart (entered.getReg .x20) (m + n) (entered.getReg .x18) m := by
    rw [show entered.getReg .x20 = dst.pointer cfg heap from hd,
        show entered.getReg .x18 = a.pointer cfg heap from ha]
    exact dst.digits_apart cfg heap a hdp hap hneA acc.space (m + n) m hfits haf
  have hapB : Digit32MultiplyRow.Apart (entered.getReg .x20) (m + n) (entered.getReg .x19) n := by
    rw [show entered.getReg .x20 = dst.pointer cfg heap from hd,
        show entered.getReg .x19 = b.pointer cfg heap from hb']
    exact dst.digits_apart cfg heap b hdp hbp hneB acc.space (m + n) n hfits hbf
  have hdigA : Digit32.Digits (entered.readWords (entered.getReg .x18) m) := by
    rw [show entered.getReg .x18 = a.pointer cfg heap from ha, ← hm]; exact hav.digits
  have hdigB : Digit32.Digits (entered.readWords (entered.getReg .x19) n) := by
    rw [show entered.getReg .x19 = b.pointer cfg heap from hb', ← hn]; exact hbv.digits
  have hvalid_leaf : Digit32Cell.Valid leaf (dst.pointer cfg heap) (dst.capacity cfg) := by
    have hv := Digit32FullMultiply.run_valid m n (dst.capacity cfg) hmp hnp hmn hfits entered ham hbn
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hroom.1)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hroom.2)
      hapA hapB hdigA hdigB
    rwa [show entered.getReg .x20 = dst.pointer cfg heap from hd] at hv
  have hval_leaf : Digit32Cell.value leaf (dst.pointer cfg heap) = cells a * cells b := by
    have hv := Digit32FullMultiply.run_value m n hmp hnp hmn entered ham hbn
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hroom.1)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hroom.2)
      hapA hapB hdigA hdigB
    rw [show entered.getReg .x20 = dst.pointer cfg heap from hd,
        show entered.getReg .x18 = a.pointer cfg heap from ha,
        show entered.getReg .x19 = b.pointer cfg heap from hb'] at hv
    rw [hv, (hent.cellValid a hap).2, (hent.cellValid b hbp).2]
  have hframe : ∀ addr,
      (∀ i < dst.capacity cfg, addr ≠ atOffset (dst.pointer cfg heap) i) →
      addr ≠ dst.pointer cfg heap - 16 → addr ≠ dst.pointer cfg heap - 8 →
      leaf.getMem addr = entered.getMem addr := by
    intro addr hout hl hs
    apply Digit32FullMultiply.run_frame m n (by omega) entered ham hbn
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hroom.2) hapB addr
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; intro i hi; exact hout i (by omega)
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hl
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hs
  have hreal_leaf := (realizes.of_mem_eq rfl).of_outside_cell acc.space dst hdp (cells a * cells b)
    hvalid_leaf hval_leaf hframe
  refine ⟨CallExecution.returnState leaf,
    Digit32FullMultiply.runSteps m n entered + 2,
    Digit32FullMultiply.runCycles m n entered + 2,
    ⟨?_, ?_, hreal_leaf.of_mem_eq rfl, ?_, ?_⟩, ?_, ?_⟩
  · exact CallExecution.call_at (bkzImage cfg) caller (LEAF_MUL + 53) (by omega)
      (by unfold LEAF_MUL; decide) off hcall (leaf_mul_return cfg) s leaf hpc _ _ regions hleaf_cps hleaf_pc
  · exact CallExecution.call_return_pc off s leaf caller hpc
      (Digit32FullMultiply.run_register m n entered .x1 (Or.inl rfl))
  · exact CellControl64.call_frame off (controlFrame_of_outside_cell acc.space dst hdp hframe)
  · intro r hr
    have hne1 : r ≠ .x1 := by rcases hr with rfl | rfl <;> decide
    exact CallExecution.call_preserved_register off s leaf r hne1
      (Digit32FullMultiply.run_register m n entered r (Or.inr hr))
  · have := Digit32FullMultiply.steps_le_cycles m n entered; omega
  · have := Digit32FullMultiply.cycles_bound m n (by omega) entered; omega

/-- 4. `LEAF_ADD` (`3119`) / `LEAF_SUB` (`3121`) on any `a, b, dst : AnyCell`. -/
theorem call_add_sub_at {cfg : BkzConfig} {regions : Option MemoryRegions} {caller heap : Nat}
    {cells : AnyCell → Int} {words : BkzWord → Word}
    (subtract : Bool) (hb : caller < 2 ^ 18)
    (hcall : ((bkzImage cfg).code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller (if subtract then LEAF_SUB else LEAF_ADD)))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : RealizesAll cfg s heap cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (a b dst : AnyCell) (hap : a.placed cfg) (hbp : b.placed cfg) (hdp : dst.placed cfg)
    (hneA : dst ≠ a) (hneB : dst ≠ b)
    (ha : s.getReg .x18 = a.pointer cfg heap) (hb' : s.getReg .x19 = b.pointer cfg heap)
    (hd : s.getReg .x20 = dst.pointer cfg heap)
    (m n : Nat) (hm : Digit32Cell.usedLength s (a.pointer cfg heap) = m)
    (hn : Digit32Cell.usedLength s (b.pointer cfg heap) = n)
    (hfits : max m n + 1 ≤ dst.capacity cfg) :
    ∃ t cycles, BkzCallResult cfg regions caller heap s t
      (updateMap cells dst (if subtract then cells a - cells b else cells a + cells b)) words cycles cycles ∧
      cycles ≤ 26 * max m n + 82 := by
  let tgt := if subtract then LEAF_SUB else LEAF_ADD
  have htgt : tgt = LEAF_ADD + Digit32SignedAdd.Dispatch.entryIndex subtract := by
    cases subtract <;> rfl
  let off := jalOff caller tgt
  let entered := CallExecution.callState off s
  have hent : RealizesAll cfg entered heap cells words := realizes.of_mem_eq rfl
  have henc_pc : entered.pc = Digit32SignedAdd.pcAt LEAF_ADD (Digit32SignedAdd.Dispatch.entryIndex subtract) := by
    have htgt_lt : tgt < 2 ^ 18 := by
      change (if subtract then LEAF_SUB else LEAF_ADD) < 2 ^ 18
      unfold LEAF_ADD LEAF_SUB; cases subtract <;> decide
    have hpc_tgt := CallExecution.call_pc off s caller tgt hpc (pcAt_add_jalOff hb htgt_lt)
    rw [htgt] at hpc_tgt
    exact hpc_tgt
  have hav := (hent.cellValid a hap).1
  have hbv := (hent.cellValid b hbp).1
  have haf : m ≤ a.capacity cfg := by rw [← hm]; exact hav.fits
  have hbf : n ≤ b.capacity cfg := by rw [← hn]; exact hbv.fits
  have hga := a.room_space cfg heap hap acc.space m haf
  have hgb := b.room_space cfg heap hbp acc.space n hbf
  have hgd := dst.room_space cfg heap hdp acc.space (max m n + 1) hfits
  have hinput : Digit32SignedAdd.Dispatch.Input (bkzImage cfg) regions LEAF_ADD subtract entered m n
      (Digit32Cell.sign entered (a.pointer cfg heap)) (Digit32Cell.sign entered (b.pointer cfg heap)) := by
    refine ⟨henc_pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hm]; exact hav.positive
    · rw [← hn]; exact hbv.positive
    · rw [show entered.getReg .x18 = a.pointer cfg heap from ha]; exact CellArithmetic64.header_of_length entered _ m hm
    · rw [show entered.getReg .x19 = b.pointer cfg heap from hb']; exact CellArithmetic64.header_of_length entered _ n hn
    · rw [show entered.getReg .x18 = a.pointer cfg heap from ha]; exact CellInputs64.sign_word entered _ _ hav
    · rw [show entered.getReg .x19 = b.pointer cfg heap from hb']; exact CellInputs64.sign_word entered _ _ hbv
    · rw [show entered.getReg .x18 = a.pointer cfg heap from ha]; exact hga.1
    · rw [show entered.getReg .x19 = b.pointer cfg heap from hb']; exact hgb.1
    · rw [show entered.getReg .x18 = a.pointer cfg heap from ha]; exact hga.2
    · rw [show entered.getReg .x19 = b.pointer cfg heap from hb']; exact hgb.2
    · rw [show entered.getReg .x18 = a.pointer cfg heap from ha]; exact acc.anyCell_read a hap m haf
    · rw [show entered.getReg .x19 = b.pointer cfg heap from hb']; exact acc.anyCell_read b hbp n hbf
    · rw [show entered.getReg .x18 = a.pointer cfg heap from ha]; exact acc.anyCell_headers a hap
    · rw [show entered.getReg .x19 = b.pointer cfg heap from hb']; exact acc.anyCell_headers b hbp
    · rw [show entered.getReg .x18 = a.pointer cfg heap from ha, ← hm]; exact hav.digits
    · rw [show entered.getReg .x19 = b.pointer cfg heap from hb', ← hn]; exact hbv.digits
    · rw [show entered.getReg .x18 = a.pointer cfg heap from ha, ← hm]; exact hav.canonical
    · rw [show entered.getReg .x19 = b.pointer cfg heap from hb', ← hn]; exact hbv.canonical
  have houtput : Digit32SignedAdd.Dispatch.OutputInput (bkzImage cfg) regions entered m n (dst.capacity cfg) := by
    refine ⟨hfits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := dst.pointer_space cfg heap hdp acc.space; omega
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hgd.1
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hgd.2
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd, show entered.getReg .x18 = a.pointer cfg heap from ha]
      exact dst.add_apart cfg heap a hdp hap hneA acc.space _ _ hfits haf
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd, show entered.getReg .x19 = b.pointer cfg heap from hb']
      exact dst.add_apart cfg heap b hdp hbp hneB acc.space _ _ hfits hbf
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact acc.anyCell_write dst hdp _ hfits
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact acc.anyCell_read dst hdp _ hfits
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact (acc.anyCell_length dst hdp).2.1
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact (acc.anyCell_sign dst hdp).2.1
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact (acc.anyCell_length dst hdp).2.2
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact (acc.anyCell_sign dst hdp).2.2
  obtain ⟨leaf, leafCycles, hcomp⟩ := Digit32SignedAdd.callable (bkzImage cfg) regions LEAF_ADD subtract
    (by unfold LEAF_ADD; decide) (leaf_add_placed cfg) entered m n (dst.capacity cfg) _ _ hinput houtput
  have hval_leaf : Digit32Cell.value leaf (dst.pointer cfg heap) =
      if subtract then cells a - cells b else cells a + cells b := by
    have hv := hcomp.value
    rw [show entered.getReg .x20 = dst.pointer cfg heap from hd] at hv
    unfold Digit32SignedAdd.Dispatch.expected at hv
    rw [show entered.getReg .x18 = a.pointer cfg heap from ha,
        show entered.getReg .x19 = b.pointer cfg heap from hb',
        (hent.cellValid a hap).2, (hent.cellValid b hbp).2] at hv
    exact hv
  have hvalid_leaf : Digit32Cell.Valid leaf (dst.pointer cfg heap) (dst.capacity cfg) := by
    have hv := hcomp.valid
    rwa [show entered.getReg .x20 = dst.pointer cfg heap from hd] at hv
  have hframe : ∀ addr,
      (∀ i < dst.capacity cfg, addr ≠ atOffset (dst.pointer cfg heap) i) →
      addr ≠ dst.pointer cfg heap - 16 → addr ≠ dst.pointer cfg heap - 8 →
      leaf.getMem addr = entered.getMem addr := by
    intro addr hout hl hs
    apply hcomp.frame addr
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; intro i hi; exact hout i (by omega)
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hl
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hs
  have hreal_leaf := (realizes.of_mem_eq rfl).of_outside_cell acc.space dst hdp _ hvalid_leaf hval_leaf hframe
  refine ⟨CallExecution.returnState leaf, leafCycles + 2, ⟨?_, ?_, hreal_leaf.of_mem_eq rfl, ?_, ?_⟩, ?_⟩
  · exact CallExecution.call_at (bkzImage cfg) caller (LEAF_ADD + 121) (by omega)
      (by unfold LEAF_ADD; decide) off hcall (leaf_add_return cfg) s leaf hpc leafCycles leafCycles regions
      hcomp.execution hcomp.pc
  · exact CallExecution.call_return_pc off s leaf caller hpc (hcomp.reserved .x1 (Or.inl rfl))
  · exact CellControl64.call_frame off (controlFrame_of_outside_cell acc.space dst hdp hframe)
  · intro r hr
    have hne1 : r ≠ .x1 := by rcases hr with rfl | rfl <;> decide
    exact CallExecution.call_preserved_register off s leaf r hne1 (hcomp.reserved r (Or.inr hr))
  · have := hcomp.cycleBound; omega

/-- 5. `LEAF_FLOOR` (`3241`) on base `Cell`s (used on `wide[1], wide[2] → wide[3]`),
preserving ALL `.bkz*` cells and `BkzWord`s! -/
theorem call_floor_base_at {cfg : BkzConfig} {regions : Option MemoryRegions} {caller heap : Nat}
    {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : caller < 2 ^ 18)
    (hcall : ((bkzImage cfg).code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller LEAF_FLOOR))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : RealizesAll cfg s heap cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (a b dst : Cell) (hap : a.placed) (hbp : b.placed) (hdp : dst.placed)
    (hneA : dst ≠ a) (hneB : dst ≠ b)
    (ha : s.getReg .x18 = a.pointer heap) (hb' : s.getReg .x19 = b.pointer heap)
    (hd : s.getReg .x20 = dst.pointer heap) (hwk : s.getReg .x17 = BitVec.ofNat 64 (heap + 512))
    (n m : Nat) (hn : Digit32Cell.usedLength s (a.pointer heap) = n)
    (hm : Digit32Cell.usedLength s (b.pointer heap) = m)
    (hfits : n ≤ dst.kind.capacity) (hpos : 0 < cells (.base b)) :
    ∃ t steps cycles, BkzCallResult cfg regions caller heap s t
      (updateMap cells (.base dst) ((cells (.base a)).fdiv (cells (.base b)))) words steps cycles ∧
      steps ≤ Digit32Floor.budget n m + 2 ∧ cycles ≤ Digit32Floor.budget n m + 2 := by
  let off := jalOff caller LEAF_FLOOR
  let entered := CallExecution.callState off s
  have hbs : heap + scratchBytes ≤ 2 ^ 64 := by
    have := acc.space; have := scratchBytes_le_total cfg; omega
  have henc_pc : entered.pc = Digit32FloorEntry.pcAt LEAF_FLOOR 0 := by
    simpa only [Digit32FloorEntry.pcAt, Nat.add_zero] using
      CallExecution.call_pc off s caller LEAF_FLOOR hpc (pcAt_add_jalOff hb (by unfold LEAF_FLOOR; decide))
  have hinput := CellInputs64.floor_input (CellControl64.call_realizes off realizes.toBase) hbs acc.toBase
    hap hbp hdp hneA hneB ha hb' hd hwk n m hn hm hfits hpos henc_pc
  obtain ⟨leaf, leafSteps, leafCycles, hcomp⟩ :=
    Digit32Floor.complete_at hinput (by unfold LEAF_FLOOR; decide) (leaf_floor_placed cfg)
  have hbase_res := CellCall64.floor (bkzImage cfg) regions caller LEAF_FLOOR heap (by omega)
    (by unfold LEAF_FLOOR; decide) off hcall (leaf_floor_return cfg) s leaf hpc
    (fun c => cells (.base c)) realizes.toBase hbs a b dst hap hbp hdp ha hb' hd n m
    leafSteps leafCycles (Digit32Cell.sign entered (a.pointer heap)) hfits hpos hinput hcomp
  have hreal_ret : RealizesAll cfg (CallExecution.returnState leaf) heap
      (updateMap cells (.base dst) ((cells (.base a)).fdiv (cells (.base b)))) words := by
    refine ⟨fun ac hp => ?_, fun w hw => ?_⟩
    · cases ac with
      | base c =>
        have hr := hbase_res.realizes c hp
        by_cases hc : c = dst
        · subst hc
          simpa only [updateMap, ↓reduceIte, CellHeap64.assign, AnyCell.pointer, AnyCell.capacity,
            CellHeap64.value] using hr
        · have hne : AnyCell.base c ≠ AnyCell.base dst := fun h => hc (AnyCell.base.inj h)
          simpa only [updateMap, hne, ↓reduceIte, CellHeap64.assign, hc, AnyCell.pointer, AnyCell.capacity,
            CellHeap64.value] using hr
      | bkz c =>
        have hprior := realizes.cellValid (.bkz c) hp
        have hpres := cell_frame_preserves (t := CallExecution.returnState leaf) hprior.1 (fun i hi => by
          have hout : (c.wordAddress cfg heap i).toNat < heap + 512 ∨
              heap + 512 + Digit32FloorGeometry.bytes ≤ (c.wordAddress cfg heap i).toNat := by
            right
            rw [c.word_nat cfg heap hp acc.space i hi]
            have hcb := c.bounds cfg hp
            unfold Digit32FloorGeometry.bytes scratchBytes at *; omega
          have hne_l : c.wordAddress cfg heap i ≠ dst.pointer heap - 16 := by
            rw [← CellHeap64.length_address]
            exact c.word_ne_baseCell cfg heap dst hp hdp acc.space i 0 hi (by omega)
          have hne_s : c.wordAddress cfg heap i ≠ dst.pointer heap - 8 := by
            rw [← CellHeap64.sign_address]
            exact c.word_ne_baseCell cfg heap dst hp hdp acc.space i 1 hi (by omega)
          have hne_d : ∀ j < n, c.wordAddress cfg heap i ≠ atOffset (dst.pointer heap) j := by
            intro j hj; rw [dst.word_digit]
            exact c.word_ne_baseCell cfg heap dst hp hdp acc.space i (j + 2) hi (by omega)
          exact hcomp.frame (c.wordAddress cfg heap i) hout (by rw [show entered.getReg .x20 = dst.pointer heap from hd]; exact hne_l)
            (by rw [show entered.getReg .x20 = dst.pointer heap from hd]; exact hne_s)
            (by rw [show entered.getReg .x20 = dst.pointer heap from hd]; exact hne_d))
        simp only [updateMap, reduceCtorEq, ↓reduceIte]
        exact ⟨hpres.1, hpres.2.trans hprior.2⟩
    · have hout : (w.address cfg heap).toNat < heap + 512 ∨
          heap + 512 + Digit32FloorGeometry.bytes ≤ (w.address cfg heap).toNat := by
        right
        rw [w.address_nat cfg heap hw acc.space]
        have hwb := w.bounds cfg hw
        unfold Digit32FloorGeometry.bytes scratchBytes at *; omega
      have hne_l : w.address cfg heap ≠ dst.pointer heap - 16 := by
        rw [← CellHeap64.length_address]
        exact bkzWord_ne_baseCell cfg heap w dst hw hdp acc.space 0 (by omega)
      have hne_s : w.address cfg heap ≠ dst.pointer heap - 8 := by
        rw [← CellHeap64.sign_address]
        exact bkzWord_ne_baseCell cfg heap w dst hw hdp acc.space 1 (by omega)
      have hne_d : ∀ j < n, w.address cfg heap ≠ atOffset (dst.pointer heap) j := by
        intro j hj; rw [dst.word_digit]
        exact bkzWord_ne_baseCell cfg heap w dst hw hdp acc.space (j + 2) (by omega)
      have hwf := hcomp.frame (w.address cfg heap) hout
        (by rw [show entered.getReg .x20 = dst.pointer heap from hd]; exact hne_l)
        (by rw [show entered.getReg .x20 = dst.pointer heap from hd]; exact hne_s)
        (by rw [show entered.getReg .x20 = dst.pointer heap from hd]; exact hne_d)
      exact hwf.trans (realizes.wordVal w hw)
  exact ⟨CallExecution.returnState leaf, leafSteps + 2, leafCycles + 2,
    ⟨hbase_res.execution, hbase_res.pc, hreal_ret, hbase_res.controls, hbase_res.registers⟩,
    Nat.add_le_add_right hcomp.steps_bound 2, Nat.add_le_add_right hcomp.cycles_bound 2⟩

/-! ### Embedded 14-instruction 64-bit `InputWord64` Leaf (`LEAF_INPUT_WORD = 5125`) -/

namespace InputWord64

open Digit32

def block : List Instr := Program.inputWord64Body
def state (s : State) : State := runBlock block s
def word (s : State) : Word := s.getMem (s.getReg .x18)
def lengthWord (w : Word) : Word := (if (0 : Word).ult (high w) then 1 else 0) + 1
def packed (w : Word) : List Word := if high w = 0 then [low w] else [low w, high w]
def memoryState (s : State) : State :=
  (((s.setMem (s.getReg .x20) (low (word s).abs)).setMem
    (s.getReg .x20 + 8) (high (word s).abs)).setMem
    (s.getReg .x20 - 8) (BitVec.ofNat 64 (word s).msb.toNat)).setMem (s.getReg .x20 - 16) (lengthWord (word s).abs)

private theorem high_digit (w : Word) : Digit (high w) := by
  rw [Digit, high_toNat]
  have hlt := w.isLt
  unfold base
  omega

theorem state_register (s : State) (r : Reg) (apart : r ∉ [.x10, .x11, .x12, .x13, .x14]) :
    (state s).getReg r = s.getReg r := by cases r <;> simp at apart <;> rfl

theorem state_pc (s : State) : (state s).pc = s.pc + 56 :=
  block_pc block (SignedControl.advances_of_all _ (by rfl)) s

theorem state_memory (s : State) : (state s).mem = (memoryState s).mem := by
  have mag := NativeInput.magnitude_eq (word s)
  have sign := NativeInput.signBit_eq (word s)
  simp [NativeInput.magnitude, NativeInput.signBit, word, MachineState.getReg, MachineState.getMem] at mag sign
  rw [sign] at mag
  have minus8 : s.getReg .x20 + signExtend12 (-8 : BitVec 12) = s.getReg .x20 - 8 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  have minus16 : s.getReg .x20 + signExtend12 (-16 : BitVec 12) = s.getReg .x20 - 16 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  unfold memoryState
  rw [← minus8, ← minus16]
  simp [state, block, Program.inputWord64Body, runBlock, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, MachineState.setMem, MachineState.getMem, word, signExtend12, BitVec.add_assoc, mag, sign,
    low, high, lengthWord]
  rfl

theorem state_header (s : State) :
    (state s).getMem (s.getReg .x20 - 16) = lengthWord (word s).abs ∧
    (state s).getMem (s.getReg .x20 - 8) = BitVec.ofNat 64 (word s).msb.toNat ∧
    (state s).getMem (s.getReg .x20) = low (word s).abs ∧
    (state s).getMem (s.getReg .x20 + 8) = high (word s).abs := by
  simp only [MachineState.getMem, state_memory, memoryState, MachineState.setMem, beq_iff_eq]
  have a : s.getReg .x20 - 8 ≠ s.getReg .x20 - 16 := by bv_omega
  have b : s.getReg .x20 ≠ s.getReg .x20 - 16 := by bv_omega
  have c : s.getReg .x20 ≠ s.getReg .x20 - 8 := by bv_omega
  have d : s.getReg .x20 ≠ s.getReg .x20 + 8 := by bv_omega
  have e : s.getReg .x20 + 8 ≠ s.getReg .x20 - 16 := by bv_omega
  have f : s.getReg .x20 + 8 ≠ s.getReg .x20 - 8 := by bv_omega
  simp only [a, b, c, d, e, f, ite_true, ite_false, true_and]

theorem length_eq (w : Word) : (lengthWord w).toNat = if high w = 0 then 1 else 2 := by
  by_cases z : high w = 0
  · rw [ite_eq_left z, lengthWord, z]; rfl
  · have nz : (high w).toNat ≠ 0 := by intro h; apply z; exact BitVec.eq_of_toNat_eq h
    have lit : (0 : Word).ult (high w) = true := by
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, show (0 : Word).toNat = 0 from rfl]; omega
    rw [ite_eq_right z, lengthWord, lit]; rfl

theorem state_words (s : State) : Digit32Cell.words (state s) (s.getReg .x20) = packed (word s).abs := by
  obtain ⟨len, _, lo, hi⟩ := state_header s
  unfold Digit32Cell.words Digit32Cell.usedLength
  rw [len, length_eq, packed]
  split
  · change [(state s).getMem (s.getReg .x20)] = _
    rw [lo]
  · change [(state s).getMem (s.getReg .x20), (state s).getMem (s.getReg .x20 + 8)] = _
    rw [lo, hi]

theorem packed_value (w : Word) : Digit32.value (packed w) = w.toNat := by
  have val : (low w).toNat + base * (high w).toNat = w.toNat := by
    rw [low_toNat, high_toNat, Nat.mod_add_div]
  unfold packed
  split
  · rename_i z
    simpa only [Digit32.value, z, show (0 : Word).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero] using val
  · simpa only [Digit32.value, Nat.mul_zero, Nat.add_zero] using val

theorem state_value (s : State) : Digit32Cell.value (state s) (s.getReg .x20) = (word s).toInt := by
  unfold Digit32Cell.value Digit32Cell.sign
  rw [state_words, (state_header s).2.1]
  have exactWord := NativeInput.decoded_exact (word s)
  cases negative : (word s).msb <;>
    simp [Digit32Cell.signedValue, packed_value, NativeInput.decoded, LimbArithmetic.signedValue,
      LimbArithmetic.value, negative] at exactWord ⊢ <;> exact exactWord

theorem packed_valid (w : Word) : Digits (packed w) ∧ Digit32Cell.Canonical (packed w) := by
  have lo := low_digit w
  have hi := high_digit w
  unfold packed
  split
  · constructor
    · simpa [Digits] using lo
    · by_cases zero : low w = 0
      · exact Or.inl (congrArg (fun a : Word => [a]) zero)
      · exact Or.inr ⟨by simp, by simpa using zero⟩
  · rename_i nz
    constructor
    · simpa [Digits] using And.intro lo hi
    · exact Or.inr ⟨by simp, by simpa using nz⟩

theorem state_valid (s : State) (capacity : Nat) (room : 2 ≤ capacity) :
    Digit32Cell.Valid (state s) (s.getReg .x20) capacity := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Digit32Cell.usedLength, (state_header s).1, length_eq]; split <;> decide
  · rw [Digit32Cell.usedLength, (state_header s).1, length_eq]; split <;> omega
  · rw [state_words]; exact (packed_valid _).1
  · rw [state_words]; exact (packed_valid _).2
  · rw [(state_header s).2.1]; cases (word s).msb <;> simp

theorem state_frame (s : State) (address : Word) (digit : address ≠ s.getReg .x20)
    (upper : address ≠ s.getReg .x20 + 8) (sign : address ≠ s.getReg .x20 - 8) (len : address ≠ s.getReg .x20 - 16) :
    (state s).getMem address = s.getMem address := by
  change (state s).mem address = s.mem address
  rw [state_memory]
  simp only [memoryState, MachineState.setMem, beq_iff_eq, digit, upper, sign, len, ite_false]

structure Access (whole : Image) (regions : Option MemoryRegions) (s : State) : Prop where
  read : MemoryCopy.allows regions whole (s.getReg .x18) false = true
  readAligned : accessValid (s.getReg .x18) 8 = true
  high : MemoryCopy.allows regions whole (s.getReg .x20 + 8) true = true ∧ accessValid (s.getReg .x20 + 8) 8 = true
  write : ∀ offset ∈ [0, 8, 16], MemoryCopy.allows regions whole (s.getReg .x20 - BitVec.ofNat 64 offset) true = true
  writeAligned : ∀ offset ∈ [0, 8, 16], accessValid (s.getReg .x20 - BitVec.ofNat 64 offset) 8 = true

private theorem load_ok (whole : Image) (regions : Option MemoryRegions) (s : State)
    (read : MemoryCopy.allows regions whole (s.getReg .x18) false = true)
    (aligned : accessValid (s.getReg .x18) 8 = true) :
    instructionMemoryAllowed regions whole s (.base (.LD .x10 .x18 0)) = true ∧
    ordinaryStep s (.base (.LD .x10 .x18 0)) = some (execInstrBr s (.LD .x10 .x18 0)) := by
  constructor
  · cases regions with
    | none => rfl
    | some _ => simpa [instructionMemoryAllowed, memAccess, MemoryCopy.allows, signExtend12] using read
  · change (if accessValid (s.getReg .x18 + signExtend12 0) 8 then some _ else none) = _
    simp [signExtend12, aligned]

private theorem store_ok (whole : Image) (regions : Option MemoryRegions) (s : State)
    (source : Reg) (offset : BitVec 12)
    (write : MemoryCopy.allows regions whole (s.getReg .x20 + signExtend12 offset) true = true)
    (aligned : accessValid (s.getReg .x20 + signExtend12 offset) 8 = true) :
    instructionMemoryAllowed regions whole s (.base (.SD .x20 source offset)) = true ∧
    ordinaryStep s (.base (.SD .x20 source offset)) = some (execInstrBr s (.SD .x20 source offset)) := by
  constructor
  · cases regions <;> exact write
  · change (if accessValid (s.getReg .x20 + signExtend12 offset) 8 then some _ else none) = _
    rw [aligned]
    rfl

theorem safe (whole : Image) (regions : Option MemoryRegions) (s : State) (access : Access whole regions s) :
    Safe whole regions block s := by
  have h0 := load_ok whole regions s access.read access.readAligned
  let t1 := execInstrBr s (.LD .x10 .x18 0)
  have h1 := FixedMemorySafety.pure_ok whole regions t1 (.SRLI .x11 .x10 63) rfl
  let t2 := execInstrBr t1 (.SRLI .x11 .x10 63)
  have h2 := FixedMemorySafety.pure_ok whole regions t2 (.SUB .x12 .x0 .x11) rfl
  let t3 := execInstrBr t2 (.SUB .x12 .x0 .x11)
  have h3 := FixedMemorySafety.pure_ok whole regions t3 (.XOR .x13 .x10 .x12) rfl
  let t4 := execInstrBr t3 (.XOR .x13 .x10 .x12)
  have h4 := FixedMemorySafety.pure_ok whole regions t4 (.SUB .x13 .x13 .x12) rfl
  let t5 := execInstrBr t4 (.SUB .x13 .x13 .x12)
  have h5 := FixedMemorySafety.pure_ok whole regions t5 (.SLLI .x14 .x13 32) rfl
  let t6 := execInstrBr t5 (.SLLI .x14 .x13 32)
  have h6 := FixedMemorySafety.pure_ok whole regions t6 (.SRLI .x14 .x14 32) rfl
  let t7 := execInstrBr t6 (.SRLI .x14 .x14 32)
  have p7 : t7.getReg .x20 = s.getReg .x20 := rfl
  have h7 := store_ok whole regions t7 .x14 0
    (by rw [p7]; simpa [signExtend12] using access.write 0 (by simp))
    (by rw [p7]; simpa [signExtend12] using access.writeAligned 0 (by simp))
  let t8 := execInstrBr t7 (.SD .x20 .x14 0)
  have h8 := FixedMemorySafety.pure_ok whole regions t8 (.SRLI .x13 .x13 32) rfl
  let t9 := execInstrBr t8 (.SRLI .x13 .x13 32)
  have h9 := store_ok whole regions t9 .x13 8 access.high.1 access.high.2
  let t10 := execInstrBr t9 (.SD .x20 .x13 8)
  have h10 := FixedMemorySafety.pure_ok whole regions t10 (.SLTU .x14 .x0 .x13) rfl
  let t11 := execInstrBr t10 (.SLTU .x14 .x0 .x13)
  have h11 := FixedMemorySafety.pure_ok whole regions t11 (.ADDI .x14 .x14 1) rfl
  let t12 := execInstrBr t11 (.ADDI .x14 .x14 1)
  have p12 : t12.getReg .x20 = s.getReg .x20 := rfl
  have minus8 : s.getReg .x20 + signExtend12 (-8 : BitVec 12) = s.getReg .x20 - BitVec.ofNat 64 8 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  have h12 := store_ok whole regions t12 .x11 (-8)
    (by rw [p12, minus8]; exact access.write 8 (by simp))
    (by rw [p12, minus8]; exact access.writeAligned 8 (by simp))
  let t13 := execInstrBr t12 (.SD .x20 .x11 (-8))
  have p13 : t13.getReg .x20 = s.getReg .x20 := rfl
  have minus16 : s.getReg .x20 + signExtend12 (-16 : BitVec 12) = s.getReg .x20 - BitVec.ofNat 64 16 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  have h13 := store_ok whole regions t13 .x14 (-16)
    (by rw [p13, minus16]; exact access.write 16 (by simp))
    (by rw [p13, minus16]; exact access.writeAligned 16 (by simp))
  exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2,
    h7.1, h7.2, h8.1, h8.2, h9.1, h9.2, h10.1, h10.2, h11.1, h11.2, h12.1, h12.2, h13.1, h13.2, True.intro⟩

theorem run_at (whole : Image) (start : Nat) (bounded : start + 14 < 2 ^ 40)
    (placed : CodeSlice whole start block) (s : State)
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * start)) (fuel : Nat) (regions : Option MemoryRegions)
    (hsafe : Safe whole regions block s) :
    execute whole (14 + fuel) s regions = (execute whole fuel (state s) regions).charge 14 := by
  exact block_at block (SignedControl.advances_of_all _ (by rfl)) whole start bounded placed s pc fuel regions hsafe

theorem callable (whole : Image) (start : Nat) (bounded : start + 14 < 2 ^ 40)
    (placed : CodeSlice whole start block) (s : State)
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * start)) (regions : Option MemoryRegions)
    (access : Access whole regions s) (capacity : Nat) (room : 2 ≤ capacity) :
    (∀ fuel, execute whole (14 + fuel) s regions = (execute whole fuel (state s) regions).charge 14) ∧
    Digit32Cell.value (state s) (s.getReg .x20) = (word s).toInt ∧
    Digit32Cell.Valid (state s) (s.getReg .x20) capacity ∧
    (state s).pc = BitVec.ofNat 64 (4096 + 4 * (start + 14)) ∧
    (∀ r, r ∉ [.x10, .x11, .x12, .x13, .x14] → (state s).getReg r = s.getReg r) := by
  refine ⟨fun fuel => run_at whole start bounded placed s pc fuel regions (safe whole regions s access),
    state_value s, state_valid s capacity room, ?_, state_register s⟩
  rw [state_pc, pc]
  bv_omega

end InputWord64

/-- 6. `LEAF_INPUT_WORD` (`5125`) from `src : BkzWord` into `dst : AnyCell` (`2 ≤ dst.capacity`). -/
theorem call_input_word_at {cfg : BkzConfig} {regions : Option MemoryRegions} {caller heap : Nat}
    {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : caller < 2 ^ 18)
    (hcall : ((bkzImage cfg).code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller LEAF_INPUT_WORD))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : RealizesAll cfg s heap cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (src : BkzWord) (hsp : src.placed cfg)
    (dst : AnyCell) (hdp : dst.placed cfg) (hcap2 : 2 ≤ dst.capacity cfg)
    (hsrc : s.getReg .x18 = src.address cfg heap) (hdst : s.getReg .x20 = dst.pointer cfg heap) :
    ∃ t, BkzCallResult cfg regions caller heap s t
      (updateMap cells dst (words src).toInt) words 16 16 := by
  let off := jalOff caller LEAF_INPUT_WORD
  let entered := CallExecution.callState off s
  have henc_pc : entered.pc = pcAt LEAF_INPUT_WORD :=
    CallExecution.call_pc off s caller LEAF_INPUT_WORD hpc (pcAt_add_jalOff hb (by unfold LEAF_INPUT_WORD; decide))
  have hinAcc : InputWord64.Access (bkzImage cfg) regions entered := by
    have hsw := acc.bkzWord src hsp
    have hdl := acc.anyCell_length dst hdp
    have hds := acc.anyCell_sign dst hdp
    have hd0 := acc.anyCell_digit dst hdp 0 (by omega)
    have hd1 := acc.anyCell_digit dst hdp 1 (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [show entered.getReg .x18 = src.address cfg heap from hsrc]; exact hsw.1
    · rw [show entered.getReg .x18 = src.address cfg heap from hsrc]; exact hsw.2.2
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]
      simpa [atOffset] using ⟨hd1.2.1, hd1.2.2⟩
    · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]
      rcases ho with rfl | rfl | rfl
      · simpa [atOffset] using hd0.2.1
      · exact hds.2.1
      · exact hdl.2.1
    · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]
      rcases ho with rfl | rfl | rfl
      · simpa [atOffset] using hd0.2.2
      · exact hds.2.2
      · exact hdl.2.2
  have hcallable := InputWord64.callable (bkzImage cfg) LEAF_INPUT_WORD
    (by unfold LEAF_INPUT_WORD; decide) (leaf_input_slice cfg) entered henc_pc regions
    hinAcc (dst.capacity cfg) hcap2
  let leaf := InputWord64.state entered
  have hframe : ∀ addr,
      (∀ i < dst.capacity cfg, addr ≠ atOffset (dst.pointer cfg heap) i) →
      addr ≠ dst.pointer cfg heap - 16 → addr ≠ dst.pointer cfg heap - 8 →
      leaf.getMem addr = entered.getMem addr := by
    intro addr hout hl hs
    have h0 := hout 0 (by omega)
    have h1 := hout 1 (by omega)
    simp only [atOffset, Nat.mul_zero, Nat.mul_one, BitVec.add_zero] at h0 h1
    exact InputWord64.state_frame entered addr
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact h0)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact h1)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact hs)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact hl)
  have hval : Digit32Cell.value leaf (dst.pointer cfg heap) = (words src).toInt := by
    have hv := hcallable.2.1
    rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst] at hv
    unfold InputWord64.word at hv
    rw [show entered.getReg .x18 = src.address cfg heap from hsrc] at hv
    exact hv.trans (congrArg BitVec.toInt (realizes.wordVal src hsp))
  have hvalid : Digit32Cell.Valid leaf (dst.pointer cfg heap) (dst.capacity cfg) := by
    have hv := hcallable.2.2.1
    rwa [show entered.getReg .x20 = dst.pointer cfg heap from hdst] at hv
  have hreal_leaf := (realizes.of_mem_eq rfl).of_outside_cell acc.space dst hdp _ hvalid hval hframe
  refine ⟨CallExecution.returnState leaf, ⟨?_, ?_, hreal_leaf.of_mem_eq rfl, ?_, ?_⟩⟩
  · exact CallExecution.call_at (bkzImage cfg) caller (LEAF_INPUT_WORD + 14) (by omega)
      (by unfold LEAF_INPUT_WORD; decide) off hcall (leaf_input_return cfg) s leaf hpc 14 14 regions
      hcallable.1 hcallable.2.2.2.1
  · exact CallExecution.call_return_pc off s leaf caller hpc (hcallable.2.2.2.2 .x1 (by decide))
  · exact CellControl64.call_frame off (controlFrame_of_outside_cell acc.space dst hdp hframe)
  · intro r hr
    have hne1 : r ≠ .x1 := by rcases hr with rfl | rfl <;> decide
    exact CallExecution.call_preserved_register off s leaf r hne1
      (hcallable.2.2.2.2 r (by rcases hr with rfl | rfl <;> decide))

/-- 7. `LEAF_OUTPUT_WORD` (`3040`) from `src : AnyCell` (`usedLength ≤ 2`) into `dst : BkzWord`. -/
theorem call_output_word_at {cfg : BkzConfig} {regions : Option MemoryRegions} {caller heap : Nat}
    {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : caller < 2 ^ 18)
    (hcall : ((bkzImage cfg).code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller LEAF_OUTPUT_WORD))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : RealizesAll cfg s heap cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (src : AnyCell) (hsp : src.placed cfg)
    (dst : BkzWord) (hdp : dst.placed cfg)
    (hsrc : s.getReg .x18 = src.pointer cfg heap) (hdst : s.getReg .x20 = dst.address cfg heap)
    (hsmall : Digit32Cell.usedLength s (src.pointer cfg heap) ≤ 2) :
    ∃ t cycles, BkzCallResult cfg regions caller heap s t
      cells (updateMap words dst (BitVec.ofInt 64 (cells src))) cycles cycles ∧
      cycles ≤ 13 := by
  let off := jalOff caller LEAF_OUTPUT_WORD
  let entered := CallExecution.callState off s
  have hent : RealizesAll cfg entered heap cells words := realizes.of_mem_eq rfl
  have henc_pc : entered.pc = Digit32SignedAdd.pcAt LEAF_OUTPUT_WORD 0 := by
    simpa only [Digit32SignedAdd.pcAt, Nat.add_zero] using
      CallExecution.call_pc off s caller LEAF_OUTPUT_WORD hpc (pcAt_add_jalOff hb (by unfold LEAF_OUTPUT_WORD; decide))
  have hsv := (hent.cellValid src hsp).1
  have houtAcc : Digit32OutputWord.Access (bkzImage cfg) regions (Digit32OutputWord.isWide entered)
      (entered.getReg .x18) (entered.getReg .x20) := by
    rw [show entered.getReg .x18 = src.pointer cfg heap from hsrc,
        show entered.getReg .x20 = dst.address cfg heap from hdst]
    have hl := acc.anyCell_length src hsp
    have hs := acc.anyCell_sign src hsp
    have hd0 := acc.anyCell_digit src hsp 0 (src.capacity_pos cfg)
    have h0eq : atOffset (src.pointer cfg heap) 0 = src.pointer cfg heap := by simp [atOffset]
    rw [h0eq] at hd0
    have hdw := acc.bkzWord dst hdp
    refine ⟨⟨hl.1, hl.2.2⟩, ⟨hs.1, hs.2.2⟩, ⟨hd0.1, hd0.2.2⟩, ?_, ⟨hdw.2.1, hdw.2.2⟩⟩
    intro hwide
    have hlen2 : Digit32Cell.usedLength s (src.pointer cfg heap) = 2 := by
      unfold Digit32OutputWord.isWide at hwide
      rw [show entered.getReg .x18 = src.pointer cfg heap from hsrc] at hwide
      exact beq_iff_eq.mp hwide
    have hcap2 : 2 ≤ src.capacity cfg := by rw [← hlen2]; exact hsv.fits
    have hd1 := acc.anyCell_digit src hsp 1 (by omega)
    simpa [atOffset] using ⟨hd1.1, hd1.2.2⟩
  have hcallable := Digit32OutputWord.callable (bkzImage cfg) regions LEAF_OUTPUT_WORD
    (by unfold LEAF_OUTPUT_WORD; decide) (leaf_output_placed cfg) entered henc_pc
    (src.capacity cfg) (by rw [show entered.getReg .x18 = src.pointer cfg heap from hsrc]; exact hsv)
    (by rw [show entered.getReg .x18 = src.pointer cfg heap from hsrc]; exact hsmall) houtAcc
  let leaf := Digit32OutputWord.state entered
  have hframe : ∀ addr, addr ≠ dst.address cfg heap → leaf.getMem addr = entered.getMem addr := by
    intro addr hne
    exact hcallable.2.2.2.2.2 addr (by rw [show entered.getReg .x20 = dst.address cfg heap from hdst]; exact hne)
  have hval : leaf.getMem (dst.address cfg heap) = BitVec.ofInt 64 (cells src) := by
    have hv := hcallable.2.2.1
    rw [show entered.getReg .x20 = dst.address cfg heap from hdst,
        show entered.getReg .x18 = src.pointer cfg heap from hsrc,
        (hent.cellValid src hsp).2] at hv
    exact hv
  have hreal_leaf := (realizes.of_mem_eq rfl).of_outside_word acc.space dst hdp _ hval hframe
  refine ⟨CallExecution.returnState leaf, Digit32OutputWord.cycles entered + 2,
    ⟨?_, ?_, hreal_leaf.of_mem_eq rfl, ?_, ?_⟩, ?_⟩
  · exact CallExecution.call_at (bkzImage cfg) caller (LEAF_OUTPUT_WORD + 11) (by omega)
      (by unfold LEAF_OUTPUT_WORD; decide) off hcall (leaf_output_return cfg) s leaf hpc _ _ regions
      hcallable.1 hcallable.2.2.2.1
  · exact CallExecution.call_return_pc off s leaf caller hpc (hcallable.2.2.2.2.1 .x1 (by decide))
  · exact CellControl64.call_frame off (controlFrame_of_outside_word acc.space dst hdp hframe)
  · intro r hr
    have hne1 : r ≠ .x1 := by rcases hr with rfl | rfl <;> decide
    exact CallExecution.call_preserved_register off s leaf r hne1
      (hcallable.2.2.2.2.1 r (by rcases hr with rfl | rfl <;> decide))
  · have := hcallable.2.1; omega

/-! ## High-Level Control Flow, Slot, Word & Composite Macro Helpers -/

theorem Cps.refl (whole : Image) (regions : Option MemoryRegions) (s : State) :
    Cps whole regions s s 0 0 := by
  intro fuel
  simp only [Nat.zero_add]
  cases execute whole fuel s regions
  simp [Execution.charge]

theorem setReg_x0_eq (s : State) (v : Word) (r : Reg) :
    (s.setReg .x0 v).getReg r = s.getReg r := by
  by_cases h : r = .x0
  · subst h; rfl
  · exact MachineState.getReg_setReg_ne s .x0 r v (Ne.symm h)

/-- `LD rd, x29, immediate slot` (`slot < 64`, `rd ≠ x0`). -/
theorem load_slot_at {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap slot : Nat}
    (hb : idx < 2 ^ 40) (rd : Reg) (hrd : rd ≠ .x0) (hslot : slot < 64)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction =
      some (.base (.LD rd .x29 (immediate slot))))
    (s : State) (hpc : s.pc = pcAt idx) (hbase : s.getReg .x29 = BitVec.ofNat 64 heap)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    let t := execInstrBr s (.LD rd .x29 (immediate slot))
    Cps (bkzImage cfg) regions s t 1 1 ∧
    t.pc = pcAt (idx + 1) ∧
    t.mem = s.mem ∧
    t.getReg rd = s.getMem (slotAddress heap slot) ∧
    (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have haddr := slot_address s heap slot hbase hslot
  have hcps := load_step_at (whole := bkzImage cfg) (regions := regions) hb rd .x29 (immediate slot)
    hcode s hpc (by rw [haddr]; exact acc.slot slot hslot)
  refine ⟨hcps, ?_, (by simp only [execInstrBr, setPC_mem, setReg_mem]), ?_, ?_⟩
  · change s.pc + 4 = pcAt (idx + 1); rw [hpc]; exact pc_add idx 1
  · simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, haddr]
  · intro r hne
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]

/-- `SD x29, rs, immediate slot` (`slot < 64`), preserving `RealizesAll` and all other slots. -/
theorem store_slot_at {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap slot : Nat}
    {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : idx < 2 ^ 40) (rs : Reg) (hslot : slot < 64)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction =
      some (.base (.SD .x29 rs (immediate slot))))
    (s : State) (hpc : s.pc = pcAt idx) (hbase : s.getReg .x29 = BitVec.ofNat 64 heap)
    (realizes : RealizesAll cfg s heap cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    let t := execInstrBr s (.SD .x29 rs (immediate slot))
    Cps (bkzImage cfg) regions s t 1 1 ∧
    t.pc = pcAt (idx + 1) ∧
    RealizesAll cfg t heap cells words ∧
    t.getMem (slotAddress heap slot) = s.getReg rs ∧
    (∀ j < 64, j ≠ slot → t.getMem (slotAddress heap j) = s.getMem (slotAddress heap j)) ∧
    (∀ r, t.getReg r = s.getReg r) := by
  have haddr := slot_address s heap slot hbase hslot
  have hcps := store_step_at (whole := bkzImage cfg) (regions := regions) hb .x29 rs (immediate slot)
    hcode s hpc (by rw [haddr]; exact acc.slot slot hslot)
  have hframe : ∀ addr, addr ≠ slotAddress heap slot →
      (execInstrBr s (.SD .x29 rs (immediate slot))).getMem addr = s.getMem addr := by
    intro addr hne
    simp only [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem, haddr]
    simp [hne]
  have hreal := realizes.of_slot_store acc.space hslot hframe
  have hbs : heap + scratchBytes ≤ 2 ^ 64 := by
    have := acc.space; have := scratchBytes_le_total cfg; omega
  refine ⟨hcps, ?_, hreal, ?_, ?_, fun _ => rfl⟩
  · change s.pc + 4 = pcAt (idx + 1); rw [hpc]; exact pc_add idx 1
  · simp only [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem, haddr,
      beq_self_eq_true, ↓reduceIte]
  · intro j hj hne
    exact hframe _ (slots_apart heap j slot hbs hj hslot hne)

/-- `LD rd, baseReg, 0` reading `w : BkzWord`. -/
theorem load_bkzWord_at {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap : Nat}
    {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : idx < 2 ^ 40) (rd baseReg : Reg) (hrd : rd ≠ .x0)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction = some (.base (.LD rd baseReg 0)))
    (s : State) (hpc : s.pc = pcAt idx)
    (realizes : RealizesAll cfg s heap cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (w : BkzWord) (hwp : w.placed cfg) (hptr : s.getReg baseReg = w.address cfg heap) :
    let t := execInstrBr s (.LD rd baseReg 0)
    Cps (bkzImage cfg) regions s t 1 1 ∧
    t.pc = pcAt (idx + 1) ∧
    t.mem = s.mem ∧
    t.getReg rd = words w ∧
    (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have haddr : s.getReg baseReg + signExtend12 (0 : BitVec 12) = w.address cfg heap := by
    rw [hptr]; simp [signExtend12]
  have hcps := load_step_at (whole := bkzImage cfg) (regions := regions) hb rd baseReg 0
    hcode s hpc (by rw [haddr]; exact acc.bkzWord w hwp)
  refine ⟨hcps, ?_, (by simp only [execInstrBr, setPC_mem, setReg_mem]), ?_, ?_⟩
  · change s.pc + 4 = pcAt (idx + 1); rw [hpc]; exact pc_add idx 1
  · simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd,
      haddr, realizes.wordVal w hwp]
  · intro r hne
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]

/-- `SD baseReg, rs, 0` writing `w : BkzWord`. -/
theorem store_bkzWord_at {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap : Nat}
    {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : idx < 2 ^ 40) (baseReg rs : Reg)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction = some (.base (.SD baseReg rs 0)))
    (s : State) (hpc : s.pc = pcAt idx)
    (realizes : RealizesAll cfg s heap cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (w : BkzWord) (hwp : w.placed cfg) (hptr : s.getReg baseReg = w.address cfg heap) :
    let t := execInstrBr s (.SD baseReg rs 0)
    Cps (bkzImage cfg) regions s t 1 1 ∧
    t.pc = pcAt (idx + 1) ∧
    RealizesAll cfg t heap cells (updateMap words w (s.getReg rs)) ∧
    ControlFrame s t heap ∧
    (∀ r, t.getReg r = s.getReg r) := by
  have haddr : s.getReg baseReg + signExtend12 (0 : BitVec 12) = w.address cfg heap := by
    rw [hptr]; simp [signExtend12]
  have hcps := store_step_at (whole := bkzImage cfg) (regions := regions) hb baseReg rs 0
    hcode s hpc (by rw [haddr]; exact acc.bkzWord w hwp)
  have hframe : ∀ addr, addr ≠ w.address cfg heap →
      (execInstrBr s (.SD baseReg rs 0)).getMem addr = s.getMem addr := by
    intro addr hne
    simp only [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem, haddr]
    simp [hne]
  have hval : (execInstrBr s (.SD baseReg rs 0)).getMem (w.address cfg heap) = s.getReg rs := by
    simp only [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem, haddr,
      beq_self_eq_true, ↓reduceIte]
  refine ⟨hcps, ?_, realizes.of_outside_word acc.space w hwp (s.getReg rs) hval hframe,
    controlFrame_of_outside_word acc.space w hwp hframe, fun _ => rfl⟩
  change s.pc + 4 = pcAt (idx + 1); rw [hpc]; exact pc_add idx 1

/-- `LD rd, x18, 8*k` reading `bkzPersist[k]` (`k < 4`) from base `persist[0]`. -/
theorem load_persist_at {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap k : Nat}
    {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : idx < 2 ^ 40) (rd : Reg) (hrd : rd ≠ .x0) (hk : k < 8)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction =
      some (.base (.LD rd .x18 (BitVec.ofNat 12 (8 * k)))))
    (s : State) (hpc : s.pc = pcAt idx)
    (realizes : RealizesAll cfg s heap cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (hptr : s.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap) :
    let t := execInstrBr s (.LD rd .x18 (BitVec.ofNat 12 (8 * k)))
    Cps (bkzImage cfg) regions s t 1 1 ∧
    t.pc = pcAt (idx + 1) ∧
    t.mem = s.mem ∧
    t.getReg rd = words ⟨.persist, k⟩ ∧
    (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have hwp : (BkzWord.mk .persist k).placed cfg := by
    show k < 8; exact hk
  have haddr : s.getReg .x18 + signExtend12 (BitVec.ofNat 12 (8 * k)) = (BkzWord.mk .persist k).address cfg heap := by
    rw [hptr, signExtend12_ofNat_lt2048 (8 * k) (by omega)]
    unfold BkzWord.address BkzWord.offset
    rw [← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by simp only [Nat.mul_zero, Nat.add_zero]; omega)
  have hcps := load_step_at (whole := bkzImage cfg) (regions := regions) hb rd .x18 (BitVec.ofNat 12 (8 * k))
    hcode s hpc (by rw [haddr]; exact acc.bkzWord ⟨.persist, k⟩ hwp)
  refine ⟨hcps, ?_, (by simp only [execInstrBr, setPC_mem, setReg_mem]), ?_, ?_⟩
  · change s.pc + 4 = pcAt (idx + 1); rw [hpc]; exact pc_add idx 1
  · simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd,
      haddr, realizes.wordVal ⟨.persist, k⟩ hwp]
  · intro r hne
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]

/-- `SD x18, rs, 8*k` writing `bkzPersist[k]` (`k < 4`) from base `persist[0]`. -/
theorem store_persist_at {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap k : Nat}
    {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : idx < 2 ^ 40) (rs : Reg) (hk : k < 8)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction =
      some (.base (.SD .x18 rs (BitVec.ofNat 12 (8 * k)))))
    (s : State) (hpc : s.pc = pcAt idx)
    (realizes : RealizesAll cfg s heap cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (hptr : s.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap) :
    let t := execInstrBr s (.SD .x18 rs (BitVec.ofNat 12 (8 * k)))
    Cps (bkzImage cfg) regions s t 1 1 ∧
    t.pc = pcAt (idx + 1) ∧
    RealizesAll cfg t heap cells (updateMap words ⟨.persist, k⟩ (s.getReg rs)) ∧
    ControlFrame s t heap ∧
    (∀ r, t.getReg r = s.getReg r) := by
  have hwp : (BkzWord.mk .persist k).placed cfg := by
    show k < 8; exact hk
  have haddr : s.getReg .x18 + signExtend12 (BitVec.ofNat 12 (8 * k)) = (BkzWord.mk .persist k).address cfg heap := by
    rw [hptr, signExtend12_ofNat_lt2048 (8 * k) (by omega)]
    unfold BkzWord.address BkzWord.offset
    rw [← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by simp only [Nat.mul_zero, Nat.add_zero]; omega)
  have hcps := store_step_at (whole := bkzImage cfg) (regions := regions) hb .x18 rs (BitVec.ofNat 12 (8 * k))
    hcode s hpc (by rw [haddr]; exact acc.bkzWord ⟨.persist, k⟩ hwp)
  have hframe : ∀ addr, addr ≠ (BkzWord.mk .persist k).address cfg heap →
      (execInstrBr s (.SD .x18 rs (BitVec.ofNat 12 (8 * k)))).getMem addr = s.getMem addr := by
    intro addr hne
    simp only [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem, haddr]
    simp [hne]
  have hval : (execInstrBr s (.SD .x18 rs (BitVec.ofNat 12 (8 * k)))).getMem ((BkzWord.mk .persist k).address cfg heap) =
      s.getReg rs := by
    simp only [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem, haddr,
      beq_self_eq_true, ↓reduceIte]
  refine ⟨hcps, ?_, realizes.of_outside_word acc.space ⟨.persist, k⟩ hwp (s.getReg rs) hval hframe,
    controlFrame_of_outside_word acc.space ⟨.persist, k⟩ hwp hframe, fun _ => rfl⟩
  change s.pc + 4 = pcAt (idx + 1); rw [hpc]; exact pc_add idx 1

/-- Unconditional jump `JAL x0, jalOff cur tgt`. -/
theorem jal_x0_at {whole : Image} {regions : Option MemoryRegions} {cur tgt : Nat}
    (hc : cur < 2 ^ 18) (ht : tgt < 2 ^ 18)
    (hcode : (whole.code[cur]?).bind decodeInstruction = some (.base (.JAL .x0 (jalOff cur tgt))))
    (s : State) (hpc : s.pc = pcAt cur) :
    let t := execInstrBr s (.JAL .x0 (jalOff cur tgt))
    Cps whole regions s t 1 1 ∧
    t.pc = pcAt tgt ∧
    t.mem = s.mem ∧
    (∀ r, t.getReg r = s.getReg r) := by
  have hstep := step_at (whole := whole) (regions := regions) (by omega) (.JAL .x0 (jalOff cur tgt))
    hcode s hpc (by cases regions <;> rfl) rfl
  refine ⟨hstep, ?_, rfl, fun r => ?_⟩
  · change s.pc + signExtend21 (jalOff cur tgt) = pcAt tgt
    rw [hpc]; exact pcAt_add_jalOff hc ht
  · simp only [execInstrBr, MachineState.getReg_setPC]
    exact setReg_x0_eq s _ r

private theorem pc_add_signExtend13_8 (cur : Nat) :
    pcAt cur + signExtend13 (8 : BitVec 13) = pcAt (cur + 2) := by
  have h8 : signExtend13 (8 : BitVec 13) = BitVec.ofNat 64 (4 * 2) := rfl
  rw [h8]; exact pc_add cur 2

/-- Conditional gate `gateEq r1 r2 cur tgt = [BEQ r1 r2 8, JAL x0 (jalOff (cur + 1) tgt)]`. -/
theorem gateEq_at {whole : Image} {regions : Option MemoryRegions} {cur tgt : Nat}
    (hc : cur + 1 < 2 ^ 18) (ht : tgt < 2 ^ 18) (r1 r2 : Reg)
    (hcode : CodeSlice whole cur (gateEq r1 r2 cur tgt))
    (s : State) (hpc : s.pc = pcAt cur) :
    ∃ t steps,
      Cps whole regions s t steps steps ∧
      steps = (if s.getReg r1 = s.getReg r2 then 1 else 2) ∧
      t.pc = (if s.getReg r1 = s.getReg r2 then pcAt (cur + 2) else pcAt tgt) ∧
      t.mem = s.mem ∧
      (∀ r, t.getReg r = s.getReg r) := by
  have h0 : (whole.code[cur]?).bind decodeInstruction = some (.base (.BEQ r1 r2 8)) := hcode.head
  have h1 : (whole.code[cur + 1]?).bind decodeInstruction =
      some (.base (.JAL .x0 (jalOff (cur + 1) tgt))) := hcode.tail.head
  have hb := step_at (whole := whole) (regions := regions) (by omega) (.BEQ r1 r2 8)
    h0 s hpc (by cases regions <;> rfl) rfl
  by_cases heq : s.getReg r1 = s.getReg r2
  · have hs_eq : execInstrBr s (.BEQ r1 r2 8) = s.setPC (s.pc + signExtend13 8) := by
      simp [execInstrBr, heq]
    refine ⟨execInstrBr s (.BEQ r1 r2 8), 1, hb, by simp [heq], ?_,
      (by rw [hs_eq]; rfl), fun _ => by rw [hs_eq]; rfl⟩
    rw [hs_eq]; simp only [heq, ↓reduceIte, MachineState.setPC, hpc, pc_add_signExtend13_8]
  · let s1 := execInstrBr s (.BEQ r1 r2 8)
    have hbf : (s.getReg r1 == s.getReg r2) = false := beq_false_of_ne heq
    have hs1_eq : s1 = s.setPC (s.pc + 4) := by simp [s1, execInstrBr, hbf]
    have hpc1 : s1.pc = pcAt (cur + 1) := by rw [hs1_eq]; change s.pc + 4 = _; rw [hpc]; exact pc_add cur 1
    have hj := jal_x0_at (whole := whole) (regions := regions) hc ht h1 s1 hpc1
    refine ⟨execInstrBr s1 (.JAL .x0 (jalOff (cur + 1) tgt)), 2, hb.trans hj.1,
      by simp [heq], by simp [heq, hj.2.1],
      hj.2.2.1.trans (by rw [hs1_eq]; rfl), fun r => (hj.2.2.2 r).trans (by rw [hs1_eq]; rfl)⟩

/-- Conditional gate `gateNe r1 r2 cur tgt = [BNE r1 r2 8, JAL x0 (jalOff (cur + 1) tgt)]`. -/
theorem gateNe_at {whole : Image} {regions : Option MemoryRegions} {cur tgt : Nat}
    (hc : cur + 1 < 2 ^ 18) (ht : tgt < 2 ^ 18) (r1 r2 : Reg)
    (hcode : CodeSlice whole cur (gateNe r1 r2 cur tgt))
    (s : State) (hpc : s.pc = pcAt cur) :
    ∃ t steps,
      Cps whole regions s t steps steps ∧
      steps = (if s.getReg r1 ≠ s.getReg r2 then 1 else 2) ∧
      t.pc = (if s.getReg r1 ≠ s.getReg r2 then pcAt (cur + 2) else pcAt tgt) ∧
      t.mem = s.mem ∧
      (∀ r, t.getReg r = s.getReg r) := by
  have h0 : (whole.code[cur]?).bind decodeInstruction = some (.base (.BNE r1 r2 8)) := hcode.head
  have h1 : (whole.code[cur + 1]?).bind decodeInstruction =
      some (.base (.JAL .x0 (jalOff (cur + 1) tgt))) := hcode.tail.head
  have hb := step_at (whole := whole) (regions := regions) (by omega) (.BNE r1 r2 8)
    h0 s hpc (by cases regions <;> rfl) rfl
  by_cases hne : s.getReg r1 ≠ s.getReg r2
  · have hbt : (s.getReg r1 != s.getReg r2) = true := bne_iff_ne.mpr hne
    have hs_eq : execInstrBr s (.BNE r1 r2 8) = s.setPC (s.pc + signExtend13 8) := by
      simp [execInstrBr, hbt]
    refine ⟨execInstrBr s (.BNE r1 r2 8), 1, hb, by simp [hne], ?_,
      (by rw [hs_eq]; rfl), fun _ => by rw [hs_eq]; rfl⟩
    rw [hs_eq]; simp only [ite_eq_left hne, MachineState.setPC, hpc, pc_add_signExtend13_8]
  · have heq : s.getReg r1 = s.getReg r2 := Classical.not_not.mp hne
    let s1 := execInstrBr s (.BNE r1 r2 8)
    have hbf : (s.getReg r1 != s.getReg r2) = false := by simp [heq]
    have hs1_eq : s1 = s.setPC (s.pc + 4) := by simp [s1, execInstrBr, hbf]
    have hpc1 : s1.pc = pcAt (cur + 1) := by rw [hs1_eq]; change s.pc + 4 = _; rw [hpc]; exact pc_add cur 1
    have hj := jal_x0_at (whole := whole) (regions := regions) hc ht h1 s1 hpc1
    refine ⟨execInstrBr s1 (.JAL .x0 (jalOff (cur + 1) tgt)), 2, hb.trans hj.1,
      by simp [hne], by simp [hne, hj.2.1],
      hj.2.2.1.trans (by rw [hs1_eq]; rfl), fun r => (hj.2.2.2 r).trans (by rw [hs1_eq]; rfl)⟩

/-- Conditional gate `gateLtu r1 r2 cur tgt = [BLTU r1 r2 8, JAL x0 (jalOff (cur + 1) tgt)]`. -/
theorem gateLtu_at {whole : Image} {regions : Option MemoryRegions} {cur tgt : Nat}
    (hc : cur + 1 < 2 ^ 18) (ht : tgt < 2 ^ 18) (r1 r2 : Reg)
    (hcode : CodeSlice whole cur (gateLtu r1 r2 cur tgt))
    (s : State) (hpc : s.pc = pcAt cur) :
    ∃ t steps,
      Cps whole regions s t steps steps ∧
      steps = (if (s.getReg r1).toNat < (s.getReg r2).toNat then 1 else 2) ∧
      t.pc = (if (s.getReg r1).toNat < (s.getReg r2).toNat then pcAt (cur + 2) else pcAt tgt) ∧
      t.mem = s.mem ∧
      (∀ r, t.getReg r = s.getReg r) := by
  have h0 : (whole.code[cur]?).bind decodeInstruction = some (.base (.BLTU r1 r2 8)) := hcode.head
  have h1 : (whole.code[cur + 1]?).bind decodeInstruction =
      some (.base (.JAL .x0 (jalOff (cur + 1) tgt))) := hcode.tail.head
  have hb := step_at (whole := whole) (regions := regions) (by omega) (.BLTU r1 r2 8)
    h0 s hpc (by cases regions <;> rfl) rfl
  by_cases hlt : (s.getReg r1).toNat < (s.getReg r2).toNat
  · have hbt : (s.getReg r1).ult (s.getReg r2) = true := BitVec.ult_iff_toNat_lt.mpr hlt
    have hs_eq : execInstrBr s (.BLTU r1 r2 8) = s.setPC (s.pc + signExtend13 8) := by
      simp [execInstrBr, hbt]
    refine ⟨execInstrBr s (.BLTU r1 r2 8), 1, hb, by simp [hlt], ?_,
      (by rw [hs_eq]; rfl), fun _ => by rw [hs_eq]; rfl⟩
    rw [hs_eq]; simp only [hlt, ↓reduceIte, MachineState.setPC, hpc, pc_add_signExtend13_8]
  · let s1 := execInstrBr s (.BLTU r1 r2 8)
    have hbf : (s.getReg r1).ult (s.getReg r2) = false := by
      cases h : (s.getReg r1).ult (s.getReg r2)
      · rfl
      · exact absurd (BitVec.ult_iff_toNat_lt.mp h) hlt
    have hs1_eq : s1 = s.setPC (s.pc + 4) := by simp [s1, execInstrBr, hbf]
    have hpc1 : s1.pc = pcAt (cur + 1) := by rw [hs1_eq]; change s.pc + 4 = _; rw [hpc]; exact pc_add cur 1
    have hj := jal_x0_at (whole := whole) (regions := regions) hc ht h1 s1 hpc1
    refine ⟨execInstrBr s1 (.JAL .x0 (jalOff (cur + 1) tgt)), 2, hb.trans hj.1,
      by simp [hlt], by simp [hlt, hj.2.1],
      hj.2.2.1.trans (by rw [hs1_eq]; rfl), fun r => (hj.2.2.2 r).trans (by rw [hs1_eq]; rfl)⟩

/-- Composite 18-instruction macro `int64ToSmall`: converts signed int64 in `valReg` into `bkzSmall[smallIdx]`. -/
theorem int64ToSmall_at {cfg : BkzConfig} {regions : Option MemoryRegions} {cur heap smallIdx : Nat}
    {cells : AnyCell → Int} {words : BkzWord → Word}
    (hc : cur + 18 < 2 ^ 18) (valReg : Reg) (hvr18 : valReg ≠ .x18) (hsi : smallIdx < 2)
    (hbase_lt : BkzWordKind.bkzScalarTmp.base cfg < 2 ^ 44)
    (hsm_lt : BkzCellKind.bkzSmall.base cfg + 16 + BkzCellKind.bkzSmall.stride cfg * smallIdx < 2 ^ 44)
    (hcode : CodeSlice (bkzImage cfg) cur (int64ToSmall cfg valReg smallIdx cur))
    (s : State) (hpc : s.pc = pcAt cur) (hbase : s.getReg .x29 = BitVec.ofNat 64 heap)
    (realizes : RealizesAll cfg s heap cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ t,
      Cps (bkzImage cfg) regions s t 33 33 ∧
      t.pc = pcAt (cur + 18) ∧
      RealizesAll cfg t heap
        (updateMap cells (.bkz ⟨.bkzSmall, smallIdx⟩) (s.getReg valReg).toInt)
        (updateMap words ⟨.bkzScalarTmp, 0⟩ (s.getReg valReg)) ∧
      ControlFrame s t heap ∧
      t.getReg .x29 = s.getReg .x29 ∧
      t.getReg .x30 = s.getReg .x30 := by
  unfold int64ToSmall at hcode
  have hA := hcode.left.left.left
  have hB : ((bkzImage cfg).code[cur + 8]?).bind decodeInstruction = some (.base (.SD .x18 valReg 0)) :=
    (hcode.left.left.right.of_eq (by rw [len_loadWordAddrConst])).head
  have hC : CodeSlice (bkzImage cfg) (cur + 9)
      (loadCellPtrConst .x20 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) smallIdx) :=
    hcode.left.right.of_eq (by simp only [List.length_append, List.length_cons, List.length_nil, len_loadWordAddrConst])
  have hD : ((bkzImage cfg).code[cur + 17]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff (cur + 17) LEAF_INPUT_WORD))) :=
    (hcode.right.of_eq (by simp only [List.length_append, List.length_cons, List.length_nil,
      len_loadWordAddrConst, len_loadCellPtrConst])).head
  have h1 := loadWordAddrConst_at (whole := bkzImage cfg) (regions := regions) (start := cur) (by omega)
    .x18 (by decide) (by decide) (BkzWordKind.bkzScalarTmp.base cfg) 0 (by omega) hA s hpc hbase
  let s1 := runBlock (loadWordAddrConst .x18 (BkzWordKind.bkzScalarTmp.base cfg) 0) s
  have h1_ptr : s1.getReg .x18 = (BkzWord.mk .bkzScalarTmp 0).address cfg heap := h1.2.2.2.1
  have h1_val : s1.getReg valReg = s.getReg valReg := h1.2.2.2.2 valReg hvr18
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (h1.2.2.2.2 .x29 (by decide)).trans hbase
  have h1_30 : s1.getReg .x30 = s.getReg .x30 := h1.2.2.2.2 .x30 (by decide)
  have htmp_p : (BkzWord.mk .bkzScalarTmp 0).placed cfg := by
    change 0 < 2; omega
  have h2 := store_bkzWord_at (cfg := cfg) (regions := regions) (idx := cur + 8) (by omega)
    .x18 valReg hB s1 h1.2.1 (realizes.of_mem_eq h1.2.2.1) acc ⟨.bkzScalarTmp, 0⟩ htmp_p h1_ptr
  let s2 := execInstrBr s1 (.SD .x18 valReg 0)
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (h2.2.2.2.2 .x29).trans h1_29
  have h2_18 : s2.getReg .x18 = (BkzWord.mk .bkzScalarTmp 0).address cfg heap := (h2.2.2.2.2 .x18).trans h1_ptr
  have h2_30 : s2.getReg .x30 = s.getReg .x30 := (h2.2.2.2.2 .x30).trans h1_30
  have h3 := loadCellPtrConst_at (whole := bkzImage cfg) (regions := regions) (start := cur + 9) (by omega)
    .x20 (by decide) (by decide) (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) smallIdx
    hsm_lt hC s2 h2.2.1 h2_29
  let s3 := runBlock (loadCellPtrConst .x20 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) smallIdx) s2
  have h3_18 : s3.getReg .x18 = (BkzWord.mk .bkzScalarTmp 0).address cfg heap :=
    (h3.2.2.2.2 .x18 (by decide)).trans h2_18
  have h3_20 : s3.getReg .x20 = (AnyCell.bkz ⟨.bkzSmall, smallIdx⟩).pointer cfg heap := h3.2.2.2.1
  have h3_29 : s3.getReg .x29 = s.getReg .x29 := (h3.2.2.2.2 .x29 (by decide)).trans (h2_29.trans hbase.symm)
  have h3_30 : s3.getReg .x30 = s.getReg .x30 := (h3.2.2.2.2 .x30 (by decide)).trans h2_30
  have hsm_p : (AnyCell.bkz ⟨.bkzSmall, smallIdx⟩).placed cfg := by
    change smallIdx < 2; exact hsi
  have hsm_cap : 2 ≤ (AnyCell.bkz ⟨.bkzSmall, smallIdx⟩).capacity cfg := by show 2 ≤ 2; omega
  obtain ⟨t, h4⟩ := call_input_word_at (cfg := cfg) (regions := regions) (caller := cur + 17) (by omega)
    hD s3 h3.2.1 (h2.2.2.1.of_mem_eq h3.2.2.1) acc ⟨.bkzScalarTmp, 0⟩ htmp_p
    (.bkz ⟨.bkzSmall, smallIdx⟩) hsm_p hsm_cap h3_18 h3_20
  refine ⟨t, ((h1.1.trans h2.1).trans h3.1).trans h4.execution, h4.pc, ?_, ?_,
    (h4.registers .x29 (Or.inl rfl)).trans h3_29, (h4.registers .x30 (Or.inr rfl)).trans h3_30⟩
  · simpa [updateMap, h1_val] using h4.realizes
  · exact ((CellControl64.of_memory h1.2.2.1).trans h2.2.2.2.1).trans
      ((CellControl64.of_memory h3.2.2.1).trans h4.controls)

/-- Composite 18-instruction macro `cellX18ToInt64`: converts small cell at `x18` (`usedLength ≤ 2`) to signed int64 `rd`. -/
theorem cellX18ToInt64_at {cfg : BkzConfig} {regions : Option MemoryRegions} {cur heap : Nat}
    {cells : AnyCell → Int} {words : BkzWord → Word}
    (hc : cur + 18 < 2 ^ 18) (rd : Reg) (hrd0 : rd ≠ .x0) (hrd29 : rd ≠ .x29) (hrd30 : rd ≠ .x30)
    (hbase_lt : BkzWordKind.bkzScalarTmp.base cfg < 2 ^ 44)
    (hcode : CodeSlice (bkzImage cfg) cur (cellX18ToInt64 cfg rd cur))
    (s : State) (hpc : s.pc = pcAt cur) (hbase : s.getReg .x29 = BitVec.ofNat 64 heap)
    (realizes : RealizesAll cfg s heap cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (src : AnyCell) (hsp : src.placed cfg) (hsrc : s.getReg .x18 = src.pointer cfg heap)
    (hsmall : Digit32Cell.usedLength s (src.pointer cfg heap) ≤ 2) :
    ∃ t cyc,
      Cps (bkzImage cfg) regions s t cyc cyc ∧
      cyc ≤ 30 ∧
      t.pc = pcAt (cur + 18) ∧
      RealizesAll cfg t heap cells (updateMap words ⟨.bkzScalarTmp, 0⟩ (BitVec.ofInt 64 (cells src))) ∧
      ControlFrame s t heap ∧
      t.getReg rd = BitVec.ofInt 64 (cells src) ∧
      t.getReg .x29 = s.getReg .x29 ∧
      t.getReg .x30 = s.getReg .x30 := by
  unfold cellX18ToInt64 at hcode
  have hA := hcode.left.left.left
  have hB : ((bkzImage cfg).code[cur + 8]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff (cur + 8) LEAF_OUTPUT_WORD))) :=
    (hcode.left.left.right.of_eq (by rw [len_loadWordAddrConst])).head
  have hC : CodeSlice (bkzImage cfg) (cur + 9)
      (loadWordAddrConst .x20 (BkzWordKind.bkzScalarTmp.base cfg) 0) :=
    hcode.left.right.of_eq (by simp only [List.length_append, List.length_cons, List.length_nil, len_loadWordAddrConst])
  have hD : ((bkzImage cfg).code[cur + 17]?).bind decodeInstruction =
      some (.base (.LD rd .x20 0)) :=
    (hcode.right.of_eq (by simp only [List.length_append, List.length_cons, List.length_nil,
      len_loadWordAddrConst])).head
  have h1 := loadWordAddrConst_at (whole := bkzImage cfg) (regions := regions) (start := cur) (by omega)
    .x20 (by decide) (by decide) (BkzWordKind.bkzScalarTmp.base cfg) 0 (by omega) hA s hpc hbase
  let s1 := runBlock (loadWordAddrConst .x20 (BkzWordKind.bkzScalarTmp.base cfg) 0) s
  have h1_18 : s1.getReg .x18 = src.pointer cfg heap := (h1.2.2.2.2 .x18 (by decide)).trans hsrc
  have h1_20 : s1.getReg .x20 = (BkzWord.mk .bkzScalarTmp 0).address cfg heap := h1.2.2.2.1
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (h1.2.2.2.2 .x29 (by decide)).trans hbase
  have h1_30 : s1.getReg .x30 = s.getReg .x30 := h1.2.2.2.2 .x30 (by decide)
  have h1_sm : Digit32Cell.usedLength s1 (src.pointer cfg heap) ≤ 2 := by
    unfold Digit32Cell.usedLength; rw [show s1.getMem = s.getMem from congrArg (fun m a => m a) h1.2.2.1]; exact hsmall
  have htmp_p : (BkzWord.mk .bkzScalarTmp 0).placed cfg := by
    change 0 < 2; omega
  obtain ⟨s2, c2, h2, hc2⟩ := call_output_word_at (cfg := cfg) (regions := regions) (caller := cur + 8) (by omega)
    hB s1 h1.2.1 (realizes.of_mem_eq h1.2.2.1) acc src hsp ⟨.bkzScalarTmp, 0⟩ htmp_p h1_18 h1_20 h1_sm
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (h2.registers .x29 (Or.inl rfl)).trans h1_29
  have h2_30 : s2.getReg .x30 = s.getReg .x30 := (h2.registers .x30 (Or.inr rfl)).trans h1_30
  have h3 := loadWordAddrConst_at (whole := bkzImage cfg) (regions := regions) (start := cur + 9) (by omega)
    .x20 (by decide) (by decide) (BkzWordKind.bkzScalarTmp.base cfg) 0 (by omega) hC s2 h2.pc h2_29
  let s3 := runBlock (loadWordAddrConst .x20 (BkzWordKind.bkzScalarTmp.base cfg) 0) s2
  have h3_20 : s3.getReg .x20 = (BkzWord.mk .bkzScalarTmp 0).address cfg heap := h3.2.2.2.1
  have h3_29 : s3.getReg .x29 = s.getReg .x29 := (h3.2.2.2.2 .x29 (by decide)).trans (h2_29.trans hbase.symm)
  have h3_30 : s3.getReg .x30 = s.getReg .x30 := (h3.2.2.2.2 .x30 (by decide)).trans h2_30
  have h4 := load_bkzWord_at (cfg := cfg) (regions := regions) (idx := cur + 17) (by omega)
    rd .x20 hrd0 hD s3 h3.2.1 (h2.realizes.of_mem_eq h3.2.2.1) acc ⟨.bkzScalarTmp, 0⟩ htmp_p h3_20
  refine ⟨execInstrBr s3 (.LD rd .x20 0), 8 + c2 + 8 + 1,
    ((h1.1.trans h2.execution).trans h3.1).trans h4.1, by omega, h4.2.1,
    (h2.realizes.of_mem_eq h3.2.2.1).of_mem_eq h4.2.2.1,
    ((CellControl64.of_memory h1.2.2.1).trans h2.controls).trans
      ((CellControl64.of_memory h3.2.2.1).trans (CellControl64.of_memory h4.2.2.1)),
    by simpa [updateMap] using h4.2.2.2.1,
    (h4.2.2.2.2 .x29 hrd29.symm).trans h3_29,
    (h4.2.2.2.2 .x30 hrd30.symm).trans h3_30⟩

/-- Generic counted-loop theorem for `loopHead slotIdx slotBound headIdx exitIdx` + body + `loopTail slotIdx tailIdx headIdx`. -/
theorem forLoop_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap slotIdx slotBound headIdx tailIdx exitIdx bound bodySteps bodyCycles : Nat}
    (hhead : headIdx + 4 < 2 ^ 18) (htail : tailIdx + 4 < 2 ^ 18) (hexit : exitIdx < 2 ^ 18)
    (hsi : slotIdx < 64) (hsb : slotBound < 64)
    (hbound : bound < 2 ^ 60)
    (hcodeHead : CodeSlice (bkzImage cfg) headIdx (loopHead slotIdx slotBound headIdx exitIdx))
    (hcodeTail : CodeSlice (bkzImage cfg) tailIdx (loopTail slotIdx tailIdx headIdx))
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (Inv : Nat → State → Prop)
    (hInvState : ∀ i s, i ≤ bound → Inv i s →
      s.pc = pcAt headIdx ∧
      s.getReg .x29 = BitVec.ofNat 64 heap ∧
      s.getMem (slotAddress heap slotIdx) = BitVec.ofNat 64 i ∧
      s.getMem (slotAddress heap slotBound) = BitVec.ofNat 64 bound)
    (hBody : ∀ i s, i < bound → Inv i s →
      ∀ sBody, sBody.pc = pcAt (headIdx + 4) → sBody.mem = s.mem →
        sBody.getReg .x29 = BitVec.ofNat 64 heap → sBody.getReg .x30 = s.getReg .x30 →
        sBody.getReg .x21 = BitVec.ofNat 64 i → sBody.getReg .x22 = BitVec.ofNat 64 bound →
        ∃ sTail bs bc,
          Cps (bkzImage cfg) regions sBody sTail bs bc ∧
          bs ≤ bodySteps ∧ bc ≤ bodyCycles ∧
          sTail.pc = pcAt tailIdx ∧
          sTail.getReg .x29 = BitVec.ofNat 64 heap ∧
          sTail.getMem (slotAddress heap slotIdx) = BitVec.ofNat 64 i ∧
          sTail.getMem (slotAddress heap slotBound) = BitVec.ofNat 64 bound ∧
          (∀ sNext,
            sNext.pc = pcAt headIdx →
            sNext.getReg .x29 = BitVec.ofNat 64 heap →
            sNext.getReg .x30 = sTail.getReg .x30 →
            sNext.getMem (slotAddress heap slotIdx) = BitVec.ofNat 64 (i + 1) →
            (∀ addr, addr ≠ slotAddress heap slotIdx → sNext.getMem addr = sTail.getMem addr) →
            Inv (i + 1) sNext)) :
    ∀ start s, start ≤ bound → Inv start s →
      ∃ t steps cycles,
        Cps (bkzImage cfg) regions s t steps cycles ∧
        steps ≤ (bound - start) * (bodySteps + 7) + 4 ∧
        cycles ≤ (bound - start) * (bodyCycles + 7) + 4 ∧
        t.pc = pcAt exitIdx ∧
        ∃ sEnd, Inv bound sEnd ∧ t.mem = sEnd.mem ∧
          t.getReg .x29 = sEnd.getReg .x29 ∧ t.getReg .x30 = sEnd.getReg .x30 := by
  have hcode0 : ((bkzImage cfg).code[headIdx]?).bind decodeInstruction =
      some (.base (.LD .x21 .x29 (immediate slotIdx))) := hcodeHead.head
  have hcode1 : ((bkzImage cfg).code[headIdx + 1]?).bind decodeInstruction =
      some (.base (.LD .x22 .x29 (immediate slotBound))) := hcodeHead.tail.head
  have hcode23 : CodeSlice (bkzImage cfg) (headIdx + 2) (gateLtu .x21 .x22 (headIdx + 2) exitIdx) := by
    have h := hcodeHead.tail.tail.of_eq (show headIdx + 1 + 1 = headIdx + 2 by omega)
    intro j hj
    have hj' : j < 2 := by simpa [len_gateLtu] using hj
    have hc := h j hj'
    interval_cases j
    · simpa [gateLtu] using hc
    · simpa [gateLtu, show headIdx + 2 + 1 = headIdx + 3 by omega] using hc
  have htcode0 : ((bkzImage cfg).code[tailIdx]?).bind decodeInstruction =
      some (.base (.LD .x21 .x29 (immediate slotIdx))) := hcodeTail.head
  have htcode1 : ((bkzImage cfg).code[tailIdx + 1]?).bind decodeInstruction =
      some (.base (.ADDI .x21 .x21 1)) := hcodeTail.tail.head
  have htcode2 : ((bkzImage cfg).code[tailIdx + 2]?).bind decodeInstruction =
      some (.base (.SD .x29 .x21 (immediate slotIdx))) := (hcodeTail.tail.tail.of_eq (by omega)).head
  have htcode3 : ((bkzImage cfg).code[tailIdx + 3]?).bind decodeInstruction =
      some (.base (.JAL .x0 (jalOff (tailIdx + 3) headIdx))) := (hcodeTail.tail.tail.tail.of_eq (by omega)).head
  have runHead : ∀ i s, i ≤ bound → Inv i s →
      ∃ sH st,
        Cps (bkzImage cfg) regions s sH st st ∧
        st = (if i < bound then 3 else 4) ∧
        sH.pc = (if i < bound then pcAt (headIdx + 4) else pcAt exitIdx) ∧
        sH.mem = s.mem ∧
        sH.getReg .x29 = BitVec.ofNat 64 heap ∧
        sH.getReg .x30 = s.getReg .x30 ∧
        sH.getReg .x21 = BitVec.ofNat 64 i ∧
        sH.getReg .x22 = BitVec.ofNat 64 bound := by
    intro i s hle hInv
    obtain ⟨hpc, h29, hidx, hbd⟩ := hInvState i s hle hInv
    have hl1 := load_slot_at (cfg := cfg) (regions := regions) (idx := headIdx) (by omega)
      .x21 (by decide) hsi hcode0 s hpc h29 acc
    let s1 := execInstrBr s (.LD .x21 .x29 (immediate slotIdx))
    have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hl1.2.2.2.2 .x29 (by decide)).trans h29
    have h1_30 : s1.getReg .x30 = s.getReg .x30 := hl1.2.2.2.2 .x30 (by decide)
    have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 i := hl1.2.2.2.1.trans hidx
    have hl2 := load_slot_at (cfg := cfg) (regions := regions) (idx := headIdx + 1) (by omega)
      .x22 (by decide) hsb hcode1 s1 hl1.2.1 h1_29 acc
    let s2 := execInstrBr s1 (.LD .x22 .x29 (immediate slotBound))
    have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hl2.2.2.2.2 .x29 (by decide)).trans h1_29
    have h2_30 : s2.getReg .x30 = s.getReg .x30 := (hl2.2.2.2.2 .x30 (by decide)).trans h1_30
    have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 i := (hl2.2.2.2.2 .x21 (by decide)).trans h1_21
    have h2_22 : s2.getReg .x22 = BitVec.ofNat 64 bound :=
      hl2.2.2.2.1.trans (by rw [show s1.getMem = s.getMem from congrArg (fun m a => m a) hl1.2.2.1]; exact hbd)
    obtain ⟨sH, gs, hgcps, hgst, hgpc, hgmem, hgreg⟩ :=
      gateLtu_at (whole := bkzImage cfg) (regions := regions) (by omega) hexit .x21 .x22 hcode23 s2 hl2.2.1
    have hlt_iff : ((s2.getReg .x21).toNat < (s2.getReg .x22).toNat) ↔ i < bound := by
      rw [h2_21, h2_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    refine ⟨sH, 1 + 1 + gs, (hl1.1.trans hl2.1).trans hgcps, ?_, ?_, hgmem.trans (hl2.2.2.1.trans hl1.2.2.1),
      (hgreg .x29).trans h2_29, (hgreg .x30).trans h2_30, (hgreg .x21).trans h2_21, (hgreg .x22).trans h2_22⟩
    · by_cases hlt : i < bound <;> simp [hlt, hlt_iff, hgst]
    · by_cases hlt : i < bound
      · simp [hlt, hlt_iff, hgpc, show headIdx + 2 + 2 = headIdx + 4 by omega]
      · simp [hlt, hlt_iff, hgpc]
  suffices hInd : ∀ rem start s, start + rem = bound → Inv start s →
      ∃ t steps cycles,
        Cps (bkzImage cfg) regions s t steps cycles ∧
        steps ≤ rem * (bodySteps + 7) + 4 ∧
        cycles ≤ rem * (bodyCycles + 7) + 4 ∧
        t.pc = pcAt exitIdx ∧
        ∃ sEnd, Inv bound sEnd ∧ t.mem = sEnd.mem ∧
          t.getReg .x29 = sEnd.getReg .x29 ∧ t.getReg .x30 = sEnd.getReg .x30 by
    intro start s hle hInv
    exact hInd (bound - start) start s (by omega) hInv
  intro rem
  induction rem with
  | zero =>
    intro start s heq hInv
    have hst : start = bound := by omega
    subst hst
    obtain ⟨sH, st, hcps, hst_eq, hpc, hmem, h29, h30, _, _⟩ := runHead start s le_rfl hInv
    have hlt : ¬ start < start := Nat.lt_irrefl _
    simp only [hlt, ↓reduceIte] at hst_eq hpc
    subst hst_eq
    have hs29 := (hInvState start s le_rfl hInv).2.1
    exact ⟨sH, 4, 4, hcps, by omega, by omega, hpc, s, hInv, hmem, h29.trans hs29.symm, h30⟩
  | succ rem ih =>
    intro start s heq hInv
    have hlt : start < bound := by omega
    obtain ⟨sH, st, hcpsH, hst_eq, hpcH, hmemH, h29H, h30H, h21H, h22H⟩ :=
      runHead start s (Nat.le_of_lt hlt) hInv
    simp only [hlt, ↓reduceIte] at hst_eq hpcH
    subst hst_eq
    obtain ⟨sTail, bs, bc, hcpsB, hbs_le, hbc_le, hpcT, h29T, hidxT, hbdT, hNext⟩ :=
      hBody start s hlt hInv sH hpcH hmemH h29H h30H h21H h22H
    have ht0 := load_slot_at (cfg := cfg) (regions := regions) (idx := tailIdx) (by omega)
      .x21 (by decide) hsi htcode0 sTail hpcT h29T acc
    let sT1 := execInstrBr sTail (.LD .x21 .x29 (immediate slotIdx))
    have ht1_21 : sT1.getReg .x21 = BitVec.ofNat 64 start := ht0.2.2.2.1.trans hidxT
    have ht1_29 : sT1.getReg .x29 = BitVec.ofNat 64 heap := (ht0.2.2.2.2 .x29 (by decide)).trans h29T
    have ht1_30 : sT1.getReg .x30 = sTail.getReg .x30 := ht0.2.2.2.2 .x30 (by decide)
    have ht1 := step_at (whole := bkzImage cfg) (regions := regions) (by omega) (.ADDI .x21 .x21 1)
      htcode1 sT1 ht0.2.1 (by cases regions <;> rfl) rfl
    let sT2 := execInstrBr sT1 (.ADDI .x21 .x21 1)
    have ht2_pc : sT2.pc = pcAt (tailIdx + 2) := by
      change sT1.pc + 4 = pcAt (tailIdx + 2); rw [ht0.2.1]; exact pc_add (tailIdx + 1) 1
    have ht2_21 : sT2.getReg .x21 = BitVec.ofNat 64 (start + 1) := by
      simp only [sT2, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x21 ≠ .x0),
        ht1_21, show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    have ht2_29 : sT2.getReg .x29 = BitVec.ofNat 64 heap := by
      simp only [sT2, execInstrBr, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x29)]
      exact ht1_29
    have ht2_30 : sT2.getReg .x30 = sTail.getReg .x30 := by
      simp only [sT2, execInstrBr, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x21 ≠ .x30)]
      exact ht1_30
    have haddrT : sT2.getReg .x29 + signExtend12 (immediate slotIdx) = slotAddress heap slotIdx :=
      slot_address sT2 heap slotIdx ht2_29 hsi
    have ht2 := store_step_at (whole := bkzImage cfg) (regions := regions) (idx := tailIdx + 2) (by omega)
      .x29 .x21 (immediate slotIdx) htcode2 sT2 ht2_pc (by rw [haddrT]; exact acc.slot slotIdx hsi)
    let sT3 := execInstrBr sT2 (.SD .x29 .x21 (immediate slotIdx))
    have ht3_pc : sT3.pc = pcAt (tailIdx + 3) := by
      change sT2.pc + 4 = pcAt (tailIdx + 3); rw [ht2_pc]; exact pc_add (tailIdx + 2) 1
    have ht3 := jal_x0_at (whole := bkzImage cfg) (regions := regions) (by omega) (by omega)
      htcode3 sT3 ht3_pc
    let sNext := execInstrBr sT3 (.JAL .x0 (jalOff (tailIdx + 3) headIdx))
    have ht2_mem : sT2.mem = sTail.mem := ht0.2.2.1
    have hInvNext : Inv (start + 1) sNext := by
      apply hNext sNext ht3.2.1 ((ht3.2.2.2 .x29).trans ht2_29)
        ((ht3.2.2.2 .x30).trans ht2_30)
      · rw [show sNext.getMem = sT3.getMem from congrArg (fun m a => m a) ht3.2.2.1]
        simp only [sT3, execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem,
          haddrT, beq_self_eq_true, ↓reduceIte, ht2_21]
      · intro addr hneAddr
        rw [show sNext.getMem addr = sT3.getMem addr from congrArg (fun m => m addr) ht3.2.2.1]
        simp only [sT3, execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem, haddrT]
        simp [hneAddr, ht2_mem]
    obtain ⟨t, rSteps, rCycles, hcpsR, hrS, hrC, hpcEnd, hEnd⟩ :=
      ih (start + 1) sNext (by omega) hInvNext
    refine ⟨t, 3 + bs + 1 + 1 + 1 + 1 + rSteps, 3 + bc + 1 + 1 + 1 + 1 + rCycles,
      ((((((hcpsH.trans hcpsB).trans ht0.1).trans ht1).trans ht2).trans ht3.1).trans hcpsR),
      ?_, ?_, hpcEnd, hEnd⟩
    · have : (rem + 1) * (bodySteps + 7) = rem * (bodySteps + 7) + (bodySteps + 7) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    · have : (rem + 1) * (bodyCycles + 7) = rem * (bodyCycles + 7) + (bodyCycles + 7) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-- For any canonical `Digit32Cell` with `0 < L`, `|value| < 2^(32 * L)` implies `usedLength ≤ L`. -/
theorem usedLength_le_of_natAbs_lt {s : State} {ptr : Word} {cap L : Nat}
    (hvalid : Digit32Cell.Valid s ptr cap) (hL : 0 < L)
    (hlt : (Digit32Cell.value s ptr).natAbs < 2 ^ (32 * L)) :
    Digit32Cell.usedLength s ptr ≤ L := by
  by_contra hgt
  have hge : L + 1 ≤ Digit32Cell.usedLength s ptr := by omega
  have hlen : (Digit32Cell.words s ptr).length = Digit32Cell.usedLength s ptr :=
    LimbMemory.readWords_length s ptr _
  have hval_abs : (Digit32Cell.value s ptr).natAbs = Digit32.value (Digit32Cell.words s ptr) := by
    unfold Digit32Cell.value Digit32Cell.signedValue
    cases Digit32Cell.sign s ptr <;> simp
  rw [hval_abs] at hlt
  rcases hvalid.canonical with hzero | ⟨hne, hlast⟩
  · have : (Digit32Cell.words s ptr).length = 1 := by rw [hzero]; rfl
    omega
  · have hsplit := (List.dropLast_append_getLast hne).symm
    have hlast_ne : (Digit32Cell.words s ptr).getLast hne ≠ 0 := by
      intro hz; apply hlast; rw [List.getLast?_eq_some_getLast hne, hz]
    have hlast_pos : 0 < ((Digit32Cell.words s ptr).getLast hne).toNat := by
      by_contra h0; apply hlast_ne; apply BitVec.eq_of_toNat_eq; change _ = 0; omega
    have hval_ge : (2 ^ 32) ^ (Digit32Cell.words s ptr).dropLast.length ≤
        Digit32.value (Digit32Cell.words s ptr) := by
      conv_rhs => rw [hsplit, Digit32.value_append]
      have h1 : Digit32.value [(Digit32Cell.words s ptr).getLast hne] =
          ((Digit32Cell.words s ptr).getLast hne).toNat := by
        simp [Digit32.value]
      rw [h1, show Digit32.base = 2 ^ 32 from rfl]
      have hmul : 1 * (2 ^ 32) ^ (Digit32Cell.words s ptr).dropLast.length ≤
          ((Digit32Cell.words s ptr).getLast hne).toNat * (2 ^ 32) ^ (Digit32Cell.words s ptr).dropLast.length :=
        Nat.mul_le_mul_right _ hlast_pos
      rw [Nat.mul_comm ((2 ^ 32) ^ _)]
      omega
    have hdl : L ≤ (Digit32Cell.words s ptr).dropLast.length := by
      rw [List.length_dropLast, hlen]; omega
    have hpow : 2 ^ (32 * L) ≤ (2 ^ 32) ^ (Digit32Cell.words s ptr).dropLast.length := by
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) hdl
    omega

end HermiteSVP.Bkz.Primitives

#print axioms HermiteSVP.Bkz.Primitives.loadConst5_at
#print axioms HermiteSVP.Bkz.Primitives.call_set_small_at
#print axioms HermiteSVP.Bkz.Primitives.call_copy_at
#print axioms HermiteSVP.Bkz.Primitives.call_mul_at
#print axioms HermiteSVP.Bkz.Primitives.call_add_sub_at
#print axioms HermiteSVP.Bkz.Primitives.call_floor_base_at
#print axioms HermiteSVP.Bkz.Primitives.call_input_word_at
#print axioms HermiteSVP.Bkz.Primitives.call_output_word_at
#print axioms HermiteSVP.Bkz.Primitives.int64ToSmall_at
#print axioms HermiteSVP.Bkz.Primitives.cellX18ToInt64_at
#print axioms HermiteSVP.Bkz.Primitives.forLoop_at
