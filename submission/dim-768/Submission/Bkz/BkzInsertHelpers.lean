import Submission.Bkz.BkzPrimitives

/-!
# Live-Cell Realization Helpers for BKZ Euclidean Insertion (`blk16..blk19`)

`CellClear64` initializes only base cells (`[0..scratchBytes)`). Unwritten `BkzCell`s start
with `usedLength = 0`, violating `Digit32Cell.Valid.positive`, so `RealizesAll` is uninhabited
on states reachable from `riscvDimensionInitial`.

`RealizesLive cfg s heap live cells words` tracks a predicate `live : BkzCell → Prop` of
initialized `BkzCell`s while requiring `Digit32Cell.Valid` on all placed base cells and exact
values on all placed `BkzWord`s. Write-only leaf operations (`LEAF_COPY`, `LEAF_MUL`,
`LEAF_ADD`/`LEAF_SUB`, `LEAF_INPUT_WORD`) require liveness only on their inputs and add their
destination cell to `live`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

namespace HermiteSVP.Bkz.InsertHelpers

open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll WordArithmetic ControlLoop64 StraightExecution CellLayout64 CellHeap64 CellControl64
open HermiteSVP.Lll.Digit32MemorySplice HermiteSVP.Lll.SignedMemory
open HermiteSVP.Bkz.Transport HermiteSVP.Bkz.Encode HermiteSVP.Bkz.Layout
open HermiteSVP.Bkz.Program HermiteSVP.Bkz.Primitives

/-- Base cells are always live; a `BkzCell` is live iff it satisfies `live`. -/
def anyLive (live : BkzCell → Prop) : AnyCell → Prop
  | .base _ => True
  | .bkz b  => live b

/-- Extend a live-cell predicate with `target` (no-op for base cells). -/
def addLive (live : BkzCell → Prop) : AnyCell → BkzCell → Prop
  | .base _ => live
  | .bkz b  => fun x => x = b ∨ live x

/-- Standard live set for the `s × k` entries of `bkzBlock`. -/
def liveBlock (s k : Nat) : BkzCell → Prop :=
  fun b => b.kind = .bkzBlock ∧ ∃ u < s, ∃ r < k, b.index = 1024 * u + r

theorem anyLive_addLive_self (live : BkzCell → Prop) (target : AnyCell) :
    anyLive (addLive live target) target := by
  cases target with
  | base _ => trivial
  | bkz b => exact Or.inl rfl

theorem anyLive_addLive_mono (live : BkzCell → Prop) (target ac : AnyCell)
    (h : anyLive live ac) : anyLive (addLive live target) ac := by
  cases target <;> cases ac <;> first | trivial | exact Or.inr h | assumption

/-- Live-cell realization invariant: all placed base cells and all live placed `BkzCell`s are
valid `Digit32Cell`s matching `cells`, and all placed `BkzWord`s match `words`. -/
structure RealizesLive (cfg : BkzConfig) (s : State) (heap : Nat)
    (live : BkzCell → Prop) (cells : AnyCell → Int) (words : BkzWord → Word) : Prop where
  cellValid : ∀ ac, ac.placed cfg → anyLive live ac →
    Digit32Cell.Valid s (ac.pointer cfg heap) (ac.capacity cfg) ∧
    Digit32Cell.value s (ac.pointer cfg heap) = cells ac
  wordVal : ∀ w, w.placed cfg → s.getMem (w.address cfg heap) = words w

theorem RealizesLive.toBase {cfg : BkzConfig} {s : State} {heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (r : RealizesLive cfg s heap live cells words) :
    CellHeap64.Realizes s heap (fun c => cells (.base c)) :=
  fun c hc => r.cellValid (.base c) hc trivial

theorem RealizesLive.ofBase {cfg : BkzConfig} {s : State} {heap : Nat}
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (hBase : CellHeap64.Realizes s heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s.getMem (w.address cfg heap) = words w) :
    RealizesLive cfg s heap (fun _ => False) (fun | .base c => baseCells c | .bkz _ => 0) words :=
  ⟨fun ac hp hlive => by
    cases ac with
    | base c => exact hBase c hp
    | bkz b => exact hlive.elim,
   hWords⟩

theorem RealizesLive.weaken {cfg : BkzConfig} {s : State} {heap : Nat}
    {live1 live2 : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (r : RealizesLive cfg s heap live1 cells words)
    (hsub : ∀ b, live2 b → live1 b) :
    RealizesLive cfg s heap live2 cells words :=
  ⟨fun ac hp h2 => r.cellValid ac hp (by cases ac with | base _ => trivial | bkz b => exact hsub b h2),
   r.wordVal⟩

theorem RealizesLive.of_mem_eq {cfg : BkzConfig} {s t : State} {heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (r : RealizesLive cfg s heap live cells words) (hmem : t.mem = s.mem) :
    RealizesLive cfg t heap live cells words := by
  refine ⟨fun ac hp hlive => ?_, fun w hw => (congrFun hmem _).trans (r.wordVal w hw)⟩
  have h := r.cellValid ac hp hlive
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

private theorem cell_frame_preserves_live {cfg : BkzConfig} {s t : State} {heap : Nat} {ac : AnyCell}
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

theorem RealizesLive.of_outside_cell {cfg : BkzConfig} {s t : State} {heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (r : RealizesLive cfg s heap live cells words) (space : heap + totalScratchBytes cfg ≤ 2 ^ 64)
    (target : AnyCell) (htp : target.placed cfg) (newVal : Int)
    (hvalid : Digit32Cell.Valid t (target.pointer cfg heap) (target.capacity cfg))
    (hval : Digit32Cell.value t (target.pointer cfg heap) = newVal)
    (hframe : ∀ addr,
      (∀ i < target.capacity cfg, addr ≠ atOffset (target.pointer cfg heap) i) →
      addr ≠ target.pointer cfg heap - 16 → addr ≠ target.pointer cfg heap - 8 →
      t.getMem addr = s.getMem addr) :
    RealizesLive cfg t heap (addLive live target) (updateMap cells target newVal) words := by
  refine ⟨fun ac hp hlive => ?_, fun w hw => ?_⟩
  · by_cases hEq : ac = target
    · subst hEq; simp only [updateMap, ↓reduceIte]; exact ⟨hvalid, hval⟩
    · have hlive_old : anyLive live ac := by
        cases ac with
        | base _ => trivial
        | bkz b =>
          cases target with
          | base _ => exact hlive
          | bkz tb =>
            rcases hlive with rfl | hb
            · exact absurd rfl hEq
            · exact hb
      have hprior := r.cellValid ac hp hlive_old
      have hpres := cell_frame_preserves_live hprior.1 (fun i hi => by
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

theorem RealizesLive.of_outside_word {cfg : BkzConfig} {s t : State} {heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (r : RealizesLive cfg s heap live cells words) (space : heap + totalScratchBytes cfg ≤ 2 ^ 64)
    (target : BkzWord) (htp : target.placed cfg) (newVal : Word)
    (hval : t.getMem (target.address cfg heap) = newVal)
    (hframe : ∀ addr, addr ≠ target.address cfg heap → t.getMem addr = s.getMem addr) :
    RealizesLive cfg t heap live cells (updateMap words target newVal) := by
  refine ⟨fun ac hp hlive => ?_, fun w hw => ?_⟩
  · have hprior := r.cellValid ac hp hlive
    have hpres := cell_frame_preserves_live hprior.1
      (fun i hi => hframe _ (ac.word_ne_bkzWord cfg heap target hp htp space i hi))
    exact ⟨hpres.1, hpres.2.trans hprior.2⟩
  · by_cases hEq : w = target
    · subst hEq; simp only [updateMap, ↓reduceIte]; exact hval
    · simp only [updateMap, hEq, ↓reduceIte]
      exact (hframe _ (w.apart cfg heap target hw htp hEq space)).trans (r.wordVal w hw)

theorem RealizesLive.of_slot_store {cfg : BkzConfig} {s t : State} {heap slot : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (r : RealizesLive cfg s heap live cells words) (space : heap + totalScratchBytes cfg ≤ 2 ^ 64)
    (hslot : slot < 64)
    (hframe : ∀ addr, addr ≠ slotAddress heap slot → t.getMem addr = s.getMem addr) :
    RealizesLive cfg t heap live cells words := by
  refine ⟨fun ac hp hlive => ?_, fun w hw => (hframe _ (bkzWord_ne_slot cfg heap w slot hw hslot space)).trans (r.wordVal w hw)⟩
  have hprior := r.cellValid ac hp hlive
  have hpres := cell_frame_preserves_live hprior.1
    (fun i hi => hframe _ (ac.word_ne_slot cfg heap slot hp hslot space i hi))
  exact ⟨hpres.1, hpres.2.trans hprior.2⟩

/-- Live-cell call result bundle (mirrors `BkzCallResult`). -/
structure BkzCallResultLive (cfg : BkzConfig) (regions : Option MemoryRegions)
    (caller heap : Nat) (s t : State) (live' : BkzCell → Prop)
    (cells' : AnyCell → Int) (words' : BkzWord → Word) (steps cycles : Nat) : Prop where
  execution : Cps (bkzImage cfg) regions s t steps cycles
  pc : t.pc = pcAt (caller + 1)
  realizes : RealizesLive cfg t heap live' cells' words'
  controls : ControlFrame s t heap
  registers : ∀ r : Reg, r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r

/-! ## Live-Cell Primitive Wrappers -/

theorem store_slot_live {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap slot : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : idx < 2 ^ 40) (rs : Reg) (hslot : slot < 64)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction =
      some (.base (.SD .x29 rs (immediate slot))))
    (s : State) (hpc : s.pc = pcAt idx) (hbase : s.getReg .x29 = BitVec.ofNat 64 heap)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    let t := execInstrBr s (.SD .x29 rs (immediate slot))
    Cps (bkzImage cfg) regions s t 1 1 ∧
    t.pc = pcAt (idx + 1) ∧
    RealizesLive cfg t heap live cells words ∧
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

theorem load_bkzWord_live {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : idx < 2 ^ 40) (rd baseReg : Reg) (hrd : rd ≠ .x0)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction = some (.base (.LD rd baseReg 0)))
    (s : State) (hpc : s.pc = pcAt idx)
    (realizes : RealizesLive cfg s heap live cells words)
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

theorem store_bkzWord_live {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : idx < 2 ^ 40) (baseReg rs : Reg)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction = some (.base (.SD baseReg rs 0)))
    (s : State) (hpc : s.pc = pcAt idx)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (w : BkzWord) (hwp : w.placed cfg) (hptr : s.getReg baseReg = w.address cfg heap) :
    let t := execInstrBr s (.SD baseReg rs 0)
    Cps (bkzImage cfg) regions s t 1 1 ∧
    t.pc = pcAt (idx + 1) ∧
    RealizesLive cfg t heap live cells (updateMap words w (s.getReg rs)) ∧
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

theorem store_persist_live {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap k : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : idx < 2 ^ 40) (rs : Reg) (hk : k < 8)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction =
      some (.base (.SD .x18 rs (BitVec.ofNat 12 (8 * k)))))
    (s : State) (hpc : s.pc = pcAt idx)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (hptr : s.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap) :
    let t := execInstrBr s (.SD .x18 rs (BitVec.ofNat 12 (8 * k)))
    Cps (bkzImage cfg) regions s t 1 1 ∧
    t.pc = pcAt (idx + 1) ∧
    RealizesLive cfg t heap live cells (updateMap words ⟨.persist, k⟩ (s.getReg rs)) ∧
    ControlFrame s t heap ∧
    (∀ r, t.getReg r = s.getReg r) := by
  have hwp : (BkzWord.mk .persist k).placed cfg := by show k < 8; exact hk
  have hse : signExtend12 (BitVec.ofNat 12 (8 * k)) = BitVec.ofNat 64 (8 * k) := by
    have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have haddr : s.getReg .x18 + signExtend12 (BitVec.ofNat 12 (8 * k)) = (BkzWord.mk .persist k).address cfg heap := by
    rw [hptr, hse]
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

theorem call_copy_live {cfg : BkzConfig} {regions : Option MemoryRegions} {caller heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : caller < 2 ^ 18)
    (hcall : ((bkzImage cfg).code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller LEAF_COPY))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (src dst : AnyCell) (hsp : src.placed cfg) (hdp : dst.placed cfg)
    (hsrcLive : anyLive live src) (hne : dst ≠ src)
    (hsrc : s.getReg .x18 = src.pointer cfg heap) (hdst : s.getReg .x20 = dst.pointer cfg heap)
    (count : Nat) (hlen : Digit32Cell.usedLength s (src.pointer cfg heap) = count)
    (hfits : count ≤ dst.capacity cfg) :
    ∃ t, BkzCallResultLive cfg regions caller heap s t
      (addLive live dst) (updateMap cells dst (cells src)) words (6 * count + 8) (6 * count + 8) ∧
      t.getReg .x20 = dst.pointer cfg heap := by
  let off := jalOff caller LEAF_COPY
  let entered := CallExecution.callState off s
  have hent : RealizesLive cfg entered heap live cells words := realizes.of_mem_eq rfl
  have henc_pc : entered.pc = Digit32SignedAdd.pcAt LEAF_COPY 0 := by
    simpa only [Digit32SignedAdd.pcAt, Nat.add_zero] using
      CallExecution.call_pc off s caller LEAF_COPY hpc (pcAt_add_jalOff hb (by unfold LEAF_COPY; decide))
  have hsv := (hent.cellValid src hsp hsrcLive).1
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
    exact hv.trans (hent.cellValid src hsp hsrcLive).2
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

theorem call_mul_live {cfg : BkzConfig} {regions : Option MemoryRegions} {caller heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : caller < 2 ^ 18)
    (hcall : ((bkzImage cfg).code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller LEAF_MUL))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (a b dst : AnyCell) (hap : a.placed cfg) (hbp : b.placed cfg) (hdp : dst.placed cfg)
    (haLive : anyLive live a) (hbLive : anyLive live b)
    (hneA : dst ≠ a) (hneB : dst ≠ b)
    (ha : s.getReg .x18 = a.pointer cfg heap) (hb' : s.getReg .x19 = b.pointer cfg heap)
    (hd : s.getReg .x20 = dst.pointer cfg heap)
    (m n : Nat) (hm : Digit32Cell.usedLength s (a.pointer cfg heap) = m)
    (hn : Digit32Cell.usedLength s (b.pointer cfg heap) = n)
    (hfits : m + n ≤ dst.capacity cfg) :
    ∃ t steps cycles, BkzCallResultLive cfg regions caller heap s t
      (addLive live dst) (updateMap cells dst (cells a * cells b)) words steps cycles ∧
      steps ≤ cycles ∧ cycles ≤ 14 * m * n + 21 * m + 11 * n + 18 := by
  let off := jalOff caller LEAF_MUL
  let entered := CallExecution.callState off s
  have hent : RealizesLive cfg entered heap live cells words := realizes.of_mem_eq rfl
  have henc_pc : entered.pc = pcAt LEAF_MUL :=
    CallExecution.call_pc off s caller LEAF_MUL hpc (pcAt_add_jalOff hb (by unfold LEAF_MUL; decide))
  have hav := (hent.cellValid a hap haLive).1
  have hbv := (hent.cellValid b hbp hbLive).1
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
    rw [hv, (hent.cellValid a hap haLive).2, (hent.cellValid b hbp hbLive).2]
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
  have hreal_leaf := hent.of_outside_cell acc.space dst hdp (cells a * cells b)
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

theorem call_add_sub_live {cfg : BkzConfig} {regions : Option MemoryRegions} {caller heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (subtract : Bool) (hb : caller < 2 ^ 18)
    (hcall : ((bkzImage cfg).code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller (if subtract then LEAF_SUB else LEAF_ADD)))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (a b dst : AnyCell) (hap : a.placed cfg) (hbp : b.placed cfg) (hdp : dst.placed cfg)
    (haLive : anyLive live a) (hbLive : anyLive live b)
    (hneA : dst ≠ a) (hneB : dst ≠ b)
    (ha : s.getReg .x18 = a.pointer cfg heap) (hb' : s.getReg .x19 = b.pointer cfg heap)
    (hd : s.getReg .x20 = dst.pointer cfg heap)
    (m n : Nat) (hm : Digit32Cell.usedLength s (a.pointer cfg heap) = m)
    (hn : Digit32Cell.usedLength s (b.pointer cfg heap) = n)
    (hfits : max m n + 1 ≤ dst.capacity cfg) :
    ∃ t cycles, BkzCallResultLive cfg regions caller heap s t
      (addLive live dst) (updateMap cells dst (if subtract then cells a - cells b else cells a + cells b))
      words cycles cycles ∧
      cycles ≤ 26 * max m n + 82 := by
  let tgt := if subtract then LEAF_SUB else LEAF_ADD
  have htgt : tgt = LEAF_ADD + Digit32SignedAdd.Dispatch.entryIndex subtract := by
    cases subtract <;> rfl
  let off := jalOff caller tgt
  let entered := CallExecution.callState off s
  have hent : RealizesLive cfg entered heap live cells words := realizes.of_mem_eq rfl
  have henc_pc : entered.pc = Digit32SignedAdd.pcAt LEAF_ADD (Digit32SignedAdd.Dispatch.entryIndex subtract) := by
    have htgt_lt : tgt < 2 ^ 18 := by
      change (if subtract then LEAF_SUB else LEAF_ADD) < 2 ^ 18
      unfold LEAF_ADD LEAF_SUB; cases subtract <;> decide
    have hpc_tgt := CallExecution.call_pc off s caller tgt hpc (pcAt_add_jalOff hb htgt_lt)
    rw [htgt] at hpc_tgt
    exact hpc_tgt
  have hav := (hent.cellValid a hap haLive).1
  have hbv := (hent.cellValid b hbp hbLive).1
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
        (hent.cellValid a hap haLive).2, (hent.cellValid b hbp hbLive).2] at hv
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
  have hreal_leaf := hent.of_outside_cell acc.space dst hdp _ hvalid_leaf hval_leaf hframe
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

theorem call_input_word_live {cfg : BkzConfig} {regions : Option MemoryRegions} {caller heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : caller < 2 ^ 18)
    (hcall : ((bkzImage cfg).code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller LEAF_INPUT_WORD))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (src : BkzWord) (hsp : src.placed cfg)
    (dst : AnyCell) (hdp : dst.placed cfg) (hcap2 : 2 ≤ dst.capacity cfg)
    (hsrc : s.getReg .x18 = src.address cfg heap) (hdst : s.getReg .x20 = dst.pointer cfg heap) :
    ∃ t, BkzCallResultLive cfg regions caller heap s t
      (addLive live dst) (updateMap cells dst (words src).toInt) words 16 16 := by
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

theorem int64ToSmall_live {cfg : BkzConfig} {regions : Option MemoryRegions} {cur heap smallIdx : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hc : cur + 18 < 2 ^ 18) (valReg : Reg) (hvr18 : valReg ≠ .x18) (hsi : smallIdx < 2)
    (hbase_lt : BkzWordKind.bkzScalarTmp.base cfg < 2 ^ 44)
    (hsm_lt : BkzCellKind.bkzSmall.base cfg + 16 + BkzCellKind.bkzSmall.stride cfg * smallIdx < 2 ^ 44)
    (hcode : CodeSlice (bkzImage cfg) cur (int64ToSmall cfg valReg smallIdx cur))
    (s : State) (hpc : s.pc = pcAt cur) (hbase : s.getReg .x29 = BitVec.ofNat 64 heap)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ t,
      Cps (bkzImage cfg) regions s t 33 33 ∧
      t.pc = pcAt (cur + 18) ∧
      RealizesLive cfg t heap
        (addLive live (.bkz ⟨.bkzSmall, smallIdx⟩))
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
  have htmp_p : (BkzWord.mk .bkzScalarTmp 0).placed cfg := by change 0 < 2; omega
  have h2 := store_bkzWord_live (cfg := cfg) (regions := regions) (idx := cur + 8) (by omega)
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
  have hsm_p : (AnyCell.bkz ⟨.bkzSmall, smallIdx⟩).placed cfg := by change smallIdx < 2; exact hsi
  have hsm_cap : 2 ≤ (AnyCell.bkz ⟨.bkzSmall, smallIdx⟩).capacity cfg := by show 2 ≤ 2; omega
  obtain ⟨t, h4⟩ := call_input_word_live (cfg := cfg) (regions := regions) (caller := cur + 17) (by omega)
    hD s3 h3.2.1 (h2.2.2.1.of_mem_eq h3.2.2.1) acc ⟨.bkzScalarTmp, 0⟩ htmp_p
    (.bkz ⟨.bkzSmall, smallIdx⟩) hsm_p hsm_cap h3_18 h3_20
  refine ⟨t, ((h1.1.trans h2.1).trans h3.1).trans h4.execution, h4.pc, ?_, ?_,
    (h4.registers .x29 (Or.inl rfl)).trans h3_29, (h4.registers .x30 (Or.inr rfl)).trans h3_30⟩
  · simpa [updateMap, h1_val] using h4.realizes
  · exact ((CellControl64.of_memory h1.2.2.1).trans h2.2.2.2.1).trans
      ((CellControl64.of_memory h3.2.2.1).trans h4.controls)

end HermiteSVP.Bkz.InsertHelpers
