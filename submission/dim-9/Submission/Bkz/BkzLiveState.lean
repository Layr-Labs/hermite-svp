import Submission.Bkz.BkzPrimitives

/-!
# Live-Cell Realization (`RealizesLive`) & Write-Only Leaf Wrappers

Because `CellStartup64` (`CellClear64`) initializes only base cells `[0..scratchBytes)` while
extended scratch memory `[scratchBytes..totalScratchBytes cfg)` starts at `0` in
`riscvDimensionInitial`, uninitialized `BkzCell`s do not initially satisfy `Digit32Cell.Valid`
(`usedLength = 0`).

This module refines `RealizesAll` into `RealizesLive cfg s heap live cells words`, which requires
`Digit32Cell.Valid` on all placed base `Cell`s and on all placed `BkzCell`s in `live : BkzCell → Prop`
(starting from `live = fun _ => False` right after `CellStartup64`/`CellOuter64`), and grows `live`
whenever any write-only leaf subroutine (`set_small`, `copy`, `mul`, `add_sub`, `input_word`)
populates a `BkzCell`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

namespace HermiteSVP.Bkz.LiveState

open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll WordArithmetic StraightExecution ControlLoop64 CellLayout64 CellHeap64
  CellControl64 Digit32MemorySplice SignedMemory
open HermiteSVP.Bkz.Layout HermiteSVP.Bkz.Program HermiteSVP.Bkz.Primitives

/-! ## General Helper Lemmas -/

theorem mem_at {s t : State} (h : s.mem = t.mem) {addr : Word} :
    s.getMem addr = t.getMem addr :=
  congrArg (fun m => m addr) h

theorem base_ne_bkz (c : Cell) (b : BkzCell) : AnyCell.base c ≠ .bkz b :=
  fun h => nomatch h

theorem bkz_ne_base (b : BkzCell) (c : Cell) : AnyCell.bkz b ≠ .base c :=
  fun h => nomatch h

theorem bkzCell_ne_of_kind {k1 k2 : BkzCellKind} {i1 i2 : Nat} (hk : k1 ≠ k2) :
    AnyCell.bkz ⟨k1, i1⟩ ≠ .bkz ⟨k2, i2⟩ :=
  fun h => hk (BkzCell.mk.inj (AnyCell.bkz.inj h)).1

theorem bkzWord_ne_of_kind {k1 k2 : BkzWordKind} {i1 i2 : Nat} (hk : k1 ≠ k2) :
    BkzWord.mk k1 i1 ≠ ⟨k2, i2⟩ :=
  fun h => hk (BkzWord.mk.inj h).1

theorem baseCell_ne_of_kind {k1 k2 : Kind} {i1 i2 : Nat} (hk : k1 ≠ k2) :
    AnyCell.base ⟨k1, i1⟩ ≠ .base ⟨k2, i2⟩ :=
  fun h => hk (Cell.mk.inj (AnyCell.base.inj h)).1

/-! ## Layout Constant Bounds (`< 2^33`) -/

theorem totalScratchBytes_lt (cfg : BkzConfig) (hβ : cfg.beta ≤ 128) :
    totalScratchBytes cfg + 16 < 2 ^ 33 := by
  have h1 : cfg.capW ≤ 20000 := Nat.min_le_left _ _
  have h2 : cfg.capP ≤ 26000 := Nat.min_le_left _ _
  have h3 : cfg.capC ≤ 450 := Nat.min_le_left _ _
  simp only [totalScratchBytes, BkzRegion.limit, BkzRegion.base, BkzRegion.ord, prefixBase,
    BkzRegion.ofOrd, BkzRegion.size, BkzRegion.count, BkzRegion.stride,
    BkzConfig.capRow, BkzConfig.capSmall, scratchBytes]
  have hm1 : (16 + 8 * cfg.capW) * cfg.beta ≤ (16 + 8 * 20000) * 128 :=
    Nat.mul_le_mul (by omega) hβ
  have hm2 : (16 + 8 * cfg.capP) * (cfg.beta + 1) ≤ (16 + 8 * 26000) * 129 :=
    Nat.mul_le_mul (by omega) (by omega)
  have hm3 : (16 + 8 * cfg.capC) * cfg.beta ≤ (16 + 8 * 450) * 128 :=
    Nat.mul_le_mul (by omega) hβ
  have hm4 : (16 + 8 * 8) * (cfg.beta * 128) ≤ 80 * (128 * 128) :=
    Nat.mul_le_mul le_rfl (Nat.mul_le_mul hβ le_rfl)
  omega

theorem bkzRegion_base_lt (cfg : BkzConfig) (hβ : cfg.beta ≤ 128) (r : BkzRegion) :
    r.base cfg + 16 < 2 ^ 33 := by
  have ht := totalScratchBytes_lt cfg hβ
  have he := r.extent cfg
  unfold BkzRegion.limit at he
  omega

theorem bkzCellKind_stride_lt (cfg : BkzConfig) (_hβ : cfg.beta ≤ 128) (k : BkzCellKind) :
    k.stride cfg < 2 ^ 33 := by
  have h1 : cfg.capW ≤ 20000 := Nat.min_le_left _ _
  have h2 : cfg.capP ≤ 26000 := Nat.min_le_left _ _
  have h3 : cfg.capC ≤ 450 := Nat.min_le_left _ _
  cases k <;> dsimp only [BkzCellKind.stride, BkzCellKind.toRegion, BkzRegion.stride,
    BkzConfig.capRow, BkzConfig.capSmall] <;> omega

theorem bkzCell_const_lt (cfg : BkzConfig) (hβ : cfg.beta ≤ 128) (c : BkzCell) (hp : c.placed cfg) :
    c.kind.base cfg + 16 + c.kind.stride cfg * c.index < 2 ^ 33 := by
  have ht := totalScratchBytes_lt cfg hβ
  have hb := c.bounds cfg hp
  have hpos : 16 ≤ c.kind.stride cfg := by
    cases c.kind <;> dsimp only [BkzCellKind.stride, BkzCellKind.toRegion, BkzRegion.stride,
      BkzConfig.capRow, BkzConfig.capSmall] <;> omega
  unfold BkzCell.finish BkzCell.offset at hb
  omega

theorem bkzWord_const_lt (cfg : BkzConfig) (hβ : cfg.beta ≤ 128) (w : BkzWord) (hp : w.placed cfg) :
    w.kind.base cfg + 8 * w.index < 2 ^ 33 := by
  have ht := totalScratchBytes_lt cfg hβ
  have hb := w.bounds cfg hp
  unfold BkzWord.offset at hb
  omega

/-! ## Pure ALU Single-Step Helper -/

def isPureAlu : Instr → Bool
  | .ADDI .. | .ADD .. | .SUB .. | .SLLI .. | .SRLI .. | .SRAI ..
  | .XORI .. | .ORI .. | .ANDI .. | .XOR .. | .OR .. | .AND ..
  | .SLTU .. | .SLT .. | .MUL .. | .DIVU .. | .REMU .. => true
  | _ => false

theorem alu_step_at {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (op : Instr) (hpure : isPureAlu op = true)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base op))
    (s : State) (hpc : s.pc = pcAt idx) :
    let t := execInstrBr s op
    Cps whole regions s t 1 (instructionCycles (.base op)) ∧
    t.pc = pcAt (idx + 1) ∧
    t.mem = s.mem := by
  have hall : instructionMemoryAllowed regions whole s (.base op) = true := by
    cases op <;> simp [isPureAlu] at hpure <;> cases regions <;> rfl
  have hord : ordinaryStep s (.base op) = some (execInstrBr s op) := by
    cases op <;> simp [isPureAlu] at hpure <;> rfl
  have hcps := step_at hb op hcode s hpc hall hord
  have hpc_next : (execInstrBr s op).pc = pcAt (idx + 1) := by
    have hadv : (execInstrBr s op).pc = s.pc + 4 := by
      cases op <;> simp [isPureAlu] at hpure <;> rfl
    rw [hadv, hpc]; exact pc_add idx 1
  have hmem : (execInstrBr s op).mem = s.mem := by
    cases op <;> simp [isPureAlu] at hpure <;> simp only [execInstrBr, setPC_mem, setReg_mem]
  exact ⟨hcps, hpc_next, hmem⟩

/-! ## `RealizesLive`: Base Cells + Live `BkzCell` Subset + All `BkzWord`s -/

/-- Base cells are always live; a `BkzCell` is live iff it satisfies `live`. -/
def IsLive (live : BkzCell → Prop) : AnyCell → Prop
  | .base _ => True
  | .bkz c  => live c

/-- Extend `live` with `ac` when `ac` is a `BkzCell` (no-op for base cells). -/
def addLive (live : BkzCell → Prop) (ac : AnyCell) : BkzCell → Prop :=
  match ac with
  | .base _ => live
  | .bkz c  => fun x => live x ∨ x = c

theorem isLive_base (live : BkzCell → Prop) (c : Cell) : IsLive live (.base c) := trivial

theorem isLive_addLive_self (live : BkzCell → Prop) (ac : AnyCell) :
    IsLive (addLive live ac) ac := by
  cases ac with
  | base _ => trivial
  | bkz c  => exact Or.inr rfl

theorem isLive_addLive_of_live {live : BkzCell → Prop} {ac target : AnyCell}
    (h : IsLive live ac) : IsLive (addLive live target) ac := by
  cases target with
  | base _ => exact h
  | bkz _ =>
    cases ac with
    | base _ => trivial
    | bkz _  => exact Or.inl h

theorem cell_frame_preserves_live {cfg : BkzConfig} {s t : State} {heap : Nat} {ac : AnyCell}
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

structure RealizesLive (cfg : BkzConfig) (s : State) (heap : Nat)
    (live : BkzCell → Prop) (cells : AnyCell → Int) (words : BkzWord → Word) : Prop where
  cellValid : ∀ ac, ac.placed cfg → IsLive live ac →
    Digit32Cell.Valid s (ac.pointer cfg heap) (ac.capacity cfg) ∧
    Digit32Cell.value s (ac.pointer cfg heap) = cells ac
  wordVal : ∀ w, w.placed cfg → s.getMem (w.address cfg heap) = words w

theorem RealizesLive.toBase {cfg : BkzConfig} {s : State} {heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (r : RealizesLive cfg s heap live cells words) :
    CellHeap64.Realizes s heap (fun c => cells (.base c)) :=
  fun c hc => r.cellValid (.base c) hc trivial

theorem RealizesLive.of_base (cfg : BkzConfig) {s : State} {heap : Nat} {baseVals : Heap}
    (hb : CellHeap64.Realizes s heap baseVals) :
    RealizesLive cfg s heap (fun _ => False)
      (fun | .base c => baseVals c | .bkz _ => 0)
      (fun w => s.getMem (w.address cfg heap)) := by
  refine ⟨fun ac hp hlive => ?_, fun _ _ => rfl⟩
  cases ac with
  | base c => exact hb c hp
  | bkz _  => exact False.elim hlive

theorem RealizesLive.mono {cfg : BkzConfig} {s : State} {heap : Nat}
    {live₁ live₂ : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hsub : ∀ c, live₁ c → live₂ c)
    (r : RealizesLive cfg s heap live₂ cells words) :
    RealizesLive cfg s heap live₁ cells words := by
  refine ⟨fun ac hp h1 => r.cellValid ac hp ?_, r.wordVal⟩
  cases ac with
  | base _ => trivial
  | bkz c  => exact hsub c h1

theorem RealizesLive.congr {cfg : BkzConfig} {s : State} {heap : Nat}
    {live : BkzCell → Prop} {cells₁ cells₂ : AnyCell → Int} {words₁ words₂ : BkzWord → Word}
    (r : RealizesLive cfg s heap live cells₁ words₁)
    (hc : ∀ ac, ac.placed cfg → IsLive live ac → cells₁ ac = cells₂ ac)
    (hw : ∀ w, w.placed cfg → words₁ w = words₂ w) :
    RealizesLive cfg s heap live cells₂ words₂ :=
  ⟨fun ac hp hl => ⟨(r.cellValid ac hp hl).1, (r.cellValid ac hp hl).2.trans (hc ac hp hl)⟩,
   fun w hwp => (r.wordVal w hwp).trans (hw w hwp)⟩

theorem RealizesLive.of_mem_eq {cfg : BkzConfig} {s t : State} {heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (r : RealizesLive cfg s heap live cells words) (hmem : t.mem = s.mem) :
    RealizesLive cfg t heap live cells words := by
  refine ⟨fun ac hp hl => ?_, fun w hw => (congrFun hmem _).trans (r.wordVal w hw)⟩
  have h := r.cellValid ac hp hl
  exact ⟨(cell_frame_preserves_live h.1 (fun i _ => congrFun hmem _)).1,
         (cell_frame_preserves_live h.1 (fun i _ => congrFun hmem _)).2.trans h.2⟩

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
  refine ⟨fun ac hp hl => ?_, fun w hw => ?_⟩
  · by_cases hEq : ac = target
    · subst hEq; simp only [updateMap, ↓reduceIte]; exact ⟨hvalid, hval⟩
    · have hlOld : IsLive live ac := by
        cases ac with
        | base _ => trivial
        | bkz c =>
          cases target with
          | base _ => exact hl
          | bkz tc =>
            rcases hl with h1 | rfl
            · exact h1
            · exact absurd rfl hEq
      have hprior := r.cellValid ac hp hlOld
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
  refine ⟨fun ac hp hl => ?_, fun w hw => ?_⟩
  · have hprior := r.cellValid ac hp hl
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
  refine ⟨fun ac hp hl => ?_, fun w hw => (hframe _ (bkzWord_ne_slot cfg heap w slot hw hslot space)).trans (r.wordVal w hw)⟩
  have hprior := r.cellValid ac hp hl
  have hpres := cell_frame_preserves_live hprior.1
    (fun i hi => hframe _ (ac.word_ne_slot cfg heap slot hp hslot space i hi))
  exact ⟨hpres.1, hpres.2.trans hprior.2⟩

theorem RealizesLive.usedLength_le {cfg : BkzConfig} {s : State} {heap L : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (r : RealizesLive cfg s heap live cells words) {ac : AnyCell}
    (hp : ac.placed cfg) (hl : IsLive live ac) (hL : 0 < L)
    (hlt : (cells ac).natAbs < 2 ^ (32 * L)) :
    Digit32Cell.usedLength s (ac.pointer cfg heap) ≤ L := by
  have hv := r.cellValid ac hp hl
  exact usedLength_le_of_natAbs_lt hv.1 hL (by rw [hv.2]; exact hlt)

/-! ## Live Sign Tests (`isNegativeX20_live`, `isPositiveX20_live`) -/

theorem isNegativeX20_live {cfg : BkzConfig} {regions : Option MemoryRegions} {start heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : start + 7 < 2 ^ 40)
    (hcode : CodeSlice (bkzImage cfg) start isNegativeX20)
    (s : State) (hpc : s.pc = pcAt start)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (ac : AnyCell) (hp : ac.placed cfg) (hl : IsLive live ac)
    (hptr : s.getReg .x20 = ac.pointer cfg heap) :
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
  have hcps : Cps (bkzImage cfg) regions s (CellNegative64.state s) 7 7 :=
    fun fuel => block_at CellNegative64.block hadv (bkzImage cfg) start hb hcode s hpc fuel regions hsafe
  have hpc_t : (CellNegative64.state s).pc = pcAt (start + 7) := by
    rw [CellNegative64.state_pc, hpc]; exact pc_add start 7
  have hval : (CellNegative64.state s).getReg .x2 = (if cells ac < 0 then 1 else 0) := by
    have hv := CellNegative64.state_value s (ac.capacity cfg) (by rw [hptr]; exact (realizes.cellValid ac hp hl).1)
    rw [hptr, (realizes.cellValid ac hp hl).2] at hv
    exact hv
  exact ⟨hcps, hpc_t, rfl, hval, CellNegative64.state_register s⟩

theorem isPositiveX20_live {cfg : BkzConfig} {regions : Option MemoryRegions} {start heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : start + 8 < 2 ^ 40)
    (hcode : CodeSlice (bkzImage cfg) start isPositiveX20)
    (s : State) (hpc : s.pc = pcAt start)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (ac : AnyCell) (hp : ac.placed cfg) (hl : IsLive live ac)
    (hptr : s.getReg .x20 = ac.pointer cfg heap) :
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
    have hvalid := (realizes.cellValid ac hp hl).1
    have hcv := (realizes.cellValid ac hp hl).2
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

/-! ## Live Slot & Word Helpers -/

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

private theorem signExtend12_ofNat_lt2048_live (v : Nat) (hv : v < 2048) :
    signExtend12 (BitVec.ofNat 12 v) = BitVec.ofNat 64 v := by
  unfold signExtend12
  have hmsb : (BitVec.ofNat 12 v).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem load_persist_live {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap k : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : idx < 2 ^ 40) (rd : Reg) (hrd : rd ≠ .x0) (hk : k < 4)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction =
      some (.base (.LD rd .x18 (BitVec.ofNat 12 (8 * k)))))
    (s : State) (hpc : s.pc = pcAt idx)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (hptr : s.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap) :
    let t := execInstrBr s (.LD rd .x18 (BitVec.ofNat 12 (8 * k)))
    Cps (bkzImage cfg) regions s t 1 1 ∧
    t.pc = pcAt (idx + 1) ∧
    t.mem = s.mem ∧
    t.getReg rd = words ⟨.persist, k⟩ ∧
    (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have hwp : (BkzWord.mk .persist k).placed cfg := by show k < 4; exact hk
  have haddr : s.getReg .x18 + signExtend12 (BitVec.ofNat 12 (8 * k)) = (BkzWord.mk .persist k).address cfg heap := by
    rw [hptr, signExtend12_ofNat_lt2048_live (8 * k) (by omega)]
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

theorem store_persist_live {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap k : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : idx < 2 ^ 40) (rs : Reg) (hk : k < 4)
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
  have hwp : (BkzWord.mk .persist k).placed cfg := by show k < 4; exact hk
  have haddr : s.getReg .x18 + signExtend12 (BitVec.ofNat 12 (8 * k)) = (BkzWord.mk .persist k).address cfg heap := by
    rw [hptr, signExtend12_ofNat_lt2048_live (8 * k) (by omega)]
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

/-! ## All 7 Write-Only Live Leaf Wrappers -/

structure LiveCallResult (cfg : BkzConfig) (regions : Option MemoryRegions) (caller heap : Nat)
    (s t : State) (live : BkzCell → Prop) (cells : AnyCell → Int) (words : BkzWord → Word)
    (steps cycles : Nat) : Prop where
  execution : Cps (bkzImage cfg) regions s t steps cycles
  pc : t.pc = pcAt (caller + 1)
  realizes : RealizesLive cfg t heap live cells words
  controls : ControlFrame s t heap
  registers : ∀ r, r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r

/-- 1. `LEAF_SET_SMALL` (`3025`) on any `target : AnyCell` (does NOT require `target` to be live!). -/
theorem call_set_small_live {cfg : BkzConfig} {regions : Option MemoryRegions} {caller heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : caller < 2 ^ 18)
    (hcall : ((bkzImage cfg).code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller LEAF_SET_SMALL))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (target : AnyCell) (htp : target.placed cfg)
    (hptr : s.getReg .x20 = target.pointer cfg heap)
    (hdig : Digit32.Digit (s.getReg .x10)) :
    ∃ t, LiveCallResult cfg regions caller heap s t
      (addLive live target) (updateMap cells target (s.getReg .x10).toNat) words 6 6 ∧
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
  have hreal_leaf := (realizes.of_mem_eq rfl).of_outside_cell acc.space target htp
    (((s.getReg .x10).toNat : Int))
    (by have hv := CellSetSmall64.state_valid entered (target.capacity cfg) (target.capacity_pos cfg) hdig
        rwa [show entered.getReg .x20 = target.pointer cfg heap from hptr] at hv)
    (by have hv := CellSetSmall64.state_value entered
        rw [show entered.getReg .x20 = target.pointer cfg heap from hptr] at hv
        exact hv)
    hframe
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
  · exact (CallExecution.call_preserved_register off s leaf .x20 (by decide)
      (CellSetSmall64.state_register entered .x20 (by decide))).trans hptr

/-- 2. `LEAF_COPY` (`3052`): requires `src` live, does NOT require `dst` live! -/
theorem call_copy_live {cfg : BkzConfig} {regions : Option MemoryRegions} {caller heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : caller < 2 ^ 18)
    (hcall : ((bkzImage cfg).code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller LEAF_COPY))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (src dst : AnyCell) (hsp : src.placed cfg) (hsl : IsLive live src)
    (hdp : dst.placed cfg) (hne : dst ≠ src)
    (hsrc : s.getReg .x18 = src.pointer cfg heap) (hdst : s.getReg .x20 = dst.pointer cfg heap)
    (count : Nat) (hlen : Digit32Cell.usedLength s (src.pointer cfg heap) = count)
    (hfits : count ≤ dst.capacity cfg) :
    ∃ t, LiveCallResult cfg regions caller heap s t
      (addLive live dst) (updateMap cells dst (cells src)) words (6 * count + 8) (6 * count + 8) ∧
      t.getReg .x20 = dst.pointer cfg heap := by
  let off := jalOff caller LEAF_COPY
  let entered := CallExecution.callState off s
  have hent : RealizesLive cfg entered heap live cells words := realizes.of_mem_eq rfl
  have henc_pc : entered.pc = Digit32SignedAdd.pcAt LEAF_COPY 0 := by
    simpa only [Digit32SignedAdd.pcAt, Nat.add_zero] using
      CallExecution.call_pc off s caller LEAF_COPY hpc (pcAt_add_jalOff hb (by unfold LEAF_COPY; decide))
  have hsv := (hent.cellValid src hsp hsl).1
  have hpos : 0 < count := by rw [← hlen]; exact hsv.positive
  have hsfits : count ≤ src.capacity cfg := by rw [← hlen]; exact hsv.fits
  have hcbound : count < 2 ^ 64 := by have := src.capacity_le_26584 cfg; omega
  have hhead : Digit32CellCopy.HeaderAccess (bkzImage cfg) regions (src.pointer cfg heap) (dst.pointer cfg heap) := by
    intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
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
    exact hv.trans (hent.cellValid src hsp hsl).2
  have hreal_leaf := hent.of_outside_cell acc.space dst hdp (cells src) hvalid_leaf hval_leaf hframe
  refine ⟨CallExecution.returnState leaf, ⟨?_, ?_, hreal_leaf.of_mem_eq rfl, ?_, ?_⟩, ?_⟩
  · rw [show 6 * count + 8 = 6 * count + 6 + 2 by omega]
    exact CallExecution.call_at (bkzImage cfg) caller (LEAF_COPY + 12) (by omega)
      (by unfold LEAF_COPY; decide) off hcall (leaf_copy_return cfg) s leaf hpc
      (6 * count + 6) (6 * count + 6) regions hrun.1 hrun.2
  · exact CallExecution.call_return_pc off s leaf caller hpc (Digit32CellCopy.run_register count entered .x1 (by decide))
  · exact CellControl64.call_frame off (controlFrame_of_outside_cell acc.space dst hdp hframe)
  · intro r hr
    have hne1 : r ≠ .x1 := by rcases hr with rfl | rfl <;> decide
    exact CallExecution.call_preserved_register off s leaf r hne1
      (Digit32CellCopy.run_register count entered r (by rcases hr with rfl | rfl <;> decide))
  · exact (CallExecution.call_preserved_register off s leaf .x20 (by decide)
      (Digit32CellCopy.run_pointer count entered)).trans hdst

/-- 3. `LEAF_MUL` (`3065`): requires `a, b` live, does NOT require `dst` live! -/
theorem call_mul_live {cfg : BkzConfig} {regions : Option MemoryRegions} {caller heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : caller < 2 ^ 18)
    (hcall : ((bkzImage cfg).code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller LEAF_MUL))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (a b dst : AnyCell) (hap : a.placed cfg) (hal : IsLive live a)
    (hbp : b.placed cfg) (hbl : IsLive live b) (hdp : dst.placed cfg)
    (hneA : dst ≠ a) (hneB : dst ≠ b)
    (ha : s.getReg .x18 = a.pointer cfg heap) (hb' : s.getReg .x19 = b.pointer cfg heap)
    (hd : s.getReg .x20 = dst.pointer cfg heap)
    (m n : Nat) (hm : Digit32Cell.usedLength s (a.pointer cfg heap) = m)
    (hn : Digit32Cell.usedLength s (b.pointer cfg heap) = n)
    (hfits : m + n ≤ dst.capacity cfg) :
    ∃ t steps cycles, LiveCallResult cfg regions caller heap s t
      (addLive live dst) (updateMap cells dst (cells a * cells b)) words steps cycles ∧
      steps ≤ cycles ∧ cycles ≤ 14 * m * n + 21 * m + 11 * n + 18 := by
  let off := jalOff caller LEAF_MUL
  let entered := CallExecution.callState off s
  have hent : RealizesLive cfg entered heap live cells words := realizes.of_mem_eq rfl
  have henc_pc : entered.pc = pcAt LEAF_MUL :=
    CallExecution.call_pc off s caller LEAF_MUL hpc (pcAt_add_jalOff hb (by unfold LEAF_MUL; decide))
  have hav := (hent.cellValid a hap hal).1
  have hbv := (hent.cellValid b hbp hbl).1
  have hmp : 0 < m := by rw [← hm]; exact hav.positive
  have hnp : 0 < n := by rw [← hn]; exact hbv.positive
  have haf : m ≤ a.capacity cfg := by rw [← hm]; exact hav.fits
  have hbf : n ≤ b.capacity cfg := by rw [← hn]; exact hbv.fits
  have hmn : m + n < 2 ^ 64 := by have := dst.capacity_le_26584 cfg; omega
  have ham : entered.getMem (entered.getReg .x18 - 16) = BitVec.ofNat 64 m := by
    rw [show entered.getReg .x18 = a.pointer cfg heap from ha]; exact CellArithmetic64.header_of_length entered _ m hm
  have hbn : entered.getMem (entered.getReg .x19 - 16) = BitVec.ofNat 64 n := by
    rw [show entered.getReg .x19 = b.pointer cfg heap from hb']; exact CellArithmetic64.header_of_length entered _ n hn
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
    rw [hv, (hent.cellValid a hap hal).2, (hent.cellValid b hbp hbl).2]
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
  have hreal_leaf := hent.of_outside_cell acc.space dst hdp (cells a * cells b) hvalid_leaf hval_leaf hframe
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

/-- 4. `LEAF_ADD` (`3119`) / `LEAF_SUB` (`3121`): requires `a, b` live, does NOT require `dst` live! -/
theorem call_add_sub_live {cfg : BkzConfig} {regions : Option MemoryRegions} {caller heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (subtract : Bool) (hb : caller < 2 ^ 18)
    (hcall : ((bkzImage cfg).code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller (if subtract then LEAF_SUB else LEAF_ADD)))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (a b dst : AnyCell) (hap : a.placed cfg) (hal : IsLive live a)
    (hbp : b.placed cfg) (hbl : IsLive live b) (hdp : dst.placed cfg)
    (hneA : dst ≠ a) (hneB : dst ≠ b)
    (ha : s.getReg .x18 = a.pointer cfg heap) (hb' : s.getReg .x19 = b.pointer cfg heap)
    (hd : s.getReg .x20 = dst.pointer cfg heap)
    (m n : Nat) (hm : Digit32Cell.usedLength s (a.pointer cfg heap) = m)
    (hn : Digit32Cell.usedLength s (b.pointer cfg heap) = n)
    (hfits : max m n + 1 ≤ dst.capacity cfg) :
    ∃ t cycles, LiveCallResult cfg regions caller heap s t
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
    rw [htgt] at hpc_tgt; exact hpc_tgt
  have hav := (hent.cellValid a hap hal).1
  have hbv := (hent.cellValid b hbp hbl).1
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
    · have := dst.capacity_le_26584 cfg; omega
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
        (hent.cellValid a hap hal).2, (hent.cellValid b hbp hbl).2] at hv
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

/-- 5. `LEAF_FLOOR` (`3241`) on base `Cell`s: preserves `live` and all live `BkzCell`s & `BkzWord`s! -/
theorem call_floor_base_live {cfg : BkzConfig} {regions : Option MemoryRegions} {caller heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : caller < 2 ^ 18)
    (hcall : ((bkzImage cfg).code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller LEAF_FLOOR))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (a b dst : Cell) (hap : a.placed) (hbp : b.placed) (hdp : dst.placed)
    (hneA : dst ≠ a) (hneB : dst ≠ b)
    (ha : s.getReg .x18 = a.pointer heap) (hb' : s.getReg .x19 = b.pointer heap)
    (hd : s.getReg .x20 = dst.pointer heap) (hwk : s.getReg .x17 = BitVec.ofNat 64 (heap + 512))
    (n m : Nat) (hn : Digit32Cell.usedLength s (a.pointer heap) = n)
    (hm : Digit32Cell.usedLength s (b.pointer heap) = m)
    (hfits : n ≤ dst.kind.capacity) (hpos : 0 < cells (.base b)) :
    ∃ t steps cycles, LiveCallResult cfg regions caller heap s t live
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
  have hreal_ret : RealizesLive cfg (CallExecution.returnState leaf) heap live
      (updateMap cells (.base dst) ((cells (.base a)).fdiv (cells (.base b)))) words := by
    refine ⟨fun ac hp hl => ?_, fun w hw => ?_⟩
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
        have hprior := realizes.cellValid (.bkz c) hp hl
        have hpres := cell_frame_preserves_live (t := CallExecution.returnState leaf) hprior.1 (fun i hi => by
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

/-- 6. `LEAF_INPUT_WORD` (`3493`): does NOT require `dst` live! -/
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
    ∃ t, LiveCallResult cfg regions caller heap s t
      (addLive live dst) (updateMap cells dst (words src).toInt) words 16 16 := by
  let off := jalOff caller LEAF_INPUT_WORD
  let entered := CallExecution.callState off s
  have henc_pc : entered.pc = pcAt LEAF_INPUT_WORD :=
    CallExecution.call_pc off s caller LEAF_INPUT_WORD hpc (pcAt_add_jalOff hb (by unfold LEAF_INPUT_WORD; decide))
  have hinAcc : Digit32InputWord.Access (bkzImage cfg) regions entered := by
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
  have hcallable := Digit32InputWord.callable (bkzImage cfg) LEAF_INPUT_WORD
    (by unfold LEAF_INPUT_WORD; decide) (leaf_input_placed cfg) entered henc_pc regions
    hinAcc (dst.capacity cfg) hcap2
  let leaf := Digit32InputWord.state entered
  have hframe : ∀ addr,
      (∀ i < dst.capacity cfg, addr ≠ atOffset (dst.pointer cfg heap) i) →
      addr ≠ dst.pointer cfg heap - 16 → addr ≠ dst.pointer cfg heap - 8 →
      leaf.getMem addr = entered.getMem addr := by
    intro addr hout hl hs
    have h0 := hout 0 (by omega)
    have h1 := hout 1 (by omega)
    simp only [atOffset, Nat.mul_zero, Nat.mul_one, BitVec.add_zero] at h0 h1
    exact Digit32InputWord.state_frame entered addr
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact h0)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact h1)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact hs)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact hl)
  have hval : Digit32Cell.value leaf (dst.pointer cfg heap) = (words src).toInt := by
    have hv := hcallable.2.1
    rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst] at hv
    unfold Digit32InputWord.word at hv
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

/-- 7. `LEAF_OUTPUT_WORD` (`3040`): requires `src` live, preserves `live`. -/
theorem call_output_word_live {cfg : BkzConfig} {regions : Option MemoryRegions} {caller heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : caller < 2 ^ 18)
    (hcall : ((bkzImage cfg).code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller LEAF_OUTPUT_WORD))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (src : AnyCell) (hsp : src.placed cfg) (hsl : IsLive live src)
    (dst : BkzWord) (hdp : dst.placed cfg)
    (hsrc : s.getReg .x18 = src.pointer cfg heap) (hdst : s.getReg .x20 = dst.address cfg heap)
    (hsmall : Digit32Cell.usedLength s (src.pointer cfg heap) ≤ 2) :
    ∃ t cycles, LiveCallResult cfg regions caller heap s t live
      cells (updateMap words dst (BitVec.ofInt 64 (cells src))) cycles cycles ∧
      cycles ≤ 13 := by
  let off := jalOff caller LEAF_OUTPUT_WORD
  let entered := CallExecution.callState off s
  have hent : RealizesLive cfg entered heap live cells words := realizes.of_mem_eq rfl
  have henc_pc : entered.pc = Digit32SignedAdd.pcAt LEAF_OUTPUT_WORD 0 := by
    simpa only [Digit32SignedAdd.pcAt, Nat.add_zero] using
      CallExecution.call_pc off s caller LEAF_OUTPUT_WORD hpc (pcAt_add_jalOff hb (by unfold LEAF_OUTPUT_WORD; decide))
  have hsv := (hent.cellValid src hsp hsl).1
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
        (hent.cellValid src hsp hsl).2] at hv
    exact hv
  have hreal_leaf := hent.of_outside_word acc.space dst hdp _ hval hframe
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

/-! ## Live Composite Macros (`int64ToSmall_live`, `cellX18ToInt64_live`) -/

theorem int64ToSmall_live {cfg : BkzConfig} {regions : Option MemoryRegions} {cur heap smallIdx : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hc : cur + 14 < 2 ^ 18) (valReg : Reg) (hvr18 : valReg ≠ .x18) (hsi : smallIdx < 2)
    (hbase_lt : BkzWordKind.bkzScalarTmp.base cfg < 2 ^ 33)
    (hsm_lt : BkzCellKind.bkzSmall.base cfg + 16 + BkzCellKind.bkzSmall.stride cfg * smallIdx < 2 ^ 33)
    (hcode : CodeSlice (bkzImage cfg) cur (int64ToSmall cfg valReg smallIdx cur))
    (s : State) (hpc : s.pc = pcAt cur) (hbase : s.getReg .x29 = BitVec.ofNat 64 heap)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ t,
      Cps (bkzImage cfg) regions s t 29 29 ∧
      t.pc = pcAt (cur + 14) ∧
      RealizesLive cfg t heap
        (addLive live (.bkz ⟨.bkzSmall, smallIdx⟩))
        (updateMap cells (.bkz ⟨.bkzSmall, smallIdx⟩) (s.getReg valReg).toInt)
        (updateMap words ⟨.bkzScalarTmp, 0⟩ (s.getReg valReg)) ∧
      ControlFrame s t heap ∧
      t.getReg .x29 = s.getReg .x29 ∧
      t.getReg .x30 = s.getReg .x30 := by
  unfold int64ToSmall at hcode
  have hA := hcode.left.left.left
  have hB : ((bkzImage cfg).code[cur + 6]?).bind decodeInstruction = some (.base (.SD .x18 valReg 0)) :=
    (hcode.left.left.right.of_eq (by rw [len_loadWordAddrConst])).head
  have hC : CodeSlice (bkzImage cfg) (cur + 7)
      (loadCellPtrConst .x20 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) smallIdx) :=
    hcode.left.right.of_eq (by simp only [List.length_append, List.length_cons, List.length_nil, len_loadWordAddrConst])
  have hD : ((bkzImage cfg).code[cur + 13]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff (cur + 13) LEAF_INPUT_WORD))) :=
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
  have h2 := store_bkzWord_live (cfg := cfg) (regions := regions) (idx := cur + 6) (by omega)
    .x18 valReg hB s1 h1.2.1 (realizes.of_mem_eq h1.2.2.1) acc ⟨.bkzScalarTmp, 0⟩ htmp_p h1_ptr
  let s2 := execInstrBr s1 (.SD .x18 valReg 0)
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (h2.2.2.2.2 .x29).trans h1_29
  have h2_18 : s2.getReg .x18 = (BkzWord.mk .bkzScalarTmp 0).address cfg heap := (h2.2.2.2.2 .x18).trans h1_ptr
  have h2_30 : s2.getReg .x30 = s.getReg .x30 := (h2.2.2.2.2 .x30).trans h1_30
  have h3 := loadCellPtrConst_at (whole := bkzImage cfg) (regions := regions) (start := cur + 7) (by omega)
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
  obtain ⟨t, h4⟩ := call_input_word_live (cfg := cfg) (regions := regions) (caller := cur + 13) (by omega)
    hD s3 h3.2.1 (h2.2.2.1.of_mem_eq h3.2.2.1) acc ⟨.bkzScalarTmp, 0⟩ htmp_p
    (.bkz ⟨.bkzSmall, smallIdx⟩) hsm_p hsm_cap h3_18 h3_20
  refine ⟨t, ((h1.1.trans h2.1).trans h3.1).trans h4.execution, h4.pc, ?_, ?_,
    (h4.registers .x29 (Or.inl rfl)).trans h3_29, (h4.registers .x30 (Or.inr rfl)).trans h3_30⟩
  · simpa [updateMap, h1_val] using h4.realizes
  · exact ((CellControl64.of_memory h1.2.2.1).trans h2.2.2.2.1).trans
      ((CellControl64.of_memory h3.2.2.1).trans h4.controls)

theorem cellX18ToInt64_live {cfg : BkzConfig} {regions : Option MemoryRegions} {cur heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hc : cur + 14 < 2 ^ 18) (rd : Reg) (hrd0 : rd ≠ .x0) (hrd29 : rd ≠ .x29) (hrd30 : rd ≠ .x30)
    (hbase_lt : BkzWordKind.bkzScalarTmp.base cfg < 2 ^ 33)
    (hcode : CodeSlice (bkzImage cfg) cur (cellX18ToInt64 cfg rd cur))
    (s : State) (hpc : s.pc = pcAt cur) (hbase : s.getReg .x29 = BitVec.ofNat 64 heap)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (src : AnyCell) (hsp : src.placed cfg) (hsl : IsLive live src)
    (hsrc : s.getReg .x18 = src.pointer cfg heap)
    (hsmall : Digit32Cell.usedLength s (src.pointer cfg heap) ≤ 2) :
    ∃ t cyc,
      Cps (bkzImage cfg) regions s t cyc cyc ∧
      cyc ≤ 26 ∧
      t.pc = pcAt (cur + 14) ∧
      RealizesLive cfg t heap live cells (updateMap words ⟨.bkzScalarTmp, 0⟩ (BitVec.ofInt 64 (cells src))) ∧
      ControlFrame s t heap ∧
      t.getReg rd = BitVec.ofInt 64 (cells src) ∧
      t.getReg .x29 = s.getReg .x29 ∧
      t.getReg .x30 = s.getReg .x30 := by
  unfold cellX18ToInt64 at hcode
  have hA := hcode.left.left.left
  have hB : ((bkzImage cfg).code[cur + 6]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff (cur + 6) LEAF_OUTPUT_WORD))) :=
    (hcode.left.left.right.of_eq (by rw [len_loadWordAddrConst])).head
  have hC : CodeSlice (bkzImage cfg) (cur + 7)
      (loadWordAddrConst .x20 (BkzWordKind.bkzScalarTmp.base cfg) 0) :=
    hcode.left.right.of_eq (by simp only [List.length_append, List.length_cons, List.length_nil, len_loadWordAddrConst])
  have hD : ((bkzImage cfg).code[cur + 13]?).bind decodeInstruction =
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
  have htmp_p : (BkzWord.mk .bkzScalarTmp 0).placed cfg := by change 0 < 2; omega
  obtain ⟨s2, c2, h2, hc2⟩ := call_output_word_live (cfg := cfg) (regions := regions) (caller := cur + 6) (by omega)
    hB s1 h1.2.1 (realizes.of_mem_eq h1.2.2.1) acc src hsp hsl ⟨.bkzScalarTmp, 0⟩ htmp_p h1_18 h1_20 h1_sm
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (h2.registers .x29 (Or.inl rfl)).trans h1_29
  have h2_30 : s2.getReg .x30 = s.getReg .x30 := (h2.registers .x30 (Or.inr rfl)).trans h1_30
  have h3 := loadWordAddrConst_at (whole := bkzImage cfg) (regions := regions) (start := cur + 7) (by omega)
    .x20 (by decide) (by decide) (BkzWordKind.bkzScalarTmp.base cfg) 0 (by omega) hC s2 h2.pc h2_29
  let s3 := runBlock (loadWordAddrConst .x20 (BkzWordKind.bkzScalarTmp.base cfg) 0) s2
  have h3_20 : s3.getReg .x20 = (BkzWord.mk .bkzScalarTmp 0).address cfg heap := h3.2.2.2.1
  have h3_29 : s3.getReg .x29 = s.getReg .x29 := (h3.2.2.2.2 .x29 (by decide)).trans (h2_29.trans hbase.symm)
  have h3_30 : s3.getReg .x30 = s.getReg .x30 := (h3.2.2.2.2 .x30 (by decide)).trans h2_30
  have h4 := load_bkzWord_live (cfg := cfg) (regions := regions) (idx := cur + 13) (by omega)
    rd .x20 hrd0 hD s3 h3.2.1 (h2.realizes.of_mem_eq h3.2.2.1) acc ⟨.bkzScalarTmp, 0⟩ htmp_p h3_20
  refine ⟨execInstrBr s3 (.LD rd .x20 0), 6 + c2 + 6 + 1,
    ((h1.1.trans h2.execution).trans h3.1).trans h4.1, by omega, h4.2.1,
    (h2.realizes.of_mem_eq h3.2.2.1).of_mem_eq h4.2.2.1,
    ((CellControl64.of_memory h1.2.2.1).trans h2.controls).trans
      ((CellControl64.of_memory h3.2.2.1).trans (CellControl64.of_memory h4.2.2.1)),
    by simpa [updateMap] using h4.2.2.2.1,
    (h4.2.2.2.2 .x29 hrd29.symm).trans h3_29,
    (h4.2.2.2.2 .x30 hrd30.symm).trans h3_30⟩

end HermiteSVP.Bkz.LiveState

#print axioms HermiteSVP.Bkz.LiveState.call_set_small_live
#print axioms HermiteSVP.Bkz.LiveState.call_copy_live
#print axioms HermiteSVP.Bkz.LiveState.call_mul_live
#print axioms HermiteSVP.Bkz.LiveState.call_add_sub_live
#print axioms HermiteSVP.Bkz.LiveState.call_floor_base_live
#print axioms HermiteSVP.Bkz.LiveState.call_input_word_live
#print axioms HermiteSVP.Bkz.LiveState.call_output_word_live
#print axioms HermiteSVP.Bkz.LiveState.int64ToSmall_live
#print axioms HermiteSVP.Bkz.LiveState.cellX18ToInt64_live
