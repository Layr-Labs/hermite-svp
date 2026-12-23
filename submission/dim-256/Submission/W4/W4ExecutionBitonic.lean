import Submission.W4.W4ExecutionBabai
import Submission.W4.W4RandMath

/-!
# Wave-4 Table Fill, In-Place Bitonic Sort & Adjacent Scan Execution (`Submission/W4/W4ExecutionBitonic.lean`)

Verified RV64IM execution of:
1. `blkW4_TABLE_FILL` (`blkW4_table_fill_at`): `IDX_W4_TABLE_FILL → IDX_W4_BITONIC`,
   exact `RandCps` over `(drawSeed6 w4.eBits).replicate (2 ^ w4.mLog2)` storing `(key5, seed)`
   entries into `w4Table[0 .. 2^mLog2 - 1]`.
2. `blkW4_BITONIC` + `ADJ_SCAN` (`blkW4_bitonic_adj_at`): `IDX_W4_BITONIC → IDX_W4_QUERY_INIT`,
   deterministic `Cps` sorting `w4Table` to `W4BitonicSort.bitonicSort` (via `iterBitonicSort_eq_bitonicSort`)
   and running the adjacent collision scan matching `W4RandBkzBridge.detectAdjCollision`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace HermiteSVP.W4.ExecutionBitonic

open scoped BigOperators
open OracleComp
open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll WordArithmetic StraightExecution ControlLoop64 CellLayout64 CellHeap64
  CellControl64
open HermiteSVP.Bkz HermiteSVP.Bkz.Layout HermiteSVP.Bkz.W3Layout HermiteSVP.Bkz.Program
  HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState HermiteSVP.Bkz.W3LiveState
  HermiteSVP.Bkz.W3Macros HermiteSVP.Bkz.W2GlobalCoroutine HermiteSVP.Bkz.W3Coroutine
open HermiteSVP.W4.Encode HermiteSVP.W4.Layout HermiteSVP.W4.Transport
  HermiteSVP.W4.Primitives HermiteSVP.W4.Program HermiteSVP.W4.Macros
  HermiteSVP.W4.Leaves HermiteSVP.W4.ExecutionSlideCall HermiteSVP.W4.ExecutionPrep
  HermiteSVP.W4.Log2DrawMath HermiteSVP.W4.BitonicSort HermiteSVP.W4.RandBkzBridge
  HermiteSVP.W4.BabaiMath HermiteSVP.W4.ExecutionBabai HermiteSVP.W4.RandMath

/-! ## Section 1: Table Invariant, `RandCps` `replicate` Combinators & BitVec Helpers -/

/-- Exact table representation: entries `0 .. limit - 1` of `w4Table` hold `(babaiSeedKey5 (arr i), arr i)`. -/
def TableMatches {mStar : Nat} (w4 : W4Config) (pAlloc eAlloc : Fin mStar → Nat)
    (muInt : Fin mStar → Fin mStar → Int) (w4Words : W4Word → Word) (limit : Nat)
    (arr : Nat → Fin 6 → Word) : Prop :=
  ∀ i < limit,
    (∀ u : Fin 5, w4Words ⟨.w4Table, 16 * i + u.val⟩ = babaiSeedKey5 w4.wMuDigits pAlloc eAlloc muInt (arr i) u) ∧
    (∀ u : Fin 6, w4Words ⟨.w4Table, 16 * i + 5 + u.val⟩ = arr i u)

/-- Lift `W4PrepState` when only non-prep `W4Word`s (`w4Table`, `w4QueryBuf`, `w4ZRaw[6]`, `w4Persist[6..27]`) change. -/
theorem w4PrepState_of_words_eq {k mStar : Nat} {w4 : W4Config} {esc : W4EscParams}
    {bMat : Hex.Matrix Int k k} {hm1 : 1 ≤ mStar} {hmk : mStar ≤ k}
    {w4Live : W4Cell → Prop} {w4Cells : W4Cell → Int} {w4W1 w4W2 : W4Word → Word}
    {pAlloc eAlloc : Fin mStar → Nat} {muInt : Fin mStar → Fin mStar → Int}
    (prep : W4PrepState w4 esc bMat mStar hm1 hmk w4Live w4Cells w4W1 pAlloc eAlloc muInt)
    (hP5 : w4W2 ⟨.w4Persist, 5⟩ = w4W1 ⟨.w4Persist, 5⟩)
    (hZ7 : w4W2 ⟨.w4ZRaw, 7⟩ = w4W1 ⟨.w4ZRaw, 7⟩)
    (hP  : ∀ u : Fin mStar, w4W2 ⟨.w4P, u.val⟩ = w4W1 ⟨.w4P, u.val⟩)
    (hE  : ∀ u : Fin mStar, w4W2 ⟨.w4E, u.val⟩ = w4W1 ⟨.w4E, u.val⟩) :
    W4PrepState w4 esc bMat mStar hm1 hmk w4Live w4Cells w4W2 pAlloc eAlloc muInt :=
  { hmDet := prep.hmDet
    mPersist := hP5.trans prep.mPersist
    mZRaw := hZ7.trans prep.mZRaw
    hsumP := prep.hsumP
    hsumE := prep.hsumE
    w4P_eq := fun u => (hP u).trans (prep.w4P_eq u)
    w4E_eq := fun u => (hE u).trans (prep.w4E_eq u)
    work14_l := prep.work14_l
    work14_v := prep.work14_v
    work15_l := prep.work15_l
    work15_v := prep.work15_v
    muLive := prep.muLive
    muVal := prep.muVal
    muAbsLe := prep.muAbsLe
    muErr := prep.muErr
    prefSlack := prep.prefSlack
    detRatio := prep.detRatio
    greedyP := prep.greedyP
    greedyE := prep.greedyE }

/-- Weakening of step and cycle bounds on `RandCps`. -/
theorem randCps_weaken {img : Image} {regs : Option MemoryRegions} {s : State}
    {m : ProbComp (State × Nat × Nat)} {st1 cy1 st2 cy2 : Nat}
    (h : RandCps img regs s m st1 cy1) (hst : st1 ≤ st2) (hcy : cy1 ≤ cy2) :
    RandCps img regs s m st2 cy2 :=
  ⟨fun res hres => ⟨(h.1 res hres).1.trans hst, (h.1 res hres).2.trans hcy⟩,
   fun totalSteps hle => h.2 totalSteps (hst.trans hle)⟩

/-- Deterministic `RandCps` over `m.replicate 0 = pure []`. -/
theorem randCps_replicate_zero {α : Type} {img : Image} {regs : Option MemoryRegions}
    {s0 s1 : State} {st cy : Nat} (m : ProbComp α) (hc : Cps img regs s0 s1 st cy) :
    RandCps img regs s0 ((fun _ : List α => (s1, st, cy)) <$> m.replicate 0) st cy := by
  refine ⟨?_, ?_⟩
  · intro res hres
    simp only [OracleComp.replicate, support_map, support_pure, Set.mem_image, Set.mem_singleton_iff] at hres
    rcases hres with ⟨_, rfl, rfl⟩; exact ⟨le_rfl, le_rfl⟩
  · intro totalSteps hle
    apply ProbEq.of_eq
    simp only [OracleComp.replicate, map_pure, pure_bind]
    have hsp : totalSteps = st + (totalSteps - st) := by omega
    conv_lhs => rw [hsp, executeRandomized_of_cps hc]
    simp only [map_eq_bind_pure_comp, Function.comp_apply]
    rfl

/-- Cons step for `RandCps` over `m.replicate (n + 1)` via `randCps_bind_map`! -/
theorem randCps_replicate_cons {α : Type} {img : Image} {regs : Option MemoryRegions}
    {s0 : State} {m : ProbComp α} {n st1 cy1 st2 cy2 : Nat}
    {run1 : α → State × Nat × Nat} {run2 : α → List α → State × Nat × Nat}
    (h1 : RandCps img regs s0 (run1 <$> m) st1 cy1)
    (h2 : ∀ a ∈ support m, RandCps img regs (run1 a).1 (run2 a <$> m.replicate n) st2 cy2) :
    RandCps img regs s0
      ((fun l : List α => match l with
          | [] => (s0, 0, 0)
          | a :: rest => ((run2 a rest).1, (run1 a).2.1 + (run2 a rest).2.1, (run1 a).2.2 + (run2 a rest).2.2)) <$>
        m.replicate (n + 1))
      (st1 + st2) (cy1 + cy2) := by
  have hb := randCps_bind_map h1 h2
  have hmap : ((fun l : List α => match l with
          | [] => (s0, 0, 0)
          | a :: rest => ((run2 a rest).1, (run1 a).2.1 + (run2 a rest).2.1, (run1 a).2.2 + (run2 a rest).2.2)) <$>
        m.replicate (n + 1)) =
      ((fun ab : α × List α =>
          ((run2 ab.1 ab.2).1, (run1 ab.1).2.1 + (run2 ab.1 ab.2).2.1, (run1 ab.1).2.2 + (run2 ab.1 ab.2).2.2)) <$>
        (do let a ← m; let b ← m.replicate n; pure (a, b))) := by
    simp only [OracleComp.replicate, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  rwa [hmap]

/-- Congruence on the mapped function of `RandCps` for inputs in `support m`. -/
theorem randCps_map_congr {α : Type} {img : Image} {regs : Option MemoryRegions}
    {s0 : State} {m : ProbComp α} {f g : α → State × Nat × Nat} {st cy : Nat}
    (h : RandCps img regs s0 (f <$> m) st cy)
    (heq : ∀ a ∈ support m, f a = g a) :
    RandCps img regs s0 (g <$> m) st cy := by
  refine ⟨?_, ?_⟩
  · intro res hres
    simp only [support_map, Set.mem_image] at hres
    rcases hres with ⟨a, ha, rfl⟩
    rw [← heq a ha]
    exact h.1 (f a) (by simp only [support_map, Set.mem_image]; exact ⟨a, ha, rfl⟩)
  · intro totalSteps hle
    refine (h.2 totalSteps hle).trans ?_
    simp only [bind_map_left]
    exact ProbEq.bind_congr_right m _ _ fun a ha => by rw [heq a ha]; exact ProbEq.refl _

theorem bv_xor_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b = BitVec.ofNat 64 (a ^^^ b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (Nat.xor_lt_two_pow ha hb)]

theorem bv_and_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a &&& BitVec.ofNat 64 b = BitVec.ofNat 64 (a &&& b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.and_le_left) ha)]

theorem bv_shr1_two_pow {r : Nat} (hr : r < 64) :
    BitVec.ofNat 64 (2 ^ r) >>> (1#6).toNat = if r = 0 then 0#64 else BitVec.ofNat 64 (2 ^ (r - 1)) := by
  have h2r : 2 ^ r < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hr
  split_ifs with hr0
  · subst hr0; decide
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2r,
      show (1#6).toNat = 1 by decide, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have h2r1 : 2 ^ (r - 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [Nat.mod_eq_of_lt h2r1, show 2 ^ r = 2 ^ (r - 1) * 2 by rw [← Nat.pow_succ]; congr 1; omega,
      Nat.mul_div_cancel _ (by decide)]

theorem bv_shl1_two_pow {s : Nat} (hs : s + 1 < 64) :
    BitVec.ofNat 64 (2 ^ s) <<< (1#6).toNat = BitVec.ofNat 64 (2 ^ (s + 1)) := by
  have h1 : 2 ^ s < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have h2 : 2 ^ (s + 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hs
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, show (1#6).toNat = 1 by decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.shiftLeft_eq, Nat.pow_one,
    ← Nat.pow_succ, Nat.mod_eq_of_lt h2]

theorem bv_or_eq_zero_iff (a b : Word) : a ||| b = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h; constructor
    · ext i hi; have := congrArg (fun x => x[i]'hi) h; simp at this; simp [this.1]
    · ext i hi; have := congrArg (fun x => x[i]'hi) h; simp at this; simp [this.2]
  · rintro ⟨rfl, rfl⟩; decide

theorem bv_xor_eq_zero_iff (a b : Word) : a ^^^ b = 0#64 ↔ a = b := by
  constructor
  · intro h; ext i hi; have := congrArg (fun x => x[i]'hi) h; simp at this; exact this
  · rintro rfl; simp

theorem seed_or_xor_eq_zero_iff (a b : Fin 6 → Word) :
    (((((0#64 ||| (a 0 ^^^ b 0)) ||| (a 1 ^^^ b 1)) ||| (a 2 ^^^ b 2)) ||| (a 3 ^^^ b 3)) ||| (a 4 ^^^ b 4)) ||| (a 5 ^^^ b 5) = 0#64 ↔
    a = b := by
  rw [bv_or_eq_zero_iff, bv_or_eq_zero_iff, bv_or_eq_zero_iff, bv_or_eq_zero_iff, bv_or_eq_zero_iff, bv_or_eq_zero_iff,
    bv_xor_eq_zero_iff, bv_xor_eq_zero_iff, bv_xor_eq_zero_iff, bv_xor_eq_zero_iff, bv_xor_eq_zero_iff, bv_xor_eq_zero_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨_, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
    funext u; fin_cases u <;> assumption
  · rintro rfl; exact ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

/-- `2 ^ w4.mLog2 < 2 ^ 57` directly from `W4SpaceOk.space_ge` and `W4SpaceOk.heap_space_le`. -/
theorem w4_mLog2_lt_57 {maxDim S a b : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) : w4.mLog2 < 57 := by
  have h1 : 128 * 2 ^ w4.mLog2 ≤ W4Region.w4Table.size w4 := by
    change 128 * 2 ^ w4.mLog2 ≤ W4_ENTRY_BYTES * 2 ^ w4.mLog2; unfold W4_ENTRY_BYTES; exact le_rfl
  have h2 : W4Region.w4Table.size w4 ≤ w4TotalScratchBytes w4 := by
    unfold w4TotalScratchBytes W4Region.limit; omega
  have h3 : w4TotalScratchBytes w4 ≤ S / 8 := by
    have := hs.space_ge; omega
  have h4 : 0 < bkzHeap maxDim maxDim a b := by
    unfold bkzHeap riscvDimensionOutputBase DIMENSION_INPUT_BASE; omega
  have h5 : S / 8 < 2 ^ 64 := by
    have := hs.heap_space_le; omega
  have h6 : 2 ^ (w4.mLog2 + 7) < 2 ^ 64 := by
    rw [Nat.pow_add, show 2 ^ 7 = 128 by decide, Nat.mul_comm]; omega
  by_contra hge; push Not at hge
  have h7 : 2 ^ 64 ≤ 2 ^ (w4.mLog2 + 7) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem ex_w4_ld_qb_sd_tbl {w4 : W4Config} {ext : Image} {regions : Option MemoryRegions}
    {start heap entryIdx w : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hb : start + 10 < 2 ^ 40) (he : entryIdx < 2 ^ w4.mLog2) (hw : w < 16)
    (hv : W4WordKind.w4QueryBuf.toRegion.base w4 + 8 * w < 2 ^ 44)
    (hcode : CodeSlice ext start (w4LdConst .x8 (W4WordKind.w4QueryBuf.toRegion.base w4 + 8 * w) ++
        [.SD .x7 .x8 (BitVec.ofNat 12 (8 * w))]))
    (s : State) (hpc : s.pc = pcAt start)
    (h29 : s.getReg .x29 = BitVec.ofNat 64 heap)
    (h7 : s.getReg .x7 = BitVec.ofNat 64 (heap + W4Region.w4Table.base w4 + 128 * entryIdx))
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 ext regions heap) :
    ∃ t, Cps ext regions s t 10 10 ∧ t.pc = pcAt (start + 10) ∧
      W4Realizes w4 t heap live w3Live w4Live cells w3Cells w4Cells words w3Words
        (fun x => if x = ⟨.w4Table, 16 * entryIdx + w⟩ then w4Words ⟨.w4QueryBuf, w⟩ else w4Words x) ∧
      ControlFrame s t heap ∧
      (∀ r, r ≠ .x8 → r ≠ .x31 → t.getReg r = s.getReg r) := by
  obtain ⟨h0, h1⟩ := codeSlice_append hcode
  rw [len_w4LdConst] at h1
  obtain ⟨s1, k1, pc1, m1, r1_8, r1⟩ := ex_w4_ld_const_slice (by omega) .x8 (by decide) .w4QueryBuf w
    (by change w < 16; exact hw) hv h0 s hpc h29 realizes acc
  obtain ⟨s2, k2, pc2, hr2, cf2, r2⟩ := ex_w4_sd_tbl_word (by omega) .x7 .x8 he hw (codeSlice_head h1)
    s1 pc1 ((r1 .x7 (by decide) (by decide)).trans h7) (realizes.of_mem_eq m1) acc
  rw [r1_8] at hr2
  refine ⟨s2, k1.trans k2, by simpa [Nat.add_assoc] using pc2, hr2,
    fun slot hsl => (cf2 slot hsl).trans (congrFun m1 _),
    fun r hr1 hr2' => (r2 r).trans (r1 r hr1 hr2')⟩

/-! ## Section 2: Table Fill (`blkW4_table_fill_at`) -/

def w4TableFillIterCap (w4 : W4Config) (maxDim : Nat) : Nat :=
  w4BabaiCap w4 maxDim + 320

def w4TableFillCap (w4 : W4Config) (maxDim : Nat) : Nat :=
  2 ^ w4.mLog2 * w4TableFillIterCap w4 maxDim + 40

/-- Deterministic post-Babai suffix of one `TF_LOOP` iteration: copies `w4QueryBuf[0..10]` into
`w4Table[16*idx + 0..10]`, increments `w4ZRaw[6]`, and jumps back to `IDX_W4_TF_LOOP`. -/
private theorem tf_store_entry_at {maxDim S a b p k mStar : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (bp : W4BabaiParams w4 esc)
    (hkp : k ≤ p) (hp : p ≤ maxDim) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    {pAlloc eAlloc : Fin mStar → Nat} {muInt : Fin mStar → Fin mStar → Int}
    (idx : Nat) (hidx : idx < 2 ^ w4.mLog2) (seed : Fin 6 → Word) {s0 : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core0 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s0
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (hIdxW : w4Words ⟨.w4ZRaw, 6⟩ = BitVec.ofNat 64 idx)
    (hKey : ∀ u : Fin 5, w4Words ⟨.w4QueryBuf, u.val⟩ = babaiSeedKey5 w4.wMuDigits pAlloc eAlloc muInt seed u)
    (hSeed : ∀ u : Fin 6, w4Words ⟨.w4QueryBuf, 5 + u.val⟩ = seed u)
    (hpc0 : s0.pc = pcAt (IDX_W4_TF_LOOP + 25)) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    ∃ t w4Words',
      Cps (w4Image w4 esc) regs4 s0 t 140 140 ∧
      t.pc = pcAt IDX_W4_TF_LOOP ∧
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words' ∧
      w4Words' ⟨.w4ZRaw, 6⟩ = BitVec.ofNat 64 (idx + 1) ∧
      (∀ u : Fin 5, w4Words' ⟨.w4Table, 16 * idx + u.val⟩ = babaiSeedKey5 w4.wMuDigits pAlloc eAlloc muInt seed u) ∧
      (∀ u : Fin 6, w4Words' ⟨.w4Table, 16 * idx + 5 + u.val⟩ = seed u) ∧
      (∀ w : W4Word, w ≠ ⟨.w4ZRaw, 6⟩ → (∀ u < 11, w ≠ ⟨.w4Table, 16 * idx + u⟩) → w4Words' w = w4Words w) := by
  intro regs4
  have pp := bp.prep
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hm57 := w4_mLog2_lt_57 hs
  have hidx57 : idx < 2 ^ 57 := lt_of_lt_of_le hidx (Nat.pow_le_pow_right (by decide) (by omega))
  have hvZ6 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 6 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 6 (by change 6 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have hvTbl : W4Region.w4Table.base w4 < 2 ^ 44 := hs.w4Region_base_lt_44 .w4Table
  have hvQ : ∀ u < 11, W4WordKind.w4QueryBuf.toRegion.base w4 + 8 * u < 2 ^ 44 := fun u hu =>
    hs.w4Word_offset_lt_44 .w4QueryBuf (by decide) u (by change u < 16; omega)
  have hseg := (w4Segs_TABLE_FILL w4 esc hw3).seg_TF_LOOP
  unfold segW4_TF_LOOP at hseg
  obtain ⟨_, h⟩ := codeSlice_w4Seq_cons hseg; obtain ⟨_, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨_, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨_, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨_, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨_, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c9, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c10, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c11, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c12, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c13, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c14, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c15, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c16, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c17, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c18, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c19, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c20, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c21, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c22, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c23, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c24, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c25, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c26, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c27, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c28, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c29, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c30, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c31, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c32, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_w4SdConst, len_loadConst11,
    len_w4LoadTblPtr, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32
  have hc6' : CodeSlice (w4Image w4 esc) (IDX_W4_TF_LOOP + 25) (w4LdConst .x5 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 6)) := c6
  obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_TF_LOOP; omega)
    .x5 (by decide) .w4ZRaw 6 (by change 6 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ6 hc6' s0 hpc0 core0.w3.reg29 core0.realizes hacc
  obtain ⟨s2, k2, pc2, m2, r2_7, r2⟩ := ex_w4_load_tbl_ptr_slice (regions := regs4) (start := IDX_W4_TF_LOOP + 34) (by unfold IDX_W4_TF_LOOP; omega)
    .x7 .x5 (by decide) (by decide) (by decide) (by decide) hvTbl hidx57
    (by simpa only [Nat.add_assoc] using c7) s1 (by simpa only [Nat.add_assoc] using pc1)
    ((r1 .x29 (by decide) (by decide)).trans core0.w3.reg29) (r1_5.trans hIdxW)
  have h2_29 := (r2 .x29 (by decide) (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core0.w3.reg29)
  have h2_30 := (r2 .x30 (by decide) (by decide)).trans ((r1 .x30 (by decide) (by decide)).trans core0.w3.reg30)
  have h2_5 := (r2 .x5 (by decide) (by decide)).trans (r1_5.trans hIdxW)
  have hr2 := core0.realizes.of_mem_eq (m2.trans m1)
  have pairS : ∀ (off w : Nat) (val : Word) (sA : State) (w4WA : W4Word → Word),
      off + 10 < 2 ^ 40 → w < 11 →
      CodeSlice (w4Image w4 esc) off (w4LdConst .x8 (W4Region.w4QueryBuf.base w4 + 8 * w)) →
      CodeSlice (w4Image w4 esc) (off + 9) [.SD .x7 .x8 (BitVec.ofNat 12 (8 * w))] →
      sA.pc = pcAt off → sA.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) →
      sA.getReg .x7 = BitVec.ofNat 64 (bkzHeap p k a b + W4Region.w4Table.base w4 + 128 * idx) →
      W4Realizes w4 sA (bkzHeap p k a b) live w3Live w4Live cells w3Cells w4Cells words w3Words w4WA →
      w4WA ⟨.w4QueryBuf, w⟩ = val →
      ∃ sB w4WB, Cps (w4Image w4 esc) regs4 sA sB 10 10 ∧ sB.pc = pcAt (off + 10) ∧
        W4Realizes w4 sB (bkzHeap p k a b) live w3Live w4Live cells w3Cells w4Cells words w3Words w4WB ∧
        w4WB ⟨.w4Table, 16 * idx + w⟩ = val ∧
        (∀ x : W4Word, x ≠ ⟨.w4Table, 16 * idx + w⟩ → w4WB x = w4WA x) ∧
        ControlFrame sA sB (bkzHeap p k a b) ∧ (∀ r, r ≠ .x8 → r ≠ .x31 → sB.getReg r = sA.getReg r) := by
    intro off w val sA w4WA hob hw hl hs' hpcA h29A h7A hrA hval
    obtain ⟨a1, ka1, pca1, ma1, ra1_8, ra1⟩ := ex_w4_ld_const_slice (regions := regs4) (by omega) .x8 (by decide) .w4QueryBuf w
      (by change w < 16; omega) (hvQ w hw) (by simpa [W4WordKind.toRegion] using hl) sA hpcA h29A hrA hacc
    obtain ⟨a2, ka2, pca2, hra2, cfa2, ra2⟩ := ex_w4_sd_tbl_word (by omega) .x7 .x8 hidx (by omega) (codeSlice_head hs')
      a1 pca1 ((ra1 .x7 (by decide) (by decide)).trans h7A) (hrA.of_mem_eq ma1) hacc
    rw [ra1_8, hval] at hra2
    refine ⟨a2, _, ka1.trans ka2, by simpa [Nat.add_assoc] using pca2, hra2, by simp,
      fun x hx => by simp [hx],
      fun slot hsl => (cfa2 slot hsl).trans (congrFun ma1 _),
      fun r hr1 hr2' => (ra2 r).trans (ra1 r hr1 hr2')⟩
  have hqb : ∀ w u : Nat, (⟨.w4QueryBuf, w⟩ : W4Word) ≠ ⟨.w4Table, u⟩ := fun _ _ h => by cases h
  obtain ⟨p0, w0, kp0, pcp0, hrp0, he0, ho0, cfp0, rp0⟩ := pairS (IDX_W4_TF_LOOP + 44) 0 (w4Words ⟨.w4QueryBuf, 0⟩) s2 w4Words (by unfold IDX_W4_TF_LOOP; omega) (by decide) (by simpa [Nat.add_assoc] using c8) (by simpa [Nat.add_assoc] using c9) (by simpa [Nat.add_assoc] using pc2) h2_29 r2_7 hr2 rfl
  obtain ⟨p1, w1, kp1, pcp1, hrp1, he1, ho1, cfp1, rp1⟩ := pairS (IDX_W4_TF_LOOP + 54) 1 (w4Words ⟨.w4QueryBuf, 1⟩) p0 w0 (by unfold IDX_W4_TF_LOOP; omega) (by decide) (by simpa [Nat.add_assoc] using c10) (by simpa [Nat.add_assoc] using c11) (by simpa [Nat.add_assoc] using pcp0) ((rp0 .x29 (by decide) (by decide)).trans h2_29) ((rp0 .x7 (by decide) (by decide)).trans r2_7) hrp0 (ho0 _ (hqb _ _))
  obtain ⟨p2, w2, kp2, pcp2, hrp2, he2, ho2, cfp2, rp2⟩ := pairS (IDX_W4_TF_LOOP + 64) 2 (w4Words ⟨.w4QueryBuf, 2⟩) p1 w1 (by unfold IDX_W4_TF_LOOP; omega) (by decide) (by simpa [Nat.add_assoc] using c12) (by simpa [Nat.add_assoc] using c13) (by simpa [Nat.add_assoc] using pcp1) ((rp1 .x29 (by decide) (by decide)).trans ((rp0 .x29 (by decide) (by decide)).trans h2_29)) ((rp1 .x7 (by decide) (by decide)).trans ((rp0 .x7 (by decide) (by decide)).trans r2_7)) hrp1 ((ho1 _ (hqb _ _)).trans (ho0 _ (hqb _ _)))
  obtain ⟨p3, w3, kp3, pcp3, hrp3, he3, ho3, cfp3, rp3⟩ := pairS (IDX_W4_TF_LOOP + 74) 3 (w4Words ⟨.w4QueryBuf, 3⟩) p2 w2 (by unfold IDX_W4_TF_LOOP; omega) (by decide) (by simpa [Nat.add_assoc] using c14) (by simpa [Nat.add_assoc] using c15) (by simpa [Nat.add_assoc] using pcp2) ((rp2 .x29 (by decide) (by decide)).trans ((rp1 .x29 (by decide) (by decide)).trans ((rp0 .x29 (by decide) (by decide)).trans h2_29))) ((rp2 .x7 (by decide) (by decide)).trans ((rp1 .x7 (by decide) (by decide)).trans ((rp0 .x7 (by decide) (by decide)).trans r2_7))) hrp2 ((ho2 _ (hqb _ _)).trans ((ho1 _ (hqb _ _)).trans (ho0 _ (hqb _ _))))
  obtain ⟨p4, w4', kp4, pcp4, hrp4, he4, ho4, cfp4, rp4⟩ := pairS (IDX_W4_TF_LOOP + 84) 4 (w4Words ⟨.w4QueryBuf, 4⟩) p3 w3 (by unfold IDX_W4_TF_LOOP; omega) (by decide) (by simpa [Nat.add_assoc] using c16) (by simpa [Nat.add_assoc] using c17) (by simpa [Nat.add_assoc] using pcp3) ((rp3 .x29 (by decide) (by decide)).trans ((rp2 .x29 (by decide) (by decide)).trans ((rp1 .x29 (by decide) (by decide)).trans ((rp0 .x29 (by decide) (by decide)).trans h2_29)))) ((rp3 .x7 (by decide) (by decide)).trans ((rp2 .x7 (by decide) (by decide)).trans ((rp1 .x7 (by decide) (by decide)).trans ((rp0 .x7 (by decide) (by decide)).trans r2_7)))) hrp3 ((ho3 _ (hqb _ _)).trans ((ho2 _ (hqb _ _)).trans ((ho1 _ (hqb _ _)).trans (ho0 _ (hqb _ _)))))
  obtain ⟨p5, w5, kp5, pcp5, hrp5, he5, ho5, cfp5, rp5⟩ := pairS (IDX_W4_TF_LOOP + 94) 5 (w4Words ⟨.w4QueryBuf, 5⟩) p4 w4' (by unfold IDX_W4_TF_LOOP; omega) (by decide) (by simpa [Nat.add_assoc] using c18) (by simpa [Nat.add_assoc] using c19) (by simpa [Nat.add_assoc] using pcp4) ((rp4 .x29 (by decide) (by decide)).trans ((rp3 .x29 (by decide) (by decide)).trans ((rp2 .x29 (by decide) (by decide)).trans ((rp1 .x29 (by decide) (by decide)).trans ((rp0 .x29 (by decide) (by decide)).trans h2_29))))) ((rp4 .x7 (by decide) (by decide)).trans ((rp3 .x7 (by decide) (by decide)).trans ((rp2 .x7 (by decide) (by decide)).trans ((rp1 .x7 (by decide) (by decide)).trans ((rp0 .x7 (by decide) (by decide)).trans r2_7))))) hrp4 ((ho4 _ (hqb _ _)).trans ((ho3 _ (hqb _ _)).trans ((ho2 _ (hqb _ _)).trans ((ho1 _ (hqb _ _)).trans (ho0 _ (hqb _ _))))))
  have hqb5 : ∀ u : Nat, w5 ⟨.w4QueryBuf, u⟩ = w4Words ⟨.w4QueryBuf, u⟩ := fun u =>
    (ho5 _ (hqb _ _)).trans ((ho4 _ (hqb _ _)).trans ((ho3 _ (hqb _ _)).trans ((ho2 _ (hqb _ _)).trans ((ho1 _ (hqb _ _)).trans (ho0 _ (hqb _ _))))))
  have hp5_29 := (rp5 .x29 (by decide) (by decide)).trans ((rp4 .x29 (by decide) (by decide)).trans ((rp3 .x29 (by decide) (by decide)).trans ((rp2 .x29 (by decide) (by decide)).trans ((rp1 .x29 (by decide) (by decide)).trans ((rp0 .x29 (by decide) (by decide)).trans h2_29)))))
  have hp5_7 := (rp5 .x7 (by decide) (by decide)).trans ((rp4 .x7 (by decide) (by decide)).trans ((rp3 .x7 (by decide) (by decide)).trans ((rp2 .x7 (by decide) (by decide)).trans ((rp1 .x7 (by decide) (by decide)).trans ((rp0 .x7 (by decide) (by decide)).trans r2_7)))))
  obtain ⟨p6, w6, kp6, pcp6, hrp6, he6, ho6, cfp6, rp6⟩ := pairS (IDX_W4_TF_LOOP + 104) 6 (w4Words ⟨.w4QueryBuf, 6⟩) p5 w5 (by unfold IDX_W4_TF_LOOP; omega) (by decide) (by simpa [Nat.add_assoc] using c20) (by simpa [Nat.add_assoc] using c21) (by simpa [Nat.add_assoc] using pcp5) hp5_29 hp5_7 hrp5 (hqb5 6)
  obtain ⟨p7, w7, kp7, pcp7, hrp7, he7, ho7, cfp7, rp7⟩ := pairS (IDX_W4_TF_LOOP + 114) 7 (w4Words ⟨.w4QueryBuf, 7⟩) p6 w6 (by unfold IDX_W4_TF_LOOP; omega) (by decide) (by simpa [Nat.add_assoc] using c22) (by simpa [Nat.add_assoc] using c23) (by simpa [Nat.add_assoc] using pcp6) ((rp6 .x29 (by decide) (by decide)).trans hp5_29) ((rp6 .x7 (by decide) (by decide)).trans hp5_7) hrp6 ((ho6 _ (hqb _ _)).trans (hqb5 7))
  obtain ⟨p8, w8, kp8, pcp8, hrp8, he8, ho8, cfp8, rp8⟩ := pairS (IDX_W4_TF_LOOP + 124) 8 (w4Words ⟨.w4QueryBuf, 8⟩) p7 w7 (by unfold IDX_W4_TF_LOOP; omega) (by decide) (by simpa [Nat.add_assoc] using c24) (by simpa [Nat.add_assoc] using c25) (by simpa [Nat.add_assoc] using pcp7) ((rp7 .x29 (by decide) (by decide)).trans ((rp6 .x29 (by decide) (by decide)).trans hp5_29)) ((rp7 .x7 (by decide) (by decide)).trans ((rp6 .x7 (by decide) (by decide)).trans hp5_7)) hrp7 ((ho7 _ (hqb _ _)).trans ((ho6 _ (hqb _ _)).trans (hqb5 8)))
  obtain ⟨p9, w9, kp9, pcp9, hrp9, he9, ho9, cfp9, rp9⟩ := pairS (IDX_W4_TF_LOOP + 134) 9 (w4Words ⟨.w4QueryBuf, 9⟩) p8 w8 (by unfold IDX_W4_TF_LOOP; omega) (by decide) (by simpa [Nat.add_assoc] using c26) (by simpa [Nat.add_assoc] using c27) (by simpa [Nat.add_assoc] using pcp8) ((rp8 .x29 (by decide) (by decide)).trans ((rp7 .x29 (by decide) (by decide)).trans ((rp6 .x29 (by decide) (by decide)).trans hp5_29))) ((rp8 .x7 (by decide) (by decide)).trans ((rp7 .x7 (by decide) (by decide)).trans ((rp6 .x7 (by decide) (by decide)).trans hp5_7))) hrp8 ((ho8 _ (hqb _ _)).trans ((ho7 _ (hqb _ _)).trans ((ho6 _ (hqb _ _)).trans (hqb5 9))))
  obtain ⟨p10, w10, kp10, pcp10, hrp10, he10, ho10, cfp10, rp10⟩ := pairS (IDX_W4_TF_LOOP + 144) 10 (w4Words ⟨.w4QueryBuf, 10⟩) p9 w9 (by unfold IDX_W4_TF_LOOP; omega) (by decide) (by simpa [Nat.add_assoc] using c28) (by simpa [Nat.add_assoc] using c29) (by simpa [Nat.add_assoc] using pcp9) ((rp9 .x29 (by decide) (by decide)).trans ((rp8 .x29 (by decide) (by decide)).trans ((rp7 .x29 (by decide) (by decide)).trans ((rp6 .x29 (by decide) (by decide)).trans hp5_29)))) ((rp9 .x7 (by decide) (by decide)).trans ((rp8 .x7 (by decide) (by decide)).trans ((rp7 .x7 (by decide) (by decide)).trans ((rp6 .x7 (by decide) (by decide)).trans hp5_7)))) hrp9 ((ho9 _ (hqb _ _)).trans ((ho8 _ (hqb _ _)).trans ((ho7 _ (hqb _ _)).trans ((ho6 _ (hqb _ _)).trans (hqb5 10)))))
  have h10_reg : ∀ r, r ≠ .x8 → r ≠ .x31 → p10.getReg r = s2.getReg r := fun r h1 h2 =>
    (rp10 r h1 h2).trans ((rp9 r h1 h2).trans ((rp8 r h1 h2).trans ((rp7 r h1 h2).trans ((rp6 r h1 h2).trans
      ((rp5 r h1 h2).trans ((rp4 r h1 h2).trans ((rp3 r h1 h2).trans ((rp2 r h1 h2).trans ((rp1 r h1 h2).trans (rp0 r h1 h2))))))))))
  obtain ⟨s3, k3, pc3, m3, r3_5, r3⟩ := ex_addi (regions := regs4) (idx := IDX_W4_TF_LOOP + 154) (by unfold IDX_W4_TF_LOOP; omega) .x5 .x5 (by decide) 1
    (codeSlice_head (by simpa [Nat.add_assoc] using c30)) p10 (by simpa [Nat.add_assoc] using pcp10)
  have h3_5 : s3.getReg .x5 = BitVec.ofNat 64 (idx + 1) := by
    rw [r3_5, h10_reg .x5 (by decide) (by decide), h2_5, bv_add_one]
  obtain ⟨s4, k4, pc4, hr4, cf4, r4⟩ := ex_w4_sd_const_slice (regions := regs4) (start := IDX_W4_TF_LOOP + 155) (by unfold IDX_W4_TF_LOOP; omega)
    .x5 (by decide) .w4ZRaw 6 (by change 6 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ6
    (by simpa [W4WordKind.toRegion, Nat.add_assoc] using c31) s3 (by simpa [Nat.add_assoc] using pc3)
    ((r3 .x29 (by decide)).trans ((h10_reg .x29 (by decide) (by decide)).trans h2_29)) (hrp10.of_mem_eq m3) hacc
  rw [h3_5] at hr4
  obtain ⟨s5, k5, pc5, m5, r5⟩ := ex_jal_x0 (regions := regs4) (idx := IDX_W4_TF_LOOP + 164) (tgt := IDX_W4_TF_LOOP)
    (by unfold IDX_W4_TF_LOOP; omega) (by unfold IDX_W4_TF_LOOP; omega)
    (codeSlice_head (by simpa [IDX_W4_TF_LOOP, Nat.add_assoc, Nat.reduceAdd] using c32)) s4 (by simpa [Nat.add_assoc, Nat.reduceAdd] using pc4)
  have hcfAll : ControlFrame s0 s5 (bkzHeap p k a b) := fun slot hsl =>
    (congrFun m5 _).trans ((cf4 slot hsl).trans ((congrFun m3 _).trans ((cfp10 slot hsl).trans ((cfp9 slot hsl).trans
      ((cfp8 slot hsl).trans ((cfp7 slot hsl).trans ((cfp6 slot hsl).trans ((cfp5 slot hsl).trans
        ((cfp4 slot hsl).trans ((cfp3 slot hsl).trans ((cfp2 slot hsl).trans ((cfp1 slot hsl).trans
          ((cfp0 slot hsl).trans (congrFun (m2.trans m1) _))))))))))))))
  have hcAll := ((((((((((((((k1.trans k2).trans kp0).trans kp1).trans kp2).trans kp3).trans kp4).trans kp5).trans kp6).trans kp7).trans kp8).trans kp9).trans kp10).trans k3).trans k4).trans k5
  have hneZT : ∀ u : Nat, (⟨.w4Table, 16 * idx + u⟩ : W4Word) ≠ ⟨.w4ZRaw, 6⟩ := fun _ h => by cases h
  have hneTT : ∀ u v : Nat, u ≠ v → (⟨.w4Table, 16 * idx + u⟩ : W4Word) ≠ ⟨.w4Table, 16 * idx + v⟩ :=
    fun _ _ hne h => hne (by injection h with _ h'; omega)
  have hw10_val : ∀ u < 11, w10 ⟨.w4Table, 16 * idx + u⟩ = w4Words ⟨.w4QueryBuf, u⟩ := by
    intro u hu
    interval_cases u
    · exact (ho10 _ (hneTT 0 10 (by decide))).trans ((ho9 _ (hneTT 0 9 (by decide))).trans ((ho8 _ (hneTT 0 8 (by decide))).trans ((ho7 _ (hneTT 0 7 (by decide))).trans ((ho6 _ (hneTT 0 6 (by decide))).trans ((ho5 _ (hneTT 0 5 (by decide))).trans ((ho4 _ (hneTT 0 4 (by decide))).trans ((ho3 _ (hneTT 0 3 (by decide))).trans ((ho2 _ (hneTT 0 2 (by decide))).trans ((ho1 _ (hneTT 0 1 (by decide))).trans he0)))))))))
    · exact (ho10 _ (hneTT 1 10 (by decide))).trans ((ho9 _ (hneTT 1 9 (by decide))).trans ((ho8 _ (hneTT 1 8 (by decide))).trans ((ho7 _ (hneTT 1 7 (by decide))).trans ((ho6 _ (hneTT 1 6 (by decide))).trans ((ho5 _ (hneTT 1 5 (by decide))).trans ((ho4 _ (hneTT 1 4 (by decide))).trans ((ho3 _ (hneTT 1 3 (by decide))).trans ((ho2 _ (hneTT 1 2 (by decide))).trans he1))))))))
    · exact (ho10 _ (hneTT 2 10 (by decide))).trans ((ho9 _ (hneTT 2 9 (by decide))).trans ((ho8 _ (hneTT 2 8 (by decide))).trans ((ho7 _ (hneTT 2 7 (by decide))).trans ((ho6 _ (hneTT 2 6 (by decide))).trans ((ho5 _ (hneTT 2 5 (by decide))).trans ((ho4 _ (hneTT 2 4 (by decide))).trans ((ho3 _ (hneTT 2 3 (by decide))).trans he2)))))))
    · exact (ho10 _ (hneTT 3 10 (by decide))).trans ((ho9 _ (hneTT 3 9 (by decide))).trans ((ho8 _ (hneTT 3 8 (by decide))).trans ((ho7 _ (hneTT 3 7 (by decide))).trans ((ho6 _ (hneTT 3 6 (by decide))).trans ((ho5 _ (hneTT 3 5 (by decide))).trans ((ho4 _ (hneTT 3 4 (by decide))).trans he3))))))
    · exact (ho10 _ (hneTT 4 10 (by decide))).trans ((ho9 _ (hneTT 4 9 (by decide))).trans ((ho8 _ (hneTT 4 8 (by decide))).trans ((ho7 _ (hneTT 4 7 (by decide))).trans ((ho6 _ (hneTT 4 6 (by decide))).trans ((ho5 _ (hneTT 4 5 (by decide))).trans he4)))))
    · exact (ho10 _ (hneTT 5 10 (by decide))).trans ((ho9 _ (hneTT 5 9 (by decide))).trans ((ho8 _ (hneTT 5 8 (by decide))).trans ((ho7 _ (hneTT 5 7 (by decide))).trans ((ho6 _ (hneTT 5 6 (by decide))).trans he5))))
    · exact (ho10 _ (hneTT 6 10 (by decide))).trans ((ho9 _ (hneTT 6 9 (by decide))).trans ((ho8 _ (hneTT 6 8 (by decide))).trans ((ho7 _ (hneTT 6 7 (by decide))).trans he6)))
    · exact (ho10 _ (hneTT 7 10 (by decide))).trans ((ho9 _ (hneTT 7 9 (by decide))).trans ((ho8 _ (hneTT 7 8 (by decide))).trans he7))
    · exact (ho10 _ (hneTT 8 10 (by decide))).trans ((ho9 _ (hneTT 8 9 (by decide))).trans he8)
    · exact (ho10 _ (hneTT 9 10 (by decide))).trans he9
    · exact he10
  refine ⟨s5, _, hcAll, pc5,
    core0.of_w4_step ((r5 .x29).trans ((r4 .x29 (by decide)).trans ((r3 .x29 (by decide)).trans ((h10_reg .x29 (by decide) (by decide)).trans h2_29))))
      ((r5 .x30).trans ((r4 .x30 (by decide)).trans ((r3 .x30 (by decide)).trans ((h10_reg .x30 (by decide) (by decide)).trans h2_30))))
      hcfAll (hr4.of_mem_eq m5), by simp, ?_, ?_, ?_⟩
  · intro u
    rw [ite_eq_right (hneZT _)]; exact (hw10_val u.val (by omega)).trans (hKey u)
  · intro u
    rw [Nat.add_assoc, ite_eq_right (hneZT _)]; exact (hw10_val (5 + u.val) (by omega)).trans (hSeed u)
  · intro w hw6 hwt
    rw [ite_eq_right hw6]
    exact (ho10 w (hwt 10 (by decide))).trans ((ho9 w (hwt 9 (by decide))).trans ((ho8 w (hwt 8 (by decide))).trans
      ((ho7 w (hwt 7 (by decide))).trans ((ho6 w (hwt 6 (by decide))).trans ((ho5 w (hwt 5 (by decide))).trans
      ((ho4 w (hwt 4 (by decide))).trans ((ho3 w (hwt 3 (by decide))).trans ((ho2 w (hwt 2 (by decide))).trans
      ((ho1 w (hwt 1 (by decide))).trans (ho0 w (hwt 0 (by decide))))))))))))

/-- Recursive `TF_LOOP` execution (`RandCps` over `(drawSeed6 w4.eBits).replicate rem`). -/
private theorem tf_loop_at {maxDim S a b p k mStar : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (bp : W4BabaiParams w4 esc)
    (hkp : k ≤ p) (hp : p ≤ maxDim) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    {pAlloc eAlloc : Fin mStar → Nat} {muInt : Fin mStar → Fin mStar → Int} :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    ∀ (rem idx : Nat) (arr : Nat → Fin 6 → Word) (s0 : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      idx + rem = 2 ^ w4.mLog2 →
      s0.pc = pcAt IDX_W4_TF_LOOP →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s0
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      W4PrepState w4 esc bMat mStar hm1 hmk w4Live w4Cells w4Words pAlloc eAlloc muInt →
      w4Words ⟨.w4ZRaw, 6⟩ = BitVec.ofNat 64 idx →
      TableMatches w4 pAlloc eAlloc muInt w4Words idx arr →
      ∃ (run : List (Fin 6 → Word) → State × Nat × Nat),
        RandCps (w4Image w4 esc) regs4 s0 (run <$> (drawSeed6 w4.eBits).replicate rem)
          (rem * w4TableFillIterCap w4 maxDim + 25) (rem * w4TableFillIterCap w4 maxDim + 25) ∧
        ∀ zs ∈ support ((drawSeed6 w4.eBits).replicate rem),
          let t := (run zs).1
          ∃ w4Live' w4Cells' w4Words',
            t.pc = pcAt IDX_W4_BITONIC ∧
            W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
              live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
            W4PrepState w4 esc bMat mStar hm1 hmk w4Live' w4Cells' w4Words' pAlloc eAlloc muInt ∧
            TableMatches w4 pAlloc eAlloc muInt w4Words' (2 ^ w4.mLog2)
              (fun j => if j < idx then arr j else zs.getD (j - idx) (fun _ => 0#64)) := by
  intro regs4 rem
  have pp := bp.prep
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hm57 := w4_mLog2_lt_57 hs
  have hM64 : 2 ^ w4.mLog2 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hvZ6 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 6 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 6 (by change 6 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have hvQb80 : W4Region.w4QueryBuf.base w4 + 80 < 2 ^ 44 := by
    have := hs.w4Word_offset_lt_44 .w4QueryBuf (by decide) 10 (by change 10 < 16; decide)
    simpa [W4WordKind.toRegion] using this
  have hseg := (w4Segs_TABLE_FILL w4 esc hw3).seg_TF_LOOP
  unfold segW4_TF_LOOP at hseg
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hseg; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c5, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_loadConst11, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at c1 c2 c3 c4 c5
  have hc0' : CodeSlice (w4Image w4 esc) IDX_W4_TF_LOOP (w4LdConst .x5 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 6)) := c0
  induction rem with
  | zero =>
    intro idx arr s0 live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc0 core0 prep0 hIdxW hTbl
    obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_TF_LOOP; omega)
      .x5 (by decide) .w4ZRaw 6 (by change 6 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ6 hc0' s0 hpc0 core0.w3.reg29 core0.realizes hacc
    obtain ⟨s2, k2, pc2, m2, r2_6, r2⟩ := ex_loadConst11 (regions := regs4) (by unfold IDX_W4_TF_LOOP; omega)
      .x6 (by decide) (2 ^ w4.mLog2) hM64 c1 s1 pc1
    obtain ⟨s3, bs3, k3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_TF_LOOP; omega)
      (by unfold IDX_W4_BITONIC; omega) .x5 .x6 (codeSlice_head c2) (codeSlice_head (codeSlice_tail c2)) s2 (by simpa only [Nat.add_assoc, Nat.reduceAdd] using pc2)
    have hnotlt : ¬ (s2.getReg .x5).toNat < (s2.getReg .x6).toNat := by
      rw [r2 .x5 (by decide), r1_5, hIdxW, r2_6, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hM64]; omega
    rw [ite_eq_right hnotlt] at pc3
    have hm3 : s3.mem = s0.mem := m3.trans (m2.trans m1)
    have hrc := randCps_replicate_zero (drawSeed6 w4.eBits) ((k1.trans k2).trans k3)
    refine ⟨fun _ => (s3, 9 + 11 + bs3, 9 + 11 + bs3), randCps_weaken hrc (by omega) (by omega), fun zs hzs => ?_⟩
    refine ⟨w4Live, w4Cells, w4Words, pc3,
      core0.of_w4_step ((r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core0.w3.reg29)))
        ((r3 .x30).trans ((r2 .x30 (by decide)).trans ((r1 .x30 (by decide) (by decide)).trans core0.w3.reg30)))
        (CellControl64.of_memory hm3) (core0.realizes.of_mem_eq hm3),
      prep0, fun j hj => by dsimp only; rw [ite_eq_left (by omega)]; exact hTbl j (by omega)⟩
  | succ rem' ih =>
    intro idx arr s0 live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc0 core0 prep0 hIdxW hTbl
    have hidxLt : idx < 2 ^ w4.mLog2 := by omega
    obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_TF_LOOP; omega)
      .x5 (by decide) .w4ZRaw 6 (by change 6 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ6 hc0' s0 hpc0 core0.w3.reg29 core0.realizes hacc
    obtain ⟨s2, k2, pc2, m2, r2_6, r2⟩ := ex_loadConst11 (regions := regs4) (by unfold IDX_W4_TF_LOOP; omega)
      .x6 (by decide) (2 ^ w4.mLog2) hM64 c1 s1 pc1
    obtain ⟨s3, bs3, k3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_TF_LOOP; omega)
      (by unfold IDX_W4_BITONIC; omega) .x5 .x6 (codeSlice_head c2) (codeSlice_head (codeSlice_tail c2)) s2 (by simpa only [Nat.add_assoc, Nat.reduceAdd] using pc2)
    have hlt : (s2.getReg .x5).toNat < (s2.getReg .x6).toNat := by
      rw [r2 .x5 (by decide), r1_5, hIdxW, r2_6, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hM64]; exact hidxLt
    rw [ite_eq_left hlt] at pc3
    obtain ⟨s4, k4, pc4, m4, r4_1, r4⟩ := ex_jal_x1 (regions := regs4) (caller := 11544) (tgt := IDX_W4_DRAW_SEED_SUB) (by decide)
      (by unfold IDX_W4_DRAW_SEED_SUB; omega) (by simpa only [IDX_W4_TF_LOOP, Nat.reduceAdd] using codeSlice_head c3) s3 (by simpa only [IDX_W4_TF_LOOP, Nat.add_assoc, Nat.reduceAdd] using pc3)
    have hm4 : s4.mem = s0.mem := m4.trans (m3.trans (m2.trans m1))
    have h4_29 := (r4 .x29 (by decide)).trans ((r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core0.w3.reg29)))
    have h4_30 := (r4 .x30 (by decide)).trans ((r3 .x30).trans ((r2 .x30 (by decide)).trans ((r1 .x30 (by decide) (by decide)).trans core0.w3.reg30)))
    obtain ⟨nextDraw, hDrawRC, hDrawSpec⟩ := sub_draw_seed_at (esc := esc) (regions := regs4) (retIdx := IDX_W4_TF_LOOP + 23)
      hw3 (by unfold IDX_W4_TF_LOOP; omega) hvQb80 s4 pc4 (by simpa only [IDX_W4_TF_LOOP, Nat.reduceAdd] using r4_1) h4_29
      (core0.realizes.of_mem_eq hm4) hacc
    have hpreRC := randCps_det_pre (((k1.trans k2).trans k3).trans k4) hDrawRC
    -- For every seed `z`: run `ADDI x20`, `JAL x1 BABAI`, `sub_babai_at`, and `tf_store_entry_at` deterministically!
    have hStepPost : ∀ z : Fin 6 → Word,
        ∃ (tA : State) (stA cyA : Nat) (w4LA : W4Cell → Prop) (w4CA : W4Cell → Int) (w4WA : W4Word → Word),
          Cps (w4Image w4 esc) regs4 (nextDraw z) tA stA cyA ∧
          stA ≤ w4BabaiCap w4 maxDim + 150 ∧ cyA ≤ w4BabaiCap w4 maxDim + 150 ∧
          tA.pc = pcAt IDX_W4_TF_LOOP ∧
          W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat tA
            live w3Live w4LA cells w3Cells w4CA words w3Words w4WA ∧
          W4PrepState w4 esc bMat mStar hm1 hmk w4LA w4CA w4WA pAlloc eAlloc muInt ∧
          w4WA ⟨.w4ZRaw, 6⟩ = BitVec.ofNat 64 (idx + 1) ∧
          TableMatches w4 pAlloc eAlloc muInt w4WA (idx + 1) (fun j => if j = idx then z else arr j) := fun z => by
      obtain ⟨pcD, hrD, cfD, rD⟩ := hDrawSpec z
      have hD29 := (rD .x29 (by decide)).trans h4_29
      have hD30 := (rD .x30 (by decide)).trans h4_30
      obtain ⟨s5, k5, pc5, m5, r5_20, r5⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_TF_LOOP; omega)
        .x20 .x0 (by decide) 0 (codeSlice_head c4) (nextDraw z) pcD
      obtain ⟨s6, k6, pc6, m6, r6_1, r6⟩ := ex_jal_x1 (regions := regs4) (caller := 11546) (tgt := IDX_W4_BABAI_SUB) (by decide)
        (by unfold IDX_W4_BABAI_SUB; omega) (by simpa only [IDX_W4_TF_LOOP, Nat.reduceAdd] using codeSlice_head c5) s5 (by simpa only [IDX_W4_TF_LOOP, Nat.add_assoc, Nat.reduceAdd] using pc5)
      have hm6 : s6.mem = (nextDraw z).mem := m6.trans m5
      have hcf6 : ControlFrame s0 s6 (bkzHeap p k a b) := fun slot hsl =>
        (congrFun hm6 _).trans ((cfD slot hsl).trans (congrFun hm4 _))
      have core6 := core0.of_w4_step ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans hD29))
        ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide)).trans hD30)) hcf6 (hrD.of_mem_eq hm6)
      obtain ⟨s7, st7, cy7, w4L7, w4C7, w4W7, k7, hst7, hcy7, pc7, core7, prep7, hW7, _, _, hKey7⟩ :=
        sub_babai_at hs bp hkp hp hm1 hmk (retIdx := IDX_W4_TF_LOOP + 25) (by unfold IDX_W4_TF_LOOP; omega)
          z 0 (Or.inl rfl) core6 (w4PrepState_of_words_eq prep0 rfl rfl (fun _ => rfl) (fun _ => rfl))
          (fun u => by fin_cases u <;> rfl) pc6 (by simpa only [IDX_W4_TF_LOOP, Nat.reduceAdd] using r6_1)
          (by rw [r6 .x20 (by decide), r5_20, MachineState.getReg_x0]; decide)
      have hZ6_7 : w4W7 ⟨.w4ZRaw, 6⟩ = BitVec.ofNat 64 idx :=
        (hW7 _ (by decide) (fun _ hu h => by cases h; omega) (fun _ _ h => by cases h)).trans hIdxW
      have hSeed7 : ∀ u : Fin 6, w4W7 ⟨.w4QueryBuf, 5 + u.val⟩ = z u := fun u =>
        (hW7 _ (by intro h; cases h) (fun _ _ h => by cases h) (fun _ hu h => by cases h; omega)).trans (by fin_cases u <;> rfl)
      obtain ⟨tA, w4WA, kA, pcA, coreA, hZ6A, hKeyA, hSeedA, hKeepA⟩ :=
        tf_store_entry_at hs bp hkp hp hm1 hmk idx hidxLt z core7 hZ6_7 hKey7 hSeed7 pc7
      refine ⟨tA, 1 + 1 + st7 + 140, 1 + 1 + cy7 + 140, w4L7, w4C7, w4WA,
        ((k5.trans k6).trans k7).trans kA, by omega, by omega, pcA, coreA,
        w4PrepState_of_words_eq prep7 (hKeepA _ (by decide) (fun _ _ h => by cases h))
          (hKeepA _ (by decide) (fun _ _ h => by cases h))
          (fun u => hKeepA _ (by intro h; cases h) (fun _ _ h => by cases h))
          (fun u => hKeepA _ (by intro h; cases h) (fun _ _ h => by cases h)),
        hZ6A, fun j hj => ?_⟩
      by_cases hje : j = idx
      · subst hje; simp only [↓reduceIte]; exact ⟨hKeyA, hSeedA⟩
      · dsimp only; rw [ite_eq_right hje]
        have hltj : j < idx := by omega
        constructor
        · intro u
          have h1 := hKeepA ⟨.w4Table, 16 * j + u.val⟩ (by intro h; cases h) (fun v hv h => by injection h with _ h'; omega)
          have h2 := hW7 ⟨.w4Table, 16 * j + u.val⟩ (by intro h; cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
          exact h1.trans (h2.trans ((hTbl j hltj).1 u))
        · intro u
          have h1 := hKeepA ⟨.w4Table, 16 * j + 5 + u.val⟩ (by intro h; cases h) (fun v hv h => by injection h with _ h'; omega)
          have h2 := hW7 ⟨.w4Table, 16 * j + 5 + u.val⟩ (by intro h; cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
          exact h1.trans (h2.trans ((hTbl j hltj).2 u))
    -- Use `Classical.choose` to extract the deterministic post-draw map & compose with `ih` via `randCps_replicate_cons`!
    let postOf : (Fin 6 → Word) → State × Nat × Nat := fun z =>
      ((hStepPost z).choose, (hStepPost z).choose_spec.choose, (hStepPost z).choose_spec.choose_spec.choose)
    have hPostRC := randCps_det_post hpreRC (post := postOf) (fun z _ =>
      let hsp := (hStepPost z).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      ⟨hsp.1, hsp.2.1, hsp.2.2.1⟩)
    have hRest : ∀ z : Fin 6 → Word,
        ∃ (runR : List (Fin 6 → Word) → State × Nat × Nat),
          RandCps (w4Image w4 esc) regs4 (postOf z).1 (runR <$> (drawSeed6 w4.eBits).replicate rem')
            (rem' * w4TableFillIterCap w4 maxDim + 25) (rem' * w4TableFillIterCap w4 maxDim + 25) ∧
          ∀ rest ∈ support ((drawSeed6 w4.eBits).replicate rem'),
            let t := (runR rest).1
            ∃ w4Live' w4Cells' w4Words',
              t.pc = pcAt IDX_W4_BITONIC ∧
              W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
                live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
              W4PrepState w4 esc bMat mStar hm1 hmk w4Live' w4Cells' w4Words' pAlloc eAlloc muInt ∧
              TableMatches w4 pAlloc eAlloc muInt w4Words' (2 ^ w4.mLog2)
                (fun j => if j < idx + 1 then (if j = idx then z else arr j) else rest.getD (j - (idx + 1)) (fun _ => 0#64)) := fun z =>
      let hsp := (hStepPost z).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      ih (idx + 1) (fun j => if j = idx then z else arr j) (postOf z).1
        live w3Live _ cells w3Cells _ words w3Words _ (by omega) hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.1
        hsp.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2
    let run2 : (Fin 6 → Word) → List (Fin 6 → Word) → State × Nat × Nat := fun z => (hRest z).choose
    have hCons := randCps_replicate_cons hPostRC (run2 := run2) (fun z _ => (hRest z).choose_spec.1)
    have hcapEq : (9 + 11 + bs3 + 1 + 139 + (w4BabaiCap w4 maxDim + 150)) + (rem' * w4TableFillIterCap w4 maxDim + 25) ≤
        (rem' + 1) * w4TableFillIterCap w4 maxDim + 25 := by
      unfold w4TableFillIterCap
      have hmul : (rem' + 1) * (w4BabaiCap w4 maxDim + 320) = rem' * (w4BabaiCap w4 maxDim + 320) + (w4BabaiCap w4 maxDim + 320) := by ring
      omega
    refine ⟨_, randCps_weaken hCons hcapEq hcapEq, fun zs hzs => ?_⟩
    rcases zs with _ | ⟨z, rest⟩
    · have hlen := (mem_support_replicate _ _ hzs).1; simp at hlen
    · have hmem : z ∈ support (drawSeed6 w4.eBits) ∧ rest ∈ support ((drawSeed6 w4.eBits).replicate rem') := by
        simp only [OracleComp.replicate, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hzs
        rcases hzs with ⟨z', hz', rest', hrest', heq⟩
        injection heq with h1 h2; subst h1; subst h2; exact ⟨hz', hrest'⟩
      obtain ⟨w4L', w4C', w4W', pc', core', prep', hTbl'⟩ := (hRest z).choose_spec.2 rest hmem.2
      refine ⟨w4L', w4C', w4W', pc', core', prep', fun j hj => ?_⟩
      have h1 := hTbl' j hj
      have hfe : (if j < idx + 1 then (if j = idx then z else arr j) else rest.getD (j - (idx + 1)) (fun _ => 0#64)) =
          (if j < idx then arr j else (z :: rest).getD (j - idx) (fun _ => 0#64)) := by
        by_cases hlt' : j < idx
        · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left hlt']
        · by_cases heq : j = idx
          · subst heq; simp
          · rw [ite_eq_right (by omega), ite_eq_right hlt', show j - idx = (j - (idx + 1)) + 1 by omega]; rfl
      simpa only [hfe] using h1

/-- Master Table Fill Theorem (`IDX_W4_TABLE_FILL → IDX_W4_BITONIC`). -/
theorem blkW4_table_fill_at {maxDim S a b p k mStar : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (bp : W4BabaiParams w4 esc)
    (hkp : k ≤ p) (hp : p ≤ maxDim) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    {pAlloc eAlloc : Fin mStar → Nat} {muInt : Fin mStar → Fin mStar → Int}
    {s0 : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core0 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s0
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (prep0 : W4PrepState w4 esc bMat mStar hm1 hmk w4Live w4Cells w4Words pAlloc eAlloc muInt)
    (hpc0 : s0.pc = pcAt IDX_W4_TABLE_FILL) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    ∃ (run : List (Fin 6 → Word) → State × Nat × Nat),
      RandCps (w4Image w4 esc) regs4 s0 (run <$> (drawSeed6 w4.eBits).replicate (2 ^ w4.mLog2))
        (w4TableFillCap w4 maxDim) (w4TableFillCap w4 maxDim) ∧
      ∀ tbl ∈ support ((drawSeed6 w4.eBits).replicate (2 ^ w4.mLog2)),
        let t := (run tbl).1
        ∃ w4Live' w4Cells' w4Words',
          t.pc = pcAt IDX_W4_BITONIC ∧
          W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
            live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
          W4PrepState w4 esc bMat mStar hm1 hmk w4Live' w4Cells' w4Words' pAlloc eAlloc muInt ∧
          TableMatches w4 pAlloc eAlloc muInt w4Words' (2 ^ w4.mLog2) (fun j => tbl.getD j (fun _ => 0#64)) := by
  intro regs4
  have pp := bp.prep; have hacc := hs.w4Access hkp hp; have hw3 := hs.w3_on
  have hvZ6 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 6 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 6 (by change 6 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have hseg := (w4Segs_TABLE_FILL w4 esc hw3).seg_TABLE_FILL
  unfold segW4_TABLE_FILL at hseg
  obtain ⟨c0, _⟩ := codeSlice_w4Seq_cons hseg
  obtain ⟨s1, k1, pc1, hr1, cf1, r1⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_TABLE_FILL; omega)
    .x0 (by decide) .w4ZRaw 6 (by change 6 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ6
    (by simpa [W4WordKind.toRegion] using c0) s0 hpc0 core0.w3.reg29 core0.realizes hacc
  let w4W1 : W4Word → Word := fun x => if x = ⟨.w4ZRaw, 6⟩ then s0.getReg .x0 else w4Words x
  have core1 := core0.of_w4_step ((r1 .x29 (by decide)).trans core0.w3.reg29) ((r1 .x30 (by decide)).trans core0.w3.reg30) cf1 hr1
  have prep1 := w4PrepState_of_words_eq (w4W2 := w4W1) prep0 (by simp [w4W1]) (by simp [w4W1]) (fun _ => by simp [w4W1]) (fun _ => by simp [w4W1])
  obtain ⟨run, hRC, hSpec⟩ := tf_loop_at hs bp hkp hp hm1 hmk (2 ^ w4.mLog2) 0 (fun _ _ => 0#64) s1
    live w3Live w4Live cells w3Cells w4Cells words w3Words w4W1 (Nat.zero_add _)
    (by simpa only [IDX_W4_TABLE_FILL, IDX_W4_TF_LOOP] using pc1) core1 prep1
    (by simp [w4W1, MachineState.getReg_x0]) (fun _ h => by omega)
  have hFull := randCps_det_pre k1 hRC
  refine ⟨_, randCps_weaken hFull (by unfold w4TableFillCap; omega) (by unfold w4TableFillCap; omega), fun tbl htbl => ?_⟩
  obtain ⟨w4L', w4C', w4W', pc', core', prep', hTbl'⟩ := hSpec tbl htbl
  exact ⟨w4L', w4C', w4W', pc', core', prep', fun j hj => by simpa using hTbl' j hj⟩

/-! ## Section 3: In-Place Knuth Bitonic Sort (`blkW4_BITONIC → IDX_W4_ADJ_SCAN`) -/

def w4BitonicAdjCap (w4 : W4Config) : Nat :=
  w4.mLog2 * (w4.mLog2 * (2 ^ w4.mLog2 * 140 + 10) + 12) + 2 ^ w4.mLog2 * 90 + 300

/-- Single 5-word key comparator (`IDX_W4_BIT_I_LOOP + 26 → IDX_W4_BIT_CMP_DONE`), sets `x12 = key5Cmp`. -/
private theorem bit_cmp5_at {w4 : W4Config} {esc : W4EscParams} {regions : Option MemoryRegions} {heap i l : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hw3 : w4.bkzCfg.w3Mode = true) (hi : i < 2 ^ w4.mLog2) (hl : l < 2 ^ w4.mLog2)
    (keyI keyL : Fin 5 → Word) (s0 : State)
    (hpc0 : s0.pc = pcAt (IDX_W4_BIT_I_LOOP + 26))
    (h10 : s0.getReg .x10 = BitVec.ofNat 64 (heap + W4Region.w4Table.base w4 + 128 * i))
    (h11 : s0.getReg .x11 = BitVec.ofNat 64 (heap + W4Region.w4Table.base w4 + 128 * l))
    (h12 : s0.getReg .x12 = 0#64)
    (hKI : ∀ u : Fin 5, w4Words ⟨.w4Table, 16 * i + u.val⟩ = keyI u)
    (hKL : ∀ u : Fin 5, w4Words ⟨.w4Table, 16 * l + u.val⟩ = keyL u)
    (realizes : W4Realizes w4 s0 heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 (w4Image w4 esc) regions heap) :
    ∃ t st, Cps (w4Image w4 esc) regions s0 t st st ∧ st ≤ 42 ∧
      t.pc = pcAt IDX_W4_BIT_CMP_DONE ∧ t.mem = s0.mem ∧
      t.getReg .x12 = BitVec.ofNat 64 (key5Cmp keyI keyL) ∧
      (∀ r, r ∉ [.x12, .x13, .x14, .x31] → t.getReg r = s0.getReg r) := by
  have sl := w4Segs_BITONIC w4 esc hw3
  -- Helper for one word comparison block (9 instructions: LD x13, LD x14, BNE/JAL nextIdx, SLTU/BEQ/JAL LT, ADDI 2, JAL DONE):
  have hltSeg := sl.seg_BIT_CMP_LT; unfold segW4_BIT_CMP_LT at hltSeg
  obtain ⟨lt0, _⟩ := codeSlice_w4Seq_cons hltSeg
  have hnext0 := sl.seg_BIT_CMP_NEXT_0; unfold segW4_BIT_CMP_NEXT_0 at hnext0
  obtain ⟨n0_0, _⟩ := codeSlice_w4Seq_cons hnext0
  have wordStep : ∀ (off nextIdx : Nat) (u : Fin 5) (sA : State),
      off + 10 < 2 ^ 18 → nextIdx < 2 ^ 18 →
      CodeSlice (w4Image w4 esc) off (w4Seq [
        [.LD .x13 .x10 (BitVec.ofNat 12 (8 * u.val))],
        [.LD .x14 .x11 (BitVec.ofNat 12 (8 * u.val))],
        [.BNE .x13 .x14 8, .JAL .x0 (jalOff (off + 3) nextIdx)],
        [.SLTU .x31 .x13 .x14, .BEQ .x31 .x0 8, .JAL .x0 (jalOff (off + 6) IDX_W4_BIT_CMP_LT)],
        [.ADDI .x12 .x0 2],
        [.JAL .x0 (jalOff (off + 8) IDX_W4_BIT_CMP_DONE)]]) →
      sA.pc = pcAt off → sA.mem = s0.mem →
      sA.getReg .x10 = BitVec.ofNat 64 (heap + W4Region.w4Table.base w4 + 128 * i) →
      sA.getReg .x11 = BitVec.ofNat 64 (heap + W4Region.w4Table.base w4 + 128 * l) →
      sA.getReg .x12 = 0#64 →
      (keyI u = keyL u → ∃ sB stB, Cps (w4Image w4 esc) regions sA sB stB stB ∧ stB ≤ 4 ∧
        sB.pc = pcAt nextIdx ∧ sB.mem = s0.mem ∧ sB.getReg .x12 = 0#64 ∧
        (∀ r, r ∉ [.x12, .x13, .x14, .x31] → sB.getReg r = sA.getReg r)) ∧
      (keyI u ≠ keyL u → ∃ sB stB, Cps (w4Image w4 esc) regions sA sB stB stB ∧ stB ≤ 10 ∧
        sB.pc = pcAt IDX_W4_BIT_CMP_DONE ∧ sB.mem = s0.mem ∧
        sB.getReg .x12 = BitVec.ofNat 64 (if (keyI u).toNat < (keyL u).toNat then 1 else 2) ∧
        (∀ r, r ∉ [.x12, .x13, .x14, .x31] → sB.getReg r = sA.getReg r)) := by
    intro off nextIdx u sA hob hnb hcs hpcA hmA h10A h11A h12A
    obtain ⟨w0, h⟩ := codeSlice_w4Seq_cons hcs; obtain ⟨w1, h⟩ := codeSlice_w4Seq_cons h
    obtain ⟨w2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨w3, h⟩ := codeSlice_w4Seq_cons h
    obtain ⟨w4', h⟩ := codeSlice_w4Seq_cons h; obtain ⟨w5, _⟩ := codeSlice_w4Seq_cons h
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at w1 w2 w3 w4' w5
    obtain ⟨a1, ka1, pca1, ma1, ra1_13, ra1⟩ := ex_w4_ld_tbl_word (by omega) .x13 .x10 (by decide) hi (by omega)
      (codeSlice_head w0) sA hpcA h10A (realizes.of_mem_eq hmA) acc
    obtain ⟨a2, ka2, pca2, ma2, ra2_14, ra2⟩ := ex_w4_ld_tbl_word (by omega) .x14 .x11 (by decide) hl (by omega)
      (codeSlice_head w1) a1 pca1 ((ra1 .x11 (by decide)).trans h11A) (realizes.of_mem_eq (ma1.trans hmA)) acc
    obtain ⟨a3, bsa3, ka3, hbsa3, pca3, ma3, ra3⟩ := ex_bne_jal (regions := regions) (by omega) hnb
      .x13 .x14 (codeSlice_head w2) (codeSlice_head (codeSlice_tail w2)) a2 pca2
    have h2_13 : a2.getReg .x13 = keyI u := (ra2 .x13 (by decide)).trans (ra1_13.trans (hKI u))
    have h2_14 : a2.getReg .x14 = keyL u := ra2_14.trans (hKL u)
    have hma3 : a3.mem = s0.mem := ma3.trans (ma2.trans (ma1.trans hmA))
    have hpres3 : ∀ r, r ∉ [.x12, .x13, .x14, .x31] → a3.getReg r = sA.getReg r := fun r hr =>
      (ra3 r).trans ((ra2 r (fun h => hr (by subst h; decide))).trans (ra1 r (fun h => hr (by subst h; decide))))
    constructor
    · intro heq
      rw [ite_eq_right (not_not.mpr (h2_13.trans (heq.trans h2_14.symm)))] at pca3
      exact ⟨a3, 1 + 1 + bsa3, (ka1.trans ka2).trans ka3, by omega, pca3, hma3,
        (ra3 .x12).trans ((ra2 .x12 (by decide)).trans ((ra1 .x12 (by decide)).trans h12A)), hpres3⟩
    · intro hne
      have hne' : a2.getReg .x13 ≠ a2.getReg .x14 := by rw [h2_13, h2_14]; exact hne
      rw [ite_eq_left hne'] at pca3
      obtain ⟨a4, bsa4, ka4, hbsa4, pca4, ma4, ra4⟩ := ex_sltu_beq_jal (regions := regions) (by omega)
        (by unfold IDX_W4_BIT_CMP_LT; omega) .x13 .x14
        (codeSlice_head w3) (codeSlice_head (codeSlice_tail w3)) (codeSlice_head (codeSlice_tail (codeSlice_tail w3))) a3 pca3
      have h3_13 : a3.getReg .x13 = keyI u := (ra3 .x13).trans h2_13
      have h3_14 : a3.getReg .x14 = keyL u := (ra3 .x14).trans h2_14
      by_cases hlt : (keyI u).toNat < (keyL u).toNat
      · rw [ite_eq_left (by rw [h3_13, h3_14]; exact hlt)] at pca4
        obtain ⟨a5, ka5, pca5, ma5, ra5_12, ra5⟩ := ex_addi (regions := regions) (by unfold IDX_W4_BIT_CMP_LT; omega)
          .x12 .x0 (by decide) 1 (codeSlice_head lt0) a4 pca4
        refine ⟨a5, _, (((ka1.trans ka2).trans ka3).trans ka4).trans ka5, by omega,
          by simpa only [IDX_W4_BIT_CMP_LT, IDX_W4_BIT_CMP_DONE] using pca5,
          ma5.trans (ma4.trans hma3), by rw [ite_eq_left hlt, ra5_12, MachineState.getReg_x0]; decide,
          fun r hr => (ra5 r (fun h => hr (by subst h; decide))).trans ((ra4 r (fun h => hr (by subst h; decide))).trans (hpres3 r hr))⟩
      · rw [ite_eq_right (by rw [h3_13, h3_14]; exact hlt)] at pca4
        obtain ⟨a5, ka5, pca5, ma5, ra5_12, ra5⟩ := ex_addi (regions := regions) (by omega)
          .x12 .x0 (by decide) 2 (codeSlice_head w4') a4 pca4
        obtain ⟨a6, ka6, pca6, ma6, ra6⟩ := ex_jal_x0 (regions := regions) (by omega)
          (by unfold IDX_W4_BIT_CMP_DONE; omega) (codeSlice_head w5) a5 pca5
        refine ⟨a6, _, ((((ka1.trans ka2).trans ka3).trans ka4).trans ka5).trans ka6, by omega,
          pca6, ma6.trans (ma5.trans (ma4.trans hma3)),
          by rw [ite_eq_right hlt, ra6 .x12, ra5_12, MachineState.getReg_x0]; decide,
          fun r hr => (ra6 r).trans ((ra5 r (fun h => hr (by subst h; decide))).trans ((ra4 r (fun h => hr (by subst h; decide))).trans (hpres3 r hr)))⟩
  -- Unpack word 4 slice from `seg_BIT_I_LOOP`:
  have hbi := sl.seg_BIT_I_LOOP; unfold segW4_BIT_I_LOOP at hbi
  obtain ⟨_, h⟩ := codeSlice_w4Seq_cons hbi; obtain ⟨_, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨_, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨_, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨_, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨_, h⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LoadTblPtr, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at h
  unfold key5Cmp
  have h4 := wordStep (IDX_W4_BIT_I_LOOP + 26) IDX_W4_BIT_CMP_NEXT_4 ⟨4, by decide⟩ s0
    (by unfold IDX_W4_BIT_I_LOOP; omega) (by unfold IDX_W4_BIT_CMP_NEXT_4; omega)
    (by unfold IDX_W4_BIT_I_LOOP at h ⊢; exact h) hpc0 rfl h10 h11 h12
  by_cases e4 : keyI 4 ≠ keyL 4
  · rw [ite_eq_left e4]; obtain ⟨t, st, c, hst, pc, m, r12, ro⟩ := h4.2 e4; exact ⟨t, st, c, by omega, pc, m, r12, ro⟩
  · push Not at e4; rw [ite_eq_right (not_not.mpr e4)]
    obtain ⟨s1, st1, k1, hst1, pc1, m1, r1_12, r1⟩ := h4.1 e4
    have h3 := wordStep IDX_W4_BIT_CMP_NEXT_4 IDX_W4_BIT_CMP_NEXT_3 ⟨3, by decide⟩ s1
      (by unfold IDX_W4_BIT_CMP_NEXT_4; omega) (by unfold IDX_W4_BIT_CMP_NEXT_3; omega)
      sl.seg_BIT_CMP_NEXT_4
      pc1 m1 ((r1 .x10 (by decide)).trans h10) ((r1 .x11 (by decide)).trans h11) r1_12
    by_cases e3 : keyI 3 ≠ keyL 3
    · rw [ite_eq_left e3]; obtain ⟨t, st, c, hst, pc, m, r12, ro⟩ := h3.2 e3
      exact ⟨t, _, k1.trans c, by omega, pc, m, r12, fun r hr => (ro r hr).trans (r1 r hr)⟩
    · push Not at e3; rw [ite_eq_right (not_not.mpr e3)]
      obtain ⟨s2, st2, k2, hst2, pc2, m2, r2_12, r2⟩ := h3.1 e3
      have h2 := wordStep IDX_W4_BIT_CMP_NEXT_3 IDX_W4_BIT_CMP_NEXT_2 ⟨2, by decide⟩ s2
        (by unfold IDX_W4_BIT_CMP_NEXT_3; omega) (by unfold IDX_W4_BIT_CMP_NEXT_2; omega)
        sl.seg_BIT_CMP_NEXT_3
        pc2 m2 ((r2 .x10 (by decide)).trans ((r1 .x10 (by decide)).trans h10))
        ((r2 .x11 (by decide)).trans ((r1 .x11 (by decide)).trans h11)) r2_12
      by_cases e2 : keyI 2 ≠ keyL 2
      · rw [ite_eq_left e2]; obtain ⟨t, st, c, hst, pc, m, r12, ro⟩ := h2.2 e2
        exact ⟨t, _, (k1.trans k2).trans c, by omega, pc, m, r12, fun r hr => (ro r hr).trans ((r2 r hr).trans (r1 r hr))⟩
      · push Not at e2; rw [ite_eq_right (not_not.mpr e2)]
        obtain ⟨s3, st3, k3, hst3, pc3, m3, r3_12, r3⟩ := h2.1 e2
        have h1 := wordStep IDX_W4_BIT_CMP_NEXT_2 IDX_W4_BIT_CMP_NEXT_1 ⟨1, by decide⟩ s3
          (by unfold IDX_W4_BIT_CMP_NEXT_2; omega) (by unfold IDX_W4_BIT_CMP_NEXT_1; omega)
          sl.seg_BIT_CMP_NEXT_2
          pc3 m3 ((r3 .x10 (by decide)).trans ((r2 .x10 (by decide)).trans ((r1 .x10 (by decide)).trans h10)))
          ((r3 .x11 (by decide)).trans ((r2 .x11 (by decide)).trans ((r1 .x11 (by decide)).trans h11))) r3_12
        by_cases e1 : keyI 1 ≠ keyL 1
        · rw [ite_eq_left e1]; obtain ⟨t, st, c, hst, pc, m, r12, ro⟩ := h1.2 e1
          exact ⟨t, _, ((k1.trans k2).trans k3).trans c, by omega, pc, m, r12,
            fun r hr => (ro r hr).trans ((r3 r hr).trans ((r2 r hr).trans (r1 r hr)))⟩
        · push Not at e1; rw [ite_eq_right (not_not.mpr e1)]
          obtain ⟨s4, st4, k4, hst4, pc4, m4, r4_12, r4⟩ := h1.1 e1
          have h0 := wordStep IDX_W4_BIT_CMP_NEXT_1 IDX_W4_BIT_CMP_NEXT_0 ⟨0, by decide⟩ s4
            (by unfold IDX_W4_BIT_CMP_NEXT_1; omega) (by unfold IDX_W4_BIT_CMP_NEXT_0; omega)
            sl.seg_BIT_CMP_NEXT_1
            pc4 m4 ((r4 .x10 (by decide)).trans ((r3 .x10 (by decide)).trans ((r2 .x10 (by decide)).trans ((r1 .x10 (by decide)).trans h10))))
            ((r4 .x11 (by decide)).trans ((r3 .x11 (by decide)).trans ((r2 .x11 (by decide)).trans ((r1 .x11 (by decide)).trans h11)))) r4_12
          by_cases e0 : keyI 0 ≠ keyL 0
          · rw [ite_eq_left e0]; obtain ⟨t, st, c, hst, pc, m, r12, ro⟩ := h0.2 e0
            exact ⟨t, _, (((k1.trans k2).trans k3).trans k4).trans c, by omega, pc, m, r12,
              fun r hr => (ro r hr).trans ((r4 r hr).trans ((r3 r hr).trans ((r2 r hr).trans (r1 r hr))))⟩
          · push Not at e0; rw [ite_eq_right (not_not.mpr e0)]
            obtain ⟨s5, st5, k5, hst5, pc5, m5, r5_12, r5⟩ := h0.1 e0
            obtain ⟨s6, k6, pc6, m6, r6⟩ := ex_jal_x0 (regions := regions) (by unfold IDX_W4_BIT_CMP_NEXT_0; omega)
              (by unfold IDX_W4_BIT_CMP_DONE; omega) (codeSlice_head n0_0) s5 pc5
            exact ⟨s6, _, ((((k1.trans k2).trans k3).trans k4).trans k5).trans k6, by omega, pc6, m6.trans m5,
              (r6 .x12).trans r5_12, fun r hr => (r6 r).trans ((r5 r hr).trans ((r4 r hr).trans ((r3 r hr).trans ((r2 r hr).trans (r1 r hr)))))⟩

/-- Swaps 11 words `0..10` between table entries `i` and `l` (`IDX_W4_BIT_DO_SWAP → IDX_W4_BIT_I_NEXT`, `44` cycles). -/
private theorem bit_swap11_at {w4 : W4Config} {esc : W4EscParams} {regions : Option MemoryRegions} {heap i l : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hw3 : w4.bkzCfg.w3Mode = true) (hi : i < 2 ^ w4.mLog2) (hl : l < 2 ^ w4.mLog2) (hne : i ≠ l)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W4_BIT_DO_SWAP)
    (h10 : s0.getReg .x10 = BitVec.ofNat 64 (heap + W4Region.w4Table.base w4 + 128 * i))
    (h11 : s0.getReg .x11 = BitVec.ofNat 64 (heap + W4Region.w4Table.base w4 + 128 * l))
    (realizes : W4Realizes w4 s0 heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 (w4Image w4 esc) regions heap) :
    ∃ t w4Words', Cps (w4Image w4 esc) regions s0 t 44 44 ∧ t.pc = pcAt IDX_W4_BIT_I_NEXT ∧
      W4Realizes w4 t heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words' ∧
      ControlFrame s0 t heap ∧
      (∀ u < 11, w4Words' ⟨.w4Table, 16 * i + u⟩ = w4Words ⟨.w4Table, 16 * l + u⟩ ∧
                 w4Words' ⟨.w4Table, 16 * l + u⟩ = w4Words ⟨.w4Table, 16 * i + u⟩) ∧
      (∀ w : W4Word, (∀ u < 11, w ≠ ⟨.w4Table, 16 * i + u⟩ ∧ w ≠ ⟨.w4Table, 16 * l + u⟩) → w4Words' w = w4Words w) ∧
      (∀ r, r ≠ .x13 → r ≠ .x14 → t.getReg r = s0.getReg r) := by
  have hneq : ∀ u v : Nat, u < 11 → v < 11 → 16 * i + u ≠ 16 * l + v := fun u v hu hv => by omega
  have hneqI : ∀ u v : Nat, u ≠ v → 16 * i + u ≠ 16 * i + v := fun _ _ h => by omega
  have hneqL : ∀ u v : Nat, u ≠ v → 16 * l + u ≠ 16 * l + v := fun _ _ h => by omega
  have swap1 : ∀ (off u : Nat) (vi vl : Word) (sA : State) (w4WA : W4Word → Word),
      off + 4 < 2 ^ 40 → u < 11 →
      CodeSlice (w4Image w4 esc) off [.LD .x13 .x10 (BitVec.ofNat 12 (8 * u))] →
      CodeSlice (w4Image w4 esc) (off + 1) [.LD .x14 .x11 (BitVec.ofNat 12 (8 * u))] →
      CodeSlice (w4Image w4 esc) (off + 2) [.SD .x10 .x14 (BitVec.ofNat 12 (8 * u))] →
      CodeSlice (w4Image w4 esc) (off + 3) [.SD .x11 .x13 (BitVec.ofNat 12 (8 * u))] →
      sA.pc = pcAt off →
      sA.getReg .x10 = BitVec.ofNat 64 (heap + W4Region.w4Table.base w4 + 128 * i) →
      sA.getReg .x11 = BitVec.ofNat 64 (heap + W4Region.w4Table.base w4 + 128 * l) →
      W4Realizes w4 sA heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4WA →
      w4WA ⟨.w4Table, 16 * i + u⟩ = vi → w4WA ⟨.w4Table, 16 * l + u⟩ = vl →
      ∃ sB w4WB, Cps (w4Image w4 esc) regions sA sB 4 4 ∧ sB.pc = pcAt (off + 4) ∧
        W4Realizes w4 sB heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4WB ∧
        w4WB ⟨.w4Table, 16 * i + u⟩ = vl ∧ w4WB ⟨.w4Table, 16 * l + u⟩ = vi ∧
        (∀ x : W4Word, x ≠ ⟨.w4Table, 16 * i + u⟩ → x ≠ ⟨.w4Table, 16 * l + u⟩ → w4WB x = w4WA x) ∧
        ControlFrame sA sB heap ∧ (∀ r, r ≠ .x13 → r ≠ .x14 → sB.getReg r = sA.getReg r) := by
    intro off u vi vl sA w4WA hob hu d0 d1 d2 d3 hpcA h10A h11A hrA hvi hvl
    obtain ⟨a1, ka1, pca1, ma1, ra1_13, ra1⟩ := ex_w4_ld_tbl_word (by omega) .x13 .x10 (by decide) hi (by omega) (codeSlice_head d0) sA hpcA h10A hrA acc
    obtain ⟨a2, ka2, pca2, ma2, ra2_14, ra2⟩ := ex_w4_ld_tbl_word (by omega) .x14 .x11 (by decide) hl (by omega) (codeSlice_head d1) a1 pca1 ((ra1 .x11 (by decide)).trans h11A) (hrA.of_mem_eq ma1) acc
    obtain ⟨a3, ka3, pca3, hra3, cfa3, ra3⟩ := ex_w4_sd_tbl_word (by omega) .x10 .x14 hi (by omega) (codeSlice_head d2) a2 pca2 ((ra2 .x10 (by decide)).trans ((ra1 .x10 (by decide)).trans h10A)) (hrA.of_mem_eq (ma2.trans ma1)) acc
    obtain ⟨a4, ka4, pca4, hra4, cfa4, ra4⟩ := ex_w4_sd_tbl_word (by omega) .x11 .x13 hl (by omega) (codeSlice_head d3) a3 pca3 ((ra3 .x11).trans ((ra2 .x11 (by decide)).trans ((ra1 .x11 (by decide)).trans h11A))) hra3 acc
    rw [ra3 .x13, ra2 .x13 (by decide), ra1_13, ra2_14, hvi, hvl] at hra4
    have hneUL : (⟨.w4Table, 16 * i + u⟩ : W4Word) ≠ ⟨.w4Table, 16 * l + u⟩ := fun h => hneq u u hu hu (by injection h)
    refine ⟨a4, _, ((ka1.trans ka2).trans ka3).trans ka4, by simpa [Nat.add_assoc] using pca4, hra4,
      by simp [hneUL], by simp, fun x hxi hxl => by simp [hxi, hxl],
      fun slot hsl => (cfa4 slot hsl).trans ((cfa3 slot hsl).trans (congrFun (ma2.trans ma1) _)),
      fun r hr1 hr2 => (ra4 r).trans ((ra3 r).trans ((ra2 r hr2).trans (ra1 r hr1)))⟩
  have hseg := (w4Segs_BITONIC w4 esc hw3).seg_BIT_DO_SWAP; unfold segW4_BIT_DO_SWAP at hseg
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hseg; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c5, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c9, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c10, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c11, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c12, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c13, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c14, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c15, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c16, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c17, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c18, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c19, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c20, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c21, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c22, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c23, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c24, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c25, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c26, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c27, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c28, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c29, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c30, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c31, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c32, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c33, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c34, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c35, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c36, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c37, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c38, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c39, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c40, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c41, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c42, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c43, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33 c34 c35 c36 c37 c38 c39 c40 c41 c42 c43
  have hneW : ∀ u v : Nat, u < 11 → v < 11 → (⟨.w4Table, 16 * i + u⟩ : W4Word) ≠ ⟨.w4Table, 16 * l + v⟩ :=
    fun u v hu hv h => hneq u v hu hv (by injection h)
  have hneW' : ∀ u v : Nat, u < 11 → v < 11 → (⟨.w4Table, 16 * l + u⟩ : W4Word) ≠ ⟨.w4Table, 16 * i + v⟩ :=
    fun u v hu hv h => (hneW v u hv hu) h.symm
  have hneWI : ∀ u v : Nat, u ≠ v → (⟨.w4Table, 16 * i + u⟩ : W4Word) ≠ ⟨.w4Table, 16 * i + v⟩ :=
    fun u v hne' h => hneqI u v hne' (by injection h)
  have hneWL : ∀ u v : Nat, u ≠ v → (⟨.w4Table, 16 * l + u⟩ : W4Word) ≠ ⟨.w4Table, 16 * l + v⟩ :=
    fun u v hne' h => hneqL u v hne' (by injection h)
  obtain ⟨p0, w0, kp0, pcp0, hr0, hei0, hel0, ho0, cf0, rp0⟩ := swap1 IDX_W4_BIT_DO_SWAP 0 (w4Words ⟨.w4Table, 16 * i + 0⟩) (w4Words ⟨.w4Table, 16 * l + 0⟩) s0 w4Words (by unfold IDX_W4_BIT_DO_SWAP; omega) (by decide) c0 c1 c2 c3 hpc0 h10 h11 realizes rfl rfl
  obtain ⟨p1, w1, kp1, pcp1, hr1, hei1, hel1, ho1, cf1, rp1⟩ := swap1 (IDX_W4_BIT_DO_SWAP + 4) 1 (w4Words ⟨.w4Table, 16 * i + 1⟩) (w4Words ⟨.w4Table, 16 * l + 1⟩) p0 w0 (by unfold IDX_W4_BIT_DO_SWAP; omega) (by decide) c4 c5 c6 c7 (by simpa [Nat.add_assoc] using pcp0) ((rp0 .x10 (by decide) (by decide)).trans h10) ((rp0 .x11 (by decide) (by decide)).trans h11) hr0
    (ho0 _ (hneWI 1 0 (by decide)) (hneW 1 0 (by decide) (by decide))) (ho0 _ (hneW' 1 0 (by decide) (by decide)) (hneWL 1 0 (by decide)))
  obtain ⟨p2, w2, kp2, pcp2, hr2, hei2, hel2, ho2, cf2, rp2⟩ := swap1 (IDX_W4_BIT_DO_SWAP + 8) 2 (w4Words ⟨.w4Table, 16 * i + 2⟩) (w4Words ⟨.w4Table, 16 * l + 2⟩) p1 w1 (by unfold IDX_W4_BIT_DO_SWAP; omega) (by decide) c8 c9 c10 c11 (by simpa [Nat.add_assoc] using pcp1) ((rp1 .x10 (by decide) (by decide)).trans ((rp0 .x10 (by decide) (by decide)).trans h10)) ((rp1 .x11 (by decide) (by decide)).trans ((rp0 .x11 (by decide) (by decide)).trans h11)) hr1
    ((ho1 _ (hneWI 2 1 (by decide)) (hneW 2 1 (by decide) (by decide))).trans (ho0 _ (hneWI 2 0 (by decide)) (hneW 2 0 (by decide) (by decide))))
    ((ho1 _ (hneW' 2 1 (by decide) (by decide)) (hneWL 2 1 (by decide))).trans (ho0 _ (hneW' 2 0 (by decide) (by decide)) (hneWL 2 0 (by decide))))
  obtain ⟨p3, w3, kp3, pcp3, hr3, hei3, hel3, ho3, cf3, rp3⟩ := swap1 (IDX_W4_BIT_DO_SWAP + 12) 3 (w4Words ⟨.w4Table, 16 * i + 3⟩) (w4Words ⟨.w4Table, 16 * l + 3⟩) p2 w2 (by unfold IDX_W4_BIT_DO_SWAP; omega) (by decide) c12 c13 c14 c15 (by simpa [Nat.add_assoc] using pcp2) ((rp2 .x10 (by decide) (by decide)).trans ((rp1 .x10 (by decide) (by decide)).trans ((rp0 .x10 (by decide) (by decide)).trans h10))) ((rp2 .x11 (by decide) (by decide)).trans ((rp1 .x11 (by decide) (by decide)).trans ((rp0 .x11 (by decide) (by decide)).trans h11))) hr2
    ((ho2 _ (hneWI 3 2 (by decide)) (hneW 3 2 (by decide) (by decide))).trans ((ho1 _ (hneWI 3 1 (by decide)) (hneW 3 1 (by decide) (by decide))).trans (ho0 _ (hneWI 3 0 (by decide)) (hneW 3 0 (by decide) (by decide)))))
    ((ho2 _ (hneW' 3 2 (by decide) (by decide)) (hneWL 3 2 (by decide))).trans ((ho1 _ (hneW' 3 1 (by decide) (by decide)) (hneWL 3 1 (by decide))).trans (ho0 _ (hneW' 3 0 (by decide) (by decide)) (hneWL 3 0 (by decide)))))
  obtain ⟨p4, w4', kp4, pcp4, hr4, hei4, hel4, ho4, cf4, rp4⟩ := swap1 (IDX_W4_BIT_DO_SWAP + 16) 4 (w4Words ⟨.w4Table, 16 * i + 4⟩) (w4Words ⟨.w4Table, 16 * l + 4⟩) p3 w3 (by unfold IDX_W4_BIT_DO_SWAP; omega) (by decide) c16 c17 c18 c19 (by simpa [Nat.add_assoc] using pcp3) ((rp3 .x10 (by decide) (by decide)).trans ((rp2 .x10 (by decide) (by decide)).trans ((rp1 .x10 (by decide) (by decide)).trans ((rp0 .x10 (by decide) (by decide)).trans h10)))) ((rp3 .x11 (by decide) (by decide)).trans ((rp2 .x11 (by decide) (by decide)).trans ((rp1 .x11 (by decide) (by decide)).trans ((rp0 .x11 (by decide) (by decide)).trans h11)))) hr3
    ((ho3 _ (hneWI 4 3 (by decide)) (hneW 4 3 (by decide) (by decide))).trans ((ho2 _ (hneWI 4 2 (by decide)) (hneW 4 2 (by decide) (by decide))).trans ((ho1 _ (hneWI 4 1 (by decide)) (hneW 4 1 (by decide) (by decide))).trans (ho0 _ (hneWI 4 0 (by decide)) (hneW 4 0 (by decide) (by decide))))))
    ((ho3 _ (hneW' 4 3 (by decide) (by decide)) (hneWL 4 3 (by decide))).trans ((ho2 _ (hneW' 4 2 (by decide) (by decide)) (hneWL 4 2 (by decide))).trans ((ho1 _ (hneW' 4 1 (by decide) (by decide)) (hneWL 4 1 (by decide))).trans (ho0 _ (hneW' 4 0 (by decide) (by decide)) (hneWL 4 0 (by decide))))))
  obtain ⟨p5, w5, kp5, pcp5, hr5, hei5, hel5, ho5, cf5, rp5⟩ := swap1 (IDX_W4_BIT_DO_SWAP + 20) 5 (w4Words ⟨.w4Table, 16 * i + 5⟩) (w4Words ⟨.w4Table, 16 * l + 5⟩) p4 w4' (by unfold IDX_W4_BIT_DO_SWAP; omega) (by decide) c20 c21 c22 c23 (by simpa [Nat.add_assoc] using pcp4) ((rp4 .x10 (by decide) (by decide)).trans ((rp3 .x10 (by decide) (by decide)).trans ((rp2 .x10 (by decide) (by decide)).trans ((rp1 .x10 (by decide) (by decide)).trans ((rp0 .x10 (by decide) (by decide)).trans h10))))) ((rp4 .x11 (by decide) (by decide)).trans ((rp3 .x11 (by decide) (by decide)).trans ((rp2 .x11 (by decide) (by decide)).trans ((rp1 .x11 (by decide) (by decide)).trans ((rp0 .x11 (by decide) (by decide)).trans h11))))) hr4
    ((ho4 _ (hneWI 5 4 (by decide)) (hneW 5 4 (by decide) (by decide))).trans ((ho3 _ (hneWI 5 3 (by decide)) (hneW 5 3 (by decide) (by decide))).trans ((ho2 _ (hneWI 5 2 (by decide)) (hneW 5 2 (by decide) (by decide))).trans ((ho1 _ (hneWI 5 1 (by decide)) (hneW 5 1 (by decide) (by decide))).trans (ho0 _ (hneWI 5 0 (by decide)) (hneW 5 0 (by decide) (by decide)))))))
    ((ho4 _ (hneW' 5 4 (by decide) (by decide)) (hneWL 5 4 (by decide))).trans ((ho3 _ (hneW' 5 3 (by decide) (by decide)) (hneWL 5 3 (by decide))).trans ((ho2 _ (hneW' 5 2 (by decide) (by decide)) (hneWL 5 2 (by decide))).trans ((ho1 _ (hneW' 5 1 (by decide) (by decide)) (hneWL 5 1 (by decide))).trans (ho0 _ (hneW' 5 0 (by decide) (by decide)) (hneWL 5 0 (by decide)))))))
  have hw5_hi : ∀ u, 6 ≤ u → u < 11 → w5 ⟨.w4Table, 16 * i + u⟩ = w4Words ⟨.w4Table, 16 * i + u⟩ ∧ w5 ⟨.w4Table, 16 * l + u⟩ = w4Words ⟨.w4Table, 16 * l + u⟩ := fun u hu1 hu2 =>
    ⟨(ho5 _ (hneWI u 5 (by omega)) (hneW u 5 hu2 (by decide))).trans ((ho4 _ (hneWI u 4 (by omega)) (hneW u 4 hu2 (by decide))).trans ((ho3 _ (hneWI u 3 (by omega)) (hneW u 3 hu2 (by decide))).trans ((ho2 _ (hneWI u 2 (by omega)) (hneW u 2 hu2 (by decide))).trans ((ho1 _ (hneWI u 1 (by omega)) (hneW u 1 hu2 (by decide))).trans (ho0 _ (hneWI u 0 (by omega)) (hneW u 0 hu2 (by decide))))))),
     (ho5 _ (hneW' u 5 hu2 (by decide)) (hneWL u 5 (by omega))).trans ((ho4 _ (hneW' u 4 hu2 (by decide)) (hneWL u 4 (by omega))).trans ((ho3 _ (hneW' u 3 hu2 (by decide)) (hneWL u 3 (by omega))).trans ((ho2 _ (hneW' u 2 hu2 (by decide)) (hneWL u 2 (by omega))).trans ((ho1 _ (hneW' u 1 hu2 (by decide)) (hneWL u 1 (by omega))).trans (ho0 _ (hneW' u 0 hu2 (by decide)) (hneWL u 0 (by omega)))))))⟩
  have hp5_10 := (rp5 .x10 (by decide) (by decide)).trans ((rp4 .x10 (by decide) (by decide)).trans ((rp3 .x10 (by decide) (by decide)).trans ((rp2 .x10 (by decide) (by decide)).trans ((rp1 .x10 (by decide) (by decide)).trans ((rp0 .x10 (by decide) (by decide)).trans h10)))))
  have hp5_11 := (rp5 .x11 (by decide) (by decide)).trans ((rp4 .x11 (by decide) (by decide)).trans ((rp3 .x11 (by decide) (by decide)).trans ((rp2 .x11 (by decide) (by decide)).trans ((rp1 .x11 (by decide) (by decide)).trans ((rp0 .x11 (by decide) (by decide)).trans h11)))))
  obtain ⟨p6, w6, kp6, pcp6, hr6, hei6, hel6, ho6, cf6, rp6⟩ := swap1 (IDX_W4_BIT_DO_SWAP + 24) 6 (w4Words ⟨.w4Table, 16 * i + 6⟩) (w4Words ⟨.w4Table, 16 * l + 6⟩) p5 w5 (by unfold IDX_W4_BIT_DO_SWAP; omega) (by decide) c24 c25 c26 c27 (by simpa [Nat.add_assoc] using pcp5) hp5_10 hp5_11 hr5 (hw5_hi 6 (by decide) (by decide)).1 (hw5_hi 6 (by decide) (by decide)).2
  obtain ⟨p7, w7, kp7, pcp7, hr7, hei7, hel7, ho7, cf7, rp7⟩ := swap1 (IDX_W4_BIT_DO_SWAP + 28) 7 (w4Words ⟨.w4Table, 16 * i + 7⟩) (w4Words ⟨.w4Table, 16 * l + 7⟩) p6 w6 (by unfold IDX_W4_BIT_DO_SWAP; omega) (by decide) c28 c29 c30 c31 (by simpa [Nat.add_assoc] using pcp6) ((rp6 .x10 (by decide) (by decide)).trans hp5_10) ((rp6 .x11 (by decide) (by decide)).trans hp5_11) hr6
    ((ho6 _ (hneWI 7 6 (by decide)) (hneW 7 6 (by decide) (by decide))).trans (hw5_hi 7 (by decide) (by decide)).1)
    ((ho6 _ (hneW' 7 6 (by decide) (by decide)) (hneWL 7 6 (by decide))).trans (hw5_hi 7 (by decide) (by decide)).2)
  obtain ⟨p8, w8, kp8, pcp8, hr8, hei8, hel8, ho8, cf8, rp8⟩ := swap1 (IDX_W4_BIT_DO_SWAP + 32) 8 (w4Words ⟨.w4Table, 16 * i + 8⟩) (w4Words ⟨.w4Table, 16 * l + 8⟩) p7 w7 (by unfold IDX_W4_BIT_DO_SWAP; omega) (by decide) c32 c33 c34 c35 (by simpa [Nat.add_assoc] using pcp7) ((rp7 .x10 (by decide) (by decide)).trans ((rp6 .x10 (by decide) (by decide)).trans hp5_10)) ((rp7 .x11 (by decide) (by decide)).trans ((rp6 .x11 (by decide) (by decide)).trans hp5_11)) hr7
    ((ho7 _ (hneWI 8 7 (by decide)) (hneW 8 7 (by decide) (by decide))).trans ((ho6 _ (hneWI 8 6 (by decide)) (hneW 8 6 (by decide) (by decide))).trans (hw5_hi 8 (by decide) (by decide)).1))
    ((ho7 _ (hneW' 8 7 (by decide) (by decide)) (hneWL 8 7 (by decide))).trans ((ho6 _ (hneW' 8 6 (by decide) (by decide)) (hneWL 8 6 (by decide))).trans (hw5_hi 8 (by decide) (by decide)).2))
  obtain ⟨p9, w9, kp9, pcp9, hr9, hei9, hel9, ho9, cf9, rp9⟩ := swap1 (IDX_W4_BIT_DO_SWAP + 36) 9 (w4Words ⟨.w4Table, 16 * i + 9⟩) (w4Words ⟨.w4Table, 16 * l + 9⟩) p8 w8 (by unfold IDX_W4_BIT_DO_SWAP; omega) (by decide) c36 c37 c38 c39 (by simpa [Nat.add_assoc] using pcp8) ((rp8 .x10 (by decide) (by decide)).trans ((rp7 .x10 (by decide) (by decide)).trans ((rp6 .x10 (by decide) (by decide)).trans hp5_10))) ((rp8 .x11 (by decide) (by decide)).trans ((rp7 .x11 (by decide) (by decide)).trans ((rp6 .x11 (by decide) (by decide)).trans hp5_11))) hr8
    ((ho8 _ (hneWI 9 8 (by decide)) (hneW 9 8 (by decide) (by decide))).trans ((ho7 _ (hneWI 9 7 (by decide)) (hneW 9 7 (by decide) (by decide))).trans ((ho6 _ (hneWI 9 6 (by decide)) (hneW 9 6 (by decide) (by decide))).trans (hw5_hi 9 (by decide) (by decide)).1)))
    ((ho8 _ (hneW' 9 8 (by decide) (by decide)) (hneWL 9 8 (by decide))).trans ((ho7 _ (hneW' 9 7 (by decide) (by decide)) (hneWL 9 7 (by decide))).trans ((ho6 _ (hneW' 9 6 (by decide) (by decide)) (hneWL 9 6 (by decide))).trans (hw5_hi 9 (by decide) (by decide)).2)))
  obtain ⟨p10, w10, kp10, pcp10, hr10, hei10, hel10, ho10, cf10, rp10⟩ := swap1 (IDX_W4_BIT_DO_SWAP + 40) 10 (w4Words ⟨.w4Table, 16 * i + 10⟩) (w4Words ⟨.w4Table, 16 * l + 10⟩) p9 w9 (by unfold IDX_W4_BIT_DO_SWAP; omega) (by decide) c40 c41 c42 c43 (by simpa [Nat.add_assoc] using pcp9) ((rp9 .x10 (by decide) (by decide)).trans ((rp8 .x10 (by decide) (by decide)).trans ((rp7 .x10 (by decide) (by decide)).trans ((rp6 .x10 (by decide) (by decide)).trans hp5_10)))) ((rp9 .x11 (by decide) (by decide)).trans ((rp8 .x11 (by decide) (by decide)).trans ((rp7 .x11 (by decide) (by decide)).trans ((rp6 .x11 (by decide) (by decide)).trans hp5_11)))) hr9
    ((ho9 _ (hneWI 10 9 (by decide)) (hneW 10 9 (by decide) (by decide))).trans ((ho8 _ (hneWI 10 8 (by decide)) (hneW 10 8 (by decide) (by decide))).trans ((ho7 _ (hneWI 10 7 (by decide)) (hneW 10 7 (by decide) (by decide))).trans ((ho6 _ (hneWI 10 6 (by decide)) (hneW 10 6 (by decide) (by decide))).trans (hw5_hi 10 (by decide) (by decide)).1))))
    ((ho9 _ (hneW' 10 9 (by decide) (by decide)) (hneWL 10 9 (by decide))).trans ((ho8 _ (hneW' 10 8 (by decide) (by decide)) (hneWL 10 8 (by decide))).trans ((ho7 _ (hneW' 10 7 (by decide) (by decide)) (hneWL 10 7 (by decide))).trans ((ho6 _ (hneW' 10 6 (by decide) (by decide)) (hneWL 10 6 (by decide))).trans (hw5_hi 10 (by decide) (by decide)).2))))
  have hcfAll : ControlFrame s0 p10 heap := fun slot hsl =>
    (cf10 slot hsl).trans ((cf9 slot hsl).trans ((cf8 slot hsl).trans ((cf7 slot hsl).trans ((cf6 slot hsl).trans
      ((cf5 slot hsl).trans ((cf4 slot hsl).trans ((cf3 slot hsl).trans ((cf2 slot hsl).trans ((cf1 slot hsl).trans (cf0 slot hsl))))))))))
  have hcAll := (((((((((kp0.trans kp1).trans kp2).trans kp3).trans kp4).trans kp5).trans kp6).trans kp7).trans kp8).trans kp9).trans kp10
  have hlo6 : ∀ x : W4Word, (∀ v, 6 ≤ v → v < 11 → x ≠ ⟨.w4Table, 16 * i + v⟩ ∧ x ≠ ⟨.w4Table, 16 * l + v⟩) → w10 x = w5 x := fun x hx =>
    (ho10 x (hx 10 (by decide) (by decide)).1 (hx 10 (by decide) (by decide)).2).trans
    ((ho9 x (hx 9 (by decide) (by decide)).1 (hx 9 (by decide) (by decide)).2).trans
    ((ho8 x (hx 8 (by decide) (by decide)).1 (hx 8 (by decide) (by decide)).2).trans
    ((ho7 x (hx 7 (by decide) (by decide)).1 (hx 7 (by decide) (by decide)).2).trans
    (ho6 x (hx 6 (by decide) (by decide)).1 (hx 6 (by decide) (by decide)).2))))
  refine ⟨p10, w10, hcAll, by simpa only [IDX_W4_BIT_DO_SWAP, IDX_W4_BIT_I_NEXT, Nat.add_assoc] using pcp10, hr10, hcfAll, ?_, ?_,
    fun r h1 h2 => (rp10 r h1 h2).trans ((rp9 r h1 h2).trans ((rp8 r h1 h2).trans ((rp7 r h1 h2).trans ((rp6 r h1 h2).trans
      ((rp5 r h1 h2).trans ((rp4 r h1 h2).trans ((rp3 r h1 h2).trans ((rp2 r h1 h2).trans ((rp1 r h1 h2).trans (rp0 r h1 h2))))))))))⟩
  · intro u hu
    interval_cases u
    · refine ⟨(hlo6 _ (fun v h1 h2 => ⟨hneWI 0 v (by omega), hneW 0 v (by decide) h2⟩)).trans ((ho5 _ (hneWI 0 5 (by decide)) (hneW 0 5 (by decide) (by decide))).trans ((ho4 _ (hneWI 0 4 (by decide)) (hneW 0 4 (by decide) (by decide))).trans ((ho3 _ (hneWI 0 3 (by decide)) (hneW 0 3 (by decide) (by decide))).trans ((ho2 _ (hneWI 0 2 (by decide)) (hneW 0 2 (by decide) (by decide))).trans ((ho1 _ (hneWI 0 1 (by decide)) (hneW 0 1 (by decide) (by decide))).trans hei0))))),
              (hlo6 _ (fun v h1 h2 => ⟨hneW' 0 v (by decide) h2, hneWL 0 v (by omega)⟩)).trans ((ho5 _ (hneW' 0 5 (by decide) (by decide)) (hneWL 0 5 (by decide))).trans ((ho4 _ (hneW' 0 4 (by decide) (by decide)) (hneWL 0 4 (by decide))).trans ((ho3 _ (hneW' 0 3 (by decide) (by decide)) (hneWL 0 3 (by decide))).trans ((ho2 _ (hneW' 0 2 (by decide) (by decide)) (hneWL 0 2 (by decide))).trans ((ho1 _ (hneW' 0 1 (by decide) (by decide)) (hneWL 0 1 (by decide))).trans hel0)))))⟩
    · refine ⟨(hlo6 _ (fun v h1 h2 => ⟨hneWI 1 v (by omega), hneW 1 v (by decide) h2⟩)).trans ((ho5 _ (hneWI 1 5 (by decide)) (hneW 1 5 (by decide) (by decide))).trans ((ho4 _ (hneWI 1 4 (by decide)) (hneW 1 4 (by decide) (by decide))).trans ((ho3 _ (hneWI 1 3 (by decide)) (hneW 1 3 (by decide) (by decide))).trans ((ho2 _ (hneWI 1 2 (by decide)) (hneW 1 2 (by decide) (by decide))).trans hei1)))),
              (hlo6 _ (fun v h1 h2 => ⟨hneW' 1 v (by decide) h2, hneWL 1 v (by omega)⟩)).trans ((ho5 _ (hneW' 1 5 (by decide) (by decide)) (hneWL 1 5 (by decide))).trans ((ho4 _ (hneW' 1 4 (by decide) (by decide)) (hneWL 1 4 (by decide))).trans ((ho3 _ (hneW' 1 3 (by decide) (by decide)) (hneWL 1 3 (by decide))).trans ((ho2 _ (hneW' 1 2 (by decide) (by decide)) (hneWL 1 2 (by decide))).trans hel1))))⟩
    · refine ⟨(hlo6 _ (fun v h1 h2 => ⟨hneWI 2 v (by omega), hneW 2 v (by decide) h2⟩)).trans ((ho5 _ (hneWI 2 5 (by decide)) (hneW 2 5 (by decide) (by decide))).trans ((ho4 _ (hneWI 2 4 (by decide)) (hneW 2 4 (by decide) (by decide))).trans ((ho3 _ (hneWI 2 3 (by decide)) (hneW 2 3 (by decide) (by decide))).trans hei2))),
              (hlo6 _ (fun v h1 h2 => ⟨hneW' 2 v (by decide) h2, hneWL 2 v (by omega)⟩)).trans ((ho5 _ (hneW' 2 5 (by decide) (by decide)) (hneWL 2 5 (by decide))).trans ((ho4 _ (hneW' 2 4 (by decide) (by decide)) (hneWL 2 4 (by decide))).trans ((ho3 _ (hneW' 2 3 (by decide) (by decide)) (hneWL 2 3 (by decide))).trans hel2)))⟩
    · refine ⟨(hlo6 _ (fun v h1 h2 => ⟨hneWI 3 v (by omega), hneW 3 v (by decide) h2⟩)).trans ((ho5 _ (hneWI 3 5 (by decide)) (hneW 3 5 (by decide) (by decide))).trans ((ho4 _ (hneWI 3 4 (by decide)) (hneW 3 4 (by decide) (by decide))).trans hei3)),
              (hlo6 _ (fun v h1 h2 => ⟨hneW' 3 v (by decide) h2, hneWL 3 v (by omega)⟩)).trans ((ho5 _ (hneW' 3 5 (by decide) (by decide)) (hneWL 3 5 (by decide))).trans ((ho4 _ (hneW' 3 4 (by decide) (by decide)) (hneWL 3 4 (by decide))).trans hel3))⟩
    · refine ⟨(hlo6 _ (fun v h1 h2 => ⟨hneWI 4 v (by omega), hneW 4 v (by decide) h2⟩)).trans ((ho5 _ (hneWI 4 5 (by decide)) (hneW 4 5 (by decide) (by decide))).trans hei4),
              (hlo6 _ (fun v h1 h2 => ⟨hneW' 4 v (by decide) h2, hneWL 4 v (by omega)⟩)).trans ((ho5 _ (hneW' 4 5 (by decide) (by decide)) (hneWL 4 5 (by decide))).trans hel4)⟩
    · refine ⟨(hlo6 _ (fun v h1 h2 => ⟨hneWI 5 v (by omega), hneW 5 v (by decide) h2⟩)).trans hei5,
              (hlo6 _ (fun v h1 h2 => ⟨hneW' 5 v (by decide) h2, hneWL 5 v (by omega)⟩)).trans hel5⟩
    · refine ⟨(ho10 _ (hneWI 6 10 (by decide)) (hneW 6 10 (by decide) (by decide))).trans ((ho9 _ (hneWI 6 9 (by decide)) (hneW 6 9 (by decide) (by decide))).trans ((ho8 _ (hneWI 6 8 (by decide)) (hneW 6 8 (by decide) (by decide))).trans ((ho7 _ (hneWI 6 7 (by decide)) (hneW 6 7 (by decide) (by decide))).trans hei6))),
              (ho10 _ (hneW' 6 10 (by decide) (by decide)) (hneWL 6 10 (by decide))).trans ((ho9 _ (hneW' 6 9 (by decide) (by decide)) (hneWL 6 9 (by decide))).trans ((ho8 _ (hneW' 6 8 (by decide) (by decide)) (hneWL 6 8 (by decide))).trans ((ho7 _ (hneW' 6 7 (by decide) (by decide)) (hneWL 6 7 (by decide))).trans hel6)))⟩
    · refine ⟨(ho10 _ (hneWI 7 10 (by decide)) (hneW 7 10 (by decide) (by decide))).trans ((ho9 _ (hneWI 7 9 (by decide)) (hneW 7 9 (by decide) (by decide))).trans ((ho8 _ (hneWI 7 8 (by decide)) (hneW 7 8 (by decide) (by decide))).trans hei7)),
              (ho10 _ (hneW' 7 10 (by decide) (by decide)) (hneWL 7 10 (by decide))).trans ((ho9 _ (hneW' 7 9 (by decide) (by decide)) (hneWL 7 9 (by decide))).trans ((ho8 _ (hneW' 7 8 (by decide) (by decide)) (hneWL 7 8 (by decide))).trans hel7))⟩
    · refine ⟨(ho10 _ (hneWI 8 10 (by decide)) (hneW 8 10 (by decide) (by decide))).trans ((ho9 _ (hneWI 8 9 (by decide)) (hneW 8 9 (by decide) (by decide))).trans hei8),
              (ho10 _ (hneW' 8 10 (by decide) (by decide)) (hneWL 8 10 (by decide))).trans ((ho9 _ (hneW' 8 9 (by decide) (by decide)) (hneWL 8 9 (by decide))).trans hel8)⟩
    · refine ⟨(ho10 _ (hneWI 9 10 (by decide)) (hneW 9 10 (by decide) (by decide))).trans hei9,
              (ho10 _ (hneW' 9 10 (by decide) (by decide)) (hneWL 9 10 (by decide))).trans hel9⟩
    · exact ⟨hei10, hel10⟩
  · intro w hw
    exact (hlo6 w (fun v _ h2 => hw v h2)).trans
      ((ho5 w (hw 5 (by decide)).1 (hw 5 (by decide)).2).trans
      ((ho4 w (hw 4 (by decide)).1 (hw 4 (by decide)).2).trans
      ((ho3 w (hw 3 (by decide)).1 (hw 3 (by decide)).2).trans
      ((ho2 w (hw 2 (by decide)).1 (hw 2 (by decide)).2).trans
      ((ho1 w (hw 1 (by decide)).1 (hw 1 (by decide)).2).trans
      (ho0 w (hw 0 (by decide)).1 (hw 0 (by decide)).2))))))

/-- Inner `i`-loop (`IDX_W4_BIT_I_LOOP → IDX_W4_BIT_J_NEXT`): performs exactly `bitonicPass` at `(sStage, r)`. -/
private theorem bit_i_loop_at {maxDim S a b p k mStar : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (hkp : k ≤ p) (hp : p ≤ maxDim) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    {pAlloc eAlloc : Fin mStar → Nat} {muInt : Fin mStar → Fin mStar → Int}
    (sStage r : Nat) (hsM : sStage ≤ w4.mLog2) (hrS : r < sStage)
    (arr0 : Fin (2 ^ w4.mLog2) → Fin 6 → Word) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let keyNat : (Fin 6 → Word) → Nat := babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt
    let le : (Fin 6 → Word) → (Fin 6 → Word) → Bool := fun z1 z2 => decide (keyNat z1 ≤ keyNat z2)
    let passArr := bitonicPass le w4.mLog2 sStage r (by omega) false arr0
    ∀ (rem i : Nat) (s0 : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      i + rem = 2 ^ w4.mLog2 →
      s0.pc = pcAt IDX_W4_BIT_I_LOOP →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s0
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      s0.getReg .x5 = BitVec.ofNat 64 (2 ^ w4.mLog2) →
      s0.getReg .x6 = BitVec.ofNat 64 (2 ^ sStage) →
      s0.getReg .x7 = BitVec.ofNat 64 (2 ^ r) →
      s0.getReg .x8 = BitVec.ofNat 64 i →
      TableMatches w4 pAlloc eAlloc muInt w4Words (2 ^ w4.mLog2)
        (fun t => if ht : t < 2 ^ w4.mLog2 then
          (if min t (t ^^^ 2 ^ r) < i then passArr ⟨t, ht⟩ else arr0 ⟨t, ht⟩) else fun _ => 0#64) →
      ∃ t st w4Words',
        Cps (w4Image w4 esc) regs4 s0 t st st ∧ st ≤ rem * 140 + 4 ∧
        t.pc = pcAt IDX_W4_BIT_J_NEXT ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
          live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words' ∧
        t.getReg .x5 = BitVec.ofNat 64 (2 ^ w4.mLog2) ∧
        t.getReg .x6 = BitVec.ofNat 64 (2 ^ sStage) ∧
        t.getReg .x7 = BitVec.ofNat 64 (2 ^ r) ∧
        (∀ w : W4Word, w.kind ≠ .w4Table → w4Words' w = w4Words w) ∧
        TableMatches w4 pAlloc eAlloc muInt w4Words' (2 ^ w4.mLog2)
          (fun t => if ht : t < 2 ^ w4.mLog2 then passArr ⟨t, ht⟩ else fun _ => 0#64) := by
  intro regs4 keyNat le passArr rem
  have hacc := hs.w4Access hkp hp; have hw3 := hs.w3_on
  have hm57 := w4_mLog2_lt_57 hs
  have hM57 : 2 ^ w4.mLog2 ≤ 2 ^ 57 := Nat.pow_le_pow_right (by decide) (by omega)
  have hM64 : 2 ^ w4.mLog2 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have h2s64 : 2 ^ sStage < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have h2r64 : 2 ^ r < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hvTbl := hs.w4Region_base_lt_44 .w4Table
  have sl := w4Segs_BITONIC w4 esc hw3
  have hbi := sl.seg_BIT_I_LOOP; unfold segW4_BIT_I_LOOP at hbi
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hbi; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c5, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LoadTblPtr, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at c1 c2 c3 c4 c5
  have hcd := sl.seg_BIT_CMP_DONE; unfold segW4_BIT_CMP_DONE at hcd
  obtain ⟨d0, h⟩ := codeSlice_w4Seq_cons hcd; obtain ⟨d1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨d2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨d3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨d4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨d5, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at d1 d2 d3 d4 d5
  have hdesc := sl.seg_BIT_DESC; unfold segW4_BIT_DESC at hdesc
  obtain ⟨ds0, h⟩ := codeSlice_w4Seq_cons hdesc; obtain ⟨ds1, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at ds1
  have hnext := sl.seg_BIT_I_NEXT; unfold segW4_BIT_I_NEXT at hnext
  obtain ⟨in0, h⟩ := codeSlice_w4Seq_cons hnext; obtain ⟨in1, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at in1
  induction rem with
  | zero =>
    intro i s0 live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc0 core0 h5 h6 h7 h8 hTbl
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_BIT_I_LOOP; omega)
      (by unfold IDX_W4_BIT_J_NEXT; omega) .x8 .x5 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s0 hpc0
    have hnotlt : ¬ (s0.getReg .x8).toNat < (s0.getReg .x5).toNat := by
      rw [h8, h5, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hM64]; omega
    rw [ite_eq_right hnotlt] at pc1
    refine ⟨s1, bs1, w4Words, k1, by omega, pc1,
      core0.of_w4_step ((r1 .x29).trans core0.w3.reg29) ((r1 .x30).trans core0.w3.reg30) (CellControl64.of_memory m1) (core0.realizes.of_mem_eq m1),
      (r1 .x5).trans h5, (r1 .x6).trans h6, (r1 .x7).trans h7, fun _ _ => rfl, fun t ht => ?_⟩
    have h1 := hTbl t ht
    have hmin : min t (t ^^^ 2 ^ r) < i := lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)
    simpa only [ht, ↓reduceDIte, hmin, ↓reduceIte] using h1
  | succ rem' ih =>
    intro i s0 live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc0 core0 h5 h6 h7 h8 hTbl
    have hiLt : i < 2 ^ w4.mLog2 := by omega
    have hi64 : i < 2 ^ 64 := lt_trans hiLt hM64
    let l := i ^^^ 2 ^ r
    have hlLt : l < 2 ^ w4.mLog2 := Nat.xor_lt_two_pow hiLt (Nat.pow_lt_pow_right (by decide) (by omega))
    have hl64 : l < 2 ^ 64 := lt_trans hlLt hM64
    have hl_xor : l ^^^ 2 ^ r = i := by dsimp only [l]; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_BIT_I_LOOP; omega)
      (by unfold IDX_W4_BIT_J_NEXT; omega) .x8 .x5 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s0 hpc0
    have hlt5 : (s0.getReg .x8).toNat < (s0.getReg .x5).toNat := by
      rw [h8, h5, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt hM64]; exact hiLt
    rw [ite_eq_left hlt5] at pc1
    obtain ⟨s2, k2, pc2, m2, r2_9, r2⟩ := ex_xor (regions := regs4) (by unfold IDX_W4_BIT_I_LOOP; omega) .x9 .x8 .x7 (by decide) (codeSlice_head c1) s1 pc1
    have h2_9 : s2.getReg .x9 = BitVec.ofNat 64 l := by
      rw [r2_9, r1 .x8, h8, r1 .x7, h7, bv_xor_ofNat hi64 h2r64]
    have h2_8 : s2.getReg .x8 = BitVec.ofNat 64 i := (r2 .x8 (by decide)).trans ((r1 .x8).trans h8)
    obtain ⟨s3, bs3, k3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_BIT_I_LOOP; omega)
      (by unfold IDX_W4_BIT_I_NEXT; omega) .x8 .x9 (codeSlice_head c2) (codeSlice_head (codeSlice_tail c2)) s2 (by simpa only [Nat.add_assoc, Nat.reduceAdd] using pc2)
    have hm3 : s3.mem = s0.mem := m3.trans (m2.trans m1)
    have hpres3 : ∀ r, r ≠ .x9 → s3.getReg r = s0.getReg r := fun r hr => (r3 r).trans ((r2 r hr).trans (r1 r))
    -- Branch to `IDX_W4_BIT_I_NEXT` with updated `w4Words`!
    have hToNext : ∃ sA stA w4WA,
        Cps (w4Image w4 esc) regs4 s3 sA stA stA ∧ stA ≤ 132 ∧ sA.pc = pcAt IDX_W4_BIT_I_NEXT ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat sA
          live w3Live w4Live cells w3Cells w4Cells words w3Words w4WA ∧
        sA.getReg .x5 = BitVec.ofNat 64 (2 ^ w4.mLog2) ∧ sA.getReg .x6 = BitVec.ofNat 64 (2 ^ sStage) ∧
        sA.getReg .x7 = BitVec.ofNat 64 (2 ^ r) ∧ sA.getReg .x8 = BitVec.ofNat 64 i ∧
        (∀ w : W4Word, w.kind ≠ .w4Table → w4WA w = w4Words w) ∧
        TableMatches w4 pAlloc eAlloc muInt w4WA (2 ^ w4.mLog2)
          (fun t => if ht : t < 2 ^ w4.mLog2 then
            (if min t (t ^^^ 2 ^ r) < i + 1 then passArr ⟨t, ht⟩ else arr0 ⟨t, ht⟩) else fun _ => 0#64) := by
      by_cases hil : i < l
      · have hlt9 : (s2.getReg .x8).toNat < (s2.getReg .x9).toNat := by
          rw [h2_8, h2_9, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt hl64]; exact hil
        rw [ite_eq_left hlt9] at pc3
        have hi57 : i < 2 ^ 57 := lt_of_lt_of_le hiLt hM57
        have hl57 : l < 2 ^ 57 := lt_of_lt_of_le hlLt hM57
        have hpc3' : s3.pc = pcAt (IDX_W4_BIT_I_LOOP + 5) := by simpa only [Nat.add_assoc, Nat.reduceAdd] using pc3
        obtain ⟨s4, k4, pc4, m4, r4_10, r4⟩ := ex_w4_load_tbl_ptr_slice (regions := regs4) (start := IDX_W4_BIT_I_LOOP + 5) (by unfold IDX_W4_BIT_I_LOOP; omega)
          .x10 .x8 (by decide) (by decide) (by decide) (by decide) hvTbl hi57 c3 s3 hpc3'
          ((hpres3 .x29 (by decide)).trans core0.w3.reg29) ((hpres3 .x8 (by decide)).trans h8)
        have hpc4' : s4.pc = pcAt (IDX_W4_BIT_I_LOOP + 15) := by simpa only [Nat.add_assoc, Nat.reduceAdd] using pc4
        obtain ⟨s5, k5, pc5, m5, r5_11, r5⟩ := ex_w4_load_tbl_ptr_slice (regions := regs4) (start := IDX_W4_BIT_I_LOOP + 15) (by unfold IDX_W4_BIT_I_LOOP; omega)
          .x11 .x9 (by decide) (by decide) (by decide) (by decide) hvTbl hl57 c4 s4 hpc4'
          ((r4 .x29 (by decide) (by decide)).trans ((hpres3 .x29 (by decide)).trans core0.w3.reg29))
          ((r4 .x9 (by decide) (by decide)).trans ((r3 .x9).trans h2_9))
        have hpc5' : s5.pc = pcAt (IDX_W4_BIT_I_LOOP + 25) := by simpa only [Nat.add_assoc, Nat.reduceAdd] using pc5
        obtain ⟨s6, k6, pc6, m6, r6_12, r6⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BIT_I_LOOP; omega)
          .x12 .x0 (by decide) 0 (codeSlice_head c5) s5 hpc5'
        have hminI : ¬ min i (i ^^^ 2 ^ r) < i := by change ¬ min i l < i; omega
        have hminL : ¬ min l (l ^^^ 2 ^ r) < i := by rw [hl_xor]; omega
        have hTblI := hTbl i hiLt; simp only [hiLt, ↓reduceDIte, hminI, ↓reduceIte] at hTblI
        have hTblL := hTbl l hlLt; simp only [hlLt, ↓reduceDIte, hminL, ↓reduceIte] at hTblL
        let kI := babaiSeedKey5 w4.wMuDigits pAlloc eAlloc muInt (arr0 ⟨i, hiLt⟩)
        let kL := babaiSeedKey5 w4.wMuDigits pAlloc eAlloc muInt (arr0 ⟨l, hlLt⟩)
        have h6_10 := (r6 .x10 (by decide)).trans ((r5 .x10 (by decide) (by decide)).trans r4_10)
        have h6_11 := (r6 .x11 (by decide)).trans r5_11
        have hm6 : s6.mem = s0.mem := (m6.trans (m5.trans m4)).trans hm3
        obtain ⟨s7, st7, k7, hst7, pc7, m7, r7_12, r7⟩ := bit_cmp5_at (regions := regs4) hw3 hiLt hlLt kI kL s6
          (by simpa [Nat.add_assoc] using pc6) h6_10 h6_11 (by rw [r6_12, MachineState.getReg_x0]; decide)
          hTblI.1 hTblL.1 (core0.realizes.of_mem_eq hm6) hacc
        have hpres7 : ∀ r, r ∉ [.x9, .x10, .x11, .x12, .x13, .x14, .x31] → s7.getReg r = s0.getReg r := fun r hr =>
          (r7 r (fun h => hr ((by decide : ∀ x ∈ ([.x12, .x13, .x14, .x31] : List Reg), x ∈ [.x9, .x10, .x11, .x12, .x13, .x14, .x31]) r h))).trans
          ((r6 r (fun h => hr (by subst h; decide))).trans ((r5 r (fun h => hr (by subst h; decide)) (fun h => hr (by subst h; decide))).trans
            ((r4 r (fun h => hr (by subst h; decide)) (fun h => hr (by subst h; decide))).trans (hpres3 r (fun h => hr (by subst h; decide))))))
        have h7_10 := (r7 .x10 (by decide)).trans h6_10
        have h7_11 := (r7 .x11 (by decide)).trans h6_11
        have hm7 : s7.mem = s0.mem := m7.trans hm6
        -- Determine exact `needSwap` boolean matching `bitonicPass`!
        let asc : Bool := (i &&& 2 ^ sStage) == 0
        let needSwap : Bool := if asc then !le (arr0 ⟨i, hiLt⟩) (arr0 ⟨l, hlLt⟩) else !le (arr0 ⟨l, hlLt⟩) (arr0 ⟨i, hiLt⟩)
        have hspec := key5Cmp_spec kI kL
        have hknI : keyNat (arr0 ⟨i, hiLt⟩) = key5ToNat kI := rfl
        have hknL : keyNat (arr0 ⟨l, hlLt⟩) = key5ToNat kL := rfl
        have hNeedIff : needSwap = true ↔ (key5Cmp kI kL ≠ 0 ∧ ((asc = true ∧ key5Cmp kI kL = 2) ∨ (asc = false ∧ key5Cmp kI kL = 1))) := by
          dsimp only [needSwap, le]; rw [hknI, hknL]
          cases ha : asc <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not, not_le, true_and, false_and, or_false, false_or]
          · exact ⟨fun hlt => ⟨by have := hspec.2.1.mpr hlt; omega, hspec.2.1.mpr hlt⟩, fun ⟨_, h1⟩ => hspec.2.1.mp h1⟩
          · exact ⟨fun hgt => ⟨by have := hspec.2.2.mpr hgt; omega, hspec.2.2.mpr hgt⟩, fun ⟨_, h2⟩ => hspec.2.2.mp h2⟩
        -- Check `passArr` at `i` and `l` (note `(l &&& 2^sStage) == (i &&& 2^sStage)` since `r < sStage`!):
        have handSame : (l &&& 2 ^ sStage) = (i &&& 2 ^ sStage) := by
          apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow]
          by_cases hbs : sStage = b
          · subst hbs; dsimp only [l]; rw [Nat.testBit_xor, Nat.testBit_two_pow, show decide (r = sStage) = false by simp [Nat.ne_of_lt hrS], Bool.xor_false]
          · simp [hbs]
        have hpassI : passArr ⟨i, hiLt⟩ = if needSwap then arr0 ⟨l, hlLt⟩ else arr0 ⟨i, hiLt⟩ := by
          dsimp only [passArr, bitonicPass, needSwap, asc]
          have hil' : i < i ^^^ 2 ^ r := hil
          simp only [show (⟨i ^^^ 2 ^ r, _⟩ : Fin (2 ^ w4.mLog2)) = ⟨l, hlLt⟩ from rfl, hil', Bool.false_eq_true, ↓reduceIte]
        have hpassL : passArr ⟨l, hlLt⟩ = if needSwap then arr0 ⟨i, hiLt⟩ else arr0 ⟨l, hlLt⟩ := by
          dsimp only [passArr, bitonicPass, needSwap, asc]
          have hlp : (⟨l ^^^ 2 ^ r, Nat.xor_lt_two_pow hlLt (Nat.pow_lt_pow_right (by decide) (by omega))⟩ : Fin (2 ^ w4.mLog2)) = ⟨i, hiLt⟩ := Fin.ext hl_xor
          have hnot : ¬ l < l ^^^ 2 ^ r := by rw [hl_xor]; omega
          simp only [hlp, hnot, Bool.false_eq_true, ↓reduceIte, handSame]
        -- Execute `BIT_CMP_DONE`:
        obtain ⟨d_1, bsd1, kd1, hbsd1, pcd1, md1, rd1⟩ := ex_bne_jal (regions := regs4) (by unfold IDX_W4_BIT_CMP_DONE; omega)
          (by unfold IDX_W4_BIT_I_NEXT; omega) .x12 .x0 (codeSlice_head d0) (codeSlice_head (codeSlice_tail d0)) s7 pc7
        have hBranchSwap : ∃ sB stB w4WB,
            Cps (w4Image w4 esc) regs4 s7 sB stB stB ∧ stB ≤ 58 ∧ sB.pc = pcAt IDX_W4_BIT_I_NEXT ∧
            W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat sB
              live w3Live w4Live cells w3Cells w4Cells words w3Words w4WB ∧
            sB.getReg .x5 = BitVec.ofNat 64 (2 ^ w4.mLog2) ∧ sB.getReg .x6 = BitVec.ofNat 64 (2 ^ sStage) ∧
            sB.getReg .x7 = BitVec.ofNat 64 (2 ^ r) ∧ sB.getReg .x8 = BitVec.ofNat 64 i ∧
            (∀ w : W4Word, w.kind ≠ .w4Table → w4WB w = w4Words w) ∧
            (needSwap = false → w4WB = w4Words) ∧
            (needSwap = true →
              (∀ u < 11, w4WB ⟨.w4Table, 16 * i + u⟩ = w4Words ⟨.w4Table, 16 * l + u⟩ ∧
                         w4WB ⟨.w4Table, 16 * l + u⟩ = w4Words ⟨.w4Table, 16 * i + u⟩) ∧
              (∀ w : W4Word, (∀ u < 11, w ≠ ⟨.w4Table, 16 * i + u⟩ ∧ w ≠ ⟨.w4Table, 16 * l + u⟩) → w4WB w = w4Words w)) := by
          have hcmp_le : key5Cmp kI kL ≤ 2 := by
            unfold key5Cmp; split_ifs <;> decide
          by_cases hcmp0 : key5Cmp kI kL = 0
          · have hns : needSwap = false := by
              cases h : needSwap; · rfl
              · exact absurd hcmp0 (hNeedIff.mp h).1
            rw [ite_eq_right (not_not.mpr (by rw [r7_12, hcmp0, MachineState.getReg_x0]))] at pcd1
            have hmD := md1.trans hm7
            exact ⟨d_1, bsd1, w4Words, kd1, by omega, pcd1,
              core0.of_w4_step ((rd1 .x29).trans ((hpres7 .x29 (by decide)).trans core0.w3.reg29))
                ((rd1 .x30).trans ((hpres7 .x30 (by decide)).trans core0.w3.reg30)) (CellControl64.of_memory hmD) (core0.realizes.of_mem_eq hmD),
              (rd1 .x5).trans ((hpres7 .x5 (by decide)).trans h5), (rd1 .x6).trans ((hpres7 .x6 (by decide)).trans h6),
              (rd1 .x7).trans ((hpres7 .x7 (by decide)).trans h7), (rd1 .x8).trans ((hpres7 .x8 (by decide)).trans h8),
              fun _ _ => rfl, fun _ => rfl, fun h => by rw [hns] at h; cases h⟩
          · have hne0 : s7.getReg .x12 ≠ s7.getReg .x0 := by
              rw [r7_12, MachineState.getReg_x0]; intro h; have := congrArg BitVec.toNat h
              simp only [BitVec.toNat_ofNat] at this; omega
            rw [ite_eq_left hne0] at pcd1
            obtain ⟨d_2, kd2, pcd2, md2, rd2_13, rd2⟩ := ex_and (regions := regs4) (by unfold IDX_W4_BIT_CMP_DONE; omega) .x13 .x8 .x6 (by decide) (codeSlice_head d1) d_1 pcd1
            obtain ⟨d_3, bsd3, kd3, hbsd3, pcd3, md3, rd3⟩ := ex_beq_jal (regions := regs4) (by unfold IDX_W4_BIT_CMP_DONE; omega)
              (by unfold IDX_W4_BIT_DESC; omega) .x13 .x0 (codeSlice_head d2) (codeSlice_head (codeSlice_tail d2)) d_2 (by simpa only [Nat.add_assoc, Nat.reduceAdd] using pcd2)
            have hd2_13 : d_2.getReg .x13 = BitVec.ofNat 64 (i &&& 2 ^ sStage) := by
              rw [rd2_13, rd1 .x8, hpres7 .x8 (by decide), h8, rd1 .x6, hpres7 .x6 (by decide), h6, bv_and_ofNat hi64 h2s64]
            have hand_lt : i &&& 2 ^ sStage < 2 ^ 64 := lt_of_le_of_lt Nat.and_le_left hi64
            have hmd3 : d_3.mem = s0.mem := (md3.trans (md2.trans md1)).trans hm7
            have hpresD3 : ∀ r, r ∉ [.x9, .x10, .x11, .x12, .x13, .x14, .x31] → d_3.getReg r = s0.getReg r := fun r hr =>
              (rd3 r).trans ((rd2 r (fun h => hr (by subst h; decide))).trans ((rd1 r).trans (hpres7 r hr)))
            have hd3_10 := (rd3 .x10).trans ((rd2 .x10 (by decide)).trans ((rd1 .x10).trans h7_10))
            have hd3_11 := (rd3 .x11).trans ((rd2 .x11 (by decide)).trans ((rd1 .x11).trans h7_11))
            have hd3_12 := (rd3 .x12).trans ((rd2 .x12 (by decide)).trans ((rd1 .x12).trans r7_12))
            by_cases hasc : i &&& 2 ^ sStage = 0
            · have hascT : asc = true := by dsimp only [asc]; simp [hasc]
              rw [ite_eq_left (by rw [hd2_13, hasc, MachineState.getReg_x0])] at pcd3
              obtain ⟨d_4, kd4, pcd4, md4, rd4_14, rd4⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BIT_CMP_DONE; omega) .x14 .x0 (by decide) 2 (codeSlice_head d3) d_3 (by simpa only [Nat.add_assoc, Nat.reduceAdd] using pcd3)
              obtain ⟨d_5, bsd5, kd5, hbsd5, pcd5, md5, rd5⟩ := ex_beq_jal (regions := regs4) (by unfold IDX_W4_BIT_CMP_DONE; omega)
                (by unfold IDX_W4_BIT_I_NEXT; omega) .x12 .x14 (codeSlice_head d4) (codeSlice_head (codeSlice_tail d4)) d_4 (by simpa only [Nat.add_assoc, Nat.reduceAdd] using pcd4)
              have hd4_12 : d_4.getReg .x12 = BitVec.ofNat 64 (key5Cmp kI kL) := (rd4 .x12 (by decide)).trans hd3_12
              have hd4_14 : d_4.getReg .x14 = 2#64 := by rw [rd4_14, MachineState.getReg_x0]; decide
              have hmd5 := (md5.trans md4).trans hmd3
              by_cases hcmp2 : key5Cmp kI kL = 2
              · have hns : needSwap = true := hNeedIff.mpr ⟨hcmp0, Or.inl ⟨hascT, hcmp2⟩⟩
                rw [ite_eq_left (by rw [hd4_12, hcmp2, hd4_14])] at pcd5
                obtain ⟨d_6, kd6, pcd6, md6, rd6⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_BIT_CMP_DONE; omega)
                  (by unfold IDX_W4_BIT_DO_SWAP; omega) (codeSlice_head d5) d_5 (by simpa only [Nat.add_assoc, Nat.reduceAdd] using pcd5)
                obtain ⟨sw, w4Wsw, ksw, pcsw, hrsw, cfsw, hswEq, hswOth, rsw⟩ :=
                  bit_swap11_at (regions := regs4) hw3 hiLt hlLt (by omega) d_6 pcd6
                    ((rd6 .x10).trans ((rd5 .x10).trans ((rd4 .x10 (by decide)).trans hd3_10)))
                    ((rd6 .x11).trans ((rd5 .x11).trans ((rd4 .x11 (by decide)).trans hd3_11)))
                    (core0.realizes.of_mem_eq (md6.trans hmd5)) hacc
                have hcfSw : ControlFrame s0 sw (bkzHeap p k a b) := fun slot hsl => (cfsw slot hsl).trans (congrFun (md6.trans hmd5) _)
                have rPres : ∀ r, r ∉ [.x9, .x10, .x11, .x12, .x13, .x14, .x31] → sw.getReg r = s0.getReg r := fun r hr =>
                  (rsw r (fun h => hr (by subst h; decide)) (fun h => hr (by subst h; decide))).trans
                    ((rd6 r).trans ((rd5 r).trans ((rd4 r (fun h => hr (by subst h; decide))).trans (hpresD3 r hr))))
                exact ⟨sw, _, w4Wsw, (((((kd1.trans kd2).trans kd3).trans kd4).trans kd5).trans kd6).trans ksw, by omega, pcsw,
                  core0.of_w4_step ((rPres .x29 (by decide)).trans core0.w3.reg29) ((rPres .x30 (by decide)).trans core0.w3.reg30) hcfSw hrsw,
                  (rPres .x5 (by decide)).trans h5, (rPres .x6 (by decide)).trans h6, (rPres .x7 (by decide)).trans h7, (rPres .x8 (by decide)).trans h8,
                  fun w hw => hswOth w (fun _ _ => ⟨fun h => hw (by rw [h]), fun h => hw (by rw [h])⟩),
                  (fun h => by rw [hns] at h; cases h), fun _ => ⟨hswEq, hswOth⟩⟩
              · have hns : needSwap = false := by
                  cases h : needSwap
                  · rfl
                  · rcases (hNeedIff.mp h).2 with ⟨_, h2⟩ | ⟨hF, _⟩
                    · exact absurd h2 hcmp2
                    · exact absurd (hascT.symm.trans hF) (by decide)
                have hne2 : d_4.getReg .x12 ≠ d_4.getReg .x14 := by
                  rw [hd4_12, hd4_14]; intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
                rw [ite_eq_right hne2] at pcd5
                have rPres : ∀ r, r ∉ [.x9, .x10, .x11, .x12, .x13, .x14, .x31] → d_5.getReg r = s0.getReg r := fun r hr =>
                  (rd5 r).trans ((rd4 r (fun h => hr (by subst h; decide))).trans (hpresD3 r hr))
                exact ⟨d_5, _, w4Words, ((((kd1.trans kd2).trans kd3).trans kd4).trans kd5), by omega, pcd5,
                  core0.of_w4_step ((rPres .x29 (by decide)).trans core0.w3.reg29) ((rPres .x30 (by decide)).trans core0.w3.reg30)
                    (CellControl64.of_memory hmd5) (core0.realizes.of_mem_eq hmd5),
                  (rPres .x5 (by decide)).trans h5, (rPres .x6 (by decide)).trans h6, (rPres .x7 (by decide)).trans h7, (rPres .x8 (by decide)).trans h8,
                  fun _ _ => rfl, fun _ => rfl, fun h => by rw [hns] at h; cases h⟩
            · have hascF : asc = false := by dsimp only [asc]; simp [hasc]
              have hneA : d_2.getReg .x13 ≠ d_2.getReg .x0 := by
                rw [hd2_13, MachineState.getReg_x0]; intro h; have := congrArg BitVec.toNat h
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hand_lt] at this; exact hasc this
              rw [ite_eq_right hneA] at pcd3
              obtain ⟨d_4, kd4, pcd4, md4, rd4_14, rd4⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BIT_DESC; omega) .x14 .x0 (by decide) 1 (codeSlice_head ds0) d_3 pcd3
              obtain ⟨d_5, bsd5, kd5, hbsd5, pcd5, md5, rd5⟩ := ex_beq_jal (regions := regs4) (by unfold IDX_W4_BIT_DESC; omega)
                (by unfold IDX_W4_BIT_I_NEXT; omega) .x12 .x14 (codeSlice_head ds1) (codeSlice_head (codeSlice_tail ds1)) d_4 pcd4
              have hd4_12 : d_4.getReg .x12 = BitVec.ofNat 64 (key5Cmp kI kL) := (rd4 .x12 (by decide)).trans hd3_12
              have hd4_14 : d_4.getReg .x14 = 1#64 := by rw [rd4_14, MachineState.getReg_x0]; decide
              have hmd5 := (md5.trans md4).trans hmd3
              by_cases hcmp1 : key5Cmp kI kL = 1
              · have hns : needSwap = true := hNeedIff.mpr ⟨hcmp0, Or.inr ⟨hascF, hcmp1⟩⟩
                rw [ite_eq_left (by rw [hd4_12, hcmp1, hd4_14])] at pcd5
                obtain ⟨sw, w4Wsw, ksw, pcsw, hrsw, cfsw, hswEq, hswOth, rsw⟩ :=
                  bit_swap11_at (regions := regs4) hw3 hiLt hlLt (by omega) d_5
                    (by simpa only [IDX_W4_BIT_DESC, IDX_W4_BIT_DO_SWAP, Nat.add_assoc, Nat.reduceAdd] using pcd5)
                    ((rd5 .x10).trans ((rd4 .x10 (by decide)).trans hd3_10))
                    ((rd5 .x11).trans ((rd4 .x11 (by decide)).trans hd3_11))
                    (core0.realizes.of_mem_eq hmd5) hacc
                have hcfSw : ControlFrame s0 sw (bkzHeap p k a b) := fun slot hsl => (cfsw slot hsl).trans (congrFun hmd5 _)
                have rPres : ∀ r, r ∉ [.x9, .x10, .x11, .x12, .x13, .x14, .x31] → sw.getReg r = s0.getReg r := fun r hr =>
                  (rsw r (fun h => hr (by subst h; decide)) (fun h => hr (by subst h; decide))).trans
                    ((rd5 r).trans ((rd4 r (fun h => hr (by subst h; decide))).trans (hpresD3 r hr)))
                exact ⟨sw, _, w4Wsw, ((((kd1.trans kd2).trans kd3).trans kd4).trans kd5).trans ksw, by omega, pcsw,
                  core0.of_w4_step ((rPres .x29 (by decide)).trans core0.w3.reg29) ((rPres .x30 (by decide)).trans core0.w3.reg30) hcfSw hrsw,
                  (rPres .x5 (by decide)).trans h5, (rPres .x6 (by decide)).trans h6, (rPres .x7 (by decide)).trans h7, (rPres .x8 (by decide)).trans h8,
                  fun w hw => hswOth w (fun _ _ => ⟨fun h => hw (by rw [h]), fun h => hw (by rw [h])⟩),
                  (fun h => by rw [hns] at h; cases h), fun _ => ⟨hswEq, hswOth⟩⟩
              · have hns : needSwap = false := by
                  cases h : needSwap
                  · rfl
                  · rcases (hNeedIff.mp h).2 with ⟨hT, _⟩ | ⟨_, h1⟩
                    · exact absurd (hascF.symm.trans hT) (by decide)
                    · exact absurd h1 hcmp1
                have hne1 : d_4.getReg .x12 ≠ d_4.getReg .x14 := by
                  rw [hd4_12, hd4_14]; intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
                rw [ite_eq_right hne1] at pcd5
                have rPres : ∀ r, r ∉ [.x9, .x10, .x11, .x12, .x13, .x14, .x31] → d_5.getReg r = s0.getReg r := fun r hr =>
                  (rd5 r).trans ((rd4 r (fun h => hr (by subst h; decide))).trans (hpresD3 r hr))
                exact ⟨d_5, _, w4Words, ((((kd1.trans kd2).trans kd3).trans kd4).trans kd5), by omega, pcd5,
                  core0.of_w4_step ((rPres .x29 (by decide)).trans core0.w3.reg29) ((rPres .x30 (by decide)).trans core0.w3.reg30)
                    (CellControl64.of_memory hmd5) (core0.realizes.of_mem_eq hmd5),
                  (rPres .x5 (by decide)).trans h5, (rPres .x6 (by decide)).trans h6, (rPres .x7 (by decide)).trans h7, (rPres .x8 (by decide)).trans h8,
                  fun _ _ => rfl, fun _ => rfl, fun h => by rw [hns] at h; cases h⟩
        obtain ⟨sB, stB, w4WB, kB, hstB, pcB, coreB, hB5, hB6, hB7, hB8, hBOth, hBNo, hBYes⟩ := hBranchSwap
        refine ⟨sB, _, w4WB, (((k4.trans k5).trans k6).trans k7).trans kB, by omega, pcB, coreB, hB5, hB6, hB7, hB8, hBOth, fun t ht => ?_⟩
        simp only [ht, ↓reduceDIte]
        by_cases hti : t = i
        · subst t; rw [ite_eq_left (by change min i l < i + 1; omega), hpassI]
          cases hns : needSwap
          · rw [hBNo hns]; simpa only [Bool.false_eq_true, ↓reduceIte] using hTblI
          · obtain ⟨hEq, _⟩ := hBYes hns; simp only [↓reduceIte]
            exact ⟨fun u => (hEq u.val (by omega)).1.trans (hTblL.1 u),
                   fun u => by rw [Nat.add_assoc]; exact (hEq (5 + u.val) (by omega)).1.trans (by rw [← Nat.add_assoc]; exact hTblL.2 u)⟩
        · by_cases htl : t = l
          · subst t; rw [ite_eq_left (by rw [hl_xor]; omega), hpassL]
            cases hns : needSwap
            · rw [hBNo hns]; simpa only [Bool.false_eq_true, ↓reduceIte] using hTblL
            · obtain ⟨hEq, _⟩ := hBYes hns; simp only [↓reduceIte]
              exact ⟨fun u => (hEq u.val (by omega)).2.trans (hTblI.1 u),
                     fun u => by rw [Nat.add_assoc]; exact (hEq (5 + u.val) (by omega)).2.trans (by rw [← Nat.add_assoc]; exact hTblI.2 u)⟩
          · have hminEq : (min t (t ^^^ 2 ^ r) < i + 1) ↔ (min t (t ^^^ 2 ^ r) < i) := by
              have hneI : min t (t ^^^ 2 ^ r) ≠ i := by
                intro hm
                rcases min_choice t (t ^^^ 2 ^ r) with h1 | h2
                · exact hti (h1.symm.trans hm)
                · have htx : t ^^^ 2 ^ r = i := h2.symm.trans hm
                  exact htl (by dsimp only [l]; rw [← htx, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
              omega
            have hT := hTbl t ht; simp only [ht, ↓reduceDIte] at hT
            have hKeepT : (∀ u : Fin 5, w4WB ⟨.w4Table, 16 * t + u.val⟩ = w4Words ⟨.w4Table, 16 * t + u.val⟩) ∧
                (∀ u : Fin 6, w4WB ⟨.w4Table, 16 * t + 5 + u.val⟩ = w4Words ⟨.w4Table, 16 * t + 5 + u.val⟩) := by
              cases hns : needSwap
              · rw [hBNo hns]; exact ⟨fun _ => rfl, fun _ => rfl⟩
              · obtain ⟨_, hOth⟩ := hBYes hns
                exact ⟨fun u => hOth _ (fun v hv => ⟨by intro h; injection h with _ h'; omega, by intro h; injection h with _ h'; omega⟩),
                       fun u => hOth _ (fun v hv => ⟨by intro h; injection h with _ h'; omega, by intro h; injection h with _ h'; omega⟩)⟩
            by_cases hm : min t (t ^^^ 2 ^ r) < i
            · rw [ite_eq_left (hminEq.mpr hm)]; rw [ite_eq_left hm] at hT
              exact ⟨fun u => (hKeepT.1 u).trans (hT.1 u), fun u => (hKeepT.2 u).trans (hT.2 u)⟩
            · rw [ite_eq_right (fun h => hm (hminEq.mp h))]; rw [ite_eq_right hm] at hT
              exact ⟨fun u => (hKeepT.1 u).trans (hT.1 u), fun u => (hKeepT.2 u).trans (hT.2 u)⟩
      · -- `i ≥ l`: `BLTU` skips straight to `IDX_W4_BIT_I_NEXT`!
        have hnot9 : ¬ (s2.getReg .x8).toNat < (s2.getReg .x9).toNat := by
          rw [h2_8, h2_9, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt hl64]; exact hil
        rw [ite_eq_right hnot9] at pc3
        refine ⟨s3, 0, w4Words, Cps.refl _ _ _, by decide, pc3,
          core0.of_w4_step ((hpres3 .x29 (by decide)).trans core0.w3.reg29) ((hpres3 .x30 (by decide)).trans core0.w3.reg30)
            (CellControl64.of_memory hm3) (core0.realizes.of_mem_eq hm3),
          (hpres3 .x5 (by decide)).trans h5, (hpres3 .x6 (by decide)).trans h6, (hpres3 .x7 (by decide)).trans h7, (hpres3 .x8 (by decide)).trans h8,
          fun _ _ => rfl, fun t ht => ?_⟩
        have hminNe : min t (t ^^^ 2 ^ r) ≠ i := by
          intro hm
          rcases min_choice t (t ^^^ 2 ^ r) with h1 | h2
          · have hti : t = i := h1.symm.trans hm; subst t
            have hle : i ≤ l := by change i ≤ i ^^^ 2 ^ r; omega
            have hne' : i ≠ l := by dsimp only [l]; intro h; have := congrArg (· ^^^ i) h; simp [Nat.xor_comm, Nat.xor_assoc] at this; exact (Nat.ne_of_gt (Nat.two_pow_pos r)) this.symm
            omega
          · have htx : t ^^^ 2 ^ r = i := h2.symm.trans hm
            have htl : t = l := by dsimp only [l]; rw [← htx, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
            subst t
            have hle : l ≤ i := by omega
            have hlt' : min l (l ^^^ 2 ^ r) ≤ l := Nat.min_le_left _ _
            have hne' : l ≠ i := by dsimp only [l]; intro h; have := congrArg (· ^^^ i) h; simp [Nat.xor_comm, Nat.xor_assoc] at this
            omega
        have hT := hTbl t ht; simp only [ht, ↓reduceDIte] at hT ⊢
        by_cases hm : min t (t ^^^ 2 ^ r) < i
        · rw [ite_eq_left (by omega)]; rw [ite_eq_left hm] at hT; exact hT
        · rw [ite_eq_right (by omega)]; rw [ite_eq_right hm] at hT; exact hT
    obtain ⟨sA, stA, w4WA, kA, hstA, pcA, coreA, hA5, hA6, hA7, hA8, hAOth, hATbl⟩ := hToNext
    obtain ⟨sN1, kN1, pcN1, mN1, rN1_8, rN1⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BIT_I_NEXT; omega) .x8 .x8 (by decide) 1 (codeSlice_head in0) sA pcA
    obtain ⟨sN2, kN2, pcN2, mN2, rN2⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_BIT_I_NEXT; omega) (by unfold IDX_W4_BIT_I_LOOP; omega) (codeSlice_head in1) sN1 pcN1
    have hmN := mN2.trans mN1
    have coreN := coreA.of_w4_step ((rN2 .x29).trans ((rN1 .x29 (by decide)).trans coreA.w3.reg29))
      ((rN2 .x30).trans ((rN1 .x30 (by decide)).trans coreA.w3.reg30)) (CellControl64.of_memory hmN) (coreA.realizes.of_mem_eq hmN)
    obtain ⟨t, stR, w4WR, kR, hstR, pcR, coreR, hR5, hR6, hR7, hROth, hRTbl⟩ :=
      ih (i + 1) sN2 live w3Live w4Live cells w3Cells w4Cells words w3Words w4WA (by omega) pcN2 coreN
        ((rN2 .x5).trans ((rN1 .x5 (by decide)).trans hA5)) ((rN2 .x6).trans ((rN1 .x6 (by decide)).trans hA6))
        ((rN2 .x7).trans ((rN1 .x7 (by decide)).trans hA7)) (by rw [rN2 .x8, rN1_8, hA8, bv_add_one]) hATbl
    refine ⟨t, _, w4WR, (((((k1.trans k2).trans k3).trans kA).trans kN1).trans kN2).trans kR, ?_, pcR, coreR,
      hR5, hR6, hR7, fun w hw => (hROth w hw).trans (hAOth w hw), hRTbl⟩
    have : (rem' + 1) * 140 = rem' * 140 + 140 := by ring
    omega

/-- Middle `j`-loop (`IDX_W4_BIT_J_LOOP → IDX_W4_BIT_K_NEXT`): performs `bitonicStage le m sStage false jLog`. -/
private theorem bit_j_loop_at {maxDim S a b p k mStar : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (hkp : k ≤ p) (hp : p ≤ maxDim) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    {pAlloc eAlloc : Fin mStar → Nat} {muInt : Fin mStar → Fin mStar → Int}
    (sStage : Nat) (hsM : sStage ≤ w4.mLog2) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let keyNat : (Fin 6 → Word) → Nat := babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt
    let le : (Fin 6 → Word) → (Fin 6 → Word) → Bool := fun z1 z2 => decide (keyNat z1 ≤ keyNat z2)
    ∀ (jLog : Nat) (hj : jLog ≤ sStage) (arr : Fin (2 ^ w4.mLog2) → Fin 6 → Word) (s0 : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      s0.pc = pcAt IDX_W4_BIT_J_LOOP →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s0
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      s0.getReg .x5 = BitVec.ofNat 64 (2 ^ w4.mLog2) →
      s0.getReg .x6 = BitVec.ofNat 64 (2 ^ sStage) →
      s0.getReg .x7 = (if jLog = 0 then 0#64 else BitVec.ofNat 64 (2 ^ (jLog - 1))) →
      TableMatches w4 pAlloc eAlloc muInt w4Words (2 ^ w4.mLog2)
        (fun t => if ht : t < 2 ^ w4.mLog2 then arr ⟨t, ht⟩ else fun _ => 0#64) →
      ∃ t st w4Words',
        Cps (w4Image w4 esc) regs4 s0 t st st ∧ st ≤ jLog * (2 ^ w4.mLog2 * 140 + 10) + 4 ∧
        t.pc = pcAt IDX_W4_BIT_K_NEXT ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
          live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words' ∧
        t.getReg .x5 = BitVec.ofNat 64 (2 ^ w4.mLog2) ∧
        t.getReg .x6 = BitVec.ofNat 64 (2 ^ sStage) ∧
        (∀ w : W4Word, w.kind ≠ .w4Table → w4Words' w = w4Words w) ∧
        TableMatches w4 pAlloc eAlloc muInt w4Words' (2 ^ w4.mLog2)
          (fun t => if ht : t < 2 ^ w4.mLog2 then bitonicStage le w4.mLog2 sStage false jLog (by omega) arr ⟨t, ht⟩ else fun _ => 0#64) := by
  intro regs4 keyNat le jLog
  have hw3 := hs.w3_on; have hm57 := w4_mLog2_lt_57 hs
  have sl := w4Segs_BITONIC w4 esc hw3
  have hbj := sl.seg_BIT_J_LOOP; unfold segW4_BIT_J_LOOP at hbj
  obtain ⟨j0, h⟩ := codeSlice_w4Seq_cons hbj; obtain ⟨j1, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at j1
  have hjn := sl.seg_BIT_J_NEXT; unfold segW4_BIT_J_NEXT at hjn
  obtain ⟨jn0, h⟩ := codeSlice_w4Seq_cons hjn; obtain ⟨jn1, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at jn1
  induction jLog with
  | zero =>
    intro _ arr s0 live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hpc0 core0 h5 h6 h7 hTbl
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bne_jal (regions := regs4) (by unfold IDX_W4_BIT_J_LOOP; omega)
      (by unfold IDX_W4_BIT_K_NEXT; omega) .x7 .x0 (codeSlice_head j0) (codeSlice_head (codeSlice_tail j0)) s0 hpc0
    rw [ite_eq_right (not_not.mpr (by rw [h7, MachineState.getReg_x0]; rfl))] at pc1
    exact ⟨s1, bs1, w4Words, k1, by omega, pc1,
      core0.of_w4_step ((r1 .x29).trans core0.w3.reg29) ((r1 .x30).trans core0.w3.reg30) (CellControl64.of_memory m1) (core0.realizes.of_mem_eq m1),
      (r1 .x5).trans h5, (r1 .x6).trans h6, fun _ _ => rfl, hTbl⟩
  | succ r ih =>
    intro hr arr s0 live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hpc0 core0 h5 h6 h7 hTbl
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h7
    have h2r64 : 2 ^ r < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bne_jal (regions := regs4) (by unfold IDX_W4_BIT_J_LOOP; omega)
      (by unfold IDX_W4_BIT_K_NEXT; omega) .x7 .x0 (codeSlice_head j0) (codeSlice_head (codeSlice_tail j0)) s0 hpc0
    have hne0 : s0.getReg .x7 ≠ s0.getReg .x0 := by
      rw [h7, MachineState.getReg_x0]; intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2r64] at this; exact (Nat.ne_of_gt (Nat.two_pow_pos r)) this
    rw [ite_eq_left hne0] at pc1
    obtain ⟨s2, k2, pc2, m2, r2_8, r2⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BIT_J_LOOP; omega) .x8 .x0 (by decide) 0 (codeSlice_head j1) s1 pc1
    have hm2 := m2.trans m1
    have core2 := core0.of_w4_step ((r2 .x29 (by decide)).trans ((r1 .x29).trans core0.w3.reg29))
      ((r2 .x30 (by decide)).trans ((r1 .x30).trans core0.w3.reg30)) (CellControl64.of_memory hm2) (core0.realizes.of_mem_eq hm2)
    obtain ⟨s3, st3, w4W3, k3, hst3, pc3, core3, h3_5, h3_6, h3_7, hOth3, hTbl3⟩ :=
      bit_i_loop_at hs hkp hp hm1 hmk sStage r hsM (by omega) arr (2 ^ w4.mLog2) 0 s2
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words (Nat.zero_add _)
        (by simpa only [IDX_W4_BIT_J_LOOP, IDX_W4_BIT_I_LOOP] using pc2) core2
        ((r2 .x5 (by decide)).trans ((r1 .x5).trans h5)) ((r2 .x6 (by decide)).trans ((r1 .x6).trans h6))
        ((r2 .x7 (by decide)).trans ((r1 .x7).trans h7)) (by rw [r2_8, MachineState.getReg_x0]; decide)
        (fun t ht => by simpa using hTbl t ht)
    obtain ⟨s4, k4, pc4, m4, r4_7, r4⟩ := ex_srli (regions := regs4) (by unfold IDX_W4_BIT_J_NEXT; omega) .x7 .x7 (by decide) 1#6 (codeSlice_head jn0) s3 pc3
    obtain ⟨s5, k5, pc5, m5, r5⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_BIT_J_NEXT; omega) (by unfold IDX_W4_BIT_J_LOOP; omega) (codeSlice_head jn1) s4 pc4
    have hm5 := m5.trans m4
    have core5 := core3.of_w4_step ((r5 .x29).trans ((r4 .x29 (by decide)).trans core3.w3.reg29))
      ((r5 .x30).trans ((r4 .x30 (by decide)).trans core3.w3.reg30)) (CellControl64.of_memory hm5) (core3.realizes.of_mem_eq hm5)
    have h5_7 : s5.getReg .x7 = if r = 0 then 0#64 else BitVec.ofNat 64 (2 ^ (r - 1)) := by
      rw [r5 .x7, r4_7, h3_7, bv_shr1_two_pow (by omega)]
    obtain ⟨t, stR, w4WR, kR, hstR, pcR, coreR, hR5, hR6, hROth, hRTbl⟩ :=
      ih (by omega) (bitonicPass le w4.mLog2 sStage r (by omega) false arr) s5
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4W3 pc5 core5
        ((r5 .x5).trans ((r4 .x5 (by decide)).trans h3_5)) ((r5 .x6).trans ((r4 .x6 (by decide)).trans h3_6)) h5_7 hTbl3
    refine ⟨t, _, w4WR, ((((k1.trans k2).trans k3).trans k4).trans k5).trans kR, ?_, pcR, coreR,
      hR5, hR6, fun w hw => (hROth w hw).trans (hOth3 w hw), hRTbl⟩
    have : (r + 1) * (2 ^ w4.mLog2 * 140 + 10) = r * (2 ^ w4.mLog2 * 140 + 10) + (2 ^ w4.mLog2 * 140 + 10) := by ring
    omega

/-- Outer `k`-loop (`IDX_W4_BIT_K_LOOP → IDX_W4_ADJ_SCAN`): produces `iterBitonicSort = bitonicSort`! -/
private theorem bit_k_loop_at {maxDim S a b p k mStar : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (hkp : k ≤ p) (hp : p ≤ maxDim) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    {pAlloc eAlloc : Fin mStar → Nat} {muInt : Fin mStar → Fin mStar → Int}
    (arr0 : Fin (2 ^ w4.mLog2) → Fin 6 → Word) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let keyNat : (Fin 6 → Word) → Nat := babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt
    let le : (Fin 6 → Word) → (Fin 6 → Word) → Bool := fun z1 z2 => decide (keyNat z1 ≤ keyNat z2)
    ∀ (rem sCur : Nat) (s0 : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      (hsum : sCur + rem = w4.mLog2) →
      s0.pc = pcAt IDX_W4_BIT_K_LOOP →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s0
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      s0.getReg .x5 = BitVec.ofNat 64 (2 ^ w4.mLog2) →
      s0.getReg .x6 = BitVec.ofNat 64 (2 ^ (sCur + 1)) →
      TableMatches w4 pAlloc eAlloc muInt w4Words (2 ^ w4.mLog2)
        (fun t => if ht : t < 2 ^ w4.mLog2 then iterBitonicPrefix le w4.mLog2 sCur (by omega) arr0 ⟨t, ht⟩ else fun _ => 0#64) →
      ∃ t st w4Words',
        Cps (w4Image w4 esc) regs4 s0 t st st ∧
        st ≤ rem * (w4.mLog2 * (2 ^ w4.mLog2 * 140 + 10) + 12) + 4 ∧
        t.pc = pcAt IDX_W4_ADJ_SCAN ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
          live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words' ∧
        t.getReg .x5 = BitVec.ofNat 64 (2 ^ w4.mLog2) ∧
        (∀ w : W4Word, w.kind ≠ .w4Table → w4Words' w = w4Words w) ∧
        TableMatches w4 pAlloc eAlloc muInt w4Words' (2 ^ w4.mLog2)
          (fun t => if ht : t < 2 ^ w4.mLog2 then bitonicSort le w4.mLog2 true arr0 ⟨t, ht⟩ else fun _ => 0#64) := by
  intro regs4 keyNat le rem
  have hw3 := hs.w3_on; have hm57 := w4_mLog2_lt_57 hs
  have hM64 : 2 ^ w4.mLog2 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have sl := w4Segs_BITONIC w4 esc hw3
  have hbk := sl.seg_BIT_K_LOOP; unfold segW4_BIT_K_LOOP at hbk
  obtain ⟨k0, h⟩ := codeSlice_w4Seq_cons hbk; obtain ⟨k1, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at k1
  have hkn := sl.seg_BIT_K_NEXT; unfold segW4_BIT_K_NEXT at hkn
  obtain ⟨kn0, h⟩ := codeSlice_w4Seq_cons hkn; obtain ⟨kn1, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at kn1
  induction rem with
  | zero =>
    intro sCur s0 live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc0 core0 h5 h6 hTbl
    have hsEq : sCur = w4.mLog2 := by omega
    have h2s64 : 2 ^ (sCur + 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    obtain ⟨s1, bs1, c1, hbs1, pc1, m1, r1⟩ := ex_sltu_beq_jal (regions := regs4) (by unfold IDX_W4_BIT_K_LOOP; omega)
      (by unfold IDX_W4_ADJ_SCAN; omega) .x5 .x6 (codeSlice_head k0) (codeSlice_head (codeSlice_tail k0)) (codeSlice_head (codeSlice_tail (codeSlice_tail k0))) s0 hpc0
    have hlt : (s0.getReg .x5).toNat < (s0.getReg .x6).toNat := by
      rw [h5, h6, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hM64, Nat.mod_eq_of_lt h2s64]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    rw [ite_eq_left hlt] at pc1
    refine ⟨s1, bs1, w4Words, c1, by omega, pc1,
      core0.of_w4_step ((r1 .x29 (by decide)).trans core0.w3.reg29) ((r1 .x30 (by decide)).trans core0.w3.reg30) (CellControl64.of_memory m1) (core0.realizes.of_mem_eq m1),
      (r1 .x5 (by decide)).trans h5, fun _ _ => rfl, ?_⟩
    subst hsEq
    have hEq := iterBitonicSort_eq_bitonicSort le w4.mLog2 arr0
    unfold iterBitonicSort at hEq; simpa only [hEq] using hTbl
  | succ rem' ih =>
    intro sCur s0 live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc0 core0 h5 h6 hTbl
    have h2s64 : 2 ^ (sCur + 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    obtain ⟨s1, bs1, c1, hbs1, pc1, m1, r1⟩ := ex_sltu_beq_jal (regions := regs4) (by unfold IDX_W4_BIT_K_LOOP; omega)
      (by unfold IDX_W4_ADJ_SCAN; omega) .x5 .x6 (codeSlice_head k0) (codeSlice_head (codeSlice_tail k0)) (codeSlice_head (codeSlice_tail (codeSlice_tail k0))) s0 hpc0
    have hnotlt : ¬ (s0.getReg .x5).toNat < (s0.getReg .x6).toNat := by
      rw [h5, h6, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hM64, Nat.mod_eq_of_lt h2s64]
      exact not_lt_of_ge (Nat.pow_le_pow_right (by decide) (by omega))
    rw [ite_eq_right hnotlt] at pc1
    obtain ⟨s2, c2, pc2, m2, r2_7, r2⟩ := ex_srli (regions := regs4) (by unfold IDX_W4_BIT_K_LOOP; omega) .x7 .x6 (by decide) 1#6 (codeSlice_head k1) s1 pc1
    have h2_7 : s2.getReg .x7 = if sCur + 1 = 0 then 0#64 else BitVec.ofNat 64 (2 ^ (sCur + 1 - 1)) := by
      rw [r2_7, r1 .x6 (by decide), h6, bv_shr1_two_pow (by omega)]
    have hm2 := m2.trans m1
    have core2 := core0.of_w4_step ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans core0.w3.reg29))
      ((r2 .x30 (by decide)).trans ((r1 .x30 (by decide)).trans core0.w3.reg30)) (CellControl64.of_memory hm2) (core0.realizes.of_mem_eq hm2)
    obtain ⟨s3, st3, w4W3, c3, hst3, pc3, core3, h3_5, h3_6, hOth3, hTbl3⟩ :=
      bit_j_loop_at hs hkp hp hm1 hmk (sCur + 1) (by omega) (sCur + 1) le_rfl (iterBitonicPrefix le w4.mLog2 sCur (by omega) arr0) s2
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words
        (by simpa only [IDX_W4_BIT_K_LOOP, IDX_W4_BIT_J_LOOP] using pc2) core2
        ((r2 .x5 (by decide)).trans ((r1 .x5 (by decide)).trans h5)) ((r2 .x6 (by decide)).trans ((r1 .x6 (by decide)).trans h6)) h2_7 hTbl
    obtain ⟨s4, c4, pc4, m4, r4_6, r4⟩ := ex_slli (regions := regs4) (by unfold IDX_W4_BIT_K_NEXT; omega) .x6 .x6 (by decide) 1#6 (codeSlice_head kn0) s3 pc3
    obtain ⟨s5, c5, pc5, m5, r5⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_BIT_K_NEXT; omega) (by unfold IDX_W4_BIT_K_LOOP; omega) (codeSlice_head kn1) s4 pc4
    have hm5 := m5.trans m4
    have core5 := core3.of_w4_step ((r5 .x29).trans ((r4 .x29 (by decide)).trans core3.w3.reg29))
      ((r5 .x30).trans ((r4 .x30 (by decide)).trans core3.w3.reg30)) (CellControl64.of_memory hm5) (core3.realizes.of_mem_eq hm5)
    obtain ⟨t, stR, w4WR, cR, hstR, pcR, coreR, hR5, hROth, hRTbl⟩ :=
      ih (sCur + 1) s5 live w3Live w4Live cells w3Cells w4Cells words w3Words w4W3 (by omega) pc5 core5
        ((r5 .x5).trans ((r4 .x5 (by decide)).trans h3_5))
        (by rw [r5 .x6, r4_6, h3_6, bv_shl1_two_pow (by omega)]) hTbl3
    refine ⟨t, _, w4WR, ((((c1.trans c2).trans c3).trans c4).trans c5).trans cR, ?_, pcR, coreR,
      hR5, fun w hw => (hROth w hw).trans (hOth3 w hw), hRTbl⟩
    have hle1 : (sCur + 1) * (2 ^ w4.mLog2 * 140 + 10) ≤ w4.mLog2 * (2 ^ w4.mLog2 * 140 + 10) :=
      Nat.mul_le_mul_right _ (by omega)
    have hmul : (rem' + 1) * (w4.mLog2 * (2 ^ w4.mLog2 * 140 + 10) + 12) =
        rem' * (w4.mLog2 * (2 ^ w4.mLog2 * 140 + 10) + 12) + (w4.mLog2 * (2 ^ w4.mLog2 * 140 + 10) + 12) := by ring
    omega

/-! ## Section 4: Adjacent Scan (`ADJ_SCAN → IDX_W4_QUERY_INIT`) & Master `blkW4_bitonic_adj_at` -/

/-- Exact specification of `findSome?` over `List.finRange` from index `i` onward. -/
private def adjScanFrom {mLog2 : Nat} (keyNat : (Fin 6 → Word) → Nat)
    (sorted : Fin (2 ^ mLog2) → Fin 6 → Word) (i : Nat) : Option ((Fin 6 → Word) × (Fin 6 → Word)) :=
  ((List.finRange (2 ^ mLog2 - 1)).drop i).findSome? fun idx =>
    let a := sorted ⟨idx.val, by omega⟩
    let b := sorted ⟨idx.val + 1, by omega⟩
    if keyNat a = keyNat b ∧ a ≠ b then some (a, b) else none

private theorem adjScanFrom_step {mLog2 : Nat} (keyNat : (Fin 6 → Word) → Nat)
    (sorted : Fin (2 ^ mLog2) → Fin 6 → Word) {i : Nat} (hi : i < 2 ^ mLog2 - 1) :
    adjScanFrom keyNat sorted i =
      let a := sorted ⟨i, by omega⟩
      let b := sorted ⟨i + 1, by omega⟩
      if keyNat a = keyNat b ∧ a ≠ b then some (a, b) else adjScanFrom keyNat sorted (i + 1) := by
  unfold adjScanFrom
  have hlen : i < (List.finRange (2 ^ mLog2 - 1)).length := by simp [hi]
  rw [List.drop_eq_getElem_cons hlen, List.findSome?_cons]
  simp only [List.getElem_finRange, Fin.val_cast]
  split_ifs <;> rfl

theorem key5_eq_of_key5ToNat_eq (kA kB : Fin 5 → Word) (h : key5ToNat kA = key5ToNat kB) : kA = kB := by
  have h0 := (key5Cmp_spec kA kB).1.mpr h
  unfold key5Cmp at h0
  by_cases e4 : kA 4 ≠ kB 4
  · rw [ite_eq_left e4] at h0; split_ifs at h0 <;> omega
  · push Not at e4; rw [ite_eq_right (not_not.mpr e4)] at h0
    by_cases e3 : kA 3 ≠ kB 3
    · rw [ite_eq_left e3] at h0; split_ifs at h0 <;> omega
    · push Not at e3; rw [ite_eq_right (not_not.mpr e3)] at h0
      by_cases e2 : kA 2 ≠ kB 2
      · rw [ite_eq_left e2] at h0; split_ifs at h0 <;> omega
      · push Not at e2; rw [ite_eq_right (not_not.mpr e2)] at h0
        by_cases e1 : kA 1 ≠ kB 1
        · rw [ite_eq_left e1] at h0; split_ifs at h0 <;> omega
        · push Not at e1; rw [ite_eq_right (not_not.mpr e1)] at h0
          by_cases e0 : kA 0 ≠ kB 0
          · rw [ite_eq_left e0] at h0; split_ifs at h0 <;> omega
          · push Not at e0; funext u; fin_cases u <;> assumption

private theorem adj_xor6_at {w4 : W4Config} {esc : W4EscParams}
    {regions : Option MemoryRegions} {heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hw3 : w4.bkzCfg.w3Mode = true) {i : Nat} (hiM : i < 2 ^ w4.mLog2) (hi1M : i + 1 < 2 ^ w4.mLog2)
    (zA zB : Fin 6 → Word) (s0 : State)
    (hpc0 : s0.pc = pcAt (IDX_W4_ADJ_LOOP + 43))
    (h10 : s0.getReg .x10 = BitVec.ofNat 64 (heap + W4Region.w4Table.base w4 + 128 * i))
    (h11 : s0.getReg .x11 = BitVec.ofNat 64 (heap + W4Region.w4Table.base w4 + 128 * (i + 1)))
    (hZA : ∀ u : Fin 6, w4Words ⟨.w4Table, 16 * i + 5 + u.val⟩ = zA u)
    (hZB : ∀ u : Fin 6, w4Words ⟨.w4Table, 16 * (i + 1) + 5 + u.val⟩ = zB u)
    (hreal : W4Realizes w4 s0 heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (hacc : W4Access w4 (w4Image w4 esc) regions heap) :
    ∃ t, Cps (w4Image w4 esc) regions s0 t 25 25 ∧
      t.pc = pcAt (IDX_W4_ADJ_LOOP + 68) ∧ t.mem = s0.mem ∧
      t.getReg .x14 = ((((((0#64 ||| (zA 0 ^^^ zB 0)) ||| (zA 1 ^^^ zB 1)) |||
        (zA 2 ^^^ zB 2)) ||| (zA 3 ^^^ zB 3)) ||| (zA 4 ^^^ zB 4)) ||| (zA 5 ^^^ zB 5)) ∧
      (∀ r, r ∉ [.x12, .x13, .x14] → t.getReg r = s0.getReg r) := by
  have hal := (w4Segs_BITONIC w4 esc hw3).seg_ADJ_LOOP; unfold segW4_ADJ_LOOP at hal
  have h := (codeSlice_w4Seq_cons hal).2; have h := (codeSlice_w4Seq_cons h).2
  have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
  have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
  have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
  have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
  have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
  have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
  have xinit := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have s0a := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have s0b := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have s0c := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have s0d := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have s1a := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have s1b := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have s1c := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have s1d := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have s2a := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have s2b := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have s2c := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have s2d := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have s3a := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have s3b := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have s3c := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have s3d := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have s4a := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have s4b := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have s4c := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have s4d := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have s5a := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have s5b := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have s5c := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have s5d := (codeSlice_w4Seq_cons h).1
  simp only [List.length_cons, List.length_nil, len_w4LoadTblPtr, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at xinit s0a s0b s0c s0d s1a s1b s1c s1d s2a s2b s2c s2d s3a s3b s3c s3d s4a s4b s4c s4d s5a s5b s5c s5d
  obtain ⟨x0, cx0, pcx0, mx0, rx0_14, rx0⟩ := ex_addi (regions := regions) (by unfold IDX_W4_ADJ_LOOP; omega) .x14 .x0 (by decide) 0 (codeSlice_head xinit) s0 hpc0
  have xorStep : ∀ (off : Nat) (u : Fin 6) (accW : Word) (sA : State),
      off + 4 < 2 ^ 40 →
      CodeSlice (w4Image w4 esc) off [.LD .x12 .x10 (BitVec.ofNat 12 (8 * (5 + u.val)))] →
      CodeSlice (w4Image w4 esc) (off + 1) [.LD .x13 .x11 (BitVec.ofNat 12 (8 * (5 + u.val)))] →
      CodeSlice (w4Image w4 esc) (off + 2) [.XOR .x12 .x12 .x13] →
      CodeSlice (w4Image w4 esc) (off + 3) [.OR .x14 .x14 .x12] →
      sA.pc = pcAt off → sA.mem = s0.mem → sA.getReg .x10 = s0.getReg .x10 → sA.getReg .x11 = s0.getReg .x11 → sA.getReg .x14 = accW →
      ∃ sB, Cps (w4Image w4 esc) regions sA sB 4 4 ∧ sB.pc = pcAt (off + 4) ∧ sB.mem = s0.mem ∧
        sB.getReg .x14 = accW ||| (zA u ^^^ zB u) ∧
        (∀ r, r ∉ [.x12, .x13, .x14] → sB.getReg r = sA.getReg r) := by
    intro off u accW sA hob l0 l1 l2 l3 hpcA hmA h10A h11A h14A
    obtain ⟨b1, kb1, pcb1, mb1, rb1_12, rb1⟩ := ex_w4_ld_tbl_word (by omega) .x12 .x10 (by decide) hiM (by omega) (codeSlice_head l0) sA hpcA (h10A.trans h10) (hreal.of_mem_eq hmA) hacc
    obtain ⟨b2, kb2, pcb2, mb2, rb2_13, rb2⟩ := ex_w4_ld_tbl_word (by omega) .x13 .x11 (by decide) hi1M (by omega) (codeSlice_head l1) b1 pcb1 ((rb1 .x11 (by decide)).trans (h11A.trans h11)) (hreal.of_mem_eq (mb1.trans hmA)) hacc
    obtain ⟨b3, kb3, pcb3, mb3, rb3_12, rb3⟩ := ex_xor (regions := regions) (by omega) .x12 .x12 .x13 (by decide) (codeSlice_head l2) b2 pcb2
    obtain ⟨b4, kb4, pcb4, mb4, rb4_14, rb4⟩ := ExecutionBabai.ex_or (regions := regions) (by omega) .x14 .x14 .x12 (by decide) (codeSlice_head l3) b3 pcb3
    refine ⟨b4, ((kb1.trans kb2).trans kb3).trans kb4, by simpa [Nat.add_assoc] using pcb4,
      mb4.trans (mb3.trans (mb2.trans (mb1.trans hmA))), ?_,
      fun r hr => (rb4 r (fun h => hr (by subst h; decide))).trans ((rb3 r (fun h => hr (by subst h; decide))).trans ((rb2 r (fun h => hr (by subst h; decide))).trans (rb1 r (fun h => hr (by subst h; decide)))))⟩
    rw [rb4_14, rb3 .x14 (by decide), rb2 .x14 (by decide), rb1 .x14 (by decide), h14A,
      rb3_12, rb2 .x12 (by decide), rb1_12, rb2_13,
      show 16 * i + (5 + u.val) = 16 * i + 5 + u.val by omega, hZA u,
      show 16 * (i + 1) + (5 + u.val) = 16 * (i + 1) + 5 + u.val by omega, hZB u]
  have hx0_10 := rx0 .x10 (by decide)
  have hx0_11 := rx0 .x11 (by decide)
  obtain ⟨x1, cx1, pcx1, mx1, rx1_14, rx1⟩ := xorStep (IDX_W4_ADJ_LOOP + 44) ⟨0, by decide⟩ 0#64 x0 (by unfold IDX_W4_ADJ_LOOP; omega) s0a s0b s0c s0d (by simpa [Nat.add_assoc, Nat.reduceAdd] using pcx0) mx0 hx0_10 hx0_11 (by rw [rx0_14, MachineState.getReg_x0]; decide)
  obtain ⟨x2, cx2, pcx2, mx2, rx2_14, rx2⟩ := xorStep (IDX_W4_ADJ_LOOP + 48) ⟨1, by decide⟩ _ x1 (by unfold IDX_W4_ADJ_LOOP; omega) s1a s1b s1c s1d (by simpa [Nat.add_assoc, Nat.reduceAdd] using pcx1) mx1 ((rx1 .x10 (by decide)).trans hx0_10) ((rx1 .x11 (by decide)).trans hx0_11) rx1_14
  obtain ⟨x3, cx3, pcx3, mx3, rx3_14, rx3⟩ := xorStep (IDX_W4_ADJ_LOOP + 52) ⟨2, by decide⟩ _ x2 (by unfold IDX_W4_ADJ_LOOP; omega) s2a s2b s2c s2d (by simpa [Nat.add_assoc, Nat.reduceAdd] using pcx2) mx2 ((rx2 .x10 (by decide)).trans ((rx1 .x10 (by decide)).trans hx0_10)) ((rx2 .x11 (by decide)).trans ((rx1 .x11 (by decide)).trans hx0_11)) rx2_14
  obtain ⟨x4, cx4, pcx4, mx4, rx4_14, rx4⟩ := xorStep (IDX_W4_ADJ_LOOP + 56) ⟨3, by decide⟩ _ x3 (by unfold IDX_W4_ADJ_LOOP; omega) s3a s3b s3c s3d (by simpa [Nat.add_assoc, Nat.reduceAdd] using pcx3) mx3 ((rx3 .x10 (by decide)).trans ((rx2 .x10 (by decide)).trans ((rx1 .x10 (by decide)).trans hx0_10))) ((rx3 .x11 (by decide)).trans ((rx2 .x11 (by decide)).trans ((rx1 .x11 (by decide)).trans hx0_11))) rx3_14
  obtain ⟨x5, cx5, pcx5, mx5, rx5_14, rx5⟩ := xorStep (IDX_W4_ADJ_LOOP + 60) ⟨4, by decide⟩ _ x4 (by unfold IDX_W4_ADJ_LOOP; omega) s4a s4b s4c s4d (by simpa [Nat.add_assoc, Nat.reduceAdd] using pcx4) mx4 ((rx4 .x10 (by decide)).trans ((rx3 .x10 (by decide)).trans ((rx2 .x10 (by decide)).trans ((rx1 .x10 (by decide)).trans hx0_10)))) ((rx4 .x11 (by decide)).trans ((rx3 .x11 (by decide)).trans ((rx2 .x11 (by decide)).trans ((rx1 .x11 (by decide)).trans hx0_11)))) rx4_14
  obtain ⟨x6, cx6, pcx6, mx6, rx6_14, rx6⟩ := xorStep (IDX_W4_ADJ_LOOP + 64) ⟨5, by decide⟩ _ x5 (by unfold IDX_W4_ADJ_LOOP; omega) s5a s5b s5c s5d (by simpa [Nat.add_assoc, Nat.reduceAdd] using pcx5) mx5 ((rx5 .x10 (by decide)).trans ((rx4 .x10 (by decide)).trans ((rx3 .x10 (by decide)).trans ((rx2 .x10 (by decide)).trans ((rx1 .x10 (by decide)).trans hx0_10))))) ((rx5 .x11 (by decide)).trans ((rx4 .x11 (by decide)).trans ((rx3 .x11 (by decide)).trans ((rx2 .x11 (by decide)).trans ((rx1 .x11 (by decide)).trans hx0_11))))) rx5_14
  exact ⟨x6, (((((cx0.trans cx1).trans cx2).trans cx3).trans cx4).trans cx5).trans cx6,
    by simpa [Nat.add_assoc, Nat.reduceAdd] using pcx6, mx6, rx6_14,
    fun r hr => (rx6 r hr).trans ((rx5 r hr).trans ((rx4 r hr).trans ((rx3 r hr).trans ((rx2 r hr).trans ((rx1 r hr).trans (rx0 r (fun h => hr (by subst h; decide))))))))⟩

private theorem adj_hit_store_at {w4 : W4Config} {esc : W4EscParams}
    {regions : Option MemoryRegions} {heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hw3 : w4.bkzCfg.w3Mode = true)
    (hvP : ∀ u < 28, W4WordKind.w4Persist.toRegion.base w4 + 8 * u < 2 ^ 44)
    {i : Nat} (hiM : i < 2 ^ w4.mLog2) (hi1M : i + 1 < 2 ^ w4.mLog2)
    (zA zB : Fin 6 → Word) (s0 : State)
    (hpc0 : s0.pc = pcAt (IDX_W4_ADJ_LOOP + 70))
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (h10 : s0.getReg .x10 = BitVec.ofNat 64 (heap + W4Region.w4Table.base w4 + 128 * i))
    (h11 : s0.getReg .x11 = BitVec.ofNat 64 (heap + W4Region.w4Table.base w4 + 128 * (i + 1)))
    (hZA : ∀ u : Fin 6, w4Words ⟨.w4Table, 16 * i + 5 + u.val⟩ = zA u)
    (hZB : ∀ u : Fin 6, w4Words ⟨.w4Table, 16 * (i + 1) + 5 + u.val⟩ = zB u)
    (hreal : W4Realizes w4 s0 heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (hacc : W4Access w4 (w4Image w4 esc) regions heap) :
    ∃ t w4WB, Cps (w4Image w4 esc) regions s0 t 131 131 ∧
      t.pc = pcAt IDX_W4_QUERY_INIT ∧
      W4Realizes w4 t heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4WB ∧
      ControlFrame s0 t heap ∧
      (∀ w : W4Word, w ≠ ⟨.w4Persist, 6⟩ → (∀ u < 12, w ≠ ⟨.w4Persist, 16 + u⟩) → w4WB w = w4Words w) ∧
      w4WB ⟨.w4Persist, 6⟩ = 1#64 ∧
      (∀ u : Fin 6, w4WB ⟨.w4Persist, 16 + u.val⟩ = zA u) ∧
      (∀ u : Fin 6, w4WB ⟨.w4Persist, 22 + u.val⟩ = zB u) ∧
      (∀ r, r ∉ [.x12, .x13, .x15, .x31] → t.getReg r = s0.getReg r) := by
  have hal := (w4Segs_BITONIC w4 esc hw3).seg_ADJ_LOOP; unfold segW4_ADJ_LOOP at hal
  have h := (codeSlice_w4Seq_cons hal).2; have h := (codeSlice_w4Seq_cons h).2
  have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
  have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
  have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
  have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
  have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
  have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
  have h := (codeSlice_w4Seq_cons h).2
  have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
  have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
  have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
  have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
  have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
  have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
  have h := (codeSlice_w4Seq_cons h).2
  have hf1 := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have hf2 := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have w0a := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have w0b := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have w0c := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have w0d := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have w1a := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have w1b := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have w1c := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have w1d := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have w2a := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have w2b := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have w2c := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have w2d := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have w3a := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have w3b := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have w3c := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have w3d := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have w4a := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have w4b := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have w4c := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have w4d := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have w5a := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have w5b := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have w5c := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have w5d := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
  have hjDone := (codeSlice_w4Seq_cons h).1
  simp only [List.length_cons, List.length_nil, len_w4LoadTblPtr, len_w4SdConst, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at hf1 hf2 w0a w0b w0c w0d w1a w1b w1c w1d w2a w2b w2c w2d w3a w3b w3c w3d w4a w4b w4c w4d w5a w5b w5c w5d hjDone
  obtain ⟨h1, ch1, pch1, mh1, rh1_15, rh1⟩ := ex_addi (regions := regions) (by unfold IDX_W4_ADJ_LOOP; omega) .x15 .x0 (by decide) 1 (codeSlice_head hf1) s0 hpc0
  obtain ⟨h2, ch2, pch2, hrh2, cfh2, rh2⟩ := ex_w4_sd_const_slice (regions := regions) (start := IDX_W4_ADJ_LOOP + 71) (by unfold IDX_W4_ADJ_LOOP; omega)
    .x15 (by decide) .w4Persist 6 (by change 6 < 32; decide) (hvP 6 (by decide))
    (by simpa [W4WordKind.toRegion] using hf2) h1 (by simpa [Nat.add_assoc, Nat.reduceAdd] using pch1)
    ((rh1 .x29 (by decide)).trans h29) (hreal.of_mem_eq mh1) hacc
  rw [show h1.getReg .x15 = 1#64 by rw [rh1_15, MachineState.getReg_x0]; decide] at hrh2
  have copyPair : ∀ (off : Nat) (u : Fin 6) (sA : State) (w4WA : W4Word → Word),
      off + 20 < 2 ^ 40 →
      CodeSlice (w4Image w4 esc) off [.LD .x12 .x10 (BitVec.ofNat 12 (8 * (5 + u.val)))] →
      CodeSlice (w4Image w4 esc) (off + 1) (w4SdConst .x12 (W4Region.w4Persist.base w4 + 8 * (16 + u.val))) →
      CodeSlice (w4Image w4 esc) (off + 10) [.LD .x13 .x11 (BitVec.ofNat 12 (8 * (5 + u.val)))] →
      CodeSlice (w4Image w4 esc) (off + 11) (w4SdConst .x13 (W4Region.w4Persist.base w4 + 8 * (22 + u.val))) →
      sA.pc = pcAt off → sA.getReg .x29 = BitVec.ofNat 64 heap →
      sA.getReg .x10 = BitVec.ofNat 64 (heap + W4Region.w4Table.base w4 + 128 * i) →
      sA.getReg .x11 = BitVec.ofNat 64 (heap + W4Region.w4Table.base w4 + 128 * (i + 1)) →
      W4Realizes w4 sA heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4WA →
      w4WA ⟨.w4Table, 16 * i + 5 + u.val⟩ = zA u → w4WA ⟨.w4Table, 16 * (i + 1) + 5 + u.val⟩ = zB u →
      ∃ sB w4WB, Cps (w4Image w4 esc) regions sA sB 20 20 ∧ sB.pc = pcAt (off + 20) ∧
        W4Realizes w4 sB heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4WB ∧
        w4WB ⟨.w4Persist, 16 + u.val⟩ = zA u ∧ w4WB ⟨.w4Persist, 22 + u.val⟩ = zB u ∧
        (∀ x : W4Word, x ≠ ⟨.w4Persist, 16 + u.val⟩ → x ≠ ⟨.w4Persist, 22 + u.val⟩ → w4WB x = w4WA x) ∧
        ControlFrame sA sB heap ∧ (∀ r, r ∉ [.x12, .x13, .x31] → sB.getReg r = sA.getReg r) := by
    intro off u sA w4WA hob l0 l1 l2 l3 hpcA h29A h10A h11A hrA hzA' hzB'
    obtain ⟨b1, kb1, pcb1, mb1, rb1_12, rb1⟩ := ex_w4_ld_tbl_word (by omega) .x12 .x10 (by decide) hiM (by omega) (codeSlice_head l0) sA hpcA h10A hrA hacc
    obtain ⟨b2, kb2, pcb2, hrb2, cfb2, rb2⟩ := ex_w4_sd_const_slice (regions := regions) (by omega) .x12 (by decide) .w4Persist (16 + u.val) (by change 16 + u.val < 32; omega) (hvP (16 + u.val) (by omega)) (by simpa [W4WordKind.toRegion] using l1) b1 pcb1 ((rb1 .x29 (by decide)).trans h29A) (hrA.of_mem_eq mb1) hacc
    rw [rb1_12, show 16 * i + (5 + u.val) = 16 * i + 5 + u.val by omega, hzA'] at hrb2
    obtain ⟨b3, kb3, pcb3, mb3, rb3_13, rb3⟩ := ex_w4_ld_tbl_word (by omega) .x13 .x11 (by decide) hi1M (by omega) (codeSlice_head l2) b2 pcb2 ((rb2 .x11 (by decide)).trans ((rb1 .x11 (by decide)).trans h11A)) hrb2 hacc
    obtain ⟨b4, kb4, pcb4, hrb4, cfb4, rb4⟩ := ex_w4_sd_const_slice (regions := regions) (by omega) .x13 (by decide) .w4Persist (22 + u.val) (by change 22 + u.val < 32; omega) (hvP (22 + u.val) (by omega)) (by simpa [W4WordKind.toRegion] using l3) b3 pcb3 ((rb3 .x29 (by decide)).trans ((rb2 .x29 (by decide)).trans ((rb1 .x29 (by decide)).trans h29A))) (hrb2.of_mem_eq mb3) hacc
    rw [rb3_13, show 16 * (i + 1) + (5 + u.val) = 16 * (i + 1) + 5 + u.val by omega, ite_eq_right (by intro h; injection h with hk; cases hk), hzB'] at hrb4
    have hne1622 : (⟨.w4Persist, 16 + u.val⟩ : W4Word) ≠ ⟨.w4Persist, 22 + u.val⟩ := fun h => by injection h with _ h'; omega
    refine ⟨b4, _, ((kb1.trans kb2).trans kb3).trans kb4, by simpa [Nat.add_assoc] using pcb4, hrb4,
      by rw [ite_eq_right hne1622, ite_eq_left rfl], by rw [ite_eq_left rfl], fun x h1' h2' => by rw [ite_eq_right h2', ite_eq_right h1'],
      fun slot hsl => (cfb4 slot hsl).trans ((congrFun mb3 _).trans ((cfb2 slot hsl).trans (congrFun mb1 _))),
      fun r hr => (rb4 r (fun h => hr (by subst h; decide))).trans ((rb3 r (fun h => hr (by subst h; decide))).trans ((rb2 r (fun h => hr (by subst h; decide))).trans (rb1 r (fun h => hr (by subst h; decide)))))⟩
  have hh2_29 := (rh2 .x29 (by decide)).trans ((rh1 .x29 (by decide)).trans h29)
  have hh2_10 := (rh2 .x10 (by decide)).trans ((rh1 .x10 (by decide)).trans h10)
  have hh2_11 := (rh2 .x11 (by decide)).trans ((rh1 .x11 (by decide)).trans h11)
  have htp : ∀ (a b : Nat), (⟨.w4Table, a⟩ : W4Word) ≠ ⟨.w4Persist, b⟩ := fun _ _ h => by injection h with hk; cases hk
  have hnePP : ∀ a b : Nat, a ≠ b → (⟨.w4Persist, a⟩ : W4Word) ≠ ⟨.w4Persist, b⟩ := fun _ _ h h' => h (by injection h')
  obtain ⟨cp0, wc0, kcp0, pcp0, hrcp0, hca0, hcb0, hco0, cfcp0, rcp0⟩ := copyPair (IDX_W4_ADJ_LOOP + 80) ⟨0, by decide⟩ h2 _ (by unfold IDX_W4_ADJ_LOOP; omega) w0a w0b w0c w0d (by simpa [Nat.add_assoc, Nat.reduceAdd] using pch2) hh2_29 hh2_10 hh2_11 hrh2 (by rw [ite_eq_right (htp _ _)]; exact hZA ⟨0, by decide⟩) (by rw [ite_eq_right (htp _ _)]; exact hZB ⟨0, by decide⟩)
  obtain ⟨cp1, wc1, kcp1, pcp1, hrcp1, hca1, hcb1, hco1, cfcp1, rcp1⟩ := copyPair (IDX_W4_ADJ_LOOP + 100) ⟨1, by decide⟩ cp0 wc0 (by unfold IDX_W4_ADJ_LOOP; omega) w1a w1b w1c w1d (by simpa [Nat.add_assoc, Nat.reduceAdd] using pcp0) ((rcp0 .x29 (by decide)).trans hh2_29) ((rcp0 .x10 (by decide)).trans hh2_10) ((rcp0 .x11 (by decide)).trans hh2_11) hrcp0 ((hco0 _ (htp _ _) (htp _ _)).trans (by rw [ite_eq_right (htp _ _)]; exact hZA ⟨1, by decide⟩)) ((hco0 _ (htp _ _) (htp _ _)).trans (by rw [ite_eq_right (htp _ _)]; exact hZB ⟨1, by decide⟩))
  obtain ⟨cp2, wc2, kcp2, pcp2, hrcp2, hca2, hcb2, hco2, cfcp2, rcp2⟩ := copyPair (IDX_W4_ADJ_LOOP + 120) ⟨2, by decide⟩ cp1 wc1 (by unfold IDX_W4_ADJ_LOOP; omega) w2a w2b w2c w2d (by simpa [Nat.add_assoc, Nat.reduceAdd] using pcp1) ((rcp1 .x29 (by decide)).trans ((rcp0 .x29 (by decide)).trans hh2_29)) ((rcp1 .x10 (by decide)).trans ((rcp0 .x10 (by decide)).trans hh2_10)) ((rcp1 .x11 (by decide)).trans ((rcp0 .x11 (by decide)).trans hh2_11)) hrcp1 ((hco1 _ (htp _ _) (htp _ _)).trans ((hco0 _ (htp _ _) (htp _ _)).trans (by rw [ite_eq_right (htp _ _)]; exact hZA ⟨2, by decide⟩))) ((hco1 _ (htp _ _) (htp _ _)).trans ((hco0 _ (htp _ _) (htp _ _)).trans (by rw [ite_eq_right (htp _ _)]; exact hZB ⟨2, by decide⟩)))
  obtain ⟨cp3, wc3, kcp3, pcp3, hrcp3, hca3, hcb3, hco3, cfcp3, rcp3⟩ := copyPair (IDX_W4_ADJ_LOOP + 140) ⟨3, by decide⟩ cp2 wc2 (by unfold IDX_W4_ADJ_LOOP; omega) w3a w3b w3c w3d (by simpa [Nat.add_assoc, Nat.reduceAdd] using pcp2) ((rcp2 .x29 (by decide)).trans ((rcp1 .x29 (by decide)).trans ((rcp0 .x29 (by decide)).trans hh2_29))) ((rcp2 .x10 (by decide)).trans ((rcp1 .x10 (by decide)).trans ((rcp0 .x10 (by decide)).trans hh2_10))) ((rcp2 .x11 (by decide)).trans ((rcp1 .x11 (by decide)).trans ((rcp0 .x11 (by decide)).trans hh2_11))) hrcp2 ((hco2 _ (htp _ _) (htp _ _)).trans ((hco1 _ (htp _ _) (htp _ _)).trans ((hco0 _ (htp _ _) (htp _ _)).trans (by rw [ite_eq_right (htp _ _)]; exact hZA ⟨3, by decide⟩)))) ((hco2 _ (htp _ _) (htp _ _)).trans ((hco1 _ (htp _ _) (htp _ _)).trans ((hco0 _ (htp _ _) (htp _ _)).trans (by rw [ite_eq_right (htp _ _)]; exact hZB ⟨3, by decide⟩))))
  obtain ⟨cp4, wc4, kcp4, pcp4, hrcp4, hca4, hcb4, hco4, cfcp4, rcp4⟩ := copyPair (IDX_W4_ADJ_LOOP + 160) ⟨4, by decide⟩ cp3 wc3 (by unfold IDX_W4_ADJ_LOOP; omega) w4a w4b w4c w4d (by simpa [Nat.add_assoc, Nat.reduceAdd] using pcp3) ((rcp3 .x29 (by decide)).trans ((rcp2 .x29 (by decide)).trans ((rcp1 .x29 (by decide)).trans ((rcp0 .x29 (by decide)).trans hh2_29)))) ((rcp3 .x10 (by decide)).trans ((rcp2 .x10 (by decide)).trans ((rcp1 .x10 (by decide)).trans ((rcp0 .x10 (by decide)).trans hh2_10)))) ((rcp3 .x11 (by decide)).trans ((rcp2 .x11 (by decide)).trans ((rcp1 .x11 (by decide)).trans ((rcp0 .x11 (by decide)).trans hh2_11)))) hrcp3 ((hco3 _ (htp _ _) (htp _ _)).trans ((hco2 _ (htp _ _) (htp _ _)).trans ((hco1 _ (htp _ _) (htp _ _)).trans ((hco0 _ (htp _ _) (htp _ _)).trans (by rw [ite_eq_right (htp _ _)]; exact hZA ⟨4, by decide⟩))))) ((hco3 _ (htp _ _) (htp _ _)).trans ((hco2 _ (htp _ _) (htp _ _)).trans ((hco1 _ (htp _ _) (htp _ _)).trans ((hco0 _ (htp _ _) (htp _ _)).trans (by rw [ite_eq_right (htp _ _)]; exact hZB ⟨4, by decide⟩)))))
  obtain ⟨cp5, wc5, kcp5, pcp5, hrcp5, hca5, hcb5, hco5, cfcp5, rcp5⟩ := copyPair (IDX_W4_ADJ_LOOP + 180) ⟨5, by decide⟩ cp4 wc4 (by unfold IDX_W4_ADJ_LOOP; omega) w5a w5b w5c w5d (by simpa [Nat.add_assoc, Nat.reduceAdd] using pcp4) ((rcp4 .x29 (by decide)).trans ((rcp3 .x29 (by decide)).trans ((rcp2 .x29 (by decide)).trans ((rcp1 .x29 (by decide)).trans ((rcp0 .x29 (by decide)).trans hh2_29))))) ((rcp4 .x10 (by decide)).trans ((rcp3 .x10 (by decide)).trans ((rcp2 .x10 (by decide)).trans ((rcp1 .x10 (by decide)).trans ((rcp0 .x10 (by decide)).trans hh2_10))))) ((rcp4 .x11 (by decide)).trans ((rcp3 .x11 (by decide)).trans ((rcp2 .x11 (by decide)).trans ((rcp1 .x11 (by decide)).trans ((rcp0 .x11 (by decide)).trans hh2_11))))) hrcp4 ((hco4 _ (htp _ _) (htp _ _)).trans ((hco3 _ (htp _ _) (htp _ _)).trans ((hco2 _ (htp _ _) (htp _ _)).trans ((hco1 _ (htp _ _) (htp _ _)).trans ((hco0 _ (htp _ _) (htp _ _)).trans (by rw [ite_eq_right (htp _ _)]; exact hZA ⟨5, by decide⟩)))))) ((hco4 _ (htp _ _) (htp _ _)).trans ((hco3 _ (htp _ _) (htp _ _)).trans ((hco2 _ (htp _ _) (htp _ _)).trans ((hco1 _ (htp _ _) (htp _ _)).trans ((hco0 _ (htp _ _) (htp _ _)).trans (by rw [ite_eq_right (htp _ _)]; exact hZB ⟨5, by decide⟩))))))
  obtain ⟨sEnd, cEnd, pcEnd, mEnd, rEnd⟩ := ex_jal_x0 (regions := regions) (idx := IDX_W4_ADJ_LOOP + 200) (tgt := IDX_W4_QUERY_INIT)
    (by unfold IDX_W4_ADJ_LOOP; omega) (by unfold IDX_W4_QUERY_INIT; omega) (codeSlice_head hjDone) cp5 (by simpa [Nat.add_assoc, Nat.reduceAdd] using pcp5)
  refine ⟨sEnd, wc5, (((((((ch1.trans ch2).trans kcp0).trans kcp1).trans kcp2).trans kcp3).trans kcp4).trans kcp5).trans cEnd,
    pcEnd, hrcp5.of_mem_eq mEnd,
    fun slot hsl => (congrFun mEnd _).trans ((cfcp5 slot hsl).trans ((cfcp4 slot hsl).trans ((cfcp3 slot hsl).trans ((cfcp2 slot hsl).trans ((cfcp1 slot hsl).trans ((cfcp0 slot hsl).trans ((cfh2 slot hsl).trans (congrFun mh1 _)))))))),
    fun w hw6 hwu => (hco5 w (hwu 5 (by decide)) (hwu 11 (by decide))).trans
      ((hco4 w (hwu 4 (by decide)) (hwu 10 (by decide))).trans
      ((hco3 w (hwu 3 (by decide)) (hwu 9 (by decide))).trans
      ((hco2 w (hwu 2 (by decide)) (hwu 8 (by decide))).trans
      ((hco1 w (hwu 1 (by decide)) (hwu 7 (by decide))).trans
      ((hco0 w (hwu 0 (by decide)) (hwu 6 (by decide))).trans (ite_eq_right hw6)))))),
    (hco5 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans
      ((hco4 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans
      ((hco3 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans
      ((hco2 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans
      ((hco1 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans
      ((hco0 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans (ite_eq_left rfl)))))),
    ?_, ?_,
    fun r hr => (rEnd r).trans ((rcp5 r (fun h => hr ((by decide : ∀ x ∈ ([.x12, .x13, .x31] : List Reg), x ∈ [.x12, .x13, .x15, .x31]) r h))).trans
      ((rcp4 r (fun h => hr ((by decide : ∀ x ∈ ([.x12, .x13, .x31] : List Reg), x ∈ [.x12, .x13, .x15, .x31]) r h))).trans
      ((rcp3 r (fun h => hr ((by decide : ∀ x ∈ ([.x12, .x13, .x31] : List Reg), x ∈ [.x12, .x13, .x15, .x31]) r h))).trans
      ((rcp2 r (fun h => hr ((by decide : ∀ x ∈ ([.x12, .x13, .x31] : List Reg), x ∈ [.x12, .x13, .x15, .x31]) r h))).trans
      ((rcp1 r (fun h => hr ((by decide : ∀ x ∈ ([.x12, .x13, .x31] : List Reg), x ∈ [.x12, .x13, .x15, .x31]) r h))).trans
      ((rcp0 r (fun h => hr ((by decide : ∀ x ∈ ([.x12, .x13, .x31] : List Reg), x ∈ [.x12, .x13, .x15, .x31]) r h))).trans
      ((rh2 r (fun h => hr (by subst h; decide))).trans (rh1 r (fun h => hr (by subst h; decide))))))))))⟩
  · intro u; fin_cases u
    · exact (hco5 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans ((hco4 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans ((hco3 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans ((hco2 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans ((hco1 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans hca0))))
    · exact (hco5 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans ((hco4 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans ((hco3 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans ((hco2 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans hca1)))
    · exact (hco5 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans ((hco4 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans ((hco3 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans hca2))
    · exact (hco5 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans ((hco4 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans hca3)
    · exact (hco5 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans hca4
    · exact hca5
  · intro u; fin_cases u
    · exact (hco5 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans ((hco4 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans ((hco3 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans ((hco2 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans ((hco1 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans hcb0))))
    · exact (hco5 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans ((hco4 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans ((hco3 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans ((hco2 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans hcb1)))
    · exact (hco5 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans ((hco4 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans ((hco3 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans hcb2))
    · exact (hco5 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans ((hco4 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans hcb3)
    · exact (hco5 _ (hnePP _ _ (by decide)) (hnePP _ _ (by decide))).trans hcb4
    · exact hcb5

private theorem adj_chk_keys_at {w4 : W4Config} {esc : W4EscParams}
    {regions : Option MemoryRegions} {heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hw3 : w4.bkzCfg.w3Mode = true) {i : Nat} (hiM : i < 2 ^ w4.mLog2) (hi1M : i + 1 < 2 ^ w4.mLog2)
    (kA kB : Fin 5 → Word) (s0 : State)
    (hpc0 : s0.pc = pcAt (IDX_W4_ADJ_LOOP + 23))
    (h10 : s0.getReg .x10 = BitVec.ofNat 64 (heap + W4Region.w4Table.base w4 + 128 * i))
    (h11 : s0.getReg .x11 = BitVec.ofNat 64 (heap + W4Region.w4Table.base w4 + 128 * (i + 1)))
    (hKA : ∀ u : Fin 5, w4Words ⟨.w4Table, 16 * i + u.val⟩ = kA u)
    (hKB : ∀ u : Fin 5, w4Words ⟨.w4Table, 16 * (i + 1) + u.val⟩ = kB u)
    (hreal : W4Realizes w4 s0 heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (hacc : W4Access w4 (w4Image w4 esc) regions heap) :
    (kA = kB → ∃ t st, Cps (w4Image w4 esc) regions s0 t st st ∧ st ≤ 20 ∧
      t.pc = pcAt (IDX_W4_ADJ_LOOP + 43) ∧ t.mem = s0.mem ∧
      (∀ r, r ≠ .x12 → r ≠ .x13 → t.getReg r = s0.getReg r)) ∧
    (kA ≠ kB → ∃ t st, Cps (w4Image w4 esc) regions s0 t st st ∧ st ≤ 20 ∧
      t.pc = pcAt IDX_W4_ADJ_NEXT ∧ t.mem = s0.mem ∧
      (∀ r, r ≠ .x12 → r ≠ .x13 → t.getReg r = s0.getReg r)) := by
  have hal := (w4Segs_BITONIC w4 esc hw3).seg_ADJ_LOOP; unfold segW4_ADJ_LOOP at hal
  obtain ⟨_, h⟩ := codeSlice_w4Seq_cons hal; obtain ⟨_, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨_, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨_, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨k0a, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨k0b, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨k0c, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨k1a, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨k1b, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨k1c, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨k2a, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨k2b, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨k2c, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨k3a, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨k3b, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨k3c, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨k4a, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨k4b, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨k4c, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LoadTblPtr, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at k0a k0b k0c k1a k1b k1c k2a k2b k2c k3a k3b k3c k4a k4b k4c
  have chkKey : ∀ (off : Nat) (u : Fin 5) (sA : State),
      off + 4 < 2 ^ 18 →
      CodeSlice (w4Image w4 esc) off [.LD .x12 .x10 (BitVec.ofNat 12 (8 * u.val))] →
      CodeSlice (w4Image w4 esc) (off + 1) [.LD .x13 .x11 (BitVec.ofNat 12 (8 * u.val))] →
      CodeSlice (w4Image w4 esc) (off + 2) [.BEQ .x12 .x13 8, .JAL .x0 (jalOff (off + 3) IDX_W4_ADJ_NEXT)] →
      sA.pc = pcAt off → sA.mem = s0.mem → sA.getReg .x10 = s0.getReg .x10 → sA.getReg .x11 = s0.getReg .x11 →
      (kA u = kB u → ∃ sB bs, Cps (w4Image w4 esc) regions sA sB (2 + bs) (2 + bs) ∧ bs ≤ 2 ∧
        sB.pc = pcAt (off + 4) ∧ sB.mem = s0.mem ∧ (∀ r, r ≠ .x12 → r ≠ .x13 → sB.getReg r = sA.getReg r)) ∧
      (kA u ≠ kB u → ∃ sB bs, Cps (w4Image w4 esc) regions sA sB (2 + bs) (2 + bs) ∧ bs ≤ 2 ∧
        sB.pc = pcAt IDX_W4_ADJ_NEXT ∧ sB.mem = s0.mem ∧ (∀ r, r ≠ .x12 → r ≠ .x13 → sB.getReg r = sA.getReg r)) := by
    intro off u sA hob l0 l1 l2 hpcA hmA h10A h11A
    obtain ⟨b1, kb1, pcb1, mb1, rb1_12, rb1⟩ := ex_w4_ld_tbl_word (by omega) .x12 .x10 (by decide) hiM (by omega) (codeSlice_head l0) sA hpcA (h10A.trans h10) (hreal.of_mem_eq hmA) hacc
    obtain ⟨b2, kb2, pcb2, mb2, rb2_13, rb2⟩ := ex_w4_ld_tbl_word (by omega) .x13 .x11 (by decide) hi1M (by omega) (codeSlice_head l1) b1 pcb1 ((rb1 .x11 (by decide)).trans (h11A.trans h11)) (hreal.of_mem_eq (mb1.trans hmA)) hacc
    obtain ⟨b3, bs3, kb3, hbs3, pcb3, mb3, rb3⟩ := ex_beq_jal (regions := regions) (by omega) (by unfold IDX_W4_ADJ_NEXT; omega)
      .x12 .x13 (codeSlice_head l2) (codeSlice_head (codeSlice_tail l2)) b2 pcb2
    have h12 : b2.getReg .x12 = kA u := (rb2 .x12 (by decide)).trans (rb1_12.trans (hKA u))
    have h13 : b2.getReg .x13 = kB u := rb2_13.trans (hKB u)
    have hmb := mb3.trans (mb2.trans (mb1.trans hmA))
    have hpr : ∀ r, r ≠ .x12 → r ≠ .x13 → b3.getReg r = sA.getReg r := fun r h1 h2 => (rb3 r).trans ((rb2 r h2).trans (rb1 r h1))
    exact ⟨fun heq => by rw [ite_eq_left (by rw [h12, h13, heq])] at pcb3; exact ⟨b3, bs3, (kb1.trans kb2).trans kb3, hbs3, by simpa [Nat.add_assoc] using pcb3, hmb, hpr⟩,
           fun hne => by rw [ite_eq_right (by rw [h12, h13]; exact hne)] at pcb3; exact ⟨b3, bs3, (kb1.trans kb2).trans kb3, hbs3, pcb3, hmb, hpr⟩⟩
  have hck0 := chkKey (IDX_W4_ADJ_LOOP + 23) ⟨0, by decide⟩ s0 (by unfold IDX_W4_ADJ_LOOP; omega) k0a k0b k0c hpc0 rfl rfl rfl
  by_cases e0 : kA 0 ≠ kB 0
  · obtain ⟨b, bs, cb, hbs, pcb, mb, rb⟩ := hck0.2 e0
    exact ⟨fun heq => absurd (congrFun heq 0) e0, fun _ => ⟨b, _, cb, by omega, pcb, mb, rb⟩⟩
  · push Not at e0; obtain ⟨q0, bq0, cq0, hbq0, pcq0, mq0, rq0⟩ := hck0.1 e0
    have hck1 := chkKey (IDX_W4_ADJ_LOOP + 27) ⟨1, by decide⟩ q0 (by unfold IDX_W4_ADJ_LOOP; omega) k1a k1b k1c (by simpa [Nat.add_assoc, Nat.reduceAdd] using pcq0) mq0 (rq0 .x10 (by decide) (by decide)) (rq0 .x11 (by decide) (by decide))
    by_cases e1 : kA 1 ≠ kB 1
    · obtain ⟨b, bs, cb, hbs, pcb, mb, rb⟩ := hck1.2 e1
      exact ⟨fun heq => absurd (congrFun heq 1) e1, fun _ => ⟨b, _, cq0.trans cb, by omega, pcb, mb, fun r h1 h2 => (rb r h1 h2).trans (rq0 r h1 h2)⟩⟩
    · push Not at e1; obtain ⟨q1, bq1, cq1, hbq1, pcq1, mq1, rq1⟩ := hck1.1 e1
      have hck2 := chkKey (IDX_W4_ADJ_LOOP + 31) ⟨2, by decide⟩ q1 (by unfold IDX_W4_ADJ_LOOP; omega) k2a k2b k2c (by simpa [Nat.add_assoc, Nat.reduceAdd] using pcq1) mq1 ((rq1 .x10 (by decide) (by decide)).trans (rq0 .x10 (by decide) (by decide))) ((rq1 .x11 (by decide) (by decide)).trans (rq0 .x11 (by decide) (by decide)))
      by_cases e2 : kA 2 ≠ kB 2
      · obtain ⟨b, bs, cb, hbs, pcb, mb, rb⟩ := hck2.2 e2
        exact ⟨fun heq => absurd (congrFun heq 2) e2, fun _ => ⟨b, _, (cq0.trans cq1).trans cb, by omega, pcb, mb, fun r h1 h2 => (rb r h1 h2).trans ((rq1 r h1 h2).trans (rq0 r h1 h2))⟩⟩
      · push Not at e2; obtain ⟨q2, bq2, cq2, hbq2, pcq2, mq2, rq2⟩ := hck2.1 e2
        have hck3 := chkKey (IDX_W4_ADJ_LOOP + 35) ⟨3, by decide⟩ q2 (by unfold IDX_W4_ADJ_LOOP; omega) k3a k3b k3c (by simpa [Nat.add_assoc, Nat.reduceAdd] using pcq2) mq2 ((rq2 .x10 (by decide) (by decide)).trans ((rq1 .x10 (by decide) (by decide)).trans (rq0 .x10 (by decide) (by decide)))) ((rq2 .x11 (by decide) (by decide)).trans ((rq1 .x11 (by decide) (by decide)).trans (rq0 .x11 (by decide) (by decide))))
        by_cases e3 : kA 3 ≠ kB 3
        · obtain ⟨b, bs, cb, hbs, pcb, mb, rb⟩ := hck3.2 e3
          exact ⟨fun heq => absurd (congrFun heq 3) e3, fun _ => ⟨b, _, ((cq0.trans cq1).trans cq2).trans cb, by omega, pcb, mb, fun r h1 h2 => (rb r h1 h2).trans ((rq2 r h1 h2).trans ((rq1 r h1 h2).trans (rq0 r h1 h2)))⟩⟩
        · push Not at e3; obtain ⟨q3, bq3, cq3, hbq3, pcq3, mq3, rq3⟩ := hck3.1 e3
          have hck4 := chkKey (IDX_W4_ADJ_LOOP + 39) ⟨4, by decide⟩ q3 (by unfold IDX_W4_ADJ_LOOP; omega) k4a k4b k4c (by simpa [Nat.add_assoc, Nat.reduceAdd] using pcq3) mq3 ((rq3 .x10 (by decide) (by decide)).trans ((rq2 .x10 (by decide) (by decide)).trans ((rq1 .x10 (by decide) (by decide)).trans (rq0 .x10 (by decide) (by decide))))) ((rq3 .x11 (by decide) (by decide)).trans ((rq2 .x11 (by decide) (by decide)).trans ((rq1 .x11 (by decide) (by decide)).trans (rq0 .x11 (by decide) (by decide)))))
          by_cases e4 : kA 4 ≠ kB 4
          · obtain ⟨b, bs, cb, hbs, pcb, mb, rb⟩ := hck4.2 e4
            exact ⟨fun heq => absurd (congrFun heq 4) e4, fun _ => ⟨b, _, (((cq0.trans cq1).trans cq2).trans cq3).trans cb, by omega, pcb, mb, fun r h1 h2 => (rb r h1 h2).trans ((rq3 r h1 h2).trans ((rq2 r h1 h2).trans ((rq1 r h1 h2).trans (rq0 r h1 h2))))⟩⟩
          · push Not at e4; obtain ⟨q4, bq4, cq4, hbq4, pcq4, mq4, rq4⟩ := hck4.1 e4
            have hk5 : kA = kB := by funext u; fin_cases u <;> assumption
            exact ⟨fun _ => ⟨q4, _, (((cq0.trans cq1).trans cq2).trans cq3).trans cq4, by omega,
              by simpa [Nat.add_assoc, Nat.reduceAdd] using pcq4, mq4,
              fun r h1 h2 => (rq4 r h1 h2).trans ((rq3 r h1 h2).trans ((rq2 r h1 h2).trans ((rq1 r h1 h2).trans (rq0 r h1 h2))))⟩,
              fun hne => absurd hk5 hne⟩

/-- Adjacent duplicate scan loop (`IDX_W4_ADJ_LOOP → IDX_W4_QUERY_INIT`) matching `adjScanFrom`! -/
private theorem adj_loop_at {maxDim S a b p k mStar : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (hkp : k ≤ p) (hp : p ≤ maxDim) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    {pAlloc eAlloc : Fin mStar → Nat} {muInt : Fin mStar → Fin mStar → Int}
    (sorted : Fin (2 ^ w4.mLog2) → Fin 6 → Word) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let keyNat : (Fin 6 → Word) → Nat := babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt
    ∀ (rem i : Nat) (s0 : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      i + rem = 2 ^ w4.mLog2 - 1 →
      s0.pc = pcAt IDX_W4_ADJ_LOOP →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s0
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      s0.getReg .x6 = BitVec.ofNat 64 (2 ^ w4.mLog2 - 1) →
      s0.getReg .x7 = BitVec.ofNat 64 i →
      w4Words ⟨.w4Persist, 6⟩ = 0#64 →
      TableMatches w4 pAlloc eAlloc muInt w4Words (2 ^ w4.mLog2)
        (fun t => if ht : t < 2 ^ w4.mLog2 then sorted ⟨t, ht⟩ else fun _ => 0#64) →
      ∃ t st w4Words',
        Cps (w4Image w4 esc) regs4 s0 t st st ∧ st ≤ rem * 85 + 220 ∧
        t.pc = pcAt IDX_W4_QUERY_INIT ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
          live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words' ∧
        (∀ w : W4Word, w ≠ ⟨.w4Persist, 6⟩ → (∀ u < 12, w ≠ ⟨.w4Persist, 16 + u⟩) → w4Words' w = w4Words w) ∧
        (match adjScanFrom keyNat sorted i with
          | none => w4Words' ⟨.w4Persist, 6⟩ = 0#64
          | some (z1, z2) => w4Words' ⟨.w4Persist, 6⟩ = 1#64 ∧
              (∀ u : Fin 6, w4Words' ⟨.w4Persist, 16 + u.val⟩ = z1 u) ∧
              (∀ u : Fin 6, w4Words' ⟨.w4Persist, 22 + u.val⟩ = z2 u)) := by
  intro regs4 keyNat rem
  have hacc := hs.w4Access hkp hp; have hw3 := hs.w3_on; have hm57 := w4_mLog2_lt_57 hs
  have hM57 : 2 ^ w4.mLog2 ≤ 2 ^ 57 := Nat.pow_le_pow_right (by decide) (by omega)
  have hM64 : 2 ^ w4.mLog2 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hvTbl := hs.w4Region_base_lt_44 .w4Table
  have hvP : ∀ u < 28, W4WordKind.w4Persist.toRegion.base w4 + 8 * u < 2 ^ 44 := fun u hu =>
    hs.w4Word_offset_lt_44 .w4Persist (by decide) u (by change u < 32; omega)
  have sl := w4Segs_BITONIC w4 esc hw3
  have hSlices :
      CodeSlice (w4Image w4 esc) IDX_W4_ADJ_LOOP [.BLTU .x7 .x6 8, .JAL .x0 (jalOff (IDX_W4_ADJ_LOOP + 1) IDX_W4_QUERY_INIT)] ∧
      CodeSlice (w4Image w4 esc) (IDX_W4_ADJ_LOOP + 2) (w4LoadTblPtr .x10 .x7 (W4Region.w4Table.base w4)) ∧
      CodeSlice (w4Image w4 esc) (IDX_W4_ADJ_LOOP + 12) [.ADDI .x8 .x7 1] ∧
      CodeSlice (w4Image w4 esc) (IDX_W4_ADJ_LOOP + 13) (w4LoadTblPtr .x11 .x8 (W4Region.w4Table.base w4)) ∧
      CodeSlice (w4Image w4 esc) (IDX_W4_ADJ_LOOP + 68) [.BNE .x14 .x0 8, .JAL .x0 (jalOff 11921 IDX_W4_ADJ_NEXT)] := by
    have hal := sl.seg_ADJ_LOOP; unfold segW4_ADJ_LOOP at hal
    have a0 := (codeSlice_w4Seq_cons hal).1; have h := (codeSlice_w4Seq_cons hal).2
    have a1 := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
    have a2 := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
    have a3 := (codeSlice_w4Seq_cons h).1; have h := (codeSlice_w4Seq_cons h).2
    have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
    have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
    have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
    have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
    have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
    have h := (codeSlice_w4Seq_cons h).2
    have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
    have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
    have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
    have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
    have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
    have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2; have h := (codeSlice_w4Seq_cons h).2
    have hbne14 := (codeSlice_w4Seq_cons h).1
    simp only [List.length_cons, List.length_nil, len_w4LoadTblPtr, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at a1 a2 a3 hbne14
    exact ⟨a0, a1, a2, a3, hbne14⟩
  obtain ⟨a0, a1, a2, a3, hbne14⟩ := hSlices
  have han := sl.seg_ADJ_NEXT; unfold segW4_ADJ_NEXT at han
  obtain ⟨an0, h⟩ := codeSlice_w4Seq_cons han; obtain ⟨an1, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at an1
  induction rem with
  | zero =>
    intro i s0 live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc0 core0 h6 h7 hHit0 hTbl
    obtain ⟨s1, bs1, c1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_ADJ_LOOP; omega)
      (by unfold IDX_W4_QUERY_INIT; omega) .x7 .x6 (codeSlice_head a0) (codeSlice_head (codeSlice_tail a0)) s0 hpc0
    have hnotlt : ¬ (s0.getReg .x7).toNat < (s0.getReg .x6).toNat := by
      rw [h7, h6, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnotlt] at pc1
    have hnone : adjScanFrom keyNat sorted i = none := by
      unfold adjScanFrom; rw [List.drop_eq_nil_of_le (by simp; omega)]; rfl
    refine ⟨s1, bs1, w4Words, c1, by omega, pc1,
      core0.of_w4_step ((r1 .x29).trans core0.w3.reg29) ((r1 .x30).trans core0.w3.reg30) (CellControl64.of_memory m1) (core0.realizes.of_mem_eq m1),
      fun _ _ _ => rfl, by rw [hnone]; exact hHit0⟩
  | succ rem' ih =>
    intro i s0 live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hsum hpc0 core0 h6 h7 hHit0 hTbl
    have hiLt : i < 2 ^ w4.mLog2 - 1 := by omega
    have hiM : i < 2 ^ w4.mLog2 := by omega
    have hi1M : i + 1 < 2 ^ w4.mLog2 := by omega
    let zA := sorted ⟨i, hiM⟩
    let zB := sorted ⟨i + 1, hi1M⟩
    let kA := babaiSeedKey5 w4.wMuDigits pAlloc eAlloc muInt zA
    let kB := babaiSeedKey5 w4.wMuDigits pAlloc eAlloc muInt zB
    have hTA := hTbl i hiM; simp only [hiM, ↓reduceDIte] at hTA
    have hTB := hTbl (i + 1) hi1M; simp only [hi1M, ↓reduceDIte] at hTB
    obtain ⟨s1, bs1, c1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regs4) (by unfold IDX_W4_ADJ_LOOP; omega)
      (by unfold IDX_W4_QUERY_INIT; omega) .x7 .x6 (codeSlice_head a0) (codeSlice_head (codeSlice_tail a0)) s0 hpc0
    have hlt6 : (s0.getReg .x7).toNat < (s0.getReg .x6).toNat := by
      rw [h7, h6, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hiLt
    rw [ite_eq_left hlt6] at pc1
    obtain ⟨s2, c2, pc2, m2, r2_10, r2⟩ := ex_w4_load_tbl_ptr_slice (regions := regs4) (by unfold IDX_W4_ADJ_LOOP; omega)
      .x10 .x7 (by decide) (by decide) (by decide) (by decide) hvTbl (lt_of_lt_of_le hiM hM57) a1 s1 pc1
      ((r1 .x29).trans core0.w3.reg29) ((r1 .x7).trans h7)
    have hpc2' : s2.pc = pcAt (IDX_W4_ADJ_LOOP + 12) := by simpa only [Nat.add_assoc, Nat.reduceAdd] using pc2
    obtain ⟨s3, c3, pc3, m3, r3_8, r3⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_ADJ_LOOP; omega) .x8 .x7 (by decide) 1 (codeSlice_head a2) s2 hpc2'
    have hpc3' : s3.pc = pcAt (IDX_W4_ADJ_LOOP + 13) := by simpa only [Nat.add_assoc, Nat.reduceAdd] using pc3
    have h3_8 : s3.getReg .x8 = BitVec.ofNat 64 (i + 1) := by rw [r3_8, r2 .x7 (by decide) (by decide), r1 .x7, h7, bv_add_one]
    have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r3 .x29 (by decide)).trans ((r2 .x29 (by decide) (by decide)).trans ((r1 .x29).trans core0.w3.reg29))
    obtain ⟨s4, c4, pc4, m4, r4_11, r4⟩ := ex_w4_load_tbl_ptr_slice (regions := regs4) (start := IDX_W4_ADJ_LOOP + 13) (by unfold IDX_W4_ADJ_LOOP; omega)
      .x11 .x8 (by decide) (by decide) (by decide) (by decide) hvTbl (lt_of_lt_of_le hi1M hM57) a3 s3 hpc3' h3_29 h3_8
    have hm4 : s4.mem = s0.mem := m4.trans (m3.trans (m2.trans m1))
    have h4_10 : s4.getReg .x10 = BitVec.ofNat 64 (bkzHeap p k a b + W4Region.w4Table.base w4 + 128 * i) :=
      (r4 .x10 (by decide) (by decide)).trans ((r3 .x10 (by decide)).trans r2_10)
    have h4_11 : s4.getReg .x11 = BitVec.ofNat 64 (bkzHeap p k a b + W4Region.w4Table.base w4 + 128 * (i + 1)) := r4_11
    have hpres4 : ∀ r, r ∉ [.x8, .x10, .x11, .x31] → s4.getReg r = s0.getReg r := fun r hr =>
      (r4 r (fun h => hr (by subst h; decide)) (fun h => hr (by subst h; decide))).trans
        ((r3 r (fun h => hr (by subst h; decide))).trans ((r2 r (fun h => hr (by subst h; decide)) (fun h => hr (by subst h; decide))).trans (r1 r)))
    have contNext : ∀ (sN : State) (stN : Nat),
        Cps (w4Image w4 esc) regs4 s0 sN stN stN → stN ≤ 80 → sN.pc = pcAt IDX_W4_ADJ_NEXT → sN.mem = s0.mem →
        sN.getReg .x6 = s0.getReg .x6 → sN.getReg .x7 = s0.getReg .x7 →
        sN.getReg .x29 = s0.getReg .x29 → sN.getReg .x30 = s0.getReg .x30 →
        ¬ (keyNat zA = keyNat zB ∧ zA ≠ zB) →
        ∃ t st w4Words',
          Cps (w4Image w4 esc) regs4 s0 t st st ∧ st ≤ (rem' + 1) * 85 + 220 ∧
          t.pc = pcAt IDX_W4_QUERY_INIT ∧
          W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
            live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words' ∧
          (∀ w : W4Word, w ≠ ⟨.w4Persist, 6⟩ → (∀ u < 12, w ≠ ⟨.w4Persist, 16 + u⟩) → w4Words' w = w4Words w) ∧
          (match adjScanFrom keyNat sorted i with
            | none => w4Words' ⟨.w4Persist, 6⟩ = 0#64
            | some (z1, z2) => w4Words' ⟨.w4Persist, 6⟩ = 1#64 ∧
                (∀ u : Fin 6, w4Words' ⟨.w4Persist, 16 + u.val⟩ = z1 u) ∧
                (∀ u : Fin 6, w4Words' ⟨.w4Persist, 22 + u.val⟩ = z2 u)) := by
      intro sN stN cN hstN pcN mN rN6 rN7 rN29 rN30 hno
      obtain ⟨sI1, cI1, pcI1, mI1, rI1_7, rI1⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_ADJ_NEXT; omega) .x7 .x7 (by decide) 1 (codeSlice_head an0) sN pcN
      obtain ⟨sI2, cI2, pcI2, mI2, rI2⟩ := ex_jal_x0 (regions := regs4) (idx := 12054) (tgt := IDX_W4_ADJ_LOOP) (by decide) (by unfold IDX_W4_ADJ_LOOP; omega) (by simpa only [IDX_W4_ADJ_NEXT, Nat.reduceAdd] using codeSlice_head an1) sI1 (by simpa only [IDX_W4_ADJ_NEXT, Nat.reduceAdd] using pcI1)
      have hmI := mI2.trans (mI1.trans mN)
      have coreI := core0.of_w4_step ((rI2 .x29).trans ((rI1 .x29 (by decide)).trans (rN29.trans core0.w3.reg29)))
        ((rI2 .x30).trans ((rI1 .x30 (by decide)).trans (rN30.trans core0.w3.reg30))) (CellControl64.of_memory hmI) (core0.realizes.of_mem_eq hmI)
      obtain ⟨t, stR, w4WR, cR, hstR, pcR, coreR, hROth, hRMatch⟩ :=
        ih (i + 1) sI2 live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words (by omega) pcI2 coreI
          ((rI2 .x6).trans ((rI1 .x6 (by decide)).trans (rN6.trans h6))) (by rw [rI2 .x7, rI1_7, rN7, h7, bv_add_one]) hHit0 hTbl
      have hmul85 : (rem' + 1) * 85 = rem' * 85 + 85 := Nat.add_mul rem' 1 85
      have hstLe : stN + 1 + 1 + stR ≤ (rem' + 1) * 85 + 220 := by
        rw [hmul85]; exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hstN le_rfl) le_rfl) hstR) (by omega)
      have hstep : adjScanFrom keyNat sorted i = adjScanFrom keyNat sorted (i + 1) := by
        rw [adjScanFrom_step keyNat sorted hiLt]; exact ite_eq_right hno
      refine ⟨t, _, w4WR, ((cN.trans cI1).trans cI2).trans cR, hstLe, pcR, coreR, hROth, ?_⟩
      rw [hstep]
      exact hRMatch
    have hc4 := ((c1.trans c2).trans c3).trans c4
    have hck := adj_chk_keys_at (regions := regs4) hw3 hiM hi1M kA kB s4
      (by simpa only [Nat.add_assoc, Nat.reduceAdd] using pc4) h4_10 h4_11 hTA.1 hTB.1 (core0.realizes.of_mem_eq hm4) hacc
    by_cases hkEq : kA = kB
    · obtain ⟨q4, st4, cq4, hst4, pcq4, mq4, rq4⟩ := hck.1 hkEq
      have hkNatEq : keyNat zA = keyNat zB := congrArg key5ToNat hkEq
      obtain ⟨x6, cx6, pcx6, mx6, rx6_14, rx6⟩ := adj_xor6_at (regions := regs4) hw3 hiM hi1M zA zB q4
        pcq4 ((rq4 .x10 (by decide) (by decide)).trans h4_10) ((rq4 .x11 (by decide) (by decide)).trans h4_11)
        hTA.2 hTB.2 (core0.realizes.of_mem_eq (mq4.trans hm4)) hacc
      have hx6_reg : ∀ r, r ∉ [.x12, .x13, .x14] → x6.getReg r = s4.getReg r := fun r hr =>
        (rx6 r hr).trans (rq4 r (fun h => hr (by subst h; decide)) (fun h => hr (by subst h; decide)))
      obtain ⟨x7, bs7, cx7, hbs7, pcx7, mx7, rx7⟩ := ex_bne_jal (regions := regs4) (by unfold IDX_W4_ADJ_LOOP; omega)
        (by unfold IDX_W4_ADJ_NEXT; omega) .x14 .x0 (codeSlice_head hbne14) (codeSlice_head (codeSlice_tail hbne14)) x6 pcx6
      have hcToX7 := ((hc4.trans cq4).trans cx6).trans cx7
      have hm7 : x7.mem = s0.mem := (mx7.trans mx6).trans (mq4.trans hm4)
      by_cases hzeq : zA = zB
      · have h14_0 : x6.getReg .x14 = x6.getReg .x0 := by
          rw [rx6_14, MachineState.getReg_x0]; exact (seed_or_xor_eq_zero_iff zA zB).mpr hzeq
        rw [ite_eq_right (not_not.mpr h14_0)] at pcx7
        exact contNext x7 _ hcToX7 (by omega) pcx7 hm7
          ((rx7 .x6).trans ((hx6_reg .x6 (by decide)).trans (hpres4 .x6 (by decide))))
          ((rx7 .x7).trans ((hx6_reg .x7 (by decide)).trans (hpres4 .x7 (by decide))))
          ((rx7 .x29).trans ((hx6_reg .x29 (by decide)).trans (hpres4 .x29 (by decide))))
          ((rx7 .x30).trans ((hx6_reg .x30 (by decide)).trans (hpres4 .x30 (by decide))))
          (fun ⟨_, hne⟩ => hne hzeq)
      · have h14_ne : x6.getReg .x14 ≠ x6.getReg .x0 := by
          rw [rx6_14, MachineState.getReg_x0]; intro h; exact hzeq ((seed_or_xor_eq_zero_iff zA zB).mp h)
        rw [ite_eq_left h14_ne] at pcx7
        have h7_29 := (rx7 .x29).trans ((hx6_reg .x29 (by decide)).trans ((hpres4 .x29 (by decide)).trans core0.w3.reg29))
        have h7_30 := (rx7 .x30).trans ((hx6_reg .x30 (by decide)).trans ((hpres4 .x30 (by decide)).trans core0.w3.reg30))
        have h7_10 := (rx7 .x10).trans ((hx6_reg .x10 (by decide)).trans h4_10)
        have h7_11 := (rx7 .x11).trans ((hx6_reg .x11 (by decide)).trans h4_11)
        obtain ⟨sEnd, w4WEnd, cHit, pcEnd, hrEnd, cfEnd, hOthEnd, hFlagEnd, hZAEnd, hZBEnd, rEnd⟩ :=
          adj_hit_store_at (regions := regs4) hw3 hvP hiM hi1M zA zB x7
            (by simpa only [Nat.add_assoc, Nat.reduceAdd] using pcx7) h7_29 h7_10 h7_11 hTA.2 hTB.2
            (core0.realizes.of_mem_eq hm7) hacc
        have hcfEnd : ControlFrame s0 sEnd (bkzHeap p k a b) := fun slot hsl =>
          (cfEnd slot hsl).trans (congrFun hm7 _)
        have hstep : adjScanFrom keyNat sorted i = some (zA, zB) := by
          rw [adjScanFrom_step keyNat sorted hiLt]; exact ite_eq_left ⟨hkNatEq, hzeq⟩
        refine ⟨sEnd, _, w4WEnd, hcToX7.trans cHit, by omega, pcEnd,
          core0.of_w4_step ((rEnd .x29 (by decide)).trans h7_29) ((rEnd .x30 (by decide)).trans h7_30) hcfEnd hrEnd,
          hOthEnd, ?_⟩
        rw [hstep]
        exact ⟨hFlagEnd, hZAEnd, hZBEnd⟩
    · obtain ⟨b, stB, cb, hstB, pcb, mb, rb⟩ := hck.2 hkEq
      exact contNext b _ (hc4.trans cb) (by omega) pcb (mb.trans hm4)
        ((rb .x6 (by decide) (by decide)).trans (hpres4 .x6 (by decide)))
        ((rb .x7 (by decide) (by decide)).trans (hpres4 .x7 (by decide)))
        ((rb .x29 (by decide) (by decide)).trans (hpres4 .x29 (by decide)))
        ((rb .x30 (by decide) (by decide)).trans (hpres4 .x30 (by decide)))
        (fun ⟨hk, _⟩ => hkEq (key5_eq_of_key5ToNat_eq kA kB hk))

/-- Master Bitonic Sort + Adjacent Collision Scan Theorem (`IDX_W4_BITONIC → IDX_W4_QUERY_INIT`). -/
theorem blkW4_bitonic_adj_at {maxDim S a b p k mStar : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (hkp : k ≤ p) (hp : p ≤ maxDim) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    (hmLog1 : 1 ≤ w4.mLog2)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    {pAlloc eAlloc : Fin mStar → Nat} {muInt : Fin mStar → Fin mStar → Int}
    (arr0 : Fin (2 ^ w4.mLog2) → Fin 6 → Word) {s0 : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core0 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s0
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (prep0 : W4PrepState w4 esc bMat mStar hm1 hmk w4Live w4Cells w4Words pAlloc eAlloc muInt)
    (hpc0 : s0.pc = pcAt IDX_W4_BITONIC)
    (hTbl0 : TableMatches w4 pAlloc eAlloc muInt w4Words (2 ^ w4.mLog2)
      (fun t => if ht : t < 2 ^ w4.mLog2 then arr0 ⟨t, ht⟩ else fun _ => 0#64)) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let keyNat : (Fin 6 → Word) → Nat := babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt
    let sorted := bitonicSort (fun z1 z2 => decide (keyNat z1 ≤ keyNat z2)) w4.mLog2 true arr0
    ∃ t st w4Words',
      Cps (w4Image w4 esc) regs4 s0 t st st ∧ st ≤ w4BitonicAdjCap w4 ∧
      t.pc = pcAt IDX_W4_QUERY_INIT ∧
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words' ∧
      W4PrepState w4 esc bMat mStar hm1 hmk w4Live w4Cells w4Words' pAlloc eAlloc muInt ∧
      TableMatches w4 pAlloc eAlloc muInt w4Words' (2 ^ w4.mLog2)
        (fun t => if ht : t < 2 ^ w4.mLog2 then sorted ⟨t, ht⟩ else fun _ => 0#64) ∧
      (match detectAdjCollision w4.mLog2 keyNat sorted with
        | none => w4Words' ⟨.w4Persist, 6⟩ = 0#64
        | some (z1, z2) => w4Words' ⟨.w4Persist, 6⟩ = 1#64 ∧
            (∀ u : Fin 6, w4Words' ⟨.w4Persist, 16 + u.val⟩ = z1 u) ∧
            (∀ u : Fin 6, w4Words' ⟨.w4Persist, 22 + u.val⟩ = z2 u)) := by
  intro regs4 keyNat sorted
  have hacc := hs.w4Access hkp hp; have hw3 := hs.w3_on; have hm57 := w4_mLog2_lt_57 hs
  have hM64 : 2 ^ w4.mLog2 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hvP6 : W4WordKind.w4Persist.toRegion.base w4 + 8 * 6 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4Persist (by decide) 6 (by change 6 < 32; decide)
  have sl := w4Segs_BITONIC w4 esc hw3
  have hb0 := sl.seg_BITONIC; unfold segW4_BITONIC at hb0
  obtain ⟨b0, h⟩ := codeSlice_w4Seq_cons hb0; obtain ⟨b1, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_loadConst11, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at b1
  have has0 := sl.seg_ADJ_SCAN; unfold segW4_ADJ_SCAN at has0
  obtain ⟨as0, h⟩ := codeSlice_w4Seq_cons has0; obtain ⟨as1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨as2, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4SdConst, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at as1 as2
  obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_loadConst11 (regions := regs4) (by unfold IDX_W4_BITONIC; omega) .x5 (by decide) (2 ^ w4.mLog2) hM64 b0 s0 hpc0
  obtain ⟨s2, k2, pc2, m2, r2_6, r2⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BITONIC; omega) .x6 .x0 (by decide) 2 (codeSlice_head b1) s1 pc1
  have hm2 := m2.trans m1
  have core2 := core0.of_w4_step ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans core0.w3.reg29))
    ((r2 .x30 (by decide)).trans ((r1 .x30 (by decide)).trans core0.w3.reg30)) (CellControl64.of_memory hm2) (core0.realizes.of_mem_eq hm2)
  obtain ⟨s3, st3, w4W3, k3, hst3, pc3, core3, h3_5, hOth3, hTbl3⟩ :=
    bit_k_loop_at hs hkp hp hm1 hmk arr0 w4.mLog2 0 s2 live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words
      (Nat.zero_add _) (by simpa only [IDX_W4_BITONIC, IDX_W4_BIT_K_LOOP, Nat.add_assoc, Nat.reduceAdd] using pc2) core2
      ((r2 .x5 (by decide)).trans r1_5) (by rw [r2_6, MachineState.getReg_x0]; decide) hTbl0
  obtain ⟨s4, k4, pc4, hr4, cf4, r4⟩ := ex_w4_sd_const_slice (regions := regs4) (by unfold IDX_W4_ADJ_SCAN; omega)
    .x0 (by decide) .w4Persist 6 (by change 6 < 32; decide) hvP6 (by simpa [W4WordKind.toRegion] using as0) s3 pc3 core3.w3.reg29 core3.realizes hacc
  obtain ⟨s5, k5, pc5, m5, r5_6, r5⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_ADJ_SCAN; omega) .x6 .x5 (by decide) (-1) (codeSlice_head as1) s4 pc4
  obtain ⟨s6, k6, pc6, m6, r6_7, r6⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_ADJ_SCAN; omega) .x7 .x0 (by decide) 0 (codeSlice_head as2) s5 (by simpa only [Nat.add_assoc, Nat.reduceAdd] using pc5)
  have hm6 := m6.trans m5
  have core6 := core3.of_w4_step ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans core3.w3.reg29)))
    ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide)).trans core3.w3.reg30)))
    (fun slot hsl => (congrFun hm6 _).trans (cf4 slot hsl)) (hr4.of_mem_eq hm6)
  have hMpos : 1 ≤ 2 ^ w4.mLog2 := Nat.one_le_two_pow
  have h6_6 : s6.getReg .x6 = BitVec.ofNat 64 (2 ^ w4.mLog2 - 1) := by
    rw [r6 .x6 (by decide), r5_6, r4 .x5 (by decide), h3_5]
    exact bv_sub_one (n := 2 ^ w4.mLog2) hMpos (Nat.pow_lt_pow_right (by decide) (by omega))
  obtain ⟨t, st7, w4W7, k7, hst7, pc7, core7, hOth7, hMatch7⟩ :=
    adj_loop_at hs hkp hp hm1 hmk sorted (2 ^ w4.mLog2 - 1) 0 s6 live w3Live w4Live cells w3Cells w4Cells words w3Words _
      (Nat.zero_add _) (by simpa only [IDX_W4_ADJ_SCAN, IDX_W4_ADJ_LOOP, Nat.add_assoc, Nat.reduceAdd] using pc6) core6 h6_6
      (by rw [r6_7, MachineState.getReg_x0]; decide) (by simp [MachineState.getReg_x0])
      (fun j hj => by
        refine ⟨fun u => ?_, fun u => ?_⟩
        · simp only [(show (⟨.w4Table, 16 * j + u.val⟩ : W4Word) ≠ ⟨.w4Persist, 6⟩ by intro h; cases h), ↓reduceIte]; exact (hTbl3 j hj).1 u
        · simp only [(show (⟨.w4Table, 16 * j + 5 + u.val⟩ : W4Word) ≠ ⟨.w4Persist, 6⟩ by intro h; cases h), ↓reduceIte]; exact (hTbl3 j hj).2 u)
  have hprep7 := w4PrepState_of_words_eq prep0
    ((hOth7 ⟨.w4Persist, 5⟩ (by decide) (fun _ _ h => by injection h with _ h'; omega)).trans (by simp [hOth3 ⟨.w4Persist, 5⟩ (by decide)]))
    ((hOth7 ⟨.w4ZRaw, 7⟩ (by decide) (fun _ _ h => by injection h with hk; cases hk)).trans (by simp [hOth3 ⟨.w4ZRaw, 7⟩ (by decide)]))
    (fun u => (hOth7 ⟨.w4P, u.val⟩ (by intro h; injection h with hk; cases hk) (fun _ _ h => by injection h with hk; cases hk)).trans (by simp [hOth3 ⟨.w4P, u.val⟩ (by intro h; cases h)]))
    (fun u => (hOth7 ⟨.w4E, u.val⟩ (by intro h; injection h with hk; cases hk) (fun _ _ h => by injection h with hk; cases hk)).trans (by simp [hOth3 ⟨.w4E, u.val⟩ (by intro h; cases h)]))
  have hTbl7 : TableMatches w4 pAlloc eAlloc muInt w4W7 (2 ^ w4.mLog2) (fun j => if hj : j < 2 ^ w4.mLog2 then sorted ⟨j, hj⟩ else fun _ => 0#64) := fun j hj =>
    ⟨fun u => (hOth7 ⟨.w4Table, 16 * j + u.val⟩ (by intro h; injection h with hk; cases hk) (fun _ _ h => by injection h with hk; cases hk)).trans (by simp only [(show (⟨.w4Table, 16 * j + u.val⟩ : W4Word) ≠ ⟨.w4Persist, 6⟩ by intro h; cases h), ↓reduceIte]; exact (hTbl3 j hj).1 u),
     fun u => (hOth7 ⟨.w4Table, 16 * j + 5 + u.val⟩ (by intro h; injection h with hk; cases hk) (fun _ _ h => by injection h with hk; cases hk)).trans (by simp only [(show (⟨.w4Table, 16 * j + 5 + u.val⟩ : W4Word) ≠ ⟨.w4Persist, 6⟩ by intro h; cases h), ↓reduceIte]; exact (hTbl3 j hj).2 u)⟩
  have hadjEq : adjScanFrom keyNat sorted 0 = detectAdjCollision w4.mLog2 keyNat sorted := by
    unfold adjScanFrom detectAdjCollision; simp
  rw [hadjEq] at hMatch7
  refine ⟨t, _, w4W7, (((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7, ?_, pc7, core7, hprep7, hTbl7, hMatch7⟩
  unfold w4BitonicAdjCap
  have hle85 : (2 ^ w4.mLog2 - 1) * 85 ≤ 2 ^ w4.mLog2 * 90 := Nat.mul_le_mul (Nat.sub_le _ _) (by decide)
  omega

end HermiteSVP.W4.ExecutionBitonic

#print axioms HermiteSVP.W4.ExecutionBitonic.blkW4_table_fill_at
#print axioms HermiteSVP.W4.ExecutionBitonic.blkW4_bitonic_adj_at
