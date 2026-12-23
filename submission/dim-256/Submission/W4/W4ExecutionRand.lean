import Submission.W4.W4ExecutionBitonic
import Submission.W4.W4ExecutionReconstruct

/-!
# Wave-4 Randomized Query Loop & Master Birthday Engine Execution (`Submission/W4/W4ExecutionRand.lean`)

Verified RV64IM execution of:
1. `blkW4_QUERY_INIT` (`blkW4_query_at`): `IDX_W4_QUERY_INIT → IDX_W4_RECONSTRUCT`,
   exact `RandCps` over `(drawSeed6 w4.eBits).replicate w4.tQueries`, running unconditional
   `DRAW_SEED_SUB` + `BABAI_SUB` + `pow2BinSearch` + collision check matching `detectQueryCollision`.
2. Master **`blkW4_rand_birthday_at`**: `IDX_W4_TABLE_FILL → IDX_W4_DONE_EXIT`,
   composing `blkW4_table_fill_at → blkW4_bitonic_adj_at → blkW4_query_at → blkW4_reconstruct_at`
   via `randCps_bind_map` + `randCps_det_post`, delivering `W4OutputReady` for every outcome AND
   `≥ 99 / 100` probability of `HermiteShortVector gammaNum gammaDen basis w`!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace HermiteSVP.W4.ExecutionRand

open scoped ENNReal BigOperators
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
  HermiteSVP.W4.ExecutionBitonic HermiteSVP.W4.ExecutionReconstruct
  HermiteSVP.Bkz.SlideDualBridge HermiteSVP.Bkz.W3MathBridge HermiteSVP.W4.BabaiSoundness
  HermiteSVP.W4.CleanD HermiteSVP.W4.FastCert HermiteSVP.W4.StrassenCertCheck HermiteSVP.W4.PolyBridge

private theorem codeSlice_w4Seq_cons_eq {img : Image} {s s' : Nat} {a : List Instr} {rest : List (List Instr)}
    (h : CodeSlice img s (w4Seq (a :: rest))) (hs' : s + a.length = s') :
    CodeSlice img s a ∧ CodeSlice img s' (w4Seq rest) := by
  subst hs'; exact codeSlice_w4Seq_cons h

private theorem key5ToNat_eq_of_words {a b : Fin 5 → Word}
    (e0 : a 0 = b 0) (e1 : a 1 = b 1) (e2 : a 2 = b 2) (e3 : a 3 = b 3) (e4 : a 4 = b 4) :
    key5ToNat a = key5ToNat b :=
  congrArg key5ToNat (funext fun u => by fin_cases u; exact e0; exact e1; exact e2; exact e3; exact e4)

private theorem key5ToNat_lt_4 {a b : Fin 5 → Word} (hlt : (a 4).toNat < (b 4).toNat) :
    key5ToNat a < key5ToNat b := by
  have hne : a 4 ≠ b 4 := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  exact (key5Cmp_spec a b).2.1.mp (by unfold key5Cmp; rw [ite_eq_left hne, ite_eq_left hlt])

private theorem key5ToNat_lt_3 {a b : Fin 5 → Word} (e4 : a 4 = b 4) (hlt : (a 3).toNat < (b 3).toNat) :
    key5ToNat a < key5ToNat b := by
  have hne : a 3 ≠ b 3 := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  exact (key5Cmp_spec a b).2.1.mp (by unfold key5Cmp; rw [ite_eq_right (not_not.mpr e4), ite_eq_left hne, ite_eq_left hlt])

private theorem key5ToNat_lt_2 {a b : Fin 5 → Word} (e4 : a 4 = b 4) (e3 : a 3 = b 3) (hlt : (a 2).toNat < (b 2).toNat) :
    key5ToNat a < key5ToNat b := by
  have hne : a 2 ≠ b 2 := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  exact (key5Cmp_spec a b).2.1.mp (by unfold key5Cmp; rw [ite_eq_right (not_not.mpr e4), ite_eq_right (not_not.mpr e3), ite_eq_left hne, ite_eq_left hlt])

private theorem key5ToNat_lt_1 {a b : Fin 5 → Word} (e4 : a 4 = b 4) (e3 : a 3 = b 3) (e2 : a 2 = b 2)
    (hlt : (a 1).toNat < (b 1).toNat) : key5ToNat a < key5ToNat b := by
  have hne : a 1 ≠ b 1 := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  exact (key5Cmp_spec a b).2.1.mp (by unfold key5Cmp; rw [ite_eq_right (not_not.mpr e4), ite_eq_right (not_not.mpr e3), ite_eq_right (not_not.mpr e2), ite_eq_left hne, ite_eq_left hlt])

private theorem key5ToNat_lt_0 {a b : Fin 5 → Word} (e4 : a 4 = b 4) (e3 : a 3 = b 3) (e2 : a 2 = b 2) (e1 : a 1 = b 1)
    (hlt : (a 0).toNat < (b 0).toNat) : key5ToNat a < key5ToNat b := by
  have hne : a 0 ≠ b 0 := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  exact (key5Cmp_spec a b).2.1.mp (by unfold key5Cmp; rw [ite_eq_right (not_not.mpr e4), ite_eq_right (not_not.mpr e3), ite_eq_right (not_not.mpr e2), ite_eq_right (not_not.mpr e1), ite_eq_left hne, ite_eq_left hlt])

private def nextQueryHit (mLog2 : Nat) (keyNat : (Fin 6 → Word) → Nat)
    (sorted : Fin (2 ^ mLog2) → Fin 6 → Word)
    (hitIn : Option ((Fin 6 → Word) × (Fin 6 → Word))) (q : Fin 6 → Word) :
    Option ((Fin 6 → Word) × (Fin 6 → Word)) :=
  match hitIn with
  | some p => some p
  | none =>
    let idx := pow2BinSearch (fun x y => decide (x ≤ y)) keyNat sorted (keyNat q)
    let e := sorted idx
    if keyNat e = keyNat q ∧ e ≠ q then some (e, q) else none

/-- Non-dependent `Option` combiner (avoids Lean generalizing `hHit` into dependent `match hitIn, hHit`). -/
def combineHit (hitIn hitNew : Option ((Fin 6 → Word) × (Fin 6 → Word))) :
    Option ((Fin 6 → Word) × (Fin 6 → Word)) :=
  match hitIn with | some p => some p | none => hitNew

private theorem combineHit_nextQueryHit (mLog2 : Nat) (keyNat : (Fin 6 → Word) → Nat)
    (sorted : Fin (2 ^ mLog2) → Fin 6 → Word)
    (hitIn : Option ((Fin 6 → Word) × (Fin 6 → Word))) (q : Fin 6 → Word) (rest : List (Fin 6 → Word)) :
    combineHit (nextQueryHit mLog2 keyNat sorted hitIn q) (detectQueryCollision mLog2 keyNat sorted rest) =
      combineHit hitIn (detectQueryCollision mLog2 keyNat sorted (q :: rest)) := by
  cases hitIn with
  | some p => rfl
  | none =>
    dsimp only [combineHit, nextQueryHit, detectQueryCollision]
    rw [List.findSome?_cons]
    split_ifs <;> rfl

/-! ## Section 1: 256-Bit Query Counter Decrement (`qcnt_step_at`) -/

def w4QueryIterCap (w4 : W4Config) (maxDim : Nat) : Nat :=
  w4BabaiCap w4 maxDim + w4.mLog2 * 102 + 620

def w4QueryCap (w4 : W4Config) (maxDim : Nat) : Nat :=
  w4.tQueries * w4QueryIterCap w4 maxDim + 150

def w4BirthdayCap (w4 : W4Config) (maxDim : Nat) : Nat :=
  w4TableFillCap w4 maxDim + w4BitonicAdjCap w4 + w4QueryCap w4 maxDim + w4ReconstructCap w4 maxDim

/-- Shared collision-register state invariant (wrapped as a `structure` so `whnf` NEVER unfolds `nextQueryHit`/`babaiSeedKeyNat`). -/
structure W4HitInv (w4Words : W4Word → Word) (hit : Option ((Fin 6 → Word) × (Fin 6 → Word))) : Prop where
  spec : match hit with
    | none => w4Words ⟨.w4Persist, 6⟩ = 0#64
    | some (z1, z2) => w4Words ⟨.w4Persist, 6⟩ = 1#64 ∧
        (∀ u : Fin 6, w4Words ⟨.w4Persist, 16 + u.val⟩ = z1 u) ∧
        (∀ u : Fin 6, w4Words ⟨.w4Persist, 22 + u.val⟩ = z2 u)

private theorem w4HitInv_nextQueryHit_none (mLog2 : Nat) (F : (Fin 6 → Word) → Nat)
    (sorted : Fin (2 ^ mLog2) → Fin 6 → Word) (q : Fin 6 → Word)
    {w4W : W4Word → Word}
    (hHit : (F (sorted (pow2BinSearch (fun x y => decide (x ≤ y)) F sorted (F q))) = F q ∧
             sorted (pow2BinSearch (fun x y => decide (x ≤ y)) F sorted (F q)) ≠ q →
              w4W ⟨.w4Persist, 6⟩ = 1#64 ∧
              (∀ u : Fin 6, w4W ⟨.w4Persist, 16 + u.val⟩ = sorted (pow2BinSearch (fun x y => decide (x ≤ y)) F sorted (F q)) u) ∧
              (∀ u : Fin 6, w4W ⟨.w4Persist, 22 + u.val⟩ = q u)) ∧
            (¬ (F (sorted (pow2BinSearch (fun x y => decide (x ≤ y)) F sorted (F q))) = F q ∧
                sorted (pow2BinSearch (fun x y => decide (x ≤ y)) F sorted (F q)) ≠ q) →
              w4W ⟨.w4Persist, 6⟩ = 0#64)) :
    W4HitInv w4W (nextQueryHit mLog2 F sorted none q) := by
  refine ⟨?_⟩
  unfold nextQueryHit; dsimp only
  split_ifs with h
  · exact hHit.1 h
  · exact hHit.2 h

/-- Single check/decrement of 256-bit counter `w4Persist[7..10]` (`IDX_W4_QUERY_LOOP → RECONSTRUCT` if 0,
else `IDX_W4_QDEC_STORE + 36` right before `JAL x1 DRAW_SEED_SUB` with decremented counter stored). -/
private theorem qcnt_step_at {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} {bMat : Hex.Matrix Int k k} (rem : Nat) {s0 : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core0 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s0
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (hpc0 : s0.pc = pcAt IDX_W4_QUERY_LOOP)
    (hQcnt : qcnt256Val (w4Words ⟨.w4Persist, 7⟩) (w4Words ⟨.w4Persist, 8⟩)
                        (w4Words ⟨.w4Persist, 9⟩) (w4Words ⟨.w4Persist, 10⟩) = rem) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    (rem = 0 → ∃ t st, Cps (w4Image w4 esc) regs4 s0 t st st ∧ st ≤ 45 ∧
      t.pc = pcAt IDX_W4_RECONSTRUCT ∧
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words) ∧
    (0 < rem → ∃ t st w4Words', Cps (w4Image w4 esc) regs4 s0 t st st ∧ st ≤ 95 ∧
      t.pc = pcAt (IDX_W4_QDEC_STORE + 36) ∧
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words' ∧
      qcnt256Val (w4Words' ⟨.w4Persist, 7⟩) (w4Words' ⟨.w4Persist, 8⟩)
                 (w4Words' ⟨.w4Persist, 9⟩) (w4Words' ⟨.w4Persist, 10⟩) = rem - 1 ∧
      (∀ w : W4Word, w ≠ ⟨.w4Persist, 7⟩ → w ≠ ⟨.w4Persist, 8⟩ → w ≠ ⟨.w4Persist, 9⟩ → w ≠ ⟨.w4Persist, 10⟩ →
        w4Words' w = w4Words w)) := by
  intro regs4
  have hacc := hs.w4Access hkp hp; have hw3 := hs.w3_on
  have hvP : ∀ u < 12, W4WordKind.w4Persist.toRegion.base w4 + 8 * u < 2 ^ 44 := fun u hu =>
    hs.w4Word_offset_lt_44 .w4Persist (by decide) u (by change u < 32; omega)
  have sl := w4Segs_QUERY_INIT w4 esc hw3
  have hql := sl.seg_QUERY_LOOP; unfold segW4_QUERY_LOOP at hql
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hql; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c9, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c10, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c11, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c12, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c13, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c14, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c15, _⟩ := codeSlice_w4Seq_cons h
  simp only [IDX_W4_QUERY_LOOP, List.length_cons, List.length_nil, len_w4LdConst, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
  have hq0 := sl.seg_QDEC_0; unfold segW4_QDEC_0 at hq0; obtain ⟨d0_0, _⟩ := codeSlice_w4Seq_cons hq0
  have hq1 := sl.seg_QDEC_1; unfold segW4_QDEC_1 at hq1; obtain ⟨d1_0, h⟩ := codeSlice_w4Seq_cons hq1; obtain ⟨d1_1, _⟩ := codeSlice_w4Seq_cons h; simp only [IDX_W4_QDEC_1, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at d1_0 d1_1
  have hq2 := sl.seg_QDEC_2; unfold segW4_QDEC_2 at hq2; obtain ⟨d2_0, h⟩ := codeSlice_w4Seq_cons hq2; obtain ⟨d2_1, _⟩ := codeSlice_w4Seq_cons h; simp only [IDX_W4_QDEC_2, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at d2_0 d2_1
  have hqs := sl.seg_QDEC_STORE; unfold segW4_QDEC_STORE at hqs
  obtain ⟨st0, h⟩ := codeSlice_w4Seq_cons hqs; obtain ⟨st1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨st2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨st3, _⟩ := codeSlice_w4Seq_cons h
  simp only [IDX_W4_QDEC_STORE, List.length_cons, List.length_nil, len_w4SdConst, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at st0 st1 st2 st3
  set w0 := w4Words ⟨.w4Persist, 7⟩; set w1 := w4Words ⟨.w4Persist, 8⟩
  set w2 := w4Words ⟨.w4Persist, 9⟩; set w3 := w4Words ⟨.w4Persist, 10⟩
  obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (start := 12135) (by decide) .x5 (by decide) .w4Persist 7 (by change 7 < 32; decide) (hvP 7 (by decide)) (by simpa [W4WordKind.toRegion] using c0) s0 (by simpa only [IDX_W4_QUERY_LOOP] using hpc0) core0.w3.reg29 core0.realizes hacc
  obtain ⟨s2, k2, pc2, m2, r2_6, r2⟩ := ex_w4_ld_const_slice (regions := regs4) (start := 12144) (by decide) .x6 (by decide) .w4Persist 8 (by change 8 < 32; decide) (hvP 8 (by decide)) (by simpa [W4WordKind.toRegion] using c1) s1 pc1 ((r1 .x29 (by decide) (by decide)).trans core0.w3.reg29) (core0.realizes.of_mem_eq m1) hacc
  obtain ⟨s3, k3, pc3, m3, r3_7, r3⟩ := ex_w4_ld_const_slice (regions := regs4) (start := 12153) (by decide) .x7 (by decide) .w4Persist 9 (by change 9 < 32; decide) (hvP 9 (by decide)) (by simpa [W4WordKind.toRegion] using c2) s2 pc2 ((r2 .x29 (by decide) (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core0.w3.reg29)) (core0.realizes.of_mem_eq (m2.trans m1)) hacc
  obtain ⟨s4, k4, pc4, m4, r4_8, r4⟩ := ex_w4_ld_const_slice (regions := regs4) (start := 12162) (by decide) .x8 (by decide) .w4Persist 10 (by change 10 < 32; decide) (hvP 10 (by decide)) (by simpa [W4WordKind.toRegion] using c3) s3 pc3 ((r3 .x29 (by decide) (by decide)).trans ((r2 .x29 (by decide) (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core0.w3.reg29))) (core0.realizes.of_mem_eq (m3.trans (m2.trans m1))) hacc
  obtain ⟨s5, k5, pc5, m5, r5_9, r5⟩ := ExecutionBabai.ex_or (regions := regs4) (by decide) .x9 .x5 .x6 (by decide) (codeSlice_head c4) s4 pc4
  obtain ⟨s6, k6, pc6, m6, r6_9, r6⟩ := ExecutionBabai.ex_or (regions := regs4) (by decide) .x9 .x9 .x7 (by decide) (codeSlice_head c5) s5 pc5
  obtain ⟨s7, k7, pc7, m7, r7_9, r7⟩ := ExecutionBabai.ex_or (regions := regs4) (by decide) .x9 .x9 .x8 (by decide) (codeSlice_head c6) s6 pc6
  obtain ⟨s8, bs8, k8, hbs8, pc8, m8, r8⟩ := ex_bne_jal (regions := regs4) (by decide) (by unfold IDX_W4_RECONSTRUCT; omega) .x9 .x0 (codeSlice_head c7) (codeSlice_head (codeSlice_tail c7)) s7 pc7
  have hm8 : s8.mem = s0.mem := m8.trans (m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1))))))
  have h4_5 : s4.getReg .x5 = w0 := (r4 .x5 (by decide) (by decide)).trans ((r3 .x5 (by decide) (by decide)).trans ((r2 .x5 (by decide) (by decide)).trans r1_5))
  have h4_6 : s4.getReg .x6 = w1 := (r4 .x6 (by decide) (by decide)).trans ((r3 .x6 (by decide) (by decide)).trans r2_6)
  have h4_7 : s4.getReg .x7 = w2 := (r4 .x7 (by decide) (by decide)).trans r3_7
  have h4_8 : s4.getReg .x8 = w3 := r4_8
  have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r4 .x29 (by decide) (by decide)).trans ((r3 .x29 (by decide) (by decide)).trans ((r2 .x29 (by decide) (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core0.w3.reg29)))
  have h4_30 : s4.getReg .x30 = BitVec.ofNat 64 k := (r4 .x30 (by decide) (by decide)).trans ((r3 .x30 (by decide) (by decide)).trans ((r2 .x30 (by decide) (by decide)).trans ((r1 .x30 (by decide) (by decide)).trans core0.w3.reg30)))
  have h7_9 : s7.getReg .x9 = ((w0 ||| w1) ||| w2) ||| w3 := by
    rw [r7_9, r6_9, r5_9, h4_5, h4_6, r5 .x7 (by decide), h4_7, r6 .x8 (by decide), r5 .x8 (by decide), h4_8]
  have h8_5 : s8.getReg .x5 = w0 := (r8 .x5).trans ((r7 .x5 (by decide)).trans ((r6 .x5 (by decide)).trans ((r5 .x5 (by decide)).trans h4_5)))
  have h8_6 : s8.getReg .x6 = w1 := (r8 .x6).trans ((r7 .x6 (by decide)).trans ((r6 .x6 (by decide)).trans ((r5 .x6 (by decide)).trans h4_6)))
  have h8_7 : s8.getReg .x7 = w2 := (r8 .x7).trans ((r7 .x7 (by decide)).trans ((r6 .x7 (by decide)).trans ((r5 .x7 (by decide)).trans h4_7)))
  have h8_8 : s8.getReg .x8 = w3 := (r8 .x8).trans ((r7 .x8 (by decide)).trans ((r6 .x8 (by decide)).trans ((r5 .x8 (by decide)).trans h4_8)))
  have h8_29 : s8.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r8 .x29).trans ((r7 .x29 (by decide)).trans ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans h4_29)))
  have h8_30 : s8.getReg .x30 = BitVec.ofNat 64 k := (r8 .x30).trans ((r7 .x30 (by decide)).trans ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide)).trans h4_30)))
  have hc8 := ((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8
  constructor
  · intro hrem0
    have h9_0 : s7.getReg .x9 = s7.getReg .x0 := by
      rw [h7_9, MachineState.getReg_x0]; exact (qcnt256_or_eq_zero w0 w1 w2 w3).mpr (hQcnt.trans hrem0)
    rw [ite_eq_right (not_not.mpr h9_0)] at pc8
    exact ⟨s8, _, hc8, by omega, pc8, core0.of_w4_step h8_29 h8_30 (CellControl64.of_memory hm8) (core0.realizes.of_mem_eq hm8)⟩
  · intro hpos
    have h9_ne : s7.getReg .x9 ≠ s7.getReg .x0 := by
      rw [h7_9, MachineState.getReg_x0]; intro h; have := (qcnt256_or_eq_zero w0 w1 w2 w3).mp h; omega
    rw [ite_eq_left h9_ne] at pc8
    have hdec := qcnt256_dec (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (by omega)
    -- Helper: once we reach `IDX_W4_QDEC_STORE` with `(n0, n1, n2, n3)` in `x5..x8`, store them in 36 cycles!
    have finishStore : ∀ (sS : State) (stS : Nat) (n0 n1 n2 n3 : Word),
        Cps (w4Image w4 esc) regs4 s0 sS stS stS → stS ≤ 56 → sS.pc = pcAt IDX_W4_QDEC_STORE → sS.mem = s0.mem →
        sS.getReg .x5 = n0 → sS.getReg .x6 = n1 → sS.getReg .x7 = n2 → sS.getReg .x8 = n3 →
        sS.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) → sS.getReg .x30 = BitVec.ofNat 64 k →
        qcnt256Val n0 n1 n2 n3 = rem - 1 →
        ∃ t st w4Words', Cps (w4Image w4 esc) regs4 s0 t st st ∧ st ≤ 95 ∧
          t.pc = pcAt (IDX_W4_QDEC_STORE + 36) ∧
          W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
            live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words' ∧
          qcnt256Val (w4Words' ⟨.w4Persist, 7⟩) (w4Words' ⟨.w4Persist, 8⟩)
                     (w4Words' ⟨.w4Persist, 9⟩) (w4Words' ⟨.w4Persist, 10⟩) = rem - 1 ∧
          (∀ w : W4Word, w ≠ ⟨.w4Persist, 7⟩ → w ≠ ⟨.w4Persist, 8⟩ → w ≠ ⟨.w4Persist, 9⟩ → w ≠ ⟨.w4Persist, 10⟩ →
            w4Words' w = w4Words w) := by
      intro sS stS n0 n1 n2 n3 cS hstS pcS mS rS5 rS6 rS7 rS8 rS29 rS30 hqv
      obtain ⟨t0, kt0, pct0, hrt0, cft0, rt0⟩ := ex_w4_sd_const_slice (regions := regs4) (start := 12192) (by decide) .x5 (by decide) .w4Persist 7 (by change 7 < 32; decide) (hvP 7 (by decide)) (by simpa [W4WordKind.toRegion] using st0) sS (by simpa only [IDX_W4_QDEC_STORE] using pcS) rS29 (core0.realizes.of_mem_eq mS) hacc
      obtain ⟨t1, kt1, pct1, hrt1, cft1, rt1⟩ := ex_w4_sd_const_slice (regions := regs4) (start := 12201) (by decide) .x6 (by decide) .w4Persist 8 (by change 8 < 32; decide) (hvP 8 (by decide)) (by simpa [W4WordKind.toRegion] using st1) t0 pct0 ((rt0 .x29 (by decide)).trans rS29) hrt0 hacc
      obtain ⟨t2, kt2, pct2, hrt2, cft2, rt2⟩ := ex_w4_sd_const_slice (regions := regs4) (start := 12210) (by decide) .x7 (by decide) .w4Persist 9 (by change 9 < 32; decide) (hvP 9 (by decide)) (by simpa [W4WordKind.toRegion] using st2) t1 pct1 ((rt1 .x29 (by decide)).trans ((rt0 .x29 (by decide)).trans rS29)) hrt1 hacc
      obtain ⟨t3, kt3, pct3, hrt3, cft3, rt3⟩ := ex_w4_sd_const_slice (regions := regs4) (start := 12219) (by decide) .x8 (by decide) .w4Persist 10 (by change 10 < 32; decide) (hvP 10 (by decide)) (by simpa [W4WordKind.toRegion] using st3) t2 pct2 ((rt2 .x29 (by decide)).trans ((rt1 .x29 (by decide)).trans ((rt0 .x29 (by decide)).trans rS29))) hrt2 hacc
      rw [rS5, rt0 .x6 (by decide), rS6, rt1 .x7 (by decide), rt0 .x7 (by decide), rS7, rt2 .x8 (by decide), rt1 .x8 (by decide), rt0 .x8 (by decide), rS8] at hrt3
      have hcfT : ControlFrame s0 t3 (bkzHeap p k a b) := fun slot hsl =>
        (cft3 slot hsl).trans ((cft2 slot hsl).trans ((cft1 slot hsl).trans ((cft0 slot hsl).trans (congrFun mS _))))
      let w4WStore : W4Word → Word := fun w =>
        if w = ⟨.w4Persist, 10⟩ then n3 else
        if w = ⟨.w4Persist, 9⟩ then n2 else
        if w = ⟨.w4Persist, 8⟩ then n1 else
        if w = ⟨.w4Persist, 7⟩ then n0 else w4Words w
      refine ⟨t3, _, w4WStore, (((cS.trans kt0).trans kt1).trans kt2).trans kt3, by omega, by simpa only [IDX_W4_QDEC_STORE, Nat.reduceAdd] using pct3,
        core0.of_w4_step ((rt3 .x29 (by decide)).trans ((rt2 .x29 (by decide)).trans ((rt1 .x29 (by decide)).trans ((rt0 .x29 (by decide)).trans rS29))))
          ((rt3 .x30 (by decide)).trans ((rt2 .x30 (by decide)).trans ((rt1 .x30 (by decide)).trans ((rt0 .x30 (by decide)).trans rS30)))) hcfT hrt3,
        by simp only [w4WStore, ↓reduceIte, show (⟨.w4Persist, 7⟩ : W4Word) ≠ ⟨.w4Persist, 10⟩ by decide,
          show (⟨.w4Persist, 7⟩ : W4Word) ≠ ⟨.w4Persist, 9⟩ by decide, show (⟨.w4Persist, 7⟩ : W4Word) ≠ ⟨.w4Persist, 8⟩ by decide,
          show (⟨.w4Persist, 8⟩ : W4Word) ≠ ⟨.w4Persist, 10⟩ by decide, show (⟨.w4Persist, 8⟩ : W4Word) ≠ ⟨.w4Persist, 9⟩ by decide,
          show (⟨.w4Persist, 9⟩ : W4Word) ≠ ⟨.w4Persist, 10⟩ by decide]; exact hqv,
        fun w h7 h8 h9 h10 => by simp only [w4WStore, h7, h8, h9, h10, ↓reduceIte]⟩
    -- 4-way borrow chain:
    obtain ⟨b0, bsb0, kb0, hbsb0, pcb0, mb0, rb0⟩ := ex_beq_jal (regions := regs4) (by decide) (by unfold IDX_W4_QDEC_0; omega) .x5 .x0 (codeSlice_head c8) (codeSlice_head (codeSlice_tail c8)) s8 pc8
    by_cases hw0 : w0 = 0#64
    · rw [ite_eq_left (by rw [h8_5, hw0, MachineState.getReg_x0])] at pcb0
      obtain ⟨b1, kb1, pcb1, mb1, rb1_5, rb1⟩ := ex_addi (regions := regs4) (by decide) .x5 .x5 (by decide) (-1) (codeSlice_head c9) b0 pcb0
      obtain ⟨b2, bsb2, kb2, hbsb2, pcb2, mb2, rb2⟩ := ex_beq_jal (regions := regs4) (by decide) (by unfold IDX_W4_QDEC_1; omega) .x6 .x0 (codeSlice_head c10) (codeSlice_head (codeSlice_tail c10)) b1 pcb1
      have hb1_6 : b1.getReg .x6 = w1 := (rb1 .x6 (by decide)).trans ((rb0 .x6).trans h8_6)
      have hb2_5 : b2.getReg .x5 = w0 + signExtend12 (-1) := (rb2 .x5).trans (rb1_5.trans (by rw [rb0 .x5, h8_5]))
      by_cases hw1 : w1 = 0#64
      · rw [ite_eq_left (by rw [hb1_6, hw1, MachineState.getReg_x0])] at pcb2
        obtain ⟨b3, kb3, pcb3, mb3, rb3_6, rb3⟩ := ex_addi (regions := regs4) (by decide) .x6 .x6 (by decide) (-1) (codeSlice_head c11) b2 pcb2
        obtain ⟨b4, bsb4, kb4, hbsb4, pcb4, mb4, rb4⟩ := ex_beq_jal (regions := regs4) (by decide) (by unfold IDX_W4_QDEC_2; omega) .x7 .x0 (codeSlice_head c12) (codeSlice_head (codeSlice_tail c12)) b3 pcb3
        have hb3_7 : b3.getReg .x7 = w2 := (rb3 .x7 (by decide)).trans ((rb2 .x7).trans ((rb1 .x7 (by decide)).trans ((rb0 .x7).trans h8_7)))
        have hb4_6 : b4.getReg .x6 = w1 + signExtend12 (-1) := (rb4 .x6).trans (rb3_6.trans (by rw [rb2 .x6, hb1_6]))
        by_cases hw2 : w2 = 0#64
        · rw [ite_eq_left (by rw [hb3_7, hw2, MachineState.getReg_x0])] at pcb4
          obtain ⟨b5, kb5, pcb5, mb5, rb5_7, rb5⟩ := ex_addi (regions := regs4) (by decide) .x7 .x7 (by decide) (-1) (codeSlice_head c13) b4 pcb4
          obtain ⟨b6, kb6, pcb6, mb6, rb6_8, rb6⟩ := ex_addi (regions := regs4) (by decide) .x8 .x8 (by decide) (-1) (codeSlice_head c14) b5 pcb5
          obtain ⟨b7, kb7, pcb7, mb7, rb7⟩ := ex_jal_x0 (regions := regs4) (idx := 12186) (tgt := IDX_W4_QDEC_STORE) (by decide) (by unfold IDX_W4_QDEC_STORE; omega) (codeSlice_head c15) b6 pcb6
          exact finishStore b7 _ (w0 + signExtend12 (-1)) (w1 + signExtend12 (-1)) (w2 + signExtend12 (-1)) (w3 + signExtend12 (-1))
            ((((((((hc8.trans kb0).trans kb1).trans kb2).trans kb3).trans kb4).trans kb5).trans kb6).trans kb7) (by omega) pcb7
            (mb7.trans (mb6.trans (mb5.trans (mb4.trans (mb3.trans (mb2.trans (mb1.trans (mb0.trans hm8))))))))
            ((rb7 .x5).trans ((rb6 .x5 (by decide)).trans ((rb5 .x5 (by decide)).trans ((rb4 .x5).trans ((rb3 .x5 (by decide)).trans hb2_5)))))
            ((rb7 .x6).trans ((rb6 .x6 (by decide)).trans ((rb5 .x6 (by decide)).trans hb4_6)))
            ((rb7 .x7).trans ((rb6 .x7 (by decide)).trans (rb5_7.trans (by rw [rb4 .x7, hb3_7]))))
            ((rb7 .x8).trans (rb6_8.trans (by rw [rb5 .x8 (by decide), rb4 .x8, rb3 .x8 (by decide), rb2 .x8, rb1 .x8 (by decide), rb0 .x8, h8_8])))
            ((rb7 .x29).trans ((rb6 .x29 (by decide)).trans ((rb5 .x29 (by decide)).trans ((rb4 .x29).trans ((rb3 .x29 (by decide)).trans ((rb2 .x29).trans ((rb1 .x29 (by decide)).trans ((rb0 .x29).trans h8_29))))))))
            ((rb7 .x30).trans ((rb6 .x30 (by decide)).trans ((rb5 .x30 (by decide)).trans ((rb4 .x30).trans ((rb3 .x30 (by decide)).trans ((rb2 .x30).trans ((rb1 .x30 (by decide)).trans ((rb0 .x30).trans h8_30))))))))
            (by rw [(hdec.2.2.2 hw0 hw1 hw2).2, hQcnt])
        · rw [ite_eq_right (by rw [hb3_7, MachineState.getReg_x0]; exact hw2)] at pcb4
          obtain ⟨b5, kb5, pcb5, mb5, rb5_7, rb5⟩ := ex_addi (regions := regs4) (by decide) .x7 .x7 (by decide) (-1) (codeSlice_head d2_0) b4 (by simpa only [IDX_W4_QDEC_2] using pcb4)
          obtain ⟨b6, kb6, pcb6, mb6, rb6⟩ := ex_jal_x0 (regions := regs4) (idx := 12188) (tgt := IDX_W4_QDEC_STORE) (by decide) (by unfold IDX_W4_QDEC_STORE; omega) (codeSlice_head d2_1) b5 pcb5
          exact finishStore b6 _ (w0 + signExtend12 (-1)) (w1 + signExtend12 (-1)) (w2 + signExtend12 (-1)) w3
            (((((((hc8.trans kb0).trans kb1).trans kb2).trans kb3).trans kb4).trans kb5).trans kb6) (by omega) pcb6
            (mb6.trans (mb5.trans (mb4.trans (mb3.trans (mb2.trans (mb1.trans (mb0.trans hm8)))))))
            ((rb6 .x5).trans ((rb5 .x5 (by decide)).trans ((rb4 .x5).trans ((rb3 .x5 (by decide)).trans hb2_5))))
            ((rb6 .x6).trans ((rb5 .x6 (by decide)).trans hb4_6))
            ((rb6 .x7).trans (rb5_7.trans (by rw [rb4 .x7, hb3_7])))
            ((rb6 .x8).trans ((rb5 .x8 (by decide)).trans ((rb4 .x8).trans ((rb3 .x8 (by decide)).trans ((rb2 .x8).trans ((rb1 .x8 (by decide)).trans ((rb0 .x8).trans h8_8)))))))
            ((rb6 .x29).trans ((rb5 .x29 (by decide)).trans ((rb4 .x29).trans ((rb3 .x29 (by decide)).trans ((rb2 .x29).trans ((rb1 .x29 (by decide)).trans ((rb0 .x29).trans h8_29)))))))
            ((rb6 .x30).trans ((rb5 .x30 (by decide)).trans ((rb4 .x30).trans ((rb3 .x30 (by decide)).trans ((rb2 .x30).trans ((rb1 .x30 (by decide)).trans ((rb0 .x30).trans h8_30)))))))
            (by rw [hdec.2.2.1 hw0 hw1 hw2, hQcnt])
      · rw [ite_eq_right (by rw [hb1_6, MachineState.getReg_x0]; exact hw1)] at pcb2
        obtain ⟨b3, kb3, pcb3, mb3, rb3_6, rb3⟩ := ex_addi (regions := regs4) (by decide) .x6 .x6 (by decide) (-1) (codeSlice_head d1_0) b2 (by simpa only [IDX_W4_QDEC_1] using pcb2)
        obtain ⟨b4, kb4, pcb4, mb4, rb4⟩ := ex_jal_x0 (regions := regs4) (idx := 12190) (tgt := IDX_W4_QDEC_STORE) (by decide) (by unfold IDX_W4_QDEC_STORE; omega) (codeSlice_head d1_1) b3 pcb3
        exact finishStore b4 _ (w0 + signExtend12 (-1)) (w1 + signExtend12 (-1)) w2 w3
          (((((hc8.trans kb0).trans kb1).trans kb2).trans kb3).trans kb4) (by omega) pcb4
          (mb4.trans (mb3.trans (mb2.trans (mb1.trans (mb0.trans hm8)))))
          ((rb4 .x5).trans ((rb3 .x5 (by decide)).trans hb2_5))
          ((rb4 .x6).trans (rb3_6.trans (by rw [rb2 .x6, hb1_6])))
          ((rb4 .x7).trans ((rb3 .x7 (by decide)).trans ((rb2 .x7).trans ((rb1 .x7 (by decide)).trans ((rb0 .x7).trans h8_7)))))
          ((rb4 .x8).trans ((rb3 .x8 (by decide)).trans ((rb2 .x8).trans ((rb1 .x8 (by decide)).trans ((rb0 .x8).trans h8_8)))))
          ((rb4 .x29).trans ((rb3 .x29 (by decide)).trans ((rb2 .x29).trans ((rb1 .x29 (by decide)).trans ((rb0 .x29).trans h8_29)))))
          ((rb4 .x30).trans ((rb3 .x30 (by decide)).trans ((rb2 .x30).trans ((rb1 .x30 (by decide)).trans ((rb0 .x30).trans h8_30)))))
          (by rw [hdec.2.1 hw0 hw1, hQcnt])
    · rw [ite_eq_right (by rw [h8_5, MachineState.getReg_x0]; exact hw0)] at pcb0
      obtain ⟨b1, kb1, pcb1, mb1, rb1_5, rb1⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_QDEC_0; omega) .x5 .x5 (by decide) (-1) (codeSlice_head d0_0) b0 pcb0
      exact finishStore b1 _ (w0 + signExtend12 (-1)) w1 w2 w3 ((hc8.trans kb0).trans kb1) (by omega)
        (by simpa only [IDX_W4_QDEC_0, IDX_W4_QDEC_STORE] using pcb1) (mb1.trans (mb0.trans hm8))
        (rb1_5.trans (by rw [rb0 .x5, h8_5])) ((rb1 .x6 (by decide)).trans ((rb0 .x6).trans h8_6))
        ((rb1 .x7 (by decide)).trans ((rb0 .x7).trans h8_7)) ((rb1 .x8 (by decide)).trans ((rb0 .x8).trans h8_8))
        ((rb1 .x29 (by decide)).trans ((rb0 .x29).trans h8_29)) ((rb1 .x30 (by decide)).trans ((rb0 .x30).trans h8_30))
        (by rw [hdec.1 hw0, hQcnt])

/-! ## Section 2: Power-of-2 Binary Search (`bsearch_loop_at`) & Hit Check (`bsearch_chk_at`) -/

/-- Branchless `mLog2`-step power-of-2 binary search (`IDX_W4_BSEARCH_LOOP → IDX_W4_BSEARCH_CHK`). -/
private theorem bsearch_loop_at {maxDim S a b p k mStar : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (hkp : k ≤ p) (hp : p ≤ maxDim) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    {pAlloc eAlloc : Fin mStar → Nat} {muInt : Fin mStar → Fin mStar → Int}
    (sorted : Fin (2 ^ w4.mLog2) → Fin 6 → Word) (qSeed : Fin 6 → Word) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let keyNat : (Fin 6 → Word) → Nat := babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt
    ∀ (bStep lo : Nat) (s0 : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      lo + 2 ^ bStep ≤ 2 ^ w4.mLog2 →
      s0.pc = pcAt IDX_W4_BSEARCH_LOOP →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s0
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      s0.getReg .x5 = BitVec.ofNat 64 lo →
      s0.getReg .x6 = (if bStep = 0 then 0#64 else BitVec.ofNat 64 (2 ^ (bStep - 1))) →
      TableMatches w4 pAlloc eAlloc muInt w4Words (2 ^ w4.mLog2)
        (fun t => if ht : t < 2 ^ w4.mLog2 then sorted ⟨t, ht⟩ else fun _ => 0#64) →
      (∀ u : Fin 5, w4Words ⟨.w4QueryBuf, u.val⟩ = babaiSeedKey5 w4.wMuDigits pAlloc eAlloc muInt qSeed u) →
      ∃ t st, Cps (w4Image w4 esc) regs4 s0 t st st ∧ st ≤ bStep * 102 + 4 ∧
        t.pc = pcAt IDX_W4_BSEARCH_CHK ∧ t.mem = s0.mem ∧
        t.getReg .x5 = BitVec.ofNat 64 (pow2BinSearchAux (fun x y => decide (x ≤ y)) keyNat sorted (keyNat qSeed) bStep lo) ∧
        t.getReg .x29 = s0.getReg .x29 ∧ t.getReg .x30 = s0.getReg .x30 := by
  intro regs4 keyNat bStep
  have hacc := hs.w4Access hkp hp; have hw3 := hs.w3_on; have hm57 := w4_mLog2_lt_57 hs
  have hM57 : 2 ^ w4.mLog2 ≤ 2 ^ 57 := Nat.pow_le_pow_right (by decide) (by omega)
  have hM64 : 2 ^ w4.mLog2 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hvTbl := hs.w4Region_base_lt_44 .w4Table
  have hvQ : ∀ u < 5, W4WordKind.w4QueryBuf.toRegion.base w4 + 8 * u < 2 ^ 44 := fun u hu =>
    hs.w4Word_offset_lt_44 .w4QueryBuf (by decide) u (by change u < 16; omega)
  have hSlices :
      CodeSlice (w4Image w4 esc) 12254 [.BNE .x6 .x0 8, .JAL .x0 (jalOff 12255 IDX_W4_BSEARCH_CHK)] ∧
      CodeSlice (w4Image w4 esc) 12256 [.ADD .x7 .x5 .x6] ∧
      CodeSlice (w4Image w4 esc) 12257 (w4LoadTblPtr .x10 .x7 (W4Region.w4Table.base w4)) ∧
      CodeSlice (w4Image w4 esc) 12267 [.LD .x11 .x10 32] ∧
      CodeSlice (w4Image w4 esc) 12268 (w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 32)) ∧
      CodeSlice (w4Image w4 esc) 12277 [.SLTU .x31 .x11 .x12, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 12279 IDX_W4_BSEARCH_ADV)] ∧
      CodeSlice (w4Image w4 esc) 12280 [.SLTU .x31 .x12 .x11, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 12282 IDX_W4_BSEARCH_NOADV)] ∧
      CodeSlice (w4Image w4 esc) 12283 [.LD .x11 .x10 24] ∧
      CodeSlice (w4Image w4 esc) 12284 (w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 24)) ∧
      CodeSlice (w4Image w4 esc) 12293 [.SLTU .x31 .x11 .x12, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 12295 IDX_W4_BSEARCH_ADV)] ∧
      CodeSlice (w4Image w4 esc) 12296 [.SLTU .x31 .x12 .x11, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 12298 IDX_W4_BSEARCH_NOADV)] ∧
      CodeSlice (w4Image w4 esc) 12299 [.LD .x11 .x10 16] ∧
      CodeSlice (w4Image w4 esc) 12300 (w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 16)) ∧
      CodeSlice (w4Image w4 esc) 12309 [.SLTU .x31 .x11 .x12, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 12311 IDX_W4_BSEARCH_ADV)] ∧
      CodeSlice (w4Image w4 esc) 12312 [.SLTU .x31 .x12 .x11, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 12314 IDX_W4_BSEARCH_NOADV)] ∧
      CodeSlice (w4Image w4 esc) 12315 [.LD .x11 .x10 8] ∧
      CodeSlice (w4Image w4 esc) 12316 (w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 8)) ∧
      CodeSlice (w4Image w4 esc) 12325 [.SLTU .x31 .x11 .x12, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 12327 IDX_W4_BSEARCH_ADV)] ∧
      CodeSlice (w4Image w4 esc) 12328 [.SLTU .x31 .x12 .x11, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 12330 IDX_W4_BSEARCH_NOADV)] ∧
      CodeSlice (w4Image w4 esc) 12331 [.LD .x11 .x10 0] ∧
      CodeSlice (w4Image w4 esc) 12332 (w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + 0)) ∧
      CodeSlice (w4Image w4 esc) 12341 [.SLTU .x31 .x11 .x12, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 12343 IDX_W4_BSEARCH_ADV)] ∧
      CodeSlice (w4Image w4 esc) 12344 [.SLTU .x31 .x12 .x11, .BEQ .x31 .x0 8, .JAL .x0 (jalOff 12346 IDX_W4_BSEARCH_NOADV)] ∧
      CodeSlice (w4Image w4 esc) 12347 [.ADD .x5 .x7 .x0] ∧
      CodeSlice (w4Image w4 esc) 12348 [.SRLI .x6 .x6 1#6] ∧
      CodeSlice (w4Image w4 esc) 12349 [.JAL .x0 (jalOff 12349 IDX_W4_BSEARCH_LOOP)] := by
    have sl := w4Segs_QUERY_INIT w4 esc hw3
    have hbs := sl.seg_BSEARCH_LOOP; unfold segW4_BSEARCH_LOOP at hbs
    obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hbs; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h
    obtain ⟨w4a, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨w4b, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨w4c, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨w4d, h⟩ := codeSlice_w4Seq_cons h
    obtain ⟨w3a, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨w3b, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨w3c, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨w3d, h⟩ := codeSlice_w4Seq_cons h
    obtain ⟨w2a, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨w2b, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨w2c, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨w2d, h⟩ := codeSlice_w4Seq_cons h
    obtain ⟨w1a, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨w1b, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨w1c, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨w1d, h⟩ := codeSlice_w4Seq_cons h
    obtain ⟨w0a, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨w0b, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨w0c, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨w0d, _⟩ := codeSlice_w4Seq_cons h
    simp only [IDX_W4_BSEARCH_LOOP, List.length_cons, List.length_nil, len_w4LoadTblPtr, len_w4LdConst, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at c0 c1 c2 w4a w4b w4c w4d w3a w3b w3c w3d w2a w2b w2c w2d w1a w1b w1c w1d w0a w0b w0c w0d
    have hadv := sl.seg_BSEARCH_ADV; unfold segW4_BSEARCH_ADV at hadv; obtain ⟨av0, _⟩ := codeSlice_w4Seq_cons hadv
    simp only [IDX_W4_BSEARCH_ADV] at av0
    have hno := sl.seg_BSEARCH_NOADV; unfold segW4_BSEARCH_NOADV at hno; obtain ⟨na0, h⟩ := codeSlice_w4Seq_cons hno; obtain ⟨na1, _⟩ := codeSlice_w4Seq_cons h
    simp only [IDX_W4_BSEARCH_NOADV, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at na0 na1
    exact ⟨c0, c1, c2, w4a, w4b, w4c, w4d, w3a, w3b, w3c, w3d, w2a, w2b, w2c, w2d, w1a, w1b, w1c, w1d, w0a, w0b, w0c, w0d, av0, na0, na1⟩
  obtain ⟨c0, c1, c2, w4a, w4b, w4c, w4d, w3a, w3b, w3c, w3d, w2a, w2b, w2c, w2d, w1a, w1b, w1c, w1d, w0a, w0b, w0c, w0d, av0, na0, na1⟩ := hSlices
  induction bStep with
  | zero =>
    intro lo s0 live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hle hpc0 core0 h5 h6 _ _
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bne_jal (regions := regs4) (by decide)
      (by unfold IDX_W4_BSEARCH_CHK; omega) .x6 .x0 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s0 (by simpa only [IDX_W4_BSEARCH_LOOP] using hpc0)
    rw [ite_eq_right (not_not.mpr (by rw [h6, MachineState.getReg_x0]; rfl))] at pc1
    exact ⟨s1, bs1, k1, by omega, pc1, m1, (r1 .x5).trans h5, r1 .x29, r1 .x30⟩
  | succ b' ih =>
    intro lo s0 live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hle hpc0 core0 h5 h6 hTbl hQKey
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h6
    have hb2 : 2 ^ (b' + 1) = 2 ^ b' + 2 ^ b' := by rw [Nat.pow_succ, Nat.mul_two]
    have hmidLt : lo + 2 ^ b' < 2 ^ w4.mLog2 := by have := Nat.two_pow_pos b'; omega
    have h2bLt : 2 ^ b' < 2 ^ 64 := lt_of_le_of_lt (by omega : 2 ^ b' ≤ 2 ^ w4.mLog2) hM64
    have hb64 : b' < 64 := by
      by_contra hge; push Not at hge; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge; omega
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bne_jal (regions := regs4) (by decide)
      (by unfold IDX_W4_BSEARCH_CHK; omega) .x6 .x0 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s0 (by simpa only [IDX_W4_BSEARCH_LOOP] using hpc0)
    have hne0 : s0.getReg .x6 ≠ s0.getReg .x0 := by
      rw [h6, MachineState.getReg_x0]; intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2bLt] at this; exact (Nat.ne_of_gt (Nat.two_pow_pos b')) this
    rw [ite_eq_left hne0] at pc1
    obtain ⟨s2, k2, pc2, m2, r2_7, r2⟩ := ex_add (regions := regs4) (by decide) .x7 .x5 .x6 (by decide) (codeSlice_head c1) s1 pc1
    have h2_7 : s2.getReg .x7 = BitVec.ofNat 64 (lo + 2 ^ b') := by
      rw [r2_7, r1 .x5, h5, r1 .x6, h6, ← BitVec.ofNat_add]
    obtain ⟨s3, k3, pc3, m3, r3_10, r3⟩ := ex_w4_load_tbl_ptr_slice (regions := regs4) (start := 12257) (by decide)
      .x10 .x7 (by decide) (by decide) (by decide) (by decide) hvTbl (lt_of_lt_of_le hmidLt hM57) c2 s2 pc2
      ((r2 .x29 (by decide)).trans ((r1 .x29).trans core0.w3.reg29)) h2_7
    have hm3 : s3.mem = s0.mem := m3.trans (m2.trans m1)
    have hpres3 : ∀ r, r ∉ [.x7, .x10, .x31] → s3.getReg r = s0.getReg r := fun r hr =>
      (r3 r (fun h => hr (by subst h; decide)) (fun h => hr (by subst h; decide))).trans ((r2 r (fun h => hr (by subst h; decide))).trans (r1 r))
    let kM := babaiSeedKey5 w4.wMuDigits pAlloc eAlloc muInt (sorted ⟨lo + 2 ^ b', hmidLt⟩)
    let kQ := babaiSeedKey5 w4.wMuDigits pAlloc eAlloc muInt qSeed
    have hTM := hTbl (lo + 2 ^ b') hmidLt; simp only [hmidLt, ↓reduceDIte] at hTM
    -- Helper for 1 word of `BSEARCH_LOOP` (literal offsets avoid any `w4Image` unification):
    have cmpWord : ∀ (off off1 off10 off12 off13 off15 off16 boff : Nat) (imm : BitVec 12) (u : Fin 5) (sA : State),
        off1 = off + 1 → off10 = off + 10 → off12 = off + 12 → off13 = off + 13 → off15 = off + 15 → off16 = off + 16 →
        boff = 8 * u.val → imm = BitVec.ofNat 12 (8 * u.val) → off + 16 < 2 ^ 18 →
        CodeSlice (w4Image w4 esc) off [.LD .x11 .x10 imm] →
        CodeSlice (w4Image w4 esc) off1 (w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + boff)) →
        CodeSlice (w4Image w4 esc) off10 [.SLTU .x31 .x11 .x12, .BEQ .x31 .x0 8, .JAL .x0 (jalOff off12 IDX_W4_BSEARCH_ADV)] →
        CodeSlice (w4Image w4 esc) off13 [.SLTU .x31 .x12 .x11, .BEQ .x31 .x0 8, .JAL .x0 (jalOff off15 IDX_W4_BSEARCH_NOADV)] →
        sA.pc = pcAt off → sA.mem = s0.mem → sA.getReg .x10 = s3.getReg .x10 → sA.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) →
        ((kM u).toNat < (kQ u).toNat → ∃ sB stB, Cps (w4Image w4 esc) regs4 sA sB stB stB ∧ stB ≤ 14 ∧
          sB.pc = pcAt IDX_W4_BSEARCH_ADV ∧ sB.mem = s0.mem ∧ (∀ r, r ∉ [.x11, .x12, .x31] → sB.getReg r = sA.getReg r)) ∧
        ((kQ u).toNat < (kM u).toNat → ∃ sB stB, Cps (w4Image w4 esc) regs4 sA sB stB stB ∧ stB ≤ 17 ∧
          sB.pc = pcAt IDX_W4_BSEARCH_NOADV ∧ sB.mem = s0.mem ∧ (∀ r, r ∉ [.x11, .x12, .x31] → sB.getReg r = sA.getReg r)) ∧
        (kM u = kQ u → ∃ sB stB, Cps (w4Image w4 esc) regs4 sA sB stB stB ∧ stB ≤ 17 ∧
          sB.pc = pcAt off16 ∧ sB.mem = s0.mem ∧ (∀ r, r ∉ [.x11, .x12, .x31] → sB.getReg r = sA.getReg r)) := by
      intro off off1 off10 off12 off13 off15 off16 boff imm u sA ho1 ho10 ho12 ho13 ho15 ho16 hboff himm hob l0 l1 l2 l3 hpcA hmA h10A h29A
      subst ho1; subst ho10; subst ho12; subst ho13; subst ho15; subst ho16; subst hboff; subst himm
      obtain ⟨b1, kb1, pcb1, mb1, rb1_11, rb1⟩ := ex_w4_ld_tbl_word (by omega) .x11 .x10 (by decide) hmidLt (by omega) (codeSlice_head l0) sA hpcA (h10A.trans r3_10) (core0.realizes.of_mem_eq hmA) hacc
      obtain ⟨b2, kb2, pcb2, mb2, rb2_12, rb2⟩ := ex_w4_ld_const_slice (regions := regs4) (start := off + 1) (by omega) .x12 (by decide) .w4QueryBuf u.val (by change u.val < 16; omega) (hvQ u.val u.isLt) (by simpa [W4WordKind.toRegion] using l1) b1 pcb1 ((rb1 .x29 (by decide)).trans h29A) (core0.realizes.of_mem_eq (mb1.trans hmA)) hacc
      obtain ⟨b3, bs3, kb3, hbs3, pcb3, mb3, rb3⟩ := ex_sltu_beq_jal (regions := regs4) (by omega) (by unfold IDX_W4_BSEARCH_ADV; omega) .x11 .x12 (codeSlice_head l2) (codeSlice_head (codeSlice_tail l2)) (codeSlice_head (codeSlice_tail (codeSlice_tail l2))) b2 (by simpa only [Nat.add_assoc, Nat.reduceAdd] using pcb2)
      have hb2_11 : b2.getReg .x11 = kM u := (rb2 .x11 (by decide) (by decide)).trans (rb1_11.trans (hTM.1 u))
      have hb2_12 : b2.getReg .x12 = kQ u := rb2_12.trans (hQKey u)
      have hmb3 := mb3.trans (mb2.trans (mb1.trans hmA))
      have hpr3 : ∀ r, r ∉ [.x11, .x12, .x31] → b3.getReg r = sA.getReg r := fun r hr =>
        (rb3 r (fun h => hr (by subst h; decide))).trans ((rb2 r (fun h => hr (by subst h; decide)) (fun h => hr (by subst h; decide))).trans (rb1 r (fun h => hr (by subst h; decide))))
      refine ⟨fun hlt => ?_, fun hgt => ?_, fun heq => ?_⟩
      · rw [ite_eq_left (by rw [hb2_11, hb2_12]; exact hlt)] at pcb3
        exact ⟨b3, _, (kb1.trans kb2).trans kb3, by omega, pcb3, hmb3, hpr3⟩
      · rw [ite_eq_right (by rw [hb2_11, hb2_12]; omega)] at pcb3
        obtain ⟨b4, bs4, kb4, hbs4, pcb4, mb4, rb4⟩ := ex_sltu_beq_jal (regions := regs4) (by omega) (by unfold IDX_W4_BSEARCH_NOADV; omega) .x12 .x11 (codeSlice_head l3) (codeSlice_head (codeSlice_tail l3)) (codeSlice_head (codeSlice_tail (codeSlice_tail l3))) b3 (by simpa only [Nat.add_assoc, Nat.reduceAdd] using pcb3)
        rw [ite_eq_left (by rw [rb3 .x12 (by decide), rb3 .x11 (by decide), hb2_11, hb2_12]; exact hgt)] at pcb4
        exact ⟨b4, _, ((kb1.trans kb2).trans kb3).trans kb4, by omega, pcb4, mb4.trans hmb3,
          fun r hr => (rb4 r (fun h => hr (by subst h; decide))).trans (hpr3 r hr)⟩
      · rw [ite_eq_right (by rw [hb2_11, hb2_12, heq]; omega)] at pcb3
        obtain ⟨b4, bs4, kb4, hbs4, pcb4, mb4, rb4⟩ := ex_sltu_beq_jal (regions := regs4) (by omega) (by unfold IDX_W4_BSEARCH_NOADV; omega) .x12 .x11 (codeSlice_head l3) (codeSlice_head (codeSlice_tail l3)) (codeSlice_head (codeSlice_tail (codeSlice_tail l3))) b3 (by simpa only [Nat.add_assoc, Nat.reduceAdd] using pcb3)
        rw [ite_eq_right (by rw [rb3 .x12 (by decide), rb3 .x11 (by decide), hb2_11, hb2_12, heq]; omega)] at pcb4
        exact ⟨b4, _, ((kb1.trans kb2).trans kb3).trans kb4, by omega, by simpa only [Nat.add_assoc, Nat.reduceAdd] using pcb4, mb4.trans hmb3,
          fun r hr => (rb4 r (fun h => hr (by subst h; decide))).trans (hpr3 r hr)⟩
    -- Unify the 5-word comparison into one clean reach theorem to `ADV` (if `kM ≤ kQ`) or `NOADV` (if `kQ < kM`)!
    have hCmpEnd : ∃ sC stC, Cps (w4Image w4 esc) regs4 s3 sC stC stC ∧ stC ≤ 85 ∧ sC.mem = s0.mem ∧
        sC.pc = pcAt (if keyNat (sorted ⟨lo + 2 ^ b', hmidLt⟩) ≤ keyNat qSeed then IDX_W4_BSEARCH_ADV else IDX_W4_BSEARCH_NOADV) ∧
        (∀ r, r ∉ [.x11, .x12, .x31] → sC.getReg r = s3.getReg r) := by
      have hspec := key5Cmp_spec kM kQ
      have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (hpres3 .x29 (by decide)).trans core0.w3.reg29
      have hc4 := cmpWord 12267 12268 12277 12279 12280 12282 12283 32 32 ⟨4, by decide⟩ s3 rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) w4a w4b w4c w4d pc3 hm3 rfl h3_29
      by_cases e4 : kM 4 = kQ 4
      · obtain ⟨q4, st4, c4, hst4, pc4, m4, rq4⟩ := hc4.2.2 e4
        have hc3 := cmpWord 12283 12284 12293 12295 12296 12298 12299 24 24 ⟨3, by decide⟩ q4 rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) w3a w3b w3c w3d pc4 m4 (rq4 .x10 (by decide)) ((rq4 .x29 (by decide)).trans h3_29)
        by_cases e3 : kM 3 = kQ 3
        · obtain ⟨q3, st3, c3, hst3, pc3', m3', rq3⟩ := hc3.2.2 e3
          have hc2 := cmpWord 12299 12300 12309 12311 12312 12314 12315 16 16 ⟨2, by decide⟩ q3 rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) w2a w2b w2c w2d pc3' m3' ((rq3 .x10 (by decide)).trans (rq4 .x10 (by decide))) ((rq3 .x29 (by decide)).trans ((rq4 .x29 (by decide)).trans h3_29))
          by_cases e2 : kM 2 = kQ 2
          · obtain ⟨q2, st2, c2', hst2, pc2', m2', rq2⟩ := hc2.2.2 e2
            have hc1 := cmpWord 12315 12316 12325 12327 12328 12330 12331 8 8 ⟨1, by decide⟩ q2 rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) w1a w1b w1c w1d pc2' m2' ((rq2 .x10 (by decide)).trans ((rq3 .x10 (by decide)).trans (rq4 .x10 (by decide)))) ((rq2 .x29 (by decide)).trans ((rq3 .x29 (by decide)).trans ((rq4 .x29 (by decide)).trans h3_29)))
            by_cases e1 : kM 1 = kQ 1
            · obtain ⟨q1, st1, c1', hst1, pc1', m1', rq1⟩ := hc1.2.2 e1
              have hc0 := cmpWord 12331 12332 12341 12343 12344 12346 12347 0 0 ⟨0, by decide⟩ q1 rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) w0a w0b w0c w0d pc1' m1' ((rq1 .x10 (by decide)).trans ((rq2 .x10 (by decide)).trans ((rq3 .x10 (by decide)).trans (rq4 .x10 (by decide))))) ((rq1 .x29 (by decide)).trans ((rq2 .x29 (by decide)).trans ((rq3 .x29 (by decide)).trans ((rq4 .x29 (by decide)).trans h3_29))))
              by_cases e0 : kM 0 = kQ 0
              · obtain ⟨q0, st0, c0', hst0, pc0', m0', rq0⟩ := hc0.2.2 e0
                have hleM : keyNat (sorted ⟨lo + 2 ^ b', hmidLt⟩) ≤ keyNat qSeed :=
                  le_of_eq (key5ToNat_eq_of_words e0 e1 e2 e3 e4)
                exact ⟨q0, _, (((c4.trans c3).trans c2').trans c1').trans c0', by omega, m0',
                  by rw [ite_eq_left hleM]; exact pc0',
                  fun r hr => (rq0 r hr).trans ((rq1 r hr).trans ((rq2 r hr).trans ((rq3 r hr).trans (rq4 r hr))))⟩
              · rcases lt_or_gt_of_ne (fun h => e0 (BitVec.eq_of_toNat_eq h)) with hlt | hgt
                · obtain ⟨q0, st0, c0', hst0, pc0', m0', rq0⟩ := hc0.1 hlt
                  have hleM : keyNat (sorted ⟨lo + 2 ^ b', hmidLt⟩) ≤ keyNat qSeed :=
                    le_of_lt (key5ToNat_lt_0 e4 e3 e2 e1 hlt)
                  exact ⟨q0, _, (((c4.trans c3).trans c2').trans c1').trans c0', by omega, m0', by rw [ite_eq_left hleM]; exact pc0',
                    fun r hr => (rq0 r hr).trans ((rq1 r hr).trans ((rq2 r hr).trans ((rq3 r hr).trans (rq4 r hr))))⟩
                · obtain ⟨q0, st0, c0', hst0, pc0', m0', rq0⟩ := hc0.2.1 hgt
                  have hgtM : ¬ keyNat (sorted ⟨lo + 2 ^ b', hmidLt⟩) ≤ keyNat qSeed :=
                    not_le_of_gt (key5ToNat_lt_0 e4.symm e3.symm e2.symm e1.symm hgt)
                  exact ⟨q0, _, (((c4.trans c3).trans c2').trans c1').trans c0', by omega, m0', by rw [ite_eq_right hgtM]; exact pc0',
                    fun r hr => (rq0 r hr).trans ((rq1 r hr).trans ((rq2 r hr).trans ((rq3 r hr).trans (rq4 r hr))))⟩
            · rcases lt_or_gt_of_ne (fun h => e1 (BitVec.eq_of_toNat_eq h)) with hlt | hgt
              · obtain ⟨q1, st1, c1', hst1, pc1', m1', rq1⟩ := hc1.1 hlt
                have hleM : keyNat (sorted ⟨lo + 2 ^ b', hmidLt⟩) ≤ keyNat qSeed :=
                  le_of_lt (key5ToNat_lt_1 e4 e3 e2 hlt)
                exact ⟨q1, _, ((c4.trans c3).trans c2').trans c1', by omega, m1', by rw [ite_eq_left hleM]; exact pc1',
                  fun r hr => (rq1 r hr).trans ((rq2 r hr).trans ((rq3 r hr).trans (rq4 r hr)))⟩
              · obtain ⟨q1, st1, c1', hst1, pc1', m1', rq1⟩ := hc1.2.1 hgt
                have hgtM : ¬ keyNat (sorted ⟨lo + 2 ^ b', hmidLt⟩) ≤ keyNat qSeed :=
                  not_le_of_gt (key5ToNat_lt_1 e4.symm e3.symm e2.symm hgt)
                exact ⟨q1, _, ((c4.trans c3).trans c2').trans c1', by omega, m1', by rw [ite_eq_right hgtM]; exact pc1',
                  fun r hr => (rq1 r hr).trans ((rq2 r hr).trans ((rq3 r hr).trans (rq4 r hr)))⟩
          · rcases lt_or_gt_of_ne (fun h => e2 (BitVec.eq_of_toNat_eq h)) with hlt | hgt
            · obtain ⟨q2, st2, c2', hst2, pc2', m2', rq2⟩ := hc2.1 hlt
              have hleM : keyNat (sorted ⟨lo + 2 ^ b', hmidLt⟩) ≤ keyNat qSeed :=
                le_of_lt (key5ToNat_lt_2 e4 e3 hlt)
              exact ⟨q2, _, (c4.trans c3).trans c2', by omega, m2', by rw [ite_eq_left hleM]; exact pc2',
                fun r hr => (rq2 r hr).trans ((rq3 r hr).trans (rq4 r hr))⟩
            · obtain ⟨q2, st2, c2', hst2, pc2', m2', rq2⟩ := hc2.2.1 hgt
              have hgtM : ¬ keyNat (sorted ⟨lo + 2 ^ b', hmidLt⟩) ≤ keyNat qSeed :=
                not_le_of_gt (key5ToNat_lt_2 e4.symm e3.symm hgt)
              exact ⟨q2, _, (c4.trans c3).trans c2', by omega, m2', by rw [ite_eq_right hgtM]; exact pc2',
                fun r hr => (rq2 r hr).trans ((rq3 r hr).trans (rq4 r hr))⟩
        · rcases lt_or_gt_of_ne (fun h => e3 (BitVec.eq_of_toNat_eq h)) with hlt | hgt
          · obtain ⟨q3, st3, c3, hst3, pc3', m3', rq3⟩ := hc3.1 hlt
            have hleM : keyNat (sorted ⟨lo + 2 ^ b', hmidLt⟩) ≤ keyNat qSeed :=
              le_of_lt (key5ToNat_lt_3 e4 hlt)
            exact ⟨q3, _, c4.trans c3, by omega, m3', by rw [ite_eq_left hleM]; exact pc3', fun r hr => (rq3 r hr).trans (rq4 r hr)⟩
          · obtain ⟨q3, st3, c3, hst3, pc3', m3', rq3⟩ := hc3.2.1 hgt
            have hgtM : ¬ keyNat (sorted ⟨lo + 2 ^ b', hmidLt⟩) ≤ keyNat qSeed :=
              not_le_of_gt (key5ToNat_lt_3 e4.symm hgt)
            exact ⟨q3, _, c4.trans c3, by omega, m3', by rw [ite_eq_right hgtM]; exact pc3', fun r hr => (rq3 r hr).trans (rq4 r hr)⟩
      · rcases lt_or_gt_of_ne (fun h => e4 (BitVec.eq_of_toNat_eq h)) with hlt | hgt
        · obtain ⟨q4, st4, c4, hst4, pc4, m4, rq4⟩ := hc4.1 hlt
          have hleM : keyNat (sorted ⟨lo + 2 ^ b', hmidLt⟩) ≤ keyNat qSeed :=
            le_of_lt (key5ToNat_lt_4 hlt)
          exact ⟨q4, st4, c4, by omega, m4, by rw [ite_eq_left hleM]; exact pc4, rq4⟩
        · obtain ⟨q4, st4, c4, hst4, pc4, m4, rq4⟩ := hc4.2.1 hgt
          have hgtM : ¬ keyNat (sorted ⟨lo + 2 ^ b', hmidLt⟩) ≤ keyNat qSeed :=
            not_le_of_gt (key5ToNat_lt_4 hgt)
          exact ⟨q4, st4, c4, by omega, m4, by rw [ite_eq_right hgtM]; exact pc4, rq4⟩
    obtain ⟨sC, stC, kC, hstC, mC, pcC, rC⟩ := hCmpEnd
    let lo' := if keyNat (sorted ⟨lo + 2 ^ b', hmidLt⟩) ≤ keyNat qSeed then lo + 2 ^ b' else lo
    have hToNoAdv : ∃ sD stD, Cps (w4Image w4 esc) regs4 sC sD stD stD ∧ stD ≤ 1 ∧
        sD.pc = pcAt IDX_W4_BSEARCH_NOADV ∧ sD.mem = s0.mem ∧
        sD.getReg .x5 = BitVec.ofNat 64 lo' ∧ sD.getReg .x6 = BitVec.ofNat 64 (2 ^ b') ∧
        sD.getReg .x29 = s0.getReg .x29 ∧ sD.getReg .x30 = s0.getReg .x30 := by
      by_cases hleC : keyNat (sorted ⟨lo + 2 ^ b', hmidLt⟩) ≤ keyNat qSeed
      · rw [ite_eq_left hleC] at pcC
        obtain ⟨sD, kD, pcD, mD, rD_5, rD⟩ := ex_add (regions := regs4) (by decide) .x5 .x7 .x0 (by decide) (codeSlice_head av0) sC (by simpa only [IDX_W4_BSEARCH_ADV] using pcC)
        refine ⟨sD, 1, kD, le_rfl, pcD, mD.trans mC, ?_,
          (rD .x6 (by decide)).trans ((rC .x6 (by decide)).trans ((hpres3 .x6 (by decide)).trans h6)),
          (rD .x29 (by decide)).trans ((rC .x29 (by decide)).trans (hpres3 .x29 (by decide))),
          (rD .x30 (by decide)).trans ((rC .x30 (by decide)).trans (hpres3 .x30 (by decide)))⟩
        rw [rD_5, rC .x7 (by decide), r3 .x7 (by decide) (by decide), h2_7, MachineState.getReg_x0, BitVec.add_zero]
        dsimp only [lo']; rw [ite_eq_left hleC]
      · rw [ite_eq_right hleC] at pcC
        exact ⟨sC, 0, Cps.refl _ _ _, by decide, pcC, mC,
          by dsimp only [lo']; rw [ite_eq_right hleC]; exact (rC .x5 (by decide)).trans ((hpres3 .x5 (by decide)).trans h5),
          (rC .x6 (by decide)).trans ((hpres3 .x6 (by decide)).trans h6),
          (rC .x29 (by decide)).trans (hpres3 .x29 (by decide)),
          (rC .x30 (by decide)).trans (hpres3 .x30 (by decide))⟩
    obtain ⟨sD, stD, kD, hstD, pcD, mD, rD5, rD6, rD29, rD30⟩ := hToNoAdv
    obtain ⟨sN1, kN1, pcN1, mN1, rN1_6, rN1⟩ := ex_srli (regions := regs4) (by decide) .x6 .x6 (by decide) 1#6 (codeSlice_head na0) sD (by simpa only [IDX_W4_BSEARCH_NOADV] using pcD)
    obtain ⟨sN2, kN2, pcN2, mN2, rN2⟩ := ex_jal_x0 (regions := regs4) (idx := 12349) (tgt := IDX_W4_BSEARCH_LOOP) (by decide) (by unfold IDX_W4_BSEARCH_LOOP; omega) (codeSlice_head na1) sN1 pcN1
    have hmN := mN2.trans (mN1.trans mD)
    have coreN := core0.of_w4_step ((rN2 .x29).trans ((rN1 .x29 (by decide)).trans (rD29.trans core0.w3.reg29)))
      ((rN2 .x30).trans ((rN1 .x30 (by decide)).trans (rD30.trans core0.w3.reg30))) (CellControl64.of_memory hmN) (core0.realizes.of_mem_eq hmN)
    have hle' : lo' + 2 ^ b' ≤ 2 ^ w4.mLog2 := by dsimp only [lo']; split_ifs <;> omega
    obtain ⟨t, stR, kR, hstR, pcR, mR, rR5, rR29, rR30⟩ :=
      ih lo' sN2 live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hle' pcN2 coreN
        ((rN2 .x5).trans ((rN1 .x5 (by decide)).trans rD5))
        (by rw [rN2 .x6, rN1_6, rD6, bv_shr1_two_pow hb64]) hTbl hQKey
    have haux : pow2BinSearchAux (fun x y => decide (x ≤ y)) keyNat sorted (keyNat qSeed) (b' + 1) lo =
        pow2BinSearchAux (fun x y => decide (x ≤ y)) keyNat sorted (keyNat qSeed) b' lo' := by
      simp only [pow2BinSearchAux, hmidLt, ↓reduceDIte, lo']
      by_cases hc : keyNat (sorted ⟨lo + 2 ^ b', hmidLt⟩) ≤ keyNat qSeed
      · simp [hc]
      · simp [hc]
    refine ⟨t, _, ((((((k1.trans k2).trans k3).trans kC).trans kD).trans kN1).trans kN2).trans kR, ?_, pcR, mR.trans hmN,
      by rw [haux]; exact rR5,
      rR29.trans ((rN2 .x29).trans ((rN1 .x29 (by decide)).trans rD29)),
      rR30.trans ((rN2 .x30).trans ((rN1 .x30 (by decide)).trans rD30))⟩
    have : (b' + 1) * 102 = b' * 102 + 102 := by ring
    omega

/-- Checks if `sorted[idx]` collides with `qSeed` (`IDX_W4_BSEARCH_CHK → IDX_W4_QUERY_LOOP`). -/
private theorem bsearch_chk_at {maxDim S a b p k mStar : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (hkp : k ≤ p) (hp : p ≤ maxDim) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    {pAlloc eAlloc : Fin mStar → Nat} {muInt : Fin mStar → Fin mStar → Int}
    (sorted : Fin (2 ^ w4.mLog2) → Fin 6 → Word) (idx : Fin (2 ^ w4.mLog2)) (qSeed : Fin 6 → Word) {s0 : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core0 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s0
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (hpc0 : s0.pc = pcAt IDX_W4_BSEARCH_CHK)
    (h5 : s0.getReg .x5 = BitVec.ofNat 64 idx.val)
    (hHit0 : w4Words ⟨.w4Persist, 6⟩ = 0#64)
    (hTbl : TableMatches w4 pAlloc eAlloc muInt w4Words (2 ^ w4.mLog2)
      (fun t => if ht : t < 2 ^ w4.mLog2 then sorted ⟨t, ht⟩ else fun _ => 0#64))
    (hQKey : ∀ u : Fin 5, w4Words ⟨.w4QueryBuf, u.val⟩ = babaiSeedKey5 w4.wMuDigits pAlloc eAlloc muInt qSeed u)
    (hQSeed : ∀ u : Fin 6, w4Words ⟨.w4QueryBuf, 5 + u.val⟩ = qSeed u) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    ∃ t st w4Words', Cps (w4Image w4 esc) regs4 s0 t st st ∧ st ≤ 330 ∧
      t.pc = pcAt IDX_W4_QUERY_LOOP ∧
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words' ∧
      (∀ w : W4Word, w ≠ ⟨.w4Persist, 6⟩ → (∀ u < 12, w ≠ ⟨.w4Persist, 16 + u⟩) → w4Words' w = w4Words w) ∧
      ((babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt (sorted idx) =
          babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt qSeed ∧ sorted idx ≠ qSeed →
        w4Words' ⟨.w4Persist, 6⟩ = 1#64 ∧
        (∀ u : Fin 6, w4Words' ⟨.w4Persist, 16 + u.val⟩ = sorted idx u) ∧
        (∀ u : Fin 6, w4Words' ⟨.w4Persist, 22 + u.val⟩ = qSeed u)) ∧
       (¬ (babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt (sorted idx) =
          babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt qSeed ∧ sorted idx ≠ qSeed) →
        w4Words' ⟨.w4Persist, 6⟩ = 0#64)) := by
  intro regs4
  let keyNat : (Fin 6 → Word) → Nat := babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt
  let e := sorted idx
  have hacc := hs.w4Access hkp hp; have hw3 := hs.w3_on; have hm57 := w4_mLog2_lt_57 hs
  have hM57 : 2 ^ w4.mLog2 ≤ 2 ^ 57 := Nat.pow_le_pow_right (by decide) (by omega)
  have hvTbl := hs.w4Region_base_lt_44 .w4Table
  have hvQ : ∀ u < 11, W4WordKind.w4QueryBuf.toRegion.base w4 + 8 * u < 2 ^ 44 := fun u hu =>
    hs.w4Word_offset_lt_44 .w4QueryBuf (by decide) u (by change u < 16; omega)
  have hvP : ∀ u < 28, W4WordKind.w4Persist.toRegion.base w4 + 8 * u < 2 ^ 44 := fun u hu =>
    hs.w4Word_offset_lt_44 .w4Persist (by decide) u (by change u < 32; omega)
  have hbc0 : CodeSlice (w4Image w4 esc) 12350 (segW4_BSEARCH_CHK w4 esc) := by
    simpa only [IDX_W4_BSEARCH_CHK] using (w4Segs_QUERY_INIT w4 esc hw3).seg_BSEARCH_CHK
  unfold segW4_BSEARCH_CHK at hbc0
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12360) hbc0 (by simp [len_w4LoadTblPtr])
  obtain ⟨k0a, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12361) h rfl
  obtain ⟨k0b, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12370) h (by simp [len_w4LdConst])
  obtain ⟨k0c, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12372) h rfl
  obtain ⟨k1a, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12373) h rfl
  obtain ⟨k1b, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12382) h (by simp [len_w4LdConst])
  obtain ⟨k1c, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12384) h rfl
  obtain ⟨k2a, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12385) h rfl
  obtain ⟨k2b, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12394) h (by simp [len_w4LdConst])
  obtain ⟨k2c, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12396) h rfl
  obtain ⟨k3a, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12397) h rfl
  obtain ⟨k3b, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12406) h (by simp [len_w4LdConst])
  obtain ⟨k3c, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12408) h rfl
  obtain ⟨k4a, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12409) h rfl
  obtain ⟨k4b, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12418) h (by simp [len_w4LdConst])
  obtain ⟨k4c, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12420) h rfl
  obtain ⟨xinit, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12421) h rfl
  obtain ⟨s0a, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12422) h rfl
  obtain ⟨s0b, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12431) h (by simp [len_w4LdConst])
  obtain ⟨s0c, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12432) h rfl
  obtain ⟨s0d, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12433) h rfl
  obtain ⟨s1a, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12434) h rfl
  obtain ⟨s1b, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12443) h (by simp [len_w4LdConst])
  obtain ⟨s1c, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12444) h rfl
  obtain ⟨s1d, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12445) h rfl
  obtain ⟨s2a, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12446) h rfl
  obtain ⟨s2b, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12455) h (by simp [len_w4LdConst])
  obtain ⟨s2c, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12456) h rfl
  obtain ⟨s2d, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12457) h rfl
  obtain ⟨s3a, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12458) h rfl
  obtain ⟨s3b, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12467) h (by simp [len_w4LdConst])
  obtain ⟨s3c, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12468) h rfl
  obtain ⟨s3d, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12469) h rfl
  obtain ⟨s4a, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12470) h rfl
  obtain ⟨s4b, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12479) h (by simp [len_w4LdConst])
  obtain ⟨s4c, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12480) h rfl
  obtain ⟨s4d, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12481) h rfl
  obtain ⟨s5a, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12482) h rfl
  obtain ⟨s5b, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12491) h (by simp [len_w4LdConst])
  obtain ⟨s5c, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12492) h rfl
  obtain ⟨s5d, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12493) h rfl
  obtain ⟨hbne14, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12495) h rfl
  obtain ⟨hf1, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12496) h rfl
  obtain ⟨hf2, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12505) h (by simp [len_w4SdConst])
  obtain ⟨w0a, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12506) h rfl
  obtain ⟨w0b, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12515) h (by simp [len_w4SdConst])
  obtain ⟨w0c, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12524) h (by simp [len_w4LdConst])
  obtain ⟨w0d, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12533) h (by simp [len_w4SdConst])
  obtain ⟨w1a, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12534) h rfl
  obtain ⟨w1b, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12543) h (by simp [len_w4SdConst])
  obtain ⟨w1c, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12552) h (by simp [len_w4LdConst])
  obtain ⟨w1d, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12561) h (by simp [len_w4SdConst])
  obtain ⟨w2a, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12562) h rfl
  obtain ⟨w2b, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12571) h (by simp [len_w4SdConst])
  obtain ⟨w2c, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12580) h (by simp [len_w4LdConst])
  obtain ⟨w2d, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12589) h (by simp [len_w4SdConst])
  obtain ⟨w3a, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12590) h rfl
  obtain ⟨w3b, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12599) h (by simp [len_w4SdConst])
  obtain ⟨w3c, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12608) h (by simp [len_w4LdConst])
  obtain ⟨w3d, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12617) h (by simp [len_w4SdConst])
  obtain ⟨w4a, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12618) h rfl
  obtain ⟨w4b, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12627) h (by simp [len_w4SdConst])
  obtain ⟨w4c, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12636) h (by simp [len_w4LdConst])
  obtain ⟨w4d, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12645) h (by simp [len_w4SdConst])
  obtain ⟨w5a, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12646) h rfl
  obtain ⟨w5b, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12655) h (by simp [len_w4SdConst])
  obtain ⟨w5c, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12664) h (by simp [len_w4LdConst])
  obtain ⟨w5d, h⟩ := codeSlice_w4Seq_cons_eq (s' := 12673) h (by simp [len_w4SdConst])
  obtain ⟨hjEnd, _⟩ := codeSlice_w4Seq_cons h
  clear hbc0
  let kE := babaiSeedKey5 w4.wMuDigits pAlloc eAlloc muInt e
  let kQ := babaiSeedKey5 w4.wMuDigits pAlloc eAlloc muInt qSeed
  have hTE := hTbl idx.val idx.isLt; simp only [idx.isLt, ↓reduceDIte, Fin.eta] at hTE
  obtain ⟨s1, k1, pc1, m1, r1_10, r1⟩ := ex_w4_load_tbl_ptr_slice (regions := regs4) (start := 12350) (by decide)
    .x10 .x5 (by decide) (by decide) (by decide) (by decide) hvTbl (lt_of_lt_of_le idx.isLt hM57) c0 s0 (by simpa only [IDX_W4_BSEARCH_CHK] using hpc0) core0.w3.reg29 h5
  have h1_29 := (r1 .x29 (by decide) (by decide)).trans core0.w3.reg29
  have h1_30 := (r1 .x30 (by decide) (by decide)).trans core0.w3.reg30
  have hkeyNe : ∀ u : Fin 5, kE u ≠ kQ u → ¬ (keyNat e = keyNat qSeed ∧ e ≠ qSeed) :=
    fun u hne ⟨hk, _⟩ => hne (congrFun (key5_eq_of_key5ToNat_eq kE kQ hk) u)
  have chkKey : ∀ (off off1 off10 off11 off12 boff : Nat) (imm : BitVec 12) (u : Fin 5) (sA : State),
      off1 = off + 1 → off10 = off + 10 → off11 = off + 11 → off12 = off + 12 →
      boff = 8 * u.val → imm = BitVec.ofNat 12 (8 * u.val) → off + 12 < 2 ^ 18 →
      CodeSlice (w4Image w4 esc) off [.LD .x11 .x10 imm] →
      CodeSlice (w4Image w4 esc) off1 (w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + boff)) →
      CodeSlice (w4Image w4 esc) off10 [.BEQ .x11 .x12 8, .JAL .x0 (jalOff off11 IDX_W4_QUERY_LOOP)] →
      sA.pc = pcAt off → sA.mem = s0.mem → sA.getReg .x10 = s1.getReg .x10 → sA.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) →
      (kE u = kQ u → ∃ sB bs, Cps (w4Image w4 esc) regs4 sA sB (10 + bs) (10 + bs) ∧ bs ≤ 2 ∧
        sB.pc = pcAt off12 ∧ sB.mem = s0.mem ∧ (∀ r, r ∉ [.x11, .x12, .x31] → sB.getReg r = sA.getReg r)) ∧
      (kE u ≠ kQ u → ∃ sB bs, Cps (w4Image w4 esc) regs4 sA sB (10 + bs) (10 + bs) ∧ bs ≤ 2 ∧
        sB.pc = pcAt IDX_W4_QUERY_LOOP ∧ sB.mem = s0.mem ∧ (∀ r, r ∉ [.x11, .x12, .x31] → sB.getReg r = sA.getReg r)) := by
    intro off off1 off10 off11 off12 boff imm u sA ho1 ho10 ho11 ho12 hboff himm hob l0 l1 l2 hpcA hmA h10A h29A
    subst ho1; subst ho10; subst ho11; subst ho12; subst hboff; subst himm
    obtain ⟨b1, kb1, pcb1, mb1, rb1_11, rb1⟩ := ex_w4_ld_tbl_word (by omega) .x11 .x10 (by decide) idx.isLt (by omega) (codeSlice_head l0) sA hpcA (h10A.trans r1_10) (core0.realizes.of_mem_eq hmA) hacc
    obtain ⟨b2, kb2, pcb2, mb2, rb2_12, rb2⟩ := ex_w4_ld_const_slice (regions := regs4) (start := off + 1) (by omega) .x12 (by decide) .w4QueryBuf u.val (by change u.val < 16; omega) (hvQ u.val (by omega)) (by simpa [W4WordKind.toRegion] using l1) b1 pcb1 ((rb1 .x29 (by decide)).trans h29A) (core0.realizes.of_mem_eq (mb1.trans hmA)) hacc
    obtain ⟨b3, bs3, kb3, hbs3, pcb3, mb3, rb3⟩ := ex_beq_jal (regions := regs4) (by omega) (by unfold IDX_W4_QUERY_LOOP; omega) .x11 .x12 (codeSlice_head l2) (codeSlice_head (codeSlice_tail l2)) b2 (by simpa only [Nat.add_assoc, Nat.reduceAdd] using pcb2)
    have h11 : b2.getReg .x11 = kE u := (rb2 .x11 (by decide) (by decide)).trans (rb1_11.trans (hTE.1 u))
    have h12 : b2.getReg .x12 = kQ u := rb2_12.trans (hQKey u)
    have hmb := mb3.trans (mb2.trans (mb1.trans hmA))
    have hpr : ∀ r, r ∉ [.x11, .x12, .x31] → b3.getReg r = sA.getReg r := fun r hr =>
      (rb3 r).trans ((rb2 r (fun h => hr (by subst h; decide)) (fun h => hr (by subst h; decide))).trans (rb1 r (fun h => hr (by subst h; decide))))
    exact ⟨fun heq => by rw [ite_eq_left (by rw [h11, h12, heq])] at pcb3; exact ⟨b3, bs3, (kb1.trans kb2).trans kb3, hbs3, by simpa only [Nat.add_assoc, Nat.reduceAdd] using pcb3, hmb, hpr⟩,
           fun hne => by rw [ite_eq_right (by rw [h11, h12]; exact hne)] at pcb3; exact ⟨b3, bs3, (kb1.trans kb2).trans kb3, hbs3, pcb3, hmb, hpr⟩⟩
  have retMiss : ∀ (sM : State) (stM : Nat), Cps (w4Image w4 esc) regs4 s0 sM stM stM → stM ≤ 160 →
      sM.pc = pcAt IDX_W4_QUERY_LOOP → sM.mem = s0.mem → sM.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) →
      sM.getReg .x30 = BitVec.ofNat 64 k → ¬ (keyNat e = keyNat qSeed ∧ e ≠ qSeed) →
      ∃ t st w4Words', Cps (w4Image w4 esc) regs4 s0 t st st ∧ st ≤ 330 ∧ t.pc = pcAt IDX_W4_QUERY_LOOP ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words' ∧
        (∀ w : W4Word, w ≠ ⟨.w4Persist, 6⟩ → (∀ u < 12, w ≠ ⟨.w4Persist, 16 + u⟩) → w4Words' w = w4Words w) ∧
        ((keyNat e = keyNat qSeed ∧ e ≠ qSeed → w4Words' ⟨.w4Persist, 6⟩ = 1#64 ∧ (∀ u : Fin 6, w4Words' ⟨.w4Persist, 16 + u.val⟩ = e u) ∧ (∀ u : Fin 6, w4Words' ⟨.w4Persist, 22 + u.val⟩ = qSeed u)) ∧
         (¬ (keyNat e = keyNat qSeed ∧ e ≠ qSeed) → w4Words' ⟨.w4Persist, 6⟩ = 0#64)) :=
    fun sM stM cM hstM pcM mM r29M r30M hno =>
      ⟨sM, stM, w4Words, cM, by omega, pcM, core0.of_w4_step r29M r30M (CellControl64.of_memory mM) (core0.realizes.of_mem_eq mM),
        fun _ _ _ => rfl, ⟨fun h => absurd h hno, fun _ => hHit0⟩⟩
  have hck0 := chkKey 12360 12361 12370 12371 12372 0 0 ⟨0, by decide⟩ s1 rfl rfl rfl rfl rfl (by decide) (by decide) k0a k0b k0c pc1 m1 rfl h1_29
  by_cases e0 : kE 0 ≠ kQ 0
  · obtain ⟨b, bs, cb, hbs, pcb, mb, rb⟩ := hck0.2 e0
    exact retMiss b _ (k1.trans cb) (by omega) pcb mb ((rb .x29 (by decide)).trans h1_29) ((rb .x30 (by decide)).trans h1_30) (hkeyNe ⟨0, by decide⟩ e0)
  · push Not at e0; obtain ⟨q0, bq0, cq0, hbq0, pcq0, mq0, rq0⟩ := hck0.1 e0
    have hck1 := chkKey 12372 12373 12382 12383 12384 8 8 ⟨1, by decide⟩ q0 rfl rfl rfl rfl rfl (by decide) (by decide) k1a k1b k1c pcq0 mq0 (rq0 .x10 (by decide)) ((rq0 .x29 (by decide)).trans h1_29)
    by_cases e1 : kE 1 ≠ kQ 1
    · obtain ⟨b, bs, cb, hbs, pcb, mb, rb⟩ := hck1.2 e1
      exact retMiss b _ ((k1.trans cq0).trans cb) (by omega) pcb mb ((rb .x29 (by decide)).trans ((rq0 .x29 (by decide)).trans h1_29)) ((rb .x30 (by decide)).trans ((rq0 .x30 (by decide)).trans h1_30)) (hkeyNe ⟨1, by decide⟩ e1)
    · push Not at e1; obtain ⟨q1, bq1, cq1, hbq1, pcq1, mq1, rq1⟩ := hck1.1 e1
      have hck2 := chkKey 12384 12385 12394 12395 12396 16 16 ⟨2, by decide⟩ q1 rfl rfl rfl rfl rfl (by decide) (by decide) k2a k2b k2c pcq1 mq1 ((rq1 .x10 (by decide)).trans (rq0 .x10 (by decide))) ((rq1 .x29 (by decide)).trans ((rq0 .x29 (by decide)).trans h1_29))
      by_cases e2 : kE 2 ≠ kQ 2
      · obtain ⟨b, bs, cb, hbs, pcb, mb, rb⟩ := hck2.2 e2
        exact retMiss b _ (((k1.trans cq0).trans cq1).trans cb) (by omega) pcb mb ((rb .x29 (by decide)).trans ((rq1 .x29 (by decide)).trans ((rq0 .x29 (by decide)).trans h1_29))) ((rb .x30 (by decide)).trans ((rq1 .x30 (by decide)).trans ((rq0 .x30 (by decide)).trans h1_30))) (hkeyNe ⟨2, by decide⟩ e2)
      · push Not at e2; obtain ⟨q2, bq2, cq2, hbq2, pcq2, mq2, rq2⟩ := hck2.1 e2
        have hck3 := chkKey 12396 12397 12406 12407 12408 24 24 ⟨3, by decide⟩ q2 rfl rfl rfl rfl rfl (by decide) (by decide) k3a k3b k3c pcq2 mq2 ((rq2 .x10 (by decide)).trans ((rq1 .x10 (by decide)).trans (rq0 .x10 (by decide)))) ((rq2 .x29 (by decide)).trans ((rq1 .x29 (by decide)).trans ((rq0 .x29 (by decide)).trans h1_29)))
        by_cases e3 : kE 3 ≠ kQ 3
        · obtain ⟨b, bs, cb, hbs, pcb, mb, rb⟩ := hck3.2 e3
          exact retMiss b _ ((((k1.trans cq0).trans cq1).trans cq2).trans cb) (by omega) pcb mb ((rb .x29 (by decide)).trans ((rq2 .x29 (by decide)).trans ((rq1 .x29 (by decide)).trans ((rq0 .x29 (by decide)).trans h1_29)))) ((rb .x30 (by decide)).trans ((rq2 .x30 (by decide)).trans ((rq1 .x30 (by decide)).trans ((rq0 .x30 (by decide)).trans h1_30)))) (hkeyNe ⟨3, by decide⟩ e3)
        · push Not at e3; obtain ⟨q3, bq3, cq3, hbq3, pcq3, mq3, rq3⟩ := hck3.1 e3
          have hck4 := chkKey 12408 12409 12418 12419 12420 32 32 ⟨4, by decide⟩ q3 rfl rfl rfl rfl rfl (by decide) (by decide) k4a k4b k4c pcq3 mq3 ((rq3 .x10 (by decide)).trans ((rq2 .x10 (by decide)).trans ((rq1 .x10 (by decide)).trans (rq0 .x10 (by decide))))) ((rq3 .x29 (by decide)).trans ((rq2 .x29 (by decide)).trans ((rq1 .x29 (by decide)).trans ((rq0 .x29 (by decide)).trans h1_29))))
          by_cases e4 : kE 4 ≠ kQ 4
          · obtain ⟨b, bs, cb, hbs, pcb, mb, rb⟩ := hck4.2 e4
            exact retMiss b _ (((((k1.trans cq0).trans cq1).trans cq2).trans cq3).trans cb) (by omega) pcb mb ((rb .x29 (by decide)).trans ((rq3 .x29 (by decide)).trans ((rq2 .x29 (by decide)).trans ((rq1 .x29 (by decide)).trans ((rq0 .x29 (by decide)).trans h1_29))))) ((rb .x30 (by decide)).trans ((rq3 .x30 (by decide)).trans ((rq2 .x30 (by decide)).trans ((rq1 .x30 (by decide)).trans ((rq0 .x30 (by decide)).trans h1_30))))) (hkeyNe ⟨4, by decide⟩ e4)
          · push Not at e4; obtain ⟨q4, bq4, cq4, hbq4, pcq4, mq4, rq4⟩ := hck4.1 e4
            have hkEq : keyNat e = keyNat qSeed :=
              key5ToNat_eq_of_words e0 e1 e2 e3 e4
            have hq4_reg : ∀ r, r ∉ [.x11, .x12, .x31] → q4.getReg r = s1.getReg r := fun r hr =>
              (rq4 r hr).trans ((rq3 r hr).trans ((rq2 r hr).trans ((rq1 r hr).trans (rq0 r hr))))
            obtain ⟨x0, cx0, pcx0, mx0, rx0_14, rx0⟩ := ex_addi (regions := regs4) (by decide) .x14 .x0 (by decide) 0 (codeSlice_head xinit) q4 pcq4
            have xorStep : ∀ (off off1 off10 off11 off12 boff : Nat) (imm : BitVec 12) (u : Fin 6) (accW : Word) (sA : State),
                off1 = off + 1 → off10 = off + 10 → off11 = off + 11 → off12 = off + 12 →
                boff = 8 * (5 + u.val) → imm = BitVec.ofNat 12 (8 * (5 + u.val)) → off + 12 < 2 ^ 40 →
                CodeSlice (w4Image w4 esc) off [.LD .x11 .x10 imm] →
                CodeSlice (w4Image w4 esc) off1 (w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + boff)) →
                CodeSlice (w4Image w4 esc) off10 [.XOR .x11 .x11 .x12] →
                CodeSlice (w4Image w4 esc) off11 [.OR .x14 .x14 .x11] →
                sA.pc = pcAt off → sA.mem = s0.mem → sA.getReg .x10 = s1.getReg .x10 → sA.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) → sA.getReg .x14 = accW →
                ∃ sB, Cps (w4Image w4 esc) regs4 sA sB 12 12 ∧ sB.pc = pcAt off12 ∧ sB.mem = s0.mem ∧
                  sB.getReg .x14 = accW ||| (e u ^^^ qSeed u) ∧
                  (∀ r, r ∉ [.x11, .x12, .x14, .x31] → sB.getReg r = sA.getReg r) := by
              intro off off1 off10 off11 off12 boff imm u accW sA ho1 ho10 ho11 ho12 hboff himm hob l0 l1 l2 l3 hpcA hmA h10A h29A h14A
              subst ho1; subst ho10; subst ho11; subst ho12; subst hboff; subst himm
              obtain ⟨b1, kb1, pcb1, mb1, rb1_11, rb1⟩ := ex_w4_ld_tbl_word (by omega) .x11 .x10 (by decide) idx.isLt (by omega) (codeSlice_head l0) sA hpcA (h10A.trans r1_10) (core0.realizes.of_mem_eq hmA) hacc
              obtain ⟨b2, kb2, pcb2, mb2, rb2_12, rb2⟩ := ex_w4_ld_const_slice (regions := regs4) (start := off + 1) (by omega) .x12 (by decide) .w4QueryBuf (5 + u.val) (by change 5 + u.val < 16; omega) (hvQ (5 + u.val) (by omega)) (by simpa [W4WordKind.toRegion] using l1) b1 pcb1 ((rb1 .x29 (by decide)).trans h29A) (core0.realizes.of_mem_eq (mb1.trans hmA)) hacc
              obtain ⟨b3, kb3, pcb3, mb3, rb3_11, rb3⟩ := ex_xor (regions := regs4) (by omega) .x11 .x11 .x12 (by decide) (codeSlice_head l2) b2 (by simpa only [Nat.add_assoc, Nat.reduceAdd] using pcb2)
              obtain ⟨b4, kb4, pcb4, mb4, rb4_14, rb4⟩ := ExecutionBabai.ex_or (regions := regs4) (by omega) .x14 .x14 .x11 (by decide) (codeSlice_head l3) b3 (by simpa only [Nat.add_assoc, Nat.reduceAdd] using pcb3)
              refine ⟨b4, ((kb1.trans kb2).trans kb3).trans kb4, by simpa only [Nat.add_assoc, Nat.reduceAdd] using pcb4, mb4.trans (mb3.trans (mb2.trans (mb1.trans hmA))), ?_,
                fun r hr => (rb4 r (fun h => hr (by subst h; decide))).trans ((rb3 r (fun h => hr (by subst h; decide))).trans ((rb2 r (fun h => hr (by subst h; decide)) (fun h => hr (by subst h; decide))).trans (rb1 r (fun h => hr (by subst h; decide)))))⟩
              rw [rb4_14, rb3 .x14 (by decide), rb2 .x14 (by decide) (by decide), rb1 .x14 (by decide), h14A,
                rb3_11, rb2 .x11 (by decide) (by decide), rb1_11, rb2_12,
                show 16 * idx.val + (5 + u.val) = 16 * idx.val + 5 + u.val by omega, hTE.2 u, hQSeed u]
            have hx0_10 := (rx0 .x10 (by decide)).trans (hq4_reg .x10 (by decide))
            have hx0_29 := (rx0 .x29 (by decide)).trans ((hq4_reg .x29 (by decide)).trans h1_29)
            obtain ⟨x1, cx1, pcx1, mx1, rx1_14, rx1⟩ := xorStep 12421 12422 12431 12432 12433 40 40 ⟨0, by decide⟩ 0#64 x0 rfl rfl rfl rfl rfl (by decide) (by decide) s0a s0b s0c s0d pcx0 (mx0.trans mq4) hx0_10 hx0_29 (by rw [rx0_14, MachineState.getReg_x0]; decide)
            obtain ⟨x2, cx2, pcx2, mx2, rx2_14, rx2⟩ := xorStep 12433 12434 12443 12444 12445 48 48 ⟨1, by decide⟩ _ x1 rfl rfl rfl rfl rfl (by decide) (by decide) s1a s1b s1c s1d pcx1 mx1 ((rx1 .x10 (by decide)).trans hx0_10) ((rx1 .x29 (by decide)).trans hx0_29) rx1_14
            obtain ⟨x3, cx3, pcx3, mx3, rx3_14, rx3⟩ := xorStep 12445 12446 12455 12456 12457 56 56 ⟨2, by decide⟩ _ x2 rfl rfl rfl rfl rfl (by decide) (by decide) s2a s2b s2c s2d pcx2 mx2 ((rx2 .x10 (by decide)).trans ((rx1 .x10 (by decide)).trans hx0_10)) ((rx2 .x29 (by decide)).trans ((rx1 .x29 (by decide)).trans hx0_29)) rx2_14
            obtain ⟨x4, cx4, pcx4, mx4, rx4_14, rx4⟩ := xorStep 12457 12458 12467 12468 12469 64 64 ⟨3, by decide⟩ _ x3 rfl rfl rfl rfl rfl (by decide) (by decide) s3a s3b s3c s3d pcx3 mx3 ((rx3 .x10 (by decide)).trans ((rx2 .x10 (by decide)).trans ((rx1 .x10 (by decide)).trans hx0_10))) ((rx3 .x29 (by decide)).trans ((rx2 .x29 (by decide)).trans ((rx1 .x29 (by decide)).trans hx0_29))) rx3_14
            obtain ⟨x5, cx5, pcx5, mx5, rx5_14, rx5⟩ := xorStep 12469 12470 12479 12480 12481 72 72 ⟨4, by decide⟩ _ x4 rfl rfl rfl rfl rfl (by decide) (by decide) s4a s4b s4c s4d pcx4 mx4 ((rx4 .x10 (by decide)).trans ((rx3 .x10 (by decide)).trans ((rx2 .x10 (by decide)).trans ((rx1 .x10 (by decide)).trans hx0_10)))) ((rx4 .x29 (by decide)).trans ((rx3 .x29 (by decide)).trans ((rx2 .x29 (by decide)).trans ((rx1 .x29 (by decide)).trans hx0_29)))) rx4_14
            obtain ⟨x6, cx6, pcx6, mx6, rx6_14, rx6⟩ := xorStep 12481 12482 12491 12492 12493 80 80 ⟨5, by decide⟩ _ x5 rfl rfl rfl rfl rfl (by decide) (by decide) s5a s5b s5c s5d pcx5 mx5 ((rx5 .x10 (by decide)).trans ((rx4 .x10 (by decide)).trans ((rx3 .x10 (by decide)).trans ((rx2 .x10 (by decide)).trans ((rx1 .x10 (by decide)).trans hx0_10))))) ((rx5 .x29 (by decide)).trans ((rx4 .x29 (by decide)).trans ((rx3 .x29 (by decide)).trans ((rx2 .x29 (by decide)).trans ((rx1 .x29 (by decide)).trans hx0_29))))) rx5_14
            have hx6_reg : ∀ r, r ∉ [.x11, .x12, .x14, .x31] → x6.getReg r = s1.getReg r := fun r hr =>
              (rx6 r hr).trans ((rx5 r hr).trans ((rx4 r hr).trans ((rx3 r hr).trans ((rx2 r hr).trans ((rx1 r hr).trans ((rx0 r (fun h => hr (by subst h; decide))).trans (hq4_reg r (fun h => hr ((by decide : ∀ x ∈ ([.x11, .x12, .x31] : List Reg), x ∈ [.x11, .x12, .x14, .x31]) r h)))))))))
            obtain ⟨x7, bs7, cx7, hbs7, pcx7, mx7, rx7⟩ := ex_bne_jal (regions := regs4) (by decide)
              (by unfold IDX_W4_QUERY_LOOP; omega) .x14 .x0 (codeSlice_head hbne14) (codeSlice_head (codeSlice_tail hbne14)) x6 pcx6
            have hcToX7 := (((((((((((k1.trans cq0).trans cq1).trans cq2).trans cq3).trans cq4).trans cx0).trans cx1).trans cx2).trans cx3).trans cx4).trans cx5).trans cx6 |>.trans cx7
            by_cases hzeq : e = qSeed
            · rw [ite_eq_right (not_not.mpr (by rw [rx6_14, MachineState.getReg_x0]; exact (seed_or_xor_eq_zero_iff e qSeed).mpr hzeq))] at pcx7
              exact retMiss x7 _ hcToX7 (by omega) pcx7 (mx7.trans mx6)
                ((rx7 .x29).trans ((hx6_reg .x29 (by decide)).trans h1_29)) ((rx7 .x30).trans ((hx6_reg .x30 (by decide)).trans h1_30))
                (fun ⟨_, hne⟩ => hne hzeq)
            · -- HIT!! `e ≠ qSeed ∧ keyNat e = keyNat qSeed`!
              rw [ite_eq_left (by rw [rx6_14, MachineState.getReg_x0]; intro h; exact hzeq ((seed_or_xor_eq_zero_iff e qSeed).mp h))] at pcx7
              have h7_29 := (rx7 .x29).trans ((hx6_reg .x29 (by decide)).trans h1_29)
              have h7_30 := (rx7 .x30).trans ((hx6_reg .x30 (by decide)).trans h1_30)
              have h7_10 := (rx7 .x10).trans ((hx6_reg .x10 (by decide)).trans r1_10)
              obtain ⟨h1, ch1, pch1, mh1, rh1_15, rh1⟩ := ex_addi (regions := regs4) (by decide) .x15 .x0 (by decide) 1 (codeSlice_head hf1) x7 pcx7
              obtain ⟨h2, ch2, pch2, hrh2, cfh2, rh2⟩ := ex_w4_sd_const_slice (regions := regs4) (start := 12496) (by decide)
                .x15 (by decide) .w4Persist 6 (by change 6 < 32; decide) (hvP 6 (by decide)) (by simpa [W4WordKind.toRegion] using hf2)
                h1 pch1 ((rh1 .x29 (by decide)).trans h7_29) (core0.realizes.of_mem_eq (mh1.trans (mx7.trans mx6))) hacc
              rw [show h1.getReg .x15 = 1#64 by rw [rh1_15, MachineState.getReg_x0]; decide] at hrh2
              have copyPair : ∀ (off off1 off10 off19 off28 bQ bP1 bP2 : Nat) (imm : BitVec 12) (u : Fin 6) (sA : State) (w4WA : W4Word → Word),
                  off1 = off + 1 → off10 = off + 10 → off19 = off + 19 → off28 = off + 28 →
                  bQ = 8 * (5 + u.val) → bP1 = 8 * (16 + u.val) → bP2 = 8 * (22 + u.val) →
                  imm = BitVec.ofNat 12 (8 * (5 + u.val)) → off + 28 < 2 ^ 40 →
                  CodeSlice (w4Image w4 esc) off [.LD .x11 .x10 imm] →
                  CodeSlice (w4Image w4 esc) off1 (w4SdConst .x11 (W4Region.w4Persist.base w4 + bP1)) →
                  CodeSlice (w4Image w4 esc) off10 (w4LdConst .x12 (W4Region.w4QueryBuf.base w4 + bQ)) →
                  CodeSlice (w4Image w4 esc) off19 (w4SdConst .x12 (W4Region.w4Persist.base w4 + bP2)) →
                  sA.pc = pcAt off → sA.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) →
                  sA.getReg .x10 = BitVec.ofNat 64 (bkzHeap p k a b + W4Region.w4Table.base w4 + 128 * idx.val) →
                  W4Realizes w4 sA (bkzHeap p k a b) live w3Live w4Live cells w3Cells w4Cells words w3Words w4WA →
                  w4WA ⟨.w4Table, 16 * idx.val + 5 + u.val⟩ = e u → w4WA ⟨.w4QueryBuf, 5 + u.val⟩ = qSeed u →
                  ∃ (sB : State) (w4WB : W4Word → Word), Cps (w4Image w4 esc) regs4 sA sB 28 28 ∧ sB.pc = pcAt off28 ∧
                    W4Realizes w4 sB (bkzHeap p k a b) live w3Live w4Live cells w3Cells w4Cells words w3Words w4WB ∧
                    w4WB ⟨.w4Persist, 16 + u.val⟩ = e u ∧ w4WB ⟨.w4Persist, 22 + u.val⟩ = qSeed u ∧
                    (∀ x, x ≠ ⟨.w4Persist, 16 + u.val⟩ → x ≠ ⟨.w4Persist, 22 + u.val⟩ → w4WB x = w4WA x) ∧
                    ControlFrame sA sB (bkzHeap p k a b) ∧ (∀ r, r ∉ [.x11, .x12, .x31] → sB.getReg r = sA.getReg r) := by
                intro off off1 off10 off19 off28 bQ bP1 bP2 imm u sA w4WA ho1 ho10 ho19 ho28 hbQ hbP1 hbP2 himm hob l0 l1 l2 l3 hpcA h29A h10A hrA he' hq'
                subst ho1; subst ho10; subst ho19; subst ho28; subst hbQ; subst hbP1; subst hbP2; subst himm
                obtain ⟨b1, kb1, pcb1, mb1, rb1_11, rb1⟩ := ex_w4_ld_tbl_word (by omega) .x11 .x10 (by decide) idx.isLt (by omega) (codeSlice_head l0) sA hpcA h10A hrA hacc
                obtain ⟨b2, kb2, pcb2, hrb2, cfb2, rb2⟩ := ex_w4_sd_const_slice (regions := regs4) (start := off + 1) (by omega) .x11 (by decide) .w4Persist (16 + u.val) (by change 16 + u.val < 32; omega) (hvP (16 + u.val) (by omega)) (by simpa [W4WordKind.toRegion] using l1) b1 pcb1 ((rb1 .x29 (by decide)).trans h29A) (hrA.of_mem_eq mb1) hacc
                rw [rb1_11, show 16 * idx.val + (5 + u.val) = 16 * idx.val + 5 + u.val by omega, he'] at hrb2
                obtain ⟨b3, kb3, pcb3, mb3, rb3_12, rb3⟩ := ex_w4_ld_const_slice (regions := regs4) (start := off + 10) (by omega) .x12 (by decide) .w4QueryBuf (5 + u.val) (by change 5 + u.val < 16; omega) (hvQ (5 + u.val) (by omega)) (by simpa [W4WordKind.toRegion] using l2) b2 (by simpa only [Nat.add_assoc, Nat.reduceAdd] using pcb2) ((rb2 .x29 (by decide)).trans ((rb1 .x29 (by decide)).trans h29A)) hrb2 hacc
                obtain ⟨b4, kb4, pcb4, hrb4, cfb4, rb4⟩ := ex_w4_sd_const_slice (regions := regs4) (start := off + 19) (by omega) .x12 (by decide) .w4Persist (22 + u.val) (by change 22 + u.val < 32; omega) (hvP (22 + u.val) (by omega)) (by simpa [W4WordKind.toRegion] using l3) b3 (by simpa only [Nat.add_assoc, Nat.reduceAdd] using pcb3) ((rb3 .x29 (by decide) (by decide)).trans ((rb2 .x29 (by decide)).trans ((rb1 .x29 (by decide)).trans h29A))) (hrb2.of_mem_eq mb3) hacc
                rw [rb3_12, ite_eq_right (by intro h; cases h), hq'] at hrb4
                refine ⟨b4, _, ((kb1.trans kb2).trans kb3).trans kb4, by simpa only [Nat.add_assoc, Nat.reduceAdd] using pcb4, hrb4,
                  by rw [ite_eq_right (by intro h; injection h with _ h'; omega), ite_eq_left rfl],
                  by rw [ite_eq_left rfl],
                  fun x h16 h22 => by rw [ite_eq_right h22, ite_eq_right h16],
                  fun slot hsl => (cfb4 slot hsl).trans ((congrFun mb3 _).trans ((cfb2 slot hsl).trans (congrFun mb1 _))),
                  fun r hr => (rb4 r (fun h => hr (by subst h; decide))).trans ((rb3 r (fun h => hr (by subst h; decide)) (fun h => hr (by subst h; decide))).trans ((rb2 r (fun h => hr (by subst h; decide))).trans (rb1 r (fun h => hr (by subst h; decide)))))⟩
              have hh2_29 := (rh2 .x29 (by decide)).trans ((rh1 .x29 (by decide)).trans h7_29)
              have hh2_30 := (rh2 .x30 (by decide)).trans ((rh1 .x30 (by decide)).trans h7_30)
              have hh2_10 := (rh2 .x10 (by decide)).trans ((rh1 .x10 (by decide)).trans h7_10)
              obtain ⟨cp0, wcp0, kcp0, pcp0, hrcp0, h0e, h0q, h0f, cfcp0, rcp0⟩ := copyPair 12505 12506 12515 12524 12533 40 128 176 40 ⟨0, by decide⟩ h2 _ rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) w0a w0b w0c w0d pch2 hh2_29 hh2_10 hrh2 (by rw [ite_eq_right (by intro h; cases h)]; exact hTE.2 ⟨0, by decide⟩) (by rw [ite_eq_right (by intro h; cases h)]; exact hQSeed ⟨0, by decide⟩)
              obtain ⟨cp1, wcp1, kcp1, pcp1, hrcp1, h1e, h1q, h1f, cfcp1, rcp1⟩ := copyPair 12533 12534 12543 12552 12561 48 136 184 48 ⟨1, by decide⟩ cp0 wcp0 rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) w1a w1b w1c w1d pcp0 ((rcp0 .x29 (by decide)).trans hh2_29) ((rcp0 .x10 (by decide)).trans hh2_10) hrcp0 (by rw [h0f _ (by intro h; cases h) (by intro h; cases h), ite_eq_right (by intro h; cases h)]; exact hTE.2 ⟨1, by decide⟩) (by rw [h0f _ (by intro h; cases h) (by intro h; cases h), ite_eq_right (by intro h; cases h)]; exact hQSeed ⟨1, by decide⟩)
              obtain ⟨cp2, wcp2, kcp2, pcp2, hrcp2, h2e, h2q, h2f, cfcp2, rcp2⟩ := copyPair 12561 12562 12571 12580 12589 56 144 192 56 ⟨2, by decide⟩ cp1 wcp1 rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) w2a w2b w2c w2d pcp1 ((rcp1 .x29 (by decide)).trans ((rcp0 .x29 (by decide)).trans hh2_29)) ((rcp1 .x10 (by decide)).trans ((rcp0 .x10 (by decide)).trans hh2_10)) hrcp1 (by rw [h1f _ (by intro h; cases h) (by intro h; cases h), h0f _ (by intro h; cases h) (by intro h; cases h), ite_eq_right (by intro h; cases h)]; exact hTE.2 ⟨2, by decide⟩) (by rw [h1f _ (by intro h; cases h) (by intro h; cases h), h0f _ (by intro h; cases h) (by intro h; cases h), ite_eq_right (by intro h; cases h)]; exact hQSeed ⟨2, by decide⟩)
              obtain ⟨cp3, wcp3, kcp3, pcp3, hrcp3, h3e, h3q, h3f, cfcp3, rcp3⟩ := copyPair 12589 12590 12599 12608 12617 64 152 200 64 ⟨3, by decide⟩ cp2 wcp2 rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) w3a w3b w3c w3d pcp2 ((rcp2 .x29 (by decide)).trans ((rcp1 .x29 (by decide)).trans ((rcp0 .x29 (by decide)).trans hh2_29))) ((rcp2 .x10 (by decide)).trans ((rcp1 .x10 (by decide)).trans ((rcp0 .x10 (by decide)).trans hh2_10))) hrcp2 (by rw [h2f _ (by intro h; cases h) (by intro h; cases h), h1f _ (by intro h; cases h) (by intro h; cases h), h0f _ (by intro h; cases h) (by intro h; cases h), ite_eq_right (by intro h; cases h)]; exact hTE.2 ⟨3, by decide⟩) (by rw [h2f _ (by intro h; cases h) (by intro h; cases h), h1f _ (by intro h; cases h) (by intro h; cases h), h0f _ (by intro h; cases h) (by intro h; cases h), ite_eq_right (by intro h; cases h)]; exact hQSeed ⟨3, by decide⟩)
              obtain ⟨cp4, wcp4, kcp4, pcp4, hrcp4, h4e, h4q, h4f, cfcp4, rcp4⟩ := copyPair 12617 12618 12627 12636 12645 72 160 208 72 ⟨4, by decide⟩ cp3 wcp3 rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) w4a w4b w4c w4d pcp3 ((rcp3 .x29 (by decide)).trans ((rcp2 .x29 (by decide)).trans ((rcp1 .x29 (by decide)).trans ((rcp0 .x29 (by decide)).trans hh2_29)))) ((rcp3 .x10 (by decide)).trans ((rcp2 .x10 (by decide)).trans ((rcp1 .x10 (by decide)).trans ((rcp0 .x10 (by decide)).trans hh2_10)))) hrcp3 (by rw [h3f _ (by intro h; cases h) (by intro h; cases h), h2f _ (by intro h; cases h) (by intro h; cases h), h1f _ (by intro h; cases h) (by intro h; cases h), h0f _ (by intro h; cases h) (by intro h; cases h), ite_eq_right (by intro h; cases h)]; exact hTE.2 ⟨4, by decide⟩) (by rw [h3f _ (by intro h; cases h) (by intro h; cases h), h2f _ (by intro h; cases h) (by intro h; cases h), h1f _ (by intro h; cases h) (by intro h; cases h), h0f _ (by intro h; cases h) (by intro h; cases h), ite_eq_right (by intro h; cases h)]; exact hQSeed ⟨4, by decide⟩)
              obtain ⟨cp5, wcp5, kcp5, pcp5, hrcp5, h5e, h5q, h5f, cfcp5, rcp5⟩ := copyPair 12645 12646 12655 12664 12673 80 168 216 80 ⟨5, by decide⟩ cp4 wcp4 rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) w5a w5b w5c w5d pcp4 ((rcp4 .x29 (by decide)).trans ((rcp3 .x29 (by decide)).trans ((rcp2 .x29 (by decide)).trans ((rcp1 .x29 (by decide)).trans ((rcp0 .x29 (by decide)).trans hh2_29))))) ((rcp4 .x10 (by decide)).trans ((rcp3 .x10 (by decide)).trans ((rcp2 .x10 (by decide)).trans ((rcp1 .x10 (by decide)).trans ((rcp0 .x10 (by decide)).trans hh2_10))))) hrcp4 (by rw [h4f _ (by intro h; cases h) (by intro h; cases h), h3f _ (by intro h; cases h) (by intro h; cases h), h2f _ (by intro h; cases h) (by intro h; cases h), h1f _ (by intro h; cases h) (by intro h; cases h), h0f _ (by intro h; cases h) (by intro h; cases h), ite_eq_right (by intro h; cases h)]; exact hTE.2 ⟨5, by decide⟩) (by rw [h4f _ (by intro h; cases h) (by intro h; cases h), h3f _ (by intro h; cases h) (by intro h; cases h), h2f _ (by intro h; cases h) (by intro h; cases h), h1f _ (by intro h; cases h) (by intro h; cases h), h0f _ (by intro h; cases h) (by intro h; cases h), ite_eq_right (by intro h; cases h)]; exact hQSeed ⟨5, by decide⟩)
              obtain ⟨sEnd, cEnd, pcEnd, mEnd, rEnd⟩ := ex_jal_x0 (regions := regs4) (idx := 12673) (tgt := IDX_W4_QUERY_LOOP) (by decide) (by unfold IDX_W4_QUERY_LOOP; omega) (codeSlice_head hjEnd) cp5 pcp5
              have hcfEnd : ControlFrame s0 sEnd (bkzHeap p k a b) := fun slot hsl =>
                (congrFun mEnd _).trans ((cfcp5 slot hsl).trans ((cfcp4 slot hsl).trans ((cfcp3 slot hsl).trans ((cfcp2 slot hsl).trans ((cfcp1 slot hsl).trans ((cfcp0 slot hsl).trans ((cfh2 slot hsl).trans (congrFun (mh1.trans (mx7.trans mx6)) _))))))))
              have hEnd29 := (rEnd .x29).trans ((rcp5 .x29 (by decide)).trans ((rcp4 .x29 (by decide)).trans ((rcp3 .x29 (by decide)).trans ((rcp2 .x29 (by decide)).trans ((rcp1 .x29 (by decide)).trans ((rcp0 .x29 (by decide)).trans hh2_29))))))
              have hEnd30 := (rEnd .x30).trans ((rcp5 .x30 (by decide)).trans ((rcp4 .x30 (by decide)).trans ((rcp3 .x30 (by decide)).trans ((rcp2 .x30 (by decide)).trans ((rcp1 .x30 (by decide)).trans ((rcp0 .x30 (by decide)).trans hh2_30))))))
              refine ⟨sEnd, _, wcp5, (((((((((hcToX7.trans ch1).trans ch2).trans kcp0).trans kcp1).trans kcp2).trans kcp3).trans kcp4).trans kcp5).trans cEnd),
                by omega, pcEnd, core0.of_w4_step hEnd29 hEnd30 hcfEnd (hrcp5.of_mem_eq mEnd), ?_, ?_⟩
              · intro w hw6 hwu
                rw [h5f w (hwu 5 (by decide)) (hwu 11 (by decide)),
                    h4f w (hwu 4 (by decide)) (hwu 10 (by decide)),
                    h3f w (hwu 3 (by decide)) (hwu 9 (by decide)),
                    h2f w (hwu 2 (by decide)) (hwu 8 (by decide)),
                    h1f w (hwu 1 (by decide)) (hwu 7 (by decide)),
                    h0f w (hwu 0 (by decide)) (hwu 6 (by decide)),
                    ite_eq_right hw6]
              · refine ⟨fun _ => ?_, fun h => absurd ⟨hkEq, hzeq⟩ h⟩
                refine ⟨by rw [h5f _ (by decide) (by decide), h4f _ (by decide) (by decide), h3f _ (by decide) (by decide), h2f _ (by decide) (by decide), h1f _ (by decide) (by decide), h0f _ (by decide) (by decide), ite_eq_left rfl], fun u => ?_, fun u => ?_⟩
                · fin_cases u
                  · rw [h5f _ (by decide) (by decide), h4f _ (by decide) (by decide), h3f _ (by decide) (by decide), h2f _ (by decide) (by decide), h1f _ (by decide) (by decide)]; exact h0e
                  · rw [h5f _ (by decide) (by decide), h4f _ (by decide) (by decide), h3f _ (by decide) (by decide), h2f _ (by decide) (by decide)]; exact h1e
                  · rw [h5f _ (by decide) (by decide), h4f _ (by decide) (by decide), h3f _ (by decide) (by decide)]; exact h2e
                  · rw [h5f _ (by decide) (by decide), h4f _ (by decide) (by decide)]; exact h3e
                  · rw [h5f _ (by decide) (by decide)]; exact h4e
                  · exact h5e
                · fin_cases u
                  · rw [h5f _ (by decide) (by decide), h4f _ (by decide) (by decide), h3f _ (by decide) (by decide), h2f _ (by decide) (by decide), h1f _ (by decide) (by decide)]; exact h0q
                  · rw [h5f _ (by decide) (by decide), h4f _ (by decide) (by decide), h3f _ (by decide) (by decide), h2f _ (by decide) (by decide)]; exact h1q
                  · rw [h5f _ (by decide) (by decide), h4f _ (by decide) (by decide), h3f _ (by decide) (by decide)]; exact h2q
                  · rw [h5f _ (by decide) (by decide), h4f _ (by decide) (by decide)]; exact h3q
                  · rw [h5f _ (by decide) (by decide)]; exact h4q
                  · exact h5q

/-! ## Section 3: Randomized Query Loop (`blkW4_query_at`) -/

/-- Exact `RandCps` execution of `QUERY_LOOP` (`rem` remaining queries). -/
private theorem query_loop_at {maxDim S a b p k mStar : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (bp : W4BabaiParams w4 esc)
    (hkp : k ≤ p) (hp : p ≤ maxDim) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    (hmLog1 : 1 ≤ w4.mLog2)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    {pAlloc eAlloc : Fin mStar → Nat} {muInt : Fin mStar → Fin mStar → Int}
    (sorted : Fin (2 ^ w4.mLog2) → Fin 6 → Word) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    ∀ (rem : Nat) (hitIn : Option ((Fin 6 → Word) × (Fin 6 → Word))) (s0 : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word),
      s0.pc = pcAt IDX_W4_QUERY_LOOP →
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s0
        live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words →
      W4PrepState w4 esc bMat mStar hm1 hmk w4Live w4Cells w4Words pAlloc eAlloc muInt →
      qcnt256Val (w4Words ⟨.w4Persist, 7⟩) (w4Words ⟨.w4Persist, 8⟩)
                 (w4Words ⟨.w4Persist, 9⟩) (w4Words ⟨.w4Persist, 10⟩) = rem →
      TableMatches w4 pAlloc eAlloc muInt w4Words (2 ^ w4.mLog2)
        (fun t => if ht : t < 2 ^ w4.mLog2 then sorted ⟨t, ht⟩ else fun _ => 0#64) →
      W4HitInv w4Words hitIn →
      ∃ (run : List (Fin 6 → Word) → State × Nat × Nat),
        RandCps (w4Image w4 esc) regs4 s0 (run <$> (drawSeed6 w4.eBits).replicate rem)
          (rem * w4QueryIterCap w4 maxDim + 50) (rem * w4QueryIterCap w4 maxDim + 50) ∧
        ∀ qs ∈ support ((drawSeed6 w4.eBits).replicate rem),
          let t := (run qs).1
          let hitOut := combineHit hitIn (detectQueryCollision w4.mLog2 (babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt) sorted qs)
          ∃ w4Live' w4Cells' w4Words',
            t.pc = pcAt IDX_W4_RECONSTRUCT ∧
            W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
              live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
            W4PrepState w4 esc bMat mStar hm1 hmk w4Live' w4Cells' w4Words' pAlloc eAlloc muInt ∧
            W4HitInv w4Words' hitOut := by
  intro regs4 rem
  have hacc := hs.w4Access hkp hp; have hw3 := hs.w3_on; have hm57 := w4_mLog2_lt_57 hs
  have hM1_64 : 2 ^ (w4.mLog2 - 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hvQb80 : W4Region.w4QueryBuf.base w4 + 80 < 2 ^ 44 := by
    simpa [W4WordKind.toRegion] using hs.w4Word_offset_lt_44 .w4QueryBuf (by decide) 10 (by change 10 < 16; decide)
  have hvP6 : W4WordKind.w4Persist.toRegion.base w4 + 8 * 6 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4Persist (by decide) 6 (by change 6 < 32; decide)
  have hSlices :
      CodeSlice (w4Image w4 esc) 12228 [.JAL .x1 (jalOff 12228 IDX_W4_DRAW_SEED_SUB)] ∧
      CodeSlice (w4Image w4 esc) 12229 (w4LdConst .x5 (W4Region.w4Persist.base w4 + 48)) ∧
      CodeSlice (w4Image w4 esc) 12238 [.BEQ .x5 .x0 8, .JAL .x0 (jalOff 12239 IDX_W4_QUERY_LOOP)] ∧
      CodeSlice (w4Image w4 esc) 12240 [.ADDI .x20 .x0 0] ∧
      CodeSlice (w4Image w4 esc) 12241 [.JAL .x1 (jalOff 12241 IDX_W4_BABAI_SUB)] ∧
      CodeSlice (w4Image w4 esc) 12242 [.ADDI .x5 .x0 0] ∧
      CodeSlice (w4Image w4 esc) 12243 (loadConst11 .x6 (2 ^ (w4.mLog2 - 1))) := by
    have hqs := (w4Segs_QUERY_INIT w4 esc hw3).seg_QDEC_STORE; unfold segW4_QDEC_STORE at hqs
    obtain ⟨_, h⟩ := codeSlice_w4Seq_cons hqs; obtain ⟨_, h⟩ := codeSlice_w4Seq_cons h
    obtain ⟨_, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨_, h⟩ := codeSlice_w4Seq_cons h
    obtain ⟨q4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨q5, h⟩ := codeSlice_w4Seq_cons h
    obtain ⟨q6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨q7, h⟩ := codeSlice_w4Seq_cons h
    obtain ⟨q8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨q9, h⟩ := codeSlice_w4Seq_cons h
    obtain ⟨q10, _⟩ := codeSlice_w4Seq_cons h
    simp only [IDX_W4_QDEC_STORE, List.length_cons, List.length_nil, len_w4SdConst, len_w4LdConst, len_loadConst11, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at q4 q5 q6 q7 q8 q9 q10
    exact ⟨q4, q5, q6, q7, q8, q9, q10⟩
  obtain ⟨q4, q5, q6, q7, q8, q9, q10⟩ := hSlices
  induction rem with
  | zero =>
    intro hitIn s0 live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hpc0 core0 prep0 hQcnt hTbl hHit
    obtain ⟨t, st, c, hst, pc, coreT⟩ := (qcnt_step_at hs hkp hp 0 core0 hpc0 hQcnt).1 rfl
    have hrc := randCps_replicate_zero (drawSeed6 w4.eBits) c
    refine ⟨_, randCps_weaken hrc (by omega) (by omega), fun qs hqs' => ?_⟩
    have hnil : qs = [] := by
      have hlen := (mem_support_replicate _ _ hqs').1; exact List.eq_nil_of_length_eq_zero hlen
    subst hnil
    refine ⟨w4Live, w4Cells, w4Words, pc, coreT, prep0, ?_⟩
    cases hitIn <;> simpa [combineHit, detectQueryCollision] using hHit
  | succ rem' ih =>
    intro hitIn s0 live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words hpc0 core0 prep0 hQcnt hTbl hHit
    obtain ⟨s1, st1, w4W1, k1, hst1, pc1, core1, hQcnt1, hOth1⟩ := (qcnt_step_at hs hkp hp (rem' + 1) core0 hpc0 hQcnt).2 (Nat.succ_pos _)
    have hprep1 := w4PrepState_of_words_eq prep0 (hOth1 _ (by decide) (by decide) (by decide) (by decide))
      (hOth1 _ (by decide) (by decide) (by decide) (by decide))
      (fun u => hOth1 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h))
      (fun u => hOth1 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h))
    have hTbl1 : TableMatches w4 pAlloc eAlloc muInt w4W1 (2 ^ w4.mLog2) (fun t => if ht : t < 2 ^ w4.mLog2 then sorted ⟨t, ht⟩ else fun _ => 0#64) :=
      fun j hj => ⟨fun u => (hOth1 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans ((hTbl j hj).1 u),
                   fun u => (hOth1 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans ((hTbl j hj).2 u)⟩
    obtain ⟨s2, k2, pc2, m2, r2_1, r2⟩ := ex_jal_x1 (regions := regs4) (caller := 12228) (tgt := IDX_W4_DRAW_SEED_SUB) (by decide)
      (by unfold IDX_W4_DRAW_SEED_SUB; omega) (codeSlice_head q4) s1 (by simpa only [IDX_W4_QDEC_STORE, Nat.reduceAdd] using pc1)
    have h2_29 := (r2 .x29 (by decide)).trans core1.w3.reg29
    have h2_30 := (r2 .x30 (by decide)).trans core1.w3.reg30
    obtain ⟨nextDraw, hDrawRC, hDrawSpec⟩ := sub_draw_seed_at (esc := esc) (regions := regs4) (retIdx := 12229)
      hw3 (by decide) hvQb80 s2 pc2 r2_1 h2_29
      (core1.realizes.of_mem_eq m2) hacc
    have hPreRC := randCps_det_pre (k1.trans k2) hDrawRC
    have hStepPost : ∀ q : Fin 6 → Word,
        ∃ (tA : State) (stA cyA : Nat) (w4LA : W4Cell → Prop) (w4CA : W4Cell → Int) (w4WA : W4Word → Word),
          Cps (w4Image w4 esc) regs4 (nextDraw q) tA stA cyA ∧
          stA ≤ w4BabaiCap w4 maxDim + w4.mLog2 * 102 + 380 ∧
          cyA ≤ w4BabaiCap w4 maxDim + w4.mLog2 * 102 + 380 ∧
          tA.pc = pcAt IDX_W4_QUERY_LOOP ∧
          W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat tA
            live w3Live w4LA cells w3Cells w4CA words w3Words w4WA ∧
          W4PrepState w4 esc bMat mStar hm1 hmk w4LA w4CA w4WA pAlloc eAlloc muInt ∧
          qcnt256Val (w4WA ⟨.w4Persist, 7⟩) (w4WA ⟨.w4Persist, 8⟩)
                     (w4WA ⟨.w4Persist, 9⟩) (w4WA ⟨.w4Persist, 10⟩) = rem' ∧
          TableMatches w4 pAlloc eAlloc muInt w4WA (2 ^ w4.mLog2)
            (fun t => if ht : t < 2 ^ w4.mLog2 then sorted ⟨t, ht⟩ else fun _ => 0#64) ∧
          W4HitInv w4WA (nextQueryHit w4.mLog2 (babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt) sorted hitIn q) := fun q => by
      obtain ⟨pcD, hrD, cfD, rD⟩ := hDrawSpec q
      have hD29 := (rD .x29 (by decide)).trans h2_29
      have hD30 := (rD .x30 (by decide)).trans h2_30
      obtain ⟨s3, k3, pc3, m3, r3_5, r3⟩ := ex_w4_ld_const_slice (regions := regs4) (start := 12229) (by decide)
        .x5 (by decide) .w4Persist 6 (by change 6 < 32; decide) hvP6 (by simpa [W4WordKind.toRegion] using q5) (nextDraw q) pcD hD29 hrD hacc
      obtain ⟨s4, bs4, k4, hbs4, pc4, m4, r4⟩ := ex_beq_jal (regions := regs4) (by decide)
        (by unfold IDX_W4_QUERY_LOOP; omega) .x5 .x0 (codeSlice_head q6)
        (codeSlice_head (codeSlice_tail q6)) s3 pc3
      have h4_29 := (r4 .x29).trans ((r3 .x29 (by decide) (by decide)).trans hD29)
      have h4_30 := (r4 .x30).trans ((r3 .x30 (by decide) (by decide)).trans hD30)
      have hcf4 : ControlFrame s1 s4 (bkzHeap p k a b) := fun slot hsl =>
        (congrFun (m4.trans m3) _).trans ((cfD slot hsl).trans (congrFun m2 _))
      have hr4 := hrD.of_mem_eq (m4.trans m3)
      have hHitP6 : w4W1 ⟨.w4Persist, 6⟩ = w4Words ⟨.w4Persist, 6⟩ := hOth1 _ (by decide) (by decide) (by decide) (by decide)
      cases hitIn with
      | some zp =>
        rcases zp with ⟨z1, z2⟩
        have hHitS := hHit.spec; dsimp only at hHitS
        have h3_5 : s3.getReg .x5 = 1#64 := r3_5.trans (hHitP6.trans hHitS.1)
        rw [ite_eq_right (by rw [h3_5, MachineState.getReg_x0]; decide)] at pc4
        refine ⟨s4, 9 + bs4, 9 + bs4, w4Live, w4Cells, _, k3.trans k4, by omega, by omega, pc4,
          core1.of_w4_step h4_29 h4_30 hcf4 hr4,
          w4PrepState_of_words_eq hprep1 rfl rfl (fun _ => rfl) (fun _ => rfl),
          by simpa only [Nat.add_sub_cancel] using hQcnt1, hTbl1, ⟨?_⟩⟩
        exact ⟨hHitP6.trans hHitS.1,
          fun u => (hOth1 _ (by intro h; injection h with _ h'; omega) (by intro h; injection h with _ h'; omega) (by intro h; injection h with _ h'; omega) (by intro h; injection h with _ h'; omega)).trans (hHitS.2.1 u),
          fun u => (hOth1 _ (by intro h; injection h with _ h'; omega) (by intro h; injection h with _ h'; omega) (by intro h; injection h with _ h'; omega) (by intro h; injection h with _ h'; omega)).trans (hHitS.2.2 u)⟩
      | none =>
        have hHitS : w4Words ⟨.w4Persist, 6⟩ = 0#64 := hHit.spec
        have h3_5 : s3.getReg .x5 = 0#64 := r3_5.trans (hHitP6.trans hHitS)
        rw [ite_eq_left (by rw [h3_5, MachineState.getReg_x0])] at pc4
        obtain ⟨s5, k5, pc5, m5, r5_20, r5⟩ := ex_addi (regions := regs4) (by decide) .x20 .x0 (by decide) 0 (codeSlice_head q7) s4 pc4
        obtain ⟨s6, k6, pc6, m6, r6_1, r6⟩ := ex_jal_x1 (regions := regs4) (caller := 12241) (tgt := IDX_W4_BABAI_SUB) (by decide) (by unfold IDX_W4_BABAI_SUB; omega) (codeSlice_head q8) s5 pc5
        have hcf6 : ControlFrame s1 s6 (bkzHeap p k a b) := fun slot hsl => (congrFun (m6.trans m5) _).trans (hcf4 slot hsl)
        have core6 := core1.of_w4_step ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans h4_29))
          ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide)).trans h4_30)) hcf6 (hr4.of_mem_eq (m6.trans m5))
        obtain ⟨s7, st7, cy7, w4L7, w4C7, w4W7, k7, hst7, hcy7, pc7, core7, prep7, hW7, _, _, hKey7⟩ :=
          sub_babai_at hs bp hkp hp hm1 hmk (retIdx := 12242) (by decide)
            q 0 (Or.inl rfl) core6 (w4PrepState_of_words_eq hprep1 rfl rfl (fun _ => rfl) (fun _ => rfl)) (fun u => by fin_cases u <;> rfl) pc6
            r6_1
            (by rw [r6 .x20 (by decide), r5_20, MachineState.getReg_x0]; decide)
        obtain ⟨s8, k8, pc8, m8, r8_5, r8⟩ := ex_addi (regions := regs4) (by decide) .x5 .x0 (by decide) 0 (codeSlice_head q9) s7 pc7
        obtain ⟨s9, k9, pc9, m9, r9_6, r9⟩ := ex_loadConst11 (regions := regs4) (start := 12243) (by decide) .x6 (by decide) (2 ^ (w4.mLog2 - 1)) hM1_64 q10 s8 pc8
        have hm9 := m9.trans m8
        have core9 := core7.of_w4_step ((r9 .x29 (by decide)).trans ((r8 .x29 (by decide)).trans core7.w3.reg29))
          ((r9 .x30 (by decide)).trans ((r8 .x30 (by decide)).trans core7.w3.reg30)) (CellControl64.of_memory hm9) (core7.realizes.of_mem_eq hm9)
        have hTbl7 : TableMatches w4 pAlloc eAlloc muInt w4W7 (2 ^ w4.mLog2) (fun t => if ht : t < 2 ^ w4.mLog2 then sorted ⟨t, ht⟩ else fun _ => 0#64) :=
          fun j hj => ⟨fun u => (hW7 _ (by intro h; cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)).trans ((hTbl1 j hj).1 u),
                       fun u => (hW7 _ (by intro h; cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)).trans ((hTbl1 j hj).2 u)⟩
        obtain ⟨s10, st10, k10, hst10, pc10, m10, r10_5, r10_29, r10_30⟩ :=
          bsearch_loop_at hs hkp hp hm1 hmk sorted q w4.mLog2 0 s9 live w3Live w4L7 cells w3Cells w4C7 words w3Words w4W7
            (by simp) pc9 core9
            (by rw [r9 .x5 (by decide), r8_5, MachineState.getReg_x0]; decide)
            (by rw [ite_eq_right (by omega : w4.mLog2 ≠ 0)]; exact r9_6) hTbl7 hKey7
        have hresLt : pow2BinSearchAux (fun x y => decide (x ≤ y)) (babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt) sorted (babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt q) w4.mLog2 0 < 2 ^ w4.mLog2 := by
          have hinv : ∀ (b lo : Nat), lo + 2 ^ b ≤ 2 ^ w4.mLog2 →
              pow2BinSearchAux (fun x y => decide (x ≤ y)) (babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt) sorted (babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt q) b lo < 2 ^ w4.mLog2 := by
            intro b; induction b with
            | zero => intro lo h; simp only [pow2BinSearchAux]; have := Nat.two_pow_pos 0; omega
            | succ b' ihb =>
              intro lo h; simp only [pow2BinSearchAux]
              have h2 : 2 ^ (b' + 1) = 2 ^ b' + 2 ^ b' := by rw [Nat.pow_succ, Nat.mul_two]
              have hm : lo + 2 ^ b' < 2 ^ w4.mLog2 := by have := Nat.two_pow_pos b'; omega
              simp only [hm, ↓reduceDIte]
              split_ifs <;> exact ihb _ (by omega)
          exact hinv w4.mLog2 0 (by simp)
        have hidxVal : (pow2BinSearch (fun x y => decide (x ≤ y)) (babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt) sorted (babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt q)).val =
            pow2BinSearchAux (fun x y => decide (x ≤ y)) (babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt) sorted (babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt q) w4.mLog2 0 := by
          dsimp only [pow2BinSearch]; simp [hresLt]
        have core10 := core9.of_w4_step (r10_29.trans core9.w3.reg29) (r10_30.trans core9.w3.reg30)
          (CellControl64.of_memory m10) (core9.realizes.of_mem_eq m10)
        have hHit7 : w4W7 ⟨.w4Persist, 6⟩ = 0#64 :=
          (hW7 ⟨.w4Persist, 6⟩ (by decide) (fun _ _ h => nomatch (congrArg W4Word.kind h))
            (fun _ _ h => nomatch (congrArg W4Word.kind h))).trans (hHitP6.trans hHitS)
        have hSeed7 : ∀ u : Fin 6, w4W7 ⟨.w4QueryBuf, 5 + u.val⟩ = q u := fun u =>
          (hW7 ⟨.w4QueryBuf, 5 + u.val⟩ (fun h => nomatch (congrArg W4Word.kind h))
            (fun _ _ h => nomatch (congrArg W4Word.kind h))
            (fun v hv h => Nat.ne_of_lt (Nat.lt_of_lt_of_le hv (Nat.le_add_right 5 u.val)) (congrArg W4Word.index h).symm)).trans
            (by fin_cases u <;> rfl)
        obtain ⟨s11, st11, w4W11, k11, hst11, pc11, core11, hOth11, hHit11⟩ :=
          bsearch_chk_at hs hkp hp hm1 hmk sorted
            (pow2BinSearch (fun x y => decide (x ≤ y)) (babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt) sorted (babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt q))
            q core10 pc10 (by rw [hidxVal]; exact r10_5) hHit7 hTbl7 hKey7 hSeed7
        have hQcnt11 : qcnt256Val (w4W11 ⟨.w4Persist, 7⟩) (w4W11 ⟨.w4Persist, 8⟩) (w4W11 ⟨.w4Persist, 9⟩) (w4W11 ⟨.w4Persist, 10⟩) = rem' := by
          have hw : ∀ u : Nat, u < 16 → u ≠ 6 → w4W11 ⟨.w4Persist, u⟩ = w4W1 ⟨.w4Persist, u⟩ := by
            intro u hu16 hu6
            have h1 : w4W11 ⟨.w4Persist, u⟩ = w4W7 ⟨.w4Persist, u⟩ :=
              hOth11 ⟨.w4Persist, u⟩ (fun h => hu6 (congrArg W4Word.index h))
                (fun v _ h => Nat.ne_of_lt (Nat.lt_of_lt_of_le hu16 (Nat.le_add_right 16 v)) (congrArg W4Word.index h))
            have h2 := hW7 ⟨.w4Persist, u⟩ (fun h => Nat.ne_of_lt (lt_trans hu16 (by decide : 16 < 28)) (congrArg W4Word.index h))
              (fun _ _ h => nomatch (congrArg W4Word.kind h))
              (fun _ _ h => nomatch (congrArg W4Word.kind h))
            rw [h1, h2]
            try simp only [W4Word.mk.injEq, reduceCtorEq, false_and, ↓reduceIte]
          rw [hw 7 (by decide) (by decide), hw 8 (by decide) (by decide),
              hw 9 (by decide) (by decide), hw 10 (by decide) (by decide)]
          simpa only [Nat.add_sub_cancel] using hQcnt1
        have hprep11 := w4PrepState_of_words_eq prep7
          (hOth11 ⟨.w4Persist, 5⟩ (by decide) (fun v _ h => Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 5 < 16) (Nat.le_add_right 16 v)) (congrArg W4Word.index h)))
          (hOth11 ⟨.w4ZRaw, 7⟩ (fun h => nomatch (congrArg W4Word.kind h)) (fun _ _ h => nomatch (congrArg W4Word.kind h)))
          (fun u => hOth11 _ (by intro h; cases h) (fun _ _ h => by cases h))
          (fun u => hOth11 _ (by intro h; cases h) (fun _ _ h => by cases h))
        have hTbl11 : TableMatches w4 pAlloc eAlloc muInt w4W11 (2 ^ w4.mLog2) (fun t => if ht : t < 2 ^ w4.mLog2 then sorted ⟨t, ht⟩ else fun _ => 0#64) :=
          fun j hj => ⟨fun u => (hOth11 ⟨.w4Table, 16 * j + u.val⟩ (fun h => nomatch (congrArg W4Word.kind h)) (fun _ _ h => nomatch (congrArg W4Word.kind h))).trans ((hTbl7 j hj).1 u),
                       fun u => (hOth11 ⟨.w4Table, 16 * j + 5 + u.val⟩ (fun h => nomatch (congrArg W4Word.kind h)) (fun _ _ h => nomatch (congrArg W4Word.kind h))).trans ((hTbl7 j hj).2 u)⟩
        have hstAll : 9 + bs4 + 1 + 1 + st7 + 1 + 11 + st10 + st11 ≤ w4BabaiCap w4 maxDim + w4.mLog2 * 102 + 380 := by
          clear hTbl hTbl1 hTbl7 hTbl11 core0 core1 core6 core7 core9 core10 core11 prep0 hprep1 prep7 hprep11
          omega
        have hcyAll : 9 + bs4 + 1 + 1 + cy7 + 1 + 11 + st10 + st11 ≤ w4BabaiCap w4 maxDim + w4.mLog2 * 102 + 380 := by
          clear hTbl hTbl1 hTbl7 hTbl11 core0 core1 core6 core7 core9 core10 core11 prep0 hprep1 prep7 hprep11
          omega
        refine ⟨s11, _, _, w4L7, w4C7, w4W11, (((((((k3.trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans k10).trans k11,
          hstAll, hcyAll, pc11, core11, hprep11, hQcnt11, hTbl11, ?_⟩
        exact w4HitInv_nextQueryHit_none w4.mLog2 (babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt) sorted q hHit11
    let postOf : (Fin 6 → Word) → State × Nat × Nat := fun q =>
      ((hStepPost q).choose, (hStepPost q).choose_spec.choose, (hStepPost q).choose_spec.choose_spec.choose)
    have hPostRC := randCps_det_post hPreRC (post := postOf) (fun q _ =>
      let hsp := (hStepPost q).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      ⟨hsp.1, hsp.2.1, hsp.2.2.1⟩)
    have hRest : ∀ q : Fin 6 → Word,
        ∃ (runR : List (Fin 6 → Word) → State × Nat × Nat),
          RandCps (w4Image w4 esc) regs4 (postOf q).1 (runR <$> (drawSeed6 w4.eBits).replicate rem')
            (rem' * w4QueryIterCap w4 maxDim + 50) (rem' * w4QueryIterCap w4 maxDim + 50) ∧
          ∀ rest ∈ support ((drawSeed6 w4.eBits).replicate rem'),
            let t := (runR rest).1
            let hitOut := combineHit (nextQueryHit w4.mLog2 (babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt) sorted hitIn q) (detectQueryCollision w4.mLog2 (babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt) sorted rest)
            ∃ w4Live' w4Cells' w4Words',
              t.pc = pcAt IDX_W4_RECONSTRUCT ∧
              W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
                live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
              W4PrepState w4 esc bMat mStar hm1 hmk w4Live' w4Cells' w4Words' pAlloc eAlloc muInt ∧
              W4HitInv w4Words' hitOut := fun q =>
      let hsp := (hStepPost q).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      ih (nextQueryHit w4.mLog2 (babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt) sorted hitIn q) (postOf q).1 live w3Live _ cells w3Cells _ words w3Words _
        hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.1 hsp.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.2
    let run2 : (Fin 6 → Word) → List (Fin 6 → Word) → State × Nat × Nat := fun q => (hRest q).choose
    have hCons := randCps_replicate_cons hPostRC (run2 := run2) (fun q _ => (hRest q).choose_spec.1)
    have hcapEq : (st1 + 1 + 139 + (w4BabaiCap w4 maxDim + w4.mLog2 * 102 + 380)) + (rem' * w4QueryIterCap w4 maxDim + 50) ≤
        (rem' + 1) * w4QueryIterCap w4 maxDim + 50 := by
      unfold w4QueryIterCap
      have hmul : (rem' + 1) * (w4BabaiCap w4 maxDim + w4.mLog2 * 102 + 620) =
          rem' * (w4BabaiCap w4 maxDim + w4.mLog2 * 102 + 620) + (w4BabaiCap w4 maxDim + w4.mLog2 * 102 + 620) := by ring
      omega
    refine ⟨_, randCps_weaken hCons hcapEq hcapEq, fun qs hqs' => ?_⟩
    rcases qs with _ | ⟨q, rest⟩
    · have hlen := (mem_support_replicate _ _ hqs').1; simp at hlen
    · have hmem : q ∈ support (drawSeed6 w4.eBits) ∧ rest ∈ support ((drawSeed6 w4.eBits).replicate rem') := by
        simp only [OracleComp.replicate, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hqs'
        rcases hqs' with ⟨q', hq', rest', hrest', heq⟩
        injection heq with h1 h2; subst h1; subst h2; exact ⟨hq', hrest'⟩
      obtain ⟨w4L', w4C', w4W', pc', core', prep', hHit'⟩ := (hRest q).choose_spec.2 rest hmem.2
      rw [combineHit_nextQueryHit] at hHit'
      exact ⟨w4L', w4C', w4W', pc', core', prep', hHit'⟩

/-- Master Query Block Theorem (`IDX_W4_QUERY_INIT → IDX_W4_RECONSTRUCT`). -/
theorem blkW4_query_at {maxDim S a b p k mStar : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (bp : W4BabaiParams w4 esc)
    (hkp : k ≤ p) (hp : p ≤ maxDim) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    (hmLog1 : 1 ≤ w4.mLog2) (htQ : w4.tQueries < 2 ^ 256)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    {pAlloc eAlloc : Fin mStar → Nat} {muInt : Fin mStar → Fin mStar → Int}
    (sorted : Fin (2 ^ w4.mLog2) → Fin 6 → Word) (hitIn : Option ((Fin 6 → Word) × (Fin 6 → Word))) {s0 : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core0 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s0
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (prep0 : W4PrepState w4 esc bMat mStar hm1 hmk w4Live w4Cells w4Words pAlloc eAlloc muInt)
    (hpc0 : s0.pc = pcAt IDX_W4_QUERY_INIT)
    (hTbl : TableMatches w4 pAlloc eAlloc muInt w4Words (2 ^ w4.mLog2)
      (fun t => if ht : t < 2 ^ w4.mLog2 then sorted ⟨t, ht⟩ else fun _ => 0#64))
    (hHit : W4HitInv w4Words hitIn) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    ∃ (run : List (Fin 6 → Word) → State × Nat × Nat),
      RandCps (w4Image w4 esc) regs4 s0 (run <$> (drawSeed6 w4.eBits).replicate w4.tQueries)
        (w4QueryCap w4 maxDim) (w4QueryCap w4 maxDim) ∧
      ∀ qs ∈ support ((drawSeed6 w4.eBits).replicate w4.tQueries),
        let t := (run qs).1
        let hitOut := combineHit hitIn (detectQueryCollision w4.mLog2 (babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt) sorted qs)
        ∃ w4Live' w4Cells' w4Words',
          t.pc = pcAt IDX_W4_RECONSTRUCT ∧
          W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
            live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
          W4PrepState w4 esc bMat mStar hm1 hmk w4Live' w4Cells' w4Words' pAlloc eAlloc muInt ∧
          W4HitInv w4Words' hitOut := by
  intro regs4
  have hacc := hs.w4Access hkp hp; have hw3 := hs.w3_on
  have hvP : ∀ u < 12, W4WordKind.w4Persist.toRegion.base w4 + 8 * u < 2 ^ 44 := fun u hu =>
    hs.w4Word_offset_lt_44 .w4Persist (by decide) u (by change u < 32; omega)
  have hqi := (w4Segs_QUERY_INIT w4 esc hw3).seg_QUERY_INIT; unfold segW4_QUERY_INIT at hqi
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hqi; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c7, _⟩ := codeSlice_w4Seq_cons h
  simp only [IDX_W4_QUERY_INIT, List.length_cons, List.length_nil, len_loadConst11, len_w4SdConst, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at c0 c1 c2 c3 c4 c5 c6 c7
  have hmod : ∀ x : Nat, x % 2 ^ 64 < 2 ^ 64 := fun _ => Nat.mod_lt _ (Nat.two_pow_pos 64)
  obtain ⟨a0, ka0, pca0, ma0, ra0_5, ra0⟩ := ex_loadConst11 (regions := regs4) (start := 12055) (by decide) .x5 (by decide) _ (hmod _) c0 s0 (by simpa only [IDX_W4_QUERY_INIT] using hpc0)
  obtain ⟨b0, kb0, pcb0, hrb0, cfb0, rb0⟩ := ex_w4_sd_const_slice (regions := regs4) (start := 12066) (by decide) .x5 (by decide) .w4Persist 7 (by change 7 < 32; decide) (hvP 7 (by decide)) (by simpa [W4WordKind.toRegion] using c1) a0 pca0 ((ra0 .x29 (by decide)).trans core0.w3.reg29) (core0.realizes.of_mem_eq ma0) hacc
  obtain ⟨a1, ka1, pca1, ma1, ra1_5, ra1⟩ := ex_loadConst11 (regions := regs4) (start := 12075) (by decide) .x5 (by decide) _ (hmod _) c2 b0 pcb0
  obtain ⟨b1, kb1, pcb1, hrb1, cfb1, rb1⟩ := ex_w4_sd_const_slice (regions := regs4) (start := 12086) (by decide) .x5 (by decide) .w4Persist 8 (by change 8 < 32; decide) (hvP 8 (by decide)) (by simpa [W4WordKind.toRegion] using c3) a1 pca1 ((ra1 .x29 (by decide)).trans ((rb0 .x29 (by decide)).trans ((ra0 .x29 (by decide)).trans core0.w3.reg29))) (hrb0.of_mem_eq ma1) hacc
  obtain ⟨a2, ka2, pca2, ma2, ra2_5, ra2⟩ := ex_loadConst11 (regions := regs4) (start := 12095) (by decide) .x5 (by decide) _ (hmod _) c4 b1 pcb1
  obtain ⟨b2, kb2, pcb2, hrb2, cfb2, rb2⟩ := ex_w4_sd_const_slice (regions := regs4) (start := 12106) (by decide) .x5 (by decide) .w4Persist 9 (by change 9 < 32; decide) (hvP 9 (by decide)) (by simpa [W4WordKind.toRegion] using c5) a2 pca2 ((ra2 .x29 (by decide)).trans ((rb1 .x29 (by decide)).trans ((ra1 .x29 (by decide)).trans ((rb0 .x29 (by decide)).trans ((ra0 .x29 (by decide)).trans core0.w3.reg29))))) (hrb1.of_mem_eq ma2) hacc
  obtain ⟨a3, ka3, pca3, ma3, ra3_5, ra3⟩ := ex_loadConst11 (regions := regs4) (start := 12115) (by decide) .x5 (by decide) _ (hmod _) c6 b2 pcb2
  obtain ⟨b3, kb3, pcb3, hrb3, cfb3, rb3⟩ := ex_w4_sd_const_slice (regions := regs4) (start := 12126) (by decide) .x5 (by decide) .w4Persist 10 (by change 10 < 32; decide) (hvP 10 (by decide)) (by simpa [W4WordKind.toRegion] using c7) a3 pca3 ((ra3 .x29 (by decide)).trans ((rb2 .x29 (by decide)).trans ((ra2 .x29 (by decide)).trans ((rb1 .x29 (by decide)).trans ((ra1 .x29 (by decide)).trans ((rb0 .x29 (by decide)).trans ((ra0 .x29 (by decide)).trans core0.w3.reg29))))))) (hrb2.of_mem_eq ma3) hacc
  rw [ra0_5, ra1_5, ra2_5, ra3_5] at hrb3
  have hcf3 : ControlFrame s0 b3 (bkzHeap p k a b) := fun slot hsl =>
    (cfb3 slot hsl).trans ((congrFun ma3 _).trans ((cfb2 slot hsl).trans ((congrFun ma2 _).trans ((cfb1 slot hsl).trans ((congrFun ma1 _).trans ((cfb0 slot hsl).trans (congrFun ma0 _)))))))
  let w4W3 : W4Word → Word := fun w =>
    if w = ⟨.w4Persist, 10⟩ then BitVec.ofNat 64 ((w4.tQueries / 2 ^ 192) % 2 ^ 64) else
    if w = ⟨.w4Persist, 9⟩ then BitVec.ofNat 64 ((w4.tQueries / 2 ^ 128) % 2 ^ 64) else
    if w = ⟨.w4Persist, 8⟩ then BitVec.ofNat 64 ((w4.tQueries / 2 ^ 64) % 2 ^ 64) else
    if w = ⟨.w4Persist, 7⟩ then BitVec.ofNat 64 ((w4.tQueries / 2 ^ 0) % 2 ^ 64) else w4Words w
  have core3 := core0.of_w4_step
    ((rb3 .x29 (by decide)).trans ((ra3 .x29 (by decide)).trans ((rb2 .x29 (by decide)).trans ((ra2 .x29 (by decide)).trans ((rb1 .x29 (by decide)).trans ((ra1 .x29 (by decide)).trans ((rb0 .x29 (by decide)).trans ((ra0 .x29 (by decide)).trans core0.w3.reg29))))))))
    ((rb3 .x30 (by decide)).trans ((ra3 .x30 (by decide)).trans ((rb2 .x30 (by decide)).trans ((ra2 .x30 (by decide)).trans ((rb1 .x30 (by decide)).trans ((ra1 .x30 (by decide)).trans ((rb0 .x30 (by decide)).trans ((ra0 .x30 (by decide)).trans core0.w3.reg30))))))))
    hcf3 hrb3
  have hprep3 := w4PrepState_of_words_eq (w4W2 := w4W3) prep0 (by simp [w4W3]) (by simp [w4W3]) (fun _ => by simp [w4W3]) (fun _ => by simp [w4W3])
  have hTbl3 : TableMatches w4 pAlloc eAlloc muInt w4W3 (2 ^ w4.mLog2) (fun t => if ht : t < 2 ^ w4.mLog2 then sorted ⟨t, ht⟩ else fun _ => 0#64) :=
    fun j hj => ⟨fun u => by simp [w4W3, (hTbl j hj).1 u], fun u => by simp [w4W3, (hTbl j hj).2 u]⟩
  have hHit3 : W4HitInv w4W3 hitIn := by
    refine ⟨?_⟩
    cases hitIn with
    | none => simpa [w4W3] using hHit.spec
    | some zp =>
      rcases zp with ⟨z1, z2⟩
      have hHitS := hHit.spec; dsimp only at hHitS
      exact ⟨by simpa [w4W3] using hHitS.1,
        fun u => by simp only [w4W3, show (⟨.w4Persist, 16 + u.val⟩ : W4Word) ≠ ⟨.w4Persist, 10⟩ by intro h; injection h with _ h'; omega,
          show (⟨.w4Persist, 16 + u.val⟩ : W4Word) ≠ ⟨.w4Persist, 9⟩ by intro h; injection h with _ h'; omega,
          show (⟨.w4Persist, 16 + u.val⟩ : W4Word) ≠ ⟨.w4Persist, 8⟩ by intro h; injection h with _ h'; omega,
          show (⟨.w4Persist, 16 + u.val⟩ : W4Word) ≠ ⟨.w4Persist, 7⟩ by intro h; injection h with _ h'; omega, ↓reduceIte]; exact hHitS.2.1 u,
        fun u => by simp only [w4W3, show (⟨.w4Persist, 22 + u.val⟩ : W4Word) ≠ ⟨.w4Persist, 10⟩ by intro h; injection h with _ h'; omega,
          show (⟨.w4Persist, 22 + u.val⟩ : W4Word) ≠ ⟨.w4Persist, 9⟩ by intro h; injection h with _ h'; omega,
          show (⟨.w4Persist, 22 + u.val⟩ : W4Word) ≠ ⟨.w4Persist, 8⟩ by intro h; injection h with _ h'; omega,
          show (⟨.w4Persist, 22 + u.val⟩ : W4Word) ≠ ⟨.w4Persist, 7⟩ by intro h; injection h with _ h'; omega, ↓reduceIte]; exact hHitS.2.2 u⟩
  have hqv3 : qcnt256Val (BitVec.ofNat 64 ((w4.tQueries / 2 ^ 0) % 2 ^ 64))
      (BitVec.ofNat 64 ((w4.tQueries / 2 ^ 64) % 2 ^ 64))
      (BitVec.ofNat 64 ((w4.tQueries / 2 ^ 128) % 2 ^ 64))
      (BitVec.ofNat 64 ((w4.tQueries / 2 ^ 192) % 2 ^ 64)) = w4.tQueries := qcnt256_init htQ
  obtain ⟨run, hRC, hSpec⟩ := query_loop_at hs bp hkp hp hm1 hmk hmLog1 sorted w4.tQueries hitIn b3
    live w3Live w4Live cells w3Cells w4Cells words w3Words w4W3 pcb3
    core3 hprep3 (by simp only [w4W3, ↓reduceIte, show (⟨.w4Persist, 7⟩ : W4Word) ≠ ⟨.w4Persist, 10⟩ by decide,
      show (⟨.w4Persist, 7⟩ : W4Word) ≠ ⟨.w4Persist, 9⟩ by decide, show (⟨.w4Persist, 7⟩ : W4Word) ≠ ⟨.w4Persist, 8⟩ by decide,
      show (⟨.w4Persist, 8⟩ : W4Word) ≠ ⟨.w4Persist, 10⟩ by decide, show (⟨.w4Persist, 8⟩ : W4Word) ≠ ⟨.w4Persist, 9⟩ by decide,
      show (⟨.w4Persist, 9⟩ : W4Word) ≠ ⟨.w4Persist, 10⟩ by decide]; exact hqv3) hTbl3 hHit3
  have hcPre := ((((((ka0.trans kb0).trans ka1).trans kb1).trans ka2).trans kb2).trans ka3).trans kb3
  have hFull := randCps_det_pre hcPre hRC
  exact ⟨_, randCps_weaken hFull (by unfold w4QueryCap; omega) (by unfold w4QueryCap; omega), fun qs hqs => by dsimp only; exact hSpec qs hqs⟩

/-! ## Section 4: Master Randomized Birthday Engine Theorem (`blkW4_rand_birthday_at`) -/

/-- End-to-end randomized execution of `TABLE_FILL → BITONIC → ADJ_SCAN → QUERY → RECONSTRUCT`
(`IDX_W4_TABLE_FILL → IDX_W4_DONE_EXIT`), proving BOTH:
1. Exact `RandCps` over `(tbl, qs)` with worst-case steps & cycles `≤ w4BirthdayCap w4 maxDim`,
   delivering `W4OutputReady` at `IDX_W4_DONE_EXIT` for EVERY outcome; AND
2. Probability `≥ 99 / 100` that the output vector `w` satisfies `HermiteShortVector gammaNum gammaDen basis w`! -/
private theorem blkW4_rand_birthday_core_at {maxDim S a b p k mStar gammaNum gammaDen : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (bp : W4BabaiParams w4 esc) (bw : W4BirthdayWitness w4)
    (hkp : k ≤ p) (hp : p ≤ maxDim) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    (hwMu50 : 50 ≤ w4.wMuDigits) (hgammaDen : 0 < gammaDen)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    (hfull : Hex.GramSchmidt.Int.gramDet bMat k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl)
    (hclean : HasW4SlideCleanD bMat w4.w4SlideBeta w4.w4SlideB1)
    {pAlloc eAlloc : Fin mStar → Nat} {muInt : Fin mStar → Fin mStar → Int}
    (hColQual : ∀ {w4L' : W4Cell → Prop} {w4C' : W4Cell → Int} {w4W' : W4Word → Word},
      W4PrepState w4 esc bMat mStar hm1 hmk w4L' w4C' w4W' pAlloc eAlloc muInt →
      ∀ (seed1 seed2 : Fin 6 → Word) (w : Fin k → Int),
        Hex.Matrix.memLattice (bkzFromBasis basis) (_root_.Vector.ofFn w) →
        (∃ c : Fin k, w c ≠ 0) →
        (∑ c : Fin k, (w c) ^ 2 : Int) ≤ (Hex.GramSchmidt.Int.gramDet bMat 1 (by omega) : Int) →
        babaiCell pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) =
          babaiCell pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2) →
        ((∑ c : Fin k, (w c) ^ 2 : Int) : ℝ) ≤
          ∑ i : Fin mStar,
            (((babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) i -
               babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2) i : Int) : ℝ) +
              ∑ j : Fin mStar, if i.val < j.val then
                ((babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed1) j -
                  babaiU pAlloc (muTildeReal w4.wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed2) j : Int) : ℝ) *
                  ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ : ℚ) : ℝ)
                else 0) ^ 2 * gsoNormR bMat i.val →
        HermiteShortVector gammaNum gammaDen basis w)
    {s0 : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core0 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s0
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (prep0 : W4PrepState w4 esc bMat mStar hm1 hmk w4Live w4Cells w4Words pAlloc eAlloc muInt)
    (hpc0 : s0.pc = pcAt IDX_W4_TABLE_FILL) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let prog : ProbComp (List (Fin 6 → Word) × List (Fin 6 → Word)) := do
      let tbl ← (drawSeed6 w4.eBits).replicate (2 ^ w4.mLog2)
      let qs ← (drawSeed6 w4.eBits).replicate w4.tQueries
      pure (tbl, qs)
    ∃ (run : List (Fin 6 → Word) × List (Fin 6 → Word) → State × Nat × Nat)
      (good : List (Fin 6 → Word) × List (Fin 6 → Word) → Prop),
      RandCps (w4Image w4 esc) regs4 s0 (run <$> prog) (w4BirthdayCap w4 maxDim) (w4BirthdayCap w4 maxDim) ∧
      (99 / 100 : ℝ≥0∞) ≤ Pr{let pq ← prog}[good pq] ∧
      ∀ pq ∈ support prog,
        let t := (run pq).1
        t.pc = pcAt IDX_W4_DONE_EXIT ∧
        ∃ w : Fin k → Int,
          W4OutputReady (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis t w ∧
          (good pq → HermiteShortVector gammaNum gammaDen basis w) := by
  intro regs4 prog
  let keyNat : (Fin 6 → Word) → Nat := babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt
  have hk1 : 1 ≤ k := by omega
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  -- Stage 1: Table fill (`RandCps` over `tbl`)
  obtain ⟨runTF, hTFRC, hTFSpec⟩ := blkW4_table_fill_at hs bp hkp hp hm1 hmk core0 prep0 hpc0
  -- Stage 2: Deterministic Bitonic + AdjScan post-step for each `tbl ∈ support`
  have hBitPost : ∀ tbl ∈ support ((drawSeed6 w4.eBits).replicate (2 ^ w4.mLog2)),
      let arr0 := listToFinTbl w4.mLog2 tbl
      let sorted := bitonicSort (fun z1 z2 => decide (keyNat z1 ≤ keyNat z2)) w4.mLog2 true arr0
      ∃ (tB : State) (stB : Nat) (w4LB : W4Cell → Prop) (w4CB : W4Cell → Int) (w4WB : W4Word → Word),
        Cps (w4Image w4 esc) regs4 (runTF tbl).1 tB stB stB ∧ stB ≤ w4BitonicAdjCap w4 ∧
        tB.pc = pcAt IDX_W4_QUERY_INIT ∧
        W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat tB
          live w3Live w4LB cells w3Cells w4CB words w3Words w4WB ∧
        W4PrepState w4 esc bMat mStar hm1 hmk w4LB w4CB w4WB pAlloc eAlloc muInt ∧
        TableMatches w4 pAlloc eAlloc muInt w4WB (2 ^ w4.mLog2)
          (fun t => if ht : t < 2 ^ w4.mLog2 then sorted ⟨t, ht⟩ else fun _ => 0#64) ∧
        W4HitInv w4WB (detectAdjCollision w4.mLog2 keyNat sorted) := fun tbl htbl => by
    obtain ⟨w4L', w4C', w4W', pc', core', prep', hTbl'⟩ := hTFSpec tbl htbl
    obtain ⟨tB, stB, w4WB, cB, hstB, pcB, coreB, prepB, hTblB, hAdjB⟩ :=
      blkW4_bitonic_adj_at hs hkp hp hm1 hmk bw.hmLog2_pos (listToFinTbl w4.mLog2 tbl) core' prep' pc'
        (fun j hj => by simpa [hj, listToFinTbl, default] using hTbl' j hj)
    have hAdjHit : W4HitInv w4WB (detectAdjCollision w4.mLog2 keyNat (bitonicSort (fun z1 z2 => decide (keyNat z1 ≤ keyNat z2)) w4.mLog2 true (listToFinTbl w4.mLog2 tbl))) := by
      refine ⟨?_⟩
      dsimp only [keyNat]
      rcases h : detectAdjCollision w4.mLog2 (babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt) (bitonicSort (fun z1 z2 => decide (babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt z1 ≤ babaiSeedKeyNat w4.wMuDigits pAlloc eAlloc muInt z2)) w4.mLog2 true (listToFinTbl w4.mLog2 tbl)) with _ | ⟨z1, z2⟩ <;>
        simpa [h] using hAdjB
    exact ⟨tB, stB, w4L', w4C', w4WB, cB, hstB, pcB, coreB, prepB, hTblB, hAdjHit⟩
  classical
  let bitPostOf : List (Fin 6 → Word) → State × Nat × Nat := fun tbl =>
    if h : tbl ∈ support ((drawSeed6 w4.eBits).replicate (2 ^ w4.mLog2)) then
      ((hBitPost tbl h).choose, (hBitPost tbl h).choose_spec.choose, (hBitPost tbl h).choose_spec.choose)
    else ((runTF tbl).1, 0, 0)
  have hAfterBit := randCps_det_post hTFRC (post := bitPostOf) (fun tbl htbl => by
    dsimp only [bitPostOf]; rw [dite_eq_left htbl]
    have hs' := (hBitPost tbl htbl).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    exact ⟨hs'.1, hs'.2.1, hs'.2.1⟩)
  -- Stage 3: Randomized Query Loop (`blkW4_query_at`) for each `tbl ∈ support`
  have hQueryFor : ∀ tbl ∈ support ((drawSeed6 w4.eBits).replicate (2 ^ w4.mLog2)),
      let arr0 := listToFinTbl w4.mLog2 tbl
      let sorted := bitonicSort (fun z1 z2 => decide (keyNat z1 ≤ keyNat z2)) w4.mLog2 true arr0
      ∃ (runQ : List (Fin 6 → Word) → State × Nat × Nat),
        RandCps (w4Image w4 esc) regs4 (bitPostOf tbl).1 (runQ <$> (drawSeed6 w4.eBits).replicate w4.tQueries)
          (w4QueryCap w4 maxDim) (w4QueryCap w4 maxDim) ∧
        ∀ qs ∈ support ((drawSeed6 w4.eBits).replicate w4.tQueries),
          let t := (runQ qs).1
          ∃ w4Live' w4Cells' w4Words',
            t.pc = pcAt IDX_W4_RECONSTRUCT ∧
            W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
              live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
            W4PrepState w4 esc bMat mStar hm1 hmk w4Live' w4Cells' w4Words' pAlloc eAlloc muInt ∧
            W4HitInv w4Words' (detectCollision w4.mLog2 keyNat arr0 qs) := fun tbl htbl => by
    have hbp : (bitPostOf tbl).1 = (hBitPost tbl htbl).choose := by dsimp only [bitPostOf]; rw [dite_eq_left htbl]
    rw [hbp]
    have hs' := (hBitPost tbl htbl).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    obtain ⟨runQ, hRCQ, hSpecQ⟩ := blkW4_query_at hs bp hkp hp hm1 hmk bw.hmLog2_pos bw.htQ_lt _ (detectAdjCollision w4.mLog2 keyNat _)
      hs'.2.2.2.1 hs'.2.2.2.2.1 hs'.2.2.1 hs'.2.2.2.2.2.1 hs'.2.2.2.2.2.2
    exact ⟨runQ, hRCQ, fun qs hqs => by
      obtain ⟨w4L', w4C', w4W', pc', core', prep', hHit'⟩ := hSpecQ qs hqs
      have hcomb : combineHit (detectAdjCollision w4.mLog2 keyNat (bitonicSort (fun z1 z2 => decide (keyNat z1 ≤ keyNat z2)) w4.mLog2 true (listToFinTbl w4.mLog2 tbl)))
          (detectQueryCollision w4.mLog2 keyNat (bitonicSort (fun z1 z2 => decide (keyNat z1 ≤ keyNat z2)) w4.mLog2 true (listToFinTbl w4.mLog2 tbl)) qs) =
          detectCollision w4.mLog2 keyNat (listToFinTbl w4.mLog2 tbl) qs := by
        unfold combineHit detectCollision; dsimp only
        cases detectAdjCollision w4.mLog2 keyNat (bitonicSort (fun z1 z2 => decide (keyNat z1 ≤ keyNat z2)) w4.mLog2 true (listToFinTbl w4.mLog2 tbl)) <;> rfl
      exact ⟨w4L', w4C', w4W', pc', core', prep', hcomb ▸ hHit'⟩⟩
  let runQOf : List (Fin 6 → Word) → List (Fin 6 → Word) → State × Nat × Nat := fun tbl qs =>
    if h : tbl ∈ support ((drawSeed6 w4.eBits).replicate (2 ^ w4.mLog2)) then (hQueryFor tbl h).choose qs else (s0, 0, 0)
  have hAfterQuery := randCps_bind_map hAfterBit (m2 := (drawSeed6 w4.eBits).replicate w4.tQueries) (run2 := runQOf) (fun tbl htbl => by
    have hfun : runQOf tbl = (hQueryFor tbl htbl).choose := funext fun qs => by dsimp only [runQOf]; rw [dite_eq_left htbl]
    rw [hfun]; exact (hQueryFor tbl htbl).choose_spec.1)
  -- Stage 4: Deterministic Reconstruct (`blkW4_reconstruct_at`) for every `(tbl, qs) ∈ support prog`!
  have hRecPost : ∀ pq ∈ support prog,
      let hitOpt := detectCollision w4.mLog2 keyNat (listToFinTbl w4.mLog2 pq.1) pq.2
      ∃ (w : Fin k → Int) (tEnd : State) (stEnd cyEnd : Nat),
        Cps (w4Image w4 esc) regs4 (runQOf pq.1 pq.2).1 tEnd stEnd cyEnd ∧
        stEnd ≤ w4ReconstructCap w4 maxDim ∧ cyEnd ≤ w4ReconstructCap w4 maxDim ∧
        tEnd.pc = pcAt IDX_W4_DONE_EXIT ∧
        W4OutputReady (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis tEnd w ∧
        (hitOpt.isSome = true → HermiteShortVector gammaNum gammaDen basis w) := fun pq hpq => by
    simp only [prog, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hpq
    rcases hpq with ⟨tbl, htbl, qs, hqs, rfl⟩
    have hrunEq : runQOf tbl qs = (hQueryFor tbl htbl).choose qs := by dsimp only [runQOf]; rw [dite_eq_left htbl]
    rw [hrunEq]
    obtain ⟨w4L', w4C', w4W', pc', core', prep', hDet⟩ := (hQueryFor tbl htbl).choose_spec.2 qs hqs
    have htblM := mem_support_replicate _ _ htbl
    have hqsM := mem_support_replicate _ _ hqs
    cases hopt : detectCollision w4.mLog2 keyNat (listToFinTbl w4.mLog2 tbl) qs with
    | none =>
      rw [hopt] at hDet; have hDetS : w4W' ⟨.w4Persist, 6⟩ = 0#64 := hDet.spec
      obtain ⟨w, tEnd, stEnd, cyEnd, cR, hstR, hcyR, pcR, hOutR, _, _, _, _⟩ :=
        blkW4_reconstruct_at hs bp hkp hp hm1 hmk false (fun _ => 0#64) (fun _ => 0#64) core' prep' pc'
          (by simpa using hDetS) (fun h => by cases h)
      exact ⟨w, tEnd, stEnd, cyEnd, cR, hstR, hcyR, pcR, hOutR, fun h => by simp at h⟩
    | some zp =>
      rcases zp with ⟨z1, z2⟩
      rw [hopt] at hDet; have hDetS := hDet.spec; dsimp only at hDetS
      obtain ⟨hkEq, hneZ, hz1Mem, hz2Mem⟩ := detectCollision_sound w4.mLog2 keyNat (listToFinTbl w4.mLog2 tbl) qs hopt
      have hmask1 : seedMasked w4.eBits z1 := by
        rw [ofFn_listToFinTbl htblM.1] at hz1Mem
        exact drawSeed6_support_masked w4.eBits z1 (htblM.2 z1 hz1Mem)
      have hmask2 : seedMasked w4.eBits z2 := by
        rw [ofFn_listToFinTbl htblM.1] at hz2Mem
        rcases List.mem_append.mp hz2Mem with h1 | h2
        · exact drawSeed6_support_masked w4.eBits z2 (htblM.2 z2 h1)
        · exact drawSeed6_support_masked w4.eBits z2 (hqsM.2 z2 h2)
      have hkey5Eq : babaiSeedKey5 w4.wMuDigits pAlloc eAlloc muInt z1 = babaiSeedKey5 w4.wMuDigits pAlloc eAlloc muInt z2 :=
        key5_eq_of_key5ToNat_eq _ _ hkEq
      obtain ⟨w, tEnd, stEnd, cyEnd, cR, hstR, hcyR, pcR, hOutR, hmem, hnz, hle_b0, hHitRes⟩ :=
        blkW4_reconstruct_at hs bp hkp hp hm1 hmk true z1 z2 core' prep' pc'
          (by simpa using hDetS.1) (fun _ => ⟨hmask1, hmask2, hneZ, hkey5Eq, hDetS.2.1, hDetS.2.2⟩)
      obtain ⟨_, hcellEq, hle_v⟩ := hHitRes rfl
      refine ⟨w, tEnd, stEnd, cyEnd, cR, hstR, hcyR, pcR, hOutR, fun _ => ?_⟩
      exact hColQual prep' z1 z2 w hmem hnz hle_b0 hcellEq hle_v
  let recPostOf : List (Fin 6 → Word) × List (Fin 6 → Word) → State × Nat × Nat := fun pq =>
    if h : pq ∈ support prog then
      ((hRecPost pq h).choose_spec.choose, (hRecPost pq h).choose_spec.choose_spec.choose, (hRecPost pq h).choose_spec.choose_spec.choose_spec.choose)
    else ((runQOf pq.1 pq.2).1, 0, 0)
  have hFinal := randCps_det_post hAfterQuery (post := recPostOf) (fun pq hpq => by
    dsimp only [recPostOf]; rw [dite_eq_left hpq]
    have hr := (hRecPost pq hpq).choose_spec.choose_spec.choose_spec.choose_spec
    exact ⟨hr.1, hr.2.1, hr.2.2.1⟩)
  have hprob : (99 / 100 : ℝ≥0∞) ≤
      Pr{let pq ← prog}[(detectCollision w4.mLog2 keyNat (listToFinTbl w4.mLog2 pq.1) pq.2).isSome = true] := by
    have h1 := w4_birthday_prob_ge_99_100 bw pAlloc eAlloc muInt prep0.hsumP
    have heq : Pr{let tbl ← (drawSeed6 w4.eBits).replicate (2 ^ w4.mLog2); let qs ← (drawSeed6 w4.eBits).replicate w4.tQueries}[(detectCollision w4.mLog2 keyNat (listToFinTbl w4.mLog2 tbl) qs).isSome = true] =
        Pr{let pq ← prog}[(detectCollision w4.mLog2 keyNat (listToFinTbl w4.mLog2 pq.1) pq.2).isSome = true] := by
      simp [prog]
    exact heq ▸ h1
  refine ⟨_, fun pq => (detectCollision w4.mLog2 keyNat (listToFinTbl w4.mLog2 pq.1) pq.2).isSome = true,
    randCps_weaken hFinal (by unfold w4BirthdayCap; omega) (by unfold w4BirthdayCap; omega), hprob, fun pq hpq => ?_⟩
  have hr := (hRecPost pq hpq).choose_spec.choose_spec.choose_spec.choose_spec
  have htEq : (recPostOf pq).1 = (hRecPost pq hpq).choose_spec.choose := by dsimp only [recPostOf]; rw [dite_eq_left hpq]
  exact ⟨(congrArg MachineState.pc htEq).trans hr.2.2.2.1, (hRecPost pq hpq).choose, htEq ▸ hr.2.2.2.2.1, hr.2.2.2.2.2⟩


theorem blkW4_rand_birthday_at {maxDim S a b p k mStar gammaNum gammaDen : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (bp : W4BabaiParams w4 esc) (bw : W4BirthdayWitness w4)
    (hkp : k ≤ p) (hp : p ≤ maxDim) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    (hwMu50 : 50 ≤ w4.wMuDigits) (hgammaDen : 0 < gammaDen)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    (hfull : Hex.GramSchmidt.Int.gramDet bMat k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl)
    (hclean : HasW4SlideCleanD bMat w4.w4SlideBeta w4.w4SlideB1)
    {pAlloc eAlloc : Fin mStar → Nat} {muInt : Fin mStar → Fin mStar → Int}
    (cert : W4PrefixCert) (hchk : checkW4PrefixCert cert = true)
    (hck : cert.k = k) (hcm : cert.m = mStar)
    (hcβ : cert.β = w4.w4SlideBeta) (hcb1 : cert.b1 = w4.w4SlideB1)
    (hcB : cert.B = w4.bBits) (hcE : cert.E = w4.eBits)
    (hcPref : 512 ≤ cert.prefixSlackRhs) (hcEps : 1024 ≤ cert.epsNum)
    {T0 : ℝ} (hT0 : 0 < T0)
    (hd0Rhs : (cert.d0Rhs : ℝ) / (W4_SCALE : ℝ) ≤ 2 * Real.log T0)
    (hT0_le : T0 ^ 2 * (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2)
    (hcol_le : (((cert.dlMaxNum : ℝ) + (cert.dxMaxNum : ℝ) + 1) / (S_NAT : ℝ)) ^ 2 *
        (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2)
    {s0 : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core0 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s0
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (prep0 : W4PrepState w4 esc bMat mStar hm1 hmk w4Live w4Cells w4Words pAlloc eAlloc muInt)
    (hpc0 : s0.pc = pcAt IDX_W4_TABLE_FILL) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let prog : ProbComp (List (Fin 6 → Word) × List (Fin 6 → Word)) := do
      let tbl ← (drawSeed6 w4.eBits).replicate (2 ^ w4.mLog2)
      let qs ← (drawSeed6 w4.eBits).replicate w4.tQueries
      pure (tbl, qs)
    ∃ (run : List (Fin 6 → Word) × List (Fin 6 → Word) → State × Nat × Nat)
      (good : List (Fin 6 → Word) × List (Fin 6 → Word) → Prop),
      RandCps (w4Image w4 esc) regs4 s0 (run <$> prog) (w4BirthdayCap w4 maxDim) (w4BirthdayCap w4 maxDim) ∧
      (99 / 100 : ℝ≥0∞) ≤ Pr{let pq ← prog}[good pq] ∧
      ∀ pq ∈ support prog,
        let t := (run pq).1
        t.pc = pcAt IDX_W4_DONE_EXIT ∧
        ∃ w : Fin k → Int,
          W4OutputReady (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis t w ∧
          (good pq → HermiteShortVector gammaNum gammaDen basis w) :=
  blkW4_rand_birthday_core_at hs bp bw hkp hp hm1 hmk hwMu50 hgammaDen hfull hclean
    (fun prep' z1 z2 w hmem hnz hle_b0 hcellEq hle_v =>
      w4_collision_implies_hermite (by omega) ((hkp.trans hp).trans hs.maxDim_le) hm1 hmk hwMu50 bw.heBits_le hgammaDen
        basis bMat hfull hclean prep' cert hchk hck hcm hcβ hcb1 hcB hcE hcPref hcEps hT0 hd0Rhs hT0_le hcol_le
        z1 z2 w hmem hnz hle_b0 hcellEq hle_v)
    core0 prep0 hpc0

theorem blkW4_rand_birthday_fast_at {maxDim S a b p k mStar gammaNum gammaDen : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (bp : W4BabaiParams w4 esc) (bw : W4BirthdayWitness w4)
    (hkp : k ≤ p) (hp : p ≤ maxDim) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    (hwMu50 : 50 ≤ w4.wMuDigits) (hgammaDen : 0 < gammaDen)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    (hfull : Hex.GramSchmidt.Int.gramDet bMat k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl)
    (hclean : HasW4SlideCleanD bMat w4.w4SlideBeta w4.w4SlideB1)
    {pAlloc eAlloc : Fin mStar → Nat} {muInt : Fin mStar → Fin mStar → Int}
    (cert : W4FastPrefixCert) (hchk : checkW4FastPrefixCert cert = true)
    (hcm : cert.m = mStar)
    (hcβ : cert.β = w4.w4SlideBeta) (hcb1 : cert.b1 = w4.w4SlideB1)
    (hcB : cert.B = w4.bBits) (hcE : cert.E = w4.eBits)
    (hcPref : 512 ≤ cert.prefixSlackRhs) (hcEps : 1024 ≤ cert.epsNum)
    {T0 : ℝ} (hT0 : 0 < T0)
    (hd0Rhs : (cert.d0Rhs : ℝ) / (W4_SCALE : ℝ) ≤ 2 * Real.log T0)
    (hT0_le : T0 ^ 2 * (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2)
    (hcol_le : (((cert.dlMaxNum : ℝ) + (cert.dxMaxNum : ℝ) + 1) / (S_NAT : ℝ)) ^ 2 *
        (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2)
    {s0 : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core0 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s0
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (prep0 : W4PrepState w4 esc bMat mStar hm1 hmk w4Live w4Cells w4Words pAlloc eAlloc muInt)
    (hpc0 : s0.pc = pcAt IDX_W4_TABLE_FILL) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    let prog : ProbComp (List (Fin 6 → Word) × List (Fin 6 → Word)) := do
      let tbl ← (drawSeed6 w4.eBits).replicate (2 ^ w4.mLog2)
      let qs ← (drawSeed6 w4.eBits).replicate w4.tQueries
      pure (tbl, qs)
    ∃ (run : List (Fin 6 → Word) × List (Fin 6 → Word) → State × Nat × Nat)
      (good : List (Fin 6 → Word) × List (Fin 6 → Word) → Prop),
      RandCps (w4Image w4 esc) regs4 s0 (run <$> prog) (w4BirthdayCap w4 maxDim) (w4BirthdayCap w4 maxDim) ∧
      (99 / 100 : ℝ≥0∞) ≤ Pr{let pq ← prog}[good pq] ∧
      ∀ pq ∈ support prog,
        let t := (run pq).1
        t.pc = pcAt IDX_W4_DONE_EXIT ∧
        ∃ w : Fin k → Int,
          W4OutputReady (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis t w ∧
          (good pq → HermiteShortVector gammaNum gammaDen basis w) :=
  blkW4_rand_birthday_core_at hs bp bw hkp hp hm1 hmk hwMu50 hgammaDen hfull hclean
    (fun prep' z1 z2 w hmem hnz hle_b0 hcellEq hle_v =>
      w4_collision_implies_hermite_fast (by omega) ((hkp.trans hp).trans hs.maxDim_le) hm1 hmk hwMu50 bw.heBits_le hgammaDen
        basis bMat hfull hclean prep' cert hchk hcm hcβ hcb1 hcB hcE hcPref hcEps hT0 hd0Rhs hT0_le hcol_le
        z1 z2 w hmem hnz hle_b0 hcellEq hle_v)
    core0 prep0 hpc0

end HermiteSVP.W4.ExecutionRand

#print axioms HermiteSVP.W4.ExecutionRand.blkW4_query_at
#print axioms HermiteSVP.W4.ExecutionRand.blkW4_rand_birthday_at

#print axioms HermiteSVP.W4.ExecutionRand.blkW4_rand_birthday_fast_at
