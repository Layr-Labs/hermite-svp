import Submission.Bkz.BkzInsertExecution
import Submission.Bkz.BkzW2Blocks
import Submission.Bkz.BkzEnumExecution
import Submission.Bkz.BkzShiftedOnly
import Submission.BkzMath.BkzCertTable
import Submission.BkzMath.CohnElkiesBounds64
import Submission.CellRiscv64
import Submission.CellAbi64Return
import Submission.Vendor.HexLLLTheory.Reduction

/-!
# End-to-End RV64IM Coroutine Proof & Parametric `RiscvPrefixCertificate` (`ref-dim-256-99`, native `δ = 99/100`)

Composes the full primal-BKZ RV64IM coroutine on `bkzImage cfg` with ZERO edits to any of the
494 base `ref-dim-256-99` files:
1. **Pure Mathematical Bridges**:
   - `countedReachable_done_eq_lllNative`: bridges `CellOuter64`'s `CountedReachable` directly to
     `Hex.lllNative ... (99 / 100)` via `Hex.Internal.LLLState.lllLoop_fuel_sufficient`.
   - `euclidInsert_eq_euclideanInsert`: bridges `InsertExecution.euclidInsert pairFuel` directly to
     `HermiteSVP.Bkz.euclideanInsert`.
   - `initializer_one` & `controller_run_one`: proves `Initializer64` and `CellController64.run`
     preserve `.constant[1] = 1`.
   - `postInsert_bound_of_norm_le_unit0`: proves from `postInsertBoundCheck99Geom p k β (2 ^ 80) = true`
     BOTH `max 1 (sweepSum s |z| s) * B0 < 2 ^ 80` (`< 2 ^ (32 * 4)`) AND
     `TargetBounds.EntryBound (euclideanInsert sState.b pos stop z)` for ANY nonzero `z` with
     `blockClearedNorm z ≤ blockClearedNorm e_0`.
2. **Parametric ABI, Tight-Region Transport & Re-entry**:
   - `bkz_initial_phase_at`: `pcAt 0 → pcAt 2989 → pcAt 3562` (startup + `Initializer64` +
     `CellOuter64.native_run_at` + patched `2989 → 3562`) preserving `bkzPersist[0..3] = 0#64`.
   - `bkz_reenter_lll_at`: `pcAt 337 → pcAt 2989 → pcAt 3562` preserving all `BkzWord`s.
3. **Control Blocks `0..2` and `20..22`**:
   - `patch_2989_at`, `blk00_entry_first_at`, `blk00_entry_resume_at`, `blk01_posLoop_at`,
     `blk02_blockSetup_at`, `blk20_noImprove_at`, `blk21_tourEnd_at`, `blk22_exit_at`.
4. **Coroutine Induction & Parametric `RiscvPrefixCertificate`**:
   - Proves `bkz_posStep_at`, `bkz_tourPrefix_at`, `bkz_tour_at`, `bkz_tours_at`, `bkz_execute_at`,
     and `bkz_prefix_certificate` for ANY `(maxDim, cfg, cycleBound, spaceBound, gammaNum, gammaDen)`
     certified by `BkzCertTable` (`dim-20`, `dim-36`, `dim-64` `BKZ-8/16/20/24`, Wave-1B `dim-16..36`).
5. **Concrete `dim-20` `BKZ-20` (`T = 1`, `γ = 1201/500`) Instantiation**:
   - Exports `certificate_dim20_b20_t1` ready for `RiscvMain.lean` with exact `cycleBound` & `spaceBound`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz.W2Coroutine

open scoped BigOperators
open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll ControlLoop64 StraightExecution CellLayout64 CellHeap64 CellControl64
open HermiteSVP.Bkz HermiteSVP.Bkz.Transport HermiteSVP.Bkz.Encode HermiteSVP.Bkz.Layout
open HermiteSVP.Bkz.Program HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState
open HermiteSVP.Bkz.EnumWeights HermiteSVP.Bkz.EnumExecution HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.W2Blocks

/-! ## Section 1: Pure Mathematical Bridges -/

private theorem countedReachable_k_pos {n m : Nat} {basis : Hex.Matrix Int n m}
    {passes swaps k : Nat} {s : LLLBounds.NativeState n m}
    (h : LLLBounds.CountedReachable basis passes swaps k s) : 1 ≤ k := by
  cases h with
  | initial => exact le_rfl
  | advance _ _ _ _ => omega
  | swap _ _ _ _ => omega

private theorem lllLoop_at_n {n m : Nat} (s : Hex.Internal.LLLState n m) (δ : Rat)
    (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hn : 1 ≤ n) (fuel : Nat) :
    Hex.Internal.lllLoop s n δ hδ hδ' hn le_rfl fuel = s.b := by
  cases fuel with
  | zero => rfl
  | succ f =>
    unfold Hex.Internal.lllLoop
    simp only [↓reduceDIte]

private theorem countedReachable_eq_lllLoop {n m : Nat} {basis : Hex.Matrix Int n m}
    {passes swaps k : Nat} {s : LLLBounds.NativeState n m}
    (h : LLLBounds.CountedReachable basis passes swaps k s)
    (hn : 1 ≤ n) (fuel : Nat) (hfuel : passes ≤ fuel) :
    Hex.Internal.lllLoop (Lll.Core.initial basis) 1 (99 / 100) (by norm_num) (by norm_num) le_rfl hn fuel =
      Hex.Internal.lllLoop s k (99 / 100) (by norm_num) (by norm_num)
        (countedReachable_k_pos h) (h.inside hn) (fuel - passes) := by
  induction h with
  | initial =>
    simp only [Nat.sub_zero]
  | @advance s0 p0 sw0 kFin hpos before hcheck ih =>
    have hih := ih (by omega)
    rw [hih]
    have hsub : fuel - p0 = (fuel - (p0 + 1)) + 1 := by omega
    rw [hsub]
    conv_lhs => unfold Hex.Internal.lllLoop
    have hne : kFin.val ≠ n := Nat.ne_of_lt kFin.isLt
    rw [dite_eq_right hne]
    dsimp only
    have hcond : Int.ofNat ((99 : Rat) / 100).den *
        (Int.ofNat ((s0.sizeReduce kFin.val).d.get ⟨kFin.val + 1, Nat.succ_lt_succ kFin.isLt⟩) *
          Int.ofNat ((s0.sizeReduce kFin.val).d.get ⟨kFin.val - 1, by omega⟩) +
          ((s0.sizeReduce kFin.val).ν.getRow ⟨kFin.val, kFin.isLt⟩).get ⟨kFin.val - 1, by omega⟩ ^ 2) ≥
        ((99 : Rat) / 100).num *
          (Int.ofNat ((s0.sizeReduce kFin.val).d.get ⟨kFin.val, by omega⟩) ^ 2) := by
      norm_num
      simpa [LLLBounds.Lovasz, LLLBounds.D, LLLBounds.Nu, Fin.castSucc, Fin.castAdd, Fin.castLE,
        Fin.succ, Hex.GramSchmidt.prevRow] using hcheck
    rw [ite_eq_left hcond]
  | @swap s0 p0 sw0 kFin hpos before hcheck ih =>
    have hih := ih (by omega)
    rw [hih]
    have hsub : fuel - p0 = (fuel - (p0 + 1)) + 1 := by omega
    rw [hsub]
    conv_lhs => unfold Hex.Internal.lllLoop
    have hne : kFin.val ≠ n := Nat.ne_of_lt kFin.isLt
    rw [dite_eq_right hne]
    dsimp only
    have hcond : ¬ (Int.ofNat ((99 : Rat) / 100).den *
        (Int.ofNat ((s0.sizeReduce kFin.val).d.get ⟨kFin.val + 1, Nat.succ_lt_succ kFin.isLt⟩) *
          Int.ofNat ((s0.sizeReduce kFin.val).d.get ⟨kFin.val - 1, by omega⟩) +
          ((s0.sizeReduce kFin.val).ν.getRow ⟨kFin.val, kFin.isLt⟩).get ⟨kFin.val - 1, by omega⟩ ^ 2) ≥
        ((99 : Rat) / 100).num *
          (Int.ofNat ((s0.sizeReduce kFin.val).d.get ⟨kFin.val, by omega⟩) ^ 2)) := by
      norm_num
      simpa [LLLBounds.Lovasz, LLLBounds.D, LLLBounds.Nu, Fin.castSucc, Fin.castAdd, Fin.castLE,
        Fin.succ, Hex.GramSchmidt.prevRow] using hcheck
    rw [ite_eq_right hcond]

/-- Any terminal `CountedReachable` trace at `k = n` produces the exact basis `Hex.lllNative b (99/100)`. -/
theorem countedReachable_done_eq_lllNative {n : Nat} {basis : Hex.Matrix Int n n}
    {passes swaps : Nat} {state : LLLBounds.NativeState n n}
    (hn : 1 ≤ n) (hind : basis.independent)
    (h : LLLBounds.CountedReachable basis passes swaps n state) :
    state.b = Hex.lllNative basis (99 / 100) (by norm_num) (by norm_num) hn := by
  let F := max passes (Hex.Internal.lllFuel (Lll.Core.initial basis))
  have h1 := countedReachable_eq_lllLoop h hn F (Nat.le_max_left _ _)
  rw [lllLoop_at_n] at h1
  have h2 := Hex.Internal.LLLState.lllLoop_fuel_sufficient (Lll.Core.initial basis) (99 / 100)
    (by norm_num) (by norm_num) hn (HexLLLTheory.LLLState.ofBasis_valid basis) hind (fuel' := F)
    (Nat.le_max_right passes _)
  exact h1.symm.trans h2.symm

/-! ### Exact Agreement Between `InsertExecution.euclidInsert pairFuel` and `Bkz.euclideanInsert` -/

private theorem euclidPairStep_eq {k : Nat} (b : Hex.Matrix Int k k) (i j : Fin k) (a c : Nat) :
    InsertExecution.euclidPairStep b i j a c = euclideanPairStep b i j a c := rfl

private theorem euclidPairLoop_eq {k : Nat} (b : Hex.Matrix Int k k) (i j : Fin k) (a c fuel : Nat) :
    InsertExecution.euclidPairLoop b i j a c fuel = euclideanPairLoop b i j a c fuel := by
  induction fuel generalizing b a c with
  | zero => rfl
  | succ f ih =>
    unfold InsertExecution.euclidPairLoop euclideanPairLoop
    by_cases hc : c = 0
    · simp only [hc, ↓reduceIte]
    · simp only [hc, ↓reduceIte, euclidPairStep_eq]
      exact ih _ _ _

private theorem negateNegRowsAux_eq {k s : Nat} (start : Nat) (hstop : start + s ≤ k)
    (z : Fin s → Int) (m : Nat) (hm : m ≤ s) (b : Hex.Matrix Int k k) :
    InsertExecution.negateNegRowsAux start hstop z m hm b =
      negateNegRowsAux start hstop z m hm b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold InsertExecution.negateNegRowsAux negateNegRowsAux
    rw [ih (by omega)]

private theorem euclidSweep_eq {k s : Nat} (start : Nat) (hstop : start + s ≤ k)
    (j : Nat) (hj : j < s) (b : Hex.Matrix Int k k) (z : Fin s → Nat) :
    InsertExecution.euclidSweep start hstop pairFuel j hj b z =
      euclideanSweep start hstop j hj b z := by
  induction j generalizing b z with
  | zero => rfl
  | succ j ih =>
    unfold InsertExecution.euclidSweep euclideanSweep
    simp only [euclidPairLoop_eq]
    exact ih (by omega) _ _

theorem euclidInsert_eq_euclideanInsert {k : Nat} (b : Hex.Matrix Int k k) (start stop : Nat)
    (z : Fin (stop - start) → Int) :
    InsertExecution.euclidInsert pairFuel b start stop z = euclideanInsert b start stop z := by
  unfold InsertExecution.euclidInsert euclideanInsert
  split_ifs with h
  · dsimp only; rw [negateNegRowsAux_eq, euclidSweep_eq]; rfl
  · rfl

theorem pairFuel_cap_and_term {k : Nat} {s : Nat} (z : Fin s → Int)
    (hsum : InsertExecution.sweepSum s (InsertExecution.zAbs z) s < 2 ^ 60) :
    (∀ c ≤ InsertExecution.sweepSum s (InsertExecution.zAbs z) s, pairFuel c ≤ 122) ∧
    (∀ (M : Hex.Matrix Int k k) (i j : Fin k) (a c : Nat),
      c ≤ InsertExecution.sweepSum s (InsertExecution.zAbs z) s →
      (InsertExecution.euclidPairLoop M i j a c (pairFuel c)).2.2 = 0) := by
  refine ⟨fun c hc => ?_, fun M i j a c _ => ?_⟩
  · unfold pairFuel
    have hlt : c + 2 ≤ 2 ^ 61 := by omega
    have hclog : Nat.clog 2 (c + 2) ≤ 61 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hlt
    omega
  · unfold pairFuel
    apply InsertExecution.euclidPairLoop_terminates_of_pow M i j a c (Nat.clog 2 (c + 2))
    have hpow : c + 2 ≤ 2 ^ Nat.clog 2 (c + 2) := Nat.le_pow_clog (by decide : 1 < 2) (c + 2)
    omega

/-! ### Constant-1 Preservation Through `Initializer64` and `CellController64.run` -/

def constantOne : Cell := ⟨.constant, 1⟩

theorem initializer_one (values : CellHeap64.Heap) (n : Nat) :
    CellPlan64.executeCalls ((Initializer64.plan n).map CellPlan64.liftCall) values constantOne =
      values constantOne := by
  apply CellPlan64.executeCalls_frame
  intro call member
  obtain ⟨original, _, rfl⟩ := List.mem_map.mp member
  rw [CellPlan64.lift_target]
  have apart (cell : Initializer64.Cell) : constantOne ≠ cell.toLayout := by
    cases cell <;> simp [Initializer64.Cell.toLayout, constantOne]
  exact apart original.target

private theorem column_one (heap : CellHeap64.Heap) (n j : Nat) :
    CellReduction64.reducedColumn heap n j constantOne = heap constantOne := by
  unfold CellReduction64.reducedColumn
  split
  · rw [CellReduction64.takenPlan, CellPlan64.executeCalls_append,
      CellReduction64.update_frame _ n j constantOne (by simp [constantOne]) (by simp [constantOne]) (by simp [constantOne]),
      CellReduction64.quotient_frame _ j constantOne (by simp [constantOne]) (by simp [constantOne, CellReduction64.quotient])]
    exact CellReduction64.guard_frame heap j constantOne (by simp [constantOne])
  · exact CellReduction64.guard_frame heap j constantOne (by simp [constantOne])

private theorem columns_one (heap : CellHeap64.Heap) (n count : Nat) :
    CellReductionRow64.columns heap n count constantOne = heap constantOne := by
  induction count generalizing heap with
  | zero => rfl
  | succ count ih => rw [CellReductionRow64.columns_succ, ih, column_one]

private theorem phase_one (heap : CellHeap64.Heap) (n k : Nat) :
    CellReductionRow64.phase heap n k constantOne = heap constantOne := by
  rw [CellReductionRow64.phase, CellStaging64.commit_frame _ k n constantOne
    (by intros; simp [constantOne, CellStaging64.basis]) (by intros; simp [constantOne, CellStaging64.nu]), columns_one]
  exact CellStaging64.stage_frame heap k n constantOne (by simp [constantOne]) (by simp [constantOne])

private theorem lovasz_one (heap : CellHeap64.Heap) (k : Nat) :
    CellLovasz64.state heap k constantOne = heap constantOne :=
  CellLovasz64.frame heap k constantOne (by simp [constantOne])

private theorem swap_one (heap : CellHeap64.Heap) (n k : Nat) :
    CellSwap64.state heap n k constantOne = heap constantOne := by
  rw [CellSwap64.state_parts, CellPlan64.executeCall_frame _ _ constantOne (by simp [CellPlan64.Call.target, constantOne, CellSwap64.determinant])]
  rw [CellSwap64.tails_frame _ n k constantOne (by simp [constantOne]) (by simp [constantOne])
    (by simp [constantOne, CellSwap64.saved])]
  rw [CellSwap64.coordinates_frame _ .nu k (k - 1) constantOne (by simp [constantOne]) (by simp [constantOne]),
    CellSwap64.coordinates_frame _ .basis k n constantOne (by simp [constantOne]) (by simp [constantOne])]
  exact CellSwap64.prepare_frame heap k constantOne (by simp [constantOne]) (by simp [constantOne])

theorem controller_run_one (heap : CellHeap64.Heap) (n k fuel : Nat) :
    (CellController64.run heap n k fuel).1 constantOne = heap constantOne := by
  induction fuel generalizing heap k with
  | zero => rfl
  | succ f ih =>
    unfold CellController64.run
    by_cases hlt : k < n
    · simp only [hlt, ↓reduceIte]
      split_ifs
      · exact (ih _ _).trans ((swap_one _ n k).trans ((lovasz_one _ k).trans (phase_one heap n k)))
      · exact (ih _ _).trans ((lovasz_one _ k).trans (phase_one heap n k))
    · simp only [hlt, ↓reduceIte]

/-! ### General Post-Insertion `EntryBound` & `sweepSum * B0 < 2^80` for Any Optimal `z` -/

theorem postInsertBoundCheck99Geom_mono_p {p₁ p₂ k beta entryLimit : Nat}
    (hp : p₁ ≤ p₂) (h : postInsertBoundCheck99Geom p₂ k beta entryLimit = true) :
    postInsertBoundCheck99Geom p₁ k beta entryLimit = true := by
  unfold postInsertBoundCheck99Geom at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  have hbits : riscvDimensionEntryBits p₁ ≤ riscvDimensionEntryBits p₂ := by
    unfold riscvDimensionEntryBits
    have hq : p₁ ⌈/⌉ BASIS_DIMENSION_DIVISOR ≤ p₂ ⌈/⌉ BASIS_DIMENSION_DIVISOR :=
      (ceilDiv_le_iff_le_mul (by decide : 0 < BASIS_DIMENSION_DIVISOR)).mpr
        (hp.trans ((gc_mul_ceilDiv (by decide : 0 < BASIS_DIMENSION_DIVISOR)).le_u_l p₂))
    omega
  have hpow : (2 ^ riscvDimensionEntryBits p₁) ^ 2 ≤ (2 ^ riscvDimensionEntryBits p₂) ^ 2 :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hbits) 2
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) h

private theorem sweepSum_eq_sum_filter {s : Nat} (z : Fin s → Nat) :
    ∀ m ≤ s, InsertExecution.sweepSum s z m =
      ∑ u ∈ Finset.univ.filter (fun u : Fin s => u.val < m), z u
  | 0, _ => by simp [InsertExecution.sweepSum]
  | m + 1, hm => by
    unfold InsertExecution.sweepSum
    have hlt : m < s := by omega
    rw [dite_eq_left hlt, sweepSum_eq_sum_filter z m (by omega)]
    have hset : Finset.univ.filter (fun u : Fin s => u.val < m + 1) =
        insert ⟨m, hlt⟩ (Finset.univ.filter (fun u : Fin s => u.val < m)) := by
      ext u; simp [Fin.ext_iff]; omega
    have hnot : (⟨m, hlt⟩ : Fin s) ∉ Finset.univ.filter (fun u : Fin s => u.val < m) := by simp
    rw [hset, Finset.sum_insert hnot]
    omega

private theorem sweepSum_le_mul {s Z : Nat} (z : Fin s → Nat) (hz : ∀ u : Fin s, z u ≤ Z) :
    ∀ m ≤ s, InsertExecution.sweepSum s z m ≤ m * Z := by
  intro m hm
  induction m with
  | zero => simp [InsertExecution.sweepSum]
  | succ m ih =>
    unfold InsertExecution.sweepSum
    have hlt : m < s := by omega
    rw [dite_eq_left hlt]
    have h1 := ih (by omega)
    have h2 := hz ⟨m, hlt⟩
    have h3 : (m + 1) * Z = m * Z + Z := by ring
    omega

private theorem sweepSum_eq_sum_univ {s : Nat} (z : Fin s → Nat) :
    InsertExecution.sweepSum s z s = ∑ u : Fin s, z u := by
  rw [sweepSum_eq_sum_filter z s le_rfl]
  congr 1; ext u; simp

private theorem sum_geom_three_halves_eq :
    ∀ s : Nat, ∑ u : Fin s, (3 / 2 : ℝ) ^ (s - 1 - u.val) = 2 * ((3 / 2 : ℝ) ^ s - 1)
  | 0 => by simp
  | s + 1 => by
    rw [Fin.sum_univ_succ]
    have h0 : s + 1 - 1 - (0 : Fin (s + 1)).val = s := by simp
    have htail : (∑ x : Fin s, (3 / 2 : ℝ) ^ (s + 1 - 1 - x.succ.val)) =
        ∑ x : Fin s, (3 / 2 : ℝ) ^ (s - 1 - x.val) :=
      Finset.sum_congr rfl fun x _ => by congr 1; simp [Fin.val_succ]; omega
    rw [h0, htail, sum_geom_three_halves_eq s, pow_succ]
    ring

private theorem sum_geom_three_halves_le {s : Nat} (hs : 0 < s) :
    ∑ u : Fin s, (3 / 2 : ℝ) ^ (s - 1 - u.val) ≤ 3 * (3 / 2 : ℝ) ^ (s - 1) := by
  rw [sum_geom_three_halves_eq s]
  have hpow : (3 / 2 : ℝ) ^ s = (3 / 2 : ℝ) ^ (s - 1) * (3 / 2 : ℝ) := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
  rw [hpow]
  linarith

private theorem sweepSum_pos_of_ne_zero {s : Nat} {z : Fin s → Int} (hne : z ≠ 0) :
    1 ≤ InsertExecution.sweepSum s (InsertExecution.zAbs z) s := by
  have hex : ∃ u : Fin s, z u ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨u, hu⟩ := hex
  have h1 : 1 ≤ InsertExecution.zAbs z u := by unfold InsertExecution.zAbs; omega
  exact le_trans h1 (InsertExecution.le_sweepSum (InsertExecution.zAbs z) u)

/-- For ANY nonzero `z` with `blockClearedNorm sState pos stop z ≤ blockClearedNorm sState pos stop e_0`,
`postInsertBoundCheck99Geom p k beta (2 ^ 80) = true` simultaneously discharges:
1. `∃ B0, (∀ u, RowEntryLe sState.b ⟨pos + u, _⟩ B0) ∧ max 1 (sweepSum s |z| s) * B0 < 2 ^ 80`
   (which is strictly `< 2 ^ (32 * 4)` for `bkz_insert_and_reenter_at`!), AND
2. `TargetBounds.EntryBound (euclideanInsert sState.b pos stop z)` (`< 2 ^ 80`)! -/
theorem postInsert_bound_of_norm_le_unit0_gen {p k beta entryLimit : Nat}
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (sState : Hex.Internal.LLLState k k) (hvalid : sState.Valid) (hind : sState.b.independent)
    (hlattice : ∀ v : _root_.Vector Int k,
      Hex.Matrix.memLattice sState.b v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v)
    (hred : Hex.isLLLReduced sState.b (99 / 100) (1 / 2))
    (pos stop : Nat) (hpos : pos < stop) (hstop : stop ≤ k) (hlen : stop - pos ≤ beta)
    (z : Fin (stop - pos) → Int) (hz_ne : z ≠ 0)
    (hle_u0 : blockClearedNorm sState pos stop hstop z ≤
      blockClearedNorm sState pos stop hstop (blockUnit0 pos stop))
    (hcheck : postInsertBoundCheck99Geom p k beta entryLimit = true) :
    (∃ B0 : Nat,
      (∀ u : Fin (stop - pos), InsertExecution.RowEntryLe sState.b ⟨pos + u.val, by omega⟩ B0) ∧
      max 1 (InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs z) (stop - pos)) * B0 < entryLimit) ∧
    (∀ i j : Fin k, ((euclideanInsert sState.b pos stop z).row i)[j].natAbs < entryLimit) := by
  let sMax : Nat := min k beta
  have hs_le : stop - pos ≤ sMax := Nat.le_min.mpr ⟨by omega, hlen⟩
  obtain ⟨bits, hbits_def⟩ : ∃ bits : Nat, bits = riscvDimensionEntryBits p := ⟨_, rfl⟩
  have hcheck_lt :
      9 * 225 ^ (sMax - 1) * 50 ^ (k - 1) * k * (2 ^ bits) ^ 2 <
        74 ^ (sMax - 1) * 37 ^ (k - 1) * (entryLimit) ^ 2 := by
    rw [hbits_def]; simpa [postInsertBoundCheck99Geom, sMax] using hcheck
  -- Tight geometric-series L1 bound `∑ |z u| ≤ L1 := √(9 * 225^(sMax-1) / 74^(sMax-1))`
  obtain ⟨L1, hL1_def⟩ : ∃ L1 : Nat, L1 = Nat.sqrt (9 * 225 ^ (sMax - 1) / 74 ^ (sMax - 1)) := ⟨_, rfl⟩
  have hL1_sq : L1 ^ 2 * 74 ^ (sMax - 1) ≤ 9 * 225 ^ (sMax - 1) := by
    have h1 : L1 * L1 ≤ 9 * 225 ^ (sMax - 1) / 74 ^ (sMax - 1) := by rw [hL1_def]; exact Nat.sqrt_le _
    rw [pow_two]
    exact (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < 74) _)).mp h1
  have hL1_bound : (∑ u : Fin (stop - pos), (z u).natAbs) ≤ L1 := by
    have hsuf_le : suffixClearedNorm sState pos stop hstop 0 z ≤
        blockWeight sState pos stop hstop ⟨0, by omega⟩ *
          (blockD1 sState pos stop hstop ⟨0, by omega⟩) ^ 2 := by
      have h0 : suffixClearedNorm sState pos stop hstop 0 z = blockClearedNorm sState pos stop hstop z := by
        unfold suffixClearedNorm blockClearedNorm
        congr 1; ext t; simp
      rw [h0]
      exact hle_u0.trans_eq (blockClearedNorm_unit0 sState pos stop hpos hstop)
    have hsum_real : ((∑ u : Fin (stop - pos), (z u).natAbs : Nat) : ℝ) ≤
        3 * (3 / 2 : ℝ) ^ (stop - pos - 1) * Real.sqrt ((((50 / 37 : Rat) : ℝ)) ^ (stop - pos - 1)) := by
      have hcast : ((∑ u : Fin (stop - pos), (z u).natAbs : Nat) : ℝ) =
          ∑ u : Fin (stop - pos), |(z u : ℝ)| := by
        push_cast
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [hcast]
      have hterm : ∀ u : Fin (stop - pos),
          |(z u : ℝ)| ≤ (3 / 2 : ℝ) ^ (stop - pos - 1 - u.val) *
            Real.sqrt ((((50 / 37 : Rat) : ℝ)) ^ (stop - pos - 1)) := by
        intro u
        have hcb := suffix_coord_bound sState hvalid hind (δ := 99 / 100) (by norm_num) (by norm_num)
          hred pos stop hpos hstop 0 z hsuf_le u (Nat.zero_le _)
        have hα_eq : (((1 : Rat) / ((99 : Rat) / 100 - 1 / 4) : Rat) : ℝ) = ((50 / 37 : Rat) : ℝ) := by norm_num
        rwa [hα_eq] at hcb
      calc ∑ u : Fin (stop - pos), |(z u : ℝ)|
          ≤ ∑ u : Fin (stop - pos), (3 / 2 : ℝ) ^ (stop - pos - 1 - u.val) *
              Real.sqrt ((((50 / 37 : Rat) : ℝ)) ^ (stop - pos - 1)) :=
            Finset.sum_le_sum fun u _ => hterm u
        _ = (∑ u : Fin (stop - pos), (3 / 2 : ℝ) ^ (stop - pos - 1 - u.val)) *
              Real.sqrt ((((50 / 37 : Rat) : ℝ)) ^ (stop - pos - 1)) := by
            rw [← Finset.sum_mul]
        _ ≤ (3 * (3 / 2 : ℝ) ^ (stop - pos - 1)) *
              Real.sqrt ((((50 / 37 : Rat) : ℝ)) ^ (stop - pos - 1)) :=
            mul_le_mul_of_nonneg_right (sum_geom_three_halves_le (by omega)) (Real.sqrt_nonneg _)
    have hsq_real : ((∑ u : Fin (stop - pos), (z u).natAbs : Nat) : ℝ) ^ 2 ≤
        9 * (225 / 74 : ℝ) ^ (sMax - 1) := by
      have h1 : ((∑ u : Fin (stop - pos), (z u).natAbs : Nat) : ℝ) ^ 2 ≤
          (3 * (3 / 2 : ℝ) ^ (stop - pos - 1) * Real.sqrt ((((50 / 37 : Rat) : ℝ)) ^ (stop - pos - 1))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsum_real 2
      have h2 :
          (3 * (3 / 2 : ℝ) ^ (stop - pos - 1) * Real.sqrt ((((50 / 37 : Rat) : ℝ)) ^ (stop - pos - 1))) ^ 2 =
            9 * (225 / 74 : ℝ) ^ (stop - pos - 1) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (stop - pos - 1) 2,
          pow_mul, mul_assoc, ← mul_pow]
        norm_num
      have h3 : 9 * (225 / 74 : ℝ) ^ (stop - pos - 1) ≤ 9 * (225 / 74 : ℝ) ^ (sMax - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
      exact (h1.trans_eq h2).trans h3
    have hmul_real :
        (((∑ u : Fin (stop - pos), (z u).natAbs) ^ 2 * 74 ^ (sMax - 1) : Nat) : ℝ) ≤
          ((9 * 225 ^ (sMax - 1) : Nat) : ℝ) := by
      have hden : (0 : ℝ) < (74 : ℝ) ^ (sMax - 1) := by positivity
      have h := mul_le_mul_of_nonneg_right hsq_real hden.le
      rw [div_pow, mul_assoc, div_mul_cancel₀ _ hden.ne'] at h
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
    have hmul_nat : (∑ u : Fin (stop - pos), (z u).natAbs) ^ 2 * 74 ^ (sMax - 1) ≤
        9 * 225 ^ (sMax - 1) := by exact_mod_cast hmul_real
    have hdiv_nat : (∑ u : Fin (stop - pos), (z u).natAbs) * (∑ u : Fin (stop - pos), (z u).natAbs) ≤
        9 * 225 ^ (sMax - 1) / 74 ^ (sMax - 1) := by
      rw [← pow_two]
      exact (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < 74) _)).mpr hmul_nat
    rw [hL1_def]; exact Nat.le_sqrt.mpr hdiv_nat
  -- Row-norm bound `M` on `sState.b`
  have hind0 := bkzFromBasis_independent basis hinput.1
  have hA₀_raw := inputBasis_rowNorm_le basis hinput
  obtain ⟨A₀, hA₀_def⟩ : ∃ A₀ : Int, A₀ = (k : Int) * ((2 : Int) ^ bits) ^ 2 := ⟨_, rfl⟩
  have hA₀ : ∀ r : Fin k, bkzRowNorm (bkzFromBasis basis) r ≤ A₀ := fun r => by
    rw [hA₀_def, hbits_def]; exact hA₀_raw r
  obtain ⟨M, hM_def⟩ : ∃ M : Int, M = ((50 : Int) ^ (k - 1) * A₀) / (37 : Int) ^ (k - 1) := ⟨_, rfl⟩
  have h37_pos : (0 : Int) < (37 : Int) ^ (k - 1) := by positivity
  have hM : ∀ r : Fin k, bkzRowNorm sState.b r ≤ M := fun r => by
    rw [hM_def]
    exact Int.le_ediv_of_mul_le h37_pos
      (lll_reduced_rowNorm_mul_le_99_100 (bkzFromBasis basis) sState.b hind0 hlattice A₀ hA₀ hred r)
  have hM_nn : 0 ≤ M := (bkzRowNorm_nonneg sState.b ⟨0, by omega⟩).trans (hM ⟨0, by omega⟩)
  have hM_mul : M * (37 : Int) ^ (k - 1) ≤ (50 : Int) ^ (k - 1) * A₀ := by
    rw [hM_def]; exact Int.ediv_mul_le _ h37_pos.ne'
  -- Helper: any integer `e` with `e^2 ≤ L1^2 * M` has `e < entryLimit`.
  have hsq_bound_lt : ∀ (e : Nat), (e : Int) ^ 2 ≤ (L1 : Int) ^ 2 * M → e < entryLimit := by
    intro e he
    have he_mul_int : (e : Int) ^ 2 * (37 : Int) ^ (k - 1) ≤
        (L1 : Int) ^ 2 * ((50 : Int) ^ (k - 1) * A₀) := by
      calc (e : Int) ^ 2 * (37 : Int) ^ (k - 1)
          ≤ (L1 : Int) ^ 2 * M * (37 : Int) ^ (k - 1) :=
            mul_le_mul_of_nonneg_right he h37_pos.le
        _ = (L1 : Int) ^ 2 * (M * (37 : Int) ^ (k - 1)) := by ring
        _ ≤ (L1 : Int) ^ 2 * ((50 : Int) ^ (k - 1) * A₀) :=
            mul_le_mul_of_nonneg_left hM_mul (sq_nonneg _)
    have hentry_nat : e ^ 2 * 37 ^ (k - 1) ≤ L1 ^ 2 * (50 ^ (k - 1) * (k * (2 ^ bits) ^ 2)) := by
      have hcast : ((e ^ 2 * 37 ^ (k - 1) : Nat) : Int) ≤
          (((L1 ^ 2 * (50 ^ (k - 1) * (k * (2 ^ bits) ^ 2)) : Nat) : Int)) := by
        push_cast; rw [← hA₀_def]; exact he_mul_int
      exact_mod_cast hcast
    have hmul_lt : e ^ 2 * (74 ^ (sMax - 1) * 37 ^ (k - 1)) < (entryLimit) ^ 2 * (74 ^ (sMax - 1) * 37 ^ (k - 1)) := by
      calc e ^ 2 * (74 ^ (sMax - 1) * 37 ^ (k - 1))
          = (e ^ 2 * 37 ^ (k - 1)) * 74 ^ (sMax - 1) := by ring
        _ ≤ (L1 ^ 2 * (50 ^ (k - 1) * (k * (2 ^ bits) ^ 2))) * 74 ^ (sMax - 1) :=
            Nat.mul_le_mul_right _ hentry_nat
        _ = (L1 ^ 2 * 74 ^ (sMax - 1)) * 50 ^ (k - 1) * k * (2 ^ bits) ^ 2 := by ring
        _ ≤ (9 * 225 ^ (sMax - 1)) * 50 ^ (k - 1) * k * (2 ^ bits) ^ 2 := by gcongr
        _ < 74 ^ (sMax - 1) * 37 ^ (k - 1) * (entryLimit) ^ 2 := hcheck_lt
        _ = (entryLimit) ^ 2 * (74 ^ (sMax - 1) * 37 ^ (k - 1)) := by ring
    have hsq_lt : e ^ 2 < (entryLimit) ^ 2 := Nat.lt_of_mul_lt_mul_right hmul_lt
    by_contra hnot
    have hge : entryLimit ≤ e := Nat.le_of_not_lt hnot
    have := Nat.pow_le_pow_left hge 2
    omega
  constructor
  · -- Part 1: `B0 := Nat.sqrt M.toNat`
    obtain ⟨B0, hB0_def⟩ : ∃ B0 : Nat, B0 = Nat.sqrt M.toNat := ⟨_, rfl⟩
    refine ⟨B0, ?_, ?_⟩
    · intro u col
      let e := (sState.b.row ⟨pos + u.val, by omega⟩)[col]
      have hsq : e ^ 2 ≤ M :=
        (Finset.single_le_sum (f := fun c : Fin k => (sState.b.row ⟨pos + u.val, by omega⟩)[c] ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ col)).trans (hM ⟨pos + u.val, by omega⟩)
      have hnat : e.natAbs * e.natAbs ≤ M.toNat := by
        have h1 : (e.natAbs : Int) ^ 2 ≤ (M.toNat : Int) := by
          rw [Int.natAbs_sq, Int.toNat_of_nonneg hM_nn]; exact hsq
        have h2 : ((e.natAbs * e.natAbs : Nat) : Int) ≤ (M.toNat : Int) := by
          simpa only [Nat.cast_mul, pow_two] using h1
        exact Int.ofNat_le.mp h2
      rw [hB0_def]; exact Nat.le_sqrt.mpr hnat
    · have hsum_pos := sweepSum_pos_of_ne_zero hz_ne
      have hmax_eq : max 1 (InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs z) (stop - pos)) =
          InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs z) (stop - pos) :=
        Nat.max_eq_right hsum_pos
      rw [hmax_eq]
      apply hsq_bound_lt
      have hsum_le : InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs z) (stop - pos) ≤ L1 := by
        rw [sweepSum_eq_sum_univ]
        simpa [InsertExecution.zAbs] using hL1_bound
      have hB0_sq : (B0 : Int) ^ 2 ≤ M := by
        have h1 : B0 * B0 ≤ M.toNat := by rw [hB0_def]; exact Nat.sqrt_le _
        have hcast : ((B0 * B0 : Nat) : Int) ≤ (M.toNat : Int) := by exact_mod_cast h1
        rw [Int.toNat_of_nonneg hM_nn] at hcast
        simpa only [Nat.cast_mul, pow_two] using hcast
      have hsum_int : ((InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs z) (stop - pos) : Nat) : Int) ^ 2 ≤
          (L1 : Int) ^ 2 := by
        exact_mod_cast Nat.pow_le_pow_left hsum_le 2
      push_cast
      rw [mul_pow]
      exact mul_le_mul hsum_int hB0_sq (sq_nonneg _) (sq_nonneg _)
  · -- Part 2: uniform entry bound `< entryLimit`
    intro i j
    have hins_norm := euclideanInsert_rowNorm_bound_l1 sState.b pos stop hpos hstop z hz_ne L1 hL1_bound M hM i
    have hentry_sq : ((euclideanInsert sState.b pos stop z).row i)[j] ^ 2 ≤
        bkzRowNorm (euclideanInsert sState.b pos stop z) i :=
      Finset.single_le_sum (f := fun col : Fin k => ((euclideanInsert sState.b pos stop z).row i)[col] ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have hnat_sq : ((((euclideanInsert sState.b pos stop z).row i)[j].natAbs : Nat) : Int) ^ 2 ≤
        (L1 : Int) ^ 2 * M := by
      rw [Int.natAbs_sq]
      exact hentry_sq.trans hins_norm
    exact hsq_bound_lt _ hnat_sq

/-! ## Section 2: Parametric ABI, Space Layout, Initial Memory, and Transport Setup -/

def bkzHeap (p k a b : Nat) : Nat :=
  riscvDimensionOutputBase p k + outputBytes p k a b

def bkzExtRegs (cfg : BkzConfig) (p k S a b : Nat) : MemoryRegions :=
  dimensionRegions p k (bkzImage cfg) S a b

theorem bkzHeap_aligned (p k a b : Nat) : bkzHeap p k a b % 8 = 0 := by
  unfold bkzHeap riscvDimensionOutputBase inputBytes outputBytes DIMENSION_INPUT_BASE
  rw [Nat.mul_assoc 8 k (outputLimbs p a b)]
  omega

theorem outputLimbs_pos (p a b : Nat) : 1 ≤ outputLimbs p a b := by
  by_contra h
  have h0 : outputLimbs p a b ≤ 0 := by omega
  unfold outputLimbs at h0
  have hle := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).mp h0
  simp [SIGN_BIT_COUNT] at hle

theorem outputLimbs_mono_p {p₁ p₂ a b : Nat} (hp : p₁ ≤ p₂) :
    outputLimbs p₁ a b ≤ outputLimbs p₂ a b := by
  unfold outputLimbs
  have hbits : riscvDimensionEntryBits p₁ ≤ riscvDimensionEntryBits p₂ := by
    unfold riscvDimensionEntryBits
    have hq : p₁ ⌈/⌉ BASIS_DIMENSION_DIVISOR ≤ p₂ ⌈/⌉ BASIS_DIMENSION_DIVISOR :=
      (ceilDiv_le_iff_le_mul (by decide : 0 < BASIS_DIMENSION_DIVISOR)).mpr
        (hp.trans ((gc_mul_ceilDiv (by decide : 0 < BASIS_DIMENSION_DIVISOR)).le_u_l p₂))
    omega
  exact (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).mpr
    (le_trans (by omega) ((gc_mul_ceilDiv (by decide : 0 < WORD_BITS)).le_u_l _))

theorem inputLimbs_mono_p {p₁ p₂ : Nat} (hp : p₁ ≤ p₂) : inputLimbs p₁ ≤ inputLimbs p₂ := by
  unfold inputLimbs
  have hbits : riscvDimensionEntryBits p₁ ≤ riscvDimensionEntryBits p₂ := by
    unfold riscvDimensionEntryBits
    have hq : p₁ ⌈/⌉ BASIS_DIMENSION_DIVISOR ≤ p₂ ⌈/⌉ BASIS_DIMENSION_DIVISOR :=
      (ceilDiv_le_iff_le_mul (by decide : 0 < BASIS_DIMENSION_DIVISOR)).mpr
        (hp.trans ((gc_mul_ceilDiv (by decide : 0 < BASIS_DIMENSION_DIVISOR)).le_u_l p₂))
    omega
  exact (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).mpr
    (le_trans (by omega) ((gc_mul_ceilDiv (by decide : 0 < WORD_BITS)).le_u_l _))

theorem fixedSpaceBits_mono (cfg : BkzConfig) {p k maxDim a b : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim) :
    fixedSpaceBits p k (bkzImage cfg) a b ≤ fixedSpaceBits maxDim maxDim (bkzImage cfg) a b := by
  unfold fixedSpaceBits inputBytes outputBytes
  have hkm : k ≤ maxDim := hkp.trans hp
  have hin : k * k * inputLimbs p ≤ maxDim * maxDim * inputLimbs maxDim :=
    Nat.mul_le_mul (Nat.mul_le_mul hkm hkm) (inputLimbs_mono_p hp)
  have hout : k * outputLimbs p a b ≤ maxDim * outputLimbs maxDim a b :=
    Nat.mul_le_mul hkm (outputLimbs_mono_p hp)
  rw [Nat.mul_assoc 8 k, Nat.mul_assoc 8 maxDim]
  omega

/-- Bundled space/ABI soundness condition for any `(maxDim, cfg, S, a, b)`. -/
structure BkzSpaceOk (maxDim : Nat) (cfg : BkzConfig) (S a b : Nat) : Prop where
  maxDim_le : maxDim ≤ 64
  dim_le_cfg : maxDim ≤ cfg.maxDim
  cfg_valid : cfg.valid
  outLimbs_le : outputLimbs maxDim a b ≤ 9
  space_ge : fixedSpaceBits maxDim maxDim (bkzImage cfg) a b + 8 * totalScratchBytes cfg + 8 ≤ S
  space_lt : S < 2 ^ 60

theorem BkzSpaceOk.layout_facts {maxDim S a b : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b) {p k : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim) :
    fixedSpaceBits p k (bkzImage cfg) a b ≤ S ∧
    totalScratchBytes cfg ≤ (bkzExtRegs cfg p k S a b).scratch.2 ∧
    bkzHeap p k a b + (bkzExtRegs cfg p k S a b).scratch.2 ≤ 2 ^ 64 ∧
    bkzHeap p k a b + totalScratchBytes cfg ≤ 2 ^ 64 ∧
    bkzHeap p k a b + scratchBytes ≤ 2 ^ 64 := by
  have hfix := fixedSpaceBits_mono cfg (a := a) (b := b) hkp hp
  have hge := hs.space_ge
  have hlt := hs.space_lt
  have hsc_le := scratchBytes_le_total cfg
  have hp256 : p ≤ 256 := (hp.trans hs.maxDim_le).trans (by decide)
  have hk256 : k ≤ 256 := hkp.trans hp256
  have hin_le : inputLimbs p ≤ 2 := (CellAbi64.widths p hp256).2.1
  have hout_le : outputLimbs p a b ≤ 9 := (outputLimbs_mono_p hp).trans hs.outLimbs_le
  have hkk : k * k * inputLimbs p ≤ 256 * 256 * 2 :=
    Nat.mul_le_mul (Nat.mul_le_mul hk256 hk256) hin_le
  have hko : k * outputLimbs p a b ≤ 256 * 9 := Nat.mul_le_mul hk256 hout_le
  have hsc_lt := totalScratchBytes_lt_33 hs.cfg_valid
  have hscratch_ge : totalScratchBytes cfg ≤ (bkzExtRegs cfg p k S a b).scratch.2 := by
    unfold bkzExtRegs dimensionRegions; dsimp only; omega
  have hheap_lt : bkzHeap p k a b < 2 ^ 40 := by
    unfold bkzHeap riscvDimensionOutputBase inputBytes outputBytes DIMENSION_INPUT_BASE
    rw [Nat.mul_assoc 8 k (outputLimbs p a b)]
    omega
  have hreg_lt : (bkzExtRegs cfg p k S a b).scratch.2 ≤ S / 8 := by
    unfold bkzExtRegs dimensionRegions; dsimp only; omega
  refine ⟨by omega, hscratch_ge, by omega, by omega, by omega⟩

theorem BkzSpaceOk.dimensionLayoutValid {maxDim S a b : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b) {p k : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim) :
    DimensionLayoutValid p k (bkzImage cfg) S a b := by
  have hf := hs.layout_facts hkp hp
  have hdb : dataBase (bkzImage cfg) = 2 ^ 64 := by unfold dataBase; rw [(bkzImage_patched cfg).data_empty]; rfl
  refine ⟨by rw [bkzImage_byteSize]; decide, hf.1, ?_⟩
  rw [hdb]
  exact hf.2.2.1

theorem BkzSpaceOk.tightRegions_sub {maxDim S a b : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b) {p k : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim) :
    RegionsSub (tightRegions p k a b) (bkzExtRegs cfg p k S a b) := by
  have hf := hs.layout_facts hkp hp
  have hsc := scratchBytes_le_total cfg
  have hge : totalScratchBytes cfg ≤ (dimensionRegions p k (bkzImage cfg) S a b).scratch.2 := hf.2.1
  exact Transport.tightRegions_sub (by omega)

theorem BkzSpaceOk.access {maxDim S a b : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b) {p k : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim) :
    BkzAccess cfg (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) (bkzHeap p k a b) := by
  have hf := hs.layout_facts hkp hp
  exact bkzAccess_of_regions (bkzHeap_aligned p k a b) hf.2.2.2.1 ⟨le_rfl, Nat.add_le_add_left hf.2.1 _⟩

theorem BkzSpaceOk.tight_ports {maxDim S a b : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b) {p k : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim) :
    CellPorts64.Access CellImage64.image (some (tightRegions p k a b)) (bkzHeap p k a b) := by
  have hf := hs.layout_facts hkp hp
  refine ⟨bkzHeap_aligned p k a b, fun offset hlt hmod => ?_⟩
  have hbound : bkzHeap p k a b + offset < 2 ^ 64 := by omega
  have hroom : bkzHeap p k a b + offset + 8 ≤ 2 ^ 64 := by
    have : scratchBytes % 8 = 0 := by decide
    omega
  have hcont : regionContains (tightRegions p k a b).scratch (bkzHeap p k a b + offset) 8 = true := by
    apply decide_eq_true
    change bkzHeap p k a b ≤ bkzHeap p k a b + offset ∧
      bkzHeap p k a b + offset + 8 ≤ bkzHeap p k a b + scratchBytes
    have : scratchBytes % 8 = 0 := by decide
    omega
  have hval := CellAbi64.aligned_valid (bkzHeap p k a b + offset) hroom (by have := bkzHeap_aligned p k a b; omega)
  refine ⟨?_, ?_, hval⟩
  all_goals
    simp only [MemoryCopy.allows, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound, MemoryRegions.permits,
      hcont, Bool.or_true, Bool.true_or]

theorem BkzSpaceOk.input_data {maxDim S a b : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b) {p k : Nat} (basis : Basis k)
    (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ maxDim) :
    CellStartup64.Data (some (tightRegions p k a b))
      (riscvDimensionInitial p (bkzImage cfg) basis S a b)
      (bkzHeap p k a b) DIMENSION_INPUT_BASE k (inputLimbs p) := by
  have hp256 : p ≤ 256 := (hp.trans hs.maxDim_le).trans (by decide)
  have hk256 : k ≤ 256 := hkp.trans hp256
  have hw := CellAbi64.widths p hp256
  have hf := hs.layout_facts hkp hp
  have hbase_eq : riscvDimensionOutputBase p k = DIMENSION_INPUT_BASE + 8 + 8 * k * k * inputLimbs p := by
    unfold riscvDimensionOutputBase inputBytes; ring
  refine ⟨rfl, rfl, rfl, rfl, hk0, hk256, hf.2.2.2.2, hs.tight_ports hkp hp,
    hw.1, hw.2.1, by rw [← hbase_eq]; exact Nat.le_add_right _ _, by rw [← hbase_eq]; rfl, ?_, ?_⟩
  · intro i hi j hj l hl
    have hoff := CellAbi64.input_offset k i j hi hj
    have hlim := Nat.mul_le_mul_right (inputLimbs p) (show k * j + i + 1 ≤ k * k by omega)
    rw [Nat.add_mul, Nat.one_mul] at hlim
    let addr := DIMENSION_INPUT_BASE + 8 * (1 + (k * j + i) * inputLimbs p + l)
    have hin : DIMENSION_INPUT_BASE ≤ addr ∧ addr + 8 ≤ DIMENSION_INPUT_BASE + inputBytes p k := by
      unfold addr inputBytes; omega
    have hlt : addr < 2 ^ 64 := by
      have : DIMENSION_INPUT_BASE + inputBytes p k ≤ bkzHeap p k a b := Nat.le_add_right _ _
      omega
    have hval := CellAbi64.aligned_valid addr (by
      have : DIMENSION_INPUT_BASE + inputBytes p k ≤ bkzHeap p k a b := Nat.le_add_right _ _
      omega) (by simp [addr, DIMENSION_INPUT_BASE, Nat.add_mod])
    have hcont : regionContains (tightRegions p k a b).input addr 8 = true := decide_eq_true hin
    change NormalizedQuotientSafety.Read CellImage64.image (some (tightRegions p k a b)) (BitVec.ofNat 64 addr)
    refine ⟨?_, hval⟩
    simp only [MemoryCopy.allows, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, MemoryRegions.permits, hcont, Bool.true_or]
  · intro i hi j hj l hl
    have hoff := CellAbi64.input_offset k i j hi hj
    have hlim := Nat.mul_le_mul_right (inputLimbs p) (show k * j + i + 1 ≤ k * k by omega)
    rw [Nat.add_mul, Nat.one_mul] at hlim
    let addr := DIMENSION_INPUT_BASE + 8 * (1 + (k * j + i) * inputLimbs p + l)
    have hin : addr + 8 ≤ DIMENSION_INPUT_BASE + inputBytes p k := by unfold addr inputBytes; omega
    have hle : DIMENSION_INPUT_BASE + inputBytes p k ≤ bkzHeap p k a b := Nat.le_add_right _ _
    have hlt : addr < 2 ^ 64 := by omega
    change CellIo64.External (bkzHeap p k a b) (BitVec.ofNat 64 addr)
    apply Or.inl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega

theorem BkzSpaceOk.output_data {maxDim S a b : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b) {p k : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim)
    (s : State)
    (h29 : s.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b))
    (h30 : s.getReg .x30 = BitVec.ofNat 64 k)
    (hdest : s.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k))
    (hdim : s.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k) :
    CellIo64.Loops.OutputData CellImage64.image (some (tightRegions p k a b)) s
      (bkzHeap p k a b) (riscvDimensionOutputBase p k) k (outputLimbs p a b) := by
  have hp256 : p ≤ 256 := (hp.trans hs.maxDim_le).trans (by decide)
  have hk256 : k ≤ 256 := hkp.trans hp256
  have hf := hs.layout_facts hkp hp
  have hout_pos : 0 < outputLimbs p a b := outputLimbs_pos p a b
  have hout_le : outputLimbs p a b ≤ 9 := (outputLimbs_mono_p hp).trans hs.outLimbs_le
  have hgeom : bkzHeap p k a b = riscvDimensionOutputBase p k + 8 * (k * outputLimbs p a b) := by
    unfold bkzHeap outputBytes; ring
  have hbase_al : riscvDimensionOutputBase p k % 8 = 0 := CellAbi64.output_aligned p k
  refine ⟨hk256, h29, h30, hdest, hdim, hf.2.2.2.2, hout_pos, hout_le, hgeom, hs.tight_ports hkp hp, ?_, ?_⟩
  · intro j hj
    let addr := riscvDimensionOutputBase p k + 8 * j
    have hlt : addr < 2 ^ 64 := by omega
    have hcont : regionContains (tightRegions p k a b).output addr 8 = true := by
      apply decide_eq_true
      change riscvDimensionOutputBase p k ≤ addr ∧ addr + 8 ≤ riscvDimensionOutputBase p k + outputBytes p k a b
      unfold outputBytes addr; rw [Nat.mul_assoc]; omega
    have hval := CellAbi64.aligned_valid addr (by omega) (by simp [addr, hbase_al, Nat.add_mod])
    change Digit32OutputWord.Write CellImage64.image (some (tightRegions p k a b)) (BitVec.ofNat 64 addr)
    refine ⟨?_, hval⟩
    simp only [MemoryCopy.allows, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, MemoryRegions.permits,
      hcont, Bool.or_true, Bool.true_or]
  · intro j hj
    let addr := riscvDimensionOutputBase p k + 8 * j
    have hlt : addr < 2 ^ 64 := by omega
    apply Or.inl
    change (BitVec.ofNat 64 addr).toNat < bkzHeap p k a b
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega

theorem bkz_loaded_stores {maxDim S a b : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b) {p k : Nat} (basis : Basis k)
    (hkp : k ≤ p) (hp : p ≤ maxDim) (hinput : RiscvDimensionInput p basis) :
    Initializer64.StoresBasis
      (CellPlan64.project (CellStartup64.loadedValues
        (riscvDimensionInitial p (bkzImage cfg) basis S a b) DIMENSION_INPUT_BASE k (inputLimbs p)))
      (bkzFromBasis basis) := by
  have hp256 : p ≤ 256 := (hp.trans hs.maxDim_le).trans (by decide)
  have hk256 : k ≤ 256 := hkp.trans hp256
  rw [show bkzFromBasis basis = LLLInputBasis.fromBasis basis from rfl]
  refine CellIo64.inputRows_encoded_stores
    (riscvDimensionInitial p (bkzImage cfg) basis S a b) DIMENSION_INPUT_BASE (inputLimbs p)
    CellStartup64.initialValues hk256 _ ?_ (CellAbi64.widths p hp256).1 ?_
  · intro i j l hl
    have hread := dimensionInitial_limb (by omega : p ≤ 1024) hkp (bkzImage cfg) basis S a b j i l hl
    simpa only [CellIo64.inputWideAddress, LLLInputBasis.entry_fromBasis, Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc] using hread
  · intro i j
    rw [LLLInputBasis.entry_fromBasis]
    have hwidth : riscvDimensionEntryBits p + 1 ≤ 64 * inputLimbs p :=
      (gc_mul_ceilDiv (by decide : 0 < WORD_BITS)).le_u_l _
    have hval := (hinput.2 j i).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show riscvDimensionEntryBits p ≤ 64 * inputLimbs p - 1 by omega))
    have hab : |basis j i| < (2 : Int) ^ (64 * inputLimbs p - 1) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hval
    exact ⟨(abs_lt.mp hab).1.le, (abs_lt.mp hab).2⟩

theorem bkz_initial_words_zero {maxDim S a b : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b) {p k : Nat} (basis : Basis k)
    (hkp : k ≤ p) (hp : p ≤ maxDim) :
    ∀ w : BkzWord, w.placed cfg →
      (riscvDimensionInitial p (bkzImage cfg) basis S a b).getMem (w.address cfg (bkzHeap p k a b)) = 0#64 := by
  intro w hw
  have hf := hs.layout_facts hkp hp
  have hnat := w.address_nat cfg (bkzHeap p k a b) hw hf.2.2.2.1
  have hwb := w.bounds cfg hw
  have hdb : dataBase (bkzImage cfg) = 2 ^ 64 := by unfold dataBase; rw [(bkzImage_patched cfg).data_empty]; rfl
  have hge_out : riscvDimensionOutputBase p k ≤ (w.address cfg (bkzHeap p k a b)).toNat := by
    rw [hnat]; unfold bkzHeap; omega
  have hlt_data : (w.address cfg (bkzHeap p k a b)).toNat < dataBase (bkzImage cfg) := by
    rw [hdb, hnat]; omega
  change (if DIMENSION_INPUT_BASE ≤ (w.address cfg (bkzHeap p k a b)).toNat ∧
      (w.address cfg (bkzHeap p k a b)).toNat < riscvDimensionOutputBase p k then _
    else if dataBase (bkzImage cfg) ≤ (w.address cfg (bkzHeap p k a b)).toNat then _ else 0#64) = 0#64
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]


/-! ## Section 4: Transported LLL Re-entry (Preserving `bkzC[0]`), Stage-1 Trim Loop, and Stage-2 SVP-64 -/

/-- Worst-case step/cycle cap for one `bkz_insert_only_at` call (`pairCap = 122`). -/
def insertOnlyCap (cfg : BkzConfig) : Nat :=
  cfg.beta * (cfg.maxDim * 171 + 60) + cfg.beta * (122 * (cfg.maxDim * 1170 + 130) + 40) + 64

/-- Worst-case step/cycle cap for one Stage-1 position step (`pos → pos + 1`) with `stage1TreeUB`. -/
def w2Stage1StepCap (cfg : BkzConfig) (stage1TreeUB : Nat) : Nat :=
  enumCyclesBoundAt cfg stage1TreeUB + insertOnlyCap cfg + CellRiscv64.coreBudget + 60000

/-- Worst-case step/cycle cap for one Stage-1 tour (`m - 1 < cfg.maxDim` steps). -/
def w2Stage1TourCap (cfg : BkzConfig) (stage1TreeUB : Nat) : Nat :=
  cfg.maxDim * w2Stage1StepCap cfg stage1TreeUB + 64

/-- Worst-case step/cycle cap for Stage-1 + trim check for ONE prefix length `m` (up to `resetFuelInit` resets). -/
def w2Stage1PrefixCap (cfg : BkzConfig) (stage1TreeUB : Nat) : Nat :=
  (resetFuelInit + 1) * (cfg.tours * w2Stage1TourCap cfg stage1TreeUB) + 26000000

/-- Worst-case step/cycle cap for Stage-2 exact SVP on `[0, m)` (`m ≤ cfg.maxDim`). -/
def w2Stage2Cap (cfg : BkzConfig) (stage2NodeUB : Nat) : Nat :=
  enumCyclesBoundAt cfg (2 * enumNodeCapAt cfg 0 cfg.maxDim * stage2NodeUB) + insertOnlyCap cfg + 128

/-- Total worst-case RV64IM step/cycle cap for Milestone-1 2-stage exact SVP (`pcAt 0 → HALT`). -/
def w2TotalCyclesCap (cfg : BkzConfig) (stage1TreeUB stage2NodeUB : Nat) : Nat :=
  CellRiscv64.coreBudget + 64 +
    (cfg.maxDim - stage1Beta cfg) * w2Stage1PrefixCap cfg stage1TreeUB +
    w2Stage2Cap cfg stage2NodeUB + 300002

private theorem inputBasis_rowNorm_le_two_pow_70 {p k : Nat} (basis : Basis k)
    (hkp : k ≤ p) (hp64 : p ≤ 64) (hinput : RiscvDimensionInput p basis) (r : Fin k) :
    bkzRowNorm (bkzFromBasis basis) r ≤ (2 : Int) ^ 70 := by
  have hraw := inputBasis_rowNorm_le basis hinput r
  have hbits : riscvDimensionEntryBits p ≤ 32 := by
    have hq : p ⌈/⌉ BASIS_DIMENSION_DIVISOR ≤ 64 ⌈/⌉ BASIS_DIMENSION_DIVISOR :=
      (ceilDiv_le_iff_le_mul (by decide : 0 < BASIS_DIMENSION_DIVISOR)).mpr
        (hp64.trans ((gc_mul_ceilDiv (by decide : 0 < BASIS_DIMENSION_DIVISOR)).le_u_l 64))
    have h64 : 64 ⌈/⌉ BASIS_DIMENSION_DIVISOR = 16 := by decide
    unfold riscvDimensionEntryBits BASIS_ROUNDING_BITS; omega
  have hk64 : (k : Int) ≤ 64 := by exact_mod_cast (hkp.trans hp64)
  have hpow : ((2 : Int) ^ riscvDimensionEntryBits p) ^ 2 ≤ ((2 : Int) ^ 32) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hbits) 2
  have hmul : (k : Int) * ((2 : Int) ^ riscvDimensionEntryBits p) ^ 2 ≤ 64 * ((2 : Int) ^ 32) ^ 2 :=
    mul_le_mul hk64 hpow (sq_nonneg _) (by norm_num)
  exact hraw.trans (hmul.trans (by norm_num))

/-- Transported LLL re-entry (`337 → 2989 → 3562 → 5140`), framing BOTH all `BkzWord`s AND
any live `BkzCell` (specifically `bkzC[0]` carrying `savedD`!) via `BkzTransport.transport_core`. -/
private theorem w2_reenter_lll_at {maxDim S a b p k : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b) (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (bIn : Hex.Matrix Int k k) (hbound : TargetBounds.EntryBound bIn) (hind : bIn.independent)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (hstored : Initializer64.StoresBasis (CellPlan64.project baseCells) bIn)
    (hconst : CellLovasz64.Constants baseCells) (hC1 : baseCells constantOne = 1)
    (s0 : State) (hpc : s0.pc = pcAt REENTRY_INIT_IDX)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b))
    (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hdest : s0.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k))
    (hdim : s0.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k)
    (hReal : CellHeap64.Realizes s0 (bkzHeap p k a b) baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg (bkzHeap p k a b)) = words w) :
    ∃ (t : State) (steps cycles : Nat) (baseCells' : Cell → Int) (sState : Hex.Internal.LLLState k k),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
      steps ≤ CapacityBudget.initCap + CellOuter64.nativeBudget + 2 ∧
      cycles ≤ CapacityBudget.initCap + CellOuter64.nativeBudget + 2 ∧
      t.pc = pcAt IDX_W2_ENTRY ∧
      CellHeap64.Realizes t (bkzHeap p k a b) baseCells' ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg (bkzHeap p k a b)) = words w) ∧
      (∀ (bc : BkzCell) (_hbc : bc.placed cfg) (v : Int),
        Digit32Cell.Valid s0 ((AnyCell.bkz bc).pointer cfg (bkzHeap p k a b)) (bc.kind.capacity cfg) →
        Digit32Cell.value s0 ((AnyCell.bkz bc).pointer cfg (bkzHeap p k a b)) = v →
        Digit32Cell.Valid t ((AnyCell.bkz bc).pointer cfg (bkzHeap p k a b)) (bc.kind.capacity cfg) ∧
        Digit32Cell.value t ((AnyCell.bkz bc).pointer cfg (bkzHeap p k a b)) = v) ∧
      t.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧
      t.getReg .x30 = BitVec.ofNat 64 k ∧
      t.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
      t.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k ∧
      CellLovasz64.Constants baseCells' ∧ baseCells' constantOne = 1 ∧
      sState.b = Hex.lllNative bIn (99 / 100) (by norm_num) (by norm_num) hk1 ∧
      TargetBounds.Boundary sState ∧
      Hex.isLLLReduced sState.b (99 / 100) (1 / 2) ∧
      Controller64.NativeView (CellPlan64.project baseCells') sState := by
  have hk256 : k ≤ 256 := ((hkp.trans hp).trans hs.maxDim_le).trans (by decide)
  have hf := hs.layout_facts hkp hp
  have hports := hs.tight_ports hkp hp
  have hsub := hs.tightRegions_sub hkp hp
  obtain ⟨⟨s1, st1, cy1, hInit⟩, hView1⟩ :=
    CellInitExecution64.initializer_native_at (some (tightRegions p k a b)) s0 (bkzHeap p k a b)
      hk256 hpc h29 hdim baseCells hReal hf.2.2.2.2 hports bIn hbound hind hstored
  let initCells := CellPlan64.executeCalls ((Initializer64.plan k).map CellPlan64.liftCall) baseCells
  have hConst1 : CellLovasz64.Constants initCells :=
    ⟨(CellOuter64.initializer_constant baseCells k).trans hconst.1,
     (CellOuter64.initializer_fifty baseCells k).trans hconst.2⟩
  have hC1_1 : initCells constantOne = 1 := (initializer_one baseCells k).trans hC1
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (hInit.persistent.registers .x29 (Or.inl rfl)).trans h29
  have h1_30 : s1.getReg .x30 = BitVec.ofNat 64 k := (hInit.persistent.registers .x30 (Or.inr rfl)).trans h30
  have h1_dest : s1.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
    (hInit.persistent.controls 1 (by decide) (by decide)).trans hdest
  have h1_dim : s1.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k :=
    (hInit.persistent.controls 2 (by decide) (by decide)).trans hdim
  obtain ⟨s2, st2, cy2, hOuter⟩ :=
    CellOuter64.native_run_at bIn (some (tightRegions p k a b)) s1 (bkzHeap p k a b) initCells
      hk1 hk256 hbound hind hView1 hConst1 hInit.pc h1_29 h1_30 h1_dim hInit.realizes hf.2.2.2.2 hports
  have hnotTrap : ¬ OutputTrap s2 := by
    intro ht
    have hpc2 := hOuter.pc
    rcases ht with ⟨i, hi1, hi2, hpi⟩ | ⟨i, hi1, hi2, hpi, _⟩
    · rw [hpc2] at hpi; have := congrArg BitVec.toNat hpi
      unfold pcAt at this; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
    · rw [hpc2] at hpi; have := congrArg BitVec.toNat hpi
      unfold pcAt at this; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
  obtain ⟨hTrCps, hTrFrame⟩ := transport_core (bkzImage_patched cfg) hsub (hInit.execution.trans hOuter.execution) hnotTrap
  obtain ⟨s3, hcP, hpc3, hm23, hr3⟩ := patch_2989_at (cfg := cfg) (regions := some (bkzExtRegs cfg p k S a b)) s2 hOuter.pc
  obtain ⟨s4, hcT, hpc4, hm34, hr4⟩ := blk00_tramp_at (cfg := cfg) (regions := some (bkzExtRegs cfg p k S a b)) s3 hpc3
  obtain ⟨passes, swaps, sState, hCounted, hView2, hConst2⟩ := hOuter.invariant
  have hC1_2 : (CellController64.run initCells k 1 767693054).1 constantOne = 1 :=
    (controller_run_one initCells k 1 767693054).trans hC1_1
  have hm24 : s4.mem = s2.mem := hm34.trans hm23
  have hWords4 : ∀ w : BkzWord, w.placed cfg → s4.getMem (w.address cfg (bkzHeap p k a b)) = words w := fun w hw =>
    (congrFun hm24 _).trans ((hTrFrame _ (bkzWord_outside_tightRegions cfg w hw hf.2.2.2.1)).trans (hWords w hw))
  have hCellFrame4 : ∀ (bc : BkzCell) (hbc : bc.placed cfg) (v : Int),
      Digit32Cell.Valid s0 ((AnyCell.bkz bc).pointer cfg (bkzHeap p k a b)) (bc.kind.capacity cfg) →
      Digit32Cell.value s0 ((AnyCell.bkz bc).pointer cfg (bkzHeap p k a b)) = v →
      Digit32Cell.Valid s4 ((AnyCell.bkz bc).pointer cfg (bkzHeap p k a b)) (bc.kind.capacity cfg) ∧
      Digit32Cell.value s4 ((AnyCell.bkz bc).pointer cfg (bkzHeap p k a b)) = v := by
    intro bc hbc v hv hval
    have hcf := cell_frame_preserves_live (cfg := cfg) (ac := .bkz bc) hv fun i hi =>
      (congrFun hm24 _).trans (hTrFrame _ (bkzCell_outside_tightRegions cfg bc hbc hf.2.2.2.1 i hi))
    exact ⟨hcf.1, hcf.2.trans hval⟩
  have hInitB := CapacityBudget.init_bounds k hk256
  have hst1 := hInit.steps_bound.trans hInitB.1
  have hcy1 := hInit.cycles_bound.trans hInitB.2
  have hst2 := hOuter.steps_bound
  have hcy2 := hOuter.cycles_bound
  refine ⟨s4, st1 + st2 + 2, cy1 + cy2 + 2, (CellController64.run initCells k 1 767693054).1, sState,
    (hTrCps.trans hcP).trans hcT, by omega, by omega, hpc4,
    CellHeap64.realizes_of_memory hOuter.realizes hm24, hWords4, hCellFrame4,
    (hr4 .x29).trans ((hr3 .x29).trans hOuter.global),
    (hr4 .x30).trans ((hr3 .x30).trans hOuter.dimension),
    (congrFun hm24 _).trans ((hOuter.controls 1 (by simp)).trans h1_dest),
    (congrFun hm24 _).trans ((hOuter.controls 2 (by simp)).trans h1_dim),
    hConst2, hC1_2,
    countedReachable_done_eq_lllNative hk1 hind hCounted,
    TargetBounds.reachable_boundary hk256 hk256 hbound hind hCounted.reachable,
    CellOuter64.native_reduced bIn sState passes swaps hk256 hbound hind hCounted, hView2⟩

/-- Core invariant at `IDX_W2_POS_LOOP = 5221` during Stage 1 on prefix `[0, m)`. -/
structure W2Stage1Inv {maxDim S a b p k : Nat} (cfg : BkzConfig) (hk : 1 ≤ k)
    (basis : Basis k) (m : Nat) (hmk : m ≤ k) (tour pos : Nat) (changed : Bool)
    (bMat : Hex.Matrix Int k k) (s : State) (baseCells : Cell → Int) (words : BkzWord → Word) : Prop where
  pc : s.pc = pcAt IDX_W2_POS_LOOP
  reg29 : s.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b)
  reg30 : s.getReg .x30 = BitVec.ofNat 64 k
  slotDest : s.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k)
  slotDim : s.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k
  slotTour : s.getMem (slotAddress (bkzHeap p k a b) SLOT_TOUR) = BitVec.ofNat 64 tour
  slotPos : s.getMem (slotAddress (bkzHeap p k a b) SLOT_POS) = BitVec.ofNat 64 pos
  slotChanged : s.getMem (slotAddress (bkzHeap p k a b) SLOT_CHANGED) = BitVec.ofNat 64 (if changed then 1 else 0)
  baseReal : CellHeap64.Realizes s (bkzHeap p k a b) baseCells
  wordVal : ∀ w : BkzWord, w.placed cfg → s.getMem (w.address cfg (bkzHeap p k a b)) = words w
  persistActive : words ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 m
  consts : CellLovasz64.Constants baseCells
  constOne : baseCells constantOne = 1
  nativeState : ∃ sState : Hex.Internal.LLLState k k,
    sState.b = bMat ∧ TargetBounds.Boundary sState ∧
    Hex.isLLLReduced bMat (99 / 100) (1 / 2) ∧
    Controller64.NativeView (CellPlan64.project baseCells) sState
  sameLattice : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bMat v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v
  fullDet : Hex.GramSchmidt.Int.gramDet bMat k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl
  goodPref : GoodPrefixInv hk m hmk bMat

private theorem init_add_native_le_coreBudget :
    CapacityBudget.initCap + CellOuter64.nativeBudget + 1000000000 = CellRiscv64.coreBudget := by
  unfold CellRiscv64.coreBudget; omega

private theorem windowBkzStepRel_zero_no_improve {k β m pos : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ1 : 1 / 4 < δ} {hδ2 : δ ≤ 1} (hmk : m ≤ k) (hpos : pos < m - 1)
    (b : Hex.Matrix Int k k)
    (hopt : ∀ w : Fin (min (pos + β) m - pos) → Int, w ≠ 0 →
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) pos (min (pos + β) m) (by omega)
        (blockUnit0 pos (min (pos + β) m)) ≤
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) pos (min (pos + β) m) (by omega) w) :
    WindowBkzStepRel hk hβ 0 m hmk pos (by omega) δ hδ1 hδ2 b b false := by
  refine WindowBkzStepRel.no_improve b fun w hw => ?_
  have hw' : (fun u : Fin (min (pos + β) m - pos) => w ⟨u.val, by omega⟩) ≠ 0 :=
    fun h => hw (funext fun u => congrFun h ⟨u.val, by omega⟩)
  have hoptw := hopt (fun u => w ⟨u.val, by omega⟩) hw'
  have haux : ∀ (p0 : Nat) (hp0 : p0 = pos) (w0 : Fin (min (p0 + β) m - p0) → Int),
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) p0 (min (p0 + β) m) (by omega) (blockUnit0 p0 (min (p0 + β) m)) =
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) pos (min (pos + β) m) (by omega) (blockUnit0 pos (min (pos + β) m)) ∧
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) p0 (min (p0 + β) m) (by omega) w0 =
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) pos (min (pos + β) m) (by omega) (fun u => w0 ⟨u.val, by omega⟩) := by
    intro p0 hp0; subst hp0; intro w0; exact ⟨rfl, rfl⟩
  obtain ⟨h1, h2⟩ := haux (0 + pos) (Nat.zero_add pos) w
  rw [h1, h2]; exact hoptw

private theorem windowBkzStepRel_zero_improve {k β m pos : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ1 : 1 / 4 < δ} {hδ2 : δ ≤ 1} (hmk : m ≤ k) (hpos : pos < m - 1)
    (b : Hex.Matrix Int k k) (z : Fin (min (pos + β) m - pos) → Int) (hz : z ≠ 0)
    (hlt : blockClearedNorm (Hex.Internal.LLLState.ofBasis b) pos (min (pos + β) m) (by omega) z <
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) pos (min (pos + β) m) (by omega)
        (blockUnit0 pos (min (pos + β) m)))
    (hopt : ∀ w : Fin (min (pos + β) m - pos) → Int, w ≠ 0 →
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) pos (min (pos + β) m) (by omega) z ≤
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) pos (min (pos + β) m) (by omega) w)
    (hdm : Hex.GramSchmidt.Int.gramDet
      (Hex.lllNative (euclideanInsert b pos (min (pos + β) m) z) δ hδ1 hδ2 hk) m hmk =
      Hex.GramSchmidt.Int.gramDet b m hmk) :
    WindowBkzStepRel hk hβ 0 m hmk pos (by omega) δ hδ1 hδ2 b
      (Hex.lllNative (euclideanInsert b pos (min (pos + β) m) z) δ hδ1 hδ2 hk) true := by
  let z' : Fin (min (0 + pos + β) m - (0 + pos)) → Int := fun u => z ⟨u.val, by omega⟩
  have hz' : z' ≠ 0 := fun h => hz (funext fun u => congrFun h ⟨u.val, by omega⟩)
  have hcast_eq : ∀ (p0 : Nat) (hp0 : p0 = pos) (z0 : Fin (min (p0 + β) m - p0) → Int)
      (hz0 : ∀ u : Fin (min (p0 + β) m - p0), z0 u = z ⟨u.val, by omega⟩),
      euclideanInsert b p0 (min (p0 + β) m) z0 = euclideanInsert b pos (min (pos + β) m) z ∧
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) p0 (min (p0 + β) m) (by omega) z0 =
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) pos (min (pos + β) m) (by omega) z ∧
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) p0 (min (p0 + β) m) (by omega) (blockUnit0 p0 (min (p0 + β) m)) =
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) pos (min (pos + β) m) (by omega) (blockUnit0 pos (min (pos + β) m)) := by
    intro p0 hp0; subst hp0; intro z0 hz0
    have : z0 = z := funext fun u => hz0 u; subst this; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨heq_ins, heq_zn, heq_u0⟩ := hcast_eq (0 + pos) (Nat.zero_add pos) z' (fun _ => rfl)
  have himp : WindowBkzStepRel hk hβ 0 m hmk pos (by omega) δ hδ1 hδ2 b
      (Hex.lllNative (euclideanInsert b (0 + pos) (min (0 + pos + β) m) z') δ hδ1 hδ2 hk) true :=
    WindowBkzStepRel.improve b z' hz'
      (by rw [heq_zn, heq_u0]; exact hlt)
      (fun w hw => by
        have hw' : (fun u : Fin (min (pos + β) m - pos) => w ⟨u.val, by omega⟩) ≠ 0 :=
          fun h => hw (funext fun u => congrFun h ⟨u.val, by omega⟩)
        have hoptw := hopt (fun u => w ⟨u.val, by omega⟩) hw'
        rw [heq_zn]
        have hwn : blockClearedNorm (Hex.Internal.LLLState.ofBasis b) (0 + pos) (min (0 + pos + β) m) (by omega) w =
            blockClearedNorm (Hex.Internal.LLLState.ofBasis b) pos (min (pos + β) m) (by omega) (fun u => w ⟨u.val, by omega⟩) := by
          have haux : ∀ (p0 : Nat) (hp0 : p0 = pos) (w0 : Fin (min (p0 + β) m - p0) → Int),
              blockClearedNorm (Hex.Internal.LLLState.ofBasis b) p0 (min (p0 + β) m) (by omega) w0 =
              blockClearedNorm (Hex.Internal.LLLState.ofBasis b) pos (min (pos + β) m) (by omega) (fun u => w0 ⟨u.val, by omega⟩) := by
            intro p0 hp0; subst hp0; intro w0; rfl
          exact haux (0 + pos) (Nat.zero_add pos) w
        rw [hwn]; exact hoptw)
      (by simp [Hex.GramSchmidt.Int.gramDet_zero])
      (by rw [heq_ins]; exact hdm)
  rwa [heq_ins] at himp

private theorem windowBkzTourPrefixRel_eq_of_false {k β lo hi m : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {hhi : hi ≤ k} {hm : m ≤ hi - lo - 1} {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b0 b1 : Hex.Matrix Int k k} {ch : Bool}
    (hp : WindowBkzTourPrefixRel hk hβ lo hi hhi δ hδ hδ' m hm b0 b1 ch) (hf : ch = false) :
    b1 = b0 := by
  induction hp with
  | zero _ => rfl
  | succ _ hstep ih =>
    have hch := Bool.or_eq_false_iff.mp hf
    have heq1 := ih hch.1
    cases hstep with
    | no_improve _ => exact heq1
    | improve _ _ _ _ _ _ => exact Bool.noConfusion hch.2

/-- Single Stage-1 position step (`pos < m - 1`) on window `[0, m)`:
either completes cleanly (`D'[m] = D[m]`) advancing `(tour, pos+1, changed || imp)` with `WindowBkzStepRel`,
OR detects a boundary drop (`100 * D'[m] < 99 * D[m]`) and resets `(tour, pos, changed) := (0, 0, 0)`! -/
private theorem w2_stage1_posStep_at {maxDim S a b p k m tour pos : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b)
    (hβ1_2 : 2 ≤ stage1Beta cfg)
    (ch1 : ChernoffSpec (stage1Beta cfg)) (stage1TreeUB : Nat)
    (htree1 : ∀ j sLen, j + sLen ≤ cfg.maxDim → 2 ≤ sLen → sLen ≤ stage1Beta cfg →
      Real.exp (ch1.c : ℝ) * (chernoffTS cfg j (j + sLen) ch1.fZ ch1.fP (sLen - 1) : ℝ) ≤ (stage1TreeUB : ℝ))
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hm_gt : stage1Beta cfg < m) (hmk : m ≤ k) (hpos : pos + 1 < m)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (hpost1 : postInsertBoundCheck99Geom p k (stage1Beta cfg) (2 ^ 89) = true)
    (changed : Bool) (bMat : Hex.Matrix Int k k)
    (s0 : State) (baseCells : Cell → Int) (words : BkzWord → Word)
    (inv : W2Stage1Inv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg hk1 basis m hmk tour pos changed bMat s0 baseCells words) :
    ∃ (bNext : Hex.Matrix Int k k) (t : State) (steps cycles : Nat)
      (baseCells' : Cell → Int) (words' : BkzWord → Word),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
      steps ≤ w2Stage1StepCap cfg stage1TreeUB ∧ cycles ≤ w2Stage1StepCap cfg stage1TreeUB ∧
      ( (∃ imp : Bool,
          WindowBkzStepRel hk1 hβ1_2 0 m hmk pos (by omega) (99 / 100) (by norm_num) (by norm_num) bMat bNext imp ∧
          W2Stage1Inv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg hk1 basis m hmk tour (pos + 1) (changed || imp) bNext t baseCells' words')
        ∨
        (100 * Hex.GramSchmidt.Int.gramDet bNext m hmk < 99 * Hex.GramSchmidt.Int.gramDet bMat m hmk ∧
          W2Stage1Inv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg hk1 basis m hmk 0 0 false bNext t baseCells' words') ) := by
  have hk64 : k ≤ 64 := (hkp.trans hp).trans hs.maxDim_le
  have hk256 : k ≤ 256 := hk64.trans (by decide)
  have hk64 : k ≤ 64 := (hkp.trans hp).trans hs.maxDim_le
  have hk_cfg : k ≤ cfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have hβ64 : cfg.beta ≤ 64 := le_trans hs.cfg_valid.2.2.2.1 hs.cfg_valid.2.1
  have hβ1_le_β : stage1Beta cfg ≤ cfg.beta := by unfold stage1Beta; split_ifs <;> omega
  have acc := hs.access hkp hp
  let stop := min (pos + stage1Beta cfg) m
  have hstop_le_m : stop ≤ m := Nat.min_le_right _ _
  have hstop_le_k : stop ≤ k := hstop_le_m.trans hmk
  have hpos_lt : pos < stop := by dsimp [stop]; omega
  have hs_leβ1 : stop - pos ≤ stage1Beta cfg := by dsimp [stop]; omega
  have hs_leβ : stop - pos ≤ cfg.beta := hs_leβ1.trans hβ1_le_β
  obtain ⟨sState, hbMat, hBound, hRed, hView⟩ := inv.nativeState
  -- Block 26: `pos < m - 1 → IDX_W2_BLOCK_SETUP`
  obtain ⟨s1, bs1, hc1, hbs1, hpc1, hm01, h1_29, h1_30⟩ :=
    blk26_w2PosLoop_at hs.cfg_valid (by omega) (by omega) (by omega) inv.persistActive s0 inv.pc inv.reg29 inv.slotPos
      inv.baseReal inv.wordVal acc
  rw [ite_eq_left (by omega : pos < m - 1)] at hpc1
  -- Block 27: `IDX_W2_BLOCK_SETUP → IDX_COMPUTE_WEIGHTS`
  obtain ⟨s2, bs2, hc2, hbs2, hpc2, hReal2, hWords2, h2_stop, h2_s, h2_f0, hsl12, h2_ch, h2_29, h2_30⟩ :=
    blk27_w2BlockSetup_at hs.cfg_valid (by omega) hpos inv.persistActive s1 hpc1 h1_29
      ((congrFun hm01 _).trans inv.slotPos) (CellHeap64.realizes_of_memory inv.baseReal hm01)
      (fun w hw => (congrFun hm01 _).trans (inv.wordVal w hw)) acc
  -- Blocks 3..15: `bkz_enum_at` with `ch1 : ChernoffSpec (stage1Beta cfg)`
  have hdetPow : DetPow32Bound sState := by
    intro j; rw [hBound.valid.d_eq j.val j.isLt]
    exact lll_reduced_gramDet_pow32_le (bkzFromBasis basis) sState.b hk1 hk64 (hbMat ▸ inv.fullDet)
      (inputBasis_rowNorm_le_two_pow_70 basis hkp (hp.trans hs.maxDim_le) hinput) (hbMat ▸ hRed) j.val (by omega)
  have hctx : EnumCtx cfg (some (bkzExtRegs cfg p k S a b)) (bkzHeap p k a b) k pos stop sState :=
    ⟨hs.cfg_valid, hk_cfg, by dsimp [stop]; omega, hstop_le_k, hs_leβ, hBound, hdetPow, by rw [hbMat]; exact hRed, acc⟩
  have htree_pos : Real.exp (ch1.c : ℝ) * (chernoffTS cfg pos stop ch1.fZ ch1.fP (stop - pos - 1) : ℝ) ≤ (stage1TreeUB : ℝ) := by
    have heq : pos + (stop - pos) = stop := by omega
    have ht := htree1 pos (stop - pos) (by omega) (by dsimp [stop]; omega) hs_leβ1
    rwa [heq] at ht
  have h2_pos : s2.getMem (slotAddress (bkzHeap p k a b) SLOT_POS) = BitVec.ofNat 64 pos :=
    (hsl12 SLOT_POS (by unfold SLOT_POS; omega)).trans ((congrFun hm01 _).trans inv.slotPos)
  obtain ⟨found, zBest, s3, st3, cy3, baseCells3, words3, hc3, hst3, hcy3, hpc3, hReal3, hWords3,
      hNonWide3, hPer3, hsl23, h3_29, h3_30, hBestZ3, hzNe, hz51, hOpt3, hLt3, hEqU0⟩ :=
    bkz_enum_at hctx ch1 hs_leβ1 hβ64 stage1TreeUB htree_pos hView inv.constOne s2 hpc2 h2_29 h2_pos h2_stop h2_s h2_f0 hReal2 hWords2
  have h3_dest : s3.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
    (hsl23 1 (by decide)).trans ((hsl12 1 (by decide)).trans ((congrFun hm01 _).trans inv.slotDest))
  have h3_dim : s3.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k :=
    (hsl23 2 (by decide)).trans ((hsl12 2 (by decide)).trans ((congrFun hm01 _).trans inv.slotDim))
  have h3_tour : s3.getMem (slotAddress (bkzHeap p k a b) SLOT_TOUR) = BitVec.ofNat 64 tour :=
    (hsl23 SLOT_TOUR (by unfold SLOT_TOUR; omega)).trans ((hsl12 SLOT_TOUR (by unfold SLOT_TOUR; omega)).trans ((congrFun hm01 _).trans inv.slotTour))
  have h3_pos : s3.getMem (slotAddress (bkzHeap p k a b) SLOT_POS) = BitVec.ofNat 64 pos :=
    (hsl23 SLOT_POS (by unfold SLOT_POS; omega)).trans h2_pos
  have h3_s : s3.getMem (slotAddress (bkzHeap p k a b) SLOT_S) = BitVec.ofNat 64 (stop - pos) :=
    (hsl23 SLOT_S (by unfold SLOT_S; omega)).trans h2_s
  have h3_ch : s3.getMem (slotAddress (bkzHeap p k a b) SLOT_CHANGED) = BitVec.ofNat 64 (if changed then 1 else 0) :=
    (hsl23 SLOT_CHANGED (by unfold SLOT_CHANGED; omega)).trans (h2_ch.trans ((congrFun hm01 _).trans inv.slotChanged))
  have h3_const : CellLovasz64.Constants baseCells3 :=
    ⟨(hNonWide3 CellLovasz64.constantThree (by decide)).trans inv.consts.1,
     (hNonWide3 CellLovasz64.constantFifty (by decide)).trans inv.consts.2⟩
  have h3_c1 : baseCells3 constantOne = 1 := (hNonWide3 constantOne (by decide)).trans inv.constOne
  have h3_p0 : words3 ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 m :=
    (hPer3 PERSIST_ACTIVE (by unfold PERSIST_ACTIVE; omega)).trans inv.persistActive
  have h3_30k : s3.getReg .x30 = BitVec.ofNat 64 k := h3_30.trans (h2_30.trans (h1_30.trans inv.reg30))
  have hofValid : (Hex.Internal.LLLState.ofBasis bMat).Valid := HexLLLTheory.LLLState.ofBasis_valid bMat
  have hnorm_of : ∀ w : Fin (stop - pos) → Int,
      blockClearedNorm (Hex.Internal.LLLState.ofBasis bMat) pos stop hstop_le_k w =
        blockClearedNorm sState pos stop hstop_le_k w := fun w =>
    blockClearedNorm_eq_of_valid (Hex.Internal.LLLState.ofBasis bMat) sState hofValid hBound.valid hbMat.symm pos stop hstop_le_k w
  cases found with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc3
    obtain ⟨s3t, hc3t, hpc3t, hm3t, hr3t⟩ := blk20_tramp_at (cfg := cfg) (regions := some (bkzExtRegs cfg p k S a b)) s3 hpc3
    obtain ⟨s4, bs4, hc4, hbs4, hpc4, hReal4, hWords4, h4_pos, h4_sl, h4_29, h4_30⟩ :=
      blk29_w2NoImprove_stage1_at hs.cfg_valid (by omega) (by omega) (by omega) h3_p0 s3t hpc3t
        ((hr3t .x29).trans h3_29) ((congrFun hm3t _).trans h3_pos)
        (CellHeap64.realizes_of_memory hReal3 hm3t) (fun w hw => (congrFun hm3t _).trans (hWords3 w hw)) acc
    have hView3 : Controller64.NativeView (CellPlan64.project baseCells3) sState :=
      ⟨fun i j => (hNonWide3 (CellStaging64.basis i.val j.val) (by simp [CellStaging64.basis])).trans (hView.basis i j),
       fun i j hlt => (hNonWide3 (CellStaging64.nu i.val j.val) (by simp [CellStaging64.nu])).trans (hView.coefficient i j hlt),
       fun i => (hNonWide3 ⟨.determinant, i.val⟩ (by simp)).trans (hView.determinant i)⟩
    have hstep : WindowBkzStepRel hk1 hβ1_2 0 m hmk pos (by omega) (99 / 100) (by norm_num) (by norm_num) bMat bMat false :=
      windowBkzStepRel_zero_no_improve hmk (by omega) bMat fun w hw => by
        rw [hnorm_of, hnorm_of, ← hEqU0 rfl]; exact hOpt3 w hw
    refine ⟨bMat, s4, _, _, baseCells3, words3, (((hc1.trans hc2).trans hc3).trans hc3t).trans hc4,
      by unfold w2Stage1StepCap; omega, by unfold w2Stage1StepCap; omega, Or.inl ⟨false, hstep, ?_⟩⟩
    rw [Bool.or_false]
    exact ⟨hpc4, h4_29, h4_30.trans ((hr3t .x30).trans h3_30k),
      (h4_sl 1 (by decide) (by unfold SLOT_POS; decide)).trans ((congrFun hm3t _).trans h3_dest),
      (h4_sl 2 (by decide) (by unfold SLOT_POS; decide)).trans ((congrFun hm3t _).trans h3_dim),
      (h4_sl SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_POS; decide)).trans ((congrFun hm3t _).trans h3_tour),
      h4_pos,
      (h4_sl SLOT_CHANGED (by unfold SLOT_CHANGED; omega) (by unfold SLOT_CHANGED SLOT_POS; decide)).trans ((congrFun hm3t _).trans h3_ch),
      hReal4, hWords4, h3_p0, h3_const, h3_c1, ⟨sState, hbMat, hBound, hRed, hView3⟩, inv.sameLattice, inv.fullDet, inv.goodPref⟩
  | true =>
    simp only [↓reduceIte] at hpc3
    have hlt_u0 := hLt3 rfl
    have ⟨⟨B0, hB0, hFit89⟩, hEnt89⟩ := postInsert_bound_of_norm_le_unit0_gen basis hinput sState
      hBound.valid hBound.independent (by rw [hbMat]; exact inv.sameLattice) (hbMat ▸ hRed)
      pos stop hpos_lt hstop_le_k hs_leβ1 zBest hzNe hlt_u0.le hpost1
    have hSumBound : InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs zBest) (stop - pos) < 2 ^ 60 := by
      have hzNat : ∀ u : Fin (stop - pos), InsertExecution.zAbs zBest u ≤ 2 ^ 51 := fun u => by
        unfold InsertExecution.zAbs; have h := hz51 u; rw [Int.abs_eq_natAbs] at h; exact_mod_cast h.le
      have h1 := sweepSum_le_mul (InsertExecution.zAbs zBest) hzNat (stop - pos) le_rfl
      have h2 : stop - pos ≤ 64 := le_trans hs_leβ hβ64
      have h3 : (stop - pos) * 2 ^ 51 ≤ 64 * 2 ^ 51 := Nat.mul_le_mul_right _ h2
      omega
    have hFit128 : max 1 (InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs zBest) (stop - pos)) * B0 < 2 ^ (32 * 4) :=
      lt_trans hFit89 (by decide)
    have ⟨hFuelCap, hFuelTerm⟩ := pairFuel_cap_and_term (k := k) zBest hSumBound
    have hBas3 : ∀ i j : Fin k, baseCells3 (CellStaging64.basis i.val j.val) = (sState.b.row i)[j] := fun i j =>
      (hNonWide3 (CellStaging64.basis i.val j.val) (by simp [CellStaging64.basis])).trans (hView.basis i j)
    -- Blocks 16..18: `bkz_insert_only_at`
    obtain ⟨s4, st4, cy4, baseCells4, words4, hc4, hst4, hcy4, hpc4, hReal4, hWords4, hBas4, hNonBW4, hPer4, h4_sl54, h4_29, h4_30⟩ :=
      InsertExecution.bkz_insert_only_at (pairCap := 122) hs.cfg_valid hk1 hk256 (by omega) hs_leβ
        (by omega) sState.b zBest pairFuel hB0 hFit128 hSumBound hFuelCap hFuelTerm hBas3 hBestZ3
        (bkzBlockSlices cfg) s3 hpc3 h3_29 h3_30k h3_dim h3_pos h3_s hReal3 hWords3 acc
    have h4_p0 : words4 ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 m :=
      (hPer4 ⟨.persist, PERSIST_ACTIVE⟩ rfl).trans h3_p0
    have h4_detM : baseCells4 ⟨.determinant, m⟩ = (Hex.GramSchmidt.Int.gramDet bMat m hmk : Int) := by
      have h1 := hNonBW4 ⟨.determinant, m⟩ (by simp) (by simp)
      have h2 := hNonWide3 ⟨.determinant, m⟩ (by simp)
      have h3 := hView.determinant ⟨m, by omega⟩
      have h4 := hBound.valid.d_eq m (by omega)
      rw [h1, h2]; change CellPlan64.project baseCells (.determinant m) = _; rw [h3, h4, hbMat]
    -- Bound `usedLength s4 D[m] ≤ cfg.capC`
    have hD4_len : Digit32Cell.usedLength s4 ((AnyCell.base ⟨.determinant, m⟩).pointer cfg (bkzHeap p k a b)) ≤ cfg.capC := by
      have hreal4L := RealizesLive.of_base cfg hReal4
      have hdetM_p : (AnyCell.base ⟨.determinant, m⟩).placed cfg := by change m < 257; omega
      have hle_b : Digit32Cell.usedLength s4 ((AnyCell.base ⟨.determinant, m⟩).pointer cfg (bkzHeap p k a b)) ≤ detLimbBound cfg := by
        apply hreal4L.usedLength_le hdetM_p trivial (by unfold detLimbBound; omega)
        change (baseCells4 ⟨.determinant, m⟩).natAbs < _
        rw [h4_detM, ← hbMat, ← hBound.valid.d_eq m (by omega)]
        exact det_natAbs_lt_limb hs.cfg_valid.2.1 hk_cfg hBound hdetPow ⟨m, by omega⟩
      have hbound_le_capC : detLimbBound cfg ≤ cfg.capC := by
        have := hs.cfg_valid.2.1; unfold detLimbBound BkzConfig.capC BkzConfig.detLimbs; omega
      exact hle_b.trans hbound_le_capC
    -- Block 19 trampoline + Block 28 (Stage 1): copy `D[m] → bkzC[0]`, save `persist[1..3]`, jump to `337`
    obtain ⟨s4t, hc4t, hpc4t, hm4t, hr4t⟩ := blk19_tramp_at (cfg := cfg) (regions := some (bkzExtRegs cfg p k S a b)) s4 hpc4
    have hD4t_len : Digit32Cell.usedLength s4t ((AnyCell.base ⟨.determinant, m⟩).pointer cfg (bkzHeap p k a b)) ≤ cfg.capC := by
      have : Digit32Cell.usedLength s4t ((AnyCell.base ⟨.determinant, m⟩).pointer cfg (bkzHeap p k a b)) =
          Digit32Cell.usedLength s4 ((AnyCell.base ⟨.determinant, m⟩).pointer cfg (bkzHeap p k a b)) :=
        congrArg BitVec.toNat (congrFun hm4t _)
      rw [this]; exact hD4_len
    obtain ⟨s5, bs5, cy5, words5, hc5, hbs5, hcy5, hpc5, hReal5, hWords5, h5_p0, h5_p1, h5_p2, h5_p3, h5_savV, h5_savVal, hsl45, h5_29, h5_30⟩ :=
      blk28_w2Reenter_stage1_at hs.cfg_valid (by omega) (by omega) (by omega) h4_p0 s4t hpc4t hD4t_len
        ((hr4t .x29).trans h4_29)
        ((congrFun hm4t _).trans ((h4_sl54 SLOT_TOUR (by unfold SLOT_TOUR; omega)).trans h3_tour))
        ((congrFun hm4t _).trans ((h4_sl54 SLOT_POS (by unfold SLOT_POS; omega)).trans h3_pos))
        (CellHeap64.realizes_of_memory hReal4 hm4t) (fun w hw => (congrFun hm4t _).trans (hWords4 w hw)) acc
    -- Prepare LLL re-entry
    let bIns := euclideanInsert bMat pos stop zBest
    have hstop_eq : pos + (stop - pos) = stop := by omega
    have hbOut_eq : InsertExecution.euclidInsert pairFuel sState.b pos (pos + (stop - pos)) (fun u => zBest ⟨u.val, by omega⟩) = bIns := by
      rw [euclidInsert_eq_euclideanInsert, hbMat]; dsimp only [bIns]
      have hgen : ∀ (stop' : Nat) (heq : stop' = stop) (z' : Fin (stop' - pos) → Int)
          (hz' : ∀ u : Fin (stop' - pos), z' u = zBest ⟨u.val, by omega⟩),
          euclideanInsert bMat pos stop' z' = euclideanInsert bMat pos stop zBest := by
        intro stop' heq z' hz'; subst heq; have : z' = zBest := funext fun u => hz' u; subst this; rfl
      exact hgen (pos + (stop - pos)) hstop_eq _ (fun _ => rfl)
    have hStored5 : Initializer64.StoresBasis (CellPlan64.project baseCells4) bIns := fun i j => by
      change baseCells4 (CellStaging64.basis i.val j.val) = (bIns.row i)[j]; rw [hBas4 i j, hbOut_eq]
    have hConst5 : CellLovasz64.Constants baseCells4 :=
      ⟨(hNonBW4 CellLovasz64.constantThree (by decide) (by decide)).trans h3_const.1,
       (hNonBW4 CellLovasz64.constantFifty (by decide) (by decide)).trans h3_const.2⟩
    have hC1_5 : baseCells4 constantOne = 1 := (hNonBW4 constantOne (by decide) (by decide)).trans h3_c1
    have hInsInd : bIns.independent := euclideanInsert_independent bMat pos stop zBest (hbMat ▸ hBound.independent)
    have hInsBound : TargetBounds.EntryBound bIns := ⟨hk64, hk64, fun i j => by dsimp only [bIns]; rw [← hbMat]; exact hEnt89 i j⟩
    -- Re-enter LLL (`337 → 2989 → 3562 → 5140`), framing `bkzC[0] = D_b[m]`!
    obtain ⟨s6, st6, cy6, baseCells6, sState6, hc6, hst6, hcy6, hpc6, hReal6, hWords6, hCellFrame6,
        h6_29, h6_30, h6_dest, h6_dim, hConst6, hC1_6, h6_b, h6_bound, h6_red, h6_view⟩ :=
      w2_reenter_lll_at hs hk1 hkp hp bIns hInsBound hInsInd hStored5 hConst5 hC1_5
        s5 hpc5 h5_29 (h5_30.trans ((hr4t .x30).trans h4_30))
        ((hsl45 1 (by decide)).trans ((congrFun hm4t _).trans ((h4_sl54 1 (by decide)).trans h3_dest)))
        ((hsl45 2 (by decide)).trans ((congrFun hm4t _).trans ((h4_sl54 2 (by decide)).trans h3_dim)))
        hReal5 hWords5
    have hbkzC0_p : (BkzCell.mk .bkzC 0).placed cfg := by change 0 < cfg.beta; exact hs.cfg_valid.2.2.1
    have h6_saved := hCellFrame6 ⟨.bkzC, 0⟩ hbkzC0_p (baseCells4 ⟨.determinant, m⟩) h5_savV h5_savVal
    -- Block 24 resume (`5140 → 5221`): compares `D_new[m]` vs `savedD = D_b[m]`!
    obtain ⟨s7, bs7, cy7, baseCells7, hc7, hbs7, hcy7, hpc7, hReal7, hNonWide7, hWords7, h7_tour, h7_pos, h7_ch, hsl67, h7_29, h7_30⟩ :=
      blk24_w2Entry_resume_at hs.cfg_valid (by omega) hmk hk256 true h5_p0 h5_p1 h5_p2 h5_p3
        s6 hpc6 h6_29 h6_30 hReal6 hWords6 h6_saved acc
    have hView7 : Controller64.NativeView (CellPlan64.project baseCells7) sState6 :=
      ⟨fun i j => (hNonWide7 (CellStaging64.basis i.val j.val) (by simp [CellStaging64.basis])).trans (h6_view.basis i j),
       fun i j hlt => (hNonWide7 (CellStaging64.nu i.val j.val) (by simp [CellStaging64.nu])).trans (h6_view.coefficient i j hlt),
       fun i => (hNonWide7 ⟨.determinant, i.val⟩ (by simp)).trans (h6_view.determinant i)⟩
    have hConst7 : CellLovasz64.Constants baseCells7 :=
      ⟨(hNonWide7 CellLovasz64.constantThree (by decide)).trans hConst6.1,
       (hNonWide7 CellLovasz64.constantFifty (by decide)).trans hConst6.2⟩
    have hC1_7 : baseCells7 constantOne = 1 := (hNonWide7 constantOne (by decide)).trans hC1_6
    have h6_detM : baseCells6 ⟨.determinant, m⟩ = (Hex.GramSchmidt.Int.gramDet sState6.b m hmk : Int) := by
      have h1 := h6_view.determinant ⟨m, by omega⟩
      have h2 := h6_bound.valid.d_eq m (by omega)
      change CellPlan64.project baseCells6 (.determinant m) = _; rw [h1, h2]
    -- Common lattice / fullDet / GoodPrefixInv facts for `sState6.b = lllNative bIns (99/100)`
    have h6_lat : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice sState6.b v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v := fun v => by
      rw [h6_b, Hex.lllNative_memLattice_iff, euclideanInsert_memLattice_iff]; exact inv.sameLattice v
    have h6_full : Hex.GramSchmidt.Int.gramDet sState6.b k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl := by
      rw [h6_b, lllNative_fullDet _ (99 / 100) (by norm_num) (by norm_num) hk1 hInsInd,
          euclideanInsert_fullDet bMat pos stop hstop_le_k zBest]; exact inv.fullDet
    have hIns_detM : Hex.GramSchmidt.Int.gramDet bIns m hmk = Hex.GramSchmidt.Int.gramDet bMat m hmk :=
      euclideanInsert_gramDet_eq_outside bMat pos stop zBest m hmk (Or.inr hstop_le_m)
    have h6_detM_le : Hex.GramSchmidt.Int.gramDet sState6.b m hmk ≤ Hex.GramSchmidt.Int.gramDet bMat m hmk := by
      rw [h6_b]; exact (lllNative_gramDet_le bIns (99 / 100) (by norm_num) (by norm_num) hk1 hInsInd m hmk).trans_eq hIns_detM
    have h6_det1_le : Hex.GramSchmidt.Int.gramDet sState6.b 1 hk1 ≤ Hex.GramSchmidt.Int.gramDet bMat 1 hk1 := by
      rw [h6_b]
      have hlll1 := lllNative_gramDet_le bIns (99 / 100) (by norm_num) (by norm_num) hk1 hInsInd 1 hk1
      by_cases hp0 : pos = 0
      · subst hp0
        have hins1 := euclideanInsert_gramDet_one_le (hk := hk1) (by omega) hstop_le_k bMat (hbMat ▸ hBound.independent) zBest hzNe
          (by rw [hnorm_of, hnorm_of]; exact hlt_u0.le)
        exact hlll1.trans hins1
      · have hins1 := euclideanInsert_gramDet_eq_outside bMat pos stop zBest 1 hk1 (Or.inl (by omega))
        exact hlll1.trans_eq hins1
    have h6_goodPref : GoodPrefixInv hk1 m hmk sState6.b :=
      goodPrefixInv_of_det_le inv.goodPref (h6_full.trans inv.fullDet.symm) h6_det1_le h6_detM_le
    -- Cycle cap check
    have hins_st : st4 ≤ insertOnlyCap cfg := by
      have h1 : (stop - pos) * (k * 167 + 60) ≤ cfg.beta * (cfg.maxDim * 171 + 60) :=
        Nat.mul_le_mul hs_leβ (by have := Nat.mul_le_mul hk_cfg (by decide : 167 ≤ 171); omega)
      have h2 : (stop - pos - 1) * (122 * (k * 1160 + 120) + 40) ≤ cfg.beta * (122 * (cfg.maxDim * 1170 + 130) + 40) :=
        Nat.mul_le_mul (by omega) (by have := Nat.mul_le_mul hk_cfg (by decide : 1160 ≤ 1170); omega)
      unfold insertOnlyCap; omega
    have hins_cy : cy4 ≤ insertOnlyCap cfg := by
      have h1 : (stop - pos) * (k * 171 + 60) ≤ cfg.beta * (cfg.maxDim * 171 + 60) :=
        Nat.mul_le_mul hs_leβ (by have := Nat.mul_le_mul_right 171 hk_cfg; omega)
      have h2 : (stop - pos - 1) * (122 * (k * 1170 + 130) + 40) ≤ cfg.beta * (122 * (cfg.maxDim * 1170 + 130) + 40) :=
        Nat.mul_le_mul (by omega) (by have := Nat.mul_le_mul_right 1170 hk_cfg; omega)
      unfold insertOnlyCap; omega
    have hCps07 : Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 s7 _ _ :=
      ((((((hc1.trans hc2).trans hc3).trans hc4).trans hc4t).trans hc5).trans hc6).trans hc7
    -- Dichotomy via `lllNative_gramDet_eq_or_drop_99`: EITHER `D'[m] = D[m]` OR `100 * D'[m] < 99 * D[m]`!
    rcases lllNative_gramDet_eq_or_drop_99 bIns hk1 hInsInd m hmk with heqM | hdropM
    · -- Clean step (`D'[m] = D[m]`)!
      have hdm_eq : Hex.GramSchmidt.Int.gramDet sState6.b m hmk = Hex.GramSchmidt.Int.gramDet bMat m hmk := by
        rw [h6_b, heqM, hIns_detM]
      have hnot_lt : ¬ (baseCells6 ⟨.determinant, m⟩ < baseCells4 ⟨.determinant, m⟩) := by
        rw [h6_detM, h4_detM, hdm_eq]; omega
      have hdrop_f : decide (baseCells6 ⟨.determinant, m⟩ < baseCells4 ⟨.determinant, m⟩) = false := decide_eq_false hnot_lt
      rw [hdrop_f] at h7_tour h7_pos h7_ch
      have hstep : WindowBkzStepRel hk1 hβ1_2 0 m hmk pos (by omega) (99 / 100) (by norm_num) (by norm_num) bMat sState6.b true := by
        rw [h6_b]
        exact windowBkzStepRel_zero_improve hmk (by omega) bMat zBest hzNe
          (by rw [hnorm_of, hnorm_of]; exact hlt_u0)
          (fun w hw => by rw [hnorm_of, hnorm_of]; exact hOpt3 w hw)
          (by rw [← h6_b]; exact hdm_eq)
      have hcb := init_add_native_le_coreBudget
      refine ⟨sState6.b, s7, _, _, baseCells7, words5, hCps07,
        by unfold w2Stage1StepCap; omega,
        by unfold w2Stage1StepCap; omega, Or.inl ⟨true, hstep, ?_⟩⟩
      rw [Bool.or_true]
      exact ⟨hpc7, h7_29, h7_30, (hsl67 1 (by decide)).trans h6_dest, (hsl67 2 (by decide)).trans h6_dim,
        by simpa using h7_tour, by simpa using h7_pos, by simpa using h7_ch,
        hReal7, hWords7, h5_p0, hConst7, hC1_7, ⟨sState6, rfl, h6_bound, h6_red, hView7⟩, h6_lat, h6_full, h6_goodPref⟩
    · -- Boundary drop (`100 * D'[m] < 99 * D[m]`)! Reset to `(0, 0, false)`!
      have hdm_drop : 100 * Hex.GramSchmidt.Int.gramDet sState6.b m hmk < 99 * Hex.GramSchmidt.Int.gramDet bMat m hmk := by
        rw [h6_b, ← hIns_detM]; exact hdropM
      have hlt_m : baseCells6 ⟨.determinant, m⟩ < baseCells4 ⟨.determinant, m⟩ := by
        rw [h6_detM, h4_detM]
        have : Hex.GramSchmidt.Int.gramDet sState6.b m hmk < Hex.GramSchmidt.Int.gramDet bMat m hmk := by omega
        exact_mod_cast this
      have hdrop_t : decide (baseCells6 ⟨.determinant, m⟩ < baseCells4 ⟨.determinant, m⟩) = true := decide_eq_true hlt_m
      rw [hdrop_t] at h7_tour h7_pos h7_ch
      have hcb := init_add_native_le_coreBudget
      refine ⟨sState6.b, s7, _, _, baseCells7, words5, hCps07,
        by unfold w2Stage1StepCap; omega,
        by unfold w2Stage1StepCap; omega, Or.inr ⟨hdm_drop, ?_⟩⟩
      exact ⟨hpc7, h7_29, h7_30, (hsl67 1 (by decide)).trans h6_dest, (hsl67 2 (by decide)).trans h6_dim,
        by simpa using h7_tour, by simpa using h7_pos, by simpa using h7_ch,
        hReal7, hWords7, h5_p0, hConst7, hC1_7, ⟨sState6, rfl, h6_bound, h6_red, hView7⟩, h6_lat, h6_full, h6_goodPref⟩

/-- Stage-1 prefix induction (`pos = 0 .. r`, `r ≤ m - 1`): either finishes `r` steps cleanly
(`WindowBkzTourPrefixRel`), OR exits early on a boundary drop (`100 * D'[m] < 99 * D[m]`) at `(0, 0, false)`! -/
private theorem w2_stage1_tourPrefix_at {maxDim S a b p k m tour : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b)
    (hβ1_2 : 2 ≤ stage1Beta cfg)
    (ch1 : ChernoffSpec (stage1Beta cfg)) (stage1TreeUB : Nat)
    (htree1 : ∀ j sLen, j + sLen ≤ cfg.maxDim → 2 ≤ sLen → sLen ≤ stage1Beta cfg →
      Real.exp (ch1.c : ℝ) * (chernoffTS cfg j (j + sLen) ch1.fZ ch1.fP (sLen - 1) : ℝ) ≤ (stage1TreeUB : ℝ))
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hm_gt : stage1Beta cfg < m) (hmk : m ≤ k)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (hpost1 : postInsertBoundCheck99Geom p k (stage1Beta cfg) (2 ^ 89) = true)
    (b0 : Hex.Matrix Int k k) (s0 : State) (baseCells0 : Cell → Int) (words0 : BkzWord → Word)
    (inv0 : W2Stage1Inv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg hk1 basis m hmk tour 0 false b0 s0 baseCells0 words0)
    (r : Nat) (hr : r ≤ m - 1) :
    ∃ (bOut : Hex.Matrix Int k k) (t : State) (steps cycles : Nat) (baseCells' : Cell → Int) (words' : BkzWord → Word),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
      steps ≤ r * w2Stage1StepCap cfg stage1TreeUB ∧
      cycles ≤ r * w2Stage1StepCap cfg stage1TreeUB ∧
      ( (∃ ch : Bool,
          WindowBkzTourPrefixRel hk1 hβ1_2 0 m hmk (99 / 100) (by norm_num) (by norm_num) r (by omega) b0 bOut ch ∧
          W2Stage1Inv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg hk1 basis m hmk tour r ch bOut t baseCells' words')
        ∨
        (100 * Hex.GramSchmidt.Int.gramDet bOut m hmk < 99 * Hex.GramSchmidt.Int.gramDet b0 m hmk ∧
          W2Stage1Inv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg hk1 basis m hmk 0 0 false bOut t baseCells' words') ) := by
  induction r with
  | zero =>
    exact ⟨b0, s0, 0, 0, baseCells0, words0, Cps.refl _ _ _, by simp, by simp,
      Or.inl ⟨false, WindowBkzTourPrefixRel.zero b0, inv0⟩⟩
  | succ r' ih =>
    obtain ⟨bMid, sMid, stM, cyM, cMid, wMid, hcM, hstM, hcyM, hresM⟩ := ih (by omega)
    rcases hresM with ⟨chMid, hpreM, invMid⟩ | ⟨hdropM, invDrop⟩
    · obtain ⟨bNext, sNext, stS, cyS, cNext, wNext, hcS, hstS, hcyS, hresS⟩ :=
        w2_stage1_posStep_at hs hβ1_2 ch1 stage1TreeUB htree1 hk1 hkp hp hm_gt hmk (by omega) basis hinput hpost1
          chMid bMid sMid cMid wMid invMid
      have hmul : r' * w2Stage1StepCap cfg stage1TreeUB + w2Stage1StepCap cfg stage1TreeUB =
          (r' + 1) * w2Stage1StepCap cfg stage1TreeUB := by ring
      rcases hresS with ⟨imp, hstep, invNext⟩ | ⟨hdropS, invDrop⟩
      · exact ⟨bNext, sNext, stM + stS, cyM + cyS, cNext, wNext, hcM.trans hcS, by omega, by omega,
          Or.inl ⟨chMid || imp, WindowBkzTourPrefixRel.succ (hm := by omega) hpreM hstep, invNext⟩⟩
      · have hmid_eq := windowBkzTourPrefixRel_Dhi hpreM
        rw [hmid_eq] at hdropS
        exact ⟨bNext, sNext, stM + stS, cyM + cyS, cNext, wNext, hcM.trans hcS, by omega, by omega,
          Or.inr ⟨hdropS, invDrop⟩⟩
    · have hle : r' * w2Stage1StepCap cfg stage1TreeUB ≤ (r' + 1) * w2Stage1StepCap cfg stage1TreeUB :=
        Nat.mul_le_mul_right _ (by omega)
      exact ⟨bMid, sMid, stM, cyM, cMid, wMid, hcM, by omega, by omega, Or.inr ⟨hdropM, invDrop⟩⟩

/-- Remaining tours within one clean epoch (`tour + rem = cfg.tours`): either reaches `IDX_W2_TRIM_CHECK`
with `WindowBkzRunRel ... cfg.tours`, OR exits on a boundary drop (`100 * D'[m] < 99 * D[m]`) at `(0, 0, false)`! -/
private theorem w2_stage1_epoch_at {maxDim S a b p k m : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b)
    (hβ1_2 : 2 ≤ stage1Beta cfg) (htours_lt : cfg.tours < 2 ^ 33)
    (ch1 : ChernoffSpec (stage1Beta cfg)) (stage1TreeUB : Nat)
    (htree1 : ∀ j sLen, j + sLen ≤ cfg.maxDim → 2 ≤ sLen → sLen ≤ stage1Beta cfg →
      Real.exp (ch1.c : ℝ) * (chernoffTS cfg j (j + sLen) ch1.fZ ch1.fP (sLen - 1) : ℝ) ≤ (stage1TreeUB : ℝ))
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hm_gt : stage1Beta cfg < m) (hmk : m ≤ k)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (hpost1 : postInsertBoundCheck99Geom p k (stage1Beta cfg) (2 ^ 89) = true)
    (rem : Nat) :
    ∀ (tour : Nat) (htour_eq : tour + rem = cfg.tours) (hrem : 1 ≤ rem)
      (bStart bCur : Hex.Matrix Int k k) (hD_eq : Hex.GramSchmidt.Int.gramDet bCur m hmk = Hex.GramSchmidt.Int.gramDet bStart m hmk)
      (hrunPrev : WindowBkzRunRel hk1 hβ1_2 0 m hmk (99 / 100) (by norm_num) (by norm_num) bStart bCur tour)
      (s0 : State) (baseCells0 : Cell → Int) (words0 : BkzWord → Word)
      (inv0 : W2Stage1Inv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg hk1 basis m hmk tour 0 false bCur s0 baseCells0 words0),
      ∃ (bOut : Hex.Matrix Int k k) (t : State) (steps cycles : Nat) (baseCells' : Cell → Int) (words' : BkzWord → Word),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
        steps ≤ rem * w2Stage1TourCap cfg stage1TreeUB ∧
        cycles ≤ rem * w2Stage1TourCap cfg stage1TreeUB ∧
        ( (t.pc = pcAt IDX_W2_TRIM_CHECK ∧
           t.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧
           t.getReg .x30 = BitVec.ofNat 64 k ∧
           t.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
           t.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k ∧
           CellHeap64.Realizes t (bkzHeap p k a b) baseCells' ∧
           (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg (bkzHeap p k a b)) = words' w) ∧
           words' ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 m ∧
           CellLovasz64.Constants baseCells' ∧ baseCells' constantOne = 1 ∧
           (∃ sState : Hex.Internal.LLLState k k, sState.b = bOut ∧ TargetBounds.Boundary sState ∧
             Hex.isLLLReduced bOut (99 / 100) (1 / 2) ∧ Controller64.NativeView (CellPlan64.project baseCells') sState) ∧
           (∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bOut v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v) ∧
           Hex.GramSchmidt.Int.gramDet bOut k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl ∧
           GoodPrefixInv hk1 m hmk bOut ∧
           WindowBkzRunRel hk1 hβ1_2 0 m hmk (99 / 100) (by norm_num) (by norm_num) bStart bOut cfg.tours)
          ∨
          (100 * Hex.GramSchmidt.Int.gramDet bOut m hmk < 99 * Hex.GramSchmidt.Int.gramDet bStart m hmk ∧
           W2Stage1Inv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg hk1 basis m hmk 0 0 false bOut t baseCells' words') ) := by
  have hk64 : k ≤ 64 := (hkp.trans hp).trans hs.maxDim_le
  have hk_cfg : k ≤ cfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have acc := hs.access hkp hp
  induction rem with
  | zero => intro _ _ hrem; omega
  | succ rem' ih =>
    intro tour htour_eq _ bStart bCur hD_eq hrunPrev s0 baseCells0 words0 inv0
    obtain ⟨bEnd, s1, st1, cy1, c1, w1, hc1, hst1, hcy1, hres1⟩ :=
      w2_stage1_tourPrefix_at hs hβ1_2 ch1 stage1TreeUB htree1 hk1 hkp hp hm_gt hmk basis hinput hpost1
        bCur s0 baseCells0 words0 inv0 (m - 1) le_rfl
    have hm_le_cfg : m - 1 ≤ cfg.maxDim := by omega
    have hstep_le : (m - 1) * w2Stage1StepCap cfg stage1TreeUB ≤ cfg.maxDim * w2Stage1StepCap cfg stage1TreeUB :=
      Nat.mul_le_mul_right _ hm_le_cfg
    rcases hres1 with ⟨chEnd, htourRel, inv1⟩ | ⟨hdrop1, invDrop⟩
    · -- Complete tour: `blk26 (pos = m - 1 → IDX_W2_TOUR_END) → blk30`
      obtain ⟨s2, bs2, hc2, hbs2, hpc2, hm12, h2_29, h2_30⟩ :=
        blk26_w2PosLoop_at hs.cfg_valid (by omega) (by omega) le_rfl inv1.persistActive s1 inv1.pc inv1.reg29 inv1.slotPos
          inv1.baseReal inv1.wordVal acc
      rw [ite_eq_right (by omega : ¬ (m - 1 < m - 1))] at hpc2
      obtain ⟨s3, bs3, hc3, hbs3, hpc3, hReal3, hWords3, h3_cont, hsl23, h3_29, h3_30⟩ :=
        blk30_w2TourEnd_at htours_lt (by omega) chEnd s2 hpc2 h2_29
          ((congrFun hm12 _).trans inv1.slotTour) ((congrFun hm12 _).trans inv1.slotChanged)
          (CellHeap64.realizes_of_memory inv1.baseReal hm12)
          (fun w hw => (congrFun hm12 _).trans (inv1.wordVal w hw)) acc
      have htour_st : st1 + bs2 + bs3 ≤ w2Stage1TourCap cfg stage1TreeUB := by unfold w2Stage1TourCap; omega
      have htour_cy : cy1 + bs2 + bs3 ≤ w2Stage1TourCap cfg stage1TreeUB := by unfold w2Stage1TourCap; omega
      have h3_dest : s3.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
        (hsl23 1 (by decide)).trans ((congrFun hm12 _).trans inv1.slotDest)
      have h3_dim : s3.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k :=
        (hsl23 2 (by decide)).trans ((congrFun hm12 _).trans inv1.slotDim)
      have h3_30k : s3.getReg .x30 = BitVec.ofNat 64 k := h3_30.trans (h2_30.trans inv1.reg30)
      have htourRel' : WindowBkzTourRel hk1 hβ1_2 0 m hmk (99 / 100) (by norm_num) (by norm_num) bCur bEnd chEnd := htourRel
      have hrunStep := WindowBkzRunRel.step hrunPrev htourRel'
      have hD_end : Hex.GramSchmidt.Int.gramDet bEnd m hmk = Hex.GramSchmidt.Int.gramDet bStart m hmk :=
        (windowBkzTourPrefixRel_Dhi htourRel).trans hD_eq
      by_cases hcont : (chEnd && decide (tour + 1 < cfg.tours)) = true
      · rw [ite_eq_left hcont] at hpc3
        have hrem'_pos : 1 ≤ rem' := by
          have hlt : tour + 1 < cfg.tours := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hcont; exact hcont.2
          omega
        obtain ⟨h3_tour, h3_pos, h3_ch⟩ := h3_cont hcont
        have inv3 : W2Stage1Inv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg hk1 basis m hmk (tour + 1) 0 false bEnd s3 c1 w1 :=
          ⟨hpc3, h3_29, h3_30k, h3_dest, h3_dim, h3_tour, h3_pos, h3_ch,
           hReal3, hWords3, inv1.persistActive, inv1.consts, inv1.constOne, inv1.nativeState, inv1.sameLattice, inv1.fullDet, inv1.goodPref⟩
        obtain ⟨bOut, sEnd, stR, cyR, cEnd, wEnd, hcR, hstR, hcyR, hresR⟩ :=
          ih (tour + 1) (by omega) hrem'_pos bStart bEnd hD_end hrunStep s3 c1 w1 inv3
        have hmul : w2Stage1TourCap cfg stage1TreeUB + rem' * w2Stage1TourCap cfg stage1TreeUB =
            (rem' + 1) * w2Stage1TourCap cfg stage1TreeUB := by ring
        exact ⟨bOut, sEnd, _, _, cEnd, wEnd, ((hc1.trans hc2).trans hc3).trans hcR, by omega, by omega, hresR⟩
      · rw [ite_eq_right hcont] at hpc3
        have hrunFinal : WindowBkzRunRel hk1 hβ1_2 0 m hmk (99 / 100) (by norm_num) (by norm_num) bStart bEnd cfg.tours := by
          by_cases hlast : tour + 1 = cfg.tours
          · rwa [hlast] at hrunStep
          · have hch_f : chEnd = false := by
              cases chEnd
              · rfl
              · exfalso; apply hcont; simp only [Bool.true_and, decide_eq_true_eq]; omega
            subst hch_f
            have heq := windowBkzTourPrefixRel_eq_of_false htourRel rfl
            rw [heq] at htourRel' ⊢
            exact WindowBkzRunRel.earlyExit hrunPrev (by omega) htourRel'
        have hle_rem : w2Stage1TourCap cfg stage1TreeUB ≤ (rem' + 1) * w2Stage1TourCap cfg stage1TreeUB :=
          Nat.le_mul_of_pos_left _ (by omega)
        exact ⟨bEnd, s3, _, _, c1, w1, (hc1.trans hc2).trans hc3, by omega, by omega,
          Or.inl ⟨hpc3, h3_29, h3_30k, h3_dest, h3_dim, hReal3, hWords3, inv1.persistActive,
            inv1.consts, inv1.constOne, inv1.nativeState, inv1.sameLattice, inv1.fullDet, inv1.goodPref, hrunFinal⟩⟩
    · rw [hD_eq] at hdrop1
      have hle_rem : (m - 1) * w2Stage1StepCap cfg stage1TreeUB ≤ (rem' + 1) * w2Stage1TourCap cfg stage1TreeUB := by
        have h1 : w2Stage1TourCap cfg stage1TreeUB ≤ (rem' + 1) * w2Stage1TourCap cfg stage1TreeUB :=
          Nat.le_mul_of_pos_left _ (by omega)
        unfold w2Stage1TourCap at h1 ⊢; omega
      exact ⟨bEnd, s1, st1, cy1, c1, w1, hc1, by omega, by omega, Or.inr ⟨hdrop1, invDrop⟩⟩

/-- Full Stage-1 execution for ONE prefix length `m` (induction on boundary-drop reset `fuel`),
guaranteed to terminate at `IDX_W2_TRIM_CHECK` with `WindowBkzRunRel ... 0 m ... cfg.tours`! -/
private theorem w2_stage1_run_at {maxDim S a b p k m : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b)
    (hβ1_2 : 2 ≤ stage1Beta cfg) (htours1 : 1 ≤ cfg.tours) (htours_lt : cfg.tours < 2 ^ 33)
    (ch1 : ChernoffSpec (stage1Beta cfg)) (stage1TreeUB : Nat)
    (htree1 : ∀ j sLen, j + sLen ≤ cfg.maxDim → 2 ≤ sLen → sLen ≤ stage1Beta cfg →
      Real.exp (ch1.c : ℝ) * (chernoffTS cfg j (j + sLen) ch1.fZ ch1.fP (sLen - 1) : ℝ) ≤ (stage1TreeUB : ℝ))
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hm_gt : stage1Beta cfg < m) (hmk : m ≤ k)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (hpost1 : postInsertBoundCheck99Geom p k (stage1Beta cfg) (2 ^ 89) = true)
    (fuel : Nat) :
    ∀ (bCur : Hex.Matrix Int k k)
      (hfuel : 99 ^ fuel * Hex.GramSchmidt.Int.gramDet bCur m hmk < 100 ^ fuel)
      (s0 : State) (baseCells0 : Cell → Int) (words0 : BkzWord → Word)
      (inv0 : W2Stage1Inv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg hk1 basis m hmk 0 0 false bCur s0 baseCells0 words0),
      ∃ (bStart bOut : Hex.Matrix Int k k) (t : State) (steps cycles : Nat) (baseCells' : Cell → Int) (words' : BkzWord → Word),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
        steps ≤ (fuel + 1) * (cfg.tours * w2Stage1TourCap cfg stage1TreeUB) ∧
        cycles ≤ (fuel + 1) * (cfg.tours * w2Stage1TourCap cfg stage1TreeUB) ∧
        t.pc = pcAt IDX_W2_TRIM_CHECK ∧
        t.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧
        t.getReg .x30 = BitVec.ofNat 64 k ∧
        t.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
        t.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k ∧
        CellHeap64.Realizes t (bkzHeap p k a b) baseCells' ∧
        (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg (bkzHeap p k a b)) = words' w) ∧
        words' ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 m ∧
        CellLovasz64.Constants baseCells' ∧ baseCells' constantOne = 1 ∧
        (∃ sState : Hex.Internal.LLLState k k, sState.b = bOut ∧ TargetBounds.Boundary sState ∧
          Hex.isLLLReduced bOut (99 / 100) (1 / 2) ∧ Controller64.NativeView (CellPlan64.project baseCells') sState) ∧
        (∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bOut v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v) ∧
        Hex.GramSchmidt.Int.gramDet bOut k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl ∧
        GoodPrefixInv hk1 m hmk bOut ∧
        bStart.independent ∧
        WindowBkzRunRel hk1 hβ1_2 0 m hmk (99 / 100) (by norm_num) (by norm_num) bStart bOut cfg.tours := by
  induction fuel with
  | zero =>
    intro bCur hfuel _ _ _ inv0
    obtain ⟨sState0, hb0, hBnd0, _, _⟩ := inv0.nativeState
    have hd_pos : 0 < Hex.GramSchmidt.Int.gramDet bCur m hmk := gramDet_pos_all bCur (hb0 ▸ hBnd0.independent) m hmk
    simp at hfuel; omega
  | succ fuel' ih =>
    intro bCur hfuel s0 baseCells0 words0 inv0
    obtain ⟨sState0, hb0, hBnd0, hRed0, _⟩ := inv0.nativeState
    have hind0 : bCur.independent := hb0 ▸ hBnd0.independent
    obtain ⟨bMid, sMid, st1, cy1, cMid, wMid, hc1, hst1, hcy1, hres1⟩ :=
      w2_stage1_epoch_at hs hβ1_2 htours_lt ch1 stage1TreeUB htree1 hk1 hkp hp hm_gt hmk basis hinput hpost1
        cfg.tours 0 (Nat.zero_add _) htours1 bCur bCur rfl (WindowBkzRunRel.zero bCur hRed0) s0 baseCells0 words0 inv0
    rcases hres1 with ⟨hpc, h29, h30, hdest, hdim, hReal, hWords, hp0, hConst, hC1, hNat, hLat, hFull, hGP, hRun⟩ | ⟨hdrop, invDrop⟩
    · have hle : cfg.tours * w2Stage1TourCap cfg stage1TreeUB ≤ (fuel' + 1 + 1) * (cfg.tours * w2Stage1TourCap cfg stage1TreeUB) :=
        Nat.le_mul_of_pos_left _ (by omega)
      exact ⟨bCur, bMid, sMid, st1, cy1, cMid, wMid, hc1, by omega, by omega,
        hpc, h29, h30, hdest, hdim, hReal, hWords, hp0, hConst, hC1, hNat, hLat, hFull, hGP, hind0, hRun⟩
    · have hd_pos : 0 < Hex.GramSchmidt.Int.gramDet bCur m hmk := gramDet_pos_all bCur hind0 m hmk
      obtain ⟨f'', hfEq, hfuel'⟩ := reset_fuel_step hfuel hd_pos hdrop
      have hfEq' : f'' = fuel' := by omega
      rw [hfEq'] at hfuel'
      obtain ⟨bStart, bOut, sEnd, st2, cy2, cEnd, wEnd, hc2, hst2, hcy2, hrest⟩ :=
        ih bMid hfuel' sMid cMid wMid invDrop
      have hmul : cfg.tours * w2Stage1TourCap cfg stage1TreeUB + (fuel' + 1) * (cfg.tours * w2Stage1TourCap cfg stage1TreeUB) =
          (fuel' + 1 + 1) * (cfg.tours * w2Stage1TourCap cfg stage1TreeUB) := by ring
      exact ⟨bStart, bOut, sEnd, st1 + st2, cy1 + cy2, cEnd, wEnd, hc1.trans hc2, by omega, by omega, hrest⟩

/-- Stage-1 tail-trim loop (induction on `d = m - stage1Beta cfg`):
starts at `IDX_W2_POS_LOOP` with `persist[0] = m > stage1Beta cfg` and ends at `IDX_W2_SVP_LAUNCH_M`
with final prefix length `mFinal ≤ m` (`2 ≤ mFinal`), `GoodPrefixInv hk1 mFinal _ bPre`, AND:
- EITHER `mFinal ≤ stage1Beta cfg`,
- OR (`stage1Beta cfg < mFinal` ∧ `WindowBkzRunRel ... 0 mFinal ... cfg.tours` ∧ `D[mFinal] ≤ D[mFinal - 1] * D[1]`)! -/
private theorem w2_trim_loop_at {maxDim S a b p k : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b)
    (hβ1_2 : 2 ≤ stage1Beta cfg) (htours1 : 1 ≤ cfg.tours) (htours_lt : cfg.tours < 2 ^ 33)
    (ch1 : ChernoffSpec (stage1Beta cfg)) (stage1TreeUB : Nat)
    (htree1 : ∀ j sLen, j + sLen ≤ cfg.maxDim → 2 ≤ sLen → sLen ≤ stage1Beta cfg →
      Real.exp (ch1.c : ℝ) * (chernoffTS cfg j (j + sLen) ch1.fZ ch1.fP (sLen - 1) : ℝ) ≤ (stage1TreeUB : ℝ))
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (hpost1 : postInsertBoundCheck99Geom p k (stage1Beta cfg) (2 ^ 89) = true)
    (d : Nat) :
    ∀ (m : Nat) (hmk : m ≤ k) (hdm : m = stage1Beta cfg + d) (hd : 1 ≤ d)
      (bCur : Hex.Matrix Int k k) (s0 : State) (baseCells0 : Cell → Int) (words0 : BkzWord → Word)
      (inv0 : W2Stage1Inv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg hk1 basis m hmk 0 0 false bCur s0 baseCells0 words0),
      ∃ (mFinal : Nat) (hmF_le : mFinal ≤ k) (hmF_ge2 : 2 ≤ mFinal)
        (bPre : Hex.Matrix Int k k) (t : State) (steps cycles : Nat) (baseCells' : Cell → Int) (words' : BkzWord → Word),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
        steps ≤ d * w2Stage1PrefixCap cfg stage1TreeUB ∧
        cycles ≤ d * w2Stage1PrefixCap cfg stage1TreeUB ∧
        t.pc = pcAt IDX_W2_SVP_LAUNCH_M ∧
        t.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧
        t.getReg .x30 = BitVec.ofNat 64 k ∧
        t.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
        t.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k ∧
        CellHeap64.Realizes t (bkzHeap p k a b) baseCells' ∧
        (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg (bkzHeap p k a b)) = words' w) ∧
        words' ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 mFinal ∧
        baseCells' constantOne = 1 ∧
        (∃ sState : Hex.Internal.LLLState k k, sState.b = bPre ∧ TargetBounds.Boundary sState ∧
          Hex.isLLLReduced bPre (99 / 100) (1 / 2) ∧ Controller64.NativeView (CellPlan64.project baseCells') sState) ∧
        (∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bPre v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v) ∧
        Hex.GramSchmidt.Int.gramDet bPre k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl ∧
        GoodPrefixInv hk1 mFinal hmF_le bPre ∧
        (mFinal ≤ stage1Beta cfg ∨
          (stage1Beta cfg < mFinal ∧
           Hex.GramSchmidt.Int.gramDet bPre mFinal hmF_le ≤
             Hex.GramSchmidt.Int.gramDet bPre (mFinal - 1) (by omega) * Hex.GramSchmidt.Int.gramDet bPre 1 hk1 ∧
           ∃ bStart : Hex.Matrix Int k k, bStart.independent ∧
             WindowBkzRunRel hk1 hβ1_2 0 mFinal hmF_le (99 / 100) (by norm_num) (by norm_num) bStart bPre cfg.tours)) := by
  have hk64 : k ≤ 64 := (hkp.trans hp).trans hs.maxDim_le
  have acc := hs.access hkp hp
  induction d with
  | zero => intro _ _ _ hd; omega
  | succ d' ih =>
    intro m hmk hdm _ bCur s0 baseCells0 words0 inv0
    obtain ⟨sState0, hb0, hBnd0, hRed0, _⟩ := inv0.nativeState
    have hdetPow0 : DetPow32Bound sState0 := by
      intro j; rw [hBnd0.valid.d_eq j.val j.isLt]
      exact lll_reduced_gramDet_pow32_le (bkzFromBasis basis) sState0.b hk1 hk64 (hb0 ▸ inv0.fullDet)
        (inputBasis_rowNorm_le_two_pow_70 basis hkp (hp.trans hs.maxDim_le) hinput) (hb0 ▸ hRed0) j.val (by omega)
    -- Run Stage 1 on `[0, m)` until clean convergence (`IDX_W2_TRIM_CHECK`)
    obtain ⟨bStart, bEnd, s1, st1, cy1, c1, w1, hc1, hst1, hcy1, hpc1, h1_29, h1_30, h1_dest, h1_dim,
        hReal1, hWords1, h1_p0, hConst1, hC1_1, ⟨sState1, hb1, hBnd1, hRed1, hView1⟩, hLat1, hFull1, hGP1, hStartInd, hRun1⟩ :=
      w2_stage1_run_at hs hβ1_2 htours1 htours_lt ch1 stage1TreeUB htree1 hk1 hkp hp (by omega) hmk basis hinput hpost1
        resetFuelInit bCur (by rw [← hb0]; exact det_init_reset_fuel hk64 hmk sState0 hBnd0.valid hdetPow0) s0 baseCells0 words0 inv0
    -- Block 31: test `D[m] > D[m - 1] * D[1]`
    obtain ⟨s2, st2, cy2, c2, w2, hc2, hst2, hcy2, hpc2, hReal2, hNonWide2, hWords2, h2_p0, h2_slots, hsl12, h2_29, h2_30⟩ :=
      blk31_w2TrimCheck_at hs.cfg_valid (by omega) (by omega) h1_p0 s1 hpc1 h1_29 hReal1 hWords1 acc
    have hView2 : Controller64.NativeView (CellPlan64.project c2) sState1 :=
      ⟨fun i j => (hNonWide2 (CellStaging64.basis i.val j.val) (by simp [CellStaging64.basis])).trans (hView1.basis i j),
       fun i j hlt => (hNonWide2 (CellStaging64.nu i.val j.val) (by simp [CellStaging64.nu])).trans (hView1.coefficient i j hlt),
       fun i => (hNonWide2 ⟨.determinant, i.val⟩ (by simp)).trans (hView1.determinant i)⟩
    have hConst2 : CellLovasz64.Constants c2 :=
      ⟨(hNonWide2 CellLovasz64.constantThree (by decide)).trans hConst1.1,
       (hNonWide2 CellLovasz64.constantFifty (by decide)).trans hConst1.2⟩
    have hC1_2 : c2 constantOne = 1 := (hNonWide2 constantOne (by decide)).trans hC1_1
    have h2_dest : s2.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
      (hsl12 1 (by decide)).trans h1_dest
    have h2_dim : s2.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k :=
      (hsl12 2 (by decide)).trans h1_dim
    have hc1_det : ∀ j (hj : j ≤ k), c1 ⟨.determinant, j⟩ = (Hex.GramSchmidt.Int.gramDet bEnd j hj : Int) := fun j hj => by
      change CellPlan64.project c1 (.determinant j) = _; rw [hView1.determinant ⟨j, by omega⟩, hBnd1.valid.d_eq j (by omega), hb1]
    have h1pref_st : st1 + st2 ≤ w2Stage1PrefixCap cfg stage1TreeUB := by unfold w2Stage1PrefixCap; omega
    have h1pref_cy : cy1 + cy2 ≤ w2Stage1PrefixCap cfg stage1TreeUB := by unfold w2Stage1PrefixCap; omega
    by_cases htrim : c1 ⟨.determinant, m - 1⟩ * c1 ⟨.determinant, 1⟩ < c1 ⟨.determinant, m⟩
    · -- Trimmed (`m → m - 1`)!
      have htr_t : decide (c1 ⟨.determinant, m - 1⟩ * c1 ⟨.determinant, 1⟩ < c1 ⟨.determinant, m⟩) = true := decide_eq_true htrim
      rw [htr_t] at hpc2 h2_p0 h2_slots
      have htrimNat : Hex.GramSchmidt.Int.gramDet bEnd (m - 1) (by omega) * Hex.GramSchmidt.Int.gramDet bEnd 1 hk1 <
          Hex.GramSchmidt.Int.gramDet bEnd m hmk := by
        rw [hc1_det (m - 1) (by omega), hc1_det 1 hk1, hc1_det m hmk] at htrim
        exact_mod_cast htrim
      have hGP_trim : GoodPrefixInv hk1 (m - 1) (by omega) bEnd :=
        goodPrefixInv_tail_trim (by omega) hmk bEnd (hb1 ▸ hBnd1.independent) hGP1 htrimNat
      by_cases hd0 : d' = 0
      · -- `m - 1 = stage1Beta cfg`: jump straight to `IDX_W2_SVP_LAUNCH_M`!
        have hnot_gt : ¬ (stage1Beta cfg < m - 1) := by omega
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnot_gt] at hpc2 h2_p0
        have hle_d : w2Stage1PrefixCap cfg stage1TreeUB ≤ (d' + 1) * w2Stage1PrefixCap cfg stage1TreeUB :=
          Nat.le_mul_of_pos_left _ (by omega)
        exact ⟨m - 1, by omega, by omega, bEnd, s2, st1 + st2, cy1 + cy2, c2, w2,
          hc1.trans hc2, by omega, by omega, hpc2, h2_29, h2_30.trans h1_30, h2_dest, h2_dim,
          hReal2, hWords2, h2_p0, hC1_2, ⟨sState1, hb1, hBnd1, hRed1, hView2⟩, hLat1, hFull1, hGP_trim, Or.inl (by omega)⟩
      · -- `stage1Beta cfg < m - 1`: loop via `ih` with `d' ≥ 1`!
        have hgt_sb : stage1Beta cfg < m - 1 := by omega
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hgt_sb] at hpc2 h2_p0
        obtain ⟨h2_tour, h2_pos, h2_ch⟩ := h2_slots rfl hgt_sb
        have inv2 : W2Stage1Inv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg hk1 basis (m - 1) (by omega) 0 0 false bEnd s2 c2 w2 :=
          ⟨hpc2, h2_29, h2_30.trans h1_30, h2_dest, h2_dim, h2_tour, h2_pos, h2_ch,
           hReal2, hWords2, h2_p0, hConst2, hC1_2, ⟨sState1, hb1, hBnd1, hRed1, hView2⟩, hLat1, hFull1, hGP_trim⟩
        obtain ⟨mF, hmF_le, hmF_ge2, bPre, sEnd, stR, cyR, cEnd, wEnd, hcR, hstR, hcyR, hrest⟩ :=
          ih (m - 1) (by omega) (by omega) (by omega) bEnd s2 c2 w2 inv2
        have hmul : w2Stage1PrefixCap cfg stage1TreeUB + d' * w2Stage1PrefixCap cfg stage1TreeUB =
            (d' + 1) * w2Stage1PrefixCap cfg stage1TreeUB := by ring
        exact ⟨mF, hmF_le, hmF_ge2, bPre, sEnd, (st1 + st2) + stR, (cy1 + cy2) + cyR, cEnd, wEnd,
          (hc1.trans hc2).trans hcR, by omega, by omega, hrest⟩
    · -- Not trimmed (`D[m] ≤ D[m - 1] * D[1]`): jump straight to `IDX_W2_SVP_LAUNCH_M`!
      have htr_f : decide (c1 ⟨.determinant, m - 1⟩ * c1 ⟨.determinant, 1⟩ < c1 ⟨.determinant, m⟩) = false := decide_eq_false htrim
      simp only [htr_f, Bool.not_false, ↓reduceIte] at hpc2 h2_p0
      have htrimLe : Hex.GramSchmidt.Int.gramDet bEnd m hmk ≤
          Hex.GramSchmidt.Int.gramDet bEnd (m - 1) (by omega) * Hex.GramSchmidt.Int.gramDet bEnd 1 hk1 := by
        rw [hc1_det (m - 1) (by omega), hc1_det 1 hk1, hc1_det m hmk] at htrim
        have : (Hex.GramSchmidt.Int.gramDet bEnd m hmk : Int) ≤
            (Hex.GramSchmidt.Int.gramDet bEnd (m - 1) (by omega) : Int) * (Hex.GramSchmidt.Int.gramDet bEnd 1 hk1 : Int) := by omega
        exact_mod_cast this
      have hle_d : w2Stage1PrefixCap cfg stage1TreeUB ≤ (d' + 1) * w2Stage1PrefixCap cfg stage1TreeUB :=
        Nat.le_mul_of_pos_left _ (by omega)
      exact ⟨m, hmk, by omega, bEnd, s2, st1 + st2, cy1 + cy2, c2, w2,
        hc1.trans hc2, by omega, by omega, hpc2, h2_29, h2_30.trans h1_30, h2_dest, h2_dim,
        hReal2, hWords2, h2_p0, hC1_2, ⟨sState1, hb1, hBnd1, hRed1, hView2⟩, hLat1, hFull1, hGP1,
        Or.inr ⟨by omega, htrimLe, bStart, hStartInd, hRun1⟩⟩

/-- **Stage-2 Exact SVP on `[0, m)` (`2 ≤ m ≤ k ≤ maxDim ≤ 64`)**:
executes `IDX_COMPUTE_WEIGHTS → ... → IDX_EXIT` (with ZERO LLL re-entry!) using `bkz_enum_at_profile_cap`
and proves `HermiteShortVector gammaNum gammaDen basis (bOut.row 0)` via `svp_prefix_hermiteShortVector_ce64`! -/

private theorem hermite_vol_exp_of_gTildeWin_le {k lo hi : Nat} (b : Hex.Matrix Int k k) (hind : b.independent)
    (hlen : 2 ≤ hi - lo) (hhi : hi ≤ k) {B : ℝ}
    (hg1 : gTildeWin b lo hi (by omega) hhi 1 (by omega) ≤ B) :
    (1 : ℝ) ≤ (Real.exp (B / 2)) ^ (2 * (hi - lo)) *
      (((Hex.GramSchmidt.Int.gramDet b hi hhi : ℝ) /
        (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) /
       ((Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) ^ (hi - lo)) := by
  let s := hi - lo
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hd_lo_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b hind lo (by omega)
  have hd_p1_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b hind (lo + 1) (by omega)
  have hd_hi_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b hi hhi : ℝ) := by
    exact_mod_cast gramDet_pos_all b hind hi hhi
  unfold gTildeWin at hg1
  simp only [Nat.cast_one] at hg1
  have hlog_mul : (s : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega) : ℝ) -
      Real.log (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) -
      (Real.log (Hex.GramSchmidt.Int.gramDet b hi hhi : ℝ) -
      Real.log (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) ≤ (s : ℝ) * B := by
    have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
    have hmul := mul_le_mul_of_nonneg_left hg1 hs_pos.le
    have hsimp : (s : ℝ) * (1 / (s : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet b hi hhi : ℝ) -
        Real.log (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ))) =
        Real.log (Hex.GramSchmidt.Int.gramDet b hi hhi : ℝ) -
        Real.log (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ) := by field_simp [hs_ne]
    linarith
  have hdiv_pos1 : 0 < (Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega) : ℝ) /
      (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ) := div_pos hd_p1_pos hd_lo_pos
  have hdiv_pos2 : 0 < (Hex.GramSchmidt.Int.gramDet b hi hhi : ℝ) /
      (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ) := div_pos hd_hi_pos hd_lo_pos
  have hlog_lhs :
      (s : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega) : ℝ) -
        Real.log (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) -
      (Real.log (Hex.GramSchmidt.Int.gramDet b hi hhi : ℝ) -
        Real.log (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) =
      Real.log (((Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) ^ s /
        ((Hex.GramSchmidt.Int.gramDet b hi hhi : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ))) := by
    rw [Real.log_div (pow_pos hdiv_pos1 s).ne' hdiv_pos2.ne', Real.log_pow,
      Real.log_div hd_p1_pos.ne' hd_lo_pos.ne', Real.log_div hd_hi_pos.ne' hd_lo_pos.ne']
  rw [hlog_lhs] at hlog_mul
  have hexp_le := Real.exp_le_exp.mpr hlog_mul
  rw [Real.exp_log (div_pos (pow_pos hdiv_pos1 s) hdiv_pos2)] at hexp_le
  have hexp_eq : Real.exp ((s : ℝ) * B) = (Real.exp (B / 2)) ^ (2 * s) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hexp_eq] at hexp_le
  have hrat_pos : 0 < ((Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega) : ℝ) /
      (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) ^ s := pow_pos hdiv_pos1 s
  have hmul_pos := mul_le_mul_of_nonneg_right hexp_le (div_pos hdiv_pos2 hrat_pos).le
  have hcancel :
      (((Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) ^ s /
        ((Hex.GramSchmidt.Int.gramDet b hi hhi : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ))) *
      (((Hex.GramSchmidt.Int.gramDet b hi hhi : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) /
        ((Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) ^ s) = 1 := by
    field_simp [hdiv_pos2.ne', hrat_pos.ne']
  rw [hcancel] at hmul_pos
  exact hmul_pos

private theorem blockGsRatio_sum_log_prefix {k : Nat} (sState : Hex.Internal.LLLState k k)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos stop : Nat) (hpos : pos < stop) (hstop : stop ≤ k) :
    ∀ t (ht : t ≤ stop - pos),
      ∑ u ∈ Finset.range t, Real.log (blockGsRatio sState pos stop hstop u) =
        (Real.log (Hex.GramSchmidt.Int.gramDet sState.b (pos + t) (by omega) : ℝ) -
         Real.log (Hex.GramSchmidt.Int.gramDet sState.b pos (by omega) : ℝ)) -
        (t : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet sState.b (pos + 1) (by omega) : ℝ) -
         Real.log (Hex.GramSchmidt.Int.gramDet sState.b pos (by omega) : ℝ))
  | 0, _ => by simp
  | t + 1, ht => by
      rw [Finset.sum_range_succ, blockGsRatio_sum_log_prefix sState hvalid hind pos stop hpos hstop t (by omega)]
      rw [blockGsRatio_eq_gramDet sState hvalid hind pos stop hpos hstop t (by omega)]
      have hd_pos : ∀ j (hj : j ≤ k), (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet sState.b j hj : ℝ) :=
        fun j hj => by exact_mod_cast gramDet_pos_all sState.b hind j hj
      have h1 := hd_pos (pos + t + 1) (by omega)
      have h2 := hd_pos (pos + t) (by omega)
      have h3 := hd_pos (pos + 1) (by omega)
      have h4 := hd_pos pos (by omega)
      rw [Real.log_div (div_pos h1 h2).ne' (div_pos h3 h4).ne',
          Real.log_div h1.ne' h2.ne', Real.log_div h3.ne' h4.ne']
      have hsub : pos + (t + 1) = pos + t + 1 := by omega
      rw [Hex.GramSchmidt.Int.gramDet_subst_val sState.b (pos + (t + 1)) (pos + t + 1) (by omega) (by omega) hsub]
      push_cast; ring

private theorem blockGsRatio_gTildeWin_eq {k : Nat} (sState : Hex.Internal.LLLState k k)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos stop : Nat) (hpos : pos < stop) (hstop : stop ≤ k) {t : Nat} (ht : t ≤ stop - pos) :
    (∑ u ∈ Finset.range t, Real.log (blockGsRatio sState pos stop hstop u)) -
      ((t : ℝ) / ((stop - pos : Nat) : ℝ)) *
        (∑ u ∈ Finset.range (stop - pos), Real.log (blockGsRatio sState pos stop hstop u)) =
      gTildeWin sState.b pos stop (by omega) hstop t ht := by
  rw [blockGsRatio_sum_log_prefix sState hvalid hind pos stop hpos hstop t ht,
      blockGsRatio_sum_log_prefix sState hvalid hind pos stop hpos hstop (stop - pos) le_rfl]
  have hs_ne : ((stop - pos : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hadd : pos + (stop - pos) = stop := by omega
  rw [Hex.GramSchmidt.Int.gramDet_subst_val sState.b (pos + (stop - pos)) stop (by omega) hstop hadd]
  unfold gTildeWin
  field_simp [hs_ne]; ring

private theorem blockGsRatio_sum_log_neg_eq {k : Nat} (sState : Hex.Internal.LLLState k k)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos stop : Nat) (hpos : pos < stop) (hstop : stop ≤ k) :
    -(∑ u ∈ Finset.range (stop - pos), Real.log (blockGsRatio sState pos stop hstop u)) =
      ((stop - pos : Nat) : ℝ) * gTildeWin sState.b pos stop (by omega) hstop 1 (by omega) := by
  have h := blockGsRatio_gTildeWin_eq sState hvalid hind pos stop hpos hstop (t := 1) (by omega)
  have h1 : ∑ u ∈ Finset.range 1, Real.log (blockGsRatio sState pos stop hstop u) = 0 := by
    simp [blockGsRatio_zero sState hvalid hind pos stop hpos hstop]
  rw [h1] at h
  have hs_ne : ((stop - pos : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : ((stop - pos : Nat) : ℝ) * (0 - ((1 : Nat) : ℝ) / ((stop - pos : Nat) : ℝ) *
      ∑ u ∈ Finset.range (stop - pos), Real.log (blockGsRatio sState pos stop hstop u)) =
      ((stop - pos : Nat) : ℝ) * gTildeWin sState.b pos stop (by omega) hstop 1 (by omega) :=
    congrArg (fun x => ((stop - pos : Nat) : ℝ) * x) h
  push_cast at hmul
  field_simp [hs_ne] at hmul
  linarith

private theorem w2_stage2_svp_at {maxDim S gammaNum gammaDen p k m : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S gammaNum gammaDen)
    (hden : 0 < gammaDen)
    (hce : gammaBarRatCE64 maxDim ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2)
    (hβ1_2 : 2 ≤ stage1Beta cfg)
    (ch1 : ChernoffSpec (stage1Beta cfg)) (stage2NodeUB : Nat)
    (hch1_le : ch1.nodeUB ≤ stage2NodeUB)
    (cSh rSh LloSh LhiSh : Nat)
    (hPrecondChk : ∀ s, stage1Beta cfg < s → s ≤ maxDim →
      ChernoffFarkas.shiftedK0PrecondCheckNat s cSh rSh LloSh LhiSh
        ((gsIterList s (stage1Beta cfg) 2525888 lnGbCENat64 cfg.tours).getD 1 0)
        ((gsIterList s (stage1Beta cfg) 2525888 lnGbCENat64 cfg.tours).getD (rSh + 1) 0)
        stage2NodeUB = true)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim) (hm2 : 2 ≤ m) (hmk : m ≤ k)
    (hm_beta : m ≤ cfg.beta)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (hpost2 : postInsertBoundCheck99Geom p k maxDim (2 ^ 128) = true)
    (bPre : Hex.Matrix Int k k) (sState : Hex.Internal.LLLState k k)
    (hbPre : sState.b = bPre) (hBound : TargetBounds.Boundary sState)
    (hRed : Hex.isLLLReduced bPre (99 / 100) (1 / 2))
    (hLat : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bPre v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v)
    (hFull : Hex.GramSchmidt.Int.gramDet bPre k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl)
    (hGP : GoodPrefixInv hk1 m hmk bPre)
    (hPrecond : m ≤ stage1Beta cfg ∨
      (stage1Beta cfg < m ∧
       Hex.GramSchmidt.Int.gramDet bPre m hmk ≤
         Hex.GramSchmidt.Int.gramDet bPre (m - 1) (by omega) * Hex.GramSchmidt.Int.gramDet bPre 1 hk1 ∧
       ∃ bStart : Hex.Matrix Int k k, bStart.independent ∧
         WindowBkzRunRel hk1 hβ1_2 0 m hmk (99 / 100) (by norm_num) (by norm_num) bStart bPre cfg.tours))
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (hView : Controller64.NativeView (CellPlan64.project baseCells) sState)
    (hC1 : baseCells constantOne = 1)
    (hp1 : words ⟨.persist, PERSIST_ACTIVE⟩ = 1#64)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_COMPUTE_WEIGHTS)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k gammaNum gammaDen))
    (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hdest : s0.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k))
    (hdim : s0.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) 2) = BitVec.ofNat 64 k)
    (hPos0 : s0.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) SLOT_POS) = BitVec.ofNat 64 0)
    (hStop0 : s0.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) SLOT_STOP) = BitVec.ofNat 64 m)
    (hS0 : s0.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) SLOT_S) = BitVec.ofNat 64 m)
    (hF0 : s0.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) SLOT_FOUND) = BitVec.ofNat 64 0)
    (hReal0 : CellHeap64.Realizes s0 (bkzHeap p k gammaNum gammaDen) baseCells)
    (hWords0 : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg (bkzHeap p k gammaNum gammaDen)) = words w) :
    ∃ (bOut : Hex.Matrix Int k k) (t : State) (steps cycles : Nat) (cEx : Cell → Int),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S gammaNum gammaDen)) s0 t steps cycles ∧
      steps ≤ w2Stage2Cap cfg stage2NodeUB ∧ cycles ≤ w2Stage2Cap cfg stage2NodeUB ∧
      t.pc = pcAt IDX_EXIT ∧
      CellHeap64.Realizes t (bkzHeap p k gammaNum gammaDen) cEx ∧
      t.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k gammaNum gammaDen) ∧
      t.getReg .x30 = BitVec.ofNat 64 k ∧
      t.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
      t.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) 2) = BitVec.ofNat 64 k ∧
      (∀ i : Fin k, cEx (CellStaging64.basis 0 i.val) = (bOut.row ⟨0, hk1⟩)[i]) ∧
      HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk1⟩)[i]) := by
  have hk64 : k ≤ 64 := (hkp.trans hp).trans hs.maxDim_le
  have hk256 : k ≤ 256 := hk64.trans (by decide)
  have hk64 : k ≤ 64 := (hkp.trans hp).trans hs.maxDim_le
  have hk_cfg : k ≤ cfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have hβ64 : cfg.beta ≤ 64 := le_trans hs.cfg_valid.2.2.2.1 hs.cfg_valid.2.1
  have hβ1_64 : stage1Beta cfg ≤ 64 := by unfold stage1Beta; split_ifs <;> omega
  have acc := hs.access hkp hp
  have hdetPow : DetPow32Bound sState := by
    intro j; rw [hBound.valid.d_eq j.val j.isLt]
    exact lll_reduced_gramDet_pow32_le (bkzFromBasis basis) sState.b hk1 hk64 (hbPre ▸ hFull)
      (inputBasis_rowNorm_le_two_pow_70 basis hkp (hp.trans hs.maxDim_le) hinput) (hbPre ▸ hRed) j.val (by omega)
  have hctx : EnumCtx cfg (some (bkzExtRegs cfg p k S gammaNum gammaDen)) (bkzHeap p k gammaNum gammaDen) k 0 m sState :=
    ⟨hs.cfg_valid, hk_cfg, by omega, hmk, by omega, hBound, hdetPow, by rw [hbPre]; exact hRed, acc⟩
  -- Build the certified `ChernoffProfile (m - 0) (blockGsRatio sState 0 m hmk)` with `nodeUB ≤ stage2NodeUB`!
  have hprof : ∃ ch : ChernoffProfile (m - 0) (blockGsRatio sState 0 m hmk), ch.nodeUB ≤ stage2NodeUB := by
    rcases hPrecond with hm_le | ⟨hm_gt, htrimLe, bStart, hStartInd, hRun⟩
    · refine ⟨ch1.toProfile (by omega) (by omega) (fun u hu => blockGsRatio_lll_pow hctx u hu), hch1_le⟩
    · have hm_max : m ≤ maxDim := hmk.trans (hkp.trans hp)
      have hchk_m := hPrecondChk m hm_gt hm_max
      have hr_le : rSh + 1 ≤ m := ChernoffFarkas.shiftedK0PrecondCheckNat_r_le hchk_m
      set u1Nat := (gsIterList m (stage1Beta cfg) 2525888 lnGbCENat64 cfg.tours).getD 1 0
      set ur1Nat := (gsIterList m (stage1Beta cfg) 2525888 lnGbCENat64 cfg.tours).getD (rSh + 1) 0
      have hgt1 := windowBkzRunRel_ce64_gsVec_le hβ1_64 (by omega) hmk hRun hStartInd 1 (by omega)
      have hgtr1 := windowBkzRunRel_ce64_gsVec_le hβ1_64 (by omega) hmk hRun hStartInd (rSh + 1) (by omega)
      have hu1_eq := blockGsRatio_sum_log_neg_eq sState hBound.valid hBound.independent 0 m (by omega) hmk
      have hur1_eq := blockGsRatio_gTildeWin_eq sState hBound.valid hBound.independent 0 m (by omega) hmk (t := rSh + 1) (by omega)
      have hu1 : -(∑ j ∈ Finset.range (m - 0), Real.log (blockGsRatio sState 0 m hmk j)) ≤
          ((m - 0 : Nat) : ℝ) * ((u1Nat : ℝ) / 16777216) := by
        rw [hu1_eq, hbPre]
        exact mul_le_mul_of_nonneg_left (by simpa [u1Nat] using hgt1) (Nat.cast_nonneg _)
      have hur1 : (∑ j ∈ Finset.range (rSh + 1), Real.log (blockGsRatio sState 0 m hmk j)) -
          (((rSh + 1 : Nat) : ℝ) / ((m - 0 : Nat) : ℝ)) *
            (∑ j ∈ Finset.range (m - 0), Real.log (blockGsRatio sState 0 m hmk j)) ≤
          (ur1Nat : ℝ) / 16777216 := by
        rw [hur1_eq, hbPre]
        simpa [ur1Nat] using hgtr1
      have htrim' : Hex.GramSchmidt.Int.gramDet sState.b m hmk * Hex.GramSchmidt.Int.gramDet sState.b 0 (by omega) ≤
          Hex.GramSchmidt.Int.gramDet sState.b (m - 1) (by omega) * Hex.GramSchmidt.Int.gramDet sState.b (0 + 1) (by omega) := by
        rw [hbPre, Hex.GramSchmidt.Int.gramDet_zero, mul_one]; simpa using htrimLe
      refine ⟨ChernoffFarkas.mkShiftedK0PrecondProfile (by simpa [u1Nat, ur1Nat] using hchk_m)
        (fun u hu => blockGsRatio_pos sState hBound.valid hBound.independent 0 m (by omega) hmk u hu)
        (blockGsRatio_zero sState hBound.valid hBound.independent 0 m (by omega) hmk)
        (fun u hu => blockGsRatio_lll_step sState hBound.valid hBound.independent (hbPre ▸ hRed) 0 m (by omega) hmk u hu)
        (blockGsRatio_trim sState hBound.valid hBound.independent 0 m (by omega) hmk htrim')
        hu1 hur1, le_rfl⟩
  obtain ⟨ch, hch_le⟩ := hprof
  -- Execute Stage-2 enumeration (`bkz_enum_at_profile_cap`)
  obtain ⟨found, zBest, s1, st1, cy1, baseCells1, words1, hc1, hst1, hcy1, hpc1, hReal1, hWords1,
      hNonWide1, hPer1, hsl01, h1_29, h1_30, hBestZ1, hzNe, hz51, hOpt1, hLt1, hEqU0⟩ :=
    bkz_enum_at_profile_cap hctx ch hβ64 hView hC1 s0 hpc0 h29 hPos0 hStop0 (by simpa using hS0) hF0 hReal0 hWords0
  have hcap_le : enumCyclesBoundAt cfg (2 * enumNodeCapAt cfg 0 m * ch.nodeUB) ≤
      enumCyclesBoundAt cfg (2 * enumNodeCapAt cfg 0 cfg.maxDim * stage2NodeUB) := by
    have hnc := enumNodeCapAt_mono_stop (pos := 0) hs.cfg_valid.2.1 (hmk.trans hk_cfg) le_rfl
    have hmul : 2 * enumNodeCapAt cfg 0 m * ch.nodeUB ≤ 2 * enumNodeCapAt cfg 0 cfg.maxDim * stage2NodeUB :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hnc) hch_le
    unfold enumCyclesBoundAt; omega
  have h1_dest : s1.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
    (hsl01 1 (by decide)).trans hdest
  have h1_dim : s1.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) 2) = BitVec.ofNat 64 k :=
    (hsl01 2 (by decide)).trans hdim
  have h1_pos : s1.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) SLOT_POS) = BitVec.ofNat 64 0 :=
    (hsl01 SLOT_POS (by unfold SLOT_POS; omega)).trans hPos0
  have h1_s : s1.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) SLOT_S) = BitVec.ofNat 64 m :=
    (hsl01 SLOT_S (by unfold SLOT_S; omega)).trans hS0
  have h1_p0 : words1 ⟨.persist, PERSIST_ACTIVE⟩ = 1#64 :=
    (hPer1 PERSIST_ACTIVE (by unfold PERSIST_ACTIVE; omega)).trans hp1
  have hofValid : (Hex.Internal.LLLState.ofBasis bPre).Valid := HexLLLTheory.LLLState.ofBasis_valid bPre
  have hnorm_of : ∀ w : Fin (m - 0) → Int,
      blockClearedNorm (Hex.Internal.LLLState.ofBasis bPre) 0 m hmk w =
        blockClearedNorm sState 0 m hmk w := fun w =>
    blockClearedNorm_eq_of_valid (Hex.Internal.LLLState.ofBasis bPre) sState hofValid hBound.valid hbPre.symm 0 m hmk w
  cases found with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc1
    obtain ⟨s1t, hc1t, hpc1t, hm1t, hr1t⟩ := blk20_tramp_at (cfg := cfg) (regions := some (bkzExtRegs cfg p k S gammaNum gammaDen)) s1 hpc1
    obtain ⟨s2, bs2, hc2, hbs2, hpc2, hm12, h2_29, h2_30⟩ :=
      blk29_w2NoImprove_phase1_at hs.cfg_valid h1_p0 s1t hpc1t ((hr1t .x29).trans h1_29)
        (CellHeap64.realizes_of_memory hReal1 hm1t) (fun w hw => (congrFun hm1t _).trans (hWords1 w hw)) acc
    have hm1_2 : s2.mem = s1.mem := hm12.trans hm1t
    have hsvp : (Hex.GramSchmidt.Int.gramDet bPre 1 hk1 : ℝ) ^ m ≤
        (gammaBarRatCE64 m : ℝ) ^ m * (Hex.GramSchmidt.Int.gramDet bPre m hmk : ℝ) := by
      have h0 := no_improve_gramDet_pow_le_ce64 bPre (hbPre ▸ hBound.independent) 0 m (by omega) hmk (by omega) fun w hw => by
        rw [hnorm_of, hnorm_of, ← hEqU0 rfl]; exact hOpt1 w hw
      have hd0 : (Hex.GramSchmidt.Int.gramDet bPre 0 (by omega) : ℝ) = 1 := by rw [Hex.GramSchmidt.Int.gramDet_zero]; simp
      simpa [hd0] using h0
    have hQual := svp_prefix_hermiteShortVector_ce64 hmk (by omega) (hkp.trans hp) hs.maxDim_le
      gammaNum gammaDen hden hce basis hinput.1 bPre bPre (hbPre ▸ hBound.independent) hLat hFull hFull hGP le_rfl hsvp
    refine ⟨bPre, s2, _, _, baseCells1, (hc1.trans hc1t).trans hc2,
      by unfold w2Stage2Cap; omega, by unfold w2Stage2Cap; omega, hpc2,
      CellHeap64.realizes_of_memory hReal1 hm1_2, h2_29, h2_30.trans ((hr1t .x30).trans (h1_30.trans h30)),
      (congrFun hm1_2 _).trans h1_dest, (congrFun hm1_2 _).trans h1_dim,
      fun i => (hNonWide1 (CellStaging64.basis 0 i.val) (by simp [CellStaging64.basis])).trans (hbPre ▸ hView.basis ⟨0, hk1⟩ i), hQual⟩
  | true =>
    simp only [↓reduceIte] at hpc1
    have hlt_u0 := hLt1 rfl
    have ⟨⟨B0, hB0, hFit128⟩, _⟩ := postInsert_bound_of_norm_le_unit0_gen basis hinput sState
      hBound.valid hBound.independent (by rw [hbPre]; exact hLat) (hbPre ▸ hRed)
      0 m (by omega) hmk (by omega) zBest hzNe hlt_u0.le hpost2
    have hSumBound : InsertExecution.sweepSum (m - 0) (InsertExecution.zAbs zBest) (m - 0) < 2 ^ 60 := by
      have hzNat : ∀ u : Fin (m - 0), InsertExecution.zAbs zBest u ≤ 2 ^ 51 := fun u => by
        unfold InsertExecution.zAbs; have h := hz51 u; rw [Int.abs_eq_natAbs] at h; exact_mod_cast h.le
      have h1 := sweepSum_le_mul (InsertExecution.zAbs zBest) hzNat (m - 0) le_rfl
      have h2 : m - 0 ≤ 64 := by omega
      have h3 : (m - 0) * 2 ^ 51 ≤ 64 * 2 ^ 51 := Nat.mul_le_mul_right _ h2
      omega
    have ⟨hFuelCap, hFuelTerm⟩ := pairFuel_cap_and_term (k := k) zBest hSumBound
    have hBas1 : ∀ i j : Fin k, baseCells1 (CellStaging64.basis i.val j.val) = (sState.b.row i)[j] := fun i j =>
      (hNonWide1 (CellStaging64.basis i.val j.val) (by simp [CellStaging64.basis])).trans (hView.basis i j)
    -- Insert WITHOUT LLL re-entry (`bkz_insert_only_at`), then `blk19_tramp → blk28_phase1 → IDX_EXIT`!
    obtain ⟨s2, st2, cy2, baseCells2, words2, hc2, hst2, hcy2, hpc2, hReal2, hWords2, hBas2, _, hPer2, h2_sl54, h2_29, h2_30⟩ :=
      InsertExecution.bkz_insert_only_at (pairCap := 122) hs.cfg_valid hk1 hk256 (by omega) (by omega)
        (by omega) sState.b zBest pairFuel hB0 (by simpa using hFit128) hSumBound hFuelCap hFuelTerm hBas1 hBestZ1
        (bkzBlockSlices cfg) s1 hpc1 h1_29 (h1_30.trans h30) h1_dim h1_pos (by simpa using h1_s) hReal1 hWords1 acc
    have h2_p0 : words2 ⟨.persist, PERSIST_ACTIVE⟩ = 1#64 := (hPer2 ⟨.persist, PERSIST_ACTIVE⟩ rfl).trans h1_p0
    obtain ⟨s2t, hc2t, hpc2t, hm2t, hr2t⟩ := blk19_tramp_at (cfg := cfg) (regions := some (bkzExtRegs cfg p k S gammaNum gammaDen)) s2 hpc2
    obtain ⟨s3, bs3, hc3, hbs3, hpc3, hm23, h3_29, h3_30⟩ :=
      blk28_w2Reenter_phase1_at hs.cfg_valid h2_p0 s2t hpc2t ((hr2t .x29).trans h2_29)
        (CellHeap64.realizes_of_memory hReal2 hm2t) (fun w hw => (congrFun hm2t _).trans (hWords2 w hw)) acc
    have hm2_3 : s3.mem = s2.mem := hm23.trans hm2t
    let bOut := euclideanInsert bPre 0 m zBest
    have hbOut_eq : InsertExecution.euclidInsert pairFuel sState.b 0 (0 + (m - 0)) (fun u => zBest ⟨u.val, by omega⟩) = bOut := by
      rw [euclidInsert_eq_euclideanInsert, hbPre]; dsimp only [bOut]
      have hgen : ∀ (stop' : Nat) (heq : stop' = m) (z' : Fin (stop' - 0) → Int)
          (hz' : ∀ u : Fin (stop' - 0), z' u = zBest ⟨u.val, by omega⟩),
          euclideanInsert bPre 0 stop' z' = euclideanInsert bPre 0 m zBest := by
        intro stop' heq z' hz'; subst heq; have : z' = zBest := funext fun u => hz' u; subst this; rfl
      exact hgen (0 + (m - 0)) (by omega) _ (fun _ => rfl)
    have hOutInd : bOut.independent := euclideanInsert_independent bPre 0 m zBest (hbPre ▸ hBound.independent)
    have hOutLat : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bOut v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v :=
      fun v => (euclideanInsert_memLattice_iff bPre 0 m zBest v).trans (hLat v)
    have hOutFull : Hex.GramSchmidt.Int.gramDet bOut k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl :=
      (euclideanInsert_fullDet bPre 0 m hmk zBest).trans hFull
    have hd1_le : Hex.GramSchmidt.Int.gramDet bOut 1 hk1 ≤ Hex.GramSchmidt.Int.gramDet bPre 1 hk1 :=
      euclideanInsert_gramDet_one_le (by omega) hmk bPre (hbPre ▸ hBound.independent) zBest hzNe
        (by rw [hnorm_of, hnorm_of]; exact hlt_u0.le)
    have hsvp : (Hex.GramSchmidt.Int.gramDet bOut 1 hk1 : ℝ) ^ m ≤
        (gammaBarRatCE64 m : ℝ) ^ m * (Hex.GramSchmidt.Int.gramDet bPre m hmk : ℝ) := by
      have hshort := blockClearedNorm_optimal_projected_pow_le_ce64 bPre (hbPre ▸ hBound.independent) 0 m (by omega) hmk (by omega) zBest
        (fun w hw => by rw [hnorm_of, hnorm_of]; exact hOpt1 w hw)
      have hpow := euclideanInsert_gramDet_pow_le gammaBarRatCE64 bPre 0 m (by omega) hmk (hbPre ▸ hBound.independent) zBest hzNe hshort
      have hd0 : (Hex.GramSchmidt.Int.gramDet bPre 0 (by omega) : ℝ) = 1 := by rw [Hex.GramSchmidt.Int.gramDet_zero]; simp
      simpa [bOut, hd0] using hpow
    have hQual := svp_prefix_hermiteShortVector_ce64 hmk (by omega) (hkp.trans hp) hs.maxDim_le
      gammaNum gammaDen hden hce basis hinput.1 bPre bOut hOutInd hOutLat hFull hOutFull hGP hd1_le hsvp
    have hins_st : st2 ≤ insertOnlyCap cfg := by
      have h1 : (m - 0) * (k * 167 + 60) ≤ cfg.beta * (cfg.maxDim * 171 + 60) :=
        Nat.mul_le_mul (by omega) (by have := Nat.mul_le_mul hk_cfg (by decide : 167 ≤ 171); omega)
      have h2 : (m - 0 - 1) * (122 * (k * 1160 + 120) + 40) ≤ cfg.beta * (122 * (cfg.maxDim * 1170 + 130) + 40) :=
        Nat.mul_le_mul (by omega) (by have := Nat.mul_le_mul hk_cfg (by decide : 1160 ≤ 1170); omega)
      unfold insertOnlyCap; omega
    have hins_cy : cy2 ≤ insertOnlyCap cfg := by
      have h1 : (m - 0) * (k * 171 + 60) ≤ cfg.beta * (cfg.maxDim * 171 + 60) :=
        Nat.mul_le_mul (by omega) (by have := Nat.mul_le_mul_right 171 hk_cfg; omega)
      have h2 : (m - 0 - 1) * (122 * (k * 1170 + 130) + 40) ≤ cfg.beta * (122 * (cfg.maxDim * 1170 + 130) + 40) :=
        Nat.mul_le_mul (by omega) (by have := Nat.mul_le_mul_right 1170 hk_cfg; omega)
      unfold insertOnlyCap; omega
    refine ⟨bOut, s3, _, _, baseCells2, ((hc1.trans hc2).trans hc2t).trans hc3,
      by unfold w2Stage2Cap; omega, by unfold w2Stage2Cap; omega, hpc3,
      CellHeap64.realizes_of_memory hReal2 hm2_3, h3_29, h3_30.trans ((hr2t .x30).trans h2_30),
      (congrFun hm2_3 _).trans ((h2_sl54 1 (by decide)).trans h1_dest),
      (congrFun hm2_3 _).trans ((h2_sl54 2 (by decide)).trans h1_dim),
      fun i => by rw [hBas2 ⟨0, hk1⟩ i, hbOut_eq], hQual⟩

/-! ## Section 5: Master Execution Theorem & `RiscvPrefixCertificate` for Milestone-1 Exact SVP (`d ≤ 64`) -/

theorem w2_svp_execute_at {maxDim S gammaNum gammaDen : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S gammaNum gammaDen)
    (hmax_le_beta : maxDim ≤ cfg.beta)
    (hβ1_2 : 2 ≤ stage1Beta cfg) (htours1 : 1 ≤ cfg.tours) (htours_lt : cfg.tours < 2 ^ 33)
    (hgammaDen : 0 < gammaDen)
    (hce : gammaBarRatCE64 maxDim ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2)
    (ch1 : ChernoffSpec (stage1Beta cfg)) (stage1TreeUB stage2NodeUB : Nat)
    (hch1_le : ch1.nodeUB ≤ stage2NodeUB)
    (htree1 : ∀ j sLen, j + sLen ≤ cfg.maxDim → 2 ≤ sLen → sLen ≤ stage1Beta cfg →
      Real.exp (ch1.c : ℝ) * (chernoffTS cfg j (j + sLen) ch1.fZ ch1.fP (sLen - 1) : ℝ) ≤ (stage1TreeUB : ℝ))
    (cSh rSh LloSh LhiSh : Nat)
    (hPrecondChk : ∀ s, stage1Beta cfg < s → s ≤ maxDim →
      ChernoffFarkas.shiftedK0PrecondCheckNat s cSh rSh LloSh LhiSh
        ((gsIterList s (stage1Beta cfg) 2525888 lnGbCENat64 cfg.tours).getD 1 0)
        ((gsIterList s (stage1Beta cfg) 2525888 lnGbCENat64 cfg.tours).getD (rSh + 1) 0)
        stage2NodeUB = true)
    (hpost1 : ∀ j, 1 ≤ j → j ≤ maxDim → postInsertBoundCheck99Geom maxDim j (stage1Beta cfg) (2 ^ 89) = true)
    (hpost2 : ∀ j, 1 ≤ j → j ≤ maxDim → postInsertBoundCheck99Geom maxDim j maxDim (2 ^ 128) = true)
    (budget : Nat) (hbudget : w2TotalCyclesCap cfg stage1TreeUB stage2NodeUB ≤ budget)
    {k : Nat} (p : Nat) (basis : Basis k)
    (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ maxDim) (hinput : RiscvDimensionInput p basis) :
    let result := execute (bkzImage cfg) budget
      (riscvDimensionInitial p (bkzImage cfg) basis S gammaNum gammaDen)
      (some (bkzExtRegs cfg p k S gammaNum gammaDen))
    result.exit = .success ∧
    HermiteShortVector gammaNum gammaDen basis (riscvDimensionOutput p k gammaNum gammaDen result.state) ∧
    result.cycles ≤ budget := by
  have hp256 : p ≤ 256 := (hp.trans hs.maxDim_le).trans (by decide)
  have hk256 : k ≤ 256 := hkp.trans hp256
  have hsub := hs.tightRegions_sub hkp hp
  have hf := hs.layout_facts hkp hp
  have acc := hs.access hkp hp
  let sInit := riscvDimensionInitial p (bkzImage cfg) basis S gammaNum gammaDen
  have hStart := CellStartup64.input_at (hs.input_data basis hk0 hkp hp)
  have hStartNotTrap : ¬ OutputTrap (CellStartup64.inputState k (inputLimbs p) sInit) := by
    intro ht; have hpc := hStart.pc
    rcases ht with ⟨i, hi1, hi2, hpi⟩ | ⟨i, hi1, hi2, hpi, _⟩
    · rw [hpc] at hpi; have := congrArg BitVec.toNat hpi
      unfold pcAt at this; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
    · rw [hpc] at hpi; have := congrArg BitVec.toNat hpi
      unfold pcAt at this; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
  obtain ⟨hcStart, hFrameStart⟩ := transport_core (bkzImage_patched cfg) hsub hStart.execution hStartNotTrap
  have hStartWords : ∀ w : BkzWord, w.placed cfg →
      (CellStartup64.inputState k (inputLimbs p) sInit).getMem (w.address cfg (bkzHeap p k gammaNum gammaDen)) = 0#64 :=
    fun w hw => (hFrameStart _ (bkzWord_outside_tightRegions cfg w hw hf.2.2.2.1)).trans (bkz_initial_words_zero hs basis hkp hp w hw)
  have hStartConst : CellLovasz64.Constants (CellStartup64.loadedValues sInit DIMENSION_INPUT_BASE k (inputLimbs p)) :=
    ⟨CellStartup64.loaded_constants sInit DIMENSION_INPUT_BASE k (inputLimbs p) ⟨3, by decide⟩,
     CellStartup64.loaded_constants sInit DIMENSION_INPUT_BASE k (inputLimbs p) ⟨2, by decide⟩⟩
  have hStartC1 : CellStartup64.loadedValues sInit DIMENSION_INPUT_BASE k (inputLimbs p) constantOne = 1 :=
    CellStartup64.loaded_constants sInit DIMENSION_INPUT_BASE k (inputLimbs p) ⟨1, by decide⟩
  have hStartBnd := CellRiscv64.startup_bounds k (inputLimbs p) (CellAbi64.widths p hp256).2.1 hk256
  have hInitBound : TargetBounds.EntryBound (bkzFromBasis basis) :=
    TargetBounds.fromBasis_entries hkp (hp.trans hs.maxDim_le) basis hinput
  have hInitInd : (bkzFromBasis basis).independent := bkzFromBasis_independent basis hinput.1
  -- Initial LLL → `IDX_W2_ENTRY`
  obtain ⟨s2, st2, cy2, c2, sState2, hc2, hst2, hcy2, hpc2, hReal2, hWords2, _,
      h2_29, h2_30, h2_dest, h2_dim, hConst2, hC1_2, h2_b, h2_bound, h2_red, h2_view⟩ :=
    w2_reenter_lll_at hs hk0 hkp hp (bkzFromBasis basis) hInitBound hInitInd
      (bkz_loaded_stores hs basis hkp hp hinput) hStartConst hStartC1
      (CellStartup64.inputState k (inputLimbs p) sInit) hStart.pc hStart.global hStart.dimension
      hStart.destination hStart.size hStart.realizes hStartWords
  have hlat2 : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice sState2.b v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v := by
    rw [h2_b]; exact Hex.lllNative_memLattice_iff _ (99 / 100) (by norm_num) (by norm_num) hk0
  have hfull2 : Hex.GramSchmidt.Int.gramDet sState2.b k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl := by
    rw [h2_b]; exact lllNative_fullDet _ (99 / 100) (by norm_num) (by norm_num) hk0 hInitInd
  -- `blk24_w2Entry_first_at → blk25_w2EntryFirst_at`
  obtain ⟨s2b, bs2b, hc2b, hbs2b, hpc2b, hm2b, h2b_29, h2b_30⟩ :=
    blk24_w2Entry_first_at hs.cfg_valid rfl s2 hpc2 h2_29 hReal2 hWords2 acc
  obtain ⟨s3, bs3, w3, hc3, hbs3, hpc3, hReal3, hWords3, h3_gt, hsl23, h3_29, h3_30⟩ :=
    blk25_w2EntryFirst_at hs.cfg_valid hk0 hk256 s2b hpc2b h2b_29 (h2b_30.trans h2_30)
      (CellHeap64.realizes_of_memory hReal2 hm2b) (fun w hw => (congrFun hm2b _).trans (hWords2 w hw)) acc
  have h3_dest : s3.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
    (hsl23 1 (by decide)).trans ((congrFun hm2b _).trans h2_dest)
  have h3_dim : s3.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) 2) = BitVec.ofNat 64 k :=
    (hsl23 2 (by decide)).trans ((congrFun hm2b _).trans h2_dim)
  have hpost1_p := postInsertBoundCheck99Geom_mono_p hp (hpost1 k hk0 (hkp.trans hp))
  have hpost2_p := postInsertBoundCheck99Geom_mono_p hp (hpost2 k hk0 (hkp.trans hp))
  -- Reach `IDX_EXIT` across the 3 branches (`k = 1`, `2 ≤ k ≤ stage1Beta`, `stage1Beta < k`)
  have hReachExit :
      ∃ (bOut : Hex.Matrix Int k k) (sEx : State) (stEx cyEx : Nat) (cEx : Cell → Int),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S gammaNum gammaDen)) sInit sEx stEx cyEx ∧
        stEx ≤ CellRiscv64.coreBudget + 64 + (cfg.maxDim - stage1Beta cfg) * w2Stage1PrefixCap cfg stage1TreeUB + w2Stage2Cap cfg stage2NodeUB ∧
        cyEx ≤ CellRiscv64.coreBudget + 64 + (cfg.maxDim - stage1Beta cfg) * w2Stage1PrefixCap cfg stage1TreeUB + w2Stage2Cap cfg stage2NodeUB ∧
        sEx.pc = pcAt IDX_EXIT ∧
        CellHeap64.Realizes sEx (bkzHeap p k gammaNum gammaDen) cEx ∧
        sEx.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k gammaNum gammaDen) ∧
        sEx.getReg .x30 = BitVec.ofNat 64 k ∧
        sEx.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
        sEx.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) 2) = BitVec.ofNat 64 k ∧
        (∀ i : Fin k, cEx (CellStaging64.basis 0 i.val) = (bOut.row ⟨0, hk0⟩)[i]) ∧
        HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk0⟩)[i]) := by
    have hcb := init_add_native_le_coreBudget
    by_cases hk1 : k = 1
    · rw [ite_eq_left hk1] at hpc3
      have hsvp1 : (Hex.GramSchmidt.Int.gramDet sState2.b 1 hk0 : ℝ) ^ (1 : Nat) ≤
          (gammaBarRatCE64 1 : ℝ) ^ (1 : Nat) * (Hex.GramSchmidt.Int.gramDet sState2.b 1 hk0 : ℝ) := by
        have hg1 : (gammaBarRatCE64 1 : ℝ) = 1 := by unfold gammaBarRatCE64 gammaBarCENum64 gammaBarCENum; norm_num
        simp [hg1]
      have hQual := svp_prefix_hermiteShortVector_ce64 (m := 1) hk0 le_rfl (hkp.trans hp) hs.maxDim_le
        gammaNum gammaDen hgammaDen hce basis hinput.1 sState2.b sState2.b h2_bound.independent
        hlat2 hfull2 hfull2 (by subst hk1; exact goodPrefixInv_init le_rfl sState2.b) le_rfl hsvp1
      refine ⟨sState2.b, s3, _, _, c2, (((hcStart.trans hc2).trans hc2b).trans hc3),
        by omega, by omega,
        hpc3, hReal3, h3_29, h3_30, h3_dest, h3_dim, fun i => h2_view.basis ⟨0, hk0⟩ i, hQual⟩
    · rw [ite_eq_right hk1] at hpc3
      by_cases hkle : k ≤ stage1Beta cfg
      · rw [ite_eq_left hkle] at hpc3
        obtain ⟨s4, bs4, w4, hc4, hbs4, hpc4, hReal4, hWords4, h4_p1, h4_pos, h4_stop, h4_s, h4_f, hsl34, h4_29, h4_30⟩ :=
          blk32_w2SvpLaunch_k_at hs.cfg_valid s3 hpc3 h3_29 h3_30 hReal3 hWords3 acc
        obtain ⟨bOut, sEx, stS2, cyS2, cEx, hcS2, hstS2, hcyS2, hpcE, hRealE, hE29, hE30, hEdest, hEdim, hEbas, hQual⟩ :=
          w2_stage2_svp_at hs hgammaDen hce hβ1_2 ch1 stage2NodeUB hch1_le cSh rSh LloSh LhiSh hPrecondChk
            hk0 hkp hp (by omega) le_rfl ((hkp.trans hp).trans hmax_le_beta) basis hinput hpost2_p
            sState2.b sState2 rfl h2_bound h2_red hlat2 hfull2 (goodPrefixInv_init hk0 sState2.b) (Or.inl hkle)
            h2_view hC1_2 h4_p1 s4 hpc4 h4_29 h4_30 ((hsl34 1 (by decide)).trans h3_dest) ((hsl34 2 (by decide)).trans h3_dim)
            h4_pos h4_stop h4_s h4_f hReal4 hWords4
        refine ⟨bOut, sEx, _, _, cEx, ((((hcStart.trans hc2).trans hc2b).trans hc3).trans hc4).trans hcS2,
          by omega, by omega,
          hpcE, hRealE, hE29, hE30, hEdest, hEdim, hEbas, hQual⟩
      · rw [ite_eq_right hkle] at hpc3
        obtain ⟨h3_p0, h3_tour, h3_pos, h3_ch⟩ := h3_gt (by omega)
        have inv3 : W2Stage1Inv (maxDim := maxDim) (S := S) (a := gammaNum) (b := gammaDen) (p := p)
            cfg hk0 basis k le_rfl 0 0 false sState2.b s3 c2 w3 :=
          ⟨hpc3, h3_29, h3_30, h3_dest, h3_dim, h3_tour, h3_pos, h3_ch,
           hReal3, hWords3, h3_p0, hConst2, hC1_2, ⟨sState2, rfl, h2_bound, h2_red, h2_view⟩,
           hlat2, hfull2, goodPrefixInv_init hk0 sState2.b⟩
        obtain ⟨mF, hmF_le, hmF_ge2, bPre, s4, stT, cyT, c4, w4, hcT, hstT, hcyT, hpc4, h4_29, h4_30, h4_dest, h4_dim,
            hReal4, hWords4, h4_p0, hC1_4, ⟨sState4, hb4, hBnd4, hRed4, hView4⟩, hLat4, hFull4, hGP4, hPrecond4⟩ :=
          w2_trim_loop_at hs hβ1_2 htours1 htours_lt ch1 stage1TreeUB htree1 hk0 hkp hp basis hinput hpost1_p
            (k - stage1Beta cfg) k le_rfl (by omega) (by omega) sState2.b s3 c2 w3 inv3
        obtain ⟨s5, bs5, w5, hc5, hbs5, hpc5, hReal5, hWords5, h5_p1, h5_pos, h5_stop, h5_s, h5_f, hsl45, h5_29, h5_30⟩ :=
          blk32_w2SvpLaunch_m_at hs.cfg_valid h4_p0 s4 hpc4 h4_29 hReal4 hWords4 acc
        obtain ⟨bOut, sEx, stS2, cyS2, cEx, hcS2, hstS2, hcyS2, hpcE, hRealE, hE29, hE30, hEdest, hEdim, hEbas, hQual⟩ :=
          w2_stage2_svp_at hs hgammaDen hce hβ1_2 ch1 stage2NodeUB hch1_le cSh rSh LloSh LhiSh hPrecondChk
            hk0 hkp hp hmF_ge2 hmF_le (hmF_le.trans ((hkp.trans hp).trans hmax_le_beta)) basis hinput hpost2_p
            bPre sState4 hb4 hBnd4 hRed4 hLat4 hFull4 hGP4 hPrecond4
            hView4 hC1_4 h5_p1 s5 hpc5 h5_29 (h5_30.trans h4_30)
            ((hsl45 1 (by decide)).trans h4_dest) ((hsl45 2 (by decide)).trans h4_dim)
            h5_pos h5_stop h5_s h5_f hReal5 hWords5
        have htrim_le : (k - stage1Beta cfg) * w2Stage1PrefixCap cfg stage1TreeUB ≤
            (cfg.maxDim - stage1Beta cfg) * w2Stage1PrefixCap cfg stage1TreeUB :=
          Nat.mul_le_mul_right _ (by have := (hkp.trans hp).trans hs.dim_le_cfg; omega)
        refine ⟨bOut, sEx, _, _, cEx, (((((hcStart.trans hc2).trans hc2b).trans hc3).trans hcT).trans hc5).trans hcS2,
          by omega, by omega,
          hpcE, hRealE, hE29, hE30, hEdest, hEdim, hEbas, hQual⟩
  -- Output phase (`blk22_exit_at` + `CellOuter64.output_success_at` + `transport_output`)
  obtain ⟨bOut, sEx, stEx, cyEx, cEx, hcEx, hstEx, hcyEx, hpcEx, hRealEx, hEx29, hEx30, hExDest, hExDim, hExBas, hQuality⟩ := hReachExit
  obtain ⟨s2990, hc22, hpc2990, hm22, hx21_0, h2990_29, h2990_30⟩ :=
    blk22_exit_at (cfg := cfg) (regions := some (bkzExtRegs cfg p k S gammaNum gammaDen)) sEx hpcEx
  have hOutData := hs.output_data hkp hp (s2990.setPC (pcAt 2989))
    (h2990_29.trans hEx29) (h2990_30.trans hEx30)
    ((congrFun hm22 _).trans hExDest) ((congrFun hm22 _).trans hExDim)
  have hReal2989 : CellHeap64.Realizes (s2990.setPC (pcAt 2989)) (bkzHeap p k gammaNum gammaDen) cEx :=
    CellHeap64.realizes_of_memory hRealEx hm22
  obtain ⟨sLast, stOut, cyOut, hRunOut, hWritten, hstOut, hcyOut⟩ :=
    CellOuter64.output_success_at hOutData cEx hReal2989 rfl
  obtain ⟨hstOut1, hcyOut1, hRunExt⟩ := transport_output (bkzImage_patched cfg) hsub hpc2990 hx21_0 hRunOut
  have hout_le : outputLimbs p gammaNum gammaDen ≤ 9 := (outputLimbs_mono_p hp).trans hs.outLimbs_le
  have hstOut_le : stOut ≤ 300000 := by
    have := Nat.mul_le_mul hk256 (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hout_le) 41); omega
  have hcyOut_le : cyOut ≤ 300000 := by
    have := Nat.mul_le_mul hk256 (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hout_le) 46); omega
  have hOutEq : riscvDimensionOutput p k gammaNum gammaDen sLast = fun i => (bOut.row ⟨0, hk0⟩)[i] := by
    funext i
    have hrt := hermite_output_roundTrip hk0 hkp (by omega : p ≤ 1024) hgammaDen hinput hQuality.2.2 i
    refine Eq.trans ?_ hrt
    apply CellIo64.decode_congr
    intro j hj
    rw [← hExBas i]
    exact hWritten i ⟨j, hj⟩
  have htot_st : stEx + 2 + (stOut - 1) ≤ budget := by unfold w2TotalCyclesCap at hbudget; omega
  have htot_cy : cyEx + 2 + (cyOut - 1) ≤ budget := by unfold w2TotalCyclesCap at hbudget; omega
  let extra := budget - (stEx + 2 + (stOut - 1))
  have hfuel : budget = (stEx + 2) + ((stOut - 1) + extra) := by omega
  have hexec : execute (bkzImage cfg) budget sInit (some (bkzExtRegs cfg p k S gammaNum gammaDen)) =
      { exit := .success, state := sLast, cycles := (cyEx + 2) + (cyOut - 1) } := by
    rw [hfuel, hcEx.trans hc22, hRunExt extra]; rfl
  dsimp only; rw [hexec]; refine ⟨rfl, ?_, by omega⟩; rw [hOutEq]; exact hQuality

/-- **Wave-2B Milestone-1 Master `RiscvPrefixCertificate` Constructor** (Exact SVP `d ≤ 64`, `< 2.952`!). -/
theorem w2_svp_prefix_certificate {maxDim cycleBound spaceBound gammaNum gammaDen : Nat} {cfg : BkzConfig}
    (hdim : SupportedDimension maxDim)
    (hcyc : 0 < cycleBound ∧ cycleBound ≤ MAX_CYCLES)
    (hmult : 0 < gammaNum ∧ 0 < gammaDen)
    (hs : BkzSpaceOk maxDim cfg spaceBound gammaNum gammaDen)
    (hmax_le_beta : maxDim ≤ cfg.beta)
    (hβ1_2 : 2 ≤ stage1Beta cfg) (htours1 : 1 ≤ cfg.tours) (htours_lt : cfg.tours < 2 ^ 33)
    (hce : gammaBarRatCE64 maxDim ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2)
    (ch1 : ChernoffSpec (stage1Beta cfg)) (stage1TreeUB stage2NodeUB : Nat)
    (hch1_le : ch1.nodeUB ≤ stage2NodeUB)
    (htree1 : ∀ j sLen, j + sLen ≤ cfg.maxDim → 2 ≤ sLen → sLen ≤ stage1Beta cfg →
      Real.exp (ch1.c : ℝ) * (chernoffTS cfg j (j + sLen) ch1.fZ ch1.fP (sLen - 1) : ℝ) ≤ (stage1TreeUB : ℝ))
    (cSh rSh LloSh LhiSh : Nat)
    (hPrecondChk : ∀ s, stage1Beta cfg < s → s ≤ maxDim →
      ChernoffFarkas.shiftedK0PrecondCheckNat s cSh rSh LloSh LhiSh
        ((gsIterList s (stage1Beta cfg) 2525888 lnGbCENat64 cfg.tours).getD 1 0)
        ((gsIterList s (stage1Beta cfg) 2525888 lnGbCENat64 cfg.tours).getD (rSh + 1) 0)
        stage2NodeUB = true)
    (hpost1 : ∀ j, 1 ≤ j → j ≤ maxDim → postInsertBoundCheck99Geom maxDim j (stage1Beta cfg) (2 ^ 89) = true)
    (hpost2 : ∀ j, 1 ≤ j → j ≤ maxDim → postInsertBoundCheck99Geom maxDim j maxDim (2 ^ 128) = true)
    (hbudget : w2TotalCyclesCap cfg stage1TreeUB stage2NodeUB ≤ cycleBound) :
    RiscvPrefixCertificate maxDim (bkzImage cfg) cycleBound spaceBound gammaNum gammaDen := by
  refine ⟨hdim, by rw [bkzImage_length]; decide, hcyc, hmult, ?_⟩
  intro p k hk0 hkp hp
  refine ⟨hs.dimensionLayoutValid hkp hp, ?_⟩
  apply riscvDimensionSolvesWithin_of_deterministic
  intro basis hinput
  exact w2_svp_execute_at hs hmax_le_beta hβ1_2 htours1 htours_lt hmult.2 hce ch1 stage1TreeUB stage2NodeUB hch1_le
    htree1 cSh rSh LloSh LhiSh hPrecondChk hpost1 hpost2 cycleBound hbudget p basis hk0 hkp hp hinput

#print axioms lllNative_gramDet_eq_or_drop_99
#print axioms w2_svp_execute_at
#print axioms w2_svp_prefix_certificate

end HermiteSVP.Bkz.W2Coroutine
