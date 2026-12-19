import Submission.Bkz.BkzInsertExecution
import Submission.Bkz.BkzEnumExecution
import Submission.BkzMath.BkzCertTable
import Submission.BkzMath.Wave7Prog
import Submission.CellRiscv64
import Submission.CellAbi64Return
import Submission.Vendor.HexLLLTheory.Reduction

/-!
# End-to-End RV64IM Coroutine Proof & Parametric `RiscvPrefixCertificate` (`ref-dim-1024-99`, native `δ = 99/100`)

Composes the full primal-BKZ RV64IM coroutine on `bkzImage cfg` with ZERO edits to any of the
494 base `ref-dim-1024-99` files:
1. **Pure Mathematical Bridges**:
   - `countedReachable_done_eq_lllNative`: bridges `CellOuter64`'s `CountedReachable` directly to
     `Hex.lllNative ... (99 / 100)` via `Hex.Internal.LLLState.lllLoop_fuel_sufficient`.
   - `euclidInsert_eq_euclideanInsert`: bridges `InsertExecution.euclidInsert pairFuel` directly to
     `HermiteSVP.Bkz.euclideanInsert`.
   - `initializer_one` & `controller_run_one`: proves `Initializer64` and `CellController64.run`
     preserve `.constant[1] = 1`.
   - `postInsert_bound_of_norm_le_unit0`: proves from `postInsertBoundCheck99 p k β (2 ^ 544) = true`
     BOTH `max 1 (sweepSum s |z| s) * B0 < 2 ^ 544` (`< 2 ^ (32 * 19)`) AND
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
set_option exponentiation.threshold 2048
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz.CoroutineExecution

open scoped BigOperators
open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll ControlLoop64 StraightExecution CellLayout64 CellHeap64 CellControl64
open HermiteSVP.Bkz HermiteSVP.Bkz.Transport HermiteSVP.Bkz.Encode HermiteSVP.Bkz.Layout
open HermiteSVP.Bkz.Program HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState
open HermiteSVP.Bkz.EnumWeights HermiteSVP.Bkz.EnumExecution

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

/-! ### General Post-Insertion `EntryBound` & `sweepSum * B0 < 2^144` for Any Optimal `z` -/

theorem postInsertBoundCheck99_mono_p {p₁ p₂ k beta entryLimit : Nat}
    (hp : p₁ ≤ p₂) (h : postInsertBoundCheck99 p₂ k beta entryLimit = true) :
    postInsertBoundCheck99 p₁ k beta entryLimit = true := by
  unfold postInsertBoundCheck99 at h ⊢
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

private theorem sweepSum_pos_of_ne_zero {s : Nat} {z : Fin s → Int} (hne : z ≠ 0) :
    1 ≤ InsertExecution.sweepSum s (InsertExecution.zAbs z) s := by
  have hex : ∃ u : Fin s, z u ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨u, hu⟩ := hex
  have h1 : 1 ≤ InsertExecution.zAbs z u := by unfold InsertExecution.zAbs; omega
  exact le_trans h1 (InsertExecution.le_sweepSum (InsertExecution.zAbs z) u)

/-- For ANY nonzero `z` with `blockClearedNorm sState pos stop z ≤ blockClearedNorm sState pos stop e_0`,
`postInsertBoundCheck99 p k beta (2 ^ 544) = true` simultaneously discharges:
1. `∃ B0, (∀ u, RowEntryLe sState.b ⟨pos + u, _⟩ B0) ∧ max 1 (sweepSum s |z| s) * B0 < 2 ^ 544`
   (which is strictly `< 2 ^ (32 * 19)` for `bkz_insert_and_reenter_at`!), AND
2. `TargetBounds.EntryBound (euclideanInsert sState.b pos stop z)` (`< 2 ^ 544`)! -/
theorem postInsert_bound_of_norm_le_unit0 {p k beta : Nat}
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (sState : Hex.Internal.LLLState k k) (hvalid : sState.Valid) (hind : sState.b.independent)
    (hlattice : ∀ v : _root_.Vector Int k,
      Hex.Matrix.memLattice sState.b v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v)
    (hred : Hex.isLLLReduced sState.b (99 / 100) (1 / 2))
    (pos stop : Nat) (hpos : pos < stop) (hstop : stop ≤ k) (hlen : stop - pos ≤ beta)
    (z : Fin (stop - pos) → Int) (hz_ne : z ≠ 0)
    (hle_u0 : blockClearedNorm sState pos stop hstop z ≤
      blockClearedNorm sState pos stop hstop (blockUnit0 pos stop))
    (hcheck : postInsertBoundCheck99 p k beta (2 ^ 544) = true) :
    (∃ B0 : Nat,
      (∀ u : Fin (stop - pos), InsertExecution.RowEntryLe sState.b ⟨pos + u.val, by omega⟩ B0) ∧
      max 1 (InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs z) (stop - pos)) * B0 < 2 ^ 544) ∧
    TargetBounds.EntryBound (euclideanInsert sState.b pos stop z) := by
  let sMax : Nat := min k beta
  have hs_le : stop - pos ≤ sMax := Nat.le_min.mpr ⟨by omega, hlen⟩
  have hcheck_lt :
      sMax * sMax * 225 ^ (sMax - 1) * 50 ^ (k - 1) * k * (2 ^ riscvDimensionEntryBits p) ^ 2 <
        74 ^ (sMax - 1) * 37 ^ (k - 1) * (2 ^ 544) ^ 2 := by
    simpa [postInsertBoundCheck99, sMax] using hcheck
  -- Coordinate bound `|z u| ≤ Z := √(225^(sMax-1) / 74^(sMax-1))` via `suffix_coord_bound`
  let Z : Nat := Nat.sqrt (225 ^ (sMax - 1) / 74 ^ (sMax - 1))
  have hZ_sq : Z ^ 2 * 74 ^ (sMax - 1) ≤ 225 ^ (sMax - 1) := by
    have h1 : Z * Z ≤ 225 ^ (sMax - 1) / 74 ^ (sMax - 1) := Nat.sqrt_le _
    rw [pow_two]
    exact (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < 74) _)).mp h1
  have hZ_bound : ∀ u : Fin (stop - pos), (z u).natAbs ≤ Z := by
    intro u
    have hsuf_le : suffixClearedNorm sState pos stop hstop 0 z ≤
        blockWeight sState pos stop hstop ⟨0, by omega⟩ *
          (blockD1 sState pos stop hstop ⟨0, by omega⟩) ^ 2 := by
      have h0 : suffixClearedNorm sState pos stop hstop 0 z = blockClearedNorm sState pos stop hstop z := by
        unfold suffixClearedNorm blockClearedNorm
        congr 1; ext t; simp
      rw [h0]
      exact hle_u0.trans_eq (blockClearedNorm_unit0 sState pos stop hpos hstop)
    have hcb := suffix_coord_bound sState hvalid hind (δ := 99 / 100) (by norm_num) (by norm_num)
      hred pos stop hpos hstop 0 z hsuf_le u (Nat.zero_le _)
    have hα_eq : (((1 : Rat) / ((99 : Rat) / 100 - 1 / 4) : Rat) : ℝ) = ((50 / 37 : Rat) : ℝ) := by norm_num
    rw [hα_eq] at hcb
    have hsq_real : (((z u).natAbs : Nat) : ℝ) ^ 2 ≤ (225 / 74 : ℝ) ^ (sMax - 1) := by
      have habs_cast : (((z u).natAbs : Nat) : ℝ) = |(z u : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [habs_cast]
      have hpow_le : (3 / 2 : ℝ) ^ (stop - pos - 1 - u.val) ≤ (3 / 2 : ℝ) ^ (stop - pos - 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
      have h1 : |(z u : ℝ)| ^ 2 ≤
          ((3 / 2 : ℝ) ^ (stop - pos - 1) * Real.sqrt ((((50 / 37 : Rat) : ℝ)) ^ (stop - pos - 1))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _)
          (hcb.trans (mul_le_mul_of_nonneg_right hpow_le (Real.sqrt_nonneg _))) 2
      have h2 :
          ((3 / 2 : ℝ) ^ (stop - pos - 1) * Real.sqrt ((((50 / 37 : Rat) : ℝ)) ^ (stop - pos - 1))) ^ 2 =
            (225 / 74 : ℝ) ^ (stop - pos - 1) := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (stop - pos - 1) 2, pow_mul, ← mul_pow]
        norm_num
      have h3 : (225 / 74 : ℝ) ^ (stop - pos - 1) ≤ (225 / 74 : ℝ) ^ (sMax - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact (h1.trans_eq h2).trans h3
    have hmul_real :
        (((z u).natAbs ^ 2 * 74 ^ (sMax - 1) : Nat) : ℝ) ≤ ((225 ^ (sMax - 1) : Nat) : ℝ) := by
      push_cast
      have hden : (0 : ℝ) < (74 : ℝ) ^ (sMax - 1) := by positivity
      have h := mul_le_mul_of_nonneg_right hsq_real hden.le
      rw [div_pow, div_mul_cancel₀ _ hden.ne'] at h
      exact h
    have hmul_nat : (z u).natAbs ^ 2 * 74 ^ (sMax - 1) ≤ 225 ^ (sMax - 1) := by exact_mod_cast hmul_real
    have hdiv_nat : (z u).natAbs * (z u).natAbs ≤ 225 ^ (sMax - 1) / 74 ^ (sMax - 1) := by
      rw [← pow_two]
      exact (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < 74) _)).mpr hmul_nat
    exact Nat.le_sqrt.mpr hdiv_nat
  -- Row-norm bound `M` on `sState.b`
  have hind0 := bkzFromBasis_independent basis hinput.1
  have hA₀_raw := inputBasis_rowNorm_le basis hinput
  let bits := riscvDimensionEntryBits p
  let A₀ : Int := (k : Int) * ((2 : Int) ^ bits) ^ 2
  have hA₀ : ∀ r : Fin k, bkzRowNorm (bkzFromBasis basis) r ≤ A₀ := hA₀_raw
  let M : Int := ((50 : Int) ^ (k - 1) * A₀) / (37 : Int) ^ (k - 1)
  have h37_pos : (0 : Int) < (37 : Int) ^ (k - 1) := by positivity
  have hM : ∀ r : Fin k, bkzRowNorm sState.b r ≤ M := fun r =>
    Int.le_ediv_of_mul_le h37_pos
      (lll_reduced_rowNorm_mul_le_99_100 (bkzFromBasis basis) sState.b hind0 hlattice A₀ hA₀ hred r)
  have hM_nn : 0 ≤ M := (bkzRowNorm_nonneg sState.b ⟨0, by omega⟩).trans (hM ⟨0, by omega⟩)
  have hM_mul : M * (37 : Int) ^ (k - 1) ≤ (50 : Int) ^ (k - 1) * A₀ :=
    Int.ediv_mul_le _ h37_pos.ne'
  -- Helper: any integer `e` with `e^2 ≤ ((stop - pos) * Z)^2 * M` has `e.natAbs < 2 ^ 544`.
  have hsq_bound_lt : ∀ (e : Nat), (e : Int) ^ 2 ≤ (((stop - pos) * Z : Nat) : Int) ^ 2 * M → e < 2 ^ 544 := by
    intro e he
    have he_mul_int : (e : Int) ^ 2 * (37 : Int) ^ (k - 1) ≤
        (((stop - pos) * Z : Nat) : Int) ^ 2 * ((50 : Int) ^ (k - 1) * A₀) := by
      calc (e : Int) ^ 2 * (37 : Int) ^ (k - 1)
          ≤ (((stop - pos) * Z : Nat) : Int) ^ 2 * M * (37 : Int) ^ (k - 1) :=
            mul_le_mul_of_nonneg_right he h37_pos.le
        _ = (((stop - pos) * Z : Nat) : Int) ^ 2 * (M * (37 : Int) ^ (k - 1)) := by ring
        _ ≤ (((stop - pos) * Z : Nat) : Int) ^ 2 * ((50 : Int) ^ (k - 1) * A₀) :=
            mul_le_mul_of_nonneg_left hM_mul (sq_nonneg _)
    have hentry_nat : e ^ 2 * 37 ^ (k - 1) ≤ ((stop - pos) * Z) ^ 2 * (50 ^ (k - 1) * (k * (2 ^ bits) ^ 2)) := by
      have hcast : ((e ^ 2 * 37 ^ (k - 1) : Nat) : Int) ≤
          ((((stop - pos) * Z) ^ 2 * (50 ^ (k - 1) * (k * (2 ^ bits) ^ 2)) : Nat) : Int) := by
        push_cast; simpa only [Nat.cast_mul, A₀] using he_mul_int
      exact_mod_cast hcast
    have hmul_lt : e ^ 2 * (74 ^ (sMax - 1) * 37 ^ (k - 1)) < (2 ^ 544) ^ 2 * (74 ^ (sMax - 1) * 37 ^ (k - 1)) := by
      have hs_sq : (stop - pos) * (stop - pos) ≤ sMax * sMax := Nat.mul_le_mul hs_le hs_le
      calc e ^ 2 * (74 ^ (sMax - 1) * 37 ^ (k - 1))
          = (e ^ 2 * 37 ^ (k - 1)) * 74 ^ (sMax - 1) := by ring
        _ ≤ (((stop - pos) * Z) ^ 2 * (50 ^ (k - 1) * (k * (2 ^ bits) ^ 2))) * 74 ^ (sMax - 1) :=
            Nat.mul_le_mul_right _ hentry_nat
        _ = ((stop - pos) * (stop - pos)) * (Z ^ 2 * 74 ^ (sMax - 1)) * 50 ^ (k - 1) * k * (2 ^ bits) ^ 2 := by ring
        _ ≤ (sMax * sMax) * 225 ^ (sMax - 1) * 50 ^ (k - 1) * k * (2 ^ bits) ^ 2 := by gcongr
        _ < 74 ^ (sMax - 1) * 37 ^ (k - 1) * (2 ^ 544) ^ 2 := hcheck_lt
        _ = (2 ^ 544) ^ 2 * (74 ^ (sMax - 1) * 37 ^ (k - 1)) := by ring
    have hsq_lt : e ^ 2 < (2 ^ 544) ^ 2 := Nat.lt_of_mul_lt_mul_right hmul_lt
    by_contra hnot
    have hge : 2 ^ 544 ≤ e := Nat.le_of_not_lt hnot
    have := Nat.pow_le_pow_left hge 2
    omega
  constructor
  · -- Part 1: `B0 := Nat.sqrt M.toNat`
    let B0 : Nat := Nat.sqrt M.toNat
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
      exact Nat.le_sqrt.mpr hnat
    · have hsum_pos := sweepSum_pos_of_ne_zero hz_ne
      have hmax_eq : max 1 (InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs z) (stop - pos)) =
          InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs z) (stop - pos) :=
        Nat.max_eq_right hsum_pos
      rw [hmax_eq]
      apply hsq_bound_lt
      have hsum_le : InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs z) (stop - pos) ≤
          (stop - pos) * Z := sweepSum_le_mul (InsertExecution.zAbs z) hZ_bound (stop - pos) le_rfl
      have hB0_sq : (B0 : Int) ^ 2 ≤ M := by
        have h1 : B0 * B0 ≤ M.toNat := Nat.sqrt_le _
        have hcast : ((B0 * B0 : Nat) : Int) ≤ (M.toNat : Int) := by exact_mod_cast h1
        rw [Int.toNat_of_nonneg hM_nn] at hcast
        simpa only [Nat.cast_mul, pow_two] using hcast
      have hsum_int : ((InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs z) (stop - pos) : Nat) : Int) ^ 2 ≤
          (((stop - pos) * Z : Nat) : Int) ^ 2 := by
        exact_mod_cast Nat.pow_le_pow_left hsum_le 2
      push_cast
      rw [mul_pow]
      exact mul_le_mul hsum_int hB0_sq (sq_nonneg _) (sq_nonneg _)
  · -- Part 2: `TargetBounds.EntryBound (euclideanInsert sState.b pos stop z)`
    intro i j
    have hins_norm := euclideanInsert_rowNorm_bound sState.b pos stop hpos hstop z hz_ne Z hZ_bound M hM i
    have hentry_sq : ((euclideanInsert sState.b pos stop z).row i)[j] ^ 2 ≤
        bkzRowNorm (euclideanInsert sState.b pos stop z) i :=
      Finset.single_le_sum (f := fun col : Fin k => ((euclideanInsert sState.b pos stop z).row i)[col] ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have hnat_sq : ((((euclideanInsert sState.b pos stop z).row i)[j].natAbs : Nat) : Int) ^ 2 ≤
        (((stop - pos) * Z : Nat) : Int) ^ 2 * M := by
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
  maxDim_le : maxDim ≤ 1024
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
  have hp256 : p ≤ 1024 := hp.trans hs.maxDim_le
  have hk256 : k ≤ 1024 := hkp.trans hp256
  have hin_le : inputLimbs p ≤ 5 := (CellAbi64.widths p hp256).2.1
  have hout_le : outputLimbs p a b ≤ 9 := (outputLimbs_mono_p hp).trans hs.outLimbs_le
  have hkk : k * k * inputLimbs p ≤ 1024 * 1024 * 5 :=
    Nat.mul_le_mul (Nat.mul_le_mul hk256 hk256) hin_le
  have hko : k * outputLimbs p a b ≤ 1024 * 9 := Nat.mul_le_mul hk256 hout_le
  have hsc_lt := totalScratchBytes_lt_44 hs.cfg_valid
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
  have hp256 : p ≤ 1024 := hp.trans hs.maxDim_le
  have hk256 : k ≤ 1024 := hkp.trans hp256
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
  have hp256 : p ≤ 1024 := hp.trans hs.maxDim_le
  have hk256 : k ≤ 1024 := hkp.trans hp256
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
  have hp256 : p ≤ 1024 := hp.trans hs.maxDim_le
  have hk256 : k ≤ 1024 := hkp.trans hp256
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

/-! ## Section 3: Execution of `patch_2989`, Blocks `0..2`, and Blocks `20..22` -/

theorem patch_2989_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    (s : State) (hpc : s.pc = pcAt PATCH_IDX) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧
      t.pc = pcAt IDX_ENTRY ∧ t.mem = s.mem ∧ (∀ r, t.getReg r = s.getReg r) :=
  ex_jal_x0 (whole := bkzImage cfg) (regions := regions) (cur := PATCH_IDX) (tgt := IDX_ENTRY)
    (by unfold PATCH_IDX; omega) (by unfold IDX_ENTRY; omega) (bkzImage_patch_2989 cfg) s hpc

private theorem ex_loadConst5 {whole : Image} {regions : Option MemoryRegions} {start : Nat}
    (hb : start + 5 < 2 ^ 40) (rd : Reg) (hrd0 : rd ≠ .x0) (v : Nat) (hv : v < 2 ^ 33)
    (hcode : CodeSlice whole start (loadConst5 rd v))
    (s : State) (hpc : s.pc = pcAt start) :
    ∃ t, Cps whole regions s t 5 5 ∧ t.pc = pcAt (start + 5) ∧ t.mem = s.mem ∧
      t.getReg rd = BitVec.ofNat 64 v ∧ (∀ r, r ≠ rd → t.getReg r = s.getReg r) :=
  ⟨_, loadConst5_at hb rd hrd0 v hv hcode s hpc⟩

private theorem ex_load_persist {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap j : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : idx < 2 ^ 40) (rd : Reg) (hrd0 : rd ≠ .x0) (hj : j < 4)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction =
      some (.base (.LD rd .x18 (BitVec.ofNat 12 (8 * j)))))
    (s : State) (hpc : s.pc = pcAt idx)
    (hreal : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (hptr : s.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = words ⟨.persist, j⟩ ∧ (∀ r, r ≠ rd → t.getReg r = s.getReg r) :=
  ⟨_, load_persist_live hb rd hrd0 hj hcode s hpc hreal acc hptr⟩

private theorem ex_store_persist {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap j : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : idx < 2 ^ 40) (rs : Reg) (hj : j < 4)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction =
      some (.base (.SD .x18 rs (BitVec.ofNat 12 (8 * j)))))
    (s : State) (hpc : s.pc = pcAt idx)
    (hreal : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (hptr : s.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧
      RealizesLive cfg t heap live cells (updateMap words ⟨.persist, j⟩ (s.getReg rs)) ∧
      ControlFrame s t heap ∧ (∀ r, t.getReg r = s.getReg r) :=
  ⟨_, store_persist_live hb rs hj hcode s hpc hreal acc hptr⟩

/-- Shared guard tail of `blk00_entry` starting at `IDX_ENTRY_GUARD_K = 3583`. -/
private theorem blk00_guards_at {cfg : BkzConfig} {regions : Option MemoryRegions} {heap k tour : Nat}
    (hcfg : cfg.valid) (hβ2 : 2 ≤ cfg.beta) (htours_lt : cfg.tours < 2 ^ 33) (htour_lt : tour < cfg.tours)
    (hk1 : 1 ≤ k) (hk256 : k ≤ 1024)
    (pGuard0 : CodeSlice (bkzImage cfg) 3585 [.ADDI .x21 .x0 1])
    (pGuard1 : CodeSlice (bkzImage cfg) 3586 (gateLtu .x21 .x30 3586 IDX_EXIT))
    (pGuard2 : CodeSlice (bkzImage cfg) 3588 [.ADDI .x21 .x0 1])
    (pGuard3 : CodeSlice (bkzImage cfg) 3589 (loadConst5 .x22 cfg.beta))
    (pGuard4 : CodeSlice (bkzImage cfg) 3594 (gateLtu .x21 .x22 3594 IDX_EXIT))
    (pGuard5 : CodeSlice (bkzImage cfg) 3596 [.LD .x21 .x29 (immediate SLOT_TOUR)])
    (pGuard6 : CodeSlice (bkzImage cfg) 3597 (loadConst5 .x22 cfg.tours))
    (pGuard7 : CodeSlice (bkzImage cfg) 3602 (gateLtu .x21 .x22 3602 IDX_EXIT))
    (s0 : State) (hpc : s0.pc = pcAt IDX_ENTRY_GUARD_K)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap) (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hTour : s0.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 tour)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ t bs, Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 16 ∧
      t.pc = pcAt (if k = 1 then IDX_EXIT else IDX_POS_LOOP) ∧
      t.mem = s0.mem ∧ t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3585) (by omega)
    .x21 .x0 (by decide) 1 pGuard0.head s0 hpc
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 1 := by rw [hr1_21, getReg_x0]; decide
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = BitVec.ofNat 64 k := (hr1 .x30 (by decide)).trans h30
  obtain ⟨s2, g1, hc1, hg1, hpc2, hm1, hr2⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_EXIT; omega) .x21 .x30 pGuard1 s1 hpc1
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29).trans h1_29
  have h2_30 : s2.getReg .x30 = BitVec.ofNat 64 k := (hr2 .x30).trans h1_30
  have htoNat_1 : (s1.getReg .x21).toNat = 1 := by rw [h1_21]; decide
  have htoNat_k : (s1.getReg .x30).toNat = k := by rw [h1_30, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases hk_eq1 : k = 1
  · have hnot : ¬ ((s1.getReg .x21).toNat < (s1.getReg .x30).toNat) := by rw [htoNat_1, htoNat_k]; omega
    rw [ite_eq_right hnot] at hg1 hpc2; subst hg1
    exact ⟨s2, 3, hc0.trans hc1, by omega, by rw [ite_eq_left hk_eq1]; exact hpc2,
      hm1.trans hm0, h2_29, h2_30⟩
  · have hlt_k : (s1.getReg .x21).toNat < (s1.getReg .x30).toNat := by rw [htoNat_1, htoNat_k]; omega
    rw [ite_eq_left hlt_k] at hg1 hpc2; subst hg1
    obtain ⟨s3, hc2, hpc3, hm2, hr3_21, hr3⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3588) (by omega)
      .x21 .x0 (by decide) 1 pGuard2.head s2 hpc2
    have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 1 := by rw [hr3_21, getReg_x0]; decide
    have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29 (by decide)).trans h2_29
    have h3_30 : s3.getReg .x30 = BitVec.ofNat 64 k := (hr3 .x30 (by decide)).trans h2_30
    have hβ_lt : cfg.beta < 2 ^ 33 := by have := hcfg.2.1; have := hcfg.2.2.2.1; omega
    obtain ⟨s4, hc3, hpc4, hm3, hr4_22, hr4⟩ := ex_loadConst5 (whole := bkzImage cfg) (regions := regions) (start := 3589) (by omega)
      .x22 (by decide) cfg.beta hβ_lt pGuard3 s3 hpc3
    have h4_21 : s4.getReg .x21 = BitVec.ofNat 64 1 := (hr4 .x21 (by decide)).trans h3_21
    have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29 (by decide)).trans h3_29
    have h4_30 : s4.getReg .x30 = BitVec.ofNat 64 k := (hr4 .x30 (by decide)).trans h3_30
    obtain ⟨s5, g2, hc4, hg2, hpc5, hm4, hr5⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
      (by omega) (by unfold IDX_EXIT; omega) .x21 .x22 pGuard4 s4 hpc4
    have hlt_b : (s4.getReg .x21).toNat < (s4.getReg .x22).toNat := by
      rw [h4_21, hr4_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_left hlt_b] at hg2 hpc5; subst hg2
    have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29).trans h4_29
    have h5_30 : s5.getReg .x30 = BitVec.ofNat 64 k := (hr5 .x30).trans h4_30
    have hm05 : s5.mem = s0.mem := hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0)))
    obtain ⟨s6, hc5, hpc6, hm5, hr6_21, hr6⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3596) (by omega)
      .x21 (by decide) (by unfold SLOT_TOUR; omega) pGuard5.head s5 hpc5 h5_29 acc
    have h6_21 : s6.getReg .x21 = BitVec.ofNat 64 tour := hr6_21.trans ((congrFun hm05 _).trans hTour)
    have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap := (hr6 .x29 (by decide)).trans h5_29
    have h6_30 : s6.getReg .x30 = BitVec.ofNat 64 k := (hr6 .x30 (by decide)).trans h5_30
    obtain ⟨s7, hc6, hpc7, hm6, hr7_22, hr7⟩ := ex_loadConst5 (whole := bkzImage cfg) (regions := regions) (start := 3597) (by omega)
      .x22 (by decide) cfg.tours htours_lt pGuard6 s6 hpc6
    have h7_21 : s7.getReg .x21 = BitVec.ofNat 64 tour := (hr7 .x21 (by decide)).trans h6_21
    have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap := (hr7 .x29 (by decide)).trans h6_29
    have h7_30 : s7.getReg .x30 = BitVec.ofNat 64 k := (hr7 .x30 (by decide)).trans h6_30
    obtain ⟨s8, g3, hc7, hg3, hpc8, hm7, hr8⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
      (by omega) (by unfold IDX_EXIT; omega) .x21 .x22 pGuard7 s7 hpc7
    have hlt_t : (s7.getReg .x21).toNat < (s7.getReg .x22).toNat := by
      rw [h7_21, hr7_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_left hlt_t] at hg3 hpc8; subst hg3
    exact ⟨s8, _, ((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7,
      by omega, by rw [ite_eq_right hk_eq1]; exact hpc8,
      hm7.trans (hm6.trans (hm5.trans hm05)), (hr8 .x29).trans h7_29, (hr8 .x30).trans h7_30⟩

/-- Block 0 (first entry, `persist[0] = 0`): initializes `SLOT_TOUR := 0, SLOT_POS := 0, SLOT_CHANGED := 0`,
sets `persist[0] := 1`, and branches to `IDX_EXIT` (`k = 1`) or `IDX_POS_LOOP` (`k ≥ 2`). -/
theorem blk00_entry_first_at {cfg : BkzConfig} {regions : Option MemoryRegions} {heap k : Nat}
    (hcfg : cfg.valid) (hβ2 : 2 ≤ cfg.beta) (htours1 : 1 ≤ cfg.tours) (htours_lt : cfg.tours < 2 ^ 33)
    (hk1 : 1 ≤ k) (hk256 : k ≤ 1024)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (hp0 : words ⟨.persist, PERSIST_ACTIVE⟩ = 0#64)
    (s0 : State) (hpc : s0.pc = pcAt IDX_ENTRY)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap) (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ (t : State) (bs : Nat) (words' : BkzWord → Word),
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 37 ∧
      t.pc = pcAt (if k = 1 then IDX_EXIT else IDX_POS_LOOP) ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words' w) ∧
      words' ⟨.persist, PERSIST_ACTIVE⟩ = 1#64 ∧
      t.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 0 ∧
      t.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 0 ∧
      t.getMem (slotAddress heap SLOT_CHANGED) = BitVec.ofNat 64 0 ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  have hslices := (bkzBlockSlices cfg).b00
  unfold blk00_entry at hslices
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 3570) (by unfold IDX_ENTRY; rw [len_loadWordAddrConst])
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 3571) rfl
  have ⟨p2, hslices⟩ := hslices.seq_cons_eq (next := 3573) (by rw [len_gateNe])
  have ⟨p3, hslices⟩ := hslices.seq_cons_eq (next := 3586) rfl
  have ⟨p4, hslices⟩ := hslices.seq_cons_eq (next := 3588) (by rw [len_gateLtu])
  have ⟨p5, hslices⟩ := hslices.seq_cons_eq (next := 3589) rfl
  have ⟨p6, hslices⟩ := hslices.seq_cons_eq (next := 3594) (by rw [len_loadConst5])
  have ⟨p7, hslices⟩ := hslices.seq_cons_eq (next := 3596) (by rw [len_gateLtu])
  have ⟨p8, hslices⟩ := hslices.seq_cons_eq (next := 3597) rfl
  have ⟨p9, hslices⟩ := hslices.seq_cons_eq (next := 3602) (by rw [len_loadConst5])
  have ⟨p10, _⟩ := hslices.seq_cons_eq (next := 3604) (by rw [len_gateLtu])
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 4; decide
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions) (start := 3562) (by omega)
    .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0 (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p0 s0 hpc h29
  have h1_18 : s1.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap := hr1_18
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = BitVec.ofNat 64 k := (hr1 .x30 (by decide)).trans h30
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_load_persist (cfg := cfg) (regions := regions) (idx := 3570) (j := 0) (by omega)
    .x21 (by decide) (by decide) p1.head s1 hpc1 (hreal0.of_mem_eq hm0) acc h1_18
  have h2_18 : s2.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap := (hr2 .x18 (by decide)).trans h1_18
  have h2_21 : s2.getReg .x21 = 0#64 := hr2_21.trans hp0
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans h1_29
  have h2_30 : s2.getReg .x30 = BitVec.ofNat 64 k := (hr2 .x30 (by decide)).trans h1_30
  obtain ⟨s3, g0, hc2, hg0, hpc3, hm2, hr3⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_ENTRY_FIRST; omega) .x21 .x0 p2 s2 hpc2
  have heq0 : s2.getReg .x21 = s2.getReg .x0 := by rw [h2_21, getReg_x0]
  simp only [heq0, ne_eq, not_true_eq_false, ↓reduceIte] at hg0 hpc3; subst hg0
  have h3_18 : s3.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap := (hr3 .x18).trans h2_18
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29).trans h2_29
  have h3_30 : s3.getReg .x30 = BitVec.ofNat 64 k := (hr3 .x30).trans h2_30
  have hm03 : s3.mem = s0.mem := hm2.trans (hm1.trans hm0)
  have hreal3 := hreal0.of_mem_eq hm03
  -- `3578..3582`: `SD x29 x0 SLOT_TOUR/POS/CHANGED`, `ADDI x21 x0 1`, `SD x18 x21 0`
  have p3_78 := p3.tail.tail.tail.tail.tail.tail.tail
  obtain ⟨s4, hc3, hpc4, hreal4, h4_tour, h4_sl, hr4⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3580) (by omega)
    .x0 (by unfold SLOT_TOUR; omega) p3_78.head s3 hpc3 h3_29 hreal3 acc
  have h4_18 : s4.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap := (hr4 .x18).trans h3_18
  have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29).trans h3_29
  have h4_30 : s4.getReg .x30 = BitVec.ofNat 64 k := (hr4 .x30).trans h3_30
  obtain ⟨s5, hc4, hpc5, hreal5, h5_pos, h5_sl, hr5⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3581) (by omega)
    .x0 (by unfold SLOT_POS; omega) p3_78.tail.head s4 hpc4 h4_29 hreal4 acc
  have h5_18 : s5.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap := (hr5 .x18).trans h4_18
  have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29).trans h4_29
  have h5_30 : s5.getReg .x30 = BitVec.ofNat 64 k := (hr5 .x30).trans h4_30
  obtain ⟨s6, hc5, hpc6, hreal6, h6_ch, h6_sl, hr6⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3582) (by omega)
    .x0 (by unfold SLOT_CHANGED; omega) p3_78.tail.tail.head s5 hpc5 h5_29 hreal5 acc
  have h6_18 : s6.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap := (hr6 .x18).trans h5_18
  have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap := (hr6 .x29).trans h5_29
  have h6_30 : s6.getReg .x30 = BitVec.ofNat 64 k := (hr6 .x30).trans h5_30
  obtain ⟨s7, hc6, hpc7, hm6, hr7_21, hr7⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3583) (by omega)
    .x21 .x0 (by decide) 1 p3_78.tail.tail.tail.head s6 hpc6
  have h7_21 : s7.getReg .x21 = 1#64 := by rw [hr7_21, getReg_x0]; decide
  have h7_18 : s7.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap := (hr7 .x18 (by decide)).trans h6_18
  have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap := (hr7 .x29 (by decide)).trans h6_29
  have h7_30 : s7.getReg .x30 = BitVec.ofNat 64 k := (hr7 .x30 (by decide)).trans h6_30
  obtain ⟨s8, hc7, hpc8, hreal8, hcf8, hr8⟩ := ex_store_persist (cfg := cfg) (regions := regions) (idx := 3584) (j := 0) (by omega)
    .x21 (by decide) p3_78.tail.tail.tail.tail.head s7 hpc7 (hreal6.of_mem_eq hm6) acc h7_18
  have h8_29 : s8.getReg .x29 = BitVec.ofNat 64 heap := (hr8 .x29).trans h7_29
  have h8_30 : s8.getReg .x30 = BitVec.ofNat 64 k := (hr8 .x30).trans h7_30
  have h8_tour : s8.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 0 :=
    (hcf8 SLOT_TOUR (by unfold SLOT_TOUR; omega)).trans ((congrFun hm6 _).trans
      ((h6_sl SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_CHANGED; omega)).trans
        ((h5_sl SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_POS; omega)).trans (h4_tour.trans (getReg_x0 s3)))))
  have h8_pos : s8.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 0 :=
    (hcf8 SLOT_POS (by unfold SLOT_POS; omega)).trans ((congrFun hm6 _).trans
      ((h6_sl SLOT_POS (by unfold SLOT_POS; omega) (by unfold SLOT_POS SLOT_CHANGED; omega)).trans (h5_pos.trans (getReg_x0 s4))))
  have h8_ch : s8.getMem (slotAddress heap SLOT_CHANGED) = BitVec.ofNat 64 0 :=
    (hcf8 SLOT_CHANGED (by unfold SLOT_CHANGED; omega)).trans ((congrFun hm6 _).trans (h6_ch.trans (getReg_x0 s5)))
  have hsl_08 : SlotsBelowEq heap 48 s0 s8 :=
    (((SlotsBelowEq.of_mem_eq hm03).trans
      (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_TOUR; omega) h4_sl)).trans
      (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_POS; omega) h5_sl)).trans
      ((SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_CHANGED; omega) h6_sl).trans
        ((SlotsBelowEq.of_mem_eq hm6).trans (SlotsBelowEq.of_controlFrame (by omega) hcf8)))
  -- Guards `3583..3602`
  have pGuard0 : CodeSlice (bkzImage cfg) 3585 [.ADDI .x21 .x0 1] := p3_78.tail.tail.tail.tail.tail
  obtain ⟨s9, bsG, hcG, hbsG, hpc9, hm89, h9_29, h9_30⟩ :=
    blk00_guards_at hcfg hβ2 htours_lt (by omega : 0 < cfg.tours) hk1 hk256
      pGuard0 p4 p5 p6 p7 p8 p9 p10 s8 hpc8 h8_29 h8_30 h8_tour acc
  have hreal9 := hreal8.of_mem_eq hm89
  refine ⟨s9, _, updateMap words ⟨.persist, 0⟩ (s7.getReg .x21),
    (((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7).trans hcG,
    by omega, hpc9, hreal9.toBase, hreal9.wordVal, by simp [updateMap, PERSIST_ACTIVE, h7_21],
    (congrFun hm89 _).trans h8_tour, (congrFun hm89 _).trans h8_pos, (congrFun hm89 _).trans h8_ch,
    hsl_08.trans (SlotsBelowEq.of_mem_eq hm89), h9_29, h9_30⟩

/-- Block 0 (resume entry, `persist[0] = 1`, `2 ≤ k`, `tour < cfg.tours`): restores
`SLOT_TOUR, SLOT_POS, SLOT_CHANGED` from `persist[1..3]` and enters `IDX_POS_LOOP`. -/
theorem blk00_entry_resume_at {cfg : BkzConfig} {regions : Option MemoryRegions} {heap k tour pos : Nat}
    (hcfg : cfg.valid) (hβ2 : 2 ≤ cfg.beta) (htours_lt : cfg.tours < 2 ^ 33) (htour_lt : tour < cfg.tours)
    (hk2 : 2 ≤ k) (hk256 : k ≤ 1024) (changed : Bool)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (hp0 : words ⟨.persist, PERSIST_ACTIVE⟩ = 1#64)
    (hp1 : words ⟨.persist, PERSIST_TOUR⟩ = BitVec.ofNat 64 tour)
    (hp2 : words ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 pos)
    (hp3 : words ⟨.persist, PERSIST_CHANGED⟩ = BitVec.ofNat 64 (if changed then 1 else 0))
    (s0 : State) (hpc : s0.pc = pcAt IDX_ENTRY)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap) (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ t bs,
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 37 ∧
      t.pc = pcAt IDX_POS_LOOP ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words w) ∧
      t.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 tour ∧
      t.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos ∧
      t.getMem (slotAddress heap SLOT_CHANGED) = BitVec.ofNat 64 (if changed then 1 else 0) ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  have hslices := (bkzBlockSlices cfg).b00
  unfold blk00_entry at hslices
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 3570) (by unfold IDX_ENTRY; rw [len_loadWordAddrConst])
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 3571) rfl
  have ⟨p2, hslices⟩ := hslices.seq_cons_eq (next := 3573) (by rw [len_gateNe])
  have ⟨p3, hslices⟩ := hslices.seq_cons_eq (next := 3586) rfl
  have ⟨p4, hslices⟩ := hslices.seq_cons_eq (next := 3588) (by rw [len_gateLtu])
  have ⟨p5, hslices⟩ := hslices.seq_cons_eq (next := 3589) rfl
  have ⟨p6, hslices⟩ := hslices.seq_cons_eq (next := 3594) (by rw [len_loadConst5])
  have ⟨p7, hslices⟩ := hslices.seq_cons_eq (next := 3596) (by rw [len_gateLtu])
  have ⟨p8, hslices⟩ := hslices.seq_cons_eq (next := 3597) rfl
  have ⟨p9, hslices⟩ := hslices.seq_cons_eq (next := 3602) (by rw [len_loadConst5])
  have ⟨p10, _⟩ := hslices.seq_cons_eq (next := 3604) (by rw [len_gateLtu])
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 4; decide
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions) (start := 3562) (by omega)
    .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0 (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p0 s0 hpc h29
  have h1_18 : s1.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap := hr1_18
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = BitVec.ofNat 64 k := (hr1 .x30 (by decide)).trans h30
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_load_persist (cfg := cfg) (regions := regions) (idx := 3570) (j := 0) (by omega)
    .x21 (by decide) (by decide) p1.head s1 hpc1 (hreal0.of_mem_eq hm0) acc h1_18
  have h2_18 : s2.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap := (hr2 .x18 (by decide)).trans h1_18
  have h2_21 : s2.getReg .x21 = 1#64 := hr2_21.trans hp0
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans h1_29
  have h2_30 : s2.getReg .x30 = BitVec.ofNat 64 k := (hr2 .x30 (by decide)).trans h1_30
  obtain ⟨s3, g0, hc2, hg0, hpc3, hm2, hr3⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_ENTRY_FIRST; omega) .x21 .x0 p2 s2 hpc2
  have hne0 : s2.getReg .x21 ≠ s2.getReg .x0 := by rw [h2_21, getReg_x0]; decide
  rw [ite_eq_left hne0] at hg0 hpc3; subst hg0
  have h3_18 : s3.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap := (hr3 .x18).trans h2_18
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29).trans h2_29
  have h3_30 : s3.getReg .x30 = BitVec.ofNat 64 k := (hr3 .x30).trans h2_30
  have hm03 : s3.mem = s0.mem := hm2.trans (hm1.trans hm0)
  have hreal3 := hreal0.of_mem_eq hm03
  -- `3571..3577`: load `persist[1..3]` into `SLOT_TOUR/POS/CHANGED`, `JAL IDX_ENTRY_GUARD_K`
  obtain ⟨s4, hc3, hpc4, hm3, hr4_21, hr4⟩ := ex_load_persist (cfg := cfg) (regions := regions) (idx := 3573) (j := 1) (by omega)
    .x21 (by decide) (by decide) p3.head s3 hpc3 hreal3 acc h3_18
  have h4_18 : s4.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap := (hr4 .x18 (by decide)).trans h3_18
  have h4_21 : s4.getReg .x21 = BitVec.ofNat 64 tour := hr4_21.trans hp1
  have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29 (by decide)).trans h3_29
  have h4_30 : s4.getReg .x30 = BitVec.ofNat 64 k := (hr4 .x30 (by decide)).trans h3_30
  obtain ⟨s5, hc4, hpc5, hreal5, h5_tour, h5_sl, hr5⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3574) (by omega)
    .x21 (by unfold SLOT_TOUR; omega) p3.tail.head s4 hpc4 h4_29 (hreal3.of_mem_eq hm3) acc
  have h5_18 : s5.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap := (hr5 .x18).trans h4_18
  have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29).trans h4_29
  have h5_30 : s5.getReg .x30 = BitVec.ofNat 64 k := (hr5 .x30).trans h4_30
  obtain ⟨s6, hc5, hpc6, hm5, hr6_22, hr6⟩ := ex_load_persist (cfg := cfg) (regions := regions) (idx := 3575) (j := 2) (by omega)
    .x22 (by decide) (by decide) p3.tail.tail.head s5 hpc5 hreal5 acc h5_18
  have h6_18 : s6.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap := (hr6 .x18 (by decide)).trans h5_18
  have h6_22 : s6.getReg .x22 = BitVec.ofNat 64 pos := hr6_22.trans hp2
  have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap := (hr6 .x29 (by decide)).trans h5_29
  have h6_30 : s6.getReg .x30 = BitVec.ofNat 64 k := (hr6 .x30 (by decide)).trans h5_30
  obtain ⟨s7, hc6, hpc7, hreal7, h7_pos, h7_sl, hr7⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3576) (by omega)
    .x22 (by unfold SLOT_POS; omega) p3.tail.tail.tail.head s6 hpc6 h6_29 (hreal5.of_mem_eq hm5) acc
  have h7_18 : s7.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap := (hr7 .x18).trans h6_18
  have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap := (hr7 .x29).trans h6_29
  have h7_30 : s7.getReg .x30 = BitVec.ofNat 64 k := (hr7 .x30).trans h6_30
  obtain ⟨s8, hc7, hpc8, hm7, hr8_23, hr8⟩ := ex_load_persist (cfg := cfg) (regions := regions) (idx := 3577) (j := 3) (by omega)
    .x23 (by decide) (by decide) p3.tail.tail.tail.tail.head s7 hpc7 hreal7 acc h7_18
  have h8_23 : s8.getReg .x23 = BitVec.ofNat 64 (if changed then 1 else 0) := hr8_23.trans hp3
  have h8_29 : s8.getReg .x29 = BitVec.ofNat 64 heap := (hr8 .x29 (by decide)).trans h7_29
  have h8_30 : s8.getReg .x30 = BitVec.ofNat 64 k := (hr8 .x30 (by decide)).trans h7_30
  obtain ⟨s9, hc8, hpc9, hreal9, h9_ch, h9_sl, hr9⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3578) (by omega)
    .x23 (by unfold SLOT_CHANGED; omega) p3.tail.tail.tail.tail.tail.head s8 hpc8 h8_29 (hreal7.of_mem_eq hm7) acc
  have h9_29 : s9.getReg .x29 = BitVec.ofNat 64 heap := (hr9 .x29).trans h8_29
  have h9_30 : s9.getReg .x30 = BitVec.ofNat 64 k := (hr9 .x30).trans h8_30
  obtain ⟨s10, hc9, hpc10, hm9, hr10⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_ENTRY_GUARD_K; omega) p3.tail.tail.tail.tail.tail.tail.head s9 hpc9
  have h10_29 : s10.getReg .x29 = BitVec.ofNat 64 heap := (hr10 .x29).trans h9_29
  have h10_30 : s10.getReg .x30 = BitVec.ofNat 64 k := (hr10 .x30).trans h9_30
  have h10_tour : s10.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 tour :=
    (congrFun hm9 _).trans ((h9_sl SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_CHANGED; omega)).trans
      ((congrFun hm7 _).trans ((h7_sl SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_POS; omega)).trans
        ((congrFun hm5 _).trans (h5_tour.trans h4_21)))))
  have h10_pos : s10.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos :=
    (congrFun hm9 _).trans ((h9_sl SLOT_POS (by unfold SLOT_POS; omega) (by unfold SLOT_POS SLOT_CHANGED; omega)).trans
      ((congrFun hm7 _).trans (h7_pos.trans h6_22)))
  have h10_ch : s10.getMem (slotAddress heap SLOT_CHANGED) = BitVec.ofNat 64 (if changed then 1 else 0) :=
    (congrFun hm9 _).trans (h9_ch.trans h8_23)
  have hsl_0_10 : SlotsBelowEq heap 48 s0 s10 :=
    ((((((SlotsBelowEq.of_mem_eq (hm3.trans hm03)).trans
      (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_TOUR; omega) h5_sl)).trans
      (SlotsBelowEq.of_mem_eq hm5)).trans
      (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_POS; omega) h7_sl)).trans
      (SlotsBelowEq.of_mem_eq hm7)).trans
      (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_CHANGED; omega) h9_sl)).trans
      (SlotsBelowEq.of_mem_eq hm9)
  have pGuard0 : CodeSlice (bkzImage cfg) 3585 [.ADDI .x21 .x0 1] :=
    p3.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail
  obtain ⟨s11, bsG, hcG, hbsG, hpc11, hm10_11, h11_29, h11_30⟩ :=
    blk00_guards_at hcfg hβ2 htours_lt htour_lt (by omega) hk256
      pGuard0 p4 p5 p6 p7 p8 p9 p10 s10 hpc10 h10_29 h10_30 h10_tour acc
  have hreal11 := (hreal9.of_mem_eq hm9).of_mem_eq hm10_11
  have hne1 : k ≠ 1 := by omega
  rw [ite_eq_right hne1] at hpc11
  refine ⟨s11, _, (((((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7).trans hc8).trans hc9).trans hcG,
    by omega, hpc11, hreal11.toBase, hreal11.wordVal,
    (congrFun hm10_11 _).trans h10_tour, (congrFun hm10_11 _).trans h10_pos, (congrFun hm10_11 _).trans h10_ch,
    hsl_0_10.trans (SlotsBelowEq.of_mem_eq hm10_11), h11_29, h11_30⟩

/-- Block 1 (`bkz_pos_loop`, `3602..3605`): tests `pos < k - 1`, branching to `IDX_BLOCK_SETUP` or `IDX_TOUR_END`. -/
theorem blk01_posLoop_at {cfg : BkzConfig} {regions : Option MemoryRegions} {heap k pos : Nat}
    (hk2 : 2 ≤ k) (hk256 : k ≤ 1024) (hpos : pos ≤ k - 1)
    (s0 : State) (hpc : s0.pc = pcAt IDX_POS_LOOP)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap) (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ t bs, Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 4 ∧
      t.pc = pcAt (if pos < k - 1 then IDX_BLOCK_SETUP else IDX_TOUR_END) ∧
      t.mem = s0.mem ∧ t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  have hslices := (bkzBlockSlices cfg).b01
  unfold blk01_posLoop at hslices
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 3606) (by unfold IDX_POS_LOOP; rfl)
  have ⟨p1, _⟩ := hslices.seq_cons_eq (next := 3608) (by rw [len_gateLtu])
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3604) (by omega)
    .x21 (by decide) (by unfold SLOT_POS; omega) p0.head s0 hpc h29 acc
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 pos := hr1_21.trans hPos
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = BitVec.ofNat 64 k := (hr1 .x30 (by decide)).trans h30
  obtain ⟨s2, hc1, hpc2, hm1, hr2_22, hr2⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3605) (by omega)
    .x22 .x30 (by decide) (-1) p0.tail.head s1 hpc1
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 pos := (hr2 .x21 (by decide)).trans h1_21
  have h2_22 : s2.getReg .x22 = BitVec.ofNat 64 (k - 1) := by
    rw [hr2_22, h1_30]; exact bv_sub_one (by omega) (by omega)
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans h1_29
  have h2_30 : s2.getReg .x30 = BitVec.ofNat 64 k := (hr2 .x30 (by decide)).trans h1_30
  obtain ⟨s3, gs, hc2, hgs, hpc3, hm2, hr3⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_TOUR_END; omega) .x21 .x22 p1 s2 hpc2
  have hlt_iff : ((s2.getReg .x21).toNat < (s2.getReg .x22).toNat) ↔ (pos < k - 1) := by
    rw [h2_21, h2_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hgs_le : gs ≤ 2 := by rw [hgs]; split_ifs <;> omega
  have hpc_eq : s3.pc = pcAt (if pos < k - 1 then IDX_BLOCK_SETUP else IDX_TOUR_END) := by
    rw [hpc3]; by_cases h : pos < k - 1
    · rw [ite_eq_left (hlt_iff.mpr h), ite_eq_left h]; unfold IDX_BLOCK_SETUP; rfl
    · rw [ite_eq_right (mt hlt_iff.mp h), ite_eq_right h]
  exact ⟨s3, _, (hc0.trans hc1).trans hc2, by omega, hpc_eq,
    hm2.trans (hm1.trans hm0), (hr3 .x29).trans h2_29, (hr3 .x30).trans h2_30⟩

private theorem pc_add_signExtend13_8 (cur : Nat) :
    pcAt cur + signExtend13 8 = pcAt (cur + 2) := by
  have h8 : signExtend13 8 = BitVec.ofNat 64 8 := by decide
  rw [h8, pcAt, pcAt, ← BitVec.ofNat_add, show 4096 + 4 * cur + 8 = 4096 + 4 * (cur + 2) by omega]

private theorem pc_add_signExtend13_24 (cur : Nat) :
    pcAt cur + signExtend13 24 = pcAt (cur + 6) := by
  have h24 : signExtend13 24 = BitVec.ofNat 64 24 := by decide
  rw [h24, pcAt, pcAt, ← BitVec.ofNat_add, show 4096 + 4 * cur + 24 = 4096 + 4 * (cur + 6) by omega]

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

/-- Block 2 (`bkz_block_setup`, `3608..3620`, len 13): progressive stage selector setting
`activeBeta := if tour < cfg.tours1 then cfg.beta - 1 else cfg.beta`,
`SLOT_STOP := min (pos + activeBeta) k`, `SLOT_S := stop - pos`, `SLOT_FOUND := 0`. -/
theorem blk02_blockSetup_at {cfg : BkzConfig} {regions : Option MemoryRegions} {heap k tour pos : Nat}
    (hcfg : cfg.valid) (hβ2 : 2 ≤ cfg.beta) (htours1_lt : cfg.tours1 < 2048) (htour_lt : tour < 2048)
    (hk256 : k ≤ 1024) (hpos : pos + 1 < k)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (s0 : State) (hpc : s0.pc = pcAt IDX_BLOCK_SETUP)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap) (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hTour : s0.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 tour)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    let activeBeta := if tour < cfg.tours1 then cfg.beta - 1 else cfg.beta
    let stop := min (pos + activeBeta) k
    ∃ t bs, Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 14 ∧
      t.pc = pcAt IDX_COMPUTE_WEIGHTS ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words w) ∧
      t.getMem (slotAddress heap SLOT_STOP) = BitVec.ofNat 64 stop ∧
      t.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos) ∧
      t.getMem (slotAddress heap SLOT_FOUND) = BitVec.ofNat 64 0 ∧
      SlotsBelowEq heap 50 s0 t ∧
      t.getMem (slotAddress heap SLOT_CHANGED) = s0.getMem (slotAddress heap SLOT_CHANGED) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  dsimp only
  let activeBeta := if tour < cfg.tours1 then cfg.beta - 1 else cfg.beta
  let stop := min (pos + activeBeta) k
  have hslices := (bkzBlockSlices cfg).b02
  unfold blk02_blockSetup at hslices
  have ⟨p, _⟩ := hslices.seq_cons_eq (next := 3621) (by unfold IDX_BLOCK_SETUP; rfl)
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  have hβ_le : cfg.beta ≤ 1024 := le_trans hcfg.2.2.2.1 hcfg.2.1
  -- 3608: LD x21, SLOT_POS
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3608) (by omega)
    .x21 (by decide) (by unfold SLOT_POS; omega) p.head s0 hpc h29 acc
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 pos := hr1_21.trans hPos
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = BitVec.ofNat 64 k := (hr1 .x30 (by decide)).trans h30
  -- 3609: LD x22, SLOT_TOUR
  obtain ⟨s2, hc1, hpc2, hm1, hr2_22, hr2⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3609) (by omega)
    .x22 (by decide) (by unfold SLOT_TOUR; omega) p.tail.head s1 hpc1 h1_29 acc
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 pos := (hr2 .x21 (by decide)).trans h1_21
  have h2_22 : s2.getReg .x22 = BitVec.ofNat 64 tour := hr2_22.trans ((congrFun hm0 _).trans hTour)
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans h1_29
  have h2_30 : s2.getReg .x30 = BitVec.ofNat 64 k := (hr2 .x30 (by decide)).trans h1_30
  -- 3610: ADDI x23, x0, tours1
  obtain ⟨s3, hc2, hpc3, hm2, hr3_23, hr3⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3610) (by omega)
    .x23 .x0 (by decide) (BitVec.ofNat 12 cfg.tours1) p.tail.tail.head s2 hpc2
  have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 pos := (hr3 .x21 (by decide)).trans h2_21
  have h3_22 : s3.getReg .x22 = BitVec.ofNat 64 tour := (hr3 .x22 (by decide)).trans h2_22
  have h3_23 : s3.getReg .x23 = BitVec.ofNat 64 cfg.tours1 := by
    rw [hr3_23, getReg_x0, BitVec.zero_add]; exact signExtend12_ofNat_lt2048 cfg.tours1 htours1_lt
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29 (by decide)).trans h2_29
  have h3_30 : s3.getReg .x30 = BitVec.ofNat 64 k := (hr3 .x30 (by decide)).trans h2_30
  -- 3611: ADDI x24, x0, beta - 1
  obtain ⟨s4, hc3, hpc4, hm3, hr4_24, hr4⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3611) (by omega)
    .x24 .x0 (by decide) (BitVec.ofNat 12 (cfg.beta - 1)) p.tail.tail.tail.head s3 hpc3
  have h4_21 : s4.getReg .x21 = BitVec.ofNat 64 pos := (hr4 .x21 (by decide)).trans h3_21
  have h4_22 : s4.getReg .x22 = BitVec.ofNat 64 tour := (hr4 .x22 (by decide)).trans h3_22
  have h4_23 : s4.getReg .x23 = BitVec.ofNat 64 cfg.tours1 := (hr4 .x23 (by decide)).trans h3_23
  have h4_24 : s4.getReg .x24 = BitVec.ofNat 64 (cfg.beta - 1) := by
    rw [hr4_24, getReg_x0, BitVec.zero_add]; exact signExtend12_ofNat_lt2048 (cfg.beta - 1) (by omega)
  have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29 (by decide)).trans h3_29
  have h4_30 : s4.getReg .x30 = BitVec.ofNat 64 k := (hr4 .x30 (by decide)).trans h3_30
  -- 3612..3613: BLTU x22 x23 8 + ADDI x24 x24 1 -> 3614 with x24 = activeBeta
  have p4 := p.tail.tail.tail.tail
  have hbltu_beta := step_at (whole := bkzImage cfg) (regions := regions) (by unfold IDX_BLOCK_SETUP; omega) (.BLTU .x22 .x23 8)
    p4.head s4 hpc4 (by cases regions <;> rfl) rfl
  have hbeta_step : ∃ sB bsB, Cps (bkzImage cfg) regions s4 sB bsB bsB ∧ bsB ≤ 2 ∧
      sB.pc = pcAt 3614 ∧ sB.mem = s4.mem ∧
      sB.getReg .x21 = BitVec.ofNat 64 pos ∧
      sB.getReg .x24 = BitVec.ofNat 64 activeBeta ∧
      sB.getReg .x29 = BitVec.ofNat 64 heap ∧
      sB.getReg .x30 = BitVec.ofNat 64 k := by
    by_cases hst1 : tour < cfg.tours1
    · have hult : (s4.getReg .x22).ult (s4.getReg .x23) = true := by
        rw [BitVec.ult_iff_toNat_lt, h4_22, h4_23, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hst1
      have hs_eq : execInstrBr s4 (.BLTU .x22 .x23 8) = s4.setPC (s4.pc + signExtend13 8) := by
        simp [execInstrBr, hult]
      refine ⟨execInstrBr s4 (.BLTU .x22 .x23 8), 1, hbltu_beta, by omega, ?_,
        by rw [hs_eq]; rfl, by rw [hs_eq]; exact h4_21, ?_, by rw [hs_eq]; exact h4_29, by rw [hs_eq]; exact h4_30⟩
      · rw [hs_eq]; change s4.pc + signExtend13 8 = pcAt 3614; rw [hpc4]; exact pc_add_signExtend13_8 3612
      · rw [hs_eq]; change s4.getReg .x24 = _; rw [h4_24]; dsimp [activeBeta]; rw [ite_eq_left hst1]
    · have hult : (s4.getReg .x22).ult (s4.getReg .x23) = false := by
        cases h : (s4.getReg .x22).ult (s4.getReg .x23)
        · rfl
        · have hv := BitVec.ult_iff_toNat_lt.mp h
          rw [h4_22, h4_23, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      let s4a := execInstrBr s4 (.BLTU .x22 .x23 8)
      have hs4a_eq : s4a = s4.setPC (s4.pc + 4) := by simp [s4a, execInstrBr, hult]
      have hpc4a : s4a.pc = pcAt 3613 := by rw [hs4a_eq]; change s4.pc + 4 = _; rw [hpc4]; exact pc_add 3612 1
      obtain ⟨sB, hcB, hpcB, hmB, hrB_24, hrB⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3613) (by omega)
        .x24 .x24 (by decide) 1 p4.tail.head s4a hpc4a
      have hB_24 : sB.getReg .x24 = BitVec.ofNat 64 activeBeta := by
        rw [hrB_24, show s4a.getReg .x24 = BitVec.ofNat 64 (cfg.beta - 1) by rw [hs4a_eq]; exact h4_24,
          bv_add_one]
        dsimp [activeBeta]; rw [ite_eq_right hst1, Nat.sub_add_cancel (by omega)]
      exact ⟨sB, 2, hbltu_beta.trans hcB, by omega, hpcB, hmB.trans (by rw [hs4a_eq]; rfl),
        (hrB .x21 (by decide)).trans (by rw [hs4a_eq]; exact h4_21), hB_24,
        (hrB .x29 (by decide)).trans (by rw [hs4a_eq]; exact h4_29),
        (hrB .x30 (by decide)).trans (by rw [hs4a_eq]; exact h4_30)⟩
  obtain ⟨sB, bsB, hcB, hbsB, hpcB, hm4B, hB_21, hB_24, hB_29, hB_30⟩ := hbeta_step
  -- 3614: ADD x22, x21, x24
  have p6 := p4.tail.tail
  obtain ⟨s5, hc5, hpc5, hm5, hr5_22, hr5⟩ := ex_add (whole := bkzImage cfg) (regions := regions) (idx := 3614) (by omega)
    .x22 .x21 .x24 (by decide) p6.head sB hpcB
  have h5_21 : s5.getReg .x21 = BitVec.ofNat 64 pos := (hr5 .x21 (by decide)).trans hB_21
  have h5_22 : s5.getReg .x22 = BitVec.ofNat 64 (pos + activeBeta) := by
    rw [hr5_22, hB_21, hB_24, ← BitVec.ofNat_add]
  have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29 (by decide)).trans hB_29
  have h5_30 : s5.getReg .x30 = BitVec.ofNat 64 k := (hr5 .x30 (by decide)).trans hB_30
  have hact_le : activeBeta ≤ cfg.beta := by dsimp [activeBeta]; split_ifs <;> omega
  -- 3615..3616: BLTU x22 x30 8 + ADDI x22 x30 0 -> 3617 with x22 = stop
  have hbltu_min := step_at (whole := bkzImage cfg) (regions := regions) (by unfold IDX_BLOCK_SETUP; omega) (.BLTU .x22 .x30 8)
    p6.tail.head s5 hpc5 (by cases regions <;> rfl) rfl
  have hmin_step : ∃ sM bsM, Cps (bkzImage cfg) regions s5 sM bsM bsM ∧ bsM ≤ 2 ∧
      sM.pc = pcAt 3617 ∧ sM.mem = s5.mem ∧
      sM.getReg .x21 = BitVec.ofNat 64 pos ∧
      sM.getReg .x22 = BitVec.ofNat 64 stop ∧
      sM.getReg .x29 = BitVec.ofNat 64 heap ∧
      sM.getReg .x30 = BitVec.ofNat 64 k := by
    by_cases hlt : pos + activeBeta < k
    · have hult : (s5.getReg .x22).ult (s5.getReg .x30) = true := by
        rw [BitVec.ult_iff_toNat_lt, h5_22, h5_30, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hlt
      have hs_eq : execInstrBr s5 (.BLTU .x22 .x30 8) = s5.setPC (s5.pc + signExtend13 8) := by
        simp [execInstrBr, hult]
      refine ⟨execInstrBr s5 (.BLTU .x22 .x30 8), 1, hbltu_min, by omega, ?_,
        by rw [hs_eq]; rfl, by rw [hs_eq]; exact h5_21, ?_, by rw [hs_eq]; exact h5_29, by rw [hs_eq]; exact h5_30⟩
      · rw [hs_eq]; change s5.pc + signExtend13 8 = pcAt 3617; rw [hpc5]; exact pc_add_signExtend13_8 3615
      · rw [hs_eq]; change s5.getReg .x22 = _; rw [h5_22]; congr 1; dsimp [stop]; omega
    · have hult : (s5.getReg .x22).ult (s5.getReg .x30) = false := by
        cases h : (s5.getReg .x22).ult (s5.getReg .x30)
        · rfl
        · have hv := BitVec.ult_iff_toNat_lt.mp h
          rw [h5_22, h5_30, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      let s5a := execInstrBr s5 (.BLTU .x22 .x30 8)
      have hs5a_eq : s5a = s5.setPC (s5.pc + 4) := by simp [s5a, execInstrBr, hult]
      have hpc5a : s5a.pc = pcAt 3616 := by rw [hs5a_eq]; change s5.pc + 4 = _; rw [hpc5]; exact pc_add 3615 1
      obtain ⟨sM, hcM, hpcM, hmM, hrM_22, hrM⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3616) (by omega)
        .x22 .x30 (by decide) 0 p6.tail.tail.head s5a hpc5a
      have hM_22 : sM.getReg .x22 = BitVec.ofNat 64 stop := by
        rw [hrM_22, show s5a.getReg .x30 = BitVec.ofNat 64 k by rw [hs5a_eq]; exact h5_30]
        have h0 : signExtend12 (0 : BitVec 12) = 0#64 := by decide
        rw [h0, BitVec.add_zero]; congr 1; dsimp [stop]; omega
      exact ⟨sM, 2, hbltu_min.trans hcM, by omega, hpcM, hmM.trans (by rw [hs5a_eq]; rfl),
        (hrM .x21 (by decide)).trans (by rw [hs5a_eq]; exact h5_21), hM_22,
        (hrM .x29 (by decide)).trans (by rw [hs5a_eq]; exact h5_29),
        (hrM .x30 (by decide)).trans (by rw [hs5a_eq]; exact h5_30)⟩
  obtain ⟨sM, bsM, hcM, hbsM, hpcM, hm5M, hM_21, hM_22, hM_29, hM_30⟩ := hmin_step
  have hm0M : sM.mem = s0.mem := hm5M.trans (hm5.trans (hm4B.trans (hm3.trans (hm2.trans (hm1.trans hm0)))))
  -- 3617..3620: store SLOT_STOP, SUB x23 x22 x21, store SLOT_S, store SLOT_FOUND := 0
  have p9 := p6.tail.tail.tail
  obtain ⟨s6, hc6, hpc6, hreal6, h6_stop, h6_sl, hr6⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3617) (by omega)
    .x22 (by unfold SLOT_STOP; omega) p9.head sM hpcM hM_29 (hreal0.of_mem_eq hm0M) acc
  have h6_21 : s6.getReg .x21 = BitVec.ofNat 64 pos := (hr6 .x21).trans hM_21
  have h6_22 : s6.getReg .x22 = BitVec.ofNat 64 stop := (hr6 .x22).trans hM_22
  have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap := (hr6 .x29).trans hM_29
  have h6_30 : s6.getReg .x30 = BitVec.ofNat 64 k := (hr6 .x30).trans hM_30
  obtain ⟨s7, hc7, hpc7, hm7, hr7_23, hr7⟩ := ex_sub (whole := bkzImage cfg) (regions := regions) (idx := 3618) (by omega)
    .x23 .x22 .x21 (by decide) p9.tail.head s6 hpc6
  have h7_23 : s7.getReg .x23 = BitVec.ofNat 64 (stop - pos) := by
    rw [hr7_23, h6_22, h6_21]
    have hle : pos ≤ stop := by dsimp [stop]; omega
    have hadd : BitVec.ofNat 64 (stop - pos) + BitVec.ofNat 64 pos = BitVec.ofNat 64 stop := by
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel hle]
    exact (eq_sub_of_add_eq hadd).symm
  have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap := (hr7 .x29 (by decide)).trans h6_29
  have h7_30 : s7.getReg .x30 = BitVec.ofNat 64 k := (hr7 .x30 (by decide)).trans h6_30
  obtain ⟨s8, hc8, hpc8, hreal8, h8_s, h8_sl, hr8⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3619) (by omega)
    .x23 (by unfold SLOT_S; omega) p9.tail.tail.head s7 hpc7 h7_29 (hreal6.of_mem_eq hm7) acc
  have h8_29 : s8.getReg .x29 = BitVec.ofNat 64 heap := (hr8 .x29).trans h7_29
  have h8_30 : s8.getReg .x30 = BitVec.ofNat 64 k := (hr8 .x30).trans h7_30
  obtain ⟨s9, hc9, hpc9, hreal9, h9_f, h9_sl, hr9⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3620) (by omega)
    .x0 (by unfold SLOT_FOUND; omega) p9.tail.tail.tail.head s8 hpc8 h8_29 hreal8 acc
  have hsl_09 : SlotsBelowEq heap 50 s0 s9 :=
    ((((SlotsBelowEq.of_mem_eq hm0M).trans
      (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_STOP; omega) h6_sl)).trans
      (SlotsBelowEq.of_mem_eq hm7)).trans
      (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_S; omega) h8_sl)).trans
      (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_FOUND; omega) h9_sl)
  have hch_eq : s9.getMem (slotAddress heap SLOT_CHANGED) = s0.getMem (slotAddress heap SLOT_CHANGED) :=
    (h9_sl SLOT_CHANGED (by unfold SLOT_CHANGED; omega) (by unfold SLOT_CHANGED SLOT_FOUND; omega)).trans
      ((h8_sl SLOT_CHANGED (by unfold SLOT_CHANGED; omega) (by unfold SLOT_CHANGED SLOT_S; omega)).trans
        ((congrFun hm7 _).trans ((h6_sl SLOT_CHANGED (by unfold SLOT_CHANGED; omega) (by unfold SLOT_CHANGED SLOT_STOP; omega)).trans
          (congrFun hm0M _))))
  refine ⟨s9, _, (((((((((hc0.trans hc1).trans hc2).trans hc3).trans hcB).trans hc5).trans hcM).trans hc6).trans hc7).trans hc8).trans hc9,
    by omega, hpc9, hreal9.toBase, hreal9.wordVal,
    (h9_sl SLOT_STOP (by unfold SLOT_STOP; omega) (by unfold SLOT_STOP SLOT_FOUND; omega)).trans
      ((h8_sl SLOT_STOP (by unfold SLOT_STOP; omega) (by unfold SLOT_STOP SLOT_S; omega)).trans
        ((congrFun hm7 _).trans (h6_stop.trans hM_22))),
    (h9_sl SLOT_S (by unfold SLOT_S; omega) (by unfold SLOT_S SLOT_FOUND; omega)).trans (h8_s.trans h7_23),
    h9_f.trans (getReg_x0 s8), hsl_09, hch_eq, (hr9 .x29).trans h8_29, (hr9 .x30).trans h8_30⟩

/-- Block 20 (`bkz_no_improve`, `5103..5106`): increments `SLOT_POS` and jumps back to `IDX_POS_LOOP`. -/
theorem blk20_noImprove_at {cfg : BkzConfig} {regions : Option MemoryRegions} {heap pos : Nat}
    (_hpos : pos < 2 ^ 60)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (s0 : State) (hpc : s0.pc = pcAt IDX_NO_IMPROVE)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ t, Cps (bkzImage cfg) regions s0 t 4 4 ∧
      t.pc = pcAt IDX_POS_LOOP ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words w) ∧
      t.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 (pos + 1) ∧
      (∀ slot < 64, slot ≠ SLOT_POS → t.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot)) ∧
      t.getReg .x29 = s0.getReg .x29 ∧ t.getReg .x30 = s0.getReg .x30 := by
  have hslices := (bkzBlockSlices cfg).b20
  unfold blk20_noImprove at hslices
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 5361) (by omega)
    .x21 (by decide) (by unfold SLOT_POS; omega) hslices.head s0 hpc h29 acc
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 pos := hr1_21.trans hPos
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = s0.getReg .x30 := hr1 .x30 (by decide)
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 5362) (by omega)
    .x21 .x21 (by decide) 1 hslices.tail.head s1 hpc1
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 (pos + 1) := by
    rw [hr2_21, h1_21]; exact bv_add_one
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans h1_29
  have h2_30 : s2.getReg .x30 = s0.getReg .x30 := (hr2 .x30 (by decide)).trans h1_30
  obtain ⟨s3, hc2, hpc3, hreal3, h3_pos, h3_sl, hr3⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5363) (by omega)
    .x21 (by unfold SLOT_POS; omega) hslices.tail.tail.head s2 hpc2 h2_29 (hreal0.of_mem_eq (hm1.trans hm0)) acc
  obtain ⟨s4, hc3, hpc4, hm3, hr4⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
    (by unfold IDX_NO_IMPROVE; omega) (by unfold IDX_POS_LOOP; omega) hslices.tail.tail.tail.head s3 hpc3
  have hreal4 := hreal3.of_mem_eq hm3
  exact ⟨s4, ((hc0.trans hc1).trans hc2).trans hc3, hpc4, hreal4.toBase, hreal4.wordVal,
    (congrFun hm3 _).trans (h3_pos.trans h2_21),
    fun slot hlt hne => (congrFun hm3 _).trans ((h3_sl slot hlt hne).trans (congrFun (hm1.trans hm0) _)),
    ((hr4 .x29).trans ((hr3 .x29).trans h2_29)).trans h29.symm,
    (hr4 .x30).trans ((hr3 .x30).trans h2_30)⟩

/-- Block 21 (`bkz_tour_end`, `5365..5380`, len 16): progressive early-exit.
- If `changed = true`: increments `SLOT_TOUR := tour + 1`, continuing to `IDX_POS_LOOP` iff `tour + 1 < cfg.tours`.
- If `changed = false` and `tour < cfg.tours1` (Stage 1 fixed point): fast-forwards `SLOT_TOUR := cfg.tours1`
  and continues to `IDX_POS_LOOP` (entering Stage 2 since `cfg.tours1 < cfg.tours`).
- If `changed = false` and `cfg.tours1 ≤ tour` (Stage 2 fixed point): exits to `IDX_EXIT`. -/
theorem blk21_tourEnd_at {cfg : BkzConfig} {regions : Option MemoryRegions} {heap tour : Nat}
    (htours1_lt : cfg.tours1 < cfg.tours) (htours_lt : cfg.tours < 2048)
    (htour_lt : tour < cfg.tours) (changed : Bool)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (s0 : State) (hpc : s0.pc = pcAt IDX_TOUR_END)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hTour : s0.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 tour)
    (hCh : s0.getMem (slotAddress heap SLOT_CHANGED) = BitVec.ofNat 64 (if changed then 1 else 0))
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    let nextTour : Nat := if changed then tour + 1 else cfg.tours1
    let cont : Bool := if changed then decide (tour + 1 < cfg.tours) else decide (tour < cfg.tours1)
    ∃ t bs, Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 16 ∧
      t.pc = pcAt (if cont then IDX_POS_LOOP else IDX_EXIT) ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words w) ∧
      (cont = true →
        t.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 nextTour ∧
        t.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 0 ∧
        t.getMem (slotAddress heap SLOT_CHANGED) = BitVec.ofNat 64 0) ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = s0.getReg .x29 ∧ t.getReg .x30 = s0.getReg .x30 := by
  dsimp only
  have hslices := (bkzBlockSlices cfg).b21
  unfold blk21_tourEnd at hslices
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 5376) (by unfold IDX_TOUR_END; rfl)
  have ⟨pGate, hslices⟩ := hslices.seq_cons_eq (next := 5378) (by rw [len_gateLtu])
  have ⟨pTail, _⟩ := hslices.seq_cons_eq (next := 5381) rfl
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  -- 5365..5368: increment SLOT_TOUR, load SLOT_CHANGED
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 5365) (by omega)
    .x21 (by decide) (by unfold SLOT_TOUR; omega) p0.head s0 hpc h29 acc
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 tour := hr1_21.trans hTour
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = s0.getReg .x30 := hr1 .x30 (by decide)
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 5366) (by omega)
    .x21 .x21 (by decide) 1 p0.tail.head s1 hpc1
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 (tour + 1) := by rw [hr2_21, h1_21]; exact bv_add_one
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans h1_29
  have h2_30 : s2.getReg .x30 = s0.getReg .x30 := (hr2 .x30 (by decide)).trans h1_30
  obtain ⟨s3, hc2, hpc3, hreal3, h3_tour, h3_sl, hr3⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5367) (by omega)
    .x21 (by unfold SLOT_TOUR; omega) p0.tail.tail.head s2 hpc2 h2_29 (hreal0.of_mem_eq (hm1.trans hm0)) acc
  have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 (tour + 1) := (hr3 .x21).trans h2_21
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29).trans h2_29
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (hr3 .x30).trans h2_30
  have hsl_03 : SlotsBelowEq heap 48 s0 s3 :=
    (SlotsBelowEq.of_mem_eq (hm1.trans hm0)).trans (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_TOUR; omega) h3_sl)
  obtain ⟨s4, hc3, hpc4, hm3, hr4_22, hr4⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 5368) (by omega)
    .x22 (by decide) (by unfold SLOT_CHANGED; omega) p0.tail.tail.tail.head s3 hpc3 h3_29 acc
  have h4_21 : s4.getReg .x21 = BitVec.ofNat 64 (tour + 1) := (hr4 .x21 (by decide)).trans h3_21
  have h4_22 : s4.getReg .x22 = BitVec.ofNat 64 (if changed then 1 else 0) :=
    hr4_22.trans ((h3_sl SLOT_CHANGED (by unfold SLOT_CHANGED; omega) (by unfold SLOT_CHANGED SLOT_TOUR; omega)).trans
      ((congrFun (hm1.trans hm0) _).trans hCh))
  have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29 (by decide)).trans h3_29
  have h4_30 : s4.getReg .x30 = s0.getReg .x30 := (hr4 .x30 (by decide)).trans h3_30
  -- Shared tail helper starting at PC 5375 with `x21 = newTour < 2048` and `SLOT_TOUR = newTour`
  have p4 := p0.tail.tail.tail.tail
  have p75 := p4.tail.tail.tail.tail.tail.tail
  have hTailRun : ∀ (newTour : Nat) (hnt_lt : newTour < 2048) (sA : State),
      sA.pc = pcAt 5375 → sA.getReg .x21 = BitVec.ofNat 64 newTour →
      sA.getReg .x29 = BitVec.ofNat 64 heap → sA.getReg .x30 = s0.getReg .x30 →
      sA.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 newTour →
      RealizesLive cfg sA heap (fun _ => False) cells0 words →
      ∃ t bs, Cps (bkzImage cfg) regions sA t bs bs ∧ bs ≤ 6 ∧
        t.pc = pcAt (if decide (newTour < cfg.tours) then IDX_POS_LOOP else IDX_EXIT) ∧
        CellHeap64.Realizes t heap baseCells ∧
        (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words w) ∧
        (decide (newTour < cfg.tours) = true →
          t.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 newTour ∧
          t.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 0 ∧
          t.getMem (slotAddress heap SLOT_CHANGED) = BitVec.ofNat 64 0) ∧
        SlotsBelowEq heap 48 sA t ∧
        t.getReg .x29 = s0.getReg .x29 ∧ t.getReg .x30 = s0.getReg .x30 := by
    intro newTour hnt_lt sA hpcA hA_21 hA_29 hA_30 hA_tour hrealA
    obtain ⟨sB, hcA, hpcB, hmA, hrB_22, hrB⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 5375) (by omega)
      .x22 .x0 (by decide) (BitVec.ofNat 12 cfg.tours) p75.head sA hpcA
    have hB_21 : sB.getReg .x21 = BitVec.ofNat 64 newTour := (hrB .x21 (by decide)).trans hA_21
    have hB_22 : sB.getReg .x22 = BitVec.ofNat 64 cfg.tours := by
      rw [hrB_22, getReg_x0, BitVec.zero_add]; exact signExtend12_ofNat_lt2048 cfg.tours htours_lt
    have hB_29 : sB.getReg .x29 = BitVec.ofNat 64 heap := (hrB .x29 (by decide)).trans hA_29
    have hB_30 : sB.getReg .x30 = s0.getReg .x30 := (hrB .x30 (by decide)).trans hA_30
    obtain ⟨sC, g2, hcB, hg2, hpcC, hmB, hrC⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
      (by omega) (by unfold IDX_EXIT; omega) .x21 .x22 pGate sB hpcB
    have hmAC : sC.mem = sA.mem := hmB.trans hmA
    have hlt_iff : ((sB.getReg .x21).toNat < (sB.getReg .x22).toNat) ↔ (newTour < cfg.tours) := by
      rw [hB_21, hB_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases hmore : newTour < cfg.tours
    · rw [ite_eq_left (hlt_iff.mpr hmore)] at hg2 hpcC; subst hg2
      have hC_29 : sC.getReg .x29 = BitVec.ofNat 64 heap := (hrC .x29).trans hB_29
      have hC_30 : sC.getReg .x30 = s0.getReg .x30 := (hrC .x30).trans hB_30
      obtain ⟨sD, hcC, hpcD, hrealD, hD_pos, hD_sl, hrD⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5378) (by omega)
        .x0 (by unfold SLOT_POS; omega) pTail.head sC hpcC hC_29 (hrealA.of_mem_eq hmAC) acc
      have hD_29 : sD.getReg .x29 = BitVec.ofNat 64 heap := (hrD .x29).trans hC_29
      have hD_30 : sD.getReg .x30 = s0.getReg .x30 := (hrD .x30).trans hC_30
      obtain ⟨sE, hcD, hpcE, hrealE, hE_ch, hE_sl, hrE⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5379) (by omega)
        .x0 (by unfold SLOT_CHANGED; omega) pTail.tail.head sD hpcD hD_29 hrealD acc
      obtain ⟨sF, hcE, hpcF, hmE, hrF⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
        (by omega) (by unfold IDX_POS_LOOP; omega) pTail.tail.tail.head sE hpcE
      have hrealF := hrealE.of_mem_eq hmE
      refine ⟨sF, _, (((hcA.trans hcB).trans hcC).trans hcD).trans hcE, by omega,
        by simp [hmore, hpcF], hrealF.toBase, hrealF.wordVal, fun _ => ?_,
        (((SlotsBelowEq.of_mem_eq hmAC).trans
          (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_POS; omega) hD_sl)).trans
          (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_CHANGED; omega) hE_sl)).trans
          (SlotsBelowEq.of_mem_eq hmE),
        ((hrF .x29).trans ((hrE .x29).trans hD_29)).trans h29.symm, (hrF .x30).trans ((hrE .x30).trans hD_30)⟩
      exact ⟨(congrFun hmE _).trans ((hE_sl SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_CHANGED; omega)).trans
          ((hD_sl SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_POS; omega)).trans
            ((congrFun hmAC _).trans hA_tour))),
        (congrFun hmE _).trans ((hE_sl SLOT_POS (by unfold SLOT_POS; omega) (by unfold SLOT_POS SLOT_CHANGED; omega)).trans
          (hD_pos.trans (getReg_x0 sC))),
        (congrFun hmE _).trans (hE_ch.trans (getReg_x0 sD))⟩
    · rw [ite_eq_right (mt hlt_iff.mp hmore)] at hg2 hpcC; subst hg2
      have hrealC := hrealA.of_mem_eq hmAC
      exact ⟨sC, 3, hcA.trans hcB, by omega, by simp [hmore, hpcC], hrealC.toBase, hrealC.wordVal,
        fun h => by simp [hmore] at h, SlotsBelowEq.of_mem_eq hmAC,
        ((hrC .x29).trans hB_29).trans h29.symm, (hrC .x30).trans hB_30⟩
  -- 5369: BNE x22, x0, 24
  have hbne := step_at (whole := bkzImage cfg) (regions := regions) (by unfold IDX_TOUR_END; omega) (.BNE .x22 .x0 24)
    p4.head s4 hpc4 (by cases regions <;> rfl) rfl
  cases changed with
  | true =>
    have hne0 : (s4.getReg .x22 != s4.getReg .x0) = true := by rw [h4_22, getReg_x0]; decide
    let s5 := execInstrBr s4 (.BNE .x22 .x0 24)
    have hs5_eq : s5 = s4.setPC (s4.pc + signExtend13 24) := by simp [s5, execInstrBr, hne0]
    have hpc5 : s5.pc = pcAt 5375 := by rw [hs5_eq]; change s4.pc + signExtend13 24 = _; rw [hpc4]; exact pc_add_signExtend13_24 5369
    have hm35 : s5.mem = s3.mem := by rw [hs5_eq]; exact hm3
    obtain ⟨t, bsT, hcT, hbsT, hpcT, hRealT, hWordsT, hContT, hslT, hT29, hT30⟩ :=
      hTailRun (tour + 1) (by omega) s5 hpc5 (by rw [hs5_eq]; exact h4_21)
        (by rw [hs5_eq]; exact h4_29) (by rw [hs5_eq]; exact h4_30)
        ((congrFun hm35 _).trans (h3_tour.trans h2_21)) (hreal3.of_mem_eq hm35)
    exact ⟨t, _, ((((hc0.trans hc1).trans hc2).trans hc3).trans hbne).trans hcT, by omega,
      hpcT, hRealT, hWordsT, hContT,
      (hsl_03.trans (SlotsBelowEq.of_mem_eq hm35)).trans hslT, hT29, hT30⟩
  | false =>
    have heq0 : (s4.getReg .x22 != s4.getReg .x0) = false := by rw [h4_22, getReg_x0]; decide
    let s5 := execInstrBr s4 (.BNE .x22 .x0 24)
    have hs5_eq : s5 = s4.setPC (s4.pc + 4) := by simp [s5, execInstrBr, heq0]
    have hpc5 : s5.pc = pcAt 5370 := by rw [hs5_eq]; change s4.pc + 4 = _; rw [hpc4]; exact pc_add 5369 1
    have h5_21 : s5.getReg .x21 = BitVec.ofNat 64 (tour + 1) := by rw [hs5_eq]; exact h4_21
    have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := by rw [hs5_eq]; exact h4_29
    have h5_30 : s5.getReg .x30 = s0.getReg .x30 := by rw [hs5_eq]; exact h4_30
    have hm35 : s5.mem = s3.mem := by rw [hs5_eq]; exact hm3
    -- 5370: ADDI x23, x0, cfg.tours1 + 1
    obtain ⟨s6, hc5, hpc6, hm5, hr6_23, hr6⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 5370) (by omega)
      .x23 .x0 (by decide) (BitVec.ofNat 12 (cfg.tours1 + 1)) p4.tail.head s5 hpc5
    have h6_21 : s6.getReg .x21 = BitVec.ofNat 64 (tour + 1) := (hr6 .x21 (by decide)).trans h5_21
    have h6_23 : s6.getReg .x23 = BitVec.ofNat 64 (cfg.tours1 + 1) := by
      rw [hr6_23, getReg_x0, BitVec.zero_add]; exact signExtend12_ofNat_lt2048 (cfg.tours1 + 1) (by omega)
    have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap := (hr6 .x29 (by decide)).trans h5_29
    have h6_30 : s6.getReg .x30 = s0.getReg .x30 := (hr6 .x30 (by decide)).trans h5_30
    -- 5371: BLTU x21, x23, 8
    have hbltu := step_at (whole := bkzImage cfg) (regions := regions) (by unfold IDX_TOUR_END; omega) (.BLTU .x21 .x23 8)
      p4.tail.tail.head s6 hpc6 (by cases regions <;> rfl) rfl
    by_cases hst1 : tour < cfg.tours1
    · have hult : (s6.getReg .x21).ult (s6.getReg .x23) = true := by
        rw [BitVec.ult_iff_toNat_lt, h6_21, h6_23, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      let s7 := execInstrBr s6 (.BLTU .x21 .x23 8)
      have hs7_eq : s7 = s6.setPC (s6.pc + signExtend13 8) := by simp [s7, execInstrBr, hult]
      have hpc7 : s7.pc = pcAt 5373 := by rw [hs7_eq]; change s6.pc + signExtend13 8 = _; rw [hpc6]; exact pc_add_signExtend13_8 5371
      have h7_23 : s7.getReg .x23 = BitVec.ofNat 64 (cfg.tours1 + 1) := by rw [hs7_eq]; exact h6_23
      have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap := by rw [hs7_eq]; exact h6_29
      have h7_30 : s7.getReg .x30 = s0.getReg .x30 := by rw [hs7_eq]; exact h6_30
      have hm37 : s7.mem = s3.mem := (by rw [hs7_eq]; rfl : s7.mem = s6.mem).trans (hm5.trans hm35)
      -- 5373: ADDI x21, x23, -1
      obtain ⟨s8, hc7, hpc8, hm7, hr8_21, hr8⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 5373) (by omega)
        .x21 .x23 (by decide) (-1) p4.tail.tail.tail.tail.head s7 hpc7
      have h8_21 : s8.getReg .x21 = BitVec.ofNat 64 cfg.tours1 := by
        rw [hr8_21, h7_23]; exact bv_sub_one (by omega) (by omega)
      have h8_29 : s8.getReg .x29 = BitVec.ofNat 64 heap := (hr8 .x29 (by decide)).trans h7_29
      have h8_30 : s8.getReg .x30 = s0.getReg .x30 := (hr8 .x30 (by decide)).trans h7_30
      -- 5374: SD x29, x21, SLOT_TOUR
      obtain ⟨s9, hc8, hpc9, hreal9, h9_tour, h9_sl, hr9⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5374) (by omega)
        .x21 (by unfold SLOT_TOUR; omega) p4.tail.tail.tail.tail.tail.head s8 hpc8 h8_29
        (hreal3.of_mem_eq (hm7.trans hm37)) acc
      obtain ⟨t, bsT, hcT, hbsT, hpcT, hRealT, hWordsT, hContT, hslT, hT29, hT30⟩ :=
        hTailRun cfg.tours1 (by omega) s9 hpc9 ((hr9 .x21).trans h8_21) ((hr9 .x29).trans h8_29)
          ((hr9 .x30).trans h8_30) (h9_tour.trans h8_21) hreal9
      simp only [htours1_lt, decide_true, ↓reduceIte] at hpcT hContT
      exact ⟨t, _, (((((((hc0.trans hc1).trans hc2).trans hc3).trans hbne).trans hc5).trans hbltu).trans hc7).trans (hc8.trans hcT),
        by omega, by simp [hst1, hpcT], hRealT, hWordsT, fun _ => hContT trivial,
        (((hsl_03.trans (SlotsBelowEq.of_mem_eq (hm7.trans hm37))).trans
          (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_TOUR; omega) h9_sl)).trans hslT),
        hT29, hT30⟩
    · have hult : (s6.getReg .x21).ult (s6.getReg .x23) = false := by
        cases h : (s6.getReg .x21).ult (s6.getReg .x23)
        · rfl
        · have hv := BitVec.ult_iff_toNat_lt.mp h
          rw [h6_21, h6_23, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      let s7 := execInstrBr s6 (.BLTU .x21 .x23 8)
      have hs7_eq : s7 = s6.setPC (s6.pc + 4) := by simp [s7, execInstrBr, hult]
      have hpc7 : s7.pc = pcAt 5372 := by rw [hs7_eq]; change s6.pc + 4 = _; rw [hpc6]; exact pc_add 5371 1
      obtain ⟨s8, hc7, hpc8, hm7, hr8⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
        (by unfold IDX_TOUR_END; omega) (by unfold IDX_EXIT; omega) p4.tail.tail.tail.head s7 hpc7
      have hm38 : s8.mem = s3.mem := hm7.trans ((by rw [hs7_eq]; rfl : s7.mem = s6.mem).trans (hm5.trans hm35))
      have hreal8 := hreal3.of_mem_eq hm38
      exact ⟨s8, 8, ((((((hc0.trans hc1).trans hc2).trans hc3).trans hbne).trans hc5).trans hbltu).trans hc7,
        by omega, by simp [hst1, hpc8], hreal8.toBase, hreal8.wordVal,
        fun h => by simp [hst1] at h,
        hsl_03.trans (SlotsBelowEq.of_mem_eq hm38),
        ((hr8 .x29).trans (by rw [hs7_eq]; exact h6_29)).trans h29.symm,
        (hr8 .x30).trans (by rw [hs7_eq]; exact h6_30)⟩

/-- Block 22 (`bkz_exit`, `5123..5124`): executes displaced `ADDI x21, x0, 0` and jumps to `pcAt 2990`. -/
theorem blk22_exit_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    (s0 : State) (hpc : s0.pc = pcAt IDX_EXIT) :
    ∃ t, Cps (bkzImage cfg) regions s0 t 2 2 ∧
      t.pc = pcAt RESUME_OUTPUT_IDX ∧ t.mem = s0.mem ∧
      t.getReg .x21 = 0 ∧ t.getReg .x29 = s0.getReg .x29 ∧ t.getReg .x30 = s0.getReg .x30 := by
  have hslices := (bkzBlockSlices cfg).b22
  unfold blk22_exit at hslices
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 5381) (by omega)
    .x21 .x0 (by decide) 0 hslices.head s0 hpc
  have h1_21 : s1.getReg .x21 = 0 := by rw [hr1_21, getReg_x0]; decide
  obtain ⟨s2, hc1, hpc2, hm1, hr2⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
    (by unfold IDX_EXIT; omega) (by unfold RESUME_OUTPUT_IDX; omega) hslices.tail.head s1 hpc1
  exact ⟨s2, hc0.trans hc1, hpc2, hm1.trans hm0, (hr2 .x21).trans h1_21,
    (hr2 .x29).trans (hr1 .x29 (by decide)), (hr2 .x30).trans (hr1 .x30 (by decide))⟩

/-! ## Section 4: Transported LLL Re-entry, Coroutine Induction & Parametric Certificate -/

/-- Worst-case step/cycle cap for one `bkz_insert_and_reenter_at` call (`pairCap = 122`). -/
def insertCyclesCap (cfg : BkzConfig) : Nat :=
  cfg.beta * (cfg.maxDim * 363 + 62) + cfg.beta * (122 * (cfg.maxDim * 3875 + 150) + 40) + 54

/-- Worst-case step/cycle cap for one position step (`pos → pos + 1`) at limb bound `L` and node bound `nodeUB`. -/
def posStepCapL (cfg : BkzConfig) (L nodeUB : Nat) : Nat :=
  enumCyclesBoundOf cfg L nodeUB + insertCyclesCap cfg + CellRiscv64.coreBudget + 64

/-- Position-dependent step/cycle cap using Hadamard–Lovász `hlLimbsAt maxDim (min (pos + activeBeta) maxDim)`
and tail-split node bound (`nodeFull` when `pos + activeBeta ≤ maxDim`, `nodeTail` on trailing positions). -/
def posStepCapAt (cfg : BkzConfig) (maxDim activeBeta nodeFull nodeTail pos : Nat) : Nat :=
  posStepCapL cfg
    (hlLimbsAt maxDim (min (pos + activeBeta) maxDim))
    (if pos + activeBeta ≤ maxDim then nodeFull else nodeTail)

/-- Exact tour cap summing `posStepCapAt` over `pos ∈ [0, maxDim - 1)`. -/
def tourCapStage (cfg : BkzConfig) (maxDim activeBeta nodeFull nodeTail : Nat) : Nat :=
  (∑ pos ∈ Finset.range (maxDim - 1), posStepCapAt cfg maxDim activeBeta nodeFull nodeTail pos) + 20

/-- Total progressive cycle cap (`T₁ = cfg.tours1` Stage-1 tours at `β - 1` + `T₂ = cfg.tours - cfg.tours1` Stage-2 tours at `β`). -/
def bkzProgTotalCyclesCap (cfg : BkzConfig) (maxDim node1 node2 : Nat) : Nat :=
  CellRiscv64.coreBudget + 38 +
  cfg.tours1 * tourCapStage cfg maxDim (cfg.beta - 1) node1 node1 +
  (cfg.tours - cfg.tours1) * tourCapStage cfg maxDim cfg.beta node2 node1 + 300002

theorem hlLimbsAt_mono_stop {maxDim s₁ s₂ : Nat} (h12 : s₁ ≤ s₂) (h2m : s₂ ≤ maxDim) :
    hlLimbsAt maxDim s₁ ≤ hlLimbsAt maxDim s₂ := by
  unfold hlLimbsAt; dsimp only
  apply min_le_min
  · have := Nat.div_le_div_right (c := 32) (Nat.mul_le_mul_left 1098 h12); omega
  · set B := 2 * riscvDimensionEntryBits maxDim + (maxDim.log2 + 1)
    have hbits_ge : maxDim ≤ 4 * riscvDimensionEntryBits maxDim := by
      change maxDim ≤ 4 * ((maxDim ⌈/⌉ 4) + 16)
      rw [Nat.ceilDiv_eq_add_pred_div]
      have hmod := Nat.div_add_mod (maxDim + 4 - 1) 4
      have hlt := Nat.mod_lt (maxDim + 4 - 1) (by decide : 0 < 4)
      omega
    have hB : maxDim ≤ 2 * B := by dsimp only [B]; omega
    have h23_int : (23 : Int) * (s₁ : Int) * (B : Int) + 5 * (s₁ : Int) * ((maxDim : Int) - (s₁ : Int)) ≤
        23 * (s₂ : Int) * (B : Int) + 5 * (s₂ : Int) * ((maxDim : Int) - (s₂ : Int)) := by
      have h1 : (s₁ : Int) ≤ (s₂ : Int) := by exact_mod_cast h12
      have h2 : (s₂ : Int) ≤ (maxDim : Int) := by exact_mod_cast h2m
      have h3 : (maxDim : Int) ≤ 2 * (B : Int) := by exact_mod_cast hB
      have hdiff :
          (23 * (s₂ : Int) * (B : Int) + 5 * (s₂ : Int) * ((maxDim : Int) - (s₂ : Int))) -
          (23 * (s₁ : Int) * (B : Int) + 5 * (s₁ : Int) * ((maxDim : Int) - (s₁ : Int))) =
          ((s₂ : Int) - (s₁ : Int)) * (23 * (B : Int) + 5 * ((maxDim : Int) - (s₂ : Int) - (s₁ : Int))) := by ring
      nlinarith
    have h23_nat : 23 * (s₁ * B) + 5 * s₁ * (maxDim - s₁) ≤ 23 * (s₂ * B) + 5 * s₂ * (maxDim - s₂) := by
      have hcast : ((23 * (s₁ * B) + 5 * s₁ * (maxDim - s₁) : Nat) : Int) ≤
          ((23 * (s₂ * B) + 5 * s₂ * (maxDim - s₂) : Nat) : Int) := by
        push_cast [Nat.cast_sub (by omega : s₁ ≤ maxDim), Nat.cast_sub (by omega : s₂ ≤ maxDim)]
        linarith
      exact_mod_cast hcast
    have hceil : s₁ * B + (5 * s₁ * (maxDim - s₁) + 22) / 23 ≤ s₂ * B + (5 * s₂ * (maxDim - s₂) + 22) / 23 := by
      have hdiv := Nat.div_le_div_right (c := 23) (by omega : 23 * (s₁ * B) + 5 * s₁ * (maxDim - s₁) + 22 ≤ 23 * (s₂ * B) + 5 * s₂ * (maxDim - s₂) + 22)
      rw [Nat.add_assoc, Nat.mul_add_div (by decide : 0 < 23), Nat.add_assoc, Nat.mul_add_div (by decide : 0 < 23)] at hdiv
      exact hdiv
    have h32 := Nat.div_le_div_right (c := 32) (by omega : s₁ * B + (5 * s₁ * (maxDim - s₁) + 22) / 23 + 1 ≤ s₂ * B + (5 * s₂ * (maxDim - s₂) + 22) / 23 + 1)
    omega

theorem enumCyclesBoundOf_mono_L {cfg : BkzConfig} {L₁ L₂ nodeUB : Nat} (h : L₁ ≤ L₂) :
    enumCyclesBoundOf cfg L₁ nodeUB ≤ enumCyclesBoundOf cfg L₂ nodeUB := by
  unfold enumCyclesBoundOf enumNodeCycles
  have h07 : blk07CyclesBound cfg L₁ ≤ blk07CyclesBound cfg L₂ := by
    unfold blk07CyclesBound blk07BodyBound; gcongr
  have h08 : blk08CyclesBound L₁ ≤ blk08CyclesBound L₂ := by
    unfold blk08CyclesBound; dsimp only; gcongr
  have h09 : blk09CyclesBound cfg L₁ ≤ blk09CyclesBound cfg L₂ := by
    unfold blk09CyclesBound; dsimp only; gcongr
  have h10 : blk10CyclesBound cfg L₁ ≤ blk10CyclesBound cfg L₂ := by
    unfold blk10CyclesBound; dsimp only; gcongr
  have h13 : blk13CyclesBound L₁ ≤ blk13CyclesBound L₂ := by
    unfold blk13CyclesBound; omega
  have h14 : blk14CyclesBound L₁ ≤ blk14CyclesBound L₂ := by
    unfold blk14CyclesBound; omega
  gcongr

/-- Transported LLL re-entry (`pcAt 337 → pcAt 2989 → pcAt 3562`): executes `Initializer64` +
`CellOuter64.native_run_at` + patched `2989 → 3562` on `bkzImage cfg` under `extRegs`, framing
ALL `BkzWord`s automatically via `BkzTransport.transport_core`! -/
private theorem bkz_reenter_lll_at {maxDim S a b p k : Nat} {cfg : BkzConfig}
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
      steps ≤ CapacityBudget.initCap + CellOuter64.nativeBudget + 1 ∧
      cycles ≤ CapacityBudget.initCap + CellOuter64.nativeBudget + 1 ∧
      t.pc = pcAt IDX_ENTRY ∧
      CellHeap64.Realizes t (bkzHeap p k a b) baseCells' ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg (bkzHeap p k a b)) = words w) ∧
      t.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧
      t.getReg .x30 = BitVec.ofNat 64 k ∧
      t.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
      t.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k ∧
      CellLovasz64.Constants baseCells' ∧ baseCells' constantOne = 1 ∧
      sState.b = Hex.lllNative bIn (99 / 100) (by norm_num) (by norm_num) hk1 ∧
      TargetBounds.Boundary sState ∧
      Hex.isLLLReduced sState.b (99 / 100) (1 / 2) ∧
      Controller64.NativeView (CellPlan64.project baseCells') sState := by
  have hk256 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hf := hs.layout_facts hkp hp
  have hports := hs.tight_ports hkp hp
  have hsub := hs.tightRegions_sub hkp hp
  -- Step 1: `Initializer64` under `tightRegions`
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
  -- Step 2: `CellOuter64.native_run_at` under `tightRegions`
  obtain ⟨s2, st2, cy2, hOuter⟩ :=
    CellOuter64.native_run_at bIn (some (tightRegions p k a b)) s1 (bkzHeap p k a b) initCells
      hk1 hk256 hbound hind hView1 hConst1 hInit.pc h1_29 h1_30 h1_dim hInit.realizes hf.2.2.2.2 hports
  -- Step 3: Transport `s0 → s2` (`pcAt 2989`) via `BkzTransport.transport_core`
  have hnotTrap : ¬ OutputTrap s2 := by
    intro ht
    have hpc2 := hOuter.pc
    rcases ht with ⟨i, hi1, hi2, hpi⟩ | ⟨i, hi1, hi2, hpi, _⟩
    · rw [hpc2] at hpi
      have := congrArg BitVec.toNat hpi
      unfold pcAt at this; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
    · rw [hpc2] at hpi
      have := congrArg BitVec.toNat hpi
      unfold pcAt at this; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
  obtain ⟨hTrCps, hTrFrame⟩ := transport_core (bkzImage_patched cfg) hsub (hInit.execution.trans hOuter.execution) hnotTrap
  -- Step 4: Patched `2989 → 3562`
  obtain ⟨s3, hcP, hpc3, hm23, hr3⟩ := patch_2989_at (cfg := cfg) (regions := some (bkzExtRegs cfg p k S a b)) s2 hOuter.pc
  obtain ⟨passes, swaps, sState, hCounted, hView2, hConst2⟩ := hOuter.invariant
  have hC1_2 : (CellController64.run initCells k 1 80514847742).1 constantOne = 1 :=
    (controller_run_one initCells k 1 80514847742).trans hC1_1
  have hWords3 : ∀ w : BkzWord, w.placed cfg → s3.getMem (w.address cfg (bkzHeap p k a b)) = words w := by
    intro w hw
    have hout := bkzWord_outside_tightRegions cfg (p := p) (k := k) (a := a) (b := b) w hw hf.2.2.2.1
    exact (congrFun hm23 _).trans ((hTrFrame _ hout).trans (hWords w hw))
  have hInitB := CapacityBudget.init_bounds k hk256
  have hst1 := hInit.steps_bound.trans hInitB.1
  have hcy1 := hInit.cycles_bound.trans hInitB.2
  have hst2 := hOuter.steps_bound
  have hcy2 := hOuter.cycles_bound
  refine ⟨s3, st1 + st2 + 1, cy1 + cy2 + 1, (CellController64.run initCells k 1 80514847742).1, sState,
    hTrCps.trans hcP, by omega, by omega, hpc3,
    CellHeap64.realizes_of_memory hOuter.realizes hm23, hWords3,
    (hr3 .x29).trans hOuter.global, (hr3 .x30).trans hOuter.dimension,
    (congrFun hm23 _).trans ((hOuter.controls 1 (by simp)).trans h1_dest),
    (congrFun hm23 _).trans ((hOuter.controls 2 (by simp)).trans h1_dim),
    hConst2, hC1_2,
    countedReachable_done_eq_lllNative hk1 hind hCounted,
    TargetBounds.reachable_boundary hk256 hk256 hbound hind hCounted.reachable,
    CellOuter64.native_reduced bIn sState passes swaps hk256 hbound hind hCounted, hView2⟩

/-- Core invariant at `IDX_POS_LOOP = 3602` inside the BKZ coroutine. -/
structure CoroutineInv {maxDim S a b p k : Nat} (cfg : BkzConfig)
    (basis : Basis k) (tour pos : Nat) (changed : Bool) (bMat : Hex.Matrix Int k k)
    (s : State) (baseCells : Cell → Int) (words : BkzWord → Word) : Prop where
  pc : s.pc = pcAt IDX_POS_LOOP
  reg29 : s.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b)
  reg30 : s.getReg .x30 = BitVec.ofNat 64 k
  slotDest : s.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k)
  slotDim : s.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k
  slotTour : s.getMem (slotAddress (bkzHeap p k a b) SLOT_TOUR) = BitVec.ofNat 64 tour
  slotPos : s.getMem (slotAddress (bkzHeap p k a b) SLOT_POS) = BitVec.ofNat 64 pos
  slotChanged : s.getMem (slotAddress (bkzHeap p k a b) SLOT_CHANGED) = BitVec.ofNat 64 (if changed then 1 else 0)
  baseReal : CellHeap64.Realizes s (bkzHeap p k a b) baseCells
  wordVal : ∀ w : BkzWord, w.placed cfg → s.getMem (w.address cfg (bkzHeap p k a b)) = words w
  persistActive : words ⟨.persist, PERSIST_ACTIVE⟩ = 1#64
  consts : CellLovasz64.Constants baseCells
  constOne : baseCells constantOne = 1
  nativeState : ∃ sState : Hex.Internal.LLLState k k,
    sState.b = bMat ∧ TargetBounds.Boundary sState ∧
    Hex.isLLLReduced bMat (99 / 100) (1 / 2) ∧
    Controller64.NativeView (CellPlan64.project baseCells) sState
  sameLattice : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bMat v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v
  fullDet : Hex.GramSchmidt.Int.gramDet bMat k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl

/-- Single position step (`pos < k - 1`) for an arbitrary active block size `activeBeta`
(`cfg.beta - 1` during Stage 1, `cfg.beta` during Stage 2), using the tight Hadamard–Lovász
limb bound `hlLimbsAt maxDim stop` and any valid `ChernoffSpec bLim` covering `stop - pos ≤ bLim`. -/
private theorem bkz_posStep_at {maxDim S a b p k tour pos activeBeta bLim : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b) (ch : Chernoff.ChernoffSpec bLim)
    (hβ2 : 2 ≤ cfg.beta) (hβ48 : cfg.beta ≤ 48)
    (htours1_lt : cfg.tours1 < cfg.tours) (htours_lt : cfg.tours < 2048) (htour_lt : tour < cfg.tours)
    (hact_eq : activeBeta = if tour < cfg.tours1 then cfg.beta - 1 else cfg.beta)
    (hact2 : 2 ≤ activeBeta) (hact_le : activeBeta ≤ cfg.beta)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim) (hpos : pos + 1 < k)
    (hsLim : min (pos + activeBeta) k - pos ≤ bLim)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (hpost : postInsertBoundCheck99 p k cfg.beta (2 ^ 544) = true)
    (changed : Bool) (bMat : Hex.Matrix Int k k)
    (s0 : State) (baseCells : Cell → Int) (words : BkzWord → Word)
    (inv : CoroutineInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis tour pos changed bMat s0 baseCells words) :
    ∃ (bNext : Hex.Matrix Int k k) (improved : Bool) (t : State) (steps cycles : Nat)
      (baseCells' : Cell → Int) (words' : BkzWord → Word),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
      steps ≤ posStepCapL cfg (hlLimbsAt maxDim (min (pos + activeBeta) maxDim)) ch.nodeUB ∧
      cycles ≤ posStepCapL cfg (hlLimbsAt maxDim (min (pos + activeBeta) maxDim)) ch.nodeUB ∧
      BkzStepRel (by omega : 1 ≤ k) hact2 pos hpos (99 / 100) (by norm_num) (by norm_num) bMat bNext improved ∧
      CoroutineInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis tour (pos + 1) (changed || improved) bNext t baseCells' words' := by
  have hk256 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hk_cfg : k ≤ cfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have acc := hs.access hkp hp
  let stop := min (pos + activeBeta) k
  have hstop_le : stop ≤ k := Nat.min_le_right _ _
  have hpos_lt : pos < stop := by dsimp [stop]; omega
  have hs_leβ : stop - pos ≤ cfg.beta := by dsimp [stop]; omega
  have hstop_le_max : stop ≤ min (pos + activeBeta) maxDim := by dsimp [stop]; omega
  let L := hlLimbsAt maxDim stop
  have hL_pos : 0 < L := hlLimbsAt_pos maxDim stop
  have hL_le_det : L ≤ detLimbBound cfg := by
    have h1 := hlLimbsAt_le_detLimbBound maxDim stop (by omega)
    unfold detLimbBound
    have h2 : 1098 * maxDim ≤ 1098 * cfg.maxDim := Nat.mul_le_mul_left 1098 hs.dim_le_cfg
    have h3 := Nat.div_le_div_right (c := 32) h2
    omega
  have hL_mono : L ≤ hlLimbsAt maxDim (min (pos + activeBeta) maxDim) :=
    hlLimbsAt_mono_stop hstop_le_max (Nat.min_le_right _ _)
  have henum_mono := enumCyclesBoundOf_mono_L (cfg := cfg) (nodeUB := ch.nodeUB) hL_mono
  obtain ⟨sState, hbMat, hBound, hRed, hView⟩ := inv.nativeState
  -- Block 1: `pos < k - 1 → IDX_BLOCK_SETUP`
  obtain ⟨s1, bs1, hc1, hbs1, hpc1, hm01, h1_29, h1_30⟩ :=
    blk01_posLoop_at hk2 hk256 (by omega) s0 inv.pc inv.reg29 inv.reg30 inv.slotPos acc
  rw [ite_eq_left (by omega : pos < k - 1)] at hpc1
  -- Block 2: `IDX_BLOCK_SETUP → IDX_COMPUTE_WEIGHTS`
  obtain ⟨s2, bs2, hc2, hbs2, hpc2, hReal2, hWords2, h2_stop, h2_s, h2_f0, hsl12, h2_ch, h2_29, h2_30⟩ :=
    blk02_blockSetup_at hs.cfg_valid hβ2 (by omega) (by omega) hk256 hpos s1 hpc1 h1_29 h1_30
      ((congrFun hm01 _).trans inv.slotTour) ((congrFun hm01 _).trans inv.slotPos)
      (CellHeap64.realizes_of_memory inv.baseReal hm01)
      (fun w hw => (congrFun hm01 _).trans (inv.wordVal w hw)) acc
  rw [← hact_eq] at h2_stop h2_s
  -- Blocks 3..15: `bkz_enum_at` with tight `L = hlLimbsAt maxDim stop`
  have hdetL : ∀ j : Fin (k + 1), j.val ≤ stop → ((sState.d.get j : Int)).natAbs < 2 ^ (32 * L) :=
    fun j hj => det_natAbs_lt_hlLimbs (by omega) hkp hp hstop_le basis hinput sState hBound
      (by rw [hbMat]; exact hRed) (by rw [hbMat]; exact inv.fullDet) j hj
  have hctx : EnumCtx cfg L (some (bkzExtRegs cfg p k S a b)) (bkzHeap p k a b) k pos stop sState :=
    ⟨hs.cfg_valid, hL_pos, hL_le_det, hk_cfg, by dsimp [stop]; omega, hstop_le, hs_leβ, hBound, hdetL,
      by rw [hbMat]; exact hRed, acc⟩
  have h2_pos : s2.getMem (slotAddress (bkzHeap p k a b) SLOT_POS) = BitVec.ofNat 64 pos :=
    (hsl12 SLOT_POS (by unfold SLOT_POS; omega)).trans ((congrFun hm01 _).trans inv.slotPos)
  obtain ⟨found, zBest, s3, st3, cy3, baseCells3, words3, hc3, hst3, hcy3, hpc3, hReal3, hWords3,
      hNonWide3, hPer3, hsl23, h3_29, h3_30, hBestZ3, hzNe, hz42, hOpt3, hLt3, hEqU0⟩ :=
    bkz_enum_at hctx ch hsLim hβ48 hView inv.constOne s2 hpc2 h2_29 h2_pos h2_stop h2_s h2_f0 hReal2 hWords2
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
  have h3_p0 : words3 ⟨.persist, PERSIST_ACTIVE⟩ = 1#64 :=
    (hPer3 PERSIST_ACTIVE (by unfold PERSIST_ACTIVE; omega)).trans inv.persistActive
  have hofValid : (Hex.Internal.LLLState.ofBasis bMat).Valid := HexLLLTheory.LLLState.ofBasis_valid bMat
  have hnorm_of : ∀ w : Fin (stop - pos) → Int,
      blockClearedNorm (Hex.Internal.LLLState.ofBasis bMat) pos stop hstop_le w =
        blockClearedNorm sState pos stop hstop_le w := fun w =>
    blockClearedNorm_eq_of_valid (Hex.Internal.LLLState.ofBasis bMat) sState hofValid hBound.valid hbMat.symm pos stop hstop_le w
  cases found with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc3
    obtain ⟨s4, hc4, hpc4, hReal4, hWords4, h4_pos, h4_sl, h4_29, h4_30⟩ :=
      blk20_noImprove_at (by omega : pos < 2 ^ 60) s3 hpc3 h3_29 h3_pos hReal3 hWords3 acc
    have hView3 : Controller64.NativeView (CellPlan64.project baseCells3) sState :=
      ⟨fun i j => (hNonWide3 (CellStaging64.basis i.val j.val) (by simp [CellStaging64.basis])).trans (hView.basis i j),
       fun i j hlt => (hNonWide3 (CellStaging64.nu i.val j.val) (by simp [CellStaging64.nu])).trans (hView.coefficient i j hlt),
       fun i => (hNonWide3 ⟨.determinant, i.val⟩ (by simp)).trans (hView.determinant i)⟩
    have hstep : BkzStepRel (by omega : 1 ≤ k) hact2 pos hpos (99 / 100) (by norm_num) (by norm_num) bMat bMat false := by
      refine BkzStepRel.no_improve bMat fun w hw => ?_
      rw [hnorm_of, hnorm_of, ← hEqU0 rfl]
      exact hOpt3 w hw
    refine ⟨bMat, false, s4, bs1 + bs2 + st3 + 4, bs1 + bs2 + cy3 + 4, baseCells3, words3,
      ((hc1.trans hc2).trans hc3).trans hc4,
      by unfold posStepCapL; omega, by unfold posStepCapL; omega, hstep, ?_⟩
    rw [Bool.or_false]
    exact ⟨hpc4, h4_29.trans h3_29, h4_30.trans (h3_30.trans h2_30),
      (h4_sl 1 (by decide) (by unfold SLOT_POS; decide)).trans h3_dest,
      (h4_sl 2 (by decide) (by unfold SLOT_POS; decide)).trans h3_dim,
      (h4_sl SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_POS; decide)).trans h3_tour,
      h4_pos,
      (h4_sl SLOT_CHANGED (by unfold SLOT_CHANGED; omega) (by unfold SLOT_CHANGED SLOT_POS; decide)).trans h3_ch,
      hReal4, hWords4, h3_p0, h3_const, h3_c1, ⟨sState, hbMat, hBound, hRed, hView3⟩, inv.sameLattice, inv.fullDet⟩
  | true =>
    simp only [↓reduceIte] at hpc3
    have hlt_u0 := hLt3 rfl
    have ⟨⟨B0, hB0, hFit80⟩, hInsBound⟩ := postInsert_bound_of_norm_le_unit0 basis hinput sState
      hBound.valid hBound.independent (by rw [hbMat]; exact inv.sameLattice) (hbMat ▸ hRed)
      pos stop hpos_lt hstop_le hs_leβ zBest hzNe hlt_u0.le hpost
    have hSumBound : InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs zBest) (stop - pos) < 2 ^ 60 := by
      have hzNat : ∀ u : Fin (stop - pos), InsertExecution.zAbs zBest u ≤ 2 ^ 42 := fun u => by
        unfold InsertExecution.zAbs; have h := hz42 u; rw [Int.abs_eq_natAbs] at h; exact_mod_cast h.le
      have h1 := sweepSum_le_mul (InsertExecution.zAbs zBest) hzNat (stop - pos) le_rfl
      have h2 : stop - pos ≤ 48 := le_trans hs_leβ hβ48
      have h3 : (stop - pos) * 2 ^ 42 ≤ 48 * 2 ^ 42 := Nat.mul_le_mul_right _ h2
      omega
    have hFit128 : max 1 (InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs zBest) (stop - pos)) * B0 < 2 ^ (32 * 19) :=
      lt_trans hFit80 (by decide)
    have ⟨hFuelCap, hFuelTerm⟩ := pairFuel_cap_and_term (k := k) zBest hSumBound
    have hBas3 : ∀ i j : Fin k, baseCells3 (CellStaging64.basis i.val j.val) = (sState.b.row i)[j] := fun i j =>
      (hNonWide3 (CellStaging64.basis i.val j.val) (by simp [CellStaging64.basis])).trans (hView.basis i j)
    have hstop_eq : pos + (stop - pos) = stop := by omega
    obtain ⟨s4, st4, cy4, baseCells4, words4, hc4, hst4, hcy4, hpc4, hReal4, hWords4, hBas4, hConst4_eq,
        h4_p0, h4_p1, h4_p2, h4_p3, h4_sl02, h4_29, h4_30⟩ :=
      InsertExecution.bkz_insert_and_reenter_at (pairCap := 122) hs.cfg_valid (by omega) hk256 (by omega) hs_leβ
        (by omega) sState.b zBest pairFuel hB0 hFit128 hSumBound hFuelCap hFuelTerm hBas3 hBestZ3
        (bkzBlockSlices cfg) s3 hpc3 h3_29 (h3_30.trans h2_30) h3_dim h3_tour h3_pos h3_s hReal3 hWords3 acc
    let bIns := euclideanInsert bMat pos stop zBest
    have hbOut_eq : InsertExecution.euclidInsert pairFuel sState.b pos (pos + (stop - pos))
        (fun u => zBest ⟨u.val, by omega⟩) = bIns := by
      rw [euclidInsert_eq_euclideanInsert, hbMat]
      dsimp only [bIns]
      have hgen : ∀ (stop' : Nat) (heq : stop' = stop) (z' : Fin (stop' - pos) → Int)
          (hz' : ∀ u : Fin (stop' - pos), z' u = zBest ⟨u.val, by omega⟩),
          euclideanInsert bMat pos stop' z' = euclideanInsert bMat pos stop zBest := by
        intro stop' heq z' hz'; subst heq
        have : z' = zBest := funext fun u => hz' u
        subst this; rfl
      exact hgen (pos + (stop - pos)) hstop_eq _ (fun _ => rfl)
    have hStored4 : Initializer64.StoresBasis (CellPlan64.project baseCells4) bIns := fun i j => by
      change baseCells4 (CellStaging64.basis i.val j.val) = (bIns.row i)[j]
      rw [hBas4 i j, hbOut_eq]
    have hConst4 : CellLovasz64.Constants baseCells4 :=
      ⟨(hConst4_eq CellLovasz64.constantThree rfl).trans h3_const.1,
       (hConst4_eq CellLovasz64.constantFifty rfl).trans h3_const.2⟩
    have hC1_4 : baseCells4 constantOne = 1 := (hConst4_eq constantOne rfl).trans h3_c1
    have hInsInd : bIns.independent := euclideanInsert_independent bMat pos stop zBest (hbMat ▸ hBound.independent)
    have hInsBound' : TargetBounds.EntryBound bIns := by dsimp only [bIns]; rw [← hbMat]; exact hInsBound
    obtain ⟨s5, st5, cy5, baseCells5, sState5, hc5, hst5, hcy5, hpc5, hReal5, hWords5,
        h5_29, h5_30, h5_dest, h5_dim, hConst5, hC1_5, h5_b, h5_bound, h5_red, h5_view⟩ :=
      bkz_reenter_lll_at hs (by omega) hkp hp bIns hInsBound' hInsInd hStored4 hConst4 hC1_4
        s4 hpc4 h4_29 h4_30 ((h4_sl02 1 (by simp)).trans h3_dest) ((h4_sl02 2 (by simp)).trans h3_dim) hReal4 hWords4
    obtain ⟨s6, bs6, hc6, hbs6, hpc6, hReal6, hWords6, h6_tour, h6_pos, h6_ch, hsl56, h6_29, h6_30⟩ :=
      blk00_entry_resume_at hs.cfg_valid hβ2 (by omega) htour_lt hk2 hk256 true
        h4_p0 h4_p1 h4_p2 h4_p3 s5 hpc5 h5_29 h5_30 hReal5 hWords5 acc
    have hstep : BkzStepRel (by omega : 1 ≤ k) hact2 pos hpos (99 / 100) (by norm_num) (by norm_num) bMat sState5.b true := by
      rw [h5_b]
      refine BkzStepRel.improve bMat zBest hzNe ?_ ?_
      · rw [hnorm_of, hnorm_of]; exact hlt_u0
      · intro w hw; rw [hnorm_of, hnorm_of]; exact hOpt3 w hw
    have hins_st : st4 ≤ insertCyclesCap cfg := by
      have h1 : (stop - pos) * (k * 359 + 62) ≤ cfg.beta * (cfg.maxDim * 363 + 62) :=
        Nat.mul_le_mul hs_leβ (by have := Nat.mul_le_mul hk_cfg (by decide : 359 ≤ 363); omega)
      have h2 : (stop - pos - 1) * (122 * (k * 3865 + 140) + 40) ≤ cfg.beta * (122 * (cfg.maxDim * 3875 + 150) + 40) :=
        Nat.mul_le_mul (by omega) (by have := Nat.mul_le_mul hk_cfg (by decide : 3865 ≤ 3875); omega)
      unfold insertCyclesCap; omega
    have hins_cy : cy4 ≤ insertCyclesCap cfg := by
      have h1 : (stop - pos) * (k * 363 + 62) ≤ cfg.beta * (cfg.maxDim * 363 + 62) :=
        Nat.mul_le_mul hs_leβ (by have := Nat.mul_le_mul_right 363 hk_cfg; omega)
      have h2 : (stop - pos - 1) * (122 * (k * 3875 + 150) + 40) ≤ cfg.beta * (122 * (cfg.maxDim * 3875 + 150) + 40) :=
        Nat.mul_le_mul (by omega) (by have := Nat.mul_le_mul_right 3875 hk_cfg; omega)
      unfold insertCyclesCap; omega
    have hfullNext : Hex.GramSchmidt.Int.gramDet sState5.b k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl :=
      (bkzStepRel_fullDet hstep (hbMat ▸ hBound.independent)).trans inv.fullDet
    refine ⟨sState5.b, true, s6, bs1 + bs2 + st3 + st4 + st5 + bs6, bs1 + bs2 + cy3 + cy4 + cy5 + bs6,
      baseCells5, words4,
      ((((hc1.trans hc2).trans hc3).trans hc4).trans hc5).trans hc6,
      by unfold posStepCapL CellRiscv64.coreBudget; omega,
      by unfold posStepCapL CellRiscv64.coreBudget; omega, hstep, ?_⟩
    rw [Bool.or_true]
    exact ⟨hpc6, h6_29, h6_30,
      (hsl56 1 (by decide)).trans h5_dest, (hsl56 2 (by decide)).trans h5_dim,
      h6_tour, h6_pos, h6_ch, hReal6, hWords6, h4_p0, hConst5, hC1_5,
      ⟨sState5, rfl, h5_bound, h5_red, h5_view⟩,
      fun v => (bkzStepRel_memLattice_iff hstep v).trans (inv.sameLattice v), hfullNext⟩

/-- Unified tour-prefix induction over positions `pos = 0 .. m` (`m ≤ k - 1`) for either Stage 1
(`activeBeta = cfg.beta - 1`, `chFull = chTail = ch1`) or Stage 2 (`activeBeta = cfg.beta`,
`chFull = ch2`, `chTail = ch1`), summing exact position-dependent Hadamard–Lovász + tail-split bounds. -/
private theorem bkz_tourPrefix_stage_at {maxDim S a b p k tour activeBeta bFull bTail : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b)
    (chFull : Chernoff.ChernoffSpec bFull) (chTail : Chernoff.ChernoffSpec bTail)
    (hbFull : activeBeta ≤ bFull) (hbTail : activeBeta - 1 ≤ bTail)
    (hβ2 : 2 ≤ cfg.beta) (hβ48 : cfg.beta ≤ 48)
    (htours1_lt : cfg.tours1 < cfg.tours) (htours_lt : cfg.tours < 2048) (htour_lt : tour < cfg.tours)
    (hact_eq : activeBeta = if tour < cfg.tours1 then cfg.beta - 1 else cfg.beta)
    (hact2 : 2 ≤ activeBeta) (hact_le : activeBeta ≤ cfg.beta)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (hpost : postInsertBoundCheck99 p k cfg.beta (2 ^ 544) = true)
    (b0 : Hex.Matrix Int k k) (s0 : State) (baseCells0 : Cell → Int) (words0 : BkzWord → Word)
    (inv0 : CoroutineInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis tour 0 false b0 s0 baseCells0 words0)
    (m : Nat) (hm : m ≤ k - 1) :
    ∃ (bM : Hex.Matrix Int k k) (chM : Bool) (t : State) (steps cycles : Nat)
      (baseCellsM : Cell → Int) (wordsM : BkzWord → Word),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
      steps ≤ ∑ pos ∈ Finset.range m, posStepCapAt cfg maxDim activeBeta chFull.nodeUB chTail.nodeUB pos ∧
      cycles ≤ ∑ pos ∈ Finset.range m, posStepCapAt cfg maxDim activeBeta chFull.nodeUB chTail.nodeUB pos ∧
      BkzTourPrefixRel (by omega : 1 ≤ k) hact2 (99 / 100) (by norm_num) (by norm_num) m hm b0 bM chM ∧
      CoroutineInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis tour m chM bM t baseCellsM wordsM := by
  induction m with
  | zero =>
    exact ⟨b0, false, s0, 0, 0, baseCells0, words0, Cps.refl (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0, by simp, by simp, BkzTourPrefixRel.zero b0, inv0⟩
  | succ m' ih =>
    obtain ⟨bMid, chMid, sMid, stM, cyM, cMid, wMid, hcM, hstM, hcyM, hpreM, invMid⟩ := ih (by omega)
    rw [Finset.sum_range_succ]
    by_cases hfullPos : m' + activeBeta ≤ maxDim
    · have hsLim : min (m' + activeBeta) k - m' ≤ bFull := by omega
      obtain ⟨bNext, imp, sNext, stS, cyS, cNext, wNext, hcS, hstS, hcyS, hstep, invNext⟩ :=
        bkz_posStep_at hs chFull hβ2 hβ48 htours1_lt htours_lt htour_lt hact_eq hact2 hact_le
          hk2 hkp hp (by omega) hsLim basis hinput hpost chMid bMid sMid cMid wMid invMid
      have hcapEq : posStepCapAt cfg maxDim activeBeta chFull.nodeUB chTail.nodeUB m' =
          posStepCapL cfg (hlLimbsAt maxDim (min (m' + activeBeta) maxDim)) chFull.nodeUB := by
        unfold posStepCapAt; rw [ite_eq_left hfullPos]
      rw [hcapEq]
      exact ⟨bNext, chMid || imp, sNext, stM + stS, cyM + cyS, cNext, wNext,
        hcM.trans hcS, by omega, by omega, BkzTourPrefixRel.succ (hm := by omega) hpreM hstep, invNext⟩
    · have hsLim : min (m' + activeBeta) k - m' ≤ bTail := by omega
      obtain ⟨bNext, imp, sNext, stS, cyS, cNext, wNext, hcS, hstS, hcyS, hstep, invNext⟩ :=
        bkz_posStep_at hs chTail hβ2 hβ48 htours1_lt htours_lt htour_lt hact_eq hact2 hact_le
          hk2 hkp hp (by omega) hsLim basis hinput hpost chMid bMid sMid cMid wMid invMid
      have hcapEq : posStepCapAt cfg maxDim activeBeta chFull.nodeUB chTail.nodeUB m' =
          posStepCapL cfg (hlLimbsAt maxDim (min (m' + activeBeta) maxDim)) chTail.nodeUB := by
        unfold posStepCapAt; rw [ite_eq_right hfullPos]
      rw [hcapEq]
      exact ⟨bNext, chMid || imp, sNext, stM + stS, cyM + cyS, cNext, wNext,
        hcM.trans hcS, by omega, by omega, BkzTourPrefixRel.succ (hm := by omega) hpreM hstep, invNext⟩

/-- Stage-2 tour induction (`cfg.tours1 ≤ tour < cfg.tours`, active block size `cfg.beta`),
producing `BkzToursFromRel ... bMid bOut (cfg.tours - cfg.tours1)` at `IDX_EXIT`. -/
private theorem bkz_tours_stage2_at {maxDim S a b p k : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b)
    (ch1 : Chernoff.ChernoffSpec (cfg.beta - 1)) (ch2 : Chernoff.ChernoffSpec cfg.beta)
    (hβ2 : 2 ≤ cfg.beta) (hβ48 : cfg.beta ≤ 48)
    (htours1_lt : cfg.tours1 < cfg.tours) (htours_lt : cfg.tours < 2048)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (hpost : postInsertBoundCheck99 p k cfg.beta (2 ^ 544) = true)
    (bMid : Hex.Matrix Int k k) (rem : Nat) :
    ∀ (tour : Nat) (htour_ge : cfg.tours1 ≤ tour) (htour_eq : tour + rem = cfg.tours) (hrem : 1 ≤ rem)
      (bCur : Hex.Matrix Int k k)
      (hfromPrev : BkzToursFromRel (by omega : 1 ≤ k) hβ2 (99 / 100) (by norm_num) (by norm_num) bMid bCur (tour - cfg.tours1))
      (s0 : State) (baseCells0 : Cell → Int) (words0 : BkzWord → Word)
      (inv0 : CoroutineInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis tour 0 false bCur s0 baseCells0 words0),
      ∃ (bOut : Hex.Matrix Int k k) (t : State) (steps cycles : Nat) (baseCells' : Cell → Int),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
        steps ≤ rem * tourCapStage cfg maxDim cfg.beta ch2.nodeUB ch1.nodeUB ∧
        cycles ≤ rem * tourCapStage cfg maxDim cfg.beta ch2.nodeUB ch1.nodeUB ∧
        t.pc = pcAt IDX_EXIT ∧
        CellHeap64.Realizes t (bkzHeap p k a b) baseCells' ∧
        t.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧
        t.getReg .x30 = BitVec.ofNat 64 k ∧
        t.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
        t.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k ∧
        (∀ i : Fin k, baseCells' (CellStaging64.basis 0 i.val) = (bOut.row ⟨0, by omega⟩)[i]) ∧
        BkzToursFromRel (by omega : 1 ≤ k) hβ2 (99 / 100) (by norm_num) (by norm_num) bMid bOut (cfg.tours - cfg.tours1) := by
  have hk256 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have acc := hs.access hkp hp
  let tCap2 := tourCapStage cfg maxDim cfg.beta ch2.nodeUB ch1.nodeUB
  induction rem with
  | zero => intro _ _ _ hrem; omega
  | succ rem' ih =>
    intro tour htour_ge htour_eq _ bCur hfromPrev s0 baseCells0 words0 inv0
    have hact_eq : cfg.beta = if tour < cfg.tours1 then cfg.beta - 1 else cfg.beta := by
      rw [ite_eq_right (by omega)]
    obtain ⟨bEnd, chEnd, s1, st1, cy1, c1, w1, hc1, hst1, hcy1, htourRel, inv1⟩ :=
      bkz_tourPrefix_stage_at hs ch2 ch1 le_rfl le_rfl hβ2 hβ48 htours1_lt htours_lt (by omega)
        hact_eq hβ2 le_rfl hk2 hkp hp basis hinput hpost bCur s0 baseCells0 words0 inv0 (k - 1) le_rfl
    obtain ⟨s2, bs2, hc2, hbs2, hpc2, hm12, h2_29, h2_30⟩ :=
      blk01_posLoop_at hk2 hk256 le_rfl s1 inv1.pc inv1.reg29 inv1.reg30 inv1.slotPos acc
    rw [ite_eq_right (by omega : ¬ (k - 1 < k - 1))] at hpc2
    obtain ⟨s3, bs3, hc3, hbs3, hpc3, hReal3, hWords3, h3_cont, hsl23, h3_29, h3_30⟩ :=
      blk21_tourEnd_at htours1_lt htours_lt (by omega) chEnd s2 hpc2 h2_29
        ((congrFun hm12 _).trans inv1.slotTour) ((congrFun hm12 _).trans inv1.slotChanged)
        (CellHeap64.realizes_of_memory inv1.baseReal hm12)
        (fun w hw => (congrFun hm12 _).trans (inv1.wordVal w hw)) acc
    have hsum_le :
        ∑ pos ∈ Finset.range (k - 1), posStepCapAt cfg maxDim cfg.beta ch2.nodeUB ch1.nodeUB pos ≤
        ∑ pos ∈ Finset.range (maxDim - 1), posStepCapAt cfg maxDim cfg.beta ch2.nodeUB ch1.nodeUB pos :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have htour_st : st1 + bs2 + bs3 ≤ tCap2 := by unfold tCap2 tourCapStage; omega
    have htour_cy : cy1 + bs2 + bs3 ≤ tCap2 := by unfold tCap2 tourCapStage; omega
    have h3_dest : s3.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
      (hsl23 1 (by decide)).trans ((congrFun hm12 _).trans inv1.slotDest)
    have h3_dim : s3.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k :=
      (hsl23 2 (by decide)).trans ((congrFun hm12 _).trans inv1.slotDim)
    have hstepIdx : tour - cfg.tours1 + 1 = tour + 1 - cfg.tours1 := by omega
    have hfromStep : BkzToursFromRel (by omega : 1 ≤ k) hβ2 (99 / 100) (by norm_num) (by norm_num) bMid bEnd (tour + 1 - cfg.tours1) := by
      rw [← hstepIdx]; exact BkzToursFromRel.step hfromPrev htourRel
    have hnot1 : ¬ (tour < cfg.tours1) := by omega
    by_cases hcont : (if chEnd then decide (tour + 1 < cfg.tours) else decide (tour < cfg.tours1)) = true
    · rw [ite_eq_left hcont] at hpc3
      have hch_t : chEnd = true := by
        cases chEnd
        · simp [hnot1] at hcont
        · rfl
      have hlt_more : tour + 1 < cfg.tours := by rw [hch_t] at hcont; simpa using hcont
      obtain ⟨h3_tour, h3_pos, h3_ch⟩ := h3_cont hcont
      simp only [hch_t, ↓reduceIte] at h3_tour
      have inv3 : CoroutineInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis (tour + 1) 0 false bEnd s3 c1 w1 :=
        ⟨hpc3, h3_29.trans h2_29, h3_30.trans h2_30, h3_dest, h3_dim, h3_tour, h3_pos, h3_ch,
         hReal3, hWords3, inv1.persistActive, inv1.consts, inv1.constOne, inv1.nativeState, inv1.sameLattice, inv1.fullDet⟩
      obtain ⟨bOut, sEnd, stR, cyR, cEnd, hcR, hstR, hcyR, hpcE, hRealE, hE29, hE30, hEdest, hEdim, hEbas, hfromE⟩ :=
        ih (tour + 1) (by omega) (by omega) (by omega) bEnd hfromStep s3 c1 w1 inv3
      have hmul : tCap2 + rem' * tCap2 = (rem' + 1) * tCap2 := by ring
      exact ⟨bOut, sEnd, (st1 + bs2 + bs3) + stR, (cy1 + bs2 + bs3) + cyR, cEnd,
        ((hc1.trans hc2).trans hc3).trans hcR, by dsimp only [tCap2] at htour_st hmul; omega, by dsimp only [tCap2] at htour_cy hmul; omega,
        hpcE, hRealE, hE29, hE30, hEdest, hEdim, hEbas, hfromE⟩
    · rw [ite_eq_right hcont] at hpc3
      obtain ⟨sState1, hb1, _, _, hView1⟩ := inv1.nativeState
      have hbas1 : ∀ i : Fin k, c1 (CellStaging64.basis 0 i.val) = (bEnd.row ⟨0, by omega⟩)[i] := fun i => by
        rw [← hb1]; exact hView1.basis ⟨0, by omega⟩ i
      have hfromFinal : BkzToursFromRel (by omega : 1 ≤ k) hβ2 (99 / 100) (by norm_num) (by norm_num) bMid bEnd (cfg.tours - cfg.tours1) := by
        by_cases hlast : tour + 1 = cfg.tours
        · rwa [hlast] at hfromStep
        · have hch_f : chEnd = false := by
            cases chEnd
            · rfl
            · exfalso; apply hcont; simp [show tour + 1 < cfg.tours by omega]
          subst hch_f
          have heq := bkzTourRel_eq_of_false htourRel
          rw [heq] at htourRel ⊢
          exact BkzToursFromRel.earlyExit hfromPrev (by omega) htourRel
      have hle_rem : tCap2 ≤ (rem' + 1) * tCap2 := Nat.le_mul_of_pos_left _ (by omega)
      exact ⟨bEnd, s3, st1 + bs2 + bs3, cy1 + bs2 + bs3, c1,
        (hc1.trans hc2).trans hc3, by dsimp only [tCap2] at htour_st hle_rem; omega, by dsimp only [tCap2] at htour_cy hle_rem; omega,
        hpc3, hReal3, h3_29.trans h2_29, h3_30.trans h2_30, h3_dest, h3_dim, hbas1, hfromFinal⟩

/-- Stage-1 tour induction (`0 ≤ tour < cfg.tours1`, active block size `cfg.beta - 1`), transitioning
cleanly into `bkz_tours_stage2_at` at `tour = cfg.tours1` (either on completing `cfg.tours1` tours
or upon a Stage-1 fixed-point fast-forward), establishing `ProgBkzRunRel`. -/
private theorem bkz_tours_stage1_at {maxDim S a b p k : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b)
    (ch1 : Chernoff.ChernoffSpec (cfg.beta - 1)) (ch2 : Chernoff.ChernoffSpec cfg.beta)
    (hβ3 : 3 ≤ cfg.beta) (hβ48 : cfg.beta ≤ 48)
    (htours1_lt : cfg.tours1 < cfg.tours) (htours_lt : cfg.tours < 2048)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (hpost : postInsertBoundCheck99 p k cfg.beta (2 ^ 544) = true)
    (rem1 : Nat) :
    ∀ (tour : Nat) (htour_eq : tour + rem1 = cfg.tours1) (hrem1 : 1 ≤ rem1)
      (bCur : Hex.Matrix Int k k)
      (hrunPrev : BkzRunRel (by omega : 1 ≤ k) (by omega : 2 ≤ cfg.beta - 1) (99 / 100) (by norm_num) (by norm_num) (bkzFromBasis basis) bCur tour)
      (s0 : State) (baseCells0 : Cell → Int) (words0 : BkzWord → Word)
      (inv0 : CoroutineInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis tour 0 false bCur s0 baseCells0 words0),
      ∃ (bOut : Hex.Matrix Int k k) (t : State) (steps cycles : Nat) (baseCells' : Cell → Int),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
        steps ≤ rem1 * tourCapStage cfg maxDim (cfg.beta - 1) ch1.nodeUB ch1.nodeUB +
                (cfg.tours - cfg.tours1) * tourCapStage cfg maxDim cfg.beta ch2.nodeUB ch1.nodeUB ∧
        cycles ≤ rem1 * tourCapStage cfg maxDim (cfg.beta - 1) ch1.nodeUB ch1.nodeUB +
                 (cfg.tours - cfg.tours1) * tourCapStage cfg maxDim cfg.beta ch2.nodeUB ch1.nodeUB ∧
        t.pc = pcAt IDX_EXIT ∧
        CellHeap64.Realizes t (bkzHeap p k a b) baseCells' ∧
        t.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧
        t.getReg .x30 = BitVec.ofNat 64 k ∧
        t.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
        t.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k ∧
        (∀ i : Fin k, baseCells' (CellStaging64.basis 0 i.val) = (bOut.row ⟨0, by omega⟩)[i]) ∧
        ProgBkzRunRel (by omega : 1 ≤ k) (by omega : 2 ≤ cfg.beta - 1) (by omega : 2 ≤ cfg.beta)
          (99 / 100) (by norm_num) (by norm_num) (bkzFromBasis basis) bOut cfg.tours1 (cfg.tours - cfg.tours1) := by
  have hk256 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have acc := hs.access hkp hp
  have hβ2 : 2 ≤ cfg.beta := by omega
  have hβ1_2 : 2 ≤ cfg.beta - 1 := by omega
  let tCap1 := tourCapStage cfg maxDim (cfg.beta - 1) ch1.nodeUB ch1.nodeUB
  let tCap2 := tourCapStage cfg maxDim cfg.beta ch2.nodeUB ch1.nodeUB
  induction rem1 with
  | zero => intro _ _ hrem1; omega
  | succ rem1' ih =>
    intro tour htour_eq _ bCur hrunPrev s0 baseCells0 words0 inv0
    have hst1_lt : tour < cfg.tours1 := by omega
    have hact_eq : cfg.beta - 1 = if tour < cfg.tours1 then cfg.beta - 1 else cfg.beta := by
      rw [ite_eq_left hst1_lt]
    obtain ⟨bEnd, chEnd, s1, st1, cy1, c1, w1, hc1, hst1, hcy1, htourRel, inv1⟩ :=
      bkz_tourPrefix_stage_at hs ch1 ch1 le_rfl (by omega) hβ2 hβ48 htours1_lt htours_lt (by omega)
        hact_eq hβ1_2 (by omega) hk2 hkp hp basis hinput hpost bCur s0 baseCells0 words0 inv0 (k - 1) le_rfl
    obtain ⟨s2, bs2, hc2, hbs2, hpc2, hm12, h2_29, h2_30⟩ :=
      blk01_posLoop_at hk2 hk256 le_rfl s1 inv1.pc inv1.reg29 inv1.reg30 inv1.slotPos acc
    rw [ite_eq_right (by omega : ¬ (k - 1 < k - 1))] at hpc2
    obtain ⟨s3, bs3, hc3, hbs3, hpc3, hReal3, hWords3, h3_cont, hsl23, h3_29, h3_30⟩ :=
      blk21_tourEnd_at htours1_lt htours_lt (by omega) chEnd s2 hpc2 h2_29
        ((congrFun hm12 _).trans inv1.slotTour) ((congrFun hm12 _).trans inv1.slotChanged)
        (CellHeap64.realizes_of_memory inv1.baseReal hm12)
        (fun w hw => (congrFun hm12 _).trans (inv1.wordVal w hw)) acc
    have hsum_le :
        ∑ pos ∈ Finset.range (k - 1), posStepCapAt cfg maxDim (cfg.beta - 1) ch1.nodeUB ch1.nodeUB pos ≤
        ∑ pos ∈ Finset.range (maxDim - 1), posStepCapAt cfg maxDim (cfg.beta - 1) ch1.nodeUB ch1.nodeUB pos :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have htour_st : st1 + bs2 + bs3 ≤ tCap1 := by unfold tCap1 tourCapStage; omega
    have htour_cy : cy1 + bs2 + bs3 ≤ tCap1 := by unfold tCap1 tourCapStage; omega
    have h3_dest : s3.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
      (hsl23 1 (by decide)).trans ((congrFun hm12 _).trans inv1.slotDest)
    have h3_dim : s3.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k :=
      (hsl23 2 (by decide)).trans ((congrFun hm12 _).trans inv1.slotDim)
    have hcont_t : (if chEnd then decide (tour + 1 < cfg.tours) else decide (tour < cfg.tours1)) = true := by
      cases chEnd <;> simp [show tour + 1 < cfg.tours by omega, hst1_lt]
    rw [ite_eq_left hcont_t] at hpc3
    obtain ⟨h3_tour, h3_pos, h3_ch⟩ := h3_cont hcont_t
    cases chEnd with
    | false =>
      -- Stage-1 early fixed point: `SLOT_TOUR` fast-forwarded to `cfg.tours1`, enter Stage 2!
      simp only [Bool.false_eq_true, ↓reduceIte] at h3_tour
      have heq := bkzTourRel_eq_of_false htourRel
      have hrun1 : BkzRunRel (by omega : 1 ≤ k) hβ1_2 (99 / 100) (by norm_num) (by norm_num) (bkzFromBasis basis) bEnd cfg.tours1 := by
        rw [heq] at htourRel ⊢
        exact BkzRunRel.earlyExit hrunPrev hst1_lt htourRel
      have inv3 : CoroutineInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis cfg.tours1 0 false bEnd s3 c1 w1 :=
        ⟨hpc3, h3_29.trans h2_29, h3_30.trans h2_30, h3_dest, h3_dim, h3_tour, h3_pos, h3_ch,
         hReal3, hWords3, inv1.persistActive, inv1.consts, inv1.constOne, inv1.nativeState, inv1.sameLattice, inv1.fullDet⟩
      obtain ⟨bOut, sEnd, st2, cy2, cEnd, hc2', hst2, hcy2, hpcE, hRealE, hE29, hE30, hEdest, hEdim, hEbas, hfrom2⟩ :=
        bkz_tours_stage2_at hs ch1 ch2 hβ2 hβ48 htours1_lt htours_lt hk2 hkp hp basis hinput hpost
          bEnd (cfg.tours - cfg.tours1) cfg.tours1 le_rfl (by omega) (by omega) bEnd
          (by rw [Nat.sub_self]; exact BkzToursFromRel.zero bEnd) s3 c1 w1 inv3
      have hle1 : tCap1 ≤ (rem1' + 1) * tCap1 := Nat.le_mul_of_pos_left _ (by omega)
      exact ⟨bOut, sEnd, (st1 + bs2 + bs3) + st2, (cy1 + bs2 + bs3) + cy2, cEnd,
        ((hc1.trans hc2).trans hc3).trans hc2', by dsimp only [tCap1] at htour_st hle1; omega, by dsimp only [tCap1] at htour_cy hle1; omega,
        hpcE, hRealE, hE29, hE30, hEdest, hEdim, hEbas, ⟨bEnd, hrun1, hfrom2⟩⟩
    | true =>
      simp only [↓reduceIte] at h3_tour
      have hrunStep : BkzRunRel (by omega : 1 ≤ k) hβ1_2 (99 / 100) (by norm_num) (by norm_num) (bkzFromBasis basis) bEnd (tour + 1) :=
        BkzRunRel.step hrunPrev htourRel
      have inv3 : CoroutineInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis (tour + 1) 0 false bEnd s3 c1 w1 :=
        ⟨hpc3, h3_29.trans h2_29, h3_30.trans h2_30, h3_dest, h3_dim, h3_tour, h3_pos, h3_ch,
         hReal3, hWords3, inv1.persistActive, inv1.consts, inv1.constOne, inv1.nativeState, inv1.sameLattice, inv1.fullDet⟩
      by_cases hrem1_0 : rem1' = 0
      · -- Stage 1 finished (`tour + 1 = cfg.tours1`), enter Stage 2!
        have ht1_eq : tour + 1 = cfg.tours1 := by omega
        subst hrem1_0
        have hrun1 : BkzRunRel (by omega : 1 ≤ k) hβ1_2 (99 / 100) (by norm_num) (by norm_num) (bkzFromBasis basis) bEnd cfg.tours1 := by
          rwa [ht1_eq] at hrunStep
        have inv3' : CoroutineInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis cfg.tours1 0 false bEnd s3 c1 w1 := by
          rwa [ht1_eq] at inv3
        obtain ⟨bOut, sEnd, st2, cy2, cEnd, hc2', hst2, hcy2, hpcE, hRealE, hE29, hE30, hEdest, hEdim, hEbas, hfrom2⟩ :=
          bkz_tours_stage2_at hs ch1 ch2 hβ2 hβ48 htours1_lt htours_lt hk2 hkp hp basis hinput hpost
            bEnd (cfg.tours - cfg.tours1) cfg.tours1 le_rfl (by omega) (by omega) bEnd
            (by rw [Nat.sub_self]; exact BkzToursFromRel.zero bEnd) s3 c1 w1 inv3'
        exact ⟨bOut, sEnd, (st1 + bs2 + bs3) + st2, (cy1 + bs2 + bs3) + cy2, cEnd,
          ((hc1.trans hc2).trans hc3).trans hc2', by simp [tCap1, tCap2]; omega, by simp [tCap1, tCap2]; omega,
          hpcE, hRealE, hE29, hE30, hEdest, hEdim, hEbas, ⟨bEnd, hrun1, hfrom2⟩⟩
      · -- Continue Stage 1 with `rem1' ≥ 1`
        obtain ⟨bOut, sEnd, stR, cyR, cEnd, hcR, hstR, hcyR, hpcE, hRealE, hE29, hE30, hEdest, hEdim, hEbas, hprogE⟩ :=
          ih (tour + 1) (by omega) (by omega) bEnd hrunStep s3 c1 w1 inv3
        have hmul : tCap1 + rem1' * tCap1 = (rem1' + 1) * tCap1 := by ring
        exact ⟨bOut, sEnd, (st1 + bs2 + bs3) + stR, (cy1 + bs2 + bs3) + cyR, cEnd,
          ((hc1.trans hc2).trans hc3).trans hcR, by dsimp only [tCap1] at htour_st hmul; omega, by dsimp only [tCap1] at htour_cy hmul; omega,
          hpcE, hRealE, hE29, hE30, hEdest, hEdim, hEbas, hprogE⟩

/-- **Master Progressive Execution Theorem**: executes two-stage progressive primal BKZ
(`cfg.tours1` tours at `cfg.beta - 1` followed by `cfg.tours - cfg.tours1` tours at `cfg.beta`,
including `cfg.tours1 = 0` single-stage) on `bkzImage cfg` within `bkzProgTotalCyclesCap` cycles,
discharging `HermiteShortVector` via `hQual` on `ProgBkzRunRel`. -/
theorem bkz_execute_at_prog {maxDim S gammaNum gammaDen : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S gammaNum gammaDen)
    (ch1 : Chernoff.ChernoffSpec (cfg.beta - 1)) (ch2 : Chernoff.ChernoffSpec cfg.beta)
    (hβ3 : 3 ≤ cfg.beta) (hβ48 : cfg.beta ≤ 48)
    (htours1_lt : cfg.tours1 < cfg.tours) (htours_lt : cfg.tours < 2048)
    (hgammaDen : 0 < gammaDen)
    (hQual : ∀ {k : Nat} (hk0 : 1 ≤ k) (hkn : k ≤ maxDim) (basis : Basis k),
      basis.det ≠ 0 → ∀ (bOut : Hex.Matrix Int k k),
      ProgBkzRunRel hk0 (by omega : 2 ≤ cfg.beta - 1) (by omega : 2 ≤ cfg.beta)
        (99 / 100) (by norm_num) (by norm_num) (bkzFromBasis basis) bOut cfg.tours1 (cfg.tours - cfg.tours1) →
      HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk0⟩)[i]))
    (hpost : ∀ j, 1 ≤ j → j ≤ maxDim → postInsertBoundCheck99 maxDim j cfg.beta (2 ^ 544) = true)
    (budget : Nat) (hbudget : bkzProgTotalCyclesCap cfg maxDim ch1.nodeUB ch2.nodeUB ≤ budget)
    {k : Nat} (p : Nat) (basis : Basis k)
    (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ maxDim) (hinput : RiscvDimensionInput p basis) :
    let result := execute (bkzImage cfg) budget
      (riscvDimensionInitial p (bkzImage cfg) basis S gammaNum gammaDen)
      (some (bkzExtRegs cfg p k S gammaNum gammaDen))
    result.exit = .success ∧
    HermiteShortVector gammaNum gammaDen basis (riscvDimensionOutput p k gammaNum gammaDen result.state) ∧
    result.cycles ≤ budget := by
  have hp256 : p ≤ 1024 := hp.trans hs.maxDim_le
  have hk256 : k ≤ 1024 := hkp.trans hp256
  have hsub := hs.tightRegions_sub hkp hp
  have hf := hs.layout_facts hkp hp
  have acc := hs.access hkp hp
  have hβ2 : 2 ≤ cfg.beta := by omega
  have hβ1_2 : 2 ≤ cfg.beta - 1 := by omega
  let sInit := riscvDimensionInitial p (bkzImage cfg) basis S gammaNum gammaDen
  -- Phase 1: Startup (`pcAt 0 → pcAt 337`)
  have hInData := hs.input_data basis hk0 hkp hp
  have hStart := CellStartup64.input_at hInData
  have hStartNotTrap : ¬ OutputTrap (CellStartup64.inputState k (inputLimbs p) sInit) := by
    intro ht
    have hpc := hStart.pc
    rcases ht with ⟨i, hi1, hi2, hpi⟩ | ⟨i, hi1, hi2, hpi, _⟩
    · rw [hpc] at hpi
      have := congrArg BitVec.toNat hpi
      unfold pcAt at this; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
    · rw [hpc] at hpi
      have := congrArg BitVec.toNat hpi
      unfold pcAt at this; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
  obtain ⟨hcStart, hFrameStart⟩ := transport_core (bkzImage_patched cfg) hsub hStart.execution hStartNotTrap
  have hStartWords : ∀ w : BkzWord, w.placed cfg →
      (CellStartup64.inputState k (inputLimbs p) sInit).getMem (w.address cfg (bkzHeap p k gammaNum gammaDen)) = 0#64 := by
    intro w hw
    have hout := bkzWord_outside_tightRegions cfg (p := p) (k := k) (a := gammaNum) (b := gammaDen) w hw hf.2.2.2.1
    exact (hFrameStart _ hout).trans (bkz_initial_words_zero hs basis hkp hp w hw)
  have hStartConst : CellLovasz64.Constants (CellStartup64.loadedValues sInit DIMENSION_INPUT_BASE k (inputLimbs p)) :=
    ⟨CellStartup64.loaded_constants sInit DIMENSION_INPUT_BASE k (inputLimbs p) ⟨3, by decide⟩,
     CellStartup64.loaded_constants sInit DIMENSION_INPUT_BASE k (inputLimbs p) ⟨2, by decide⟩⟩
  have hStartC1 : CellStartup64.loadedValues sInit DIMENSION_INPUT_BASE k (inputLimbs p) constantOne = 1 :=
    CellStartup64.loaded_constants sInit DIMENSION_INPUT_BASE k (inputLimbs p) ⟨1, by decide⟩
  have hStartBnd := CellRiscv64.startup_bounds k (inputLimbs p) (CellAbi64.widths p hp256).2.1 hk256
  -- Phase 2: Initial `Initializer64` + `CellOuter64.native_run_at` + `patch_2989`
  have hInitBound : TargetBounds.EntryBound (bkzFromBasis basis) := TargetBounds.fromBasis_entries hp256 basis hinput
  have hInitInd : (bkzFromBasis basis).independent := bkzFromBasis_independent basis hinput.1
  obtain ⟨s2, st2, cy2, c2, sState2, hc2, hst2, hcy2, hpc2, hReal2, hWords2,
      h2_29, h2_30, h2_dest, h2_dim, hConst2, hC1_2, h2_b, h2_bound, h2_red, h2_view⟩ :=
    bkz_reenter_lll_at hs hk0 hkp hp (bkzFromBasis basis) hInitBound hInitInd
      (bkz_loaded_stores hs basis hkp hp hinput) hStartConst hStartC1
      (CellStartup64.inputState k (inputLimbs p) sInit) hStart.pc hStart.global hStart.dimension
      hStart.destination hStart.size hStart.realizes hStartWords
  -- Phase 3: `blk00_entry_first_at`
  obtain ⟨s3, bs3, w3, hc3, hbs3, hpc3, hReal3, hWords3, h3_p0, h3_tour, h3_pos, h3_ch, hsl23, h3_29, h3_30⟩ :=
    blk00_entry_first_at hs.cfg_valid hβ2 (by omega) (by omega) hk0 hk256 rfl s2 hpc2 h2_29 h2_30 hReal2 hWords2 acc
  have h3_dest : s3.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
    (hsl23 1 (by decide)).trans h2_dest
  have h3_dim : s3.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) 2) = BitVec.ofNat 64 k :=
    (hsl23 2 (by decide)).trans h2_dim
  have hrun0 : BkzRunRel hk0 hβ1_2 (99 / 100) (by norm_num) (by norm_num) (bkzFromBasis basis) sState2.b 0 := by
    rw [h2_b]; exact BkzRunRel.zero _
  have hfull0 : Hex.GramSchmidt.Int.gramDet sState2.b k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl :=
    bkzRunRel_fullDet hrun0 hInitInd
  -- Phase 4: Reach `IDX_EXIT` with `ProgBkzRunRel`
  have hReachExit :
      ∃ (bOut : Hex.Matrix Int k k) (sEx : State) (stEx cyEx : Nat) (cEx : Cell → Int),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S gammaNum gammaDen)) sInit sEx stEx cyEx ∧
        stEx ≤ CellRiscv64.coreBudget + 38 +
          cfg.tours1 * tourCapStage cfg maxDim (cfg.beta - 1) ch1.nodeUB ch1.nodeUB +
          (cfg.tours - cfg.tours1) * tourCapStage cfg maxDim cfg.beta ch2.nodeUB ch1.nodeUB ∧
        cyEx ≤ CellRiscv64.coreBudget + 38 +
          cfg.tours1 * tourCapStage cfg maxDim (cfg.beta - 1) ch1.nodeUB ch1.nodeUB +
          (cfg.tours - cfg.tours1) * tourCapStage cfg maxDim cfg.beta ch2.nodeUB ch1.nodeUB ∧
        sEx.pc = pcAt IDX_EXIT ∧
        CellHeap64.Realizes sEx (bkzHeap p k gammaNum gammaDen) cEx ∧
        sEx.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k gammaNum gammaDen) ∧
        sEx.getReg .x30 = BitVec.ofNat 64 k ∧
        sEx.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
        sEx.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) 2) = BitVec.ofNat 64 k ∧
        (∀ i : Fin k, cEx (CellStaging64.basis 0 i.val) = (bOut.row ⟨0, hk0⟩)[i]) ∧
        ProgBkzRunRel hk0 hβ1_2 hβ2 (99 / 100) (by norm_num) (by norm_num)
          (bkzFromBasis basis) bOut cfg.tours1 (cfg.tours - cfg.tours1) := by
    by_cases hk1 : k = 1
    · rw [ite_eq_left hk1] at hpc3
      have hfix : ∀ {β : Nat} (hβ : 2 ≤ β),
          BkzTourRel hk0 hβ (99 / 100) (by norm_num) (by norm_num) sState2.b sState2.b false := by
        intro β hβ
        unfold BkzTourRel
        have hsub0 : k - 1 = 0 := by omega
        have hgen : ∀ (m : Nat) (hm : m ≤ k - 1), m = 0 →
            BkzTourPrefixRel hk0 hβ (99 / 100) (by norm_num) (by norm_num) m hm sState2.b sState2.b false := by
          intro m hm h0; subst h0; exact BkzTourPrefixRel.zero sState2.b
        exact hgen (k - 1) le_rfl hsub0
      have hrun1 : BkzRunRel hk0 hβ1_2 (99 / 100) (by norm_num) (by norm_num) (bkzFromBasis basis) sState2.b cfg.tours1 := by
        by_cases ht1_0 : cfg.tours1 = 0
        · rw [ht1_0]; exact hrun0
        · exact BkzRunRel.earlyExit hrun0 (by omega) (hfix hβ1_2)
      have hrun2 : BkzToursFromRel hk0 hβ2 (99 / 100) (by norm_num) (by norm_num) sState2.b sState2.b (cfg.tours - cfg.tours1) :=
        BkzToursFromRel.earlyExit (BkzToursFromRel.zero sState2.b) (by omega) (hfix hβ2)
      refine ⟨sState2.b, s3, _, _, c2, (hcStart.trans hc2).trans hc3,
        by unfold CellRiscv64.coreBudget; omega, by unfold CellRiscv64.coreBudget; omega,
        hpc3, hReal3, h3_29, h3_30, h3_dest, h3_dim,
        fun i => h2_view.basis ⟨0, hk0⟩ i, ⟨sState2.b, hrun1, hrun2⟩⟩
    · have hk2 : 2 ≤ k := by omega
      rw [ite_eq_right hk1] at hpc3
      have hlat0 : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice sState2.b v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v := by
        rw [h2_b]; exact Hex.lllNative_memLattice_iff _ (99 / 100) (by norm_num) (by norm_num) hk0
      have inv3 : CoroutineInv (maxDim := maxDim) (S := S) (a := gammaNum) (b := gammaDen) (p := p)
          cfg basis 0 0 false sState2.b s3 c2 w3 :=
        ⟨hpc3, h3_29, h3_30, h3_dest, h3_dim, h3_tour, h3_pos, h3_ch,
         hReal3, hWords3, h3_p0, hConst2, hC1_2, ⟨sState2, rfl, h2_bound, h2_red, h2_view⟩, hlat0, hfull0⟩
      have hpost_p := postInsertBoundCheck99_mono_p hp (hpost k hk0 (hkp.trans hp))
      by_cases ht1_0 : cfg.tours1 = 0
      · -- Pure Stage-2 (`cfg.tours1 = 0`)
        obtain ⟨bOut, sEx, stT, cyT, cEx, hcT, hstT, hcyT, hpcE, hRealE, hE29, hE30, hEdest, hEdim, hEbas, hfrom2⟩ :=
          bkz_tours_stage2_at hs ch1 ch2 hβ2 hβ48 htours1_lt htours_lt hk2 hkp hp basis hinput hpost_p
            sState2.b cfg.tours 0 (by omega) (Nat.zero_add _) (by omega) sState2.b
            (by rw [ht1_0]; exact BkzToursFromRel.zero sState2.b) s3 c2 w3 inv3
        have hrun1 : BkzRunRel hk0 hβ1_2 (99 / 100) (by norm_num) (by norm_num) (bkzFromBasis basis) sState2.b cfg.tours1 := by
          rw [ht1_0]; exact hrun0
        refine ⟨bOut, sEx, _, _, cEx, ((hcStart.trans hc2).trans hc3).trans hcT,
          by rw [ht1_0, Nat.sub_zero, Nat.zero_mul, Nat.add_zero]; unfold CellRiscv64.coreBudget; omega,
          by rw [ht1_0, Nat.sub_zero, Nat.zero_mul, Nat.add_zero]; unfold CellRiscv64.coreBudget; omega,
          hpcE, hRealE, hE29, hE30, hEdest, hEdim, hEbas, ⟨sState2.b, hrun1, hfrom2⟩⟩
      · -- Two-Stage Progressive (`cfg.tours1 ≥ 1`)
        obtain ⟨bOut, sEx, stT, cyT, cEx, hcT, hstT, hcyT, hpcE, hRealE, hE29, hE30, hEdest, hEdim, hEbas, hprog⟩ :=
          bkz_tours_stage1_at hs ch1 ch2 hβ3 hβ48 htours1_lt htours_lt hk2 hkp hp basis hinput hpost_p
            cfg.tours1 0 (Nat.zero_add _) (by omega) sState2.b hrun0 s3 c2 w3 inv3
        refine ⟨bOut, sEx, _, _, cEx, ((hcStart.trans hc2).trans hc3).trans hcT,
          by unfold CellRiscv64.coreBudget; omega, by unfold CellRiscv64.coreBudget; omega,
          hpcE, hRealE, hE29, hE30, hEdest, hEdim, hEbas, hprog⟩
  obtain ⟨bOut, sEx, stEx, cyEx, cEx, hcEx, hstEx, hcyEx, hpcEx, hRealEx, hEx29, hEx30, hExDest, hExDim, hExBas, hprogOut⟩ := hReachExit
  -- Phase 5: `blk22_exit_at` + transported `CellOuter64.output_success_at`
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
  have hQuality : HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk0⟩)[i]) :=
    hQual hk0 (hkp.trans hp) basis hinput.1 bOut hprogOut
  have hOutEq : riscvDimensionOutput p k gammaNum gammaDen sLast = fun i => (bOut.row ⟨0, hk0⟩)[i] := by
    funext i
    have hrt := hermite_output_roundTrip hk0 hkp (by omega : p ≤ 1024) hgammaDen hinput hQuality.2.2 i
    refine Eq.trans ?_ hrt
    apply CellIo64.decode_congr
    intro j hj
    rw [← hExBas i]
    exact hWritten i ⟨j, hj⟩
  have htot_st : stEx + 2 + (stOut - 1) ≤ budget := by unfold bkzProgTotalCyclesCap at hbudget; omega
  have htot_cy : cyEx + 2 + (cyOut - 1) ≤ budget := by unfold bkzProgTotalCyclesCap at hbudget; omega
  let extra := budget - (stEx + 2 + (stOut - 1))
  have hfuel : budget = (stEx + 2) + ((stOut - 1) + extra) := by omega
  have hexec : execute (bkzImage cfg) budget sInit (some (bkzExtRegs cfg p k S gammaNum gammaDen)) =
      { exit := .success, state := sLast, cycles := (cyEx + 2) + (cyOut - 1) } := by
    rw [hfuel, hcEx.trans hc22, hRunExt extra]
    rfl
  dsimp only
  rw [hexec]
  refine ⟨rfl, ?_, by omega⟩
  rw [hOutEq]
  exact hQuality

/-- **Progressive `RiscvPrefixCertificate` Constructor** (Wave-7: Progressive Gauss–Seidel +
Hadamard–Lovász + tail-split Jacobi-Theta Poisson). -/
theorem bkz_prefix_certificate_prog {maxDim cycleBound spaceBound gammaNum gammaDen : Nat} {cfg : BkzConfig}
    (hdim : SupportedDimension maxDim)
    (hcyc : 0 < cycleBound ∧ cycleBound ≤ MAX_CYCLES)
    (hmult : 0 < gammaNum ∧ 0 < gammaDen)
    (hs : BkzSpaceOk maxDim cfg spaceBound gammaNum gammaDen)
    (ch1 : Chernoff.ChernoffSpec (cfg.beta - 1)) (ch2 : Chernoff.ChernoffSpec cfg.beta)
    (hβ3 : 3 ≤ cfg.beta) (hβ48 : cfg.beta ≤ 48)
    (htours1_lt : cfg.tours1 < cfg.tours) (htours_lt : cfg.tours < 2048)
    (hbudget : bkzProgTotalCyclesCap cfg maxDim ch1.nodeUB ch2.nodeUB ≤ cycleBound)
    (hQual : ∀ {k : Nat} (hk0 : 1 ≤ k) (hkn : k ≤ maxDim) (basis : Basis k),
      basis.det ≠ 0 → ∀ (bOut : Hex.Matrix Int k k),
      ProgBkzRunRel hk0 (by omega : 2 ≤ cfg.beta - 1) (by omega : 2 ≤ cfg.beta)
        (99 / 100) (by norm_num) (by norm_num) (bkzFromBasis basis) bOut cfg.tours1 (cfg.tours - cfg.tours1) →
      HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk0⟩)[i]))
    (hpost : ∀ j, 1 ≤ j → j ≤ maxDim → postInsertBoundCheck99 maxDim j cfg.beta (2 ^ 544) = true) :
    RiscvPrefixCertificate maxDim (bkzImage cfg) cycleBound spaceBound gammaNum gammaDen := by
  refine ⟨hdim, by rw [bkzImage_length]; decide, hcyc, hmult, ?_⟩
  intro p k hk0 hkp hp
  refine ⟨hs.dimensionLayoutValid hkp hp, ?_⟩
  apply riscvDimensionSolvesWithin_of_deterministic
  intro basis hinput
  exact bkz_execute_at_prog hs ch1 ch2 hβ3 hβ48 htours1_lt htours_lt hmult.2 hQual hpost
    cycleBound hbudget p basis hk0 hkp hp hinput

#print axioms bkz_execute_at_prog
#print axioms bkz_prefix_certificate_prog

end HermiteSVP.Bkz.CoroutineExecution
