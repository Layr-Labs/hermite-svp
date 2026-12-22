import Submission.Bkz.BkzInsertExecution
import Submission.Bkz.BkzW2GlobalBlocks
import Submission.Bkz.BkzEnumExecution
import Submission.Bkz.BkzShiftedPrecond
import Submission.BkzMath.BkzCertTable
import Submission.BkzMath.Wave7Prog
import Submission.BkzMath.BkzW2Global
import Submission.CellRiscv64
import Submission.CellAbi64Return
import Submission.Vendor.HexLLLTheory.Reduction

/-!
# End-to-End Wave-2B Global Progressive + Balanced-LLL `BKZ-63/64` Coroutine (`ref-dim-1024-99`)

Composes the full two-stage progressive RV64IM coroutine (`Stage-A BKZ-40 → Stage-B Balanced-LLL BKZ-63/64`)
on `bkzImage cfg` (`6004` instructions, `24016` bytes) with ZERO edits to any base `ref-dim-1024-99` file:
1. **Pure Mathematical Bridges & Dual Post-Insertion `EntryBound` (`< 2 ^ 544`)**:
   - `postInsert_bound_geom_544`: covers Stage-A (`β = 40`), inner Stage-1 (`β = 40`), Stage-B direct
     (`s ≤ 40`), AND Stage-2 (`β ≤ 64`) on all tracks `dim-128..896`.
   - `postInsert_bound_precond_544`: uses `precond_l1_sum_le_of_gsVec_trim` + `precondL1BoundRat_dim1024_ok`
     to cover `dim-1024` Stage-2 at full `β = 63` (`41 ≤ s ≤ 63`) inside `TargetBounds.EntryBound` (`< 2 ^ 544`)!
2. **Parametric ABI, Tight-Region Transport & Re-entry (`w2g_reenter_lll_at`)**:
   - Preserves ALL `BkzWord`s (`persist[0..7]`) AND ALL `BkzCell`s (`bkzC[0]`, `bkzC[1]`) across LLL re-entry.
3. **Full Wave-2B Global Coroutine Induction**:
   - Stage-A `BKZ-40` tours (`w2g_stageA_posStep_at`, `w2g_stageA_tour_at`),
   - Stage-B inner Stage-1 `BKZ-40` with dual-boundary `(D[outerPos], D[activeM])` reset termination
     (`w2g_stageB_inner_resetLoop_at`) and tail-trim loop (`w2g_stageB_trimLoop_at`),
   - Stage-B outer `BKZ-63/64` step & tour (`w2g_stageB_posStep_at`, `w2g_stageB_tour_at`),
   - Progressive outer-tour scheduler (`w2g_outer_tours_at`) with early-exit fast-forward,
   - Master `w2g_execute_at` & `w2g_prefix_certificate` (`RiscvPrefixCertificate`)!
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 600000

namespace HermiteSVP.Bkz.W2GlobalCoroutine

open scoped BigOperators
open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll ControlLoop64 StraightExecution CellLayout64 CellHeap64 CellControl64
open HermiteSVP.Bkz HermiteSVP.Bkz.Transport HermiteSVP.Bkz.Encode HermiteSVP.Bkz.Layout
open HermiteSVP.Bkz.Program HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState
open HermiteSVP.Bkz.EnumWeights HermiteSVP.Bkz.EnumExecution HermiteSVP.Bkz.Chernoff
open HermiteSVP.Bkz.W2Global HermiteSVP.Bkz.W2GlobalBlocks

/-! ## Section 1: Pure Mathematical Bridges & Dual Post-Insertion `EntryBound` (`< 2 ^ 544`) -/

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
  | succ f => unfold Hex.Internal.lllLoop; simp only [↓reduceDIte]

private theorem countedReachable_eq_lllLoop {n m : Nat} {basis : Hex.Matrix Int n m}
    {passes swaps k : Nat} {s : LLLBounds.NativeState n m}
    (h : LLLBounds.CountedReachable basis passes swaps k s)
    (hn : 1 ≤ n) (fuel : Nat) (hfuel : passes ≤ fuel) :
    Hex.Internal.lllLoop (Lll.Core.initial basis) 1 (99 / 100) (by norm_num) (by norm_num) le_rfl hn fuel =
      Hex.Internal.lllLoop s k (99 / 100) (by norm_num) (by norm_num)
        (countedReachable_k_pos h) (h.inside hn) (fuel - passes) := by
  induction h with
  | initial => simp only [Nat.sub_zero]
  | @advance s0 p0 sw0 kFin hpos before hcheck ih =>
    have hih := ih (by omega)
    rw [hih, show fuel - p0 = (fuel - (p0 + 1)) + 1 by omega]
    conv_lhs => unfold Hex.Internal.lllLoop
    rw [dite_eq_right (Nat.ne_of_lt kFin.isLt)]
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
    rw [hih, show fuel - p0 = (fuel - (p0 + 1)) + 1 by omega]
    conv_lhs => unfold Hex.Internal.lllLoop
    rw [dite_eq_right (Nat.ne_of_lt kFin.isLt)]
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

private theorem euclidPairLoop_eq {k : Nat} (b : Hex.Matrix Int k k) (i j : Fin k) (a c fuel : Nat) :
    InsertExecution.euclidPairLoop b i j a c fuel = euclideanPairLoop b i j a c fuel := by
  induction fuel generalizing b a c with
  | zero => rfl
  | succ f ih =>
    unfold InsertExecution.euclidPairLoop euclideanPairLoop
    by_cases hc : c = 0
    · simp only [hc, ↓reduceIte]
    · simp only [hc, ↓reduceIte]; exact ih _ _ _

private theorem negateNegRowsAux_eq {k s : Nat} (start : Nat) (hstop : start + s ≤ k)
    (z : Fin s → Int) (m : Nat) (hm : m ≤ s) (b : Hex.Matrix Int k k) :
    InsertExecution.negateNegRowsAux start hstop z m hm b =
      negateNegRowsAux start hstop z m hm b := by
  induction m with
  | zero => rfl
  | succ m ih => unfold InsertExecution.negateNegRowsAux negateNegRowsAux; rw [ih (by omega)]

private theorem euclidSweep_eq {k s : Nat} (start : Nat) (hstop : start + s ≤ k)
    (j : Nat) (hj : j < s) (b : Hex.Matrix Int k k) (z : Fin s → Nat) :
    InsertExecution.euclidSweep start hstop pairFuel j hj b z =
      euclideanSweep start hstop j hj b z := by
  induction j generalizing b z with
  | zero => rfl
  | succ j ih => unfold InsertExecution.euclidSweep euclideanSweep; simp only [euclidPairLoop_eq]; exact ih (by omega) _ _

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
    have hclog : Nat.clog 2 (c + 2) ≤ 61 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
    omega
  · unfold pairFuel
    apply InsertExecution.euclidPairLoop_terminates_of_pow M i j a c (Nat.clog 2 (c + 2))
    have hpow : c + 2 ≤ 2 ^ Nat.clog 2 (c + 2) := Nat.le_pow_clog (by decide : 1 < 2) (c + 2)
    omega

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

/-! ### Geometric-Series and Preconditioned L1 Post-Insertion `EntryBound` (`< 2 ^ 544`) -/

def postInsertBoundCheck99Geom (p k beta entryLimit : Nat) : Bool :=
  let sMax := min k beta
  decide (9 * 225 ^ (sMax - 1) * 50 ^ (k - 1) * k * (2 ^ riscvDimensionEntryBits p) ^ 2 <
    74 ^ (sMax - 1) * 37 ^ (k - 1) * entryLimit ^ 2)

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
    rw [hset, Finset.sum_insert hnot]; omega

private theorem sweepSum_eq_sum_univ {s : Nat} (z : Fin s → Nat) :
    InsertExecution.sweepSum s z s = ∑ u : Fin s, z u := by
  rw [sweepSum_eq_sum_filter z s le_rfl]; congr 1; ext u; simp

private theorem sweepSum_le_mul {s Z : Nat} (z : Fin s → Nat) (hz : ∀ u : Fin s, z u ≤ Z) :
    ∀ m ≤ s, InsertExecution.sweepSum s z m ≤ m * Z := by
  intro m hm
  induction m with
  | zero => simp [InsertExecution.sweepSum]
  | succ m ih =>
    unfold InsertExecution.sweepSum
    have hlt : m < s := by omega
    rw [dite_eq_left hlt]
    have h1 := ih (by omega); have h2 := hz ⟨m, hlt⟩
    have h3 : (m + 1) * Z = m * Z + Z := by ring
    omega

private theorem sweepSum_pos_of_ne_zero {s : Nat} {z : Fin s → Int} (hne : z ≠ 0) :
    1 ≤ InsertExecution.sweepSum s (InsertExecution.zAbs z) s := by
  have hex : ∃ u : Fin s, z u ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨u, hu⟩ := hex
  have h1 : 1 ≤ InsertExecution.zAbs z u := by unfold InsertExecution.zAbs; omega
  exact le_trans h1 (InsertExecution.le_sweepSum (InsertExecution.zAbs z) u)

private theorem sum_geom_three_halves_eq :
    ∀ s : Nat, ∑ u : Fin s, (3 / 2 : ℝ) ^ (s - 1 - u.val) = 2 * ((3 / 2 : ℝ) ^ s - 1)
  | 0 => by simp
  | s + 1 => by
    rw [Fin.sum_univ_succ]
    have h0 : s + 1 - 1 - (0 : Fin (s + 1)).val = s := by simp
    have htail : (∑ x : Fin s, (3 / 2 : ℝ) ^ (s + 1 - 1 - x.succ.val)) =
        ∑ x : Fin s, (3 / 2 : ℝ) ^ (s - 1 - x.val) :=
      Finset.sum_congr rfl fun x _ => by congr 1; simp [Fin.val_succ]; omega
    rw [h0, htail, sum_geom_three_halves_eq s, pow_succ]; ring

private theorem sum_geom_three_halves_le {s : Nat} (hs : 0 < s) :
    ∑ u : Fin s, (3 / 2 : ℝ) ^ (s - 1 - u.val) ≤ 3 * (3 / 2 : ℝ) ^ (s - 1) := by
  rw [sum_geom_three_halves_eq s]
  have hpow : (3 / 2 : ℝ) ^ s = (3 / 2 : ℝ) ^ (s - 1) * (3 / 2 : ℝ) := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
  rw [hpow]; linarith

private theorem entry_sq_le_bkzRowNorm {k : Nat} (b : Hex.Matrix Int k k) (r col : Fin k) :
    (b.row r)[col] ^ 2 ≤ bkzRowNorm b r :=
  Finset.single_le_sum (f := fun c : Fin k => (b.row r)[c] ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ col)

private theorem rowEntryLe_sqrt_of_rowNorm_le {k : Nat} (b : Hex.Matrix Int k k) (r : Fin k)
    {M : Int} (hM_nn : 0 ≤ M) (hM : bkzRowNorm b r ≤ M) :
    InsertExecution.RowEntryLe b r (Nat.sqrt M.toNat) := by
  intro col
  have hsq : (b.row r)[col] ^ 2 ≤ M := (entry_sq_le_bkzRowNorm b r col).trans hM
  have h1 : (((b.row r)[col]).natAbs : Int) ^ 2 ≤ (M.toNat : Int) := by
    rw [Int.natAbs_sq, Int.toNat_of_nonneg hM_nn]; exact hsq
  exact Nat.le_sqrt.mpr (Int.ofNat_le.mp (by simpa only [Nat.cast_mul, pow_two] using h1))

private theorem entry_natAbs_sq_le_of_rowNorm {k : Nat} (b : Hex.Matrix Int k k) (i j : Fin k)
    {B : Int} (hB : bkzRowNorm b i ≤ B) :
    (((b.row i)[j]).natAbs : Int) ^ 2 ≤ B := by
  rw [Int.natAbs_sq]
  exact (entry_sq_le_bkzRowNorm b i j).trans hB

/-- Shared L1-to-`EntryBound` bridge (abstracting `bits` and `lim` so `whnf` never unfolds `2 ^ (p ⌈/⌉ 4 + 16)`
or `2 ^ 544`): given ANY `L1 : Nat` with `∑ |z u| ≤ L1` and
`L1^2 * 50^(k-1) * k * (2^bits)^2 < 37^(k-1) * lim^2`, discharges BOTH `B0` insertion fit
AND entry bound `< lim`. -/
private theorem postInsert_of_l1_nat {p k : Nat} (bits lim : Nat)
    (hbits_def : bits = riscvDimensionEntryBits p)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (sState : Hex.Internal.LLLState k k)
    (hlattice : ∀ v : _root_.Vector Int k,
      Hex.Matrix.memLattice sState.b v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v)
    (hred : Hex.isLLLReduced sState.b (99 / 100) (1 / 2))
    (pos stop : Nat) (hpos : pos < stop) (hstop : stop ≤ k)
    (z : Fin (stop - pos) → Int) (hz_ne : z ≠ 0)
    (L1 : Nat) (hL1_bound : (∑ u : Fin (stop - pos), (z u).natAbs) ≤ L1)
    (hL1_lt : L1 ^ 2 * 50 ^ (k - 1) * k * (2 ^ bits) ^ 2 < 37 ^ (k - 1) * lim ^ 2) :
    (∃ B0 : Nat,
      (∀ u : Fin (stop - pos), InsertExecution.RowEntryLe sState.b ⟨pos + u.val, by omega⟩ B0) ∧
      max 1 (InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs z) (stop - pos)) * B0 < lim) ∧
    (∀ i j : Fin k, (((euclideanInsert sState.b pos stop z).row i)[j]).natAbs < lim) := by
  have hind0 := bkzFromBasis_independent basis hinput.1
  have hA₀_raw := inputBasis_rowNorm_le basis hinput
  obtain ⟨A₀, hA₀_def⟩ : ∃ A₀ : Int, A₀ = (k : Int) * ((2 : Int) ^ bits) ^ 2 := ⟨_, rfl⟩
  have hA₀ : ∀ r : Fin k, bkzRowNorm (bkzFromBasis basis) r ≤ A₀ := fun r => by
    rw [hA₀_def, hbits_def]; exact hA₀_raw r
  obtain ⟨M, hM_def⟩ : ∃ M : Int, M = ((50 : Int) ^ (k - 1) * A₀) / (37 : Int) ^ (k - 1) := ⟨_, rfl⟩
  have h37_pos : (0 : Int) < (37 : Int) ^ (k - 1) := pow_pos (by decide : (0 : Int) < 37) (k - 1)
  have hM : ∀ r : Fin k, bkzRowNorm sState.b r ≤ M := fun r => by
    rw [hM_def]
    exact Int.le_ediv_of_mul_le h37_pos
      (lll_reduced_rowNorm_mul_le_99_100 (bkzFromBasis basis) sState.b hind0 hlattice A₀ hA₀ hred r)
  have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le pos) (Nat.lt_of_lt_of_le hpos hstop)
  have hM_nn : 0 ≤ M := (bkzRowNorm_nonneg sState.b ⟨0, hk_pos⟩).trans (hM ⟨0, hk_pos⟩)
  have hM_mul : M * (37 : Int) ^ (k - 1) ≤ (50 : Int) ^ (k - 1) * A₀ := by
    rw [hM_def]; exact Int.ediv_mul_le _ (ne_of_gt h37_pos)
  have hsq_bound_lt : ∀ e : Nat, (e : Int) ^ 2 ≤ (L1 : Int) ^ 2 * M → e < lim := by
    intro e he
    have he_mul_int : (e : Int) ^ 2 * (37 : Int) ^ (k - 1) ≤ (L1 : Int) ^ 2 * ((50 : Int) ^ (k - 1) * A₀) := by
      calc (e : Int) ^ 2 * (37 : Int) ^ (k - 1)
          ≤ ((L1 : Int) ^ 2 * M) * (37 : Int) ^ (k - 1) := mul_le_mul_of_nonneg_right he h37_pos.le
        _ = (L1 : Int) ^ 2 * (M * (37 : Int) ^ (k - 1)) := by ring
        _ ≤ (L1 : Int) ^ 2 * ((50 : Int) ^ (k - 1) * A₀) := mul_le_mul_of_nonneg_left hM_mul (sq_nonneg _)
    have hentry_nat : e ^ 2 * 37 ^ (k - 1) ≤ L1 ^ 2 * (50 ^ (k - 1) * (k * (2 ^ bits) ^ 2)) := by
      have hcast : ((e ^ 2 * 37 ^ (k - 1) : Nat) : Int) ≤
          ((L1 ^ 2 * (50 ^ (k - 1) * (k * (2 ^ bits) ^ 2)) : Nat) : Int) := by
        push_cast; simpa only [Nat.cast_mul, hA₀_def] using he_mul_int
      exact_mod_cast hcast
    have hmul_lt : e ^ 2 * 37 ^ (k - 1) < lim ^ 2 * 37 ^ (k - 1) := by
      calc e ^ 2 * 37 ^ (k - 1)
          ≤ L1 ^ 2 * (50 ^ (k - 1) * (k * (2 ^ bits) ^ 2)) := hentry_nat
        _ = L1 ^ 2 * 50 ^ (k - 1) * k * (2 ^ bits) ^ 2 := by simp only [Nat.mul_assoc]
        _ < 37 ^ (k - 1) * lim ^ 2 := hL1_lt
        _ = lim ^ 2 * 37 ^ (k - 1) := Nat.mul_comm _ _
    have hsq_lt : e ^ 2 < lim ^ 2 := Nat.lt_of_mul_lt_mul_right hmul_lt
    exact Nat.lt_of_not_le fun hge => Nat.not_lt_of_ge (Nat.pow_le_pow_left hge 2) hsq_lt
  constructor
  · refine ⟨Nat.sqrt M.toNat, fun u => rowEntryLe_sqrt_of_rowNorm_le sState.b _ hM_nn (hM _), ?_⟩
    have hsum_pos := sweepSum_pos_of_ne_zero hz_ne
    rw [Nat.max_eq_right hsum_pos]
    apply hsq_bound_lt
    have hsum_le : InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs z) (stop - pos) ≤ L1 := by
      rw [sweepSum_eq_sum_univ]; exact hL1_bound
    have hB0_sq : (Nat.sqrt M.toNat : Int) ^ 2 ≤ M := by
      have h1 : Nat.sqrt M.toNat * Nat.sqrt M.toNat ≤ M.toNat := Nat.sqrt_le _
      have hcast : ((Nat.sqrt M.toNat * Nat.sqrt M.toNat : Nat) : Int) ≤ (M.toNat : Int) := by exact_mod_cast h1
      rw [Int.toNat_of_nonneg hM_nn] at hcast
      simpa only [Nat.cast_mul, pow_two] using hcast
    have hsum_int : ((InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs z) (stop - pos) : Nat) : Int) ^ 2 ≤
        (L1 : Int) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hsum_le 2
    push_cast; rw [mul_pow]; exact mul_le_mul hsum_int hB0_sq (sq_nonneg _) (sq_nonneg _)
  · intro i j
    have hins_norm := euclideanInsert_rowNorm_bound_l1 sState.b pos stop hpos hstop z hz_ne L1 hL1_bound M hM i
    exact hsq_bound_lt _ (entry_natAbs_sq_le_of_rowNorm (euclideanInsert sState.b pos stop z) i j hins_norm)

/-- Geometric-series L1 post-insertion `EntryBound` (`< 2 ^ 544`): covers Stage-A (`β = 40`),
inner Stage-1 (`β = 40`), Stage-B direct (`s ≤ 40`), and Stage-2 (`β ≤ 64`) on `dim-128..896`. -/
theorem postInsert_bound_geom_544 {p k beta : Nat}
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (sState : Hex.Internal.LLLState k k) (hvalid : sState.Valid) (hind : sState.b.independent)
    (hlattice : ∀ v : _root_.Vector Int k,
      Hex.Matrix.memLattice sState.b v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v)
    (hred : Hex.isLLLReduced sState.b (99 / 100) (1 / 2))
    (pos stop : Nat) (hpos : pos < stop) (hstop : stop ≤ k) (hlen : stop - pos ≤ beta)
    (z : Fin (stop - pos) → Int) (hz_ne : z ≠ 0)
    (hle_u0 : blockClearedNorm sState pos stop hstop z ≤
      blockClearedNorm sState pos stop hstop (blockUnit0 pos stop))
    (hcheck : postInsertBoundCheck99Geom p k beta (2 ^ 544) = true) :
    (∃ B0 : Nat,
      (∀ u : Fin (stop - pos), InsertExecution.RowEntryLe sState.b ⟨pos + u.val, by omega⟩ B0) ∧
      max 1 (InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs z) (stop - pos)) * B0 < 2 ^ 544) ∧
    TargetBounds.EntryBound (euclideanInsert sState.b pos stop z) := by
  let sMax : Nat := min k beta
  have hs_le : stop - pos ≤ sMax := Nat.le_min.mpr ⟨by omega, hlen⟩
  obtain ⟨bits, hbits_def⟩ : ∃ bits : Nat, bits = riscvDimensionEntryBits p := ⟨_, rfl⟩
  have hcheck_lt :
      9 * 225 ^ (sMax - 1) * 50 ^ (k - 1) * k * (2 ^ bits) ^ 2 <
        74 ^ (sMax - 1) * 37 ^ (k - 1) * (2 ^ 544) ^ 2 := by
    rw [hbits_def]; simpa [postInsertBoundCheck99Geom, sMax] using hcheck
  obtain ⟨L1, hL1_def⟩ : ∃ L1 : Nat, L1 = Nat.sqrt (9 * 225 ^ (sMax - 1) / 74 ^ (sMax - 1)) := ⟨_, rfl⟩
  have hL1_sq : L1 ^ 2 * 74 ^ (sMax - 1) ≤ 9 * 225 ^ (sMax - 1) := by
    have h1 : L1 * L1 ≤ 9 * 225 ^ (sMax - 1) / 74 ^ (sMax - 1) := by rw [hL1_def]; exact Nat.sqrt_le _
    rw [pow_two]; exact (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < 74) _)).mp h1
  have hL1_bound : (∑ u : Fin (stop - pos), (z u).natAbs) ≤ L1 := by
    have hsuf_le : suffixClearedNorm sState pos stop hstop 0 z ≤
        blockWeight sState pos stop hstop ⟨0, by omega⟩ *
          (blockD1 sState pos stop hstop ⟨0, by omega⟩) ^ 2 := by
      have h0 : suffixClearedNorm sState pos stop hstop 0 z = blockClearedNorm sState pos stop hstop z := by
        unfold suffixClearedNorm blockClearedNorm; congr 1; ext t; simp
      rw [h0]; exact hle_u0.trans_eq (blockClearedNorm_unit0 sState pos stop hpos hstop)
    have hsum_real : ((∑ u : Fin (stop - pos), (z u).natAbs : Nat) : ℝ) ≤
        3 * (3 / 2 : ℝ) ^ (stop - pos - 1) * Real.sqrt ((((50 / 37 : Rat) : ℝ)) ^ (stop - pos - 1)) := by
      have hcast : ((∑ u : Fin (stop - pos), (z u).natAbs : Nat) : ℝ) =
          ∑ u : Fin (stop - pos), |(z u : ℝ)| := by
        push_cast; refine Finset.sum_congr rfl fun u _ => ?_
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
              Real.sqrt ((((50 / 37 : Rat) : ℝ)) ^ (stop - pos - 1)) := by rw [← Finset.sum_mul]
        _ ≤ (3 * (3 / 2 : ℝ) ^ (stop - pos - 1)) *
              Real.sqrt ((((50 / 37 : Rat) : ℝ)) ^ (stop - pos - 1)) :=
            mul_le_mul_of_nonneg_right (sum_geom_three_halves_le (by omega)) (Real.sqrt_nonneg _)
    have hsq_real : ((∑ u : Fin (stop - pos), (z u).natAbs : Nat) : ℝ) ^ 2 ≤
        9 * (225 / 74 : ℝ) ^ (sMax - 1) := by
      have h1 := pow_le_pow_left₀ (by positivity) hsum_real 2
      have h2 : (3 * (3 / 2 : ℝ) ^ (stop - pos - 1) * Real.sqrt ((((50 / 37 : Rat) : ℝ)) ^ (stop - pos - 1))) ^ 2 =
          9 * (225 / 74 : ℝ) ^ (stop - pos - 1) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (stop - pos - 1) 2,
          pow_mul, mul_assoc, ← mul_pow]; norm_num
      exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num))
    have hmul_real : (((∑ u : Fin (stop - pos), (z u).natAbs) ^ 2 * 74 ^ (sMax - 1) : Nat) : ℝ) ≤
        ((9 * 225 ^ (sMax - 1) : Nat) : ℝ) := by
      have hden : (0 : ℝ) < (74 : ℝ) ^ (sMax - 1) := by positivity
      have h := mul_le_mul_of_nonneg_right hsq_real hden.le
      rw [div_pow, mul_assoc, div_mul_cancel₀ _ hden.ne'] at h
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
    have hmul_nat : (∑ u : Fin (stop - pos), (z u).natAbs) ^ 2 * 74 ^ (sMax - 1) ≤ 9 * 225 ^ (sMax - 1) := by
      exact_mod_cast hmul_real
    have hdiv_nat : (∑ u : Fin (stop - pos), (z u).natAbs) * (∑ u : Fin (stop - pos), (z u).natAbs) ≤
        9 * 225 ^ (sMax - 1) / 74 ^ (sMax - 1) := by
      rw [← pow_two]; exact (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < 74) _)).mpr hmul_nat
    rw [hL1_def]; exact Nat.le_sqrt.mpr hdiv_nat
  have hL1_lt : L1 ^ 2 * 50 ^ (k - 1) * k * (2 ^ bits) ^ 2 < 37 ^ (k - 1) * (2 ^ 544) ^ 2 := by
    have hmul : (L1 ^ 2 * 50 ^ (k - 1) * k * (2 ^ bits) ^ 2) * 74 ^ (sMax - 1) <
        (37 ^ (k - 1) * (2 ^ 544) ^ 2) * 74 ^ (sMax - 1) := by
      calc (L1 ^ 2 * 50 ^ (k - 1) * k * (2 ^ bits) ^ 2) * 74 ^ (sMax - 1)
          = (L1 ^ 2 * 74 ^ (sMax - 1)) * 50 ^ (k - 1) * k * (2 ^ bits) ^ 2 := by ring
        _ ≤ (9 * 225 ^ (sMax - 1)) * 50 ^ (k - 1) * k * (2 ^ bits) ^ 2 := by gcongr
        _ < 74 ^ (sMax - 1) * 37 ^ (k - 1) * (2 ^ 544) ^ 2 := hcheck_lt
        _ = (37 ^ (k - 1) * (2 ^ 544) ^ 2) * 74 ^ (sMax - 1) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  exact postInsert_of_l1_nat bits (2 ^ 544) hbits_def basis hinput sState hlattice hred pos stop hpos hstop z hz_ne L1 hL1_bound hL1_lt

private theorem windowBkzRunRel_Dlo {k β lo hi T : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {hhi : hi ≤ k} (hlo : lo ≤ hi) {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b0 b1 : Hex.Matrix Int k k}
    (hrun : WindowBkzRunRel hk hβ lo hi hhi δ hδ hδ' b0 b1 T) :
    Hex.GramSchmidt.Int.gramDet b1 lo (by omega) = Hex.GramSchmidt.Int.gramDet b0 lo (by omega) := by
  induction hrun with
  | zero _ _ => rfl
  | step _ htour ih => exact (windowBkzTourPrefixRel_Dlo hlo htour).trans ih
  | earlyExit _ _ _ ih => exact ih

private theorem windowBkzRunRel_Dhi {k β lo hi T : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {hhi : hi ≤ k} {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b0 b1 : Hex.Matrix Int k k}
    (hrun : WindowBkzRunRel hk hβ lo hi hhi δ hδ hδ' b0 b1 T) :
    Hex.GramSchmidt.Int.gramDet b1 hi hhi = Hex.GramSchmidt.Int.gramDet b0 hi hhi := by
  induction hrun with
  | zero _ _ => rfl
  | step _ htour ih => exact (windowBkzTourPrefixRel_Dhi htour).trans ih
  | earlyExit _ _ _ ih => exact ih

/-- Preconditioned L1 post-insertion `EntryBound` (`< 2 ^ 544`) for `dim-1024` Stage-2 (`41 ≤ s ≤ 63`),
discharged by `precond_l1_sum_le_of_gsVec_trim` + `precondL1BoundRat_dim1024_ok`! -/
theorem postInsert_bound_precond_544 {p k : Nat}
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp1024 : p ≤ 1024)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (sState : Hex.Internal.LLLState k k) (hvalid : sState.Valid) (hind : sState.b.independent)
    (hlattice : ∀ v : _root_.Vector Int k,
      Hex.Matrix.memLattice sState.b v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v)
    (hred : Hex.isLLLReduced sState.b (99 / 100) (1 / 2))
    (pos stop : Nat) (hgt40 : 41 ≤ stop - pos) (hle63 : stop - pos ≤ 63) (hstop : stop ≤ k)
    (htrim : Hex.GramSchmidt.Int.gramDet sState.b stop hstop *
        Hex.GramSchmidt.Int.gramDet sState.b pos (by omega) ≤
      Hex.GramSchmidt.Int.gramDet sState.b (stop - 1) (by omega) *
        Hex.GramSchmidt.Int.gramDet sState.b (pos + 1) (by omega))
    {bStart : Hex.Matrix Int k k} (hStartInd : bStart.independent)
    (hRun : WindowBkzRunRel hk1 (by omega : 2 ≤ 40) pos stop hstop (99 / 100) (by norm_num) (by norm_num) bStart sState.b 4)
    (z : Fin (stop - pos) → Int) (hz_ne : z ≠ 0)
    (hle_u0 : blockClearedNorm sState pos stop hstop z ≤
      blockClearedNorm sState pos stop hstop (blockUnit0 pos stop)) :
    (∃ B0 : Nat,
      (∀ u : Fin (stop - pos), InsertExecution.RowEntryLe sState.b ⟨pos + u.val, by omega⟩ B0) ∧
      max 1 (InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs z) (stop - pos)) * B0 < 2 ^ 544) ∧
    TargetBounds.EntryBound (euclideanInsert sState.b pos stop z) := by
  let s := stop - pos
  have hL1_real := precond_l1_sum_le_of_gsVec_trim (hk := hk1) bStart hStartInd sState hvalid hred
    hgt40 hle63 hstop hRun htrim z hle_u0
  let R : Rat := precondL1BoundRat s
  have hR_pos : (0 : Rat) < R := by
    have : 0 ≤ ((∑ u : Fin s, (z u).natAbs : Nat) : ℝ) := by positivity
    have h1 : (0 : ℝ) < ((∑ u : Fin s, (z u).natAbs : Nat) : ℝ) := by
      have hpos_sum : 1 ≤ ∑ u : Fin s, (z u).natAbs := by
        rw [← sweepSum_eq_sum_univ]; exact sweepSum_pos_of_ne_zero hz_ne
      exact_mod_cast (show 0 < ∑ u : Fin s, (z u).natAbs by omega)
    have h2 : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le h1 hL1_real
    exact_mod_cast h2
  obtain ⟨L1, hL1_def⟩ : ∃ L1 : Nat, L1 = R.num.toNat / R.den := ⟨_, rfl⟩
  have hL1_bound : (∑ u : Fin s, (z u).natAbs) ≤ L1 := by
    have hnum_nn : 0 ≤ R.num := by
      have := Rat.num_pos.mpr hR_pos; omega
    have hmul_r : ((∑ u : Fin s, (z u).natAbs : Nat) : ℝ) * (R.den : ℝ) ≤ (R.num.toNat : ℝ) := by
      have hden_pos : (0 : ℝ) < (R.den : ℝ) := by exact_mod_cast R.pos
      have hEq : (R : ℝ) = (R.num.toNat : ℝ) / (R.den : ℝ) := by
        have hnum_eq : (R.num : ℝ) = (R.num.toNat : ℝ) := by
          exact_mod_cast (Int.toNat_of_nonneg hnum_nn).symm
        rw [Rat.cast_def, hnum_eq]
      rw [hEq, le_div_iff₀ hden_pos] at hL1_real; exact hL1_real
    have hmul_nat : (∑ u : Fin s, (z u).natAbs) * R.den ≤ R.num.toNat := by exact_mod_cast hmul_r
    rw [hL1_def]; exact (Nat.le_div_iff_mul_le R.pos).mpr hmul_nat
  have hL1_mul_le : L1 * R.den ≤ R.num.toNat := by rw [hL1_def]; exact Nat.div_mul_le_self _ _
  have hok_1024 := precondL1BoundRat_dim1024_ok s hgt40 hle63
  have hbits_le : riscvDimensionEntryBits p ≤ 272 := by
    unfold riscvDimensionEntryBits
    have hq : p ⌈/⌉ BASIS_DIMENSION_DIVISOR ≤ 256 :=
      (ceilDiv_le_iff_le_mul (by decide : 0 < BASIS_DIMENSION_DIVISOR)).mpr (by unfold BASIS_DIMENSION_DIVISOR; omega)
    unfold BASIS_ROUNDING_BITS; omega
  have hR_le : (L1 : Rat) ≤ R := by
    rw [Rat.le_iff]
    have : (L1 : Int) * (R.den : Int) ≤ R.num := by
      have h1 : ((L1 * R.den : Nat) : Int) ≤ (R.num.toNat : Int) := by exact_mod_cast hL1_mul_le
      have hnn : 0 ≤ R.num := (Rat.num_pos.mpr hR_pos).le
      simpa [Int.toNat_of_nonneg hnn] using h1
    simpa [Rat.num_natCast, Rat.den_natCast] using this
  have hok_div : R ^ 2 * ((50 / 37 : Rat) ^ 1023) * (1024 : Rat) * ((2 : Rat) ^ 544) < ((2 : Rat) ^ 544) ^ 2 := by
    have h37 : (0 : Rat) < (37 : Rat) ^ 1023 := by positivity
    have hdiv := div_lt_div_of_pos_right hok_1024 h37
    have hmul := mul_lt_mul_of_pos_right hdiv (by positivity : (0 : Rat) < (2 : Rat) ^ 544)
    have hlhs : R ^ 2 * ((50 ^ 1023 * 1024 : Nat) : Rat) / (37 : Rat) ^ 1023 * (2 : Rat) ^ 544 =
        R ^ 2 * ((50 / 37 : Rat) ^ 1023) * (1024 : Rat) * ((2 : Rat) ^ 544) := by
      rw [div_pow, Nat.cast_mul, Nat.cast_pow]
      generalize (50 : Rat) ^ 1023 = a
      generalize (37 : Rat) ^ 1023 = b at h37 ⊢
      generalize (2 : Rat) ^ 544 = c
      have hb : b ≠ 0 := h37.ne'
      push_cast; field_simp [hb]
    have hrhs : ((37 ^ 1023 * 2 ^ 544 : Nat) : Rat) / (37 : Rat) ^ 1023 * (2 : Rat) ^ 544 =
        ((2 : Rat) ^ 544) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
      generalize (37 : Rat) ^ 1023 = b at h37 ⊢
      generalize (2 : Rat) ^ 544 = c
      have hb : b ≠ 0 := h37.ne'
      push_cast; field_simp [hb]
    rw [hlhs, hrhs] at hmul
    exact hmul
  obtain ⟨bits, hbits_def⟩ : ∃ bits : Nat, bits = riscvDimensionEntryBits p := ⟨_, rfl⟩
  have hbits_le' : bits ≤ 272 := by rw [hbits_def]; exact hbits_le
  have hL1_rat_lt : ((L1 : Rat) ^ 2) * ((50 / 37 : Rat) ^ (k - 1)) * (k : Rat) * ((2 ^ bits : Nat) : Rat) ^ 2 <
      ((2 ^ 544 : Nat) : Rat) ^ 2 := by
    have hpow50 : ((50 / 37 : Rat) ^ (k - 1)) ≤ ((50 / 37 : Rat) ^ 1023) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hk_le : (k : Rat) ≤ (1024 : Rat) := by exact_mod_cast (show k ≤ 1024 by omega)
    have hpow2 : ((2 ^ bits : Nat) : Rat) ^ 2 ≤ ((2 ^ 272 : Nat) : Rat) ^ 2 := by
      exact_mod_cast Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hbits_le') 2
    have hL1_sq_le : (L1 : Rat) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 2
    calc ((L1 : Rat) ^ 2) * ((50 / 37 : Rat) ^ (k - 1)) * (k : Rat) * ((2 ^ bits : Nat) : Rat) ^ 2
        ≤ R ^ 2 * ((50 / 37 : Rat) ^ 1023) * (1024 : Rat) * ((2 ^ 272 : Nat) : Rat) ^ 2 := by gcongr
      _ = R ^ 2 * ((50 / 37 : Rat) ^ 1023) * (1024 : Rat) * ((2 : Rat) ^ 544) := by push_cast; rw [← pow_mul]
      _ < ((2 : Rat) ^ 544) ^ 2 := hok_div
      _ = ((2 ^ 544 : Nat) : Rat) ^ 2 := by push_cast; rfl
  have hL1_nat_lt : L1 ^ 2 * 50 ^ (k - 1) * k * (2 ^ bits) ^ 2 <
      37 ^ (k - 1) * (2 ^ 544) ^ 2 := by
    have h37 : (0 : Rat) < (37 : Rat) ^ (k - 1) := by positivity
    have hmul := mul_lt_mul_of_pos_right hL1_rat_lt h37
    have h1 : ((L1 : Rat) ^ 2) * ((50 / 37 : Rat) ^ (k - 1)) * (k : Rat) *
        ((2 ^ bits : Nat) : Rat) ^ 2 * (37 : Rat) ^ (k - 1) =
        ((L1 ^ 2 * 50 ^ (k - 1) * k * (2 ^ bits) ^ 2 : Nat) : Rat) := by
      rw [div_pow]; push_cast; field_simp [h37.ne']
    have h2 : ((2 ^ 544 : Nat) : Rat) ^ 2 * (37 : Rat) ^ (k - 1) =
        ((37 ^ (k - 1) * (2 ^ 544) ^ 2 : Nat) : Rat) := by push_cast; ring
    rw [h1, h2] at hmul
    exact_mod_cast hmul
  exact postInsert_of_l1_nat bits (2 ^ 544) hbits_def basis hinput sState hlattice hred pos stop (by omega) hstop z hz_ne L1 hL1_bound hL1_nat_lt

/-- Unified Stage-2 post-insertion check: either direct `postInsertBoundCheck99Geom` (`dim-128..896`)
OR preconditioned L1 bound (`dim-1024` at `β ≤ 63`)! -/
def Stage2PostInsertOk (maxDim beta : Nat) : Prop :=
  (∀ j, 1 ≤ j → j ≤ maxDim → postInsertBoundCheck99Geom maxDim j beta (2 ^ 544) = true) ∨
  (maxDim ≤ 1024 ∧ beta ≤ 63)

/-! ## Section 2: Parametric ABI, Space Layout, Initial Memory, and Transported LLL Re-entry -/

def bkzHeap (p k a b : Nat) : Nat :=
  riscvDimensionOutputBase p k + outputBytes p k a b

def bkzExtRegs (cfg : BkzConfig) (p k S a b : Nat) : MemoryRegions :=
  dimensionRegions p k (bkzImage cfg) S a b

theorem bkzHeap_aligned (p k a b : Nat) : bkzHeap p k a b % 8 = 0 := by
  unfold bkzHeap outputBytes
  have ho : riscvDimensionOutputBase p k % 8 = 0 := CellAbi64.output_aligned p k
  rw [Nat.mul_assoc]; omega

theorem outputLimbs_pos (p a b : Nat) : 1 ≤ outputLimbs p a b := by
  by_contra h0
  have hz : outputLimbs p a b = 0 := by omega
  have h := (gc_mul_ceilDiv (by decide : 0 < WORD_BITS)).le_u_l
    (riscvDimensionEntryBits p + OUTPUT_DIMENSION_BITS + ((a ⌈/⌉ b).log2 + 1) + SIGN_BIT_COUNT)
  change _ ≤ WORD_BITS * outputLimbs p a b at h
  rw [hz, Nat.mul_zero] at h
  unfold SIGN_BIT_COUNT at h
  omega

theorem outputLimbs_mono_p {p₁ p₂ a b : Nat} (hp : p₁ ≤ p₂) :
    outputLimbs p₁ a b ≤ outputLimbs p₂ a b := by
  unfold outputLimbs
  apply (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).mpr
  have hbits : riscvDimensionEntryBits p₁ ≤ riscvDimensionEntryBits p₂ := by
    unfold riscvDimensionEntryBits
    have hq : p₁ ⌈/⌉ BASIS_DIMENSION_DIVISOR ≤ p₂ ⌈/⌉ BASIS_DIMENSION_DIVISOR :=
      (ceilDiv_le_iff_le_mul (by decide : 0 < BASIS_DIMENSION_DIVISOR)).mpr
        (hp.trans ((gc_mul_ceilDiv (by decide : 0 < BASIS_DIMENSION_DIVISOR)).le_u_l p₂))
    omega
  exact (by omega : _ ≤ riscvDimensionEntryBits p₂ + OUTPUT_DIMENSION_BITS + ((a ⌈/⌉ b).log2 + 1) + SIGN_BIT_COUNT).trans
    ((gc_mul_ceilDiv (by decide : 0 < WORD_BITS)).le_u_l _)

theorem inputLimbs_mono_p {p₁ p₂ : Nat} (hp : p₁ ≤ p₂) : inputLimbs p₁ ≤ inputLimbs p₂ := by
  unfold inputLimbs
  apply (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).mpr
  have hbits : riscvDimensionEntryBits p₁ ≤ riscvDimensionEntryBits p₂ := by
    unfold riscvDimensionEntryBits
    have hq : p₁ ⌈/⌉ BASIS_DIMENSION_DIVISOR ≤ p₂ ⌈/⌉ BASIS_DIMENSION_DIVISOR :=
      (ceilDiv_le_iff_le_mul (by decide : 0 < BASIS_DIMENSION_DIVISOR)).mpr
        (hp.trans ((gc_mul_ceilDiv (by decide : 0 < BASIS_DIMENSION_DIVISOR)).le_u_l p₂))
    omega
  exact (by omega : _ ≤ riscvDimensionEntryBits p₂ + SIGN_BIT_COUNT).trans
    ((gc_mul_ceilDiv (by decide : 0 < WORD_BITS)).le_u_l _)

theorem fixedSpaceBits_mono (cfg : BkzConfig) {p k maxDim a b : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim) :
    fixedSpaceBits p k (bkzImage cfg) a b ≤
      fixedSpaceBits maxDim maxDim (bkzImage cfg) a b := by
  unfold fixedSpaceBits inputBytes outputBytes
  have hi : inputLimbs p ≤ inputLimbs maxDim := inputLimbs_mono_p hp
  have ho : outputLimbs p a b ≤ outputLimbs maxDim a b := outputLimbs_mono_p hp
  have hk : k ≤ maxDim := hkp.trans hp
  have h1 : k * k ≤ maxDim * maxDim := Nat.mul_le_mul hk hk
  have h2 : k * k * inputLimbs p ≤ maxDim * maxDim * inputLimbs maxDim := Nat.mul_le_mul h1 hi
  have h3 : k * outputLimbs p a b ≤ maxDim * outputLimbs maxDim a b := Nat.mul_le_mul hk ho
  rw [Nat.mul_assoc 8 k, Nat.mul_assoc 8 maxDim]
  omega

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
  refine ⟨by rw [bkzImage_byteSize_eq]; cases cfg.w3Mode <;> decide, hf.1, ?_⟩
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
    (s : State) (h29 : s.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b))
    (h30 : s.getReg .x30 = BitVec.ofNat 64 k)
    (hdest : s.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k))
    (hdim : s.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k) :
    CellIo64.Loops.OutputData CellImage64.image (some (tightRegions p k a b)) s
      (bkzHeap p k a b) (riscvDimensionOutputBase p k) k (outputLimbs p a b) := by
  have hp1024 : p ≤ 1024 := hp.trans hs.maxDim_le
  have hk1024 : k ≤ 1024 := hkp.trans hp1024
  have hf := hs.layout_facts hkp hp
  have hout_pos : 0 < outputLimbs p a b := outputLimbs_pos p a b
  have hout_le : outputLimbs p a b ≤ 9 := (outputLimbs_mono_p hp).trans hs.outLimbs_le
  have hgeom : bkzHeap p k a b = riscvDimensionOutputBase p k + 8 * (k * outputLimbs p a b) := by
    unfold bkzHeap outputBytes; ring
  have hbase_al : riscvDimensionOutputBase p k % 8 = 0 := CellAbi64.output_aligned p k
  refine ⟨hk1024, h29, h30, hdest, hdim, hf.2.2.2.2, hout_pos, hout_le, hgeom, hs.tight_ports hkp hp, ?_, ?_⟩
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
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega

theorem bkz_loaded_stores {maxDim S a b : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b) {p k : Nat} (basis : Basis k)
    (hkp : k ≤ p) (hp : p ≤ maxDim) (hinput : RiscvDimensionInput p basis) :
    Initializer64.StoresBasis
      (CellPlan64.project (CellStartup64.loadedValues
        (riscvDimensionInitial p (bkzImage cfg) basis S a b) DIMENSION_INPUT_BASE k (inputLimbs p)))
      (bkzFromBasis basis) := by
  have hp1024 : p ≤ 1024 := hp.trans hs.maxDim_le
  have hk1024 : k ≤ 1024 := hkp.trans hp1024
  rw [show bkzFromBasis basis = LLLInputBasis.fromBasis basis from rfl]
  refine CellIo64.inputRows_encoded_stores
    (riscvDimensionInitial p (bkzImage cfg) basis S a b) DIMENSION_INPUT_BASE (inputLimbs p)
    CellStartup64.initialValues hk1024 _ ?_ (CellAbi64.widths p hp1024).1 ?_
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

private theorem bkzWord_outside_tightRegions {p k a b : Nat} (cfg : BkzConfig)
    (w : BkzWord) (hw : w.placed cfg) (hspace : bkzHeap p k a b + totalScratchBytes cfg ≤ 2 ^ 64) :
    OutsideRegions (tightRegions p k a b) (w.address cfg (bkzHeap p k a b)) := by
  have hnat := w.address_nat cfg (bkzHeap p k a b) hw hspace
  have hwb := w.bounds cfg hw
  apply tightRegions_outside_above
  change bkzHeap p k a b + scratchBytes ≤ (w.address cfg (bkzHeap p k a b)).toNat
  rw [hnat]; omega

private theorem bkzCell_word_outside_tightRegions {p k a b : Nat} (cfg : BkzConfig)
    (bc : BkzCell) (hp : bc.placed cfg) (i : Nat) (hi : i < 2 + bc.kind.capacity cfg)
    (hspace : bkzHeap p k a b + totalScratchBytes cfg ≤ 2 ^ 64) :
    OutsideRegions (tightRegions p k a b) (bc.wordAddress cfg (bkzHeap p k a b) i) := by
  have hnat := bc.word_nat cfg (bkzHeap p k a b) hp hspace i (by omega)
  have hbb := bc.bounds cfg hp
  apply tightRegions_outside_above
  change bkzHeap p k a b + scratchBytes ≤ (bc.wordAddress cfg (bkzHeap p k a b) i).toNat
  rw [hnat]; omega

private theorem readWords_eq_of_mem_eq {s t : State} (ptr : Word) :
    ∀ n, (∀ i < n, t.getMem (Digit32MemorySplice.atOffset ptr i) = s.getMem (Digit32MemorySplice.atOffset ptr i)) →
      t.readWords ptr n = s.readWords ptr n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [MachineState.readWords, List.cons.injEq]
    have h0 : t.getMem ptr = s.getMem ptr := by
      have := h 0 (Nat.zero_lt_succ n)
      simpa [Digit32MemorySplice.atOffset] using this
    refine ⟨h0, readWords_eq_of_mem_eq (ptr + 8) n fun i hi => ?_⟩
    have hi' := h (i + 1) (by omega)
    have haddr : Digit32MemorySplice.atOffset (ptr + 8) i = Digit32MemorySplice.atOffset ptr (i + 1) := by
      rw [Digit32MemorySplice.atOffset, Digit32MemorySplice.atOffset, BitVec.add_assoc]
      change ptr + (BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * i)) = ptr + BitVec.ofNat 64 (8 * (i + 1))
      rw [← BitVec.ofNat_add]
      exact congrArg (ptr + ·) (congrArg (BitVec.ofNat 64) (by omega))
    rwa [haddr]

private theorem digit32Cell_preserved_of_words_eq {cfg : BkzConfig} {heap : Nat} {s t : State}
    (bc : BkzCell) (hp : bc.placed cfg)
    (hwords : ∀ i < 2 + bc.kind.capacity cfg, t.getMem (bc.wordAddress cfg heap i) = s.getMem (bc.wordAddress cfg heap i))
    (hval : Digit32Cell.Valid s ((AnyCell.bkz bc).pointer cfg heap) (bc.kind.capacity cfg)) :
    Digit32Cell.Valid t ((AnyCell.bkz bc).pointer cfg heap) (bc.kind.capacity cfg) ∧
    Digit32Cell.value t ((AnyCell.bkz bc).pointer cfg heap) =
      Digit32Cell.value s ((AnyCell.bkz bc).pointer cfg heap) := by
  have hlenMem : t.getMem (bc.pointer cfg heap - 16) = s.getMem (bc.pointer cfg heap - 16) := by
    have h0 := hwords 0 (by omega)
    have ha : bc.wordAddress cfg heap 0 = bc.pointer cfg heap - 16 := by
      rw [← bc.word_header cfg heap 0]; simp [Digit32MemorySplice.atOffset]
    rwa [ha] at h0
  have hsignMem : t.getMem (bc.pointer cfg heap - 8) = s.getMem (bc.pointer cfg heap - 8) := by
    have h1 := hwords 1 (by omega)
    have ha : bc.wordAddress cfg heap 1 = bc.pointer cfg heap - 8 := by
      rw [← bc.word_header cfg heap 1, bc.header_pointer, BkzCell.pointer, Digit32MemorySplice.atOffset,
        BitVec.ofNat_add (n := 64) (heap + bc.offset cfg) 16]
      bv_omega
    rwa [ha] at h1
  have hlenEq : Digit32Cell.usedLength t (bc.pointer cfg heap) = Digit32Cell.usedLength s (bc.pointer cfg heap) := by
    unfold Digit32Cell.usedLength; rw [hlenMem]
  have hsignEq : Digit32Cell.sign t (bc.pointer cfg heap) = Digit32Cell.sign s (bc.pointer cfg heap) := by
    unfold Digit32Cell.sign; rw [hsignMem]
  have hwordsEq : Digit32Cell.words t (bc.pointer cfg heap) = Digit32Cell.words s (bc.pointer cfg heap) := by
    unfold Digit32Cell.words
    rw [hlenEq]
    apply readWords_eq_of_mem_eq
    intro i hi
    have hlt : i < bc.kind.capacity cfg := lt_of_lt_of_le hi hval.fits
    have hdi := hwords (i + 2) (by omega)
    rwa [← bc.word_digit cfg heap i] at hdi
  change Digit32Cell.Valid t (bc.pointer cfg heap) (bc.kind.capacity cfg) ∧
    Digit32Cell.value t (bc.pointer cfg heap) = Digit32Cell.value s (bc.pointer cfg heap)
  refine ⟨⟨by rw [hlenEq]; exact hval.positive, by rw [hlenEq]; exact hval.fits,
    by rw [hwordsEq]; exact hval.digits, by rw [hwordsEq]; exact hval.canonical,
    by rw [hsignMem]; exact hval.signBit⟩, ?_⟩
  unfold Digit32Cell.value; rw [hsignEq, hwordsEq]

private theorem init_add_native_le_coreBudget :
    CapacityBudget.initCap + CellOuter64.nativeBudget + 1000 ≤ CellRiscv64.coreBudget := by
  unfold CellRiscv64.coreBudget; omega

/-- Transported LLL re-entry (`REENTRY_INIT_IDX = 337 → 2989 → 3562 → IDX_W2_ENTRY = 5398`):
preserves ALL `BkzWord`s (`persist[0..7]`) AND ALL `BkzCell`s (`bkzC[0]`, `bkzC[1]`) via `transport_core`! -/
private theorem w2g_reenter_lll_at {maxDim S a b p k : Nat} {cfg : BkzConfig}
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
      (∀ bc : BkzCell, bc.placed cfg → ∀ i < 2 + bc.kind.capacity cfg,
        t.getMem (bc.wordAddress cfg (bkzHeap p k a b) i) = s0.getMem (bc.wordAddress cfg (bkzHeap p k a b) i)) ∧
      t.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧
      t.getReg .x30 = BitVec.ofNat 64 k ∧
      t.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
      t.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k ∧
      CellLovasz64.Constants baseCells' ∧ baseCells' constantOne = 1 ∧
      sState.b = Hex.lllNative bIn (99 / 100) (by norm_num) (by norm_num) hk1 ∧
      TargetBounds.Boundary sState ∧
      Hex.isLLLReduced sState.b (99 / 100) (1 / 2) ∧
      Controller64.NativeView (CellPlan64.project baseCells') sState := by
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hf := hs.layout_facts hkp hp
  have hports := hs.tight_ports hkp hp
  have hsub := hs.tightRegions_sub hkp hp
  obtain ⟨⟨s1, st1, cy1, hInit⟩, hView1⟩ :=
    CellInitExecution64.initializer_native_at (some (tightRegions p k a b)) s0 (bkzHeap p k a b)
      hk1024 hpc h29 hdim baseCells hReal hf.2.2.2.2 hports bIn hbound hind hstored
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
      hk1 hk1024 hbound hind hView1 hConst1 hInit.pc h1_29 h1_30 h1_dim hInit.realizes hf.2.2.2.2 hports
  have hnotTrap : ¬ OutputTrap s2 := by
    intro ht; have hpc2 := hOuter.pc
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
  have hm24 : s4.mem = s2.mem := hm34.trans hm23
  obtain ⟨passes, swaps, sState, hCounted, hView2, hConst2⟩ := hOuter.invariant
  have hC1_2 : (CellController64.run initCells k 1 80514847742).1 constantOne = 1 :=
    (controller_run_one initCells k 1 80514847742).trans hC1_1
  have hInitB := CapacityBudget.init_bounds k hk1024
  have hst1 := hInit.steps_bound.trans hInitB.1
  have hcy1 := hInit.cycles_bound.trans hInitB.2
  have hst2 := hOuter.steps_bound
  have hcy2 := hOuter.cycles_bound
  refine ⟨s4, st1 + st2 + 2, cy1 + cy2 + 2, (CellController64.run initCells k 1 80514847742).1, sState,
    (hTrCps.trans hcP).trans hcT, by omega, by omega, hpc4,
    CellHeap64.realizes_of_memory hOuter.realizes hm24,
    fun w hw => (congrFun hm24 _).trans ((hTrFrame _ (bkzWord_outside_tightRegions cfg w hw hf.2.2.2.1)).trans (hWords w hw)),
    fun bc hbc i hi => (congrFun hm24 _).trans (hTrFrame _ (bkzCell_word_outside_tightRegions cfg bc hbc i hi hf.2.2.2.1)),
    (hr4 .x29).trans ((hr3 .x29).trans hOuter.global),
    (hr4 .x30).trans ((hr3 .x30).trans hOuter.dimension),
    (congrFun hm24 _).trans ((hOuter.controls 1 (by simp)).trans h1_dest),
    (congrFun hm24 _).trans ((hOuter.controls 2 (by simp)).trans h1_dim),
    hConst2, hC1_2,
    countedReachable_done_eq_lllNative hk1 hind hCounted,
    TargetBounds.reachable_boundary hk1024 hk1024 hbound hind hCounted.reachable,
    CellOuter64.native_reduced bIn sState passes swaps hk1024 hbound hind hCounted, hView2⟩

/-! ## Section 3: Exact Cycle Budget Formulas (Hadamard–Lovász `hlLimbsAt` + Tail-Split) -/

def insertCyclesCap (cfg : BkzConfig) : Nat :=
  cfg.beta * (cfg.maxDim * 363 + 62) + cfg.beta * (122 * (cfg.maxDim * 3875 + 150) + 40) + 40

def stageAStepCap (cfg : BkzConfig) (maxDim node1 pos : Nat) : Nat :=
  enumCyclesBoundOf cfg (hlLimbsAt maxDim (min (pos + 40) maxDim)) node1 +
    insertCyclesCap cfg + CellRiscv64.coreBudget + 200

def innerStepCap (cfg : BkzConfig) (node1 : Nat) : Nat :=
  enumCyclesBoundOf cfg (detLimbBound cfg) node1 +
    insertCyclesCap cfg + CellRiscv64.coreBudget + 64 * detLimbBound cfg + 1000

def trimCheckCap (cfg : BkzConfig) : Nat :=
  28 * (detLimbBound cfg) ^ 2 + 120 * detLimbBound cfg + 600

def innerResetPhaseCap (cfg : BkzConfig) (maxDim node1 : Nat) : Nat :=
  (resetFuelMax maxDim + 1) * (4 * (cfg.beta * innerStepCap cfg node1 + 60)) + trimCheckCap cfg

def stageBPosCap (cfg : BkzConfig) (maxDim node1 node2 node2Tail pos : Nat) : Nat :=
  if min (pos + cfg.beta) maxDim - pos ≤ 40 then
    enumCyclesBoundOf cfg (hlLimbsAt maxDim (min (pos + cfg.beta) maxDim)) node1 +
      insertCyclesCap cfg + CellRiscv64.coreBudget + 200
  else
    (cfg.beta - 40) * innerResetPhaseCap cfg maxDim node1 +
      enumCyclesBoundOf cfg (hlLimbsAt maxDim (min (pos + cfg.beta) maxDim))
        (if pos + cfg.beta ≤ maxDim then node2 else node2Tail) +
      insertCyclesCap cfg + CellRiscv64.coreBudget + 300

def stageATourCap (cfg : BkzConfig) (maxDim node1 : Nat) : Nat :=
  (∑ pos ∈ Finset.range (maxDim - 1), stageAStepCap cfg maxDim node1 pos) + 100

def stageBTourCap (cfg : BkzConfig) (maxDim node1 node2 node2Tail : Nat) : Nat :=
  (∑ pos ∈ Finset.range (maxDim - 1), stageBPosCap cfg maxDim node1 node2 node2Tail pos) + 100

def w2gTotalCyclesCap (cfg : BkzConfig) (maxDim node1 node2 node2Tail : Nat) : Nat :=
  CellRiscv64.coreBudget + 400000 +
    cfg.tours1 * stageATourCap cfg maxDim node1 +
    (cfg.tours - cfg.tours1) * stageBTourCap cfg maxDim node1 node2 node2Tail

private theorem hlLimbsAt_mono_stop {maxDim s₁ s₂ : Nat} (h12 : s₁ ≤ s₂) (h2m : s₂ ≤ maxDim) :
    hlLimbsAt maxDim s₁ ≤ hlLimbsAt maxDim s₂ := by
  unfold hlLimbsAt; dsimp only
  refine min_le_min (Nat.add_le_add_right (Nat.div_le_div_right (c := 32) (Nat.mul_le_mul_left 1098 h12)) 1) ?_
  let bits := riscvDimensionEntryBits maxDim
  let base := 2 * bits + (maxDim.log2 + 1)
  have hbits : 16 ≤ bits := by unfold bits riscvDimensionEntryBits BASIS_ROUNDING_BITS; omega
  have hbase : 32 ≤ base := by dsimp [base]; omega
  have h1 : s₁ * base + (5 * s₁ * (maxDim - s₁) + 22) / 23 ≤ s₂ * base + (5 * s₂ * (maxDim - s₂) + 22) / 23 := by
    have hdiff_nat : 5 * s₁ * (maxDim - s₁) ≤ 5 * s₂ * (maxDim - s₂) + 23 * ((s₂ - s₁) * base) := by
      rw [Nat.mul_assoc 5 s₁, Nat.mul_assoc 5 s₂]
      by_cases hle : s₁ * (maxDim - s₁) ≤ s₂ * (maxDim - s₂)
      · exact (Nat.mul_le_mul_left 5 hle).trans (Nat.le_add_right _ _)
      · have hsub : s₁ * (maxDim - s₁) ≤ s₂ * (maxDim - s₂) + (s₂ - s₁) * maxDim := by
          have hs1_le : s₁ * s₁ ≤ s₁ * maxDim := Nat.mul_le_mul_left s₁ (h12.trans h2m)
          have h1 : s₁ * (maxDim - s₁) + s₁ * s₁ = s₁ * maxDim := by
            rw [Nat.mul_sub_left_distrib, Nat.sub_add_cancel hs1_le]
          have h2 : s₂ * (maxDim - s₂) + s₂ * s₂ = s₂ * maxDim := by
            rw [Nat.mul_sub_left_distrib, Nat.sub_add_cancel (Nat.mul_le_mul_left s₂ h2m)]
          have h3 : s₁ * maxDim + (s₂ - s₁) * maxDim = s₂ * maxDim := by
            rw [← Nat.add_mul, Nat.add_sub_of_le h12]
          have hsq_diff : s₂ * s₂ ≤ s₁ * s₁ + 2 * ((s₂ - s₁) * maxDim) := by
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
            rw [Nat.add_sub_cancel_left]
            have h2m' : s₁ + (s₁ + d) ≤ 2 * maxDim := by omega
            calc (s₁ + d) * (s₁ + d)
                = s₁ * s₁ + d * (s₁ + (s₁ + d)) := by ring
              _ ≤ s₁ * s₁ + d * (2 * maxDim) := Nat.add_le_add_left (Nat.mul_le_mul_left d h2m') _
              _ = s₁ * s₁ + 2 * (d * maxDim) := by ring
          omega
        have h_bm : 5 * maxDim ≤ 23 * base := by
          have hq : maxDim ≤ 4 * (maxDim ⌈/⌉ BASIS_DIMENSION_DIVISOR) :=
            (gc_mul_ceilDiv (by decide : 0 < BASIS_DIMENSION_DIVISOR)).le_u_l maxDim
          have hb : maxDim ≤ 4 * bits := by unfold bits riscvDimensionEntryBits BASIS_ROUNDING_BITS; omega
          have h2b : 2 * bits ≤ base := by dsimp [base]; omega
          omega
        calc 5 * (s₁ * (maxDim - s₁))
            ≤ 5 * (s₂ * (maxDim - s₂) + (s₂ - s₁) * maxDim) := Nat.mul_le_mul_left 5 hsub
          _ = 5 * (s₂ * (maxDim - s₂)) + (s₂ - s₁) * (5 * maxDim) := by ring
          _ ≤ 5 * (s₂ * (maxDim - s₂)) + (s₂ - s₁) * (23 * base) := Nat.add_le_add_left (Nat.mul_le_mul_left _ h_bm) _
          _ = 5 * (s₂ * (maxDim - s₂)) + 23 * ((s₂ - s₁) * base) := by ring
    have hdiv := Nat.div_le_div_right (c := 23) (show 5 * s₁ * (maxDim - s₁) + 22 ≤ 5 * s₂ * (maxDim - s₂) + 22 + 23 * ((s₂ - s₁) * base) by omega)
    rw [Nat.add_mul_div_left _ _ (by decide : 0 < 23)] at hdiv
    have hsb : s₁ * base + (s₂ - s₁) * base = s₂ * base := by rw [← Nat.add_mul, Nat.add_sub_of_le h12]
    omega
  exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.add_le_add_right h1 1)) 1

private theorem enumCyclesBoundOf_mono_L {cfg : BkzConfig} {L₁ L₂ nodeUB : Nat} (h : L₁ ≤ L₂) :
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
  have h13 : blk13CyclesBound L₁ ≤ blk13CyclesBound L₂ := by unfold blk13CyclesBound; omega
  have h14 : blk14CyclesBound L₁ ≤ blk14CyclesBound L₂ := by unfold blk14CyclesBound; omega
  gcongr

private theorem enumCyclesBoundOf_mono_node {cfg : BkzConfig} {L n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    enumCyclesBoundOf cfg L n₁ ≤ enumCyclesBoundOf cfg L n₂ := by
  unfold enumCyclesBoundOf; gcongr

private theorem insertCap_ge {cfg : BkzConfig} {k s : Nat} (hk : k ≤ cfg.maxDim) (hs : s ≤ cfg.beta) :
    s * (k * 363 + 62) + (s - 1) * (122 * (k * 3875 + 150) + 40) + 35 ≤ insertCyclesCap cfg := by
  unfold insertCyclesCap
  have h1 : s * (k * 363 + 62) ≤ cfg.beta * (cfg.maxDim * 363 + 62) :=
    Nat.mul_le_mul hs (Nat.add_le_add_right (Nat.mul_le_mul_right 363 hk) 62)
  have h2 : (s - 1) * (122 * (k * 3875 + 150) + 40) ≤ cfg.beta * (122 * (cfg.maxDim * 3875 + 150) + 40) :=
    Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left 122 (Nat.add_le_add_right (Nat.mul_le_mul_right 3875 hk) 150)) 40)
  omega

private theorem hlLimbs_le_det {maxDim stop : Nat} {cfg : BkzConfig}
    (hstop : stop ≤ maxDim) (hdim : maxDim ≤ cfg.maxDim) :
    hlLimbsAt maxDim stop ≤ detLimbBound cfg := by
  have h1 := hlLimbsAt_le_detLimbBound maxDim stop hstop
  unfold detLimbBound
  have h2 := Nat.div_le_div_right (c := 32) (Nat.mul_le_mul_left 1098 hdim)
  omega

private theorem det_natAbs_lt_full {cfg : BkzConfig} {k : Nat} (hk : k ≤ cfg.maxDim)
    {sState : Hex.Internal.LLLState k k} (hBound : TargetBounds.Boundary sState)
    (j : Fin (k + 1)) :
    ((sState.d.get j : Int)).natAbs < 2 ^ (32 * detLimbBound cfg) := by
  have hdet := hBound.determinant j
  have hpos : (0 : Int) < (sState.d.get j : Int) := by simpa [LLLBounds.D] using hdet.1
  have hle : (sState.d.get j : Int) ≤ (2 : Int) ^ (1098 * j.val) := by simpa [LLLBounds.D] using hdet.2
  have hlt : (sState.d.get j : Int) < (2 : Int) ^ (32 * detLimbBound cfg) :=
    lt_of_le_of_lt hle (two_pow_1098_lt_limb (by omega))
  exact natAbs_lt_two_pow_of_pos_lt hpos hlt

/-! ## Section 4: Wave-2B Global Coroutine State-Machine Invariants & Execution -/

/-- Outer loop invariant at `IDX_W2_OUTER_LOOP = 5445` (`mode = 1`). -/
structure OuterInv {maxDim S a b p k : Nat} (cfg : BkzConfig)
    (basis : Basis k) (outerTour outerPos : Nat) (outerChanged : Bool)
    (bMat : Hex.Matrix Int k k) (s : State) (baseCells : Cell → Int) (words : BkzWord → Word) : Prop where
  pc : s.pc = pcAt IDX_W2_OUTER_LOOP
  reg29 : s.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b)
  reg30 : s.getReg .x30 = BitVec.ofNat 64 k
  slotDest : s.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k)
  slotDim : s.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k
  baseReal : CellHeap64.Realizes s (bkzHeap p k a b) baseCells
  wordVal : ∀ w : BkzWord, w.placed cfg → s.getMem (w.address cfg (bkzHeap p k a b)) = words w
  pMode : words ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 1
  pTour : words ⟨.persist, PERSIST_TOUR⟩ = BitVec.ofNat 64 outerTour
  pPos : words ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 outerPos
  pChanged : words ⟨.persist, PERSIST_CHANGED⟩ = BitVec.ofNat 64 (if outerChanged then 1 else 0)
  consts : CellLovasz64.Constants baseCells
  constOne : baseCells constantOne = 1
  nativeState : ∃ sState : Hex.Internal.LLLState k k,
    sState.b = bMat ∧ TargetBounds.Boundary sState ∧
    Hex.isLLLReduced bMat (99 / 100) (1 / 2) ∧
    Controller64.NativeView (CellPlan64.project baseCells) sState
  memLattice : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bMat v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v
  fullDet : Hex.GramSchmidt.Int.gramDet bMat k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl

/-- Inner Stage-1 `BKZ-40` loop invariant at `IDX_W2_INNER_LOOP = 5508` (`mode = 2`) on `[outerPos, activeM)`. -/
structure InnerInv {maxDim S a b p k : Nat} (cfg : BkzConfig)
    (basis : Basis k) (bOrig : Hex.Matrix Int k k)
    (outerTour outerPos stopOrig activeM innerTour innerPos : Nat) (outerChanged innerChanged : Bool)
    (bMat : Hex.Matrix Int k k) (s : State) (baseCells : Cell → Int) (words : BkzWord → Word) : Prop where
  pc : s.pc = pcAt IDX_W2_INNER_LOOP
  reg29 : s.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b)
  reg30 : s.getReg .x30 = BitVec.ofNat 64 k
  slotDest : s.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k)
  slotDim : s.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k
  baseReal : CellHeap64.Realizes s (bkzHeap p k a b) baseCells
  wordVal : ∀ w : BkzWord, w.placed cfg → s.getMem (w.address cfg (bkzHeap p k a b)) = words w
  pMode : words ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 2
  pTour : words ⟨.persist, PERSIST_TOUR⟩ = BitVec.ofNat 64 outerTour
  pPos : words ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 outerPos
  pChanged : words ⟨.persist, PERSIST_CHANGED⟩ = BitVec.ofNat 64 (if outerChanged then 1 else 0)
  pM : words ⟨.persist, PERSIST_INNER_M⟩ = BitVec.ofNat 64 activeM
  pITour : words ⟨.persist, PERSIST_INNER_TOUR⟩ = BitVec.ofNat 64 innerTour
  pIPos : words ⟨.persist, PERSIST_INNER_POS⟩ = BitVec.ofNat 64 innerPos
  pIChanged : words ⟨.persist, PERSIST_INNER_CHANGED⟩ = BitVec.ofNat 64 (if innerChanged then 1 else 0)
  consts : CellLovasz64.Constants baseCells
  constOne : baseCells constantOne = 1
  nativeState : ∃ sState : Hex.Internal.LLLState k k,
    sState.b = bMat ∧ TargetBounds.Boundary sState ∧
    Hex.isLLLReduced bMat (99 / 100) (1 / 2) ∧
    Controller64.NativeView (CellPlan64.project baseCells) sState
  memLattice : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bMat v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v
  fullDet : Hex.GramSchmidt.Int.gramDet bMat k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl
  goodBlock : GoodBlockInv bOrig bMat outerPos stopOrig activeM

/-- Helper: execute `bkz_insert_only_at` cleanly for any `zBest` satisfying `< 2 ^ 544` entry bound. -/
private theorem exec_insert_only_common {maxDim S a b p k pos stop : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b) (hβ64 : cfg.beta ≤ 64) (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hpos : pos < stop) (hstop : stop ≤ k) (hlen : stop - pos ≤ cfg.beta)
    (bMat : Hex.Matrix Int k k) (zBest : Fin (stop - pos) → Int)
    (hz51 : ∀ u : Fin (stop - pos), |zBest u| < (2 : Int) ^ 51)
    (hB0Fit : ∃ B0 : Nat,
      (∀ u : Fin (stop - pos), InsertExecution.RowEntryLe bMat ⟨pos + u.val, by omega⟩ B0) ∧
      max 1 (InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs zBest) (stop - pos)) * B0 < 2 ^ 544)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (hBas : ∀ i j : Fin k, baseCells (CellStaging64.basis i.val j.val) = (bMat.row i)[j])
    (hBestZ : ∀ u : Fin (stop - pos), words ⟨.bkzBestZ, u.val⟩ = BitVec.ofInt 64 (zBest u))
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_INSERT_COPY_NEG)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b))
    (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hdim : s0.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k)
    (hPos : s0.getMem (slotAddress (bkzHeap p k a b) SLOT_POS) = BitVec.ofNat 64 pos)
    (hS : s0.getMem (slotAddress (bkzHeap p k a b) SLOT_S) = BitVec.ofNat 64 (stop - pos))
    (hReal : CellHeap64.Realizes s0 (bkzHeap p k a b) baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg (bkzHeap p k a b)) = words w) :
    let bIns := euclideanInsert bMat pos stop zBest
    ∃ (t : State) (steps cycles : Nat) (baseCells' : Cell → Int) (words' : BkzWord → Word),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
      steps ≤ insertCyclesCap cfg ∧ cycles ≤ insertCyclesCap cfg ∧
      t.pc = pcAt IDX_REENTER_LLL ∧
      CellHeap64.Realizes t (bkzHeap p k a b) baseCells' ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg (bkzHeap p k a b)) = words' w) ∧
      Initializer64.StoresBasis (CellPlan64.project baseCells') bIns ∧
      (∀ c : Cell, c.kind ≠ .basis → c.kind ≠ .wide → baseCells' c = baseCells c) ∧
      (∀ w : BkzWord, w.kind = .persist → words' w = words w) ∧
      (∀ slot < 54, t.getMem (slotAddress (bkzHeap p k a b) slot) = s0.getMem (slotAddress (bkzHeap p k a b) slot)) ∧
      t.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧
      t.getReg .x30 = BitVec.ofNat 64 k := by
  dsimp only
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hk_cfg : k ≤ cfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have hβ64 : cfg.beta ≤ 1024 := le_trans hs.cfg_valid.2.2.2.1 hs.cfg_valid.2.1
  obtain ⟨B0, hB0, hFit544⟩ := hB0Fit
  have hFit19 : max 1 (InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs zBest) (stop - pos)) * B0 < 2 ^ (32 * 19) :=
    lt_trans hFit544 (by decide)
  have hSumBound : InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs zBest) (stop - pos) < 2 ^ 60 := by
    have hzNat : ∀ u : Fin (stop - pos), InsertExecution.zAbs zBest u ≤ 2 ^ 51 := fun u => by
      unfold InsertExecution.zAbs; have h := hz51 u; rw [Int.abs_eq_natAbs] at h; exact_mod_cast h.le
    have h1 := sweepSum_le_mul (InsertExecution.zAbs zBest) hzNat (stop - pos) le_rfl
    have h2 : stop - pos ≤ 256 := by omega
    have h3 : (stop - pos) * 2 ^ 51 ≤ 256 * 2 ^ 51 := Nat.mul_le_mul_right _ h2
    omega
  have ⟨hFuelCap, hFuelTerm⟩ := pairFuel_cap_and_term (k := k) zBest hSumBound
  obtain ⟨t, st, cy, baseCells', words', hc, hst, hcy, hpc, hReal', hWords', hBas', hCFr, hPFr, hSl54, h29', h30'⟩ :=
    InsertExecution.bkz_insert_only_at (pairCap := 122) hs.cfg_valid hk1 hk1024 (by omega) hlen (by omega)
      bMat zBest pairFuel hB0 hFit19 hSumBound hFuelCap hFuelTerm hBas hBestZ (bkzBlockSlices cfg)
      s0 hpc0 h29 h30 hdim hPos hS hReal hWords (hs.access hkp hp)
  have hbIns_eq : InsertExecution.euclidInsert pairFuel bMat pos (pos + (stop - pos)) (fun u => zBest ⟨u.val, by omega⟩) =
      euclideanInsert bMat pos stop zBest := by
    rw [euclidInsert_eq_euclideanInsert]
    have hgen : ∀ (stop' : Nat) (heq : stop' = stop) (z' : Fin (stop' - pos) → Int)
        (hz' : ∀ u : Fin (stop' - pos), z' u = zBest ⟨u.val, by omega⟩),
        euclideanInsert bMat pos stop' z' = euclideanInsert bMat pos stop zBest := by
      intro stop' heq z' hz'; subst heq; have : z' = zBest := funext fun u => hz' u; subst this; rfl
    exact hgen (pos + (stop - pos)) (by omega) _ (fun _ => rfl)
  have hst_le_cy : (stop - pos) * (k * 359 + 62) + (stop - pos - 1) * (122 * (k * 3865 + 140) + 40) + 35 ≤
      (stop - pos) * (k * 363 + 62) + (stop - pos - 1) * (122 * (k * 3875 + 150) + 40) + 35 := by
    gcongr <;> omega
  have hCap := insertCap_ge hk_cfg hlen
  refine ⟨t, st, cy, baseCells', words', hc, by omega, by omega, hpc, hReal', hWords', ?_, hCFr, hPFr, hSl54, h29', h30'⟩
  intro i j
  change baseCells' (CellStaging64.basis i.val j.val) = ((euclideanInsert bMat pos stop zBest).row i)[j]
  rw [hBas' i j, hbIns_eq]

/-! ### Stage-A (`BKZ-40`) Position Step & Full Tour -/

private theorem w2g_stageA_posStep_at {maxDim S a b p k outerTour outerPos : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b) (hw3 : cfg.w3Mode = false) (hβ40 : 40 ≤ cfg.beta) (hβ64 : cfg.beta ≤ 64)
    (ht1_lt : cfg.tours1 < 2 ^ 33) (htour_lt : outerTour < cfg.tours1)
    (ch1 : ChernoffSpec 40)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim) (hpos : outerPos + 1 < k)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (hpost40 : postInsertBoundCheck99Geom p k 40 (2 ^ 544) = true)
    (outerChanged : Bool) (bMat : Hex.Matrix Int k k)
    (s0 : State) (baseCells0 : Cell → Int) (words0 : BkzWord → Word)
    (inv0 : OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis outerTour outerPos outerChanged bMat s0 baseCells0 words0) :
    ∃ (bNext : Hex.Matrix Int k k) (improved : Bool) (t : State) (steps cycles : Nat)
      (baseCells' : Cell → Int) (words' : BkzWord → Word),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
      steps ≤ stageAStepCap cfg maxDim ch1.nodeUB outerPos ∧
      cycles ≤ stageAStepCap cfg maxDim ch1.nodeUB outerPos ∧
      GenBkzStepRel (by omega : 1 ≤ k) (by omega : 2 ≤ 40) outerPos hpos bMat bNext ∧
      (improved = false → bNext = bMat) ∧
      OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis outerTour (outerPos + 1) (outerChanged || improved) bNext t baseCells' words' := by
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hk_cfg : k ≤ cfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have acc := hs.access hkp hp
  let stop := min (outerPos + 40) k
  have hstop_le : stop ≤ k := Nat.min_le_right _ _
  have hstop_max : stop ≤ min (outerPos + 40) maxDim := by dsimp [stop]; omega
  let L := hlLimbsAt maxDim stop
  have hL_mono := hlLimbsAt_mono_stop hstop_max (Nat.min_le_right _ _)
  have henum_mono := enumCyclesBoundOf_mono_L (cfg := cfg) (nodeUB := ch1.nodeUB) hL_mono
  obtain ⟨sState, hbMat, hBound, hRed, hView⟩ := inv0.nativeState
  -- Block 26: `outerPos < k - 1 ∧ outerTour < cfg.tours1 → IDX_COMPUTE_WEIGHTS`
  obtain ⟨s1, bs1, hc1, hbs1, hpc1, hReal1, hWords1, h1_slots, hsl01, h1_29, h1_30⟩ :=
    blk26_w2OuterLoop_at hs.cfg_valid hk2 hk1024 (by omega) (by omega) ht1_lt inv0.pTour inv0.pPos
      s0 inv0.pc inv0.reg29 inv0.reg30 inv0.baseReal inv0.wordVal acc
  rw [ite_eq_left (by omega : outerPos < k - 1), ite_eq_left htour_lt] at hpc1
  obtain ⟨h1_pos, h1_stop, h1_s, h1_f⟩ := h1_slots ⟨by omega, htour_lt⟩
  -- Blocks 3..15: `bkz_enum_at` with `ch1 : ChernoffSpec 40`
  have hdetL : ∀ j : Fin (k + 1), j.val ≤ stop → ((sState.d.get j : Int)).natAbs < 2 ^ (32 * L) :=
    fun j hj => det_natAbs_lt_hlLimbs (by omega) hkp hp hstop_le basis hinput sState hBound
      (by rw [hbMat]; exact hRed) (by rw [hbMat]; exact inv0.fullDet) j hj
  have hctx : EnumCtx cfg L (some (bkzExtRegs cfg p k S a b)) (bkzHeap p k a b) k outerPos stop sState :=
    ⟨hs.cfg_valid, hlLimbsAt_pos maxDim stop, hlLimbs_le_det (hstop_le.trans (hkp.trans hp)) hs.dim_le_cfg,
     hk_cfg, by dsimp [stop]; omega, hstop_le, by dsimp [stop]; omega, hBound, hdetL, by rw [hbMat]; exact hRed, acc⟩
  obtain ⟨found, zBest, s2, st2, cy2, c2, w2, hc2, hst2, hcy2, hpc2, hReal2, hWords2,
      hNonWide2, hPer2, hsl12, h2_29, h2_30, hBestZ2, hzNe, hz51, hOpt2, hLt2, hEqU0⟩ :=
    bkz_enum_at hctx ch1 (by dsimp [stop]; omega) hβ64 hView inv0.constOne s1 hpc1 h1_29 h1_pos h1_stop h1_s h1_f hReal1 hWords1 hw3
  have hst2' := hst2.trans henum_mono
  have hcy2' := hcy2.trans henum_mono
  have h2_dest : s2.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
    (hsl12 1 (by decide)).trans ((hsl01 1 (by decide)).trans inv0.slotDest)
  have h2_dim : s2.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k :=
    (hsl12 2 (by decide)).trans ((hsl01 2 (by decide)).trans inv0.slotDim)
  have h2_p0 : w2 ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 1 := (hPer2 0 (by decide)).trans inv0.pMode
  have h2_p1 : w2 ⟨.persist, PERSIST_TOUR⟩ = BitVec.ofNat 64 outerTour := (hPer2 1 (by decide)).trans inv0.pTour
  have h2_p2 : w2 ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 outerPos := (hPer2 2 (by decide)).trans inv0.pPos
  have h2_p3 : w2 ⟨.persist, PERSIST_CHANGED⟩ = BitVec.ofNat 64 (if outerChanged then 1 else 0) := (hPer2 3 (by decide)).trans inv0.pChanged
  have hofValid : (Hex.Internal.LLLState.ofBasis bMat).Valid := HexLLLTheory.LLLState.ofBasis_valid bMat
  have hnorm_of : ∀ w : Fin (stop - outerPos) → Int,
      blockClearedNorm (Hex.Internal.LLLState.ofBasis bMat) outerPos stop hstop_le w =
        blockClearedNorm sState outerPos stop hstop_le w := fun w =>
    blockClearedNorm_eq_of_valid (Hex.Internal.LLLState.ofBasis bMat) sState hofValid hBound.valid hbMat.symm outerPos stop hstop_le w
  have hcb := init_add_native_le_coreBudget
  cases found with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc2
    obtain ⟨s2t, hc2t, hpc2t, hm2t, hr2t⟩ := blk20_tramp_at (cfg := cfg) (regions := some (bkzExtRegs cfg p k S a b)) s2 hpc2
    obtain ⟨s3, bs3, w3, hc3, hbs3, hpc3, hReal3, hWords3, h3_m1, _, hsl23, h3_29, h3_30⟩ :=
      blk34_w2AfterNoImp_at (innerPos := (w2 ⟨.persist, PERSIST_INNER_POS⟩).toNat)
        hs.cfg_valid hw3 (Or.inl rfl) h2_p0 h2_p2 (by simp) s2t hpc2t ((hr2t .x29).trans h2_29) ((hr2t .x30).trans (h2_30.trans h1_30))
        (CellHeap64.realizes_of_memory hReal2 hm2t) (fun w hw => (congrFun hm2t _).trans (hWords2 w hw)) acc
    simp only [↓reduceIte] at hpc3
    obtain ⟨h3_p2, h3_oth⟩ := h3_m1 rfl
    have hstep : BkzStepRel (by omega : 1 ≤ k) (by omega : 2 ≤ 40) outerPos hpos (99 / 100) (by norm_num) (by norm_num) bMat bMat false :=
      BkzStepRel.no_improve bMat fun w hw => by rw [hnorm_of, hnorm_of, ← hEqU0 rfl]; exact hOpt2 w hw
    have hView2 : Controller64.NativeView (CellPlan64.project c2) sState :=
      ⟨fun i j => (hNonWide2 (CellStaging64.basis i.val j.val) (by simp [CellStaging64.basis])).trans (hView.basis i j),
       fun i j hlt => (hNonWide2 (CellStaging64.nu i.val j.val) (by simp [CellStaging64.nu])).trans (hView.coefficient i j hlt),
       fun i => (hNonWide2 ⟨.determinant, i.val⟩ (by simp)).trans (hView.determinant i)⟩
    refine ⟨bMat, false, s3, _, _, c2, w3, ((hc1.trans hc2).trans hc2t).trans hc3,
      by unfold stageAStepCap; omega, by unfold stageAStepCap; omega,
      genBkzStepRel_of_bkzStepRel (by omega : 40 ≤ 64) hstep (hbMat ▸ hBound.independent), fun _ => rfl,
      ⟨hpc3, h3_29, h3_30, (hsl23 1 (by decide)).trans ((congrFun hm2t _).trans h2_dest),
       (hsl23 2 (by decide)).trans ((congrFun hm2t _).trans h2_dim), hReal3, hWords3,
       (h3_oth 0 (by decide) (by decide)).trans h2_p0, (h3_oth 1 (by decide) (by decide)).trans h2_p1,
       h3_p2, (by simpa [PERSIST_CHANGED] using (h3_oth 3 (by decide) (by decide)).trans h2_p3),
       ⟨(hNonWide2 CellLovasz64.constantThree (by decide)).trans inv0.consts.1,
        (hNonWide2 CellLovasz64.constantFifty (by decide)).trans inv0.consts.2⟩,
       (hNonWide2 constantOne (by decide)).trans inv0.constOne,
       ⟨sState, hbMat, hBound, hRed, hView2⟩, inv0.memLattice, inv0.fullDet⟩⟩
  | true =>
    simp only [↓reduceIte] at hpc2
    have hlt_u0 := hLt2 rfl
    have ⟨hB0Fit, hEntryIns⟩ := postInsert_bound_geom_544 basis hinput sState hBound.valid hBound.independent
      (by rw [hbMat]; exact inv0.memLattice) (hbMat ▸ hRed) outerPos stop (by dsimp [stop]; omega) hstop_le
      (by dsimp [stop]; omega) zBest hzNe hlt_u0.le hpost40
    have hBas2 : ∀ i j : Fin k, c2 (CellStaging64.basis i.val j.val) = (bMat.row i)[j] := fun i j =>
      (hNonWide2 (CellStaging64.basis i.val j.val) (by simp [CellStaging64.basis])).trans (hbMat ▸ hView.basis i j)
    obtain ⟨s3, st3, cy3, c3, w3, hc3, hst3, hcy3, hpc3, hReal3, hWords3, hStored3, hCFr3, hPFr3, hSl3, h3_29, h3_30⟩ :=
      exec_insert_only_common hs hβ64 (by omega) hkp hp (by dsimp [stop]; omega) hstop_le (by dsimp [stop]; omega)
        bMat zBest hz51 (by rw [← hbMat]; exact hB0Fit) hBas2 hBestZ2 s2 hpc2 h2_29 (h2_30.trans h1_30) h2_dim
        ((hsl12 SLOT_POS (by unfold SLOT_POS; omega)).trans h1_pos)
        ((hsl12 SLOT_S (by unfold SLOT_S; omega)).trans h1_s) hReal2 hWords2
    obtain ⟨s3t, hc3t, hpc3t, hm3t, hr3t⟩ := blk19_tramp_at (cfg := cfg) (regions := some (bkzExtRegs cfg p k S a b)) s3 hpc3
    have h3_p0 : w3 ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 1 := (hPFr3 ⟨.persist, 0⟩ rfl).trans h2_p0
    have h3_p1 : w3 ⟨.persist, PERSIST_TOUR⟩ = BitVec.ofNat 64 outerTour := (hPFr3 ⟨.persist, 1⟩ rfl).trans h2_p1
    have h3_p2 : w3 ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 outerPos := (hPFr3 ⟨.persist, 2⟩ rfl).trans h2_p2
    obtain ⟨s4, bs4, w4, hc4, hbs4, hpc4, hReal4, hWords4, h4_p0, h4_p1, h4_p2, h4_p3, hsl34, h4_29, h4_30⟩ :=
      blk33_w2AfterInsert_outer_at hs.cfg_valid hw3 (by omega) h3_p0 h3_p2 s3t hpc3t
        ((hr3t .x29).trans h3_29) ((hr3t .x30).trans h3_30)
        (CellHeap64.realizes_of_memory hReal3 hm3t) (fun w hw => (congrFun hm3t _).trans (hWords3 w hw)) acc
    have h4_dest : s4.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
      (hsl34 1 (by decide)).trans ((congrFun hm3t _).trans ((hSl3 1 (by decide)).trans h2_dest))
    have h4_dim : s4.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k :=
      (hsl34 2 (by decide)).trans ((congrFun hm3t _).trans ((hSl3 2 (by decide)).trans h2_dim))
    have h4_const : CellLovasz64.Constants c3 :=
      ⟨(hCFr3 CellLovasz64.constantThree (by decide) (by decide)).trans ((hNonWide2 CellLovasz64.constantThree (by decide)).trans inv0.consts.1),
       (hCFr3 CellLovasz64.constantFifty (by decide) (by decide)).trans ((hNonWide2 CellLovasz64.constantFifty (by decide)).trans inv0.consts.2)⟩
    have h4_c1 : c3 constantOne = 1 :=
      (hCFr3 constantOne (by decide) (by decide)).trans ((hNonWide2 constantOne (by decide)).trans inv0.constOne)
    let bIns := euclideanInsert bMat outerPos stop zBest
    have hbIns_ind : bIns.independent := euclideanInsert_independent bMat outerPos stop zBest (hbMat ▸ hBound.independent)
    obtain ⟨s5, st5, cy5, c5, sState5, hc5, hst5, hcy5, hpc5, hReal5, hWords5, _, h5_29, h5_30, h5_dest, h5_dim,
        hConst5, hC1_5, h5_b, h5_bound, h5_red, h5_view⟩ :=
      w2g_reenter_lll_at hs (by omega) hkp hp bIns (by dsimp [bIns]; rw [← hbMat]; exact hEntryIns) hbIns_ind
        hStored3 h4_const h4_c1 s4 hpc4 h4_29 h4_30 h4_dest h4_dim hReal4 hWords4
    obtain ⟨s6, bs6, hc6, hbs6, hpc6, hm56, h6_29, h6_30⟩ :=
      blk24_w2Entry_at hs.cfg_valid hw3 (mode := 1) (by decide) h4_p0 s5 hpc5 h5_29 hReal5 hWords5 acc
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hpc6
    let bNext := Hex.lllNative bIns (99 / 100) (by norm_num) (by norm_num) (by omega)
    have hstep : BkzStepRel (by omega : 1 ≤ k) (by omega : 2 ≤ 40) outerPos hpos (99 / 100) (by norm_num) (by norm_num) bMat bNext true :=
      BkzStepRel.improve bMat zBest hzNe (by rw [hnorm_of, hnorm_of]; exact hlt_u0)
        (fun w hw => by rw [hnorm_of, hnorm_of]; exact hOpt2 w hw)
    have hlatNext : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bNext v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v :=
      fun v => (Hex.lllNative_memLattice_iff bIns (99 / 100) (by norm_num) (by norm_num) (by omega) v).trans
        ((euclideanInsert_memLattice_iff bMat outerPos stop zBest v).trans (inv0.memLattice v))
    have hfullNext : Hex.GramSchmidt.Int.gramDet bNext k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl :=
      (lllNative_fullDet bIns (99 / 100) (by norm_num) (by norm_num) (by omega) hbIns_ind).trans
        ((euclideanInsert_fullDet bMat outerPos stop hstop_le zBest).trans inv0.fullDet)
    refine ⟨bNext, true, s6, _, _, c5, w4, (((((hc1.trans hc2).trans hc3).trans hc3t).trans hc4).trans hc5).trans hc6,
      by unfold stageAStepCap; omega, by unfold stageAStepCap; omega,
      genBkzStepRel_of_bkzStepRel (by omega : 40 ≤ 64) hstep (hbMat ▸ hBound.independent), (fun h => by cases h),
      ⟨hpc6, h6_29, h6_30.trans h5_30, (congrFun hm56 _).trans h5_dest, (congrFun hm56 _).trans h5_dim,
       CellHeap64.realizes_of_memory hReal5 hm56, fun w hw => (congrFun hm56 _).trans (hWords5 w hw),
       h4_p0, h4_p1.trans h3_p1, h4_p2, by simpa [PERSIST_CHANGED] using h4_p3,
       hConst5, hC1_5, ⟨sState5, h5_b, h5_bound, by dsimp [bNext]; rw [← h5_b]; exact h5_red, h5_view⟩, hlatNext, hfullNext⟩⟩

private theorem w2g_stageA_tour_at {maxDim S a b p k outerTour : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b) (hw3 : cfg.w3Mode = false) (hβ40 : 40 ≤ cfg.beta) (hβ64 : cfg.beta ≤ 64)
    (ht1_lt : cfg.tours1 < 2 ^ 33) (htour_lt : outerTour < cfg.tours1)
    (ch1 : ChernoffSpec 40)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (hpost40 : postInsertBoundCheck99Geom p k 40 (2 ^ 544) = true)
    (b0 : Hex.Matrix Int k k) (s0 : State) (c0 : Cell → Int) (w0 : BkzWord → Word)
    (inv0 : OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis outerTour 0 false b0 s0 c0 w0) :
    ∃ (bEnd : Hex.Matrix Int k k) (changed : Bool) (t : State) (steps cycles : Nat)
      (cEnd : Cell → Int) (wEnd : BkzWord → Word),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
      steps ≤ (∑ pos ∈ Finset.range (maxDim - 1), stageAStepCap cfg maxDim ch1.nodeUB pos) + 50 ∧
      cycles ≤ (∑ pos ∈ Finset.range (maxDim - 1), stageAStepCap cfg maxDim ch1.nodeUB pos) + 50 ∧
      t.pc = pcAt IDX_W2_OUTER_TOUR_END ∧
      t.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧
      t.getReg .x30 = BitVec.ofNat 64 k ∧
      t.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
      t.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k ∧
      CellHeap64.Realizes t (bkzHeap p k a b) cEnd ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg (bkzHeap p k a b)) = wEnd w) ∧
      wEnd ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 1 ∧
      wEnd ⟨.persist, PERSIST_TOUR⟩ = BitVec.ofNat 64 outerTour ∧
      wEnd ⟨.persist, PERSIST_CHANGED⟩ = BitVec.ofNat 64 (if changed then 1 else 0) ∧
      CellLovasz64.Constants cEnd ∧ cEnd constantOne = 1 ∧
      (∃ sState : Hex.Internal.LLLState k k, sState.b = bEnd ∧ TargetBounds.Boundary sState ∧
        Hex.isLLLReduced bEnd (99 / 100) (1 / 2) ∧ Controller64.NativeView (CellPlan64.project cEnd) sState) ∧
      (∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bEnd v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v) ∧
      Hex.GramSchmidt.Int.gramDet bEnd k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl ∧
      GenBkzTourRel (by omega : 1 ≤ k) (by omega : 2 ≤ 40) b0 bEnd ∧
      (changed = false → bEnd = b0) := by
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hpref : ∀ m (hm : m ≤ k - 1),
      ∃ (bM : Hex.Matrix Int k k) (ch : Bool) (sM : State) (st cy : Nat) (cM : Cell → Int) (wM : BkzWord → Word),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 sM st cy ∧
        st ≤ ∑ pos ∈ Finset.range m, stageAStepCap cfg maxDim ch1.nodeUB pos ∧
        cy ≤ ∑ pos ∈ Finset.range m, stageAStepCap cfg maxDim ch1.nodeUB pos ∧
        GenBkzTourPrefixRel (by omega : 1 ≤ k) (by omega : 2 ≤ 40) m hm b0 bM ∧
        (ch = false → bM = b0) ∧
        OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis outerTour m ch bM sM cM wM := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨b0, false, s0, 0, 0, c0, w0, Cps.refl _ _ _, by simp, by simp, GenBkzTourPrefixRel.zero b0, fun _ => rfl, inv0⟩
    | succ m ih =>
      intro hm
      obtain ⟨bM, chM, sM, stM, cyM, cM, wM, hcM, hstM, hcyM, hrelM, heqM, invM⟩ := ih (by omega)
      obtain ⟨bNext, imp, sN, stN, cyN, cN, wN, hcN, hstN, hcyN, hstepN, heqN, invN⟩ :=
        w2g_stageA_posStep_at hs hw3 hβ40 hβ64 ht1_lt htour_lt ch1 hk2 hkp hp (by omega) basis hinput hpost40 chM bM sM cM wM invM
      refine ⟨bNext, chM || imp, sN, stM + stN, cyM + cyN, cN, wN, hcM.trans hcN,
        by rw [Finset.sum_range_succ]; omega, by rw [Finset.sum_range_succ]; omega,
        GenBkzTourPrefixRel.succ hm hrelM hstepN, ?_, invN⟩
      intro hchf
      cases chM <;> cases imp <;> simp at hchf
      exact (heqN rfl).trans (heqM rfl)
  obtain ⟨bEnd, chEnd, sEnd, stE, cyE, cEnd, wEnd, hcE, hstE, hcyE, hrelE, heqE, invE⟩ := hpref (k - 1) le_rfl
  obtain ⟨sT, bsT, hcT, hbsT, hpcT, hRealT, hWordsT, _, hslT, hT29, hT30⟩ :=
    blk26_w2OuterLoop_at hs.cfg_valid hk2 hk1024 (by omega) (by omega) ht1_lt invE.pTour invE.pPos
      sEnd invE.pc invE.reg29 invE.reg30 invE.baseReal invE.wordVal (hs.access hkp hp)
  rw [ite_eq_right (by omega : ¬ (k - 1 < k - 1))] at hpcT
  have hsum_le : (∑ pos ∈ Finset.range (k - 1), stageAStepCap cfg maxDim ch1.nodeUB pos) ≤
      ∑ pos ∈ Finset.range (maxDim - 1), stageAStepCap cfg maxDim ch1.nodeUB pos :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by have := hkp.trans hp; omega))
  exact ⟨bEnd, chEnd, sT, stE + bsT, cyE + bsT, cEnd, wEnd, hcE.trans hcT,
    by omega, by omega, hpcT, hT29, hT30,
    (hslT 1 (by decide)).trans invE.slotDest, (hslT 2 (by decide)).trans invE.slotDim,
    hRealT, hWordsT, invE.pMode, invE.pTour, invE.pChanged, invE.consts, invE.constOne,
    invE.nativeState, invE.memLattice, invE.fullDet, hrelE, heqE⟩

/-! ### Stage-B Inner Stage-1 `BKZ-40` with Dual Boundary Watch & Tail-Trim Loop -/

private theorem w2g_inner_posStep_at {maxDim S a b p k outerTour outerPos stopOrig activeM innerTour innerPos : Nat}
    {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b) (hw3 : cfg.w3Mode = false) (hβ40 : 40 ≤ cfg.beta) (hβ64 : cfg.beta ≤ 64)
    (ch1 : ChernoffSpec 40)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hpm : outerPos ≤ innerPos) (hip_lt : innerPos + 1 < activeM) (hm_le_stop : activeM ≤ stopOrig) (hstop_le : stopOrig ≤ k)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (hpost40 : postInsertBoundCheck99Geom p k 40 (2 ^ 544) = true)
    (outerChanged innerChanged : Bool) (bOrig bMat : Hex.Matrix Int k k)
    (s0 : State) (c0 : Cell → Int) (w0 : BkzWord → Word)
    (inv0 : InnerInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bOrig
      outerTour outerPos stopOrig activeM innerTour innerPos outerChanged innerChanged bMat s0 c0 w0) :
    ∃ (bNext : Hex.Matrix Int k k) (t : State) (steps cycles : Nat) (cNext : Cell → Int) (wNext : BkzWord → Word),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
      steps ≤ innerStepCap cfg ch1.nodeUB ∧ cycles ≤ innerStepCap cfg ch1.nodeUB ∧
      (
        -- Case 1: Clean step (no boundary drop): advances `innerPos → innerPos + 1` with `WindowBkzStepRel`!
        (∃ (improved : Bool),
          WindowBkzStepRel hk1 (by omega : 2 ≤ 40) outerPos activeM (by omega) (innerPos - outerPos) (by omega)
            (99 / 100) (by norm_num) (by norm_num) bMat bNext improved ∧
          (improved = false → bNext = bMat) ∧
          InnerInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bOrig
            outerTour outerPos stopOrig activeM innerTour (innerPos + 1) (outerChanged || improved) (innerChanged || improved)
            bNext t cNext wNext)
        ∨
        -- Case 2: Dual-boundary drop (`D[activeM]` or `D[outerPos]` dropped by `< 99/100`): resets inner Stage-1!
        (100 * (Hex.GramSchmidt.Int.gramDet bNext outerPos (by omega) * Hex.GramSchmidt.Int.gramDet bNext activeM (by omega)) <
          99 * (Hex.GramSchmidt.Int.gramDet bMat outerPos (by omega) * Hex.GramSchmidt.Int.gramDet bMat activeM (by omega)) ∧
         InnerInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bOrig
            outerTour outerPos stopOrig activeM 0 outerPos true false bNext t cNext wNext)
      ) := by
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hk_cfg : k ≤ cfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have acc := hs.access hkp hp
  let innerStop := min (innerPos + 40) activeM
  have hiStop_le : innerStop ≤ k := by dsimp [innerStop]; omega
  obtain ⟨sState, hbMat, hBound, hRed, hView⟩ := inv0.nativeState
  have hind0 : bMat.independent := hbMat ▸ hBound.independent
  -- Block 28: `innerPos < activeM - 1 → IDX_COMPUTE_WEIGHTS`
  obtain ⟨s1, bs1, hc1, hbs1, hpc1, hReal1, hWords1, h1_slots, hsl01, h1_29, h1_30⟩ :=
    blk28_w2InnerLoop_at hs.cfg_valid (by omega) (by omega) (by omega) inv0.pM inv0.pIPos
      s0 inv0.pc inv0.reg29 inv0.reg30 inv0.baseReal inv0.wordVal acc
  rw [ite_eq_left (by omega : innerPos < activeM - 1)] at hpc1
  obtain ⟨h1_pos, h1_stop, h1_s, h1_f⟩ := h1_slots (by omega)
  -- Blocks 3..15: `bkz_enum_at` with `L = detLimbBound cfg` & `ch1 : ChernoffSpec 40`
  have hctx : EnumCtx cfg (detLimbBound cfg) (some (bkzExtRegs cfg p k S a b)) (bkzHeap p k a b) k innerPos innerStop sState :=
    ⟨hs.cfg_valid, detLimbBound_pos cfg, le_rfl, hk_cfg, by dsimp [innerStop]; omega, hiStop_le,
     by dsimp [innerStop]; omega, hBound, fun j _ => det_natAbs_lt_full hk_cfg hBound j, by rw [hbMat]; exact hRed, acc⟩
  obtain ⟨found, zBest, s2, st2, cy2, c2, w2, hc2, hst2, hcy2, hpc2, hReal2, hWords2,
      hNonWide2, hPer2, hsl12, h2_29, h2_30, hBestZ2, hzNe, hz51, hOpt2, hLt2, hEqU0⟩ :=
    bkz_enum_at hctx ch1 (by dsimp [innerStop]; omega) hβ64 hView inv0.constOne s1 hpc1 h1_29 h1_pos h1_stop h1_s h1_f hReal1 hWords1 hw3
  have h2_dest : s2.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
    (hsl12 1 (by decide)).trans ((hsl01 1 (by decide)).trans inv0.slotDest)
  have h2_dim : s2.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k :=
    (hsl12 2 (by decide)).trans ((hsl01 2 (by decide)).trans inv0.slotDim)
  have h2_p0 := (hPer2 0 (by decide)).trans inv0.pMode
  have h2_p1 := (hPer2 1 (by decide)).trans inv0.pTour
  have h2_p2 := (hPer2 2 (by decide)).trans inv0.pPos
  have h2_p3 := (hPer2 3 (by decide)).trans inv0.pChanged
  have h2_p4 := (hPer2 4 (by decide)).trans inv0.pM
  have h2_p5 := (hPer2 5 (by decide)).trans inv0.pITour
  have h2_p6 := (hPer2 6 (by decide)).trans inv0.pIPos
  have h2_p7 := (hPer2 7 (by decide)).trans inv0.pIChanged
  have hofValid : (Hex.Internal.LLLState.ofBasis bMat).Valid := HexLLLTheory.LLLState.ofBasis_valid bMat
  have hnorm_of : ∀ w : Fin (innerStop - innerPos) → Int,
      blockClearedNorm (Hex.Internal.LLLState.ofBasis bMat) innerPos innerStop hiStop_le w =
        blockClearedNorm sState innerPos innerStop hiStop_le w := fun w =>
    blockClearedNorm_eq_of_valid (Hex.Internal.LLLState.ofBasis bMat) sState hofValid hBound.valid hbMat.symm innerPos innerStop hiStop_le w
  have hcb := init_add_native_le_coreBudget
  have hpos_rel : outerPos + (innerPos - outerPos) = innerPos := by omega
  cases found with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc2
    obtain ⟨s2t, hc2t, hpc2t, hm2t, hr2t⟩ := blk20_tramp_at (cfg := cfg) (regions := some (bkzExtRegs cfg p k S a b)) s2 hpc2
    obtain ⟨s3, bs3, w3, hc3, hbs3, hpc3, hReal3, hWords3, _, h3_m2, hsl23, h3_29, h3_30⟩ :=
      blk34_w2AfterNoImp_at hs.cfg_valid hw3 (Or.inr rfl) h2_p0 h2_p2 h2_p6 s2t hpc2t
        ((hr2t .x29).trans h2_29) ((hr2t .x30).trans (h2_30.trans h1_30))
        (CellHeap64.realizes_of_memory hReal2 hm2t) (fun w hw => (congrFun hm2t _).trans (hWords2 w hw)) acc
    simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hpc3
    obtain ⟨h3_p6, h3_oth⟩ := h3_m2 rfl
    have hstepW : WindowBkzStepRel hk1 (by omega : 2 ≤ 40) outerPos activeM (by omega) (innerPos - outerPos) (by omega)
        (99 / 100) (by norm_num) (by norm_num) bMat bMat false := by
      refine WindowBkzStepRel.no_improve bMat fun w hw => ?_
      have hcast : ∀ (p' : Nat) (hp' : p' = innerPos) (w' : Fin (min (p' + 40) activeM - p') → Int) (hw' : w' ≠ 0),
          blockClearedNorm (Hex.Internal.LLLState.ofBasis bMat) p' (min (p' + 40) activeM) (by omega)
            (blockUnit0 p' (min (p' + 40) activeM)) ≤
          blockClearedNorm (Hex.Internal.LLLState.ofBasis bMat) p' (min (p' + 40) activeM) (by omega) w' := by
        intro p' hp' w' hw'; subst hp'; rw [hnorm_of, hnorm_of, ← hEqU0 rfl]; exact hOpt2 w' hw'
      exact hcast (outerPos + (innerPos - outerPos)) hpos_rel w hw
    have hView2 : Controller64.NativeView (CellPlan64.project c2) sState :=
      ⟨fun i j => (hNonWide2 (CellStaging64.basis i.val j.val) (by simp [CellStaging64.basis])).trans (hView.basis i j),
       fun i j hlt => (hNonWide2 (CellStaging64.nu i.val j.val) (by simp [CellStaging64.nu])).trans (hView.coefficient i j hlt),
       fun i => (hNonWide2 ⟨.determinant, i.val⟩ (by simp)).trans (hView.determinant i)⟩
    refine ⟨bMat, s3, _, _, c2, w3, ((hc1.trans hc2).trans hc2t).trans hc3,
      by unfold innerStepCap; omega, by unfold innerStepCap; omega, Or.inl ⟨false, hstepW, fun _ => rfl, ?_⟩⟩
    exact ⟨hpc3, h3_29, h3_30, (hsl23 1 (by decide)).trans ((congrFun hm2t _).trans h2_dest),
      (hsl23 2 (by decide)).trans ((congrFun hm2t _).trans h2_dim), hReal3, hWords3,
      (h3_oth 0 (by decide) (by decide)).trans h2_p0, (h3_oth 1 (by decide) (by decide)).trans h2_p1,
      (h3_oth 2 (by decide) (by decide)).trans h2_p2, (by simpa [PERSIST_CHANGED] using (h3_oth 3 (by decide) (by decide)).trans h2_p3),
      (h3_oth 4 (by decide) (by decide)).trans h2_p4, (h3_oth 5 (by decide) (by decide)).trans h2_p5,
      h3_p6, (by simpa [PERSIST_INNER_CHANGED] using (h3_oth 7 (by decide) (by decide)).trans h2_p7),
      ⟨(hNonWide2 CellLovasz64.constantThree (by decide)).trans inv0.consts.1,
       (hNonWide2 CellLovasz64.constantFifty (by decide)).trans inv0.consts.2⟩,
      (hNonWide2 constantOne (by decide)).trans inv0.constOne,
      ⟨sState, hbMat, hBound, hRed, hView2⟩, inv0.memLattice, inv0.fullDet, inv0.goodBlock⟩
  | true =>
    simp only [↓reduceIte] at hpc2
    have hlt_u0 := hLt2 rfl
    have ⟨hB0Fit, hEntryIns⟩ := postInsert_bound_geom_544 basis hinput sState hBound.valid hBound.independent
      (by rw [hbMat]; exact inv0.memLattice) (hbMat ▸ hRed) innerPos innerStop (by dsimp [innerStop]; omega) hiStop_le
      (by dsimp [innerStop]; omega) zBest hzNe hlt_u0.le hpost40
    have hBas2 : ∀ i j : Fin k, c2 (CellStaging64.basis i.val j.val) = (bMat.row i)[j] := fun i j =>
      (hNonWide2 (CellStaging64.basis i.val j.val) (by simp [CellStaging64.basis])).trans (hbMat ▸ hView.basis i j)
    obtain ⟨s3, st3, cy3, c3, w3, hc3, hst3, hcy3, hpc3, hReal3, hWords3, hStored3, hCFr3, hPFr3, hSl3, h3_29, h3_30⟩ :=
      exec_insert_only_common hs hβ64 hk1 hkp hp (by dsimp [innerStop]; omega) hiStop_le (by dsimp [innerStop]; omega)
        bMat zBest hz51 (by rw [← hbMat]; exact hB0Fit) hBas2 hBestZ2 s2 hpc2 h2_29 (h2_30.trans h1_30) h2_dim
        ((hsl12 SLOT_POS (by unfold SLOT_POS; omega)).trans h1_pos)
        ((hsl12 SLOT_S (by unfold SLOT_S; omega)).trans h1_s) hReal2 hWords2
    obtain ⟨s3t, hc3t, hpc3t, hm3t, hr3t⟩ := blk19_tramp_at (cfg := cfg) (regions := some (bkzExtRegs cfg p k S a b)) s3 hpc3
    have hc3_det : ∀ j (hj : j ≤ k), c3 ⟨.determinant, j⟩ = (Hex.GramSchmidt.Int.gramDet bMat j hj : Int) := fun j hj => by
      rw [hCFr3 ⟨.determinant, j⟩ (by intro h; cases h) (by intro h; cases h), hNonWide2 ⟨.determinant, j⟩ (by intro h; cases h)]
      change CellPlan64.project c0 (.determinant j) = _
      rw [hView.determinant ⟨j, by omega⟩, hBound.valid.d_eq j (by omega), hbMat]
    have hDm3_lt : (c3 ⟨.determinant, activeM⟩).natAbs < 2 ^ (32 * detLimbBound cfg) := by
      have := det_natAbs_lt_full hk_cfg hBound ⟨activeM, by omega⟩
      rwa [hc3_det activeM (by omega), ← hbMat, ← hBound.valid.d_eq activeM (by omega)]
    have hDp3_lt : (c3 ⟨.determinant, outerPos⟩).natAbs < 2 ^ (32 * detLimbBound cfg) := by
      have := det_natAbs_lt_full hk_cfg hBound ⟨outerPos, by omega⟩
      rwa [hc3_det outerPos (by omega), ← hbMat, ← hBound.valid.d_eq outerPos (by omega)]
    have h3_p0 := (hPFr3 ⟨.persist, 0⟩ rfl).trans h2_p0
    have h3_p1 := (hPFr3 ⟨.persist, 1⟩ rfl).trans h2_p1
    have h3_p2 := (hPFr3 ⟨.persist, 2⟩ rfl).trans h2_p2
    have h3_p4 := (hPFr3 ⟨.persist, 4⟩ rfl).trans h2_p4
    have h3_p5 := (hPFr3 ⟨.persist, 5⟩ rfl).trans h2_p5
    have h3_p6 := (hPFr3 ⟨.persist, 6⟩ rfl).trans h2_p6
    obtain ⟨s4, bs4, cy4, w4, hc4, hbs4, hcy4, hpc4, hReal4, hWords4, h4_p0, h4_p1, h4_p2, h4_p3, h4_p4, h4_p5, h4_p6, h4_p7,
        hSnapM4, hSnapP4, hsl34, h4_29, h4_30⟩ :=
      blk33_w2AfterInsert_inner_at hs.cfg_valid hw3 (by omega) (by omega) (by omega) hk_cfg
        h3_p0 h3_p2 h3_p4 hDm3_lt hDp3_lt s3t hpc3t ((hr3t .x29).trans h3_29) ((hr3t .x30).trans h3_30)
        (CellHeap64.realizes_of_memory hReal3 hm3t) (fun w hw => (congrFun hm3t _).trans (hWords3 w hw)) acc
    have h4_dest : s4.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
      (hsl34 1 (by decide)).trans ((congrFun hm3t _).trans ((hSl3 1 (by decide)).trans h2_dest))
    have h4_dim : s4.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k :=
      (hsl34 2 (by decide)).trans ((congrFun hm3t _).trans ((hSl3 2 (by decide)).trans h2_dim))
    have h4_const : CellLovasz64.Constants c3 :=
      ⟨(hCFr3 CellLovasz64.constantThree (by decide) (by decide)).trans ((hNonWide2 CellLovasz64.constantThree (by decide)).trans inv0.consts.1),
       (hCFr3 CellLovasz64.constantFifty (by decide) (by decide)).trans ((hNonWide2 CellLovasz64.constantFifty (by decide)).trans inv0.consts.2)⟩
    have h4_c1 : c3 constantOne = 1 :=
      (hCFr3 constantOne (by decide) (by decide)).trans ((hNonWide2 constantOne (by decide)).trans inv0.constOne)
    let bIns := euclideanInsert bMat innerPos innerStop zBest
    have hbIns_ind : bIns.independent := euclideanInsert_independent bMat innerPos innerStop zBest hind0
    obtain ⟨s5, st5, cy5, c5, sState5, hc5, hst5, hcy5, hpc5, hReal5, hWords5, hCellFr5,
        h5_29, h5_30, h5_dest, h5_dim, hConst5, hC1_5, h5_b, h5_bound, h5_red, h5_view⟩ :=
      w2g_reenter_lll_at hs hk1 hkp hp bIns (by dsimp [bIns]; rw [← hbMat]; exact hEntryIns) hbIns_ind
        hStored3 h4_const h4_c1 s4 hpc4 h4_29 h4_30 h4_dest h4_dim hReal4 hWords4
    -- `bkzC[0]` and `bkzC[1]` preserved across `w2g_reenter_lll_at`!
    have hC0_p : (BkzCell.mk .bkzC 0).placed cfg := by show 0 < cfg.beta; omega
    have hC1_p : (BkzCell.mk .bkzC 1).placed cfg := by show 1 < cfg.beta; omega
    have ⟨hSnapM5_v, hSnapM5_eq⟩ := digit32Cell_preserved_of_words_eq ⟨.bkzC, 0⟩ hC0_p (hCellFr5 ⟨.bkzC, 0⟩ hC0_p) hSnapM4.1
    have ⟨hSnapP5_v, hSnapP5_eq⟩ := digit32Cell_preserved_of_words_eq ⟨.bkzC, 1⟩ hC1_p (hCellFr5 ⟨.bkzC, 1⟩ hC1_p) hSnapP4.1
    obtain ⟨s6, bs6, hc6, hbs6, hpc6, hm56, h6_29, h6_30⟩ :=
      blk24_w2Entry_at hs.cfg_valid hw3 (mode := 2) (by decide) h4_p0 s5 hpc5 h5_29 hReal5 hWords5 acc
    simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hpc6
    let bNext := Hex.lllNative bIns (99 / 100) (by norm_num) (by norm_num) hk1
    have hc5_det : ∀ j (hj : j ≤ k), c5 ⟨.determinant, j⟩ = (Hex.GramSchmidt.Int.gramDet bNext j hj : Int) := fun j hj => by
      change CellPlan64.project c5 (.determinant j) = _
      rw [h5_view.determinant ⟨j, by omega⟩, h5_bound.valid.d_eq j (by omega), h5_b]
    have hDm5_lt : (c5 ⟨.determinant, activeM⟩).natAbs < 2 ^ (32 * detLimbBound cfg) := by
      have := det_natAbs_lt_full hk_cfg h5_bound ⟨activeM, by omega⟩
      rw [hc5_det activeM (by omega)]; dsimp [bNext]
      rwa [← h5_b, ← h5_bound.valid.d_eq activeM (by omega)]
    have hDp5_lt : (c5 ⟨.determinant, outerPos⟩).natAbs < 2 ^ (32 * detLimbBound cfg) := by
      have := det_natAbs_lt_full hk_cfg h5_bound ⟨outerPos, by omega⟩
      rw [hc5_det outerPos (by omega)]; dsimp [bNext]
      rwa [← h5_b, ← h5_bound.valid.d_eq outerPos (by omega)]
    have hSnapM6 : Digit32Cell.Valid s6 ((AnyCell.bkz ⟨.bkzC, 0⟩).pointer cfg (bkzHeap p k a b)) cfg.capC ∧
        Digit32Cell.value s6 ((AnyCell.bkz ⟨.bkzC, 0⟩).pointer cfg (bkzHeap p k a b)) = c3 ⟨.determinant, activeM⟩ := by
      have ⟨hv, heq⟩ := digit32Cell_preserved_of_words_eq ⟨.bkzC, 0⟩ hC0_p (fun i _ => congrFun hm56 _) hSnapM5_v
      exact ⟨hv, heq.trans (hSnapM5_eq.trans hSnapM4.2)⟩
    have hSnapP6 : Digit32Cell.Valid s6 ((AnyCell.bkz ⟨.bkzC, 1⟩).pointer cfg (bkzHeap p k a b)) cfg.capC ∧
        Digit32Cell.value s6 ((AnyCell.bkz ⟨.bkzC, 1⟩).pointer cfg (bkzHeap p k a b)) = c3 ⟨.determinant, outerPos⟩ := by
      have ⟨hv, heq⟩ := digit32Cell_preserved_of_words_eq ⟨.bkzC, 1⟩ hC1_p (fun i _ => congrFun hm56 _) hSnapP5_v
      exact ⟨hv, heq.trans (hSnapP5_eq.trans hSnapP4.2)⟩
    obtain ⟨s7, bs7, cy7, c7, w7, hc7, hbs7, hcy7, hpc7, hReal7, hNonWide7, hWords7, h7_p04, h7_dropT, h7_dropF,
        hsl67, h7_29, h7_30⟩ :=
      blk29_w2InnerResume_at hs.cfg_valid (by omega) (by omega) (by omega) hk_cfg (by omega)
        (h4_p2.trans h3_p2) (h4_p4.trans h3_p4) (h4_p6.trans h3_p6)
        hDm5_lt hDp5_lt hDm3_lt hDp3_lt s6 hpc6 h6_29 (h6_30.trans h5_30)
        (CellHeap64.realizes_of_memory hReal5 hm56) (fun w hw => (congrFun hm56 _).trans (hWords5 w hw))
        hSnapM6 hSnapP6 acc
    -- Common post-LLL facts
    have hlatNext : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bNext v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v :=
      fun v => (Hex.lllNative_memLattice_iff bIns (99 / 100) (by norm_num) (by norm_num) hk1 v).trans
        ((euclideanInsert_memLattice_iff bMat innerPos innerStop zBest v).trans (inv0.memLattice v))
    have hfullNext : Hex.GramSchmidt.Int.gramDet bNext k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl :=
      (lllNative_fullDet bIns (99 / 100) (by norm_num) (by norm_num) hk1 hbIns_ind).trans
        ((euclideanInsert_fullDet bMat innerPos innerStop hiStop_le zBest).trans inv0.fullDet)
    have hGB_next : GoodBlockInv bOrig bNext outerPos stopOrig activeM :=
      goodBlockInv_step_inner (hk := hk1) inv0.goodBlock hpm (by dsimp [innerStop]; omega) (by dsimp [innerStop]; omega)
        zBest hzNe (by rw [hnorm_of, hnorm_of]; exact hlt_u0.le)
    have hView7 : Controller64.NativeView (CellPlan64.project c7) sState5 :=
      ⟨fun i j => (hNonWide7 (CellStaging64.basis i.val j.val) (by simp [CellStaging64.basis])).trans (h5_view.basis i j),
       fun i j hlt => (hNonWide7 (CellStaging64.nu i.val j.val) (by simp [CellStaging64.nu])).trans (h5_view.coefficient i j hlt),
       fun i => (hNonWide7 ⟨.determinant, i.val⟩ (by simp)).trans (h5_view.determinant i)⟩
    have hConst7 : CellLovasz64.Constants c7 :=
      ⟨(hNonWide7 CellLovasz64.constantThree (by decide)).trans hConst5.1,
       (hNonWide7 CellLovasz64.constantFifty (by decide)).trans hConst5.2⟩
    have hC1_7 : c7 constantOne = 1 := (hNonWide7 constantOne (by decide)).trans hC1_5
    have h7_dest : s7.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
      (hsl67 1 (by decide)).trans ((congrFun hm56 _).trans h5_dest)
    have h7_dim : s7.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k :=
      (hsl67 2 (by decide)).trans ((congrFun hm56 _).trans h5_dim)
    -- Boundary determinant analysis: `D[activeM]` & `D[outerPos]` are invariant under `euclideanInsert`!
    have hIns_Dm : Hex.GramSchmidt.Int.gramDet bIns activeM (by omega) = Hex.GramSchmidt.Int.gramDet bMat activeM (by omega) :=
      euclideanInsert_gramDet_eq_outside bMat innerPos innerStop zBest activeM (by omega) (Or.inr (by dsimp [innerStop]; omega))
    have hIns_Dp : Hex.GramSchmidt.Int.gramDet bIns outerPos (by omega) = Hex.GramSchmidt.Int.gramDet bMat outerPos (by omega) :=
      euclideanInsert_gramDet_eq_outside bMat innerPos innerStop zBest outerPos (by omega) (Or.inl hpm)
    have hEqDropM := lllNative_gramDet_eq_or_drop_99 bIns hk1 hbIns_ind activeM (by omega)
    have hEqDropP := lllNative_gramDet_eq_or_drop_99 bIns hk1 hbIns_ind outerPos (by omega)
    have hLeM : Hex.GramSchmidt.Int.gramDet bNext activeM (by omega) ≤ Hex.GramSchmidt.Int.gramDet bMat activeM (by omega) :=
      (lllNative_gramDet_le bIns (99 / 100) (by norm_num) (by norm_num) hk1 hbIns_ind activeM (by omega)).trans_eq hIns_Dm
    have hLeP : Hex.GramSchmidt.Int.gramDet bNext outerPos (by omega) ≤ Hex.GramSchmidt.Int.gramDet bMat outerPos (by omega) :=
      (lllNative_gramDet_le bIns (99 / 100) (by norm_num) (by norm_num) hk1 hbIns_ind outerPos (by omega)).trans_eq hIns_Dp
    rw [hIns_Dm] at hEqDropM; rw [hIns_Dp] at hEqDropP
    have hCpsAll := ((((((hc1.trans hc2).trans hc3).trans hc3t).trans hc4).trans hc5).trans hc6).trans hc7
    have hstAll : bs1 + st2 + st3 + 1 + bs4 + st5 + bs6 + bs7 ≤ innerStepCap cfg ch1.nodeUB := by
      unfold innerStepCap; omega
    have hcyAll : bs1 + cy2 + cy3 + 1 + cy4 + cy5 + bs6 + cy7 ≤ innerStepCap cfg ch1.nodeUB := by
      unfold innerStepCap; omega
    by_cases hdrop : c5 ⟨.determinant, activeM⟩ < c3 ⟨.determinant, activeM⟩ ∨ c5 ⟨.determinant, outerPos⟩ < c3 ⟨.determinant, outerPos⟩
    · have hdb : (decide (c5 ⟨.determinant, activeM⟩ < c3 ⟨.determinant, activeM⟩) ||
          decide (c5 ⟨.determinant, outerPos⟩ < c3 ⟨.determinant, outerPos⟩)) = true := by
        rcases hdrop with hm | hp'
        · simp [hm]
        · simp [hp']
      obtain ⟨h7_p5, h7_p6, h7_p7⟩ := h7_dropT hdb
      have hdrop99 : 100 * Hex.GramSchmidt.Int.gramDet bNext activeM (by omega) < 99 * Hex.GramSchmidt.Int.gramDet bMat activeM (by omega) ∨
          100 * Hex.GramSchmidt.Int.gramDet bNext outerPos (by omega) < 99 * Hex.GramSchmidt.Int.gramDet bMat outerPos (by omega) := by
        rcases hdrop with hm | hp'
        · rw [hc5_det activeM (by omega), hc3_det activeM (by omega)] at hm
          rcases hEqDropM with heq | hlt
          · exfalso; rw [heq] at hm; exact lt_irrefl _ hm
          · exact Or.inl hlt
        · rw [hc5_det outerPos (by omega), hc3_det outerPos (by omega)] at hp'
          rcases hEqDropP with heq | hlt
          · exfalso; rw [heq] at hp'; exact lt_irrefl _ hp'
          · exact Or.inr hlt
      have hdropProd : 100 * (Hex.GramSchmidt.Int.gramDet bNext outerPos (by omega) * Hex.GramSchmidt.Int.gramDet bNext activeM (by omega)) <
          99 * (Hex.GramSchmidt.Int.gramDet bMat outerPos (by omega) * Hex.GramSchmidt.Int.gramDet bMat activeM (by omega)) :=
        reset_fuel_drop_prod (gramDet_pos_all bMat hind0 outerPos (by omega)) (gramDet_pos_all bMat hind0 activeM (by omega))
          hLeP hLeM (hdrop99.symm)
      refine ⟨bNext, s7, _, _, c7, w7, hCpsAll, hstAll, hcyAll, Or.inr ⟨hdropProd, ?_⟩⟩
      exact ⟨hpc7, h7_29, h7_30, h7_dest, h7_dim, hReal7, hWords7,
        (h7_p04 0 (by decide)).trans h4_p0, (h7_p04 1 (by decide)).trans (h4_p1.trans h3_p1),
        (h7_p04 2 (by decide)).trans (h4_p2.trans h3_p2), by simpa [PERSIST_CHANGED] using (h7_p04 3 (by decide)).trans h4_p3,
        (h7_p04 4 (by decide)).trans (h4_p4.trans h3_p4), h7_p5, h7_p6, by simpa [PERSIST_INNER_CHANGED] using h7_p7,
        hConst7, hC1_7, ⟨sState5, h5_b, h5_bound, by dsimp [bNext]; rw [← h5_b]; exact h5_red, hView7⟩, hlatNext, hfullNext, hGB_next⟩
    · have hnotM : ¬ (c5 ⟨.determinant, activeM⟩ < c3 ⟨.determinant, activeM⟩) := fun h => hdrop (Or.inl h)
      have hnotP : ¬ (c5 ⟨.determinant, outerPos⟩ < c3 ⟨.determinant, outerPos⟩) := fun h => hdrop (Or.inr h)
      have hdb : (decide (c5 ⟨.determinant, activeM⟩ < c3 ⟨.determinant, activeM⟩) ||
          decide (c5 ⟨.determinant, outerPos⟩ < c3 ⟨.determinant, outerPos⟩)) = false := by
        rw [decide_eq_false hnotM, decide_eq_false hnotP]; rfl
      obtain ⟨h7_p5, h7_p6, h7_p7⟩ := h7_dropF hdb
      have hEqM : Hex.GramSchmidt.Int.gramDet bNext activeM (by omega) = Hex.GramSchmidt.Int.gramDet bMat activeM (by omega) := by
        rw [hc5_det activeM (by omega), hc3_det activeM (by omega)] at hnotM; omega
      have hEqP : Hex.GramSchmidt.Int.gramDet bNext outerPos (by omega) = Hex.GramSchmidt.Int.gramDet bMat outerPos (by omega) := by
        rw [hc5_det outerPos (by omega), hc3_det outerPos (by omega)] at hnotP; omega
      have hstepW : WindowBkzStepRel hk1 (by omega : 2 ≤ 40) outerPos activeM (hm_le_stop.trans hstop_le) (innerPos - outerPos) (by clear * - hpm hip_lt; omega)
          (99 / 100) (by norm_num) (by norm_num) bMat bNext true := by
        have hm_k : activeM ≤ k := hm_le_stop.trans hstop_le
        have hpos_win : innerPos - outerPos + 1 < activeM - outerPos := by clear * - hpm hip_lt; omega
        have hβ40_2 : 2 ≤ 40 := by decide
        have hδ_gt : (1 / 4 : Rat) < 99 / 100 := by norm_num
        have hδ_le : (99 / 100 : Rat) ≤ 1 := by norm_num
        have hsz_eq : min (outerPos + (innerPos - outerPos) + 40) activeM - (outerPos + (innerPos - outerPos)) = innerStop - innerPos := by
          dsimp [innerStop]; rw [hpos_rel]
        let zCast : Fin (min (outerPos + (innerPos - outerPos) + 40) activeM - (outerPos + (innerPos - outerPos))) → Int :=
          fun u => zBest ⟨u.val, hsz_eq ▸ u.isLt⟩
        have hzCast_ne : zCast ≠ 0 := fun h0 =>
          hzNe (funext fun u => by
            have := congrFun h0 ⟨u.val, hsz_eq.symm ▸ u.isLt⟩
            simpa [zCast] using this)
        have hbe : euclideanInsert bMat (outerPos + (innerPos - outerPos))
            (min (outerPos + (innerPos - outerPos) + 40) activeM) zCast = bIns := by
          have hcongr : ∀ (a : Nat) (ha : a = innerPos) (hsz : min (a + 40) activeM - a = innerStop - innerPos)
              (zc : Fin (min (a + 40) activeM - a) → Int)
              (hzc : ∀ u, zc u = zBest ⟨u.val, hsz ▸ u.isLt⟩),
              euclideanInsert bMat a (min (a + 40) activeM) zc = bIns := by
            intro a ha hsz zc hzc; subst ha
            have : zc = zBest := funext fun u => by rw [hzc u]
            subst this; rfl
          exact hcongr (outerPos + (innerPos - outerPos)) hpos_rel hsz_eq zCast (fun _ => rfl)
        have hlt_cast :
            blockClearedNorm (Hex.Internal.LLLState.ofBasis bMat)
              (outerPos + (innerPos - outerPos)) (min (outerPos + (innerPos - outerPos) + 40) activeM)
              ((Nat.min_le_right _ _).trans hm_k) zCast <
            blockClearedNorm (Hex.Internal.LLLState.ofBasis bMat)
              (outerPos + (innerPos - outerPos)) (min (outerPos + (innerPos - outerPos) + 40) activeM)
              ((Nat.min_le_right _ _).trans hm_k)
              (blockUnit0 (outerPos + (innerPos - outerPos)) (min (outerPos + (innerPos - outerPos) + 40) activeM)) := by
          have hcongr : ∀ (a : Nat) (ha : a = innerPos) (hsz : min (a + 40) activeM - a = innerStop - innerPos)
              (zc : Fin (min (a + 40) activeM - a) → Int)
              (hzc : ∀ u, zc u = zBest ⟨u.val, hsz ▸ u.isLt⟩),
              blockClearedNorm (Hex.Internal.LLLState.ofBasis bMat) a (min (a + 40) activeM)
                ((Nat.min_le_right _ _).trans hm_k) zc <
              blockClearedNorm (Hex.Internal.LLLState.ofBasis bMat) a (min (a + 40) activeM)
                ((Nat.min_le_right _ _).trans hm_k) (blockUnit0 a (min (a + 40) activeM)) := by
            intro a ha hsz zc hzc; subst ha
            have : zc = zBest := funext fun u => by rw [hzc u]
            subst this; rw [hnorm_of, hnorm_of]; exact hlt_u0
          exact hcongr (outerPos + (innerPos - outerPos)) hpos_rel hsz_eq zCast (fun _ => rfl)
        have hopt_cast : ∀ w : Fin (min (outerPos + (innerPos - outerPos) + 40) activeM - (outerPos + (innerPos - outerPos))) → Int,
            w ≠ 0 →
            blockClearedNorm (Hex.Internal.LLLState.ofBasis bMat)
              (outerPos + (innerPos - outerPos)) (min (outerPos + (innerPos - outerPos) + 40) activeM)
              ((Nat.min_le_right _ _).trans hm_k) zCast ≤
            blockClearedNorm (Hex.Internal.LLLState.ofBasis bMat)
              (outerPos + (innerPos - outerPos)) (min (outerPos + (innerPos - outerPos) + 40) activeM)
              ((Nat.min_le_right _ _).trans hm_k) w := by
          intro w hw
          have hcongr : ∀ (a : Nat) (ha : a = innerPos) (hsz : min (a + 40) activeM - a = innerStop - innerPos)
              (zc w' : Fin (min (a + 40) activeM - a) → Int)
              (hzc : ∀ u, zc u = zBest ⟨u.val, hsz ▸ u.isLt⟩) (hw' : w' ≠ 0),
              blockClearedNorm (Hex.Internal.LLLState.ofBasis bMat) a (min (a + 40) activeM)
                ((Nat.min_le_right _ _).trans hm_k) zc ≤
              blockClearedNorm (Hex.Internal.LLLState.ofBasis bMat) a (min (a + 40) activeM)
                ((Nat.min_le_right _ _).trans hm_k) w' := by
            intro a ha hsz zc w' hzc hw'; subst ha
            have : zc = zBest := funext fun u => by rw [hzc u]
            subst this; rw [hnorm_of, hnorm_of]; exact hOpt2 w' hw'
          exact hcongr (outerPos + (innerPos - outerPos)) hpos_rel hsz_eq zCast w (fun _ => rfl) hw
        have hStep := WindowBkzStepRel.improve (hk := hk1) (_hβ := hβ40_2) (lo := outerPos) (hi := activeM)
          (hhi := hm_k) (pos := innerPos - outerPos) (_hpos := hpos_win) (δ := 99 / 100) (hδ := hδ_gt) (hδ' := hδ_le)
          bMat zCast hzCast_ne hlt_cast hopt_cast
          (by dsimp [bNext] at hEqP; simpa [hbe] using hEqP)
          (by dsimp [bNext] at hEqM; simpa [hbe] using hEqM)
        dsimp [bNext]; simpa [hbe] using hStep
      refine ⟨bNext, s7, _, _, c7, w7, hCpsAll, hstAll, hcyAll, Or.inl ⟨true, hstepW, (fun h => by cases h), ?_⟩⟩
      exact ⟨hpc7, h7_29, h7_30, h7_dest, h7_dim, hReal7, hWords7,
        (h7_p04 0 (by decide)).trans h4_p0, (h7_p04 1 (by decide)).trans (h4_p1.trans h3_p1),
        (h7_p04 2 (by decide)).trans (h4_p2.trans h3_p2), by simpa [PERSIST_CHANGED] using (h7_p04 3 (by decide)).trans h4_p3,
        (h7_p04 4 (by decide)).trans (h4_p4.trans h3_p4), h7_p5.trans (h4_p5.trans h3_p5),
        h7_p6, by simpa [PERSIST_INNER_CHANGED] using h7_p7.trans h4_p7,
        hConst7, hC1_7, ⟨sState5, h5_b, h5_bound, by dsimp [bNext]; rw [← h5_b]; exact h5_red, hView7⟩, hlatNext, hfullNext, hGB_next⟩

/-- One inner Stage-1 tour (`innerPos = outerPos → activeM - 1`, then `blk28` → `blk30`), either completing
cleanly or interrupting on a dual-boundary drop reset! -/
private theorem w2g_inner_tour_at {maxDim S a b p k outerTour outerPos stopOrig activeM innerTour : Nat}
    {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b) (hw3 : cfg.w3Mode = false) (hβ40 : 40 ≤ cfg.beta) (hβ64 : cfg.beta ≤ 64)
    (ch1 : ChernoffSpec 40)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hgt40 : outerPos + 40 < activeM) (hm_le_stop : activeM ≤ stopOrig) (hstop_le : stopOrig ≤ k)
    (hstop_beta : stopOrig - outerPos ≤ cfg.beta) (hit_lt : innerTour < 4)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (hpost40 : postInsertBoundCheck99Geom p k 40 (2 ^ 544) = true)
    (outerChanged : Bool) (bOrig b0 : Hex.Matrix Int k k)
    (s0 : State) (c0 : Cell → Int) (w0 : BkzWord → Word)
    (inv0 : InnerInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bOrig
      outerTour outerPos stopOrig activeM innerTour outerPos outerChanged false b0 s0 c0 w0) :
    ∃ (bEnd : Hex.Matrix Int k k) (t : State) (steps cycles : Nat) (cEnd : Cell → Int) (wEnd : BkzWord → Word),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
      steps ≤ cfg.beta * innerStepCap cfg ch1.nodeUB + 60 ∧
      cycles ≤ cfg.beta * innerStepCap cfg ch1.nodeUB + 60 ∧
      (
        -- Clean tour completion: either loops to `innerTour + 1` or jumps to `IDX_W2_TRIM_CHECK`!
        (∃ (och ic : Bool),
          WindowBkzTourRel hk1 (by omega : 2 ≤ 40) outerPos activeM (by omega) (99 / 100) (by norm_num) (by norm_num) b0 bEnd ic ∧
          och = (outerChanged || ic) ∧
          (ic = false → bEnd = b0) ∧
          let cont := ic && decide (innerTour + 1 < 4)
          (cont = true → InnerInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bOrig
            outerTour outerPos stopOrig activeM (innerTour + 1) outerPos och false bEnd t cEnd wEnd) ∧
          (cont = false →
            t.pc = pcAt IDX_W2_TRIM_CHECK ∧
            t.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧ t.getReg .x30 = BitVec.ofNat 64 k ∧
            t.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
            t.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k ∧
            CellHeap64.Realizes t (bkzHeap p k a b) cEnd ∧
            (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg (bkzHeap p k a b)) = wEnd w) ∧
            wEnd ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 2 ∧
            wEnd ⟨.persist, PERSIST_TOUR⟩ = BitVec.ofNat 64 outerTour ∧
            wEnd ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 outerPos ∧
            wEnd ⟨.persist, PERSIST_CHANGED⟩ = BitVec.ofNat 64 (if och then 1 else 0) ∧
            wEnd ⟨.persist, PERSIST_INNER_M⟩ = BitVec.ofNat 64 activeM ∧
            CellLovasz64.Constants cEnd ∧ cEnd constantOne = 1 ∧
            (∃ sState : Hex.Internal.LLLState k k, sState.b = bEnd ∧ TargetBounds.Boundary sState ∧
              Hex.isLLLReduced bEnd (99 / 100) (1 / 2) ∧ Controller64.NativeView (CellPlan64.project cEnd) sState) ∧
            (∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bEnd v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v) ∧
            Hex.GramSchmidt.Int.gramDet bEnd k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl ∧
            GoodBlockInv bOrig bEnd outerPos stopOrig activeM))
        ∨
        -- Dual-boundary drop reset!
        (100 * (Hex.GramSchmidt.Int.gramDet bEnd outerPos (by omega) * Hex.GramSchmidt.Int.gramDet bEnd activeM (by omega)) <
          99 * (Hex.GramSchmidt.Int.gramDet b0 outerPos (by omega) * Hex.GramSchmidt.Int.gramDet b0 activeM (by omega)) ∧
         InnerInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bOrig
            outerTour outerPos stopOrig activeM 0 outerPos true false bEnd t cEnd wEnd)
      ) := by
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hlen_le : activeM - outerPos - 1 ≤ cfg.beta := by omega
  have hpref : ∀ m (hm : m ≤ activeM - outerPos - 1),
      ∃ (bM : Hex.Matrix Int k k) (sM : State) (st cy : Nat) (cM : Cell → Int) (wM : BkzWord → Word),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 sM st cy ∧
        st ≤ m * innerStepCap cfg ch1.nodeUB ∧ cy ≤ m * innerStepCap cfg ch1.nodeUB ∧
        ((∃ (och ic : Bool),
            WindowBkzTourPrefixRel hk1 (by omega : 2 ≤ 40) outerPos activeM (by omega) (99 / 100) (by norm_num) (by norm_num) m hm b0 bM ic ∧
            och = (outerChanged || ic) ∧
            (ic = false → bM = b0) ∧
            InnerInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bOrig
              outerTour outerPos stopOrig activeM innerTour (outerPos + m) och ic bM sM cM wM)
          ∨
          (100 * (Hex.GramSchmidt.Int.gramDet bM outerPos (by omega) * Hex.GramSchmidt.Int.gramDet bM activeM (by omega)) <
            99 * (Hex.GramSchmidt.Int.gramDet b0 outerPos (by omega) * Hex.GramSchmidt.Int.gramDet b0 activeM (by omega)) ∧
           InnerInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bOrig
              outerTour outerPos stopOrig activeM 0 outerPos true false bM sM cM wM)) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨b0, s0, 0, 0, c0, w0, Cps.refl _ _ _, by simp, by simp,
        Or.inl ⟨outerChanged, false, WindowBkzTourPrefixRel.zero b0, by simp, fun _ => rfl, by simpa using inv0⟩⟩
    | succ m ih =>
      intro hm
      obtain ⟨bM, sM, stM, cyM, cM, wM, hcM, hstM, hcyM, hresM⟩ := ih (by omega)
      rcases hresM with ⟨ochM, icM, hrelM, hochM, heqM, invM⟩ | ⟨hdropM, invDrop⟩
      · obtain ⟨bN, sN, stN, cyN, cN, wN, hcN, hstN, hcyN, hresN⟩ :=
          w2g_inner_posStep_at hs hw3 hβ40 hβ64 ch1 hk1 hkp hp (by omega) (by omega) hm_le_stop hstop_le
            basis hinput hpost40 ochM icM bOrig bM sM cM wM invM
        have hmul : m * innerStepCap cfg ch1.nodeUB + innerStepCap cfg ch1.nodeUB = (m + 1) * innerStepCap cfg ch1.nodeUB := by ring
        rcases hresN with ⟨imp, hstepW, heqN, invN⟩ | ⟨hdropN, invDropN⟩
        · have hstepW' : WindowBkzStepRel hk1 (by omega : 2 ≤ 40) outerPos activeM (by omega) m (by omega)
              (99 / 100) (by norm_num) (by norm_num) bM bN imp := by
            simpa [Nat.add_sub_cancel_left] using hstepW
          refine ⟨bN, sN, stM + stN, cyM + cyN, cN, wN, hcM.trans hcN, by omega, by omega,
            Or.inl ⟨ochM || imp, icM || imp, WindowBkzTourPrefixRel.succ hrelM hstepW',
              by rw [hochM, Bool.or_assoc], ?_, by simpa [Nat.add_assoc] using invN⟩⟩
          intro hcf; cases icM <;> cases imp <;> simp at hcf
          exact (heqN rfl).trans (heqM rfl)
        · -- `bM` has same boundary `(D[outerPos], D[activeM])` as `b0` (from `WindowBkzTourPrefixRel`)!
          have hDp_eq := windowBkzTourPrefixRel_Dlo (by omega : outerPos ≤ activeM) hrelM
          have hDm_eq := windowBkzTourPrefixRel_Dhi hrelM
          rw [hDp_eq, hDm_eq] at hdropN
          exact ⟨bN, sN, stM + stN, cyM + cyN, cN, wN, hcM.trans hcN, by omega, by omega, Or.inr ⟨hdropN, invDropN⟩⟩
      · have hle : m * innerStepCap cfg ch1.nodeUB ≤ (m + 1) * innerStepCap cfg ch1.nodeUB :=
          Nat.mul_le_mul_right _ (by omega)
        exact ⟨bM, sM, stM, cyM, cM, wM, hcM, by omega, by omega, Or.inr ⟨hdropM, invDrop⟩⟩
  obtain ⟨bM, sM, stM, cyM, cM, wM, hcM, hstM, hcyM, hresM⟩ := hpref (activeM - outerPos - 1) le_rfl
  have hm_le_cap : (activeM - outerPos - 1) * innerStepCap cfg ch1.nodeUB ≤ cfg.beta * innerStepCap cfg ch1.nodeUB :=
    Nat.mul_le_mul_right _ hlen_le
  rcases hresM with ⟨ochM, icM, hrelM, hochM, heqM, invM⟩ | ⟨hdropM, invDrop⟩
  · -- `blk28` (pos = activeM - 1 -> `IDX_W2_INNER_TOUR_END`) → `blk30`
    have hpos_eq : outerPos + (activeM - outerPos - 1) = activeM - 1 := by omega
    rw [hpos_eq] at invM
    obtain ⟨s1, bs1, hc1, hbs1, hpc1, hReal1, hWords1, _, hsl1, h1_29, h1_30⟩ :=
      blk28_w2InnerLoop_at hs.cfg_valid (by omega) (by omega) (by omega) invM.pM invM.pIPos
        sM invM.pc invM.reg29 invM.reg30 invM.baseReal invM.wordVal (hs.access hkp hp)
    rw [ite_eq_right (by omega : ¬ (activeM - 1 < activeM - 1))] at hpc1
    obtain ⟨s2, bs2, w2, hc2, hbs2, hpc2, hReal2, hWords2, h2_p04, h2_p5, h2_cont, hsl2, h2_29, h2_30⟩ :=
      blk30_w2InnerTourEnd_at icM hs.cfg_valid (by omega) invM.pPos invM.pITour invM.pIChanged
        s1 hpc1 h1_29 h1_30 hReal1 hWords1 (hs.access hkp hp)
    have h2_dest : s2.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
      (hsl2 1 (by decide)).trans ((hsl1 1 (by decide)).trans invM.slotDest)
    have h2_dim : s2.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k :=
      (hsl2 2 (by decide)).trans ((hsl1 2 (by decide)).trans invM.slotDim)
    refine ⟨bM, s2, _, _, cM, w2, (hcM.trans hc1).trans hc2, by omega, by omega,
      Or.inl ⟨ochM, icM, hrelM, hochM, heqM, ?_, ?_⟩⟩
    · intro hct
      rw [hct] at hpc2
      obtain ⟨h2_p6, h2_p7⟩ := h2_cont hct
      exact ⟨hpc2, h2_29, h2_30, h2_dest, h2_dim, hReal2, hWords2,
        (h2_p04 0 (by decide)).trans invM.pMode, (h2_p04 1 (by decide)).trans invM.pTour,
        (h2_p04 2 (by decide)).trans invM.pPos, (h2_p04 3 (by decide)).trans invM.pChanged,
        (h2_p04 4 (by decide)).trans invM.pM, h2_p5, h2_p6, by simpa using h2_p7,
        invM.consts, invM.constOne, invM.nativeState, invM.memLattice, invM.fullDet, invM.goodBlock⟩
    · intro hcf
      rw [hcf] at hpc2
      exact ⟨hpc2, h2_29, h2_30, h2_dest, h2_dim, hReal2, hWords2,
        (h2_p04 0 (by decide)).trans invM.pMode, (h2_p04 1 (by decide)).trans invM.pTour,
        (h2_p04 2 (by decide)).trans invM.pPos, (h2_p04 3 (by decide)).trans invM.pChanged,
        (h2_p04 4 (by decide)).trans invM.pM, invM.consts, invM.constOne,
        invM.nativeState, invM.memLattice, invM.fullDet, invM.goodBlock⟩
  · exact ⟨bM, sM, stM, cyM, cM, wM, hcM, by omega, by omega, Or.inr ⟨hdropM, invDrop⟩⟩

/-- One inner Stage-1 epoch (up to `4` tours from `innerTour = 0`), either terminating cleanly at
`IDX_W2_TRIM_CHECK` with `WindowBkzRunRel ... 4` OR resetting on a dual-boundary drop! -/
private theorem w2g_inner_epoch_at {maxDim S a b p k outerTour outerPos stopOrig activeM : Nat}
    {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b) (hw3 : cfg.w3Mode = false) (hβ40 : 40 ≤ cfg.beta) (hβ64 : cfg.beta ≤ 64)
    (ch1 : ChernoffSpec 40)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hgt40 : outerPos + 40 < activeM) (hm_le_stop : activeM ≤ stopOrig) (hstop_le : stopOrig ≤ k)
    (hstop_beta : stopOrig - outerPos ≤ cfg.beta)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (hpost40 : postInsertBoundCheck99Geom p k 40 (2 ^ 544) = true)
    (bOrig bStart : Hex.Matrix Int k k) (hStartInd : bStart.independent) (rem : Nat) :
    ∀ (tDone : Nat) (hsum : tDone + rem = 4) (hrem : 1 ≤ rem) (outerChanged : Bool)
      (bCur : Hex.Matrix Int k k)
      (hRunPrev : WindowBkzRunRel hk1 (by omega : 2 ≤ 40) outerPos activeM (by omega) (99 / 100) (by norm_num) (by norm_num) bStart bCur tDone)
      (s0 : State) (c0 : Cell → Int) (w0 : BkzWord → Word)
      (inv0 : InnerInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bOrig
        outerTour outerPos stopOrig activeM tDone outerPos outerChanged false bCur s0 c0 w0),
      ∃ (bEnd : Hex.Matrix Int k k) (t : State) (steps cycles : Nat) (cEnd : Cell → Int) (wEnd : BkzWord → Word),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
        steps ≤ rem * (cfg.beta * innerStepCap cfg ch1.nodeUB + 60) ∧
        cycles ≤ rem * (cfg.beta * innerStepCap cfg ch1.nodeUB + 60) ∧
        (
          (∃ (och : Bool),
            t.pc = pcAt IDX_W2_TRIM_CHECK ∧
            t.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧ t.getReg .x30 = BitVec.ofNat 64 k ∧
            t.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
            t.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k ∧
            CellHeap64.Realizes t (bkzHeap p k a b) cEnd ∧
            (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg (bkzHeap p k a b)) = wEnd w) ∧
            wEnd ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 2 ∧
            wEnd ⟨.persist, PERSIST_TOUR⟩ = BitVec.ofNat 64 outerTour ∧
            wEnd ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 outerPos ∧
            wEnd ⟨.persist, PERSIST_CHANGED⟩ = BitVec.ofNat 64 (if och then 1 else 0) ∧
            wEnd ⟨.persist, PERSIST_INNER_M⟩ = BitVec.ofNat 64 activeM ∧
            CellLovasz64.Constants cEnd ∧ cEnd constantOne = 1 ∧
            (∃ sState : Hex.Internal.LLLState k k, sState.b = bEnd ∧ TargetBounds.Boundary sState ∧
              Hex.isLLLReduced bEnd (99 / 100) (1 / 2) ∧ Controller64.NativeView (CellPlan64.project cEnd) sState) ∧
            (∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bEnd v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v) ∧
            Hex.GramSchmidt.Int.gramDet bEnd k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl ∧
            GoodBlockInv bOrig bEnd outerPos stopOrig activeM ∧
            (och = false → bEnd = bCur ∧ outerChanged = false) ∧
            WindowBkzRunRel hk1 (by omega : 2 ≤ 40) outerPos activeM (by omega) (99 / 100) (by norm_num) (by norm_num) bStart bEnd 4)
          ∨
          (100 * (Hex.GramSchmidt.Int.gramDet bEnd outerPos (by omega) * Hex.GramSchmidt.Int.gramDet bEnd activeM (by omega)) <
            99 * (Hex.GramSchmidt.Int.gramDet bStart outerPos (by omega) * Hex.GramSchmidt.Int.gramDet bStart activeM (by omega)) ∧
           InnerInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bOrig
              outerTour outerPos stopOrig activeM 0 outerPos true false bEnd t cEnd wEnd)
        ) := by
  induction rem with
  | zero => intro _ _ hrem; omega
  | succ rem' ih =>
    intro tDone hsum _ outerChanged bCur hRunPrev s0 c0 w0 inv0
    obtain ⟨bMid, s1, st1, cy1, c1, w1, hc1, hst1, hcy1, hres1⟩ :=
      w2g_inner_tour_at hs hw3 hβ40 hβ64 ch1 hk1 hkp hp hgt40 hm_le_stop hstop_le hstop_beta (by omega)
        basis hinput hpost40 outerChanged bOrig bCur s0 c0 w0 inv0
    have hmul : (cfg.beta * innerStepCap cfg ch1.nodeUB + 60) + rem' * (cfg.beta * innerStepCap cfg ch1.nodeUB + 60) =
        (rem' + 1) * (cfg.beta * innerStepCap cfg ch1.nodeUB + 60) := by ring
    have h1_le : cfg.beta * innerStepCap cfg ch1.nodeUB + 60 ≤ (rem' + 1) * (cfg.beta * innerStepCap cfg ch1.nodeUB + 60) :=
      Nat.le_mul_of_pos_left _ (by omega)
    rcases hres1 with ⟨och1, ic1, htour1, hoch1, heq1, hContT, hContF⟩ | ⟨hdrop1, invDrop⟩
    · by_cases hcont : (ic1 && decide (tDone + 1 < 4)) = true
      · have hrem' : 1 ≤ rem' := by
          cases ic1 <;> simp at hcont; omega
        have hRunMid := WindowBkzRunRel.step hRunPrev htour1
        obtain ⟨bEnd, s2, st2, cy2, c2, w2, hc2, hst2, hcy2, hres2⟩ :=
          ih (tDone + 1) (by omega) hrem' och1 bMid hRunMid s1 c1 w1 (hContT hcont)
        rcases hres2 with ⟨och2, hpc2, h2_29, h2_30, h2_dest, h2_dim, hR2, hW2, hp0, hp1, hp2, hp3, hp4,
            hCo2, hC1, hNat2, hLat2, hFull2, hGB2, heq2, hRun2⟩ | ⟨hdrop2, invDrop2⟩
        · refine ⟨bEnd, s2, st1 + st2, cy1 + cy2, c2, w2, hc1.trans hc2, by omega, by omega,
            Or.inl ⟨och2, hpc2, h2_29, h2_30, h2_dest, h2_dim, hR2, hW2, hp0, hp1, hp2, hp3, hp4,
              hCo2, hC1, hNat2, hLat2, hFull2, hGB2, ?_, hRun2⟩⟩
          intro hoch2f
          have ⟨_, hoch1f⟩ := heq2 hoch2f
          cases ic1
          · simp at hcont
          · rw [hoch1] at hoch1f; simp at hoch1f
        · exact ⟨bEnd, s2, st1 + st2, cy1 + cy2, c2, w2, hc1.trans hc2, by omega, by omega, Or.inr ⟨hdrop2, invDrop2⟩⟩
      · have hcf : (ic1 && decide (tDone + 1 < 4)) = false := Bool.eq_false_iff.mpr hcont
        obtain ⟨hpc1, h1_29, h1_30, h1_dest, h1_dim, hR1, hW1, hp0, hp1, hp2, hp3, hp4,
            hCo1, hC1, hNat1, hLat1, hFull1, hGB1⟩ := hContF hcf
        have hRunEnd : WindowBkzRunRel hk1 (by omega : 2 ≤ 40) outerPos activeM (by omega) (99 / 100) (by norm_num) (by norm_num) bStart bMid 4 := by
          cases ic1 with
          | false =>
            have hbm : bMid = bCur := heq1 rfl
            rw [hbm] at htour1 ⊢
            exact WindowBkzRunRel.earlyExit hRunPrev (by omega) htour1
          | true =>
            have ht4 : tDone + 1 = 4 := by simp at hcf; omega
            rw [← ht4]; exact WindowBkzRunRel.step hRunPrev htour1
        refine ⟨bMid, s1, st1, cy1, c1, w1, hc1, by omega, by omega,
          Or.inl ⟨och1, hpc1, h1_29, h1_30, h1_dest, h1_dim, hR1, hW1, hp0, hp1, hp2, hp3, hp4,
            hCo1, hC1, hNat1, hLat1, hFull1, hGB1, ?_, hRunEnd⟩⟩
        intro hoch1f
        rw [hoch1] at hoch1f
        cases outerChanged <;> cases ic1 <;> simp at hoch1f
        exact ⟨heq1 rfl, rfl⟩
    · have hDp_eq := windowBkzRunRel_Dlo (by omega : outerPos ≤ activeM) hRunPrev
      have hDm_eq := windowBkzRunRel_Dhi hRunPrev
      rw [hDp_eq, hDm_eq] at hdrop1
      exact ⟨bMid, s1, st1, cy1, c1, w1, hc1, by omega, by omega, Or.inr ⟨hdrop1, invDrop⟩⟩

/-- Full inner Stage-1 execution for ONE window `[outerPos, activeM)` (induction on dual-boundary
reset `fuel` tracking `D[outerPos] * D[activeM]`), terminating cleanly at `IDX_W2_TRIM_CHECK`
with `WindowBkzRunRel ... 4`! -/
private theorem w2g_stageB_inner_resetLoop_at {maxDim S a b p k outerTour outerPos stopOrig activeM : Nat}
    {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b) (hw3 : cfg.w3Mode = false) (hβ40 : 40 ≤ cfg.beta) (hβ64 : cfg.beta ≤ 64)
    (ch1 : ChernoffSpec 40)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hgt40 : outerPos + 40 < activeM) (hm_le_stop : activeM ≤ stopOrig) (hstop_le : stopOrig ≤ k)
    (hstop_beta : stopOrig - outerPos ≤ cfg.beta)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (hpost40 : postInsertBoundCheck99Geom p k 40 (2 ^ 544) = true)
    (bOrig : Hex.Matrix Int k k) (fuel : Nat) :
    ∀ (outerChanged : Bool) (bCur : Hex.Matrix Int k k)
      (hfuel : 99 ^ fuel * (Hex.GramSchmidt.Int.gramDet bCur outerPos (by omega) *
          Hex.GramSchmidt.Int.gramDet bCur activeM (by omega)) < 100 ^ fuel)
      (s0 : State) (c0 : Cell → Int) (w0 : BkzWord → Word)
      (inv0 : InnerInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bOrig
        outerTour outerPos stopOrig activeM 0 outerPos outerChanged false bCur s0 c0 w0),
      ∃ (bStart bOut : Hex.Matrix Int k k) (och : Bool) (t : State) (steps cycles : Nat)
        (cOut : Cell → Int) (wOut : BkzWord → Word),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
        steps ≤ (fuel + 1) * (4 * (cfg.beta * innerStepCap cfg ch1.nodeUB + 60)) ∧
        cycles ≤ (fuel + 1) * (4 * (cfg.beta * innerStepCap cfg ch1.nodeUB + 60)) ∧
        t.pc = pcAt IDX_W2_TRIM_CHECK ∧
        t.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧ t.getReg .x30 = BitVec.ofNat 64 k ∧
        t.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
        t.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k ∧
        CellHeap64.Realizes t (bkzHeap p k a b) cOut ∧
        (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg (bkzHeap p k a b)) = wOut w) ∧
        wOut ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 2 ∧
        wOut ⟨.persist, PERSIST_TOUR⟩ = BitVec.ofNat 64 outerTour ∧
        wOut ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 outerPos ∧
        wOut ⟨.persist, PERSIST_CHANGED⟩ = BitVec.ofNat 64 (if och then 1 else 0) ∧
        wOut ⟨.persist, PERSIST_INNER_M⟩ = BitVec.ofNat 64 activeM ∧
        CellLovasz64.Constants cOut ∧ cOut constantOne = 1 ∧
        (∃ sState : Hex.Internal.LLLState k k, sState.b = bOut ∧ TargetBounds.Boundary sState ∧
          Hex.isLLLReduced bOut (99 / 100) (1 / 2) ∧ Controller64.NativeView (CellPlan64.project cOut) sState) ∧
        (∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bOut v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v) ∧
        Hex.GramSchmidt.Int.gramDet bOut k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl ∧
        GoodBlockInv bOrig bOut outerPos stopOrig activeM ∧
        (och = false → bOut = bCur ∧ outerChanged = false) ∧
        bStart.independent ∧
        WindowBkzRunRel hk1 (by omega : 2 ≤ 40) outerPos activeM (by omega) (99 / 100) (by norm_num) (by norm_num) bStart bOut 4 := by
  induction fuel with
  | zero =>
    intro _ bCur hfuel _ _ _ inv0
    obtain ⟨sS0, hb0, hB0, _, _⟩ := inv0.nativeState
    have hposP := gramDet_pos_all bCur (hb0 ▸ hB0.independent) outerPos (by omega)
    have hposM := gramDet_pos_all bCur (hb0 ▸ hB0.independent) activeM (by omega)
    have hmul : 1 ≤ Hex.GramSchmidt.Int.gramDet bCur outerPos (by omega) * Hex.GramSchmidt.Int.gramDet bCur activeM (by omega) :=
      Nat.mul_pos hposP hposM
    simp at hfuel; omega
  | succ fuel' ih =>
    intro outerChanged bCur hfuel s0 c0 w0 inv0
    obtain ⟨sS0, hb0, hB0, hRed0, _⟩ := inv0.nativeState
    have hind0 : bCur.independent := hb0 ▸ hB0.independent
    obtain ⟨bMid, s1, st1, cy1, c1, w1, hc1, hst1, hcy1, hres1⟩ :=
      w2g_inner_epoch_at hs hw3 hβ40 hβ64 ch1 hk1 hkp hp hgt40 hm_le_stop hstop_le hstop_beta
        basis hinput hpost40 bOrig bCur hind0 4 0 (Nat.zero_add 4) (by decide) outerChanged bCur
        (WindowBkzRunRel.zero bCur hRed0) s0 c0 w0 inv0
    rcases hres1 with ⟨och, hpc1, h1_29, h1_30, h1_dest, h1_dim, hR1, hW1, hp0, hp1, hp2, hp3, hp4,
        hCo1, hC1, hNat1, hLat1, hFull1, hGB1, heq1, hRun1⟩ | ⟨hdrop1, invDrop⟩
    · have hle : 4 * (cfg.beta * innerStepCap cfg ch1.nodeUB + 60) ≤
          (fuel' + 1 + 1) * (4 * (cfg.beta * innerStepCap cfg ch1.nodeUB + 60)) :=
        Nat.le_mul_of_pos_left _ (by omega)
      exact ⟨bCur, bMid, och, s1, st1, cy1, c1, w1, hc1, hst1.trans hle, hcy1.trans hle,
        hpc1, h1_29, h1_30, h1_dest, h1_dim, hR1, hW1, hp0, hp1, hp2, hp3, hp4,
        hCo1, hC1, hNat1, hLat1, hFull1, hGB1, heq1, hind0, hRun1⟩
    · have hposProd : 0 < Hex.GramSchmidt.Int.gramDet bCur outerPos (by omega) * Hex.GramSchmidt.Int.gramDet bCur activeM (by omega) :=
        Nat.mul_pos (gramDet_pos_all bCur hind0 outerPos (by omega)) (gramDet_pos_all bCur hind0 activeM (by omega))
      obtain ⟨f'', hfEq, hfuel'⟩ := reset_fuel_step hfuel hposProd hdrop1
      have hfEq' : f'' = fuel' := by omega
      rw [hfEq'] at hfuel'
      obtain ⟨bStart, bOut, och2, s2, st2, cy2, c2, w2, hc2, hst2, hcy2,
          hpc2, h2_29, h2_30, h2_dest, h2_dim, hR2, hW2, hp0, hp1, hp2, hp3, hp4,
          hCo2, hC1, hNat2, hLat2, hFull2, hGB2, heq2, hStartInd, hRun2⟩ :=
        ih true bMid hfuel' s1 c1 w1 invDrop
      have hmul : 4 * (cfg.beta * innerStepCap cfg ch1.nodeUB + 60) +
          (fuel' + 1) * (4 * (cfg.beta * innerStepCap cfg ch1.nodeUB + 60)) =
          (fuel' + 1 + 1) * (4 * (cfg.beta * innerStepCap cfg ch1.nodeUB + 60)) := by ring
      exact ⟨bStart, bOut, och2, s2, st1 + st2, cy1 + cy2, c2, w2, hc1.trans hc2, by omega, by omega,
        hpc2, h2_29, h2_30, h2_dest, h2_dim, hR2, hW2, hp0, hp1, hp2, hp3, hp4,
        hCo2, hC1, hNat2, hLat2, hFull2, hGB2, (fun hf => by have := (heq2 hf).2; cases this), hStartInd, hRun2⟩

/-- Stage-B tail-trim loop (induction on `d = activeM - outerPos - 40`): starts at `IDX_W2_INNER_LOOP`
with `40 < activeM - outerPos` and ends at `IDX_W2_STAGE2_LAUNCH` with `mFinal ≤ activeM`,
preserving `GoodBlockInv` and guaranteeing EITHER `mFinal - outerPos ≤ 40` OR
(`40 < mFinal - outerPos` ∧ `D[mFinal]*D[outerPos] ≤ D[mFinal-1]*D[outerPos+1]` ∧ `WindowBkzRunRel ... 4`)! -/
private theorem w2g_stageB_trimLoop_at {maxDim S a b p k outerTour outerPos stopOrig : Nat}
    {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b) (hw3 : cfg.w3Mode = false) (hβ40 : 40 ≤ cfg.beta) (hβ64 : cfg.beta ≤ 64)
    (ch1 : ChernoffSpec 40)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hstop_le : stopOrig ≤ k) (hstop_beta : stopOrig - outerPos ≤ cfg.beta)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (hpost40 : postInsertBoundCheck99Geom p k 40 (2 ^ 544) = true)
    (bOrig : Hex.Matrix Int k k) (d : Nat) :
    ∀ (activeM : Nat) (hm_le : activeM ≤ stopOrig) (hdm : activeM = outerPos + 40 + d) (hd : 1 ≤ d)
      (outerChanged : Bool) (bCur : Hex.Matrix Int k k)
      (s0 : State) (c0 : Cell → Int) (w0 : BkzWord → Word)
      (inv0 : InnerInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bOrig
        outerTour outerPos stopOrig activeM 0 outerPos outerChanged false bCur s0 c0 w0),
      ∃ (mFinal : Nat) (hmF_lo : outerPos + 2 ≤ mFinal) (hmF_hi : mFinal ≤ activeM)
        (bPre : Hex.Matrix Int k k) (och : Bool) (t : State) (steps cycles : Nat)
        (cPre : Cell → Int) (wPre : BkzWord → Word),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
        steps ≤ d * innerResetPhaseCap cfg maxDim ch1.nodeUB ∧
        cycles ≤ d * innerResetPhaseCap cfg maxDim ch1.nodeUB ∧
        t.pc = pcAt IDX_W2_STAGE2_LAUNCH ∧
        t.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧ t.getReg .x30 = BitVec.ofNat 64 k ∧
        t.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
        t.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k ∧
        CellHeap64.Realizes t (bkzHeap p k a b) cPre ∧
        (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg (bkzHeap p k a b)) = wPre w) ∧
        wPre ⟨.persist, PERSIST_TOUR⟩ = BitVec.ofNat 64 outerTour ∧
        wPre ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 outerPos ∧
        wPre ⟨.persist, PERSIST_CHANGED⟩ = BitVec.ofNat 64 (if och then 1 else 0) ∧
        wPre ⟨.persist, PERSIST_INNER_M⟩ = BitVec.ofNat 64 mFinal ∧
        CellLovasz64.Constants cPre ∧ cPre constantOne = 1 ∧
        (∃ sState : Hex.Internal.LLLState k k, sState.b = bPre ∧ TargetBounds.Boundary sState ∧
          Hex.isLLLReduced bPre (99 / 100) (1 / 2) ∧ Controller64.NativeView (CellPlan64.project cPre) sState) ∧
        (∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bPre v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v) ∧
        Hex.GramSchmidt.Int.gramDet bPre k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl ∧
        GoodBlockInv bOrig bPre outerPos stopOrig mFinal ∧
        (och = false → bPre = bCur ∧ outerChanged = false) ∧
        (mFinal - outerPos ≤ 40 ∨
          (40 < mFinal - outerPos ∧
           Hex.GramSchmidt.Int.gramDet bPre mFinal (by omega) * Hex.GramSchmidt.Int.gramDet bPre outerPos (by omega) ≤
             Hex.GramSchmidt.Int.gramDet bPre (mFinal - 1) (by omega) * Hex.GramSchmidt.Int.gramDet bPre (outerPos + 1) (by omega) ∧
           ∃ bStart : Hex.Matrix Int k k, bStart.independent ∧
             WindowBkzRunRel hk1 (by omega : 2 ≤ 40) outerPos mFinal (by omega) (99 / 100) (by norm_num) (by norm_num) bStart bPre 4)) := by
  have hk_cfg : k ≤ cfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have acc := hs.access hkp hp
  induction d with
  | zero => intro _ _ _ hd; omega
  | succ d' ih =>
    intro activeM hm_le hdm _ outerChanged bCur s0 c0 w0 inv0
    obtain ⟨sS0, hb0, hB0, _, _⟩ := inv0.nativeState
    have hfuel0 := det_prod_init_reset_fuel (pos := outerPos) (m := activeM) (hkm := hkp.trans hp) (hpos := by omega) (hmk := by omega) sS0 hB0
    rw [hb0] at hfuel0
    obtain ⟨bStart, bEnd, och1, s1, st1, cy1, c1, w1, hc1, hst1, hcy1,
        hpc1, h1_29, h1_30, h1_dest, h1_dim, hR1, hW1, h1_p0, h1_p1, h1_p2, h1_p3, h1_p4,
        hCo1, hC1_1, ⟨sS1, hb1, hB1, hRed1, hV1⟩, hLat1, hFull1, hGB1, heq1, hStartInd, hRun1⟩ :=
      w2g_stageB_inner_resetLoop_at hs hw3 hβ40 hβ64 ch1 hk1 hkp hp (by omega) hm_le hstop_le hstop_beta
        basis hinput hpost40 bOrig (resetFuelMax maxDim) outerChanged bCur hfuel0 s0 c0 w0 inv0
    have hc1_det : ∀ j (hj : j ≤ k), c1 ⟨.determinant, j⟩ = (Hex.GramSchmidt.Int.gramDet bEnd j hj : Int) := fun j hj => by
      change CellPlan64.project c1 (.determinant j) = _
      rw [hV1.determinant ⟨j, by omega⟩, hB1.valid.d_eq j (by omega), hb1]
    have hdetLt : ∀ j (hj : j ≤ k), (c1 ⟨.determinant, j⟩).natAbs < 2 ^ (32 * detLimbBound cfg) := fun j hj => by
      have := det_natAbs_lt_full hk_cfg hB1 ⟨j, by omega⟩
      rwa [hc1_det j hj, ← hb1, ← hB1.valid.d_eq j (by omega)]
    -- Block 31: tail-trim check `D[activeM]*D[outerPos] > D[activeM-1]*D[outerPos+1]`
    obtain ⟨s2, bs2, cy2, c2, w2, hc2, hbs2, hcy2, hpc2, hR2, hNW2, hW2, h2_p03, h2_p4, h2_loop, hsl12, h2_29, h2_30⟩ :=
      blk31_w2TrimCheck_at hs.cfg_valid (by omega) (by omega) (by omega) hk_cfg h1_p2 h1_p4
        (hdetLt activeM (by omega)) (hdetLt outerPos (by omega)) (hdetLt (activeM - 1) (by omega)) (hdetLt (outerPos + 1) (by omega))
        s1 hpc1 h1_29 h1_30 hR1 hW1 acc
    have hV2 : Controller64.NativeView (CellPlan64.project c2) sS1 :=
      ⟨fun i j => (hNW2 (CellStaging64.basis i.val j.val) (by simp [CellStaging64.basis])).trans (hV1.basis i j),
       fun i j hlt => (hNW2 (CellStaging64.nu i.val j.val) (by simp [CellStaging64.nu])).trans (hV1.coefficient i j hlt),
       fun i => (hNW2 ⟨.determinant, i.val⟩ (by simp)).trans (hV1.determinant i)⟩
    have hCo2 : CellLovasz64.Constants c2 :=
      ⟨(hNW2 CellLovasz64.constantThree (by decide)).trans hCo1.1,
       (hNW2 CellLovasz64.constantFifty (by decide)).trans hCo1.2⟩
    have hC1_2 : c2 constantOne = 1 := (hNW2 constantOne (by decide)).trans hC1_1
    have h2_dest : s2.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
      (hsl12 1 (by decide)).trans h1_dest
    have h2_dim : s2.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k :=
      (hsl12 2 (by decide)).trans h1_dim
    have h1ph_st : st1 + bs2 ≤ innerResetPhaseCap cfg maxDim ch1.nodeUB := by unfold innerResetPhaseCap trimCheckCap; omega
    have h1ph_cy : cy1 + cy2 ≤ innerResetPhaseCap cfg maxDim ch1.nodeUB := by unfold innerResetPhaseCap trimCheckCap; omega
    have hle_d : innerResetPhaseCap cfg maxDim ch1.nodeUB ≤ (d' + 1) * innerResetPhaseCap cfg maxDim ch1.nodeUB :=
      Nat.le_mul_of_pos_left _ (by omega)
    by_cases htrim : c1 ⟨.determinant, activeM - 1⟩ * c1 ⟨.determinant, outerPos + 1⟩ <
        c1 ⟨.determinant, activeM⟩ * c1 ⟨.determinant, outerPos⟩
    · have htr_t : decide (c1 ⟨.determinant, activeM - 1⟩ * c1 ⟨.determinant, outerPos + 1⟩ <
          c1 ⟨.determinant, activeM⟩ * c1 ⟨.determinant, outerPos⟩) = true := decide_eq_true htrim
      rw [htr_t] at hpc2 h2_p4 h2_loop
      have htrimNat : Hex.GramSchmidt.Int.gramDet bEnd (activeM - 1) (by omega) * Hex.GramSchmidt.Int.gramDet bEnd (outerPos + 1) (by omega) <
          Hex.GramSchmidt.Int.gramDet bEnd activeM (by omega) * Hex.GramSchmidt.Int.gramDet bEnd outerPos (by omega) := by
        rw [hc1_det (activeM - 1) (by omega), hc1_det (outerPos + 1) (by omega), hc1_det activeM (by omega), hc1_det outerPos (by omega)] at htrim
        exact_mod_cast htrim
      have hGB_trim : GoodBlockInv bOrig bEnd outerPos stopOrig (activeM - 1) :=
        goodBlockInv_trim hGB1 (by omega) htrimNat.le
      by_cases hd0 : d' = 0
      · have hnot40 : ¬ (40 < activeM - 1 - outerPos) := by omega
        simp only [Bool.true_and, decide_eq_false hnot40, Bool.false_eq_true, ↓reduceIte] at hpc2 h2_p4
        exact ⟨activeM - 1, by omega, by omega, bEnd, och1, s2, st1 + bs2, cy1 + cy2, c2, w2,
          hc1.trans hc2, by omega, by omega, hpc2, h2_29, h2_30, h2_dest, h2_dim, hR2, hW2,
          (h2_p03 1 (by decide)).trans h1_p1, (h2_p03 2 (by decide)).trans h1_p2,
          (h2_p03 3 (by decide)).trans h1_p3, h2_p4, hCo2, hC1_2, ⟨sS1, hb1, hB1, hRed1, hV2⟩,
          hLat1, hFull1, hGB_trim, heq1, Or.inl (by omega)⟩
      · have hgt40' : 40 < activeM - 1 - outerPos := by omega
        simp only [Bool.true_and, decide_eq_true hgt40', ↓reduceIte] at hpc2 h2_p4 h2_loop
        obtain ⟨h2_p5, h2_p6, h2_p7⟩ := h2_loop trivial
        have inv2 : InnerInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bOrig
            outerTour outerPos stopOrig (activeM - 1) 0 outerPos och1 false bEnd s2 c2 w2 :=
          ⟨hpc2, h2_29, h2_30, h2_dest, h2_dim, hR2, hW2,
           (h2_p03 0 (by decide)).trans h1_p0, (h2_p03 1 (by decide)).trans h1_p1,
           (h2_p03 2 (by decide)).trans h1_p2, (h2_p03 3 (by decide)).trans h1_p3,
           h2_p4, h2_p5, h2_p6, by simpa using h2_p7,
           hCo2, hC1_2, ⟨sS1, hb1, hB1, hRed1, hV2⟩, hLat1, hFull1, hGB_trim⟩
        obtain ⟨mF, hmF_lo, hmF_hi, bPre, ochF, sEnd, stR, cyR, cEnd, wEnd, hcR, hstR, hcyR,
            hpcE, hE29, hE30, hEdest, hEdim, hRE, hWE, hEp1, hEp2, hEp3, hEp4, hCoE, hC1E, hNatE, hLatE, hFullE, hGBE, heqE, hPreE⟩ :=
          ih (activeM - 1) (by omega) (by omega) (by omega) och1 bEnd s2 c2 w2 inv2
        have hmul : innerResetPhaseCap cfg maxDim ch1.nodeUB + d' * innerResetPhaseCap cfg maxDim ch1.nodeUB =
            (d' + 1) * innerResetPhaseCap cfg maxDim ch1.nodeUB := by ring
        refine ⟨mF, hmF_lo, by omega, bPre, ochF, sEnd, (st1 + bs2) + stR, (cy1 + cy2) + cyR, cEnd, wEnd,
          (hc1.trans hc2).trans hcR, by omega, by omega,
          hpcE, hE29, hE30, hEdest, hEdim, hRE, hWE, hEp1, hEp2, hEp3, hEp4, hCoE, hC1E, hNatE, hLatE, hFullE, hGBE,
          fun hf => by have ⟨hb', ho1f⟩ := heqE hf; have ⟨hb0', ho0f⟩ := heq1 ho1f; exact ⟨hb'.trans hb0', ho0f⟩, hPreE⟩
    · have htr_f : decide (c1 ⟨.determinant, activeM - 1⟩ * c1 ⟨.determinant, outerPos + 1⟩ <
          c1 ⟨.determinant, activeM⟩ * c1 ⟨.determinant, outerPos⟩) = false := decide_eq_false htrim
      simp only [htr_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hpc2 h2_p4
      have htrimLe : Hex.GramSchmidt.Int.gramDet bEnd activeM (by omega) * Hex.GramSchmidt.Int.gramDet bEnd outerPos (by omega) ≤
          Hex.GramSchmidt.Int.gramDet bEnd (activeM - 1) (by omega) * Hex.GramSchmidt.Int.gramDet bEnd (outerPos + 1) (by omega) := by
        rw [hc1_det (activeM - 1) (by omega), hc1_det (outerPos + 1) (by omega), hc1_det activeM (by omega), hc1_det outerPos (by omega)] at htrim
        have : (Hex.GramSchmidt.Int.gramDet bEnd activeM (by omega) : Int) * (Hex.GramSchmidt.Int.gramDet bEnd outerPos (by omega) : Int) ≤
            (Hex.GramSchmidt.Int.gramDet bEnd (activeM - 1) (by omega) : Int) * (Hex.GramSchmidt.Int.gramDet bEnd (outerPos + 1) (by omega) : Int) := by omega
        exact_mod_cast this
      exact ⟨activeM, by omega, le_rfl, bEnd, och1, s2, st1 + bs2, cy1 + cy2, c2, w2,
        hc1.trans hc2, by omega, by omega, hpc2, h2_29, h2_30, h2_dest, h2_dim, hR2, hW2,
        (h2_p03 1 (by decide)).trans h1_p1, (h2_p03 2 (by decide)).trans h1_p2,
        (h2_p03 3 (by decide)).trans h1_p3, h2_p4, hCo2, hC1_2, ⟨sS1, hb1, hB1, hRed1, hV2⟩,
        hLat1, hFull1, hGB1, heq1, Or.inr ⟨by omega, htrimLe, bStart, hStartInd, hRun1⟩⟩

/-! ### Stage-B Outer `BKZ-63/64` Position Step, Full Tour & Progressive Scheduler -/

/-- Stage-B outer position step (`IDX_W2_OUTER_LOOP` with `outerTour ≥ cfg.tours1`):
runs direct `s ≤ 40` OR Balanced-LLL inner Stage-1 + tail-trim + Stage-2 exact SVP (`bkz_enum_at_profile`),
discharging `GenBkzStepRel (β := cfg.beta)` via `goodBlockInv_finish_ce64`! -/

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

private theorem w2g_stageB_posStep_at {maxDim S a b p k outerTour outerPos : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b) (hw3 : cfg.w3Mode = false) (hβ40 : 40 ≤ cfg.beta) (hβ64 : cfg.beta ≤ 64)
    (ht1_lt : cfg.tours1 < 2 ^ 33) (htour_ge : cfg.tours1 ≤ outerTour) (htour_lt : outerTour < 2 ^ 33)
    (ch1 : ChernoffSpec 40) (node2 node2Tail : Nat)
    (hch1_le_tail : ch1.nodeUB ≤ node2Tail) (htail_le_node2 : node2Tail ≤ node2)
    (cFull LloFull LhiFull cTail LloTail LhiTail : Nat)
    (hPrecondFull : ∀ s, 40 < s → s ≤ cfg.beta →
      ChernoffFarkas.shiftedPrecondCheckNat s cFull LloFull LhiFull
        ((gsIterList s 40 2525888 lnGbCENat64 4).getD 1 0) node2 = true)
    (hPrecondTail : ∀ s, 40 < s → s < cfg.beta →
      ChernoffFarkas.shiftedPrecondCheckNat s cTail LloTail LhiTail
        ((gsIterList s 40 2525888 lnGbCENat64 4).getD 1 0) node2Tail = true)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim) (hpos : outerPos + 1 < k)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (hpost40 : postInsertBoundCheck99Geom p k 40 (2 ^ 544) = true)
    (hpost2 : Stage2PostInsertOk maxDim cfg.beta)
    (outerChanged : Bool) (bMat : Hex.Matrix Int k k)
    (s0 : State) (c0 : Cell → Int) (w0 : BkzWord → Word)
    (inv0 : OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis outerTour outerPos outerChanged bMat s0 c0 w0) :
    ∃ (bNext : Hex.Matrix Int k k) (ochNext : Bool) (t : State) (steps cycles : Nat)
      (cNext : Cell → Int) (wNext : BkzWord → Word),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
      steps ≤ stageBPosCap cfg maxDim ch1.nodeUB node2 node2Tail outerPos ∧
      cycles ≤ stageBPosCap cfg maxDim ch1.nodeUB node2 node2Tail outerPos ∧
      GenBkzStepRel (by omega : 1 ≤ k) (by omega : 2 ≤ cfg.beta) outerPos hpos bMat bNext ∧
      (ochNext = false → bNext = bMat ∧ outerChanged = false) ∧
      OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis outerTour (outerPos + 1) ochNext bNext t cNext wNext := by
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hk_cfg : k ≤ cfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have acc := hs.access hkp hp
  let stopB := min (outerPos + cfg.beta) k
  let sB := stopB - outerPos
  have hstopB_le : stopB ≤ k := Nat.min_le_right _ _
  have hstopB_max : stopB ≤ min (outerPos + cfg.beta) maxDim := by dsimp [stopB]; omega
  -- Shared Stage-2 completion from `IDX_COMPUTE_WEIGHTS` on `[outerPos, mF)` (`mF ≤ stopB`)!
  have hFinishStage2 :
      ∀ (mF : Nat) (hmF_lo : outerPos + 2 ≤ mF) (hmF_hi : mF ≤ stopB)
        (bPre : Hex.Matrix Int k k) (ochP : Bool) (sE : State) (cE : Cell → Int) (wE : BkzWord → Word)
        (sSE : Hex.Internal.LLLState k k) (hbE : sSE.b = bPre) (hBE : TargetBounds.Boundary sSE)
        (hRedE : Hex.isLLLReduced bPre (99 / 100) (1 / 2)) (hVE : Controller64.NativeView (CellPlan64.project cE) sSE)
        (hLatE : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bPre v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v)
        (hFullE : Hex.GramSchmidt.Int.gramDet bPre k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl)
        (hGBE : GoodBlockInv bMat bPre outerPos stopB mF)
        (heqE : ochP = false → bPre = bMat ∧ outerChanged = false)
        (hPreE : mF - outerPos ≤ 40 ∨
          (40 < mF - outerPos ∧
           Hex.GramSchmidt.Int.gramDet bPre mF (by omega) * Hex.GramSchmidt.Int.gramDet bPre outerPos (by omega) ≤
             Hex.GramSchmidt.Int.gramDet bPre (mF - 1) (by omega) * Hex.GramSchmidt.Int.gramDet bPre (outerPos + 1) (by omega) ∧
           ∃ bStart : Hex.Matrix Int k k, bStart.independent ∧
             WindowBkzRunRel (by omega : 1 ≤ k) (by omega : 2 ≤ 40) outerPos mF (by omega) (99 / 100) (by norm_num) (by norm_num) bStart bPre 4))
        (hCoE : CellLovasz64.Constants cE) (hC1E : cE constantOne = 1)
        (hpcE : sE.pc = pcAt IDX_COMPUTE_WEIGHTS)
        (hE29 : sE.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b))
        (hE30 : sE.getReg .x30 = BitVec.ofNat 64 k)
        (hEdest : sE.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k))
        (hEdim : sE.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k)
        (hEpos : sE.getMem (slotAddress (bkzHeap p k a b) SLOT_POS) = BitVec.ofNat 64 outerPos)
        (hEstop : sE.getMem (slotAddress (bkzHeap p k a b) SLOT_STOP) = BitVec.ofNat 64 mF)
        (hEs : sE.getMem (slotAddress (bkzHeap p k a b) SLOT_S) = BitVec.ofNat 64 (mF - outerPos))
        (hEf : sE.getMem (slotAddress (bkzHeap p k a b) SLOT_FOUND) = BitVec.ofNat 64 0)
        (hRE : CellHeap64.Realizes sE (bkzHeap p k a b) cE)
        (hWE : ∀ w : BkzWord, w.placed cfg → sE.getMem (w.address cfg (bkzHeap p k a b)) = wE w)
        (hp0 : wE ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 1)
        (hp1 : wE ⟨.persist, PERSIST_TOUR⟩ = BitVec.ofNat 64 outerTour)
        (hp2 : wE ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 outerPos)
        (hp3 : wE ⟨.persist, PERSIST_CHANGED⟩ = BitVec.ofNat 64 (if ochP then 1 else 0))
        (nodeCap : Nat) (hnodeCap : (if mF - outerPos ≤ 40 then ch1.nodeUB else if outerPos + cfg.beta ≤ maxDim then node2 else node2Tail) ≤ nodeCap),
        ∃ (bNext : Hex.Matrix Int k k) (ochNext : Bool) (t : State) (st cy : Nat) (cNext : Cell → Int) (wNext : BkzWord → Word),
          Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) sE t st cy ∧
          st ≤ enumCyclesBoundOf cfg (hlLimbsAt maxDim (min (outerPos + cfg.beta) maxDim)) nodeCap +
            insertCyclesCap cfg + CellRiscv64.coreBudget + 100 ∧
          cy ≤ enumCyclesBoundOf cfg (hlLimbsAt maxDim (min (outerPos + cfg.beta) maxDim)) nodeCap +
            insertCyclesCap cfg + CellRiscv64.coreBudget + 100 ∧
          GenBkzStepRel (by omega : 1 ≤ k) (by omega : 2 ≤ cfg.beta) outerPos hpos bMat bNext ∧
          (ochNext = false → bNext = bMat ∧ outerChanged = false) ∧
          OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis outerTour (outerPos + 1) ochNext bNext t cNext wNext := by
    intro mF hmF_lo hmF_hi bPre ochP sE cE wE sSE hbE hBE hRedE hVE hLatE hFullE hGBE heqE hPreE hCoE hC1E
      hpcE hE29 hE30 hEdest hEdim hEpos hEstop hEs hEf hRE hWE hp0 hp1 hp2 hp3 nodeCap hnodeCap
    have hmF_le_k : mF ≤ k := hmF_hi.trans hstopB_le
    have hmF_le_max : mF ≤ min (outerPos + cfg.beta) maxDim := hmF_hi.trans hstopB_max
    have hsF_le_beta : mF - outerPos ≤ cfg.beta := by dsimp [stopB] at hmF_hi; omega
    let L := hlLimbsAt maxDim mF
    have hL_mono := hlLimbsAt_mono_stop hmF_le_max (Nat.min_le_right _ _)
    have hdetL : ∀ j : Fin (k + 1), j.val ≤ mF → ((sSE.d.get j : Int)).natAbs < 2 ^ (32 * L) :=
      fun j hj => det_natAbs_lt_hlLimbs (by omega) hkp hp hmF_le_k basis hinput sSE hBE
        (by rw [hbE]; exact hRedE) (by rw [hbE]; exact hFullE) j hj
    have hctx : EnumCtx cfg L (some (bkzExtRegs cfg p k S a b)) (bkzHeap p k a b) k outerPos mF sSE :=
      ⟨hs.cfg_valid, hlLimbsAt_pos maxDim mF, hlLimbs_le_det (hmF_le_k.trans (hkp.trans hp)) hs.dim_le_cfg,
       hk_cfg, by omega, hmF_le_k, hsF_le_beta, hBE, hdetL, by rw [hbE]; exact hRedE, acc⟩
    -- Build certified `ChernoffProfile (mF - outerPos) (blockGsRatio sSE outerPos mF hmF_le_k)` with `nodeUB ≤ nodeCap`!
    have hprof : ∃ ch : ChernoffProfile (mF - outerPos) (blockGsRatio sSE outerPos mF hmF_le_k), ch.nodeUB ≤ nodeCap := by
      rcases hPreE with hle40 | ⟨hgt40, htrimLe, bStart, hStartInd, hRun⟩
      · rw [ite_eq_left hle40] at hnodeCap
        exact ⟨ch1.toProfile (by omega) hle40 (fun u hu => blockGsRatio_lll_pow hctx u hu), hnodeCap⟩
      · rw [ite_eq_right (by omega : ¬ (mF - outerPos ≤ 40))] at hnodeCap
        set u1Nat := (gsIterList (mF - outerPos) 40 2525888 lnGbCENat64 4).getD 1 0
        have hgt1 := windowBkzRunRel_ce64_gsVec_le (by omega : 40 ≤ 64) (by omega) hmF_le_k hRun hStartInd 1 (by omega)
        have hvol := hermite_vol_exp_of_gTildeWin_le bPre (hbE ▸ hBE.independent) (by omega) hmF_le_k hgt1
        have hprod := blockGsRatio_prod sSE hBE.valid hBE.independent outerPos mF (by omega) hmF_le_k
        have hherm : (1 : ℝ) ≤ (Real.exp ((u1Nat : ℝ) / (2 * 16777216))) ^ (2 * (mF - outerPos)) *
            ∏ u ∈ Finset.range (mF - outerPos), blockGsRatio sSE outerPos mF hmF_le_k u := by
          rw [div_div, mul_comm (16777216 : ℝ) 2] at hvol
          rw [hprod, hbE]; exact hvol
        have htrim' : Hex.GramSchmidt.Int.gramDet sSE.b mF hmF_le_k * Hex.GramSchmidt.Int.gramDet sSE.b outerPos (by omega) ≤
            Hex.GramSchmidt.Int.gramDet sSE.b (mF - 1) (by omega) * Hex.GramSchmidt.Int.gramDet sSE.b (outerPos + 1) (by omega) := by
          rw [hbE]; exact htrimLe
        by_cases hfull : outerPos + cfg.beta ≤ maxDim
        · rw [ite_eq_left hfull] at hnodeCap
          refine ⟨ChernoffFarkas.mkShiftedPrecondProfile (hPrecondFull (mF - outerPos) hgt40 hsF_le_beta)
            (fun u hu => blockGsRatio_pos sSE hBE.valid hBE.independent outerPos mF (by omega) hmF_le_k u hu)
            (blockGsRatio_zero sSE hBE.valid hBE.independent outerPos mF (by omega) hmF_le_k)
            (fun u hu => blockGsRatio_lll_step sSE hBE.valid hBE.independent (hbE ▸ hRedE) outerPos mF (by omega) hmF_le_k u hu)
            (blockGsRatio_trim sSE hBE.valid hBE.independent outerPos mF (by omega) hmF_le_k htrim')
            hherm, hnodeCap⟩
        · rw [ite_eq_right hfull] at hnodeCap
          have hlt_beta : mF - outerPos < cfg.beta := by
            have := hmF_le_k.trans (hkp.trans hp); omega
          refine ⟨ChernoffFarkas.mkShiftedPrecondProfile (hPrecondTail (mF - outerPos) hgt40 hlt_beta)
            (fun u hu => blockGsRatio_pos sSE hBE.valid hBE.independent outerPos mF (by omega) hmF_le_k u hu)
            (blockGsRatio_zero sSE hBE.valid hBE.independent outerPos mF (by omega) hmF_le_k)
            (fun u hu => blockGsRatio_lll_step sSE hBE.valid hBE.independent (hbE ▸ hRedE) outerPos mF (by omega) hmF_le_k u hu)
            (blockGsRatio_trim sSE hBE.valid hBE.independent outerPos mF (by omega) hmF_le_k htrim')
            hherm, hnodeCap⟩
    obtain ⟨ch, hch_le⟩ := hprof
    obtain ⟨found, zBest, s1, st1, cy1, c1, w1, hc1, hst1, hcy1, hpc1, hR1, hW1,
        hNW1, hPer1, hsl01, h1_29, h1_30, hBestZ1, hzNe, hz51, hOpt1, hLt1, hEqU0⟩ :=
      bkz_enum_at_profile hctx ch hβ64 hVE hC1E sE hpcE hE29 hEpos hEstop hEs hEf hRE hWE hw3
    have henum_le : enumCyclesBoundOf cfg L ch.nodeUB ≤
        enumCyclesBoundOf cfg (hlLimbsAt maxDim (min (outerPos + cfg.beta) maxDim)) nodeCap :=
      (enumCyclesBoundOf_mono_L hL_mono).trans (enumCyclesBoundOf_mono_node hch_le)
    have hst1' := hst1.trans henum_le
    have hcy1' := hcy1.trans henum_le
    have h1_dest := (hsl01 1 (by decide)).trans hEdest
    have h1_dim := (hsl01 2 (by decide)).trans hEdim
    have h1_p0 := (hPer1 0 (by decide)).trans hp0
    have h1_p1 := (hPer1 1 (by decide)).trans hp1
    have h1_p2 := (hPer1 2 (by decide)).trans hp2
    have h1_p3 := (hPer1 3 (by decide)).trans hp3
    have hofValid : (Hex.Internal.LLLState.ofBasis bPre).Valid := HexLLLTheory.LLLState.ofBasis_valid bPre
    have hnorm_of : ∀ w : Fin (mF - outerPos) → Int,
        blockClearedNorm (Hex.Internal.LLLState.ofBasis bPre) outerPos mF hmF_le_k w =
          blockClearedNorm sSE outerPos mF hmF_le_k w := fun w =>
      blockClearedNorm_eq_of_valid (Hex.Internal.LLLState.ofBasis bPre) sSE hofValid hBE.valid hbE.symm outerPos mF hmF_le_k w
    have hcb := init_add_native_le_coreBudget
    cases found with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hpc1
      obtain ⟨s1t, hc1t, hpc1t, hm1t, hr1t⟩ := blk20_tramp_at (cfg := cfg) (regions := some (bkzExtRegs cfg p k S a b)) s1 hpc1
      obtain ⟨s2, bs2, w2, hc2, hbs2, hpc2, hR2, hW2, h2_m1, _, hsl12, h2_29, h2_30⟩ :=
        blk34_w2AfterNoImp_at (innerPos := (w1 ⟨.persist, PERSIST_INNER_POS⟩).toNat)
          hs.cfg_valid hw3 (Or.inl rfl) h1_p0 h1_p2 (by simp) s1t hpc1t ((hr1t .x29).trans h1_29) ((hr1t .x30).trans (h1_30.trans hE30))
          (CellHeap64.realizes_of_memory hR1 hm1t) (fun w hw => (congrFun hm1t _).trans (hW1 w hw)) acc
      simp only [↓reduceIte] at hpc2
      obtain ⟨h2_p2, h2_oth⟩ := h2_m1 rfl
      have hV1 : Controller64.NativeView (CellPlan64.project c1) sSE :=
        ⟨fun i j => (hNW1 (CellStaging64.basis i.val j.val) (by simp [CellStaging64.basis])).trans (hVE.basis i j),
         fun i j hlt => (hNW1 (CellStaging64.nu i.val j.val) (by simp [CellStaging64.nu])).trans (hVE.coefficient i j hlt),
         fun i => (hNW1 ⟨.determinant, i.val⟩ (by simp)).trans (hVE.determinant i)⟩
      have hStep := goodBlockInv_finish_ce64 (hk := by omega) (hβ := (by omega : 2 ≤ cfg.beta)) hβ64 (hpos := hpos)
        hGBE (hbE ▸ hBE.independent) (fun _ => Iff.rfl) rfl (fun _ _ _ => le_rfl) le_rfl
        (no_improve_gramDet_pow_le_ce64 bPre (hbE ▸ hBE.independent) outerPos mF (by omega) hmF_le_k (by omega)
          (fun w hw => by rw [hnorm_of, hnorm_of, ← hEqU0 rfl]; exact hOpt1 w hw))
      refine ⟨bPre, ochP, s2, _, _, c1, w2, (hc1.trans hc1t).trans hc2, by omega, by omega, hStep, heqE,
        ⟨hpc2, h2_29, h2_30, (hsl12 1 (by decide)).trans ((congrFun hm1t _).trans h1_dest),
         (hsl12 2 (by decide)).trans ((congrFun hm1t _).trans h1_dim), hR2, hW2,
         (h2_oth 0 (by decide) (by decide)).trans h1_p0, (h2_oth 1 (by decide) (by decide)).trans h1_p1,
         h2_p2, by simpa [PERSIST_CHANGED] using (h2_oth 3 (by decide) (by decide)).trans h1_p3,
         ⟨(hNW1 CellLovasz64.constantThree (by decide)).trans hCoE.1,
          (hNW1 CellLovasz64.constantFifty (by decide)).trans hCoE.2⟩,
         (hNW1 constantOne (by decide)).trans hC1E, ⟨sSE, hbE, hBE, hRedE, hV1⟩, hLatE, hFullE⟩⟩
    | true =>
      simp only [↓reduceIte] at hpc1
      have hlt_u0 := hLt1 rfl
      -- Post-insertion `EntryBound` (`< 2 ^ 544`): use geom (`dim-128..896` or `s ≤ 40`) OR precond L1 (`dim-1024`, `41 ≤ s ≤ 63`)!
      have ⟨hB0Fit, hEntryIns⟩ :
          (∃ B0 : Nat,
            (∀ u : Fin (mF - outerPos), InsertExecution.RowEntryLe sSE.b ⟨outerPos + u.val, by omega⟩ B0) ∧
            max 1 (InsertExecution.sweepSum (mF - outerPos) (InsertExecution.zAbs zBest) (mF - outerPos)) * B0 < 2 ^ 544) ∧
          TargetBounds.EntryBound (euclideanInsert sSE.b outerPos mF zBest) := by
        rcases hpost2 with hgeom | ⟨hmax1024, hβ63⟩
        · exact postInsert_bound_geom_544 basis hinput sSE hBE.valid hBE.independent
            (by rw [hbE]; exact hLatE) (hbE ▸ hRedE) outerPos mF (by omega) hmF_le_k hsF_le_beta zBest hzNe hlt_u0.le
            (postInsertBoundCheck99Geom_mono_p hp (hgeom k (by omega) (hkp.trans hp)))
        · rcases hPreE with hle40 | ⟨hgt40, htrimLe, bStart, hStartInd, hRun⟩
          · exact postInsert_bound_geom_544 basis hinput sSE hBE.valid hBE.independent
              (by rw [hbE]; exact hLatE) (hbE ▸ hRedE) outerPos mF (by omega) hmF_le_k hle40 zBest hzNe hlt_u0.le hpost40
          · exact postInsert_bound_precond_544 (by omega) hkp (hp.trans hmax1024) basis hinput sSE hBE.valid hBE.independent
              (by rw [hbE]; exact hLatE) (hbE ▸ hRedE) outerPos mF (by omega) (by omega) hmF_le_k
              (by rw [hbE]; exact htrimLe) hStartInd (by rw [hbE]; exact hRun) zBest hzNe hlt_u0.le
      have hBas1 : ∀ i j : Fin k, c1 (CellStaging64.basis i.val j.val) = (bPre.row i)[j] := fun i j =>
        (hNW1 (CellStaging64.basis i.val j.val) (by simp [CellStaging64.basis])).trans (hbE ▸ hVE.basis i j)
      obtain ⟨s2, st2, cy2, c2, w2, hc2, hst2, hcy2, hpc2, hR2, hW2, hStored2, hCFr2, hPFr2, hSl2, h2_29, h2_30⟩ :=
        exec_insert_only_common hs hβ64 (by omega) hkp hp (by omega) hmF_le_k hsF_le_beta
          bPre zBest hz51 (by rw [← hbE]; exact hB0Fit) hBas1 hBestZ1 s1 hpc1 h1_29 (h1_30.trans hE30) h1_dim
          ((hsl01 SLOT_POS (by unfold SLOT_POS; omega)).trans hEpos)
          ((hsl01 SLOT_S (by unfold SLOT_S; omega)).trans hEs) hR1 hW1
      obtain ⟨s2t, hc2t, hpc2t, hm2t, hr2t⟩ := blk19_tramp_at (cfg := cfg) (regions := some (bkzExtRegs cfg p k S a b)) s2 hpc2
      have h2_p0 := (hPFr2 ⟨.persist, 0⟩ rfl).trans h1_p0
      have h2_p1 := (hPFr2 ⟨.persist, 1⟩ rfl).trans h1_p1
      have h2_p2 := (hPFr2 ⟨.persist, 2⟩ rfl).trans h1_p2
      obtain ⟨s3, bs3, w3, hc3, hbs3, hpc3, hR3, hW3, h3_p0, h3_p1, h3_p2, h3_p3, hsl23, h3_29, h3_30⟩ :=
        blk33_w2AfterInsert_outer_at hs.cfg_valid hw3 (by omega) h2_p0 h2_p2 s2t hpc2t
          ((hr2t .x29).trans h2_29) ((hr2t .x30).trans h2_30)
          (CellHeap64.realizes_of_memory hR2 hm2t) (fun w hw => (congrFun hm2t _).trans (hW2 w hw)) acc
      have h3_dest : s3.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
        (hsl23 1 (by decide)).trans ((congrFun hm2t _).trans ((hSl2 1 (by decide)).trans h1_dest))
      have h3_dim : s3.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k :=
        (hsl23 2 (by decide)).trans ((congrFun hm2t _).trans ((hSl2 2 (by decide)).trans h1_dim))
      have h3_const : CellLovasz64.Constants c2 :=
        ⟨(hCFr2 CellLovasz64.constantThree (by decide) (by decide)).trans ((hNW1 CellLovasz64.constantThree (by decide)).trans hCoE.1),
         (hCFr2 CellLovasz64.constantFifty (by decide) (by decide)).trans ((hNW1 CellLovasz64.constantFifty (by decide)).trans hCoE.2)⟩
      have h3_c1 : c2 constantOne = 1 :=
        (hCFr2 constantOne (by decide) (by decide)).trans ((hNW1 constantOne (by decide)).trans hC1E)
      let bIns := euclideanInsert bPre outerPos mF zBest
      have hbIns_ind : bIns.independent := euclideanInsert_independent bPre outerPos mF zBest (hbE ▸ hBE.independent)
      obtain ⟨s4, st4, cy4, c4, sS4, hc4, hst4, hcy4, hpc4, hR4, hW4, _, h4_29, h4_30, h4_dest, h4_dim,
          hCo4, hC1_4, h4_b, h4_bound, h4_red, h4_view⟩ :=
        w2g_reenter_lll_at hs (by omega) hkp hp bIns (by dsimp [bIns]; rw [← hbE]; exact hEntryIns) hbIns_ind
          hStored2 h3_const h3_c1 s3 hpc3 h3_29 h3_30 h3_dest h3_dim hR3 hW3
      obtain ⟨s5, bs5, hc5, hbs5, hpc5, hm45, h5_29, h5_30⟩ :=
        blk24_w2Entry_at hs.cfg_valid hw3 (mode := 1) (by decide) h3_p0 s4 hpc4 h4_29 hR4 hW4 acc
      simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hpc5
      let bNext := Hex.lllNative bIns (99 / 100) (by norm_num) (by norm_num) (by omega)
      have hbNext_ind : bNext.independent :=
        Hex.lllNative_independent bIns (99 / 100) (by norm_num) (by norm_num) (by omega) hbIns_ind
      have hbNext_lat : ∀ v, Hex.Matrix.memLattice bNext v ↔ Hex.Matrix.memLattice bPre v := fun v =>
        (Hex.lllNative_memLattice_iff bIns (99 / 100) (by norm_num) (by norm_num) (by omega) v).trans
          (euclideanInsert_memLattice_iff bPre outerPos mF zBest v)
      have hbNext_full : Hex.GramSchmidt.Int.gramDet bNext k le_rfl = Hex.GramSchmidt.Int.gramDet bPre k le_rfl :=
        (lllNative_fullDet bIns (99 / 100) (by norm_num) (by norm_num) (by omega) hbIns_ind).trans
          (euclideanInsert_fullDet bPre outerPos mF hmF_le_k zBest)
      have hbNext_out : ∀ r (hr : r ≤ k), (r ≤ outerPos ∨ mF ≤ r) →
          Hex.GramSchmidt.Int.gramDet bNext r hr ≤ Hex.GramSchmidt.Int.gramDet bPre r hr := fun r hr hout =>
        (lllNative_gramDet_le bIns (99 / 100) (by norm_num) (by norm_num) (by omega) hbIns_ind r hr).trans_eq
          (euclideanInsert_gramDet_eq_outside bPre outerPos mF zBest r hr hout)
      have hbNext_p1_le : Hex.GramSchmidt.Int.gramDet bNext (outerPos + 1) (by omega) ≤
          Hex.GramSchmidt.Int.gramDet bPre (outerPos + 1) (by omega) := by
        have hGB_self := goodBlockInv_step_inner (hk := by omega)
          (goodBlockInv_init bPre (hbE ▸ hBE.independent) outerPos mF (by omega) hmF_le_k)
          le_rfl (by omega) le_rfl zBest hzNe (by rw [hnorm_of, hnorm_of]; exact hlt_u0.le)
        exact hGB_self.det_pos1_le
      have hbNext_svp :
          (Hex.GramSchmidt.Int.gramDet bNext (outerPos + 1) (by omega) : ℝ) ^ (mF - outerPos) ≤
            (gammaBarRatCE64 (mF - outerPos) : ℝ) ^ (mF - outerPos) *
              (Hex.GramSchmidt.Int.gramDet bPre outerPos (by omega) : ℝ) ^ (mF - outerPos - 1) *
              (Hex.GramSchmidt.Int.gramDet bPre mF hmF_le_k : ℝ) := by
        have hlll_le : (Hex.GramSchmidt.Int.gramDet bNext (outerPos + 1) (by omega) : ℝ) ≤
            (Hex.GramSchmidt.Int.gramDet bIns (outerPos + 1) (by omega) : ℝ) := by
          exact_mod_cast lllNative_gramDet_le bIns (99 / 100) (by norm_num) (by norm_num) (by omega) hbIns_ind (outerPos + 1) (by omega)
        have hpow_le : (Hex.GramSchmidt.Int.gramDet bNext (outerPos + 1) (by omega) : ℝ) ^ (mF - outerPos) ≤
            (Hex.GramSchmidt.Int.gramDet bIns (outerPos + 1) (by omega) : ℝ) ^ (mF - outerPos) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hlll_le (mF - outerPos)
        have hshort := blockClearedNorm_optimal_projected_pow_le_ce64 bPre (hbE ▸ hBE.independent)
          outerPos mF (by omega) hmF_le_k (by omega) zBest
          (fun w hw => by rw [hnorm_of, hnorm_of]; exact hOpt1 w hw)
        have hins_pow := euclideanInsert_gramDet_pow_le gammaBarRatCE64 bPre outerPos mF
          (by omega) hmF_le_k (hbE ▸ hBE.independent) zBest hzNe hshort
        exact hpow_le.trans (by simpa only [mul_comm, mul_left_comm, mul_assoc] using hins_pow)
      have hStep := goodBlockInv_finish_ce64 (hk := by omega) (hβ := (by omega : 2 ≤ cfg.beta)) hβ64 (hpos := hpos)
        hGBE hbNext_ind hbNext_lat hbNext_full hbNext_out hbNext_p1_le hbNext_svp
      have hlatNext : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bNext v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v :=
        fun v => (Hex.lllNative_memLattice_iff bIns (99 / 100) (by norm_num) (by norm_num) (by omega) v).trans
          ((euclideanInsert_memLattice_iff bPre outerPos mF zBest v).trans (hLatE v))
      have hfullNext : Hex.GramSchmidt.Int.gramDet bNext k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl :=
        (lllNative_fullDet bIns (99 / 100) (by norm_num) (by norm_num) (by omega) hbIns_ind).trans
          ((euclideanInsert_fullDet bPre outerPos mF hmF_le_k zBest).trans hFullE)
      refine ⟨bNext, true, s5, _, _, c4, w3, ((((hc1.trans hc2).trans hc2t).trans hc3).trans hc4).trans hc5,
        by omega, by omega, hStep, (fun h => by cases h),
        ⟨hpc5, h5_29, h5_30.trans h4_30, (congrFun hm45 _).trans h4_dest, (congrFun hm45 _).trans h4_dim,
         CellHeap64.realizes_of_memory hR4 hm45, fun w hw => (congrFun hm45 _).trans (hW4 w hw),
         h3_p0, h3_p1.trans h2_p1, h3_p2, by simpa [PERSIST_CHANGED] using h3_p3, hCo4, hC1_4,
         ⟨sS4, h4_b, h4_bound, by dsimp [bNext]; rw [← h4_b]; exact h4_red, h4_view⟩, hlatNext, hfullNext⟩⟩
  -- Execute Block 26 (`outerPos < k - 1 ∧ cfg.tours1 ≤ outerTour → IDX_W2_STAGEB_SETUP`) + Block 27
  obtain ⟨sS0, hb0, hB0, hRed0, hV0⟩ := inv0.nativeState
  obtain ⟨s1, bs1, hc1, hbs1, hpc1, hR1, hW1, _, hsl01, h1_29, h1_30⟩ :=
    blk26_w2OuterLoop_at hs.cfg_valid hk2 hk1024 htour_lt (by omega) ht1_lt inv0.pTour inv0.pPos
      s0 inv0.pc inv0.reg29 inv0.reg30 inv0.baseReal inv0.wordVal acc
  rw [ite_eq_left (by omega : outerPos < k - 1), ite_eq_right (by omega : ¬ (outerTour < cfg.tours1))] at hpc1
  obtain ⟨s2, bs2, w2, hc2, hbs2, hpc2, hR2, hW2, h2_gt40, h2_le40, hsl12, h2_29, h2_30⟩ :=
    blk27_w2StageBSetup_at hs.cfg_valid (by omega) hk1024 inv0.pPos s1 hpc1 h1_29 h1_30 hR1 hW1 acc
  have h2_dest : s2.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
    (hsl12 1 (by decide)).trans ((hsl01 1 (by decide)).trans inv0.slotDest)
  have h2_dim : s2.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k :=
    (hsl12 2 (by decide)).trans ((hsl01 2 (by decide)).trans inv0.slotDim)
  by_cases hgt40 : 40 < sB
  · -- Preconditioned Balanced-LLL Stage-B path (`40 < stopB - outerPos`)!
    rw [ite_eq_left hgt40] at hpc2
    obtain ⟨h2_p0, h2_p1, h2_p2, h2_p3, h2_p4, h2_p5, h2_p6, h2_p7⟩ := h2_gt40 hgt40
    have invIn : InnerInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis bMat
        outerTour outerPos stopB stopB 0 outerPos outerChanged false bMat s2 c0 w2 :=
      ⟨hpc2, h2_29, h2_30, h2_dest, h2_dim, hR2, hW2, h2_p0, h2_p1.trans inv0.pTour, h2_p2.trans inv0.pPos,
       h2_p3.trans inv0.pChanged, h2_p4, h2_p5, h2_p6, by simpa using h2_p7,
       inv0.consts, inv0.constOne, inv0.nativeState, inv0.memLattice, inv0.fullDet,
       goodBlockInv_init bMat (hb0 ▸ hB0.independent) outerPos stopB (by dsimp [stopB]; omega) hstopB_le⟩
    obtain ⟨mF, hmF_lo, hmF_hi, bPre, ochP, s3, st3, cy3, c3, w3, hc3, hst3, hcy3,
        hpc3, h3_29, h3_30, h3_dest, h3_dim, hR3, hW3, h3_p1, h3_p2, h3_p3, h3_p4, hCo3, hC1_3,
        ⟨sS3, hb3, hB3, hRed3, hV3⟩, hLat3, hFull3, hGB3, heq3, hPre3⟩ :=
      w2g_stageB_trimLoop_at hs hw3 hβ40 hβ64 ch1 (by omega) hkp hp hstopB_le (by dsimp [stopB]; omega)
        basis hinput hpost40 bMat (sB - 40) stopB le_rfl (by dsimp [sB, stopB]; omega) (by omega)
        outerChanged bMat s2 c0 w2 invIn
    obtain ⟨s4, w4, hc4, hpc4, hR4, hW4, h4_p0, h4_oth, h4_pos, h4_stop, h4_s, h4_f, hsl34, h4_29, h4_30⟩ :=
      blk32_w2Stage2Launch_at hs.cfg_valid (by omega) (by omega) h3_p2 h3_p4 s3 hpc3 h3_29 h3_30 hR3 hW3 acc
    let nodeCap := if outerPos + cfg.beta ≤ maxDim then node2 else node2Tail
    have hnodeCap_ge : (if mF - outerPos ≤ 40 then ch1.nodeUB else if outerPos + cfg.beta ≤ maxDim then node2 else node2Tail) ≤ nodeCap := by
      dsimp [nodeCap]; split_ifs <;> omega
    obtain ⟨bNext, ochN, s5, st5, cy5, c5, w5, hc5, hst5, hcy5, hStep, heqN, invN⟩ :=
      hFinishStage2 mF hmF_lo hmF_hi bPre ochP s4 c3 w4 sS3 hb3 hB3 hRed3 hV3 hLat3 hFull3 hGB3 heq3 hPre3 hCo3 hC1_3
        hpc4 h4_29 h4_30 ((hsl34 1 (by decide)).trans h3_dest) ((hsl34 2 (by decide)).trans h3_dim)
        h4_pos h4_stop h4_s h4_f hR4 hW4 h4_p0 ((h4_oth 1 (by decide) (by decide)).trans h3_p1)
        ((h4_oth 2 (by decide) (by decide)).trans h3_p2) ((h4_oth 3 (by decide) (by decide)).trans h3_p3)
        nodeCap hnodeCap_ge
    have hmax_gt40 : ¬ (min (outerPos + cfg.beta) maxDim - outerPos ≤ 40) := by dsimp [sB, stopB] at hgt40; omega
    have hd_le : (sB - 40) * innerResetPhaseCap cfg maxDim ch1.nodeUB ≤ (cfg.beta - 40) * innerResetPhaseCap cfg maxDim ch1.nodeUB :=
      Nat.mul_le_mul_right _ (by dsimp [sB, stopB]; omega)
    dsimp only [nodeCap] at hst5 hcy5
    refine ⟨bNext, ochN, s5, _, _, c5, w5, (((hc1.trans hc2).trans hc3).trans hc4).trans hc5,
      ?_, ?_, hStep, heqN, invN⟩
    · unfold stageBPosCap; rw [ite_eq_right hmax_gt40]; omega
    · unfold stageBPosCap; rw [ite_eq_right hmax_gt40]; omega
  · -- Direct Stage-B path (`stopB - outerPos ≤ 40`)!
    rw [ite_eq_right hgt40] at hpc2
    obtain ⟨hw2_eq, h2_pos, h2_stop, h2_s, h2_f⟩ := h2_le40 (by omega)
    subst hw2_eq
    have hGB0 := goodBlockInv_init bMat (hb0 ▸ hB0.independent) outerPos stopB (by dsimp [stopB]; omega) hstopB_le
    obtain ⟨bNext, ochN, s3, st3, cy3, c3, w3, hc3, hst3, hcy3, hStep, heqN, invN⟩ :=
      hFinishStage2 stopB (by dsimp [stopB]; omega) le_rfl bMat outerChanged s2 c0 w2 sS0 hb0 hB0 hRed0 hV0
        inv0.memLattice inv0.fullDet hGB0 (fun hf => ⟨rfl, hf⟩) (Or.inl (by omega)) inv0.consts inv0.constOne
        hpc2 h2_29 h2_30 h2_dest h2_dim h2_pos h2_stop h2_s h2_f hR2 hW2
        inv0.pMode inv0.pTour inv0.pPos inv0.pChanged ch1.nodeUB (by rw [ite_eq_left (by omega)])
    have hcap_le : enumCyclesBoundOf cfg (hlLimbsAt maxDim (min (outerPos + cfg.beta) maxDim)) ch1.nodeUB +
        insertCyclesCap cfg + CellRiscv64.coreBudget + 200 ≤ stageBPosCap cfg maxDim ch1.nodeUB node2 node2Tail outerPos := by
      unfold stageBPosCap
      by_cases hm40 : min (outerPos + cfg.beta) maxDim - outerPos ≤ 40
      · rw [ite_eq_left hm40]
      · rw [ite_eq_right hm40]
        have hnode : ch1.nodeUB ≤ if outerPos + cfg.beta ≤ maxDim then node2 else node2Tail := by split_ifs <;> omega
        have henum := enumCyclesBoundOf_mono_node (cfg := cfg) (L := hlLimbsAt maxDim (min (outerPos + cfg.beta) maxDim)) hnode
        omega
    exact ⟨bNext, ochN, s3, _, _, c3, w3, (hc1.trans hc2).trans hc3, by omega, by omega, hStep, heqN, invN⟩

private theorem w2g_stageB_tour_at {maxDim S a b p k outerTour : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b) (hw3 : cfg.w3Mode = false) (hβ40 : 40 ≤ cfg.beta) (hβ64 : cfg.beta ≤ 64)
    (ht1_lt : cfg.tours1 < 2 ^ 33) (htour_ge : cfg.tours1 ≤ outerTour) (htour_lt : outerTour < 2 ^ 33)
    (ch1 : ChernoffSpec 40) (node2 node2Tail : Nat)
    (hch1_le_tail : ch1.nodeUB ≤ node2Tail) (htail_le_node2 : node2Tail ≤ node2)
    (cFull LloFull LhiFull cTail LloTail LhiTail : Nat)
    (hPrecondFull : ∀ s, 40 < s → s ≤ cfg.beta →
      ChernoffFarkas.shiftedPrecondCheckNat s cFull LloFull LhiFull
        ((gsIterList s 40 2525888 lnGbCENat64 4).getD 1 0) node2 = true)
    (hPrecondTail : ∀ s, 40 < s → s < cfg.beta →
      ChernoffFarkas.shiftedPrecondCheckNat s cTail LloTail LhiTail
        ((gsIterList s 40 2525888 lnGbCENat64 4).getD 1 0) node2Tail = true)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (hpost40 : postInsertBoundCheck99Geom p k 40 (2 ^ 544) = true)
    (hpost2 : Stage2PostInsertOk maxDim cfg.beta)
    (b0 : Hex.Matrix Int k k) (s0 : State) (c0 : Cell → Int) (w0 : BkzWord → Word)
    (inv0 : OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis outerTour 0 false b0 s0 c0 w0) :
    ∃ (bEnd : Hex.Matrix Int k k) (changed : Bool) (t : State) (steps cycles : Nat)
      (cEnd : Cell → Int) (wEnd : BkzWord → Word),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
      steps ≤ (∑ pos ∈ Finset.range (maxDim - 1), stageBPosCap cfg maxDim ch1.nodeUB node2 node2Tail pos) + 50 ∧
      cycles ≤ (∑ pos ∈ Finset.range (maxDim - 1), stageBPosCap cfg maxDim ch1.nodeUB node2 node2Tail pos) + 50 ∧
      t.pc = pcAt IDX_W2_OUTER_TOUR_END ∧
      t.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧
      t.getReg .x30 = BitVec.ofNat 64 k ∧
      t.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
      t.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k ∧
      CellHeap64.Realizes t (bkzHeap p k a b) cEnd ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg (bkzHeap p k a b)) = wEnd w) ∧
      wEnd ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 1 ∧
      wEnd ⟨.persist, PERSIST_TOUR⟩ = BitVec.ofNat 64 outerTour ∧
      wEnd ⟨.persist, PERSIST_CHANGED⟩ = BitVec.ofNat 64 (if changed then 1 else 0) ∧
      CellLovasz64.Constants cEnd ∧ cEnd constantOne = 1 ∧
      (∃ sState : Hex.Internal.LLLState k k, sState.b = bEnd ∧ TargetBounds.Boundary sState ∧
        Hex.isLLLReduced bEnd (99 / 100) (1 / 2) ∧ Controller64.NativeView (CellPlan64.project cEnd) sState) ∧
      (∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bEnd v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v) ∧
      Hex.GramSchmidt.Int.gramDet bEnd k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl ∧
      GenBkzTourRel (by omega : 1 ≤ k) (by omega : 2 ≤ cfg.beta) b0 bEnd ∧
      (changed = false → bEnd = b0) := by
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hpref : ∀ m (hm : m ≤ k - 1),
      ∃ (bM : Hex.Matrix Int k k) (ch : Bool) (sM : State) (st cy : Nat) (cM : Cell → Int) (wM : BkzWord → Word),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 sM st cy ∧
        st ≤ ∑ pos ∈ Finset.range m, stageBPosCap cfg maxDim ch1.nodeUB node2 node2Tail pos ∧
        cy ≤ ∑ pos ∈ Finset.range m, stageBPosCap cfg maxDim ch1.nodeUB node2 node2Tail pos ∧
        GenBkzTourPrefixRel (by omega : 1 ≤ k) (by omega : 2 ≤ cfg.beta) m hm b0 bM ∧
        (ch = false → bM = b0) ∧
        OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis outerTour m ch bM sM cM wM := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨b0, false, s0, 0, 0, c0, w0, Cps.refl _ _ _, by simp, by simp, GenBkzTourPrefixRel.zero b0, fun _ => rfl, inv0⟩
    | succ m ih =>
      intro hm
      obtain ⟨bM, chM, sM, stM, cyM, cM, wM, hcM, hstM, hcyM, hrelM, heqM, invM⟩ := ih (by omega)
      obtain ⟨bNext, ochN, sN, stN, cyN, cN, wN, hcN, hstN, hcyN, hstepN, heqN, invN⟩ :=
        w2g_stageB_posStep_at hs hw3 hβ40 hβ64 ht1_lt htour_ge htour_lt ch1 node2 node2Tail hch1_le_tail htail_le_node2
          cFull LloFull LhiFull cTail LloTail LhiTail hPrecondFull hPrecondTail hk2 hkp hp (by omega) basis hinput hpost40 hpost2 chM bM sM cM wM invM
      exact ⟨bNext, ochN, sN, stM + stN, cyM + cyN, cN, wN, hcM.trans hcN,
        by rw [Finset.sum_range_succ]; omega, by rw [Finset.sum_range_succ]; omega,
        GenBkzTourPrefixRel.succ hm hrelM hstepN, fun hf => (heqN hf).1.trans (heqM (heqN hf).2), invN⟩
  obtain ⟨bEnd, chEnd, sEnd, stE, cyE, cEnd, wEnd, hcE, hstE, hcyE, hrelE, heqE, invE⟩ := hpref (k - 1) le_rfl
  obtain ⟨sT, bsT, hcT, hbsT, hpcT, hR_T, hW_T, _, hslT, hT29, hT30⟩ :=
    blk26_w2OuterLoop_at hs.cfg_valid hk2 hk1024 htour_lt (by omega) ht1_lt invE.pTour invE.pPos
      sEnd invE.pc invE.reg29 invE.reg30 invE.baseReal invE.wordVal (hs.access hkp hp)
  rw [ite_eq_right (by omega : ¬ (k - 1 < k - 1))] at hpcT
  have hsum_le : (∑ pos ∈ Finset.range (k - 1), stageBPosCap cfg maxDim ch1.nodeUB node2 node2Tail pos) ≤
      ∑ pos ∈ Finset.range (maxDim - 1), stageBPosCap cfg maxDim ch1.nodeUB node2 node2Tail pos :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by have := hkp.trans hp; omega))
  exact ⟨bEnd, chEnd, sT, stE + bsT, cyE + bsT, cEnd, wEnd, hcE.trans hcT,
    by omega, by omega, hpcT, hT29, hT30,
    (hslT 1 (by decide)).trans invE.slotDest, (hslT 2 (by decide)).trans invE.slotDim,
    hR_T, hW_T, invE.pMode, invE.pTour, invE.pChanged, invE.consts, invE.constOne,
    invE.nativeState, invE.memLattice, invE.fullDet, hrelE, heqE⟩

/-- Stage-B outer tour loop (`outerTour = cfg.tours1 + (T₂ - rem) → cfg.tours → IDX_EXIT`),
handling early exit via `genBkzToursFromRel_repeat_fix`! -/
private theorem w2g_stageB_tours_at {maxDim S a b p k : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b) (hw3 : cfg.w3Mode = false) (hβ40 : 40 ≤ cfg.beta) (hβ64 : cfg.beta ≤ 64)
    (ht1_lt : cfg.tours1 < cfg.tours) (ht_lt : cfg.tours < 2 ^ 33)
    (ch1 : ChernoffSpec 40) (node2 node2Tail : Nat)
    (hch1_le_tail : ch1.nodeUB ≤ node2Tail) (htail_le_node2 : node2Tail ≤ node2)
    (cFull LloFull LhiFull cTail LloTail LhiTail : Nat)
    (hPrecondFull : ∀ s, 40 < s → s ≤ cfg.beta →
      ChernoffFarkas.shiftedPrecondCheckNat s cFull LloFull LhiFull
        ((gsIterList s 40 2525888 lnGbCENat64 4).getD 1 0) node2 = true)
    (hPrecondTail : ∀ s, 40 < s → s < cfg.beta →
      ChernoffFarkas.shiftedPrecondCheckNat s cTail LloTail LhiTail
        ((gsIterList s 40 2525888 lnGbCENat64 4).getD 1 0) node2Tail = true)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (hpost40 : postInsertBoundCheck99Geom p k 40 (2 ^ 544) = true)
    (hpost2 : Stage2PostInsertOk maxDim cfg.beta)
    (rem : Nat) :
    ∀ (outerTour : Nat) (hge : cfg.tours1 ≤ outerTour) (hsum : outerTour + rem = cfg.tours) (hrem : 1 ≤ rem)
      (bCur : Hex.Matrix Int k k) (s0 : State) (c0 : Cell → Int) (w0 : BkzWord → Word)
      (inv0 : OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis outerTour 0 false bCur s0 c0 w0),
      ∃ (bOut : Hex.Matrix Int k k) (t : State) (steps cycles : Nat) (cEx : Cell → Int),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
        steps ≤ rem * stageBTourCap cfg maxDim ch1.nodeUB node2 node2Tail ∧
        cycles ≤ rem * stageBTourCap cfg maxDim ch1.nodeUB node2 node2Tail ∧
        t.pc = pcAt IDX_EXIT ∧
        CellHeap64.Realizes t (bkzHeap p k a b) cEx ∧
        t.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧ t.getReg .x30 = BitVec.ofNat 64 k ∧
        t.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
        t.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k ∧
        (∀ i : Fin k, cEx (CellStaging64.basis 0 i.val) = (bOut.row ⟨0, by omega⟩)[i]) ∧
        GenBkzToursFromRel (by omega : 1 ≤ k) (by omega : 2 ≤ cfg.beta) bCur bOut rem := by
  induction rem with
  | zero => intro _ _ _ hrem; omega
  | succ rem' ih =>
    intro outerTour hge hsum _ bCur s0 c0 w0 inv0
    obtain ⟨bMid, ch, s1, st1, cy1, c1, w1, hc1, hst1, hcy1, hpc1, h1_29, h1_30, h1_dest, h1_dim,
        hR1, hW1, h1_p0, h1_p1, h1_p3, hCo1, hC1, ⟨sS1, hb1, hB1, hRed1, hV1⟩, hLat1, hFull1, hTour1, heq1⟩ :=
      w2g_stageB_tour_at hs hw3 hβ40 hβ64 (by omega) hge (by omega) ch1 node2 node2Tail hch1_le_tail htail_le_node2
        cFull LloFull LhiFull cTail LloTail LhiTail hPrecondFull hPrecondTail hk2 hkp hp basis hinput hpost40 hpost2 bCur s0 c0 w0 inv0
    obtain ⟨s2, bs2, w2, hc2, hbs2, hpc2, hR2, hW2, h2_cont, hsl12, h2_29, h2_30⟩ :=
      blk35_w2OuterTourEnd_at ch hs.cfg_valid (by omega) ht1_lt ht_lt h1_p1 h1_p3 s1 hpc1 h1_29 h1_30 hR1 hW1 (hs.access hkp hp)
    have h2_dest : s2.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
      (hsl12 1 (by decide)).trans h1_dest
    have h2_dim : s2.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k :=
      (hsl12 2 (by decide)).trans h1_dim
    have hnotA : ¬ (outerTour < cfg.tours1) := by omega
    have hgeA : cfg.tours1 ≤ outerTour := hge
    have h1_le : stageBTourCap cfg maxDim ch1.nodeUB node2 node2Tail ≤ (rem' + 1) * stageBTourCap cfg maxDim ch1.nodeUB node2 node2Tail :=
      Nat.le_mul_of_pos_left _ (by omega)
    -- Notice `stageBTourCap` already has `+ 100` headroom over the sum + `bsT ≤ 35`, so `+ bs2 ≤ 40` fits!
    -- Wait: `hst1 ≤ sum + 35`? No, `hst1 ≤ stageBTourCap`! Let's check `+ 40` headroom: put `+ 40` inside `stageBTourCap` or use `stageBTourCap + 40`!
    -- Wait: we can absorb `bs2 ≤ 40` cleanly inside `w2g_stageB_tour_at` or give `w2g_stageB_tours_at` bound `rem * (stageBTourCap + 40)`!
    -- Even better: `bsT ≤ 35` and `bs2 ≤ 40` total `≤ 75 ≤ 100`! Let's bound `w2g_stageB_tour_at` by `sum + 40` below so `sum + 40 + 40 ≤ sum + 100 = stageBTourCap`!
    by_cases hcont : ch = true ∧ outerTour + 1 < cfg.tours
    · obtain ⟨rfl, hltT⟩ := hcont
      have hde : ((!true && decide (cfg.tours1 ≤ outerTour)) || decide (cfg.tours ≤ if !true && decide (outerTour < cfg.tours1) then cfg.tours1 else outerTour + 1)) = false := by
        simp [Nat.not_le.mpr hltT]
      rw [hde] at hpc2
      obtain ⟨h2_p0, h2_p1, h2_p2, h2_p3⟩ := h2_cont hde
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h2_p1
      have inv2 : OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis (outerTour + 1) 0 false bMid s2 c1 w2 :=
        ⟨hpc2, h2_29, h2_30, h2_dest, h2_dim, hR2, hW2, h2_p0.trans h1_p0, h2_p1, h2_p2, by simpa using h2_p3,
         hCo1, hC1, ⟨sS1, hb1, hB1, hRed1, hV1⟩, hLat1, hFull1⟩
      obtain ⟨bOut, sEnd, stR, cyR, cEx, hcR, hstR, hcyR, hpcE, hRE, hE29, hE30, hEdest, hEdim, hEbas, hToursR⟩ :=
        ih (outerTour + 1) (by omega) (by omega) (by omega) bMid s2 c1 w2 inv2
      have hRel : GenBkzToursFromRel (by omega : 1 ≤ k) (by omega : 2 ≤ cfg.beta) bCur bOut (rem' + 1) :=
        genBkzToursFromRel_trans (GenBkzToursFromRel.step (GenBkzToursFromRel.zero bCur) hTour1) hToursR |> fun h => by rwa [Nat.add_comm] at h
      have hmul : stageBTourCap cfg maxDim ch1.nodeUB node2 node2Tail + rem' * stageBTourCap cfg maxDim ch1.nodeUB node2 node2Tail =
          (rem' + 1) * stageBTourCap cfg maxDim ch1.nodeUB node2 node2Tail := by ring
      have h1_st : st1 + bs2 ≤ stageBTourCap cfg maxDim ch1.nodeUB node2 node2Tail := by unfold stageBTourCap; omega
      have h1_cy : cy1 + bs2 ≤ stageBTourCap cfg maxDim ch1.nodeUB node2 node2Tail := by unfold stageBTourCap; omega
      exact ⟨bOut, sEnd, (st1 + bs2) + stR, (cy1 + bs2) + cyR, cEx, (hc1.trans hc2).trans hcR,
        by omega, by omega, hpcE, hRE, hE29, hE30, hEdest, hEdim, hEbas, hRel⟩
    · -- Exit to `IDX_EXIT` (`ch = false` OR `outerTour + 1 = cfg.tours`)!
      have hde : ((!ch && decide (cfg.tours1 ≤ outerTour)) || decide (cfg.tours ≤ if !ch && decide (outerTour < cfg.tours1) then cfg.tours1 else outerTour + 1)) = true := by
        cases ch
        · simp [hgeA]
        · simp at hcont ⊢; omega
      rw [hde] at hpc2
      have hRel : GenBkzToursFromRel (by omega : 1 ≤ k) (by omega : 2 ≤ cfg.beta) bCur bMid (rem' + 1) := by
        cases ch with
        | false =>
          have hbm : bMid = bCur := heq1 rfl
          rw [hbm] at hTour1 ⊢
          exact genBkzToursFromRel_repeat_fix hTour1 (rem' + 1)
        | true =>
          have hr0 : rem' = 0 := by simp at hcont; omega
          subst hr0
          exact GenBkzToursFromRel.step (GenBkzToursFromRel.zero bCur) hTour1
      have h1_st : st1 + bs2 ≤ stageBTourCap cfg maxDim ch1.nodeUB node2 node2Tail := by unfold stageBTourCap; omega
      have h1_cy : cy1 + bs2 ≤ stageBTourCap cfg maxDim ch1.nodeUB node2 node2Tail := by unfold stageBTourCap; omega
      exact ⟨bMid, s2, st1 + bs2, cy1 + bs2, c1, hc1.trans hc2, by omega, by omega,
        hpc2, hR2, h2_29, h2_30, h2_dest, h2_dim, fun i => hb1 ▸ hV1.basis ⟨0, by omega⟩ i, hRel⟩

/-- Stage-A outer tour loop (`outerTour = cfg.tours1 - rem → cfg.tours1`), handling unchanged
Stage-A fast-forward via `genBkzToursFromRel_repeat_fix`, then handing off to `w2g_stageB_tours_at`! -/
private theorem w2g_stageA_tours_at {maxDim S a b p k : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S a b) (hw3 : cfg.w3Mode = false) (hβ40 : 40 ≤ cfg.beta) (hβ64 : cfg.beta ≤ 64)
    (ht1_lt : cfg.tours1 < cfg.tours) (ht_lt : cfg.tours < 2 ^ 33)
    (ch1 : ChernoffSpec 40)
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (hpost40 : postInsertBoundCheck99Geom p k 40 (2 ^ 544) = true)
    (rem : Nat) :
    ∀ (outerTour : Nat) (hsum : outerTour + rem = cfg.tours1)
      (bCur : Hex.Matrix Int k k) (s0 : State) (c0 : Cell → Int) (w0 : BkzWord → Word)
      (inv0 : OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis outerTour 0 false bCur s0 c0 w0),
      ∃ (bMid : Hex.Matrix Int k k) (t : State) (steps cycles : Nat) (cMid : Cell → Int) (wMid : BkzWord → Word),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
        steps ≤ rem * stageATourCap cfg maxDim ch1.nodeUB ∧
        cycles ≤ rem * stageATourCap cfg maxDim ch1.nodeUB ∧
        GenBkzToursFromRel (by omega : 1 ≤ k) (by omega : 2 ≤ 40) bCur bMid rem ∧
        OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis cfg.tours1 0 false bMid t cMid wMid := by
  induction rem with
  | zero =>
    intro outerTour hsum bCur s0 c0 w0 inv0
    have heq : outerTour = cfg.tours1 := by omega
    subst heq
    exact ⟨bCur, s0, 0, 0, c0, w0, Cps.refl _ _ _, by simp, by simp, GenBkzToursFromRel.zero bCur, inv0⟩
  | succ rem' ih =>
    intro outerTour hsum bCur s0 c0 w0 inv0
    obtain ⟨bMid, ch, s1, st1, cy1, c1, w1, hc1, hst1, hcy1, hpc1, h1_29, h1_30, h1_dest, h1_dim,
        hR1, hW1, h1_p0, h1_p1, h1_p3, hCo1, hC1, ⟨sS1, hb1, hB1, hRed1, hV1⟩, hLat1, hFull1, hTour1, heq1⟩ :=
      w2g_stageA_tour_at hs hw3 hβ40 hβ64 (by omega) (by omega) ch1 hk2 hkp hp basis hinput hpost40 bCur s0 c0 w0 inv0
    obtain ⟨s2, bs2, w2, hc2, hbs2, hpc2, hR2, hW2, h2_cont, hsl12, h2_29, h2_30⟩ :=
      blk35_w2OuterTourEnd_at ch hs.cfg_valid (by omega) ht1_lt ht_lt h1_p1 h1_p3 s1 hpc1 h1_29 h1_30 hR1 hW1 (hs.access hkp hp)
    have h2_dest : s2.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
      (hsl12 1 (by decide)).trans h1_dest
    have h2_dim : s2.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k :=
      (hsl12 2 (by decide)).trans h1_dim
    have hstA : outerTour < cfg.tours1 := by omega
    have hde : ((!ch && decide (cfg.tours1 ≤ outerTour)) || decide (cfg.tours ≤ if !ch && decide (outerTour < cfg.tours1) then cfg.tours1 else outerTour + 1)) = false := by
      cases ch <;> simp [hstA, Nat.not_le.mpr hstA, Nat.not_le.mpr ht1_lt, Nat.not_le.mpr (by omega : outerTour + 1 < cfg.tours)]
    rw [hde] at hpc2
    obtain ⟨h2_p0, h2_p1, h2_p2, h2_p3⟩ := h2_cont hde
    have h1_st : st1 + bs2 ≤ stageATourCap cfg maxDim ch1.nodeUB := by unfold stageATourCap; omega
    have h1_cy : cy1 + bs2 ≤ stageATourCap cfg maxDim ch1.nodeUB := by unfold stageATourCap; omega
    have h1_le : stageATourCap cfg maxDim ch1.nodeUB ≤ (rem' + 1) * stageATourCap cfg maxDim ch1.nodeUB :=
      Nat.le_mul_of_pos_left _ (by omega)
    cases ch with
    | false =>
      -- Fast-forward straight to `outerTour = cfg.tours1`!
      simp only [Bool.not_false, decide_eq_true hstA, Bool.and_self, ↓reduceIte] at h2_p1
      have hbm : bMid = bCur := heq1 rfl
      rw [hbm] at hTour1
      have hRel := genBkzToursFromRel_repeat_fix hTour1 (rem' + 1)
      exact ⟨bCur, s2, st1 + bs2, cy1 + bs2, c1, w2, hc1.trans hc2, by omega, by omega, hRel,
        ⟨hpc2, h2_29, h2_30, h2_dest, h2_dim, hR2, hW2, h2_p0.trans h1_p0, h2_p1, h2_p2, by simpa using h2_p3,
         hCo1, hC1, ⟨sS1, hb1.trans hbm, hB1, hbm ▸ hRed1, hV1⟩, hbm ▸ hLat1, hbm ▸ hFull1⟩⟩
    | true =>
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h2_p1
      have inv2 : OuterInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis (outerTour + 1) 0 false bMid s2 c1 w2 :=
        ⟨hpc2, h2_29, h2_30, h2_dest, h2_dim, hR2, hW2, h2_p0.trans h1_p0, h2_p1, h2_p2, by simpa using h2_p3,
         hCo1, hC1, ⟨sS1, hb1, hB1, hRed1, hV1⟩, hLat1, hFull1⟩
      obtain ⟨bOut, sEnd, stR, cyR, cEnd, wEnd, hcR, hstR, hcyR, hRelR, invEnd⟩ :=
        ih (outerTour + 1) (by omega) bMid s2 c1 w2 inv2
      have hRel := genBkzToursFromRel_trans (GenBkzToursFromRel.step (GenBkzToursFromRel.zero bCur) hTour1) hRelR |> fun h => by rwa [Nat.add_comm] at h
      have hmul : stageATourCap cfg maxDim ch1.nodeUB + rem' * stageATourCap cfg maxDim ch1.nodeUB =
          (rem' + 1) * stageATourCap cfg maxDim ch1.nodeUB := by ring
      exact ⟨bOut, sEnd, (st1 + bs2) + stR, (cy1 + bs2) + cyR, cEnd, wEnd, (hc1.trans hc2).trans hcR,
        by omega, by omega, hRel, invEnd⟩

/-! ## Section 5: Master Execution Theorem & `RiscvPrefixCertificate` for Milestone 2 (`dim-128..1024`) -/

theorem w2g_execute_at {maxDim S gammaNum gammaDen : Nat} {cfg : BkzConfig}
    (hs : BkzSpaceOk maxDim cfg S gammaNum gammaDen)
    (hβ40 : 40 ≤ cfg.beta) (hβ64 : cfg.beta ≤ 64)
    (ht1_lt : cfg.tours1 < cfg.tours) (ht_lt : cfg.tours < 2 ^ 33)
    (hgammaDen : 0 < gammaDen)
    (ch1 : ChernoffSpec 40) (node2 node2Tail : Nat)
    (hch1_le_tail : ch1.nodeUB ≤ node2Tail) (htail_le_node2 : node2Tail ≤ node2)
    (cFull LloFull LhiFull cTail LloTail LhiTail : Nat)
    (hPrecondFull : ∀ s, 40 < s → s ≤ cfg.beta →
      ChernoffFarkas.shiftedPrecondCheckNat s cFull LloFull LhiFull
        ((gsIterList s 40 2525888 lnGbCENat64 4).getD 1 0) node2 = true)
    (hPrecondTail : ∀ s, 40 < s → s < cfg.beta →
      ChernoffFarkas.shiftedPrecondCheckNat s cTail LloTail LhiTail
        ((gsIterList s 40 2525888 lnGbCENat64 4).getD 1 0) node2Tail = true)
    (hpost40 : ∀ j, 1 ≤ j → j ≤ maxDim → postInsertBoundCheck99Geom maxDim j 40 (2 ^ 544) = true)
    (hpost2 : Stage2PostInsertOk maxDim cfg.beta)
    (hQual : ∀ {k : Nat} (hk0 : 1 ≤ k) (hkn : k ≤ maxDim) (basis : Basis k),
      basis.det ≠ 0 → ∀ (bOut : Hex.Matrix Int k k),
      ProgGenBkzRunRel hk0 (by omega : 2 ≤ 40) (by omega : 2 ≤ cfg.beta)
        (bkzFromBasis basis) bOut cfg.tours1 (cfg.tours - cfg.tours1) →
      HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk0⟩)[i]))
    (budget : Nat) (hbudget : w2gTotalCyclesCap cfg maxDim ch1.nodeUB node2 node2Tail ≤ budget)
    {k : Nat} (p : Nat) (basis : Basis k)
    (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ maxDim) (hinput : RiscvDimensionInput p basis)
    (hw3 : cfg.w3Mode = false := by rfl) :
    let result := execute (bkzImage cfg) budget
      (riscvDimensionInitial p (bkzImage cfg) basis S gammaNum gammaDen)
      (some (bkzExtRegs cfg p k S gammaNum gammaDen))
    result.exit = .success ∧
    HermiteShortVector gammaNum gammaDen basis (riscvDimensionOutput p k gammaNum gammaDen result.state) ∧
    result.cycles ≤ budget := by
  have hp1024 : p ≤ 1024 := hp.trans hs.maxDim_le
  have hk1024 : k ≤ 1024 := hkp.trans hp1024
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
  have hStartBnd := CellRiscv64.startup_bounds k (inputLimbs p) (CellAbi64.widths p hp1024).2.1 hk1024
  have hInitBound : TargetBounds.EntryBound (bkzFromBasis basis) :=
    TargetBounds.fromBasis_entries hp1024 basis hinput
  have hInitInd : (bkzFromBasis basis).independent := bkzFromBasis_independent basis hinput.1
  -- Initial LLL → `IDX_W2_ENTRY`
  obtain ⟨s2, st2, cy2, c2, sState2, hc2, hst2, hcy2, hpc2, hReal2, hWords2, _,
      h2_29, h2_30, h2_dest, h2_dim, hConst2, hC1_2, h2_b, h2_bound, h2_red, h2_view⟩ :=
    w2g_reenter_lll_at hs hk0 hkp hp (bkzFromBasis basis) hInitBound hInitInd
      (bkz_loaded_stores hs basis hkp hp hinput) hStartConst hStartC1
      (CellStartup64.inputState k (inputLimbs p) sInit) hStart.pc hStart.global hStart.dimension
      hStart.destination hStart.size hStart.realizes hStartWords
  have hlat2 : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice sState2.b v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v := by
    rw [h2_b]; exact Hex.lllNative_memLattice_iff _ (99 / 100) (by norm_num) (by norm_num) hk0
  have hfull2 : Hex.GramSchmidt.Int.gramDet sState2.b k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl := by
    rw [h2_b]; exact lllNative_fullDet _ (99 / 100) (by norm_num) (by norm_num) hk0 hInitInd
  -- `blk24` (`mode = 0 → IDX_W2_ENTRY_FIRST`) → `blk25` (`k = 1 → IDX_EXIT` OR `2 ≤ k → IDX_W2_OUTER_LOOP`)
  obtain ⟨s2b, bs2b, hc2b, hbs2b, hpc2b, hm2b, h2b_29, h2b_30⟩ :=
    blk24_w2Entry_at hs.cfg_valid hw3 (mode := 0) (by decide) rfl s2 hpc2 h2_29 hReal2 hWords2 acc
  simp only [↓reduceIte] at hpc2b
  obtain ⟨s3, bs3, w3, hc3, hbs3, hpc3, hReal3, hWords3, h3_ge2, hsl23, h3_29, h3_30⟩ :=
    blk25_w2EntryFirst_at hs.cfg_valid hk0 hk1024 (by omega) (by omega) ht_lt s2b hpc2b h2b_29 (h2b_30.trans h2_30)
      (CellHeap64.realizes_of_memory hReal2 hm2b) (fun w hw => (congrFun hm2b _).trans (hWords2 w hw)) acc
  have h3_dest : s3.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
    (hsl23 1 (by decide)).trans ((congrFun hm2b _).trans h2_dest)
  have h3_dim : s3.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) 2) = BitVec.ofNat 64 k :=
    (hsl23 2 (by decide)).trans ((congrFun hm2b _).trans h2_dim)
  have hpost40_p := postInsertBoundCheck99Geom_mono_p hp (hpost40 k hk0 (hkp.trans hp))
  have hReachExit :
      ∃ (bOut : Hex.Matrix Int k k) (sEx : State) (stEx cyEx : Nat) (cEx : Cell → Int),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S gammaNum gammaDen)) sInit sEx stEx cyEx ∧
        stEx ≤ CellRiscv64.coreBudget + 200 + cfg.tours1 * stageATourCap cfg maxDim ch1.nodeUB +
          (cfg.tours - cfg.tours1) * stageBTourCap cfg maxDim ch1.nodeUB node2 node2Tail ∧
        cyEx ≤ CellRiscv64.coreBudget + 200 + cfg.tours1 * stageATourCap cfg maxDim ch1.nodeUB +
          (cfg.tours - cfg.tours1) * stageBTourCap cfg maxDim ch1.nodeUB node2 node2Tail ∧
        sEx.pc = pcAt IDX_EXIT ∧
        CellHeap64.Realizes sEx (bkzHeap p k gammaNum gammaDen) cEx ∧
        sEx.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k gammaNum gammaDen) ∧
        sEx.getReg .x30 = BitVec.ofNat 64 k ∧
        sEx.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
        sEx.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) 2) = BitVec.ofNat 64 k ∧
        (∀ i : Fin k, cEx (CellStaging64.basis 0 i.val) = (bOut.row ⟨0, hk0⟩)[i]) ∧
        ProgGenBkzRunRel hk0 (by omega : 2 ≤ 40) (by omega : 2 ≤ cfg.beta)
          (bkzFromBasis basis) bOut cfg.tours1 (cfg.tours - cfg.tours1) := by
    have hcb := init_add_native_le_coreBudget
    have hcore_eq : CellRiscv64.coreBudget = CapacityBudget.initCap + CellOuter64.nativeBudget + 1000000000 := rfl
    have hstS := hStartBnd.1
    have hcyS := hStartBnd.2
    by_cases hk1 : k = 1
    · rw [ite_eq_left hk1] at hpc3
      have hfixA : GenBkzTourRel hk0 (by omega : 2 ≤ 40) sState2.b sState2.b := by
        unfold GenBkzTourRel; have hk0' : k - 1 = 0 := by omega
        have hgen : ∀ (m : Nat) (hm : m = 0) (hle : m ≤ k - 1),
            GenBkzTourPrefixRel hk0 (by omega : 2 ≤ 40) m hle sState2.b sState2.b := by
          intro m hm _; subst hm; exact GenBkzTourPrefixRel.zero sState2.b
        exact hgen (k - 1) hk0' le_rfl
      have hfixB : GenBkzTourRel hk0 (by omega : 2 ≤ cfg.beta) sState2.b sState2.b := by
        unfold GenBkzTourRel; have hk0' : k - 1 = 0 := by omega
        have hgen : ∀ (m : Nat) (hm : m = 0) (hle : m ≤ k - 1),
            GenBkzTourPrefixRel hk0 (by omega : 2 ≤ cfg.beta) m hle sState2.b sState2.b := by
          intro m hm _; subst hm; exact GenBkzTourPrefixRel.zero sState2.b
        exact hgen (k - 1) hk0' le_rfl
      refine ⟨sState2.b, s3, _, _, c2, ((hcStart.trans hc2).trans hc2b).trans hc3,
        by omega, by omega, hpc3, hReal3, h3_29, h3_30, h3_dest, h3_dim, fun i => h2_view.basis ⟨0, hk0⟩ i,
        ⟨sState2.b, sState2.b, h2_b, genBkzToursFromRel_repeat_fix hfixA cfg.tours1,
          genBkzToursFromRel_repeat_fix hfixB (cfg.tours - cfg.tours1)⟩⟩
    · rw [ite_eq_right hk1] at hpc3
      obtain ⟨h3_p0, h3_p1, h3_p2, h3_p3⟩ := h3_ge2 (by omega)
      have inv3 : OuterInv (maxDim := maxDim) (S := S) (a := gammaNum) (b := gammaDen) (p := p)
          cfg basis 0 0 false sState2.b s3 c2 w3 :=
        ⟨hpc3, h3_29, h3_30, h3_dest, h3_dim, hReal3, hWords3, h3_p0, h3_p1, h3_p2, by simpa using h3_p3,
         hConst2, hC1_2, ⟨sState2, rfl, h2_bound, h2_red, h2_view⟩, hlat2, hfull2⟩
      obtain ⟨bMid, s4, stA, cyA, c4, w4, hcA, hstA, hcyA, hRelA, inv4⟩ :=
        w2g_stageA_tours_at hs hw3 hβ40 hβ64 ht1_lt ht_lt ch1 (by omega) hkp hp basis hinput hpost40_p
          cfg.tours1 0 (Nat.zero_add _) sState2.b s3 c2 w3 inv3
      obtain ⟨bOut, sEx, stB, cyB, cEx, hcB, hstB, hcyB, hpcE, hRE, hE29, hE30, hEdest, hEdim, hEbas, hRelB⟩ :=
        w2g_stageB_tours_at hs hw3 hβ40 hβ64 ht1_lt ht_lt ch1 node2 node2Tail hch1_le_tail htail_le_node2
          cFull LloFull LhiFull cTail LloTail LhiTail hPrecondFull hPrecondTail (by omega) hkp hp basis hinput hpost40_p hpost2
          (cfg.tours - cfg.tours1) cfg.tours1 le_rfl (by omega) (by omega) bMid s4 c4 w4 inv4
      refine ⟨bOut, sEx, _, _, cEx, ((((hcStart.trans hc2).trans hc2b).trans hc3).trans hcA).trans hcB,
        by omega, by omega, hpcE, hRE, hE29, hE30, hEdest, hEdim, hEbas,
        ⟨sState2.b, bMid, h2_b, hRelA, hRelB⟩⟩
  -- Output phase (`blk22_exit_at` + `CellOuter64.output_success_at` + `transport_output`)
  obtain ⟨bOut, sEx, stEx, cyEx, cEx, hcEx, hstEx, hcyEx, hpcEx, hRealEx, hEx29, hEx30, hExDest, hExDim, hExBas, hProg⟩ := hReachExit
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
    have := Nat.mul_le_mul hk1024 (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hout_le) 41); omega
  have hcyOut_le : cyOut ≤ 300000 := by
    have := Nat.mul_le_mul hk1024 (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hout_le) 46); omega
  have hQuality : HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk0⟩)[i]) :=
    hQual hk0 (hkp.trans hp) basis hinput.1 bOut hProg
  have hOutEq : riscvDimensionOutput p k gammaNum gammaDen sLast = fun i => (bOut.row ⟨0, hk0⟩)[i] := by
    funext i
    have hrt := hermite_output_roundTrip hk0 hkp hp1024 hgammaDen hinput hQuality.2.2 i
    refine Eq.trans ?_ hrt
    apply CellIo64.decode_congr
    intro j hj
    rw [← hExBas i]
    exact hWritten i ⟨j, hj⟩
  have htot_st : stEx + 2 + (stOut - 1) ≤ budget := by unfold w2gTotalCyclesCap at hbudget; omega
  have htot_cy : cyEx + 2 + (cyOut - 1) ≤ budget := by unfold w2gTotalCyclesCap at hbudget; omega
  let extra := budget - (stEx + 2 + (stOut - 1))
  have hfuel : budget = (stEx + 2) + ((stOut - 1) + extra) := by omega
  have hexec : execute (bkzImage cfg) budget sInit (some (bkzExtRegs cfg p k S gammaNum gammaDen)) =
      { exit := .success, state := sLast, cycles := (cyEx + 2) + (cyOut - 1) } := by
    rw [hfuel, hcEx.trans hc22, hRunExt extra]; rfl
  dsimp only; rw [hexec]; refine ⟨rfl, ?_, by omega⟩; rw [hOutEq]; exact hQuality

/-- **Wave-2B Milestone-2 Master `RiscvPrefixCertificate` Constructor** (`dim-128..1024`,
2-Stage Progressive Balanced-LLL `BKZ-63/64` inside `2^256`)! -/
theorem w2g_prefix_certificate {maxDim cycleBound spaceBound gammaNum gammaDen : Nat} {cfg : BkzConfig}
    (hdim : SupportedDimension maxDim)
    (hcyc : 0 < cycleBound ∧ cycleBound ≤ MAX_CYCLES)
    (hmult : 0 < gammaNum ∧ 0 < gammaDen)
    (hs : BkzSpaceOk maxDim cfg spaceBound gammaNum gammaDen)
    (hβ40 : 40 ≤ cfg.beta) (hβ64 : cfg.beta ≤ 64)
    (ht1_lt : cfg.tours1 < cfg.tours) (ht_lt : cfg.tours < 2 ^ 33)
    (ch1 : ChernoffSpec 40) (node2 node2Tail : Nat)
    (hch1_le_tail : ch1.nodeUB ≤ node2Tail) (htail_le_node2 : node2Tail ≤ node2)
    (cFull LloFull LhiFull cTail LloTail LhiTail : Nat)
    (hPrecondFull : ∀ s, 40 < s → s ≤ cfg.beta →
      ChernoffFarkas.shiftedPrecondCheckNat s cFull LloFull LhiFull
        ((gsIterList s 40 2525888 lnGbCENat64 4).getD 1 0) node2 = true)
    (hPrecondTail : ∀ s, 40 < s → s < cfg.beta →
      ChernoffFarkas.shiftedPrecondCheckNat s cTail LloTail LhiTail
        ((gsIterList s 40 2525888 lnGbCENat64 4).getD 1 0) node2Tail = true)
    (hpost40 : ∀ j, 1 ≤ j → j ≤ maxDim → postInsertBoundCheck99Geom maxDim j 40 (2 ^ 544) = true)
    (hpost2 : Stage2PostInsertOk maxDim cfg.beta)
    (hQual : ∀ {k : Nat} (hk0 : 1 ≤ k) (hkn : k ≤ maxDim) (basis : Basis k),
      basis.det ≠ 0 → ∀ (bOut : Hex.Matrix Int k k),
      ProgGenBkzRunRel hk0 (by omega : 2 ≤ 40) (by omega : 2 ≤ cfg.beta)
        (bkzFromBasis basis) bOut cfg.tours1 (cfg.tours - cfg.tours1) →
      HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk0⟩)[i]))
    (hbudget : w2gTotalCyclesCap cfg maxDim ch1.nodeUB node2 node2Tail ≤ cycleBound)
    (hw3 : cfg.w3Mode = false := by rfl) :
    RiscvPrefixCertificate maxDim (bkzImage cfg) cycleBound spaceBound gammaNum gammaDen := by
  refine ⟨hdim, by rw [bkzImage_length_eq]; cases cfg.w3Mode <;> decide, hcyc, hmult, ?_⟩
  intro p k hk0 hkp hp
  refine ⟨hs.dimensionLayoutValid hkp hp, ?_⟩
  apply riscvDimensionSolvesWithin_of_deterministic
  intro basis hinput
  exact w2g_execute_at hs hβ40 hβ64 ht1_lt ht_lt hmult.2 ch1 node2 node2Tail hch1_le_tail htail_le_node2
    cFull LloFull LhiFull cTail LloTail LhiTail hPrecondFull hPrecondTail hpost40 hpost2 hQual cycleBound hbudget p basis hk0 hkp hp hinput hw3

#print axioms postInsert_bound_geom_544
#print axioms postInsert_bound_precond_544
#print axioms w2g_execute_at
#print axioms w2g_prefix_certificate

end HermiteSVP.Bkz.W2GlobalCoroutine
