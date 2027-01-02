import Submission.W6.W6ExecBase
import Submission.CellRiscv64Core

/-!
# Wave-6 Cell Safety Extensions & Direct Segment Transport (`W6CellSafety`)

Provides four clean foundational pillars for `W6ExecCell`:
1. **Lovász-free Phase Safety (`w6_phase_safe_realized`)**: `TargetBounds.Boundary.phase_start`
   uses ONLY `PrefixSizeReduced state.b k` (never Lovász), allowing `CellPhase64` to run
   safely at ANY row `k` after `fn_local_lll` or `fn_euclid128`!
2. **`δ = 3/4` Swap Safety (`w6_swap_safe_34`)**: since `75 < 99`, every TOP-boundary
   `δ = 3/4` Lovász failure immediately satisfies `CellSwapSafety64.swap_safe`!
3. **Boundary-Level Initializer Safety (`w6_initializer_safe_of_boundary`)**: generalizes
   `CellInitializerSafety64.initializer_safe` from `EntryBound` (`2^{544}`) to ANY basis
   satisfying `TargetBounds.Boundary (Core.initial basis)` (`rowNorm ≤ 2^{1109}`,
   `GramGrowth` `D_{i+1} ≤ A * D_i`), via AM-GM for `Kind.gram` (`35` limbs = `1120` bits)
   and `2^{12} * sigmaCap` for `Kind.wide` (`18,022,400` limbs)!
4. **Decidable `ClosedAbove` CFG Traps & Segment Transport**:
   - `w6_transport_startup_input` (`0 → 337` via `ClosedAbove 338`)
   - `w6_transport_init` (`337 → 988` via `ClosedAbove 989`)
   - `w6_transport_hexlll` (`988 → 2989` via `transport_hooked_core` + `ClosedAbove 988`)
   - `w6_transport_output` (`2990 → HALT` via `transport_w6_output`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.CellSafety

open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellStaging64
open CellPlan64 CellInitializerSafety64 CellReduction64 CellReductionRow64 LLLBounds LLLGeometry
open HermiteSVP.Bkz.Transport
open HermiteSVP.W6.Layout HermiteSVP.W6.Transport HermiteSVP.W6.Program HermiteSVP.W6.ExecBase

/-! ## Section 1: Lovász-Free `PrefixSizeReduced` Phase Safety & `δ = 3/4` Swap Safety -/

/-- Pure prefix size-reduction predicate (`∀ i < k, ∀ j < i, 4 * μ_{i,j}^2 ≤ 1`), matching
`(Hex.prefixLLLReduced b k δ).1` definitionally without requiring any Lovász condition! -/
def PrefixSizeReduced {n m : Nat} (b : Hex.Matrix Int n m) (k : Nat) : Prop :=
  ∀ i j, i < k → (hin : i < n) → (hji : j < i) →
    4 * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) ⟨i, hin⟩ ⟨j, Nat.lt_trans hji hin⟩ *
      Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) ⟨i, hin⟩ ⟨j, Nat.lt_trans hji hin⟩ ≤ 1

theorem PrefixSizeReduced.of_prefixLLLReduced {n m : Nat} {b : Hex.Matrix Int n m} {k : Nat} {δ : Rat}
    (h : Hex.prefixLLLReduced b k δ) : PrefixSizeReduced b k :=
  h.1

theorem PrefixSizeReduced.mono {n m : Nat} {b : Hex.Matrix Int n m} {k₁ k₂ : Nat}
    (h : PrefixSizeReduced b k₂) (hle : k₁ ≤ k₂) : PrefixSizeReduced b k₁ :=
  fun i j hi hin hji => h i j (Nat.lt_of_lt_of_le hi hle) hin hji

theorem PrefixSizeReduced.zero {n m : Nat} (b : Hex.Matrix Int n m) : PrefixSizeReduced b 0 :=
  fun _ _ hi _ _ => by omega

theorem PrefixSizeReduced.one {n m : Nat} (b : Hex.Matrix Int n m) : PrefixSizeReduced b 1 :=
  fun _ _ hi _ hji => by omega

/-- `TargetBounds.Boundary.phase_start` needs ONLY `PrefixSizeReduced s.b k.val` (zero Lovász!). -/
theorem w6_boundary_phase_start {n m : Nat} {s : Core.State n m} (h : TargetBounds.Boundary s)
    (small : n ≤ 1024) (k : Fin n) (hred : PrefixSizeReduced s.b k.val) :
    TargetBounds.SizeBounds k TargetBounds.coefficientLimit s := by
  have positive (j : Fin (n + 1)) : 0 < D s j := by
    simpa using h.gram.positive j.val (by omega)
  have coordinate (i : Fin n) (c : Fin m) : |B s i c| ≤ TargetBounds.coordinateLimit :=
    (h.coordinate i c).le
  have coefficient (i j : Fin n) (below : j.val < i.val) :
      |Nu s i j| ≤ TargetBounds.coefficientLimit * D s j.succ := h.coefficient_ratio small i j below
  constructor
  · exact positive
  · intro i before j below
    let μ := Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs s.b) i j
    have bridge : ((Nu s i j : Int) : Rat) = (D s j.succ : Rat) * μ :=
      HexLLLTheory.lllState_ν_eq_coeffs s h.valid i.val j.val i.isLt j.isLt below
    have hcen : 4 * μ * μ ≤ 1 := hred i.val j.val before i.isLt below
    have centeredAbs : 2 * |μ| ≤ 1 := by nlinarith [sq_abs μ, abs_nonneg μ]
    have nonnegative : (0 : Rat) ≤ (D s j.succ : Rat) := by exact_mod_cast (positive j.succ).le
    have result : (2 : Rat) * |((Nu s i j : Int) : Rat)| ≤ (D s j.succ : Rat) := by
      rw [bridge, abs_mul, abs_of_nonneg nonnegative]
      nlinarith [mul_le_mul_of_nonneg_left centeredAbs nonnegative]
    exact_mod_cast result
  · intro i _ j below; exact h.coefficient i j below
  · intro i _ c; exact h.coordinate i c
  · intro j below; exact coefficient k j below
  · intro c
    exact (coordinate k c).trans (by
      have one : (1 : Int) ≤ TargetBounds.coefficientLimit := by
        unfold TargetBounds.coefficientLimit; exact one_le_pow₀ (by decide)
      simpa using mul_le_mul_of_nonneg_right one (by norm_num [TargetBounds.coordinateLimit] : (0 : Int) ≤ _))

/-- Complete Lovász-free `CellPhase64` safety from `TargetBounds.Boundary` + `PrefixSizeReduced`! -/
theorem w6_phase_safe {n : Nat} (values : Heap) (state : Core.State n n) (k : Fin n) (small : n ≤ 1024)
    (view : Controller64.NativeView (project values) state) (boundary : TargetBounds.Boundary state)
    (hred : PrefixSizeReduced state.b k.val)
    (storedNu : ∀ l, l < n → CellSafety64.Digits (values (nu k.val l)) 35137) :
    AllSafe (CellPhaseSafety64.phaseCalls values n k.val) values := by
  have row : k.val < 1024 := by have := k.isLt; omega
  have basisDigits (l : Nat) (hl : l < n) : CellSafety64.Digits (values (basis k.val l)) 19 := by
    have eq := view.basis k ⟨l, hl⟩
    change values (basis k.val l) = B state k ⟨l, hl⟩ at eq
    rw [eq]
    exact ⟨by decide, (TargetOperandBounds.permanent_coordinate boundary k ⟨l, hl⟩).mono (by decide)⟩
  have stagedView := stage_native values k.val state view
  have phaseStart : TargetBounds.SizeBounds k (TargetBounds.stageLimit 0) state := by
    simpa only [TargetBounds.stageLimit, pow_zero, one_mul] using w6_boundary_phase_start boundary small k hred
  have stagedSafe := CellStageSafety64.stage_safe values k.val n row small basisDigits storedNu
  have columnsSafe := CellPhaseSafety64.columns_safe (stage values k.val n) state k k.val 0 small
    (Nat.le_refl _) (by have := k.isLt; omega) stagedView phaseStart boundary.gram
  let result := CellReductionRow64.columns (stage values k.val n) n k.val
  have outputView : Controller64.NativeView (activeProject result k.val) (state.sizeReduce k.val) := by
    have out := CellReductionRow64.columns_native (stage values k.val n) state k k.val stagedView (Nat.le_refl _)
    simpa only [Hex.Internal.LLLState.sizeReduce, dite_eq_left k.isLt] using out
  have after := boundary.phase small k
  have commitBasis (l : Nat) (hl : l < n) : CellSafety64.Digits (result (activeBasis l)) 19 := by
    rw [CellReductionSafetyNative64.active_basis_eq outputView ⟨l, hl⟩]
    exact ⟨by decide, (TargetOperandBounds.permanent_coordinate after k ⟨l, hl⟩).mono (by decide)⟩
  have commitNu (l : Nat) (hl : l < n) : CellSafety64.Digits (result (activeNu l)) 35137 := by
    by_cases below : l < k.val
    · rw [CellReductionSafetyNative64.active_nu_eq outputView ⟨l, hl⟩ below]
      exact ⟨by decide, (TargetOperandBounds.permanent_coefficient after small k ⟨l, hl⟩ below).mono (by decide)⟩
    · change CellSafety64.Digits (CellReductionRow64.columns (stage values k.val n) n k.val (activeNu l)) 35137
      rw [CellPhaseSafety64.columns_upper _ n k.val l (by omega), stage_nu values k.val n l hl]
      exact storedNu l hl
  have commitSafe := CellStageSafety64.commit_safe result k.val n row small commitBasis commitNu
  rw [CellPhaseSafety64.phaseCalls, allSafe_append, allSafe_append, executeCalls_append]
  change (AllSafe (stageCalls k.val n) values ∧
    AllSafe (CellPhaseSafety64.columnsCalls (stage values k.val n) n k.val) (stage values k.val n)) ∧
    AllSafe (commitCalls k.val n) (executeCalls (CellPhaseSafety64.columnsCalls (stage values k.val n) n k.val) (stage values k.val n))
  rw [CellPhaseSafety64.columnsCalls_state]
  exact ⟨⟨stagedSafe, columnsSafe⟩, commitSafe⟩

theorem w6_phase_safe_realized {n : Nat} (values : Heap) (state : Core.State n n) (k : Fin n) (small : n ≤ 1024)
    (view : Controller64.NativeView (project values) state) (boundary : TargetBounds.Boundary state)
    (hred : PrefixSizeReduced state.b k.val)
    (s : State) (heap : Nat) (realizes : Realizes s heap values) :
    AllSafe (CellPhaseSafety64.phaseCalls values n k.val) values := by
  apply w6_phase_safe values state k small view boundary hred
  intro l hl
  exact CellRealizedDigits64.realized_digits s heap values realizes (nu k.val l)
    (by change 1024 * k.val + l < 1048576; have := k.isLt; omega)

/-- Any `δ = 3/4` Lovász failure immediately satisfies the `δ = 99/100` swap safety condition (`75 < 99`)! -/
theorem w6_swap_safe_34 {n : Nat} (values : Heap) (nativeState : Core.State n n) (k : Fin n)
    (positive : 0 < k.val) (small : n ≤ 1024)
    (view : Controller64.NativeView (project values) nativeState) (boundary : TargetBounds.Boundary nativeState)
    (failed34 : 4 * (D nativeState k.succ * D nativeState (Hex.GramSchmidt.prevRow k positive).castSucc +
      Nu nativeState k (Hex.GramSchmidt.prevRow k positive) ^ 2) < 3 * (D nativeState k.castSucc) ^ 2) :
    AllSafe (CellSwap64.plan n k.val) values := by
  have hd_pos : 0 < D nativeState k.castSucc := (boundary.determinant k.castSucc).1
  have h99 : 100 * (D nativeState k.succ * D nativeState (Hex.GramSchmidt.prevRow k positive).castSucc +
      Nu nativeState k (Hex.GramSchmidt.prevRow k positive) ^ 2) < 99 * (D nativeState k.castSucc) ^ 2 := by
    nlinarith [sq_pos_of_pos hd_pos]
  exact CellSwapSafety64.swap_safe values nativeState k positive small view boundary h99

/-! ## Section 2: Boundary-Level `Initializer64` Safety (`rowNorm ≤ 2^{1109}` + `GramGrowth`) -/

private def sigmaCapBdry (p : Nat) : Int := 2 ^ 12 * TargetSchurBounds.sigmaCap p

private theorem sigmaCapBdry_bound (p : Nat) (small : p ≤ 1022) :
    sigmaCapBdry p < 2 ^ 575108181 := by
  unfold sigmaCapBdry
  have h := TargetSchurBounds.sigmaCap_bound p small
  have hmul : (2 : Int) ^ 12 * TargetSchurBounds.sigmaCap p < 2 ^ 12 * 2 ^ 575108169 :=
    mul_lt_mul_of_pos_left h (by decide)
  exact hmul.trans_eq (by rw [← pow_add])

private theorem sigmaBdry_digits (p : Nat) (value : Int) (small : p ≤ 1022)
    (bound : |value| ≤ sigmaCapBdry p) : CellSafety64.Digits value 17972132 :=
  Initializer64Safety.digits_of_bits _ 575108181 17972132 (by decide) (by decide)
    (bound.trans_lt (sigmaCapBdry_bound p small))

private def BdryCoeffs (i j : Nat) (heap : Initializer64.Heap) : Prop :=
  ∀ r c, r ≤ i → c < j →
    |heap (.nu r c)| ≤ (if r = c then TargetBounds.A ^ (c + 1) else 2 ^ 6 * TargetBounds.A ^ (c + 1))

private theorem bdry_coeff_digits (i j r c : Nat) (heap : Initializer64.Heap)
    (small : i ≤ 1023) (lower : j ≤ i) (bounded : BdryCoeffs i j heap) (row : r ≤ i) (col : c < j) :
    CellSafety64.Digits (heap (.nu r c)) 35137 := by
  have hb := bounded r c row col
  have hle : |heap (.nu r c)| ≤ 2 ^ 6 * TargetBounds.A ^ (c + 1) := by
    split_ifs at hb
    · have hpos : (0 : Int) ≤ TargetBounds.A ^ (c + 1) := by unfold TargetBounds.A; positivity
      nlinarith
    · exact hb
  have hpow : (2 : Int) ^ 6 * TargetBounds.A ^ (c + 1) < (2 : Int) ^ (32 * 35137) := by
    rw [TargetBounds.A, ← pow_mul, ← pow_add]
    exact pow_lt_pow_right₀ (by decide) (by omega)
  exact Initializer64Safety.digits_of_bits _ (32 * 35137) 35137 (by decide) (by omega) (hle.trans_lt hpow)

private theorem bdry_sigma_product_budget (p : Nat) (pivot sigma x y : Int)
    (hp : |pivot| ≤ TargetBounds.A ^ (p + 2))
    (hs : |sigma| ≤ sigmaCapBdry p)
    (hx : |x| ≤ 2 ^ 6 * TargetBounds.A ^ (p + 2))
    (hy : |y| ≤ 2 ^ 6 * TargetBounds.A ^ (p + 2)) :
    |pivot * sigma| + |x * y| ≤ sigmaCapBdry (p + 1) := by
  have h1 : |pivot * sigma| ≤ TargetBounds.A ^ (p + 2) * sigmaCapBdry p := by
    rw [abs_mul]; exact mul_le_mul hp hs (abs_nonneg _) (by unfold TargetBounds.A; positivity)
  have h2 : |x * y| ≤ 2 ^ 12 * (TargetBounds.A ^ (p + 2) * TargetBounds.A ^ (p + 2)) := by
    rw [abs_mul]
    have hmul := mul_le_mul hx hy (abs_nonneg _) (by unfold TargetBounds.A; positivity)
    linarith
  have hw := mul_le_mul_of_nonneg_left (TargetSchurBounds.sigmaCap_lower p)
    (by unfold TargetBounds.A; positivity : (0 : Int) ≤ TargetBounds.A ^ (p + 2))
  unfold sigmaCapBdry at h1 ⊢
  rw [TargetSchurBounds.sigmaCap_succ]
  nlinarith

private theorem bdry_sigmaStep_safe (i j p : Nat) (heap : Initializer64.Heap)
    (small : i ≤ 1023) (lower : j ≤ i) (positive : 1 ≤ p) (index : p < j)
    (bounded : BdryCoeffs i j heap) (pivots : Initializer64Safety.Pivots j heap)
    (accumulator : |heap (.wide 0)| ≤ sigmaCapBdry (p - 1)) :
    Initializer64Safety.SafeCalls (Initializer64.sigmaStep i j p) heap ∧
      |Initializer64.executeCalls (Initializer64.sigmaStep i j p) heap (.wide 0)| ≤ sigmaCapBdry p := by
  have hpp0 := bounded p p (by omega) index
  simp only [ite_true] at hpp0
  have hip0 := bounded i p (by omega) index
  have hjp0 := bounded j p lower index
  have hposA : (0 : Int) ≤ TargetBounds.A ^ (p + 1) := by unfold TargetBounds.A; positivity
  have hip : |heap (.nu i p)| ≤ 2 ^ 6 * TargetBounds.A ^ (p + 1) := by
    split_ifs at hip0 <;> nlinarith
  have hjp : |heap (.nu j p)| ≤ 2 ^ 6 * TargetBounds.A ^ (p + 1) := by
    split_ifs at hjp0 <;> nlinarith
  have hexp : p - 1 + 2 = p + 1 := by omega
  have hsucc : p - 1 + 1 = p := by omega
  have sumBudget := bdry_sigma_product_budget (p - 1)
    (heap (.nu p p)) (heap (.wide 0)) (heap (.nu i p)) (heap (.nu j p))
    (by simpa only [hexp] using hpp0) accumulator
    (by simpa only [hexp] using hip) (by simpa only [hexp] using hjp)
  rw [hsucc] at sumBudget
  have firstBound : |heap (.nu p p) * heap (.wide 0)| ≤ sigmaCapBdry p := by
    nlinarith [abs_nonneg (heap (.nu i p) * heap (.nu j p))]
  have secondBound : |heap (.nu i p) * heap (.nu j p)| ≤ sigmaCapBdry p := by
    nlinarith [abs_nonneg (heap (.nu p p) * heap (.wide 0))]
  have numBound : |heap (.nu p p) * heap (.wide 0) + heap (.nu i p) * heap (.nu j p)| ≤ sigmaCapBdry p :=
    (abs_add_le _ _).trans sumBudget
  have dpp := bdry_coeff_digits i j p p heap small lower bounded (by omega) index
  have dip := bdry_coeff_digits i j i p heap small lower bounded (by omega) index
  have djp := bdry_coeff_digits i j j p heap small lower bounded lower index
  have before := sigmaBdry_digits (p - 1) (heap (.wide 0)) (by omega) accumulator
  have first := sigmaBdry_digits p _ (by omega) firstBound
  have second := sigmaBdry_digits p _ (by omega) secondBound
  have numerator := Initializer64Safety.digits_mono (sigmaBdry_digits p _ (by omega) numBound)
    (show 17972132 ≤ 18022400 by decide)
  have denominator := pivots (p - 1) (by omega)
  refine ⟨?_, ?_⟩
  · simp only [Initializer64.sigmaStep, Initializer64Safety.SafeCalls]
    refine ⟨?_, ?_, ?_, ?_, True.intro⟩
    · exact ⟨35137, 17972132, dpp, before, by decide⟩
    · simpa [Initializer64Safety.NumericSafe, Initializer64.executeCall, Initializer64.Call.target,
        Initializer64.Call.result, Initializer64Safety.capacity, Initializer64.Cell.toLayout,
        CellLayout64.Kind.capacity] using
        (show ∃ m n, CellSafety64.Digits (heap (.nu i p)) m ∧ CellSafety64.Digits (heap (.nu j p)) n ∧
          m + n ≤ 18022400 from ⟨35137, 35137, dip, djp, by decide⟩)
    · simpa [Initializer64Safety.NumericSafe, Initializer64.executeCall, Initializer64.Call.target,
        Initializer64.Call.result, Initializer64Safety.capacity, Initializer64.Cell.toLayout,
        CellLayout64.Kind.capacity] using
        (show ∃ m n, CellSafety64.Digits (heap (.nu p p) * heap (.wide 0)) m ∧
          CellSafety64.Digits (heap (.nu i p) * heap (.nu j p)) n ∧ max m n + 1 ≤ 18022400
          from ⟨17972132, 17972132, first, second, by decide⟩)
    · simpa [Initializer64Safety.NumericSafe, Initializer64.executeCall, Initializer64.Call.target,
        Initializer64.Call.result, Initializer64Safety.capacity, Initializer64.Cell.toLayout,
        CellLayout64.Kind.capacity] using
        And.intro numerator (And.intro denominator (show (0 : Int) < heap (.nu (p - 1) (p - 1)) from denominator))
  · rw [Initializer64.sigmaStep_accumulator]
    have hdiv : ∀ (a b : Int), 0 < b → |a / b| ≤ |a| := by
      intro a b hb
      rcases le_or_gt 0 a with ha | ha
      · rw [abs_of_nonneg (Int.ediv_nonneg ha hb.le), abs_of_nonneg ha]
        exact Int.ediv_le_self b ha
      · have hrem0 : 0 ≤ a % b := Int.emod_nonneg a hb.ne'
        have hrem : a % b < b := Int.emod_lt_of_pos a hb
        have hmul : b * (a / b) + a % b = a := Int.mul_ediv_add_emod a b
        have hq_nonpos : a / b ≤ 0 := by nlinarith
        have hge : a ≤ a / b := by nlinarith
        rw [abs_of_nonpos hq_nonpos, abs_of_neg ha]; omega
    exact (hdiv _ _ denominator).trans numBound

private theorem bdry_sigmaStep_frame_nu (i j p r c : Nat) (heap : Initializer64.Heap) :
    Initializer64.executeCalls (Initializer64.sigmaStep i j p) heap (.nu r c) = heap (.nu r c) := by
  apply Initializer64.executeCalls_frame
  intro call hmem
  simp only [Initializer64.sigmaStep, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> simp [Initializer64.Call.target]

private theorem bdry_sigmaRange_safe (i j count p : Nat) (heap : Initializer64.Heap)
    (small : i ≤ 1023) (lower : j ≤ i) (positive : 1 ≤ p) (limit : p + count ≤ j)
    (bounded : BdryCoeffs i j heap) (pivots : Initializer64Safety.Pivots j heap)
    (accumulator : |heap (.wide 0)| ≤ sigmaCapBdry (p - 1)) :
    Initializer64Safety.SafeCalls ((List.range' p count).flatMap (Initializer64.sigmaStep i j)) heap ∧
      |Initializer64.executeCalls ((List.range' p count).flatMap (Initializer64.sigmaStep i j)) heap (.wide 0)| ≤
        sigmaCapBdry (p + count - 1) := by
  induction count generalizing p heap with
  | zero =>
    simpa [Initializer64Safety.SafeCalls, Initializer64.executeCalls] using accumulator
  | succ count ih =>
    have step := bdry_sigmaStep_safe i j p heap small lower positive (by omega) bounded pivots accumulator
    have nextBound : BdryCoeffs i j (Initializer64.executeCalls (Initializer64.sigmaStep i j p) heap) := by
      intro r c hr hc
      rw [bdry_sigmaStep_frame_nu]
      exact bounded r c hr hc
    have nextPivots : Initializer64Safety.Pivots j (Initializer64.executeCalls (Initializer64.sigmaStep i j p) heap) := by
      intro q hq
      rw [bdry_sigmaStep_frame_nu]
      exact pivots q hq
    have rest := ih (p + 1) _ (by omega) (by omega) nextBound nextPivots
      (by simpa only [Nat.add_sub_cancel] using step.2)
    rw [List.range'_succ, List.flatMap_cons, Initializer64Safety.safe_append, Initializer64.executeCalls_append]
    exact ⟨⟨step.1, rest.1⟩, by simpa only [show p + 1 + count - 1 = p + (count + 1) - 1 by omega] using rest.2⟩

private theorem bdry_schurCell_safe (i j : Nat) (heap : Initializer64.Heap)
    (small : i ≤ 1023) (lower : j ≤ i) (bounded : BdryCoeffs i j heap)
    (pivots : Initializer64Safety.Pivots j heap)
    (gram : CellSafety64.Digits (heap (.gram i j)) 35)
    (result : CellSafety64.Digits (Initializer64.executeCalls (Initializer64.schurCell i j) heap (.nu i j)) 35137) :
    Initializer64Safety.SafeCalls (Initializer64.schurCell i j) heap := by
  by_cases zero : j = 0
  · subst j
    rw [Initializer64.schurCell, ite_eq_left rfl]
    exact ⟨Initializer64Safety.digits_mono gram (show 35 ≤ 35137 by decide), True.intro⟩
  · have hpos : 0 < j := by omega
    have di0 := bdry_coeff_digits i j i 0 heap small lower bounded (by omega) hpos
    have dj0 := bdry_coeff_digits i j j 0 heap small lower bounded lower hpos
    have hi00 := bounded i 0 (by omega) hpos
    have hj00 := bounded j 0 lower hpos
    have hposA1 : (0 : Int) ≤ TargetBounds.A := by unfold TargetBounds.A; positivity
    have hi0 : |heap (.nu i 0)| ≤ 2 ^ 6 * TargetBounds.A := by
      simp only [Nat.zero_add, pow_one] at hi00
      split_ifs at hi00 <;> nlinarith
    have hj0 : |heap (.nu j 0)| ≤ 2 ^ 6 * TargetBounds.A := by
      simp only [Nat.zero_add, pow_one] at hj00
      split_ifs at hj00 <;> nlinarith
    have hinit_mul : |heap (.nu i 0) * heap (.nu j 0)| ≤ sigmaCapBdry 0 := by
      rw [abs_mul]
      have hm := mul_le_mul hi0 hj0 (abs_nonneg _) (by unfold TargetBounds.A; positivity)
      unfold sigmaCapBdry TargetSchurBounds.sigmaCap TargetSchurBounds.sigmaExponent
      norm_num at hm ⊢; nlinarith
    have firstStep : Initializer64Safety.NumericSafe (.mul (.wide 0) (.nu i 0) (.nu j 0)) heap :=
      ⟨35137, 35137, di0, dj0, by decide⟩
    let h0 := Initializer64.executeCall heap (.mul (.wide 0) (.nu i 0) (.nu j 0))
    have hb0 : BdryCoeffs i j h0 := fun r c hr hc => by
      simpa [h0, Initializer64.executeCall, Initializer64.Call.target] using bounded r c hr hc
    have hp0 : Initializer64Safety.Pivots j h0 := fun q hq => by
      simpa [h0, Initializer64.executeCall, Initializer64.Call.target] using pivots q hq
    have hacc0 : |h0 (.wide 0)| ≤ sigmaCapBdry 0 := by
      simpa [h0, Initializer64.executeCall, Initializer64.Call.target, Initializer64.Call.result] using hinit_mul
    have run := bdry_sigmaRange_safe i j (j - 1) 1 h0 small lower (by omega) (by omega) hb0 hp0 hacc0
    have runDigits : CellSafety64.Digits (Initializer64.sigmaRun i j heap (.wide 0)) 17972132 := by
      apply sigmaBdry_digits (j - 1) _ (by omega)
      have hrun_eq : Initializer64.sigmaRun i j heap =
          Initializer64.executeCalls ((List.range' 1 (j - 1)).flatMap (Initializer64.sigmaStep i j)) h0 := rfl
      rw [hrun_eq]
      simpa only [show 1 + (j - 1) - 1 = j - 1 by omega] using run.2
    have prior := bdry_coeff_digits i j (j - 1) (j - 1) heap small lower bounded (by omega) (by omega)
    have product : CellSafety64.Digits (heap (.nu (j - 1) (j - 1)) * heap (.gram i j)) 35172 :=
      Initializer64Safety.digits_product prior gram
    have finalValue : CellSafety64.Digits (heap (.nu (j - 1) (j - 1)) * heap (.gram i j) -
        Initializer64.sigma i j heap) 35137 := by
      simpa only [Initializer64.schurCell_value_int, ite_eq_right zero] using result
    have nuFrame := Initializer64.sigmaRun_frame i j heap (.nu (j - 1) (j - 1)) (by intro k; simp)
    have gramFrame := Initializer64.sigmaRun_frame i j heap (.gram i j) (by intro k; simp)
    have finish : Initializer64Safety.SafeCalls
        [.mul (.wide 1) (.nu (j - 1) (j - 1)) (.gram i j),
         .sub (.wide 2) (.wide 1) (.wide 0),
         .copy (.nu i j) (.wide 2)] (Initializer64.sigmaRun i j heap) := by
      simp only [Initializer64Safety.SafeCalls]
      refine ⟨?_, ?_, ?_, True.intro⟩
      · exact ⟨35137, 35, by simpa only [nuFrame] using prior, by simpa only [gramFrame] using gram, by decide⟩
      · simpa [Initializer64Safety.NumericSafe, Initializer64.executeCall, Initializer64.Call.target,
          Initializer64.Call.result, Initializer64Safety.capacity, Initializer64.Cell.toLayout,
          CellLayout64.Kind.capacity, nuFrame, gramFrame] using
          (show ∃ m n, CellSafety64.Digits (heap (.nu (j - 1) (j - 1)) * heap (.gram i j)) m ∧
            CellSafety64.Digits (Initializer64.sigmaRun i j heap (.wide 0)) n ∧ max m n + 1 ≤ 18022400
            from ⟨35172, 17972132, product, runDigits, by decide⟩)
      · simpa [Initializer64Safety.NumericSafe, Initializer64.executeCall, Initializer64.Call.target,
          Initializer64.Call.result, Initializer64Safety.capacity, Initializer64.Cell.toLayout,
          CellLayout64.Kind.capacity, nuFrame, gramFrame, Initializer64.sigmaRun_accumulator] using finalValue
    rw [Initializer64.schurCell, ite_eq_right zero, Initializer64Safety.safe_append, Initializer64Safety.safe_append]
    exact ⟨⟨⟨firstStep, True.intro⟩, run.1⟩, finish⟩

private theorem am_gm_two_abs (a b : Int) : 2 * |a * b| ≤ a ^ 2 + b ^ 2 := by
  have h1 : 0 ≤ (|a| - |b|) ^ 2 := sq_nonneg _
  rw [abs_mul]; nlinarith [sq_abs a, sq_abs b]

private theorem partial_row_sum_le_rowNorm {n : Nat} (basis : Hex.Matrix Int n n) (i : Fin n)
    (count : Nat) (hc : count ≤ n) :
    (∑ t : Fin count, (basis.row i)[t.val]'(Nat.lt_of_lt_of_le t.isLt hc) ^ 2) ≤ rowNorm basis i := by
  unfold rowNorm
  let emb : Fin count → Fin n := fun t => ⟨t.val, Nat.lt_of_lt_of_le t.isLt hc⟩
  have hsub : Finset.univ.image emb ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  have hnonneg : ∀ x ∈ (Finset.univ : Finset (Fin n)), (0 : Int) ≤ (basis.row i)[x] ^ 2 :=
    fun x _ => sq_nonneg _
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hnonneg x hx)
  rw [Finset.sum_image] at hsum
  · exact hsum
  · intro a _ b _ heq; exact Fin.ext (by simpa [emb] using congrArg Fin.val heq)

private theorem bdry_gramPlan_safe {n : Nat} (heap : Initializer64.Heap) (basis : Hex.Matrix Int n n)
    (small : n ≤ 1024) (boundary : TargetBounds.Boundary (Core.initial basis))
    (stored : Initializer64.StoresBasis heap basis) :
    Initializer64Safety.SafeCalls (Initializer64.gramPlan n) heap := by
  have hrow (r : Fin n) : rowNorm basis r ≤ TargetBounds.rowLimit := boundary.rows r
  have hcoord (r c : Fin n) : |(basis.row r)[c]| < 2 ^ 555 := boundary.coordinate r c
  let P (h : Initializer64.Heap) : Prop := Initializer64.StoresBasis h basis
  unfold Initializer64.gramPlan
  apply (Initializer64Safety.safe_flatMap (List.range n) _ P ?_ heap stored).1
  intro i hi h1 hs1
  have hi' : i < n := List.mem_range.mp hi
  apply Initializer64Safety.safe_flatMap (List.range n) _ P ?_ h1 hs1
  intro j hj h2 hs2
  have hj' : j < n := List.mem_range.mp hj
  let cleared := Initializer64.executeCall h2 (.zero (.wide 0))
  have hsc : Initializer64.StoresBasis cleared basis := fun r c => by
    simpa [cleared, Initializer64.executeCall, Initializer64.Call.target] using hs2 r c
  have hsteps : ∀ count (hcn : count ≤ n),
      Initializer64Safety.SafeCalls ((List.range count).flatMap (Initializer64.gramStep i j)) cleared ∧
      Initializer64.executeCalls ((List.range count).flatMap (Initializer64.gramStep i j)) cleared (.wide 0) =
        ∑ t : Fin count, (basis.row ⟨i, hi'⟩)[t.val]'(by omega) * (basis.row ⟨j, hj'⟩)[t.val]'(by omega) ∧
      Initializer64.StoresBasis (Initializer64.executeCalls ((List.range count).flatMap (Initializer64.gramStep i j)) cleared) basis := by
    intro count
    induction count with
    | zero =>
      intro _
      exact ⟨True.intro, by simp [cleared, Initializer64.executeCalls, Initializer64.executeCall, Initializer64.Call.target, Initializer64.Call.result], hsc⟩
    | succ c ih =>
      intro hcn
      obtain ⟨hs_prev, hsum_prev, hsb_prev⟩ := ih (by omega)
      let hc_heap := Initializer64.executeCalls ((List.range c).flatMap (Initializer64.gramStep i j)) cleared
      have hbi : hc_heap (.basis i c) = (basis.row ⟨i, hi'⟩)[c]'(by omega) := hsb_prev ⟨i, hi'⟩ ⟨c, by omega⟩
      have hbj : hc_heap (.basis j c) = (basis.row ⟨j, hj'⟩)[c]'(by omega) := hsb_prev ⟨j, hj'⟩ ⟨c, by omega⟩
      have hdi : CellSafety64.Digits (hc_heap (.basis i c)) 18 :=
        Initializer64Safety.digits_of_bits _ 555 18 (by decide) (by decide) (by rw [hbi]; exact hcoord ⟨i, hi'⟩ ⟨c, by omega⟩)
      have hdj : CellSafety64.Digits (hc_heap (.basis j c)) 18 :=
        Initializer64Safety.digits_of_bits _ 555 18 (by decide) (by decide) (by rw [hbj]; exact hcoord ⟨j, hj'⟩ ⟨c, by omega⟩)
      have hprod_lt : |hc_heap (.basis i c) * hc_heap (.basis j c)| < 2 ^ 1110 := by
        rw [abs_mul, hbi, hbj]
        have h1 := hcoord ⟨i, hi'⟩ ⟨c, by omega⟩
        have h2 := hcoord ⟨j, hj'⟩ ⟨c, by omega⟩
        calc |(basis.row ⟨i, hi'⟩)[c]'(by omega)| * |(basis.row ⟨j, hj'⟩)[c]'(by omega)|
            < (2 : Int) ^ 555 * (2 : Int) ^ 555 := mul_lt_mul'' h1 h2 (abs_nonneg _) (abs_nonneg _)
          _ = 2 ^ 1110 := by rw [← pow_add]
      have hdprod : CellSafety64.Digits (hc_heap (.basis i c) * hc_heap (.basis j c)) 35 :=
        Initializer64Safety.digits_of_bits _ 1110 35 (by decide) (by decide) hprod_lt
      have hpart_bound : ∀ k (hkn : k ≤ n),
          |∑ t : Fin k, (basis.row ⟨i, hi'⟩)[t.val]'(by omega) * (basis.row ⟨j, hj'⟩)[t.val]'(by omega)| ≤
            TargetBounds.rowLimit := by
        intro k hkn
        have htri : |∑ t : Fin k, (basis.row ⟨i, hi'⟩)[t.val]'(by omega) * (basis.row ⟨j, hj'⟩)[t.val]'(by omega)| ≤
            ∑ t : Fin k, |(basis.row ⟨i, hi'⟩)[t.val]'(by omega) * (basis.row ⟨j, hj'⟩)[t.val]'(by omega)| :=
          Finset.abs_sum_le_sum_abs _ _
        have ham : 2 * ∑ t : Fin k, |(basis.row ⟨i, hi'⟩)[t.val]'(by omega) * (basis.row ⟨j, hj'⟩)[t.val]'(by omega)| ≤
            (∑ t : Fin k, (basis.row ⟨i, hi'⟩)[t.val]'(by omega) ^ 2) +
            (∑ t : Fin k, (basis.row ⟨j, hj'⟩)[t.val]'(by omega) ^ 2) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun t _ => am_gm_two_abs _ _
        have hri := (partial_row_sum_le_rowNorm basis ⟨i, hi'⟩ k hkn).trans (hrow ⟨i, hi'⟩)
        have hrj := (partial_row_sum_le_rowNorm basis ⟨j, hj'⟩ k hkn).trans (hrow ⟨j, hj'⟩)
        linarith
      have hle_prev : |hc_heap (.wide 0)| ≤ TargetBounds.rowLimit := by
        dsimp only [hc_heap]; rw [hsum_prev]; exact hpart_bound c (by omega)
      have hdprev : CellSafety64.Digits (hc_heap (.wide 0)) 35 :=
        Initializer64Safety.digits_of_bits _ 1110 35 (by decide) (by decide)
          (hle_prev.trans_lt (by unfold TargetBounds.rowLimit; decide))
      have hsum_next : hc_heap (.wide 0) + hc_heap (.basis i c) * hc_heap (.basis j c) =
          ∑ t : Fin (c + 1), (basis.row ⟨i, hi'⟩)[t.val]'(by omega) * (basis.row ⟨j, hj'⟩)[t.val]'(by omega) := by
        rw [hbi, hbj]; dsimp only [hc_heap]; rw [hsum_prev, Fin.sum_univ_castSucc]; rfl
      have hle_after : |hc_heap (.wide 0) + hc_heap (.basis i c) * hc_heap (.basis j c)| ≤ TargetBounds.rowLimit := by
        rw [hsum_next]; exact hpart_bound (c + 1) hcn
      have hdafter : CellSafety64.Digits (hc_heap (.wide 0) + hc_heap (.basis i c) * hc_heap (.basis j c)) 35 :=
        Initializer64Safety.digits_of_bits _ 1110 35 (by decide) (by decide)
          (hle_after.trans_lt (by unfold TargetBounds.rowLimit; decide))
      have hstep_safe : Initializer64Safety.SafeCalls (Initializer64.gramStep i j c) hc_heap := by
        simp only [Initializer64.gramStep, Initializer64Safety.SafeCalls]
        refine ⟨⟨18, 18, hdi, hdj, by decide⟩, ?_, ?_, True.intro⟩
        · simpa [Initializer64Safety.NumericSafe, Initializer64.executeCall, Initializer64.Call.target,
            Initializer64.Call.result, Initializer64Safety.capacity, Initializer64.Cell.toLayout,
            CellLayout64.Kind.capacity] using
            (show ∃ m n, CellSafety64.Digits (hc_heap (.wide 0)) m ∧
              CellSafety64.Digits (hc_heap (.basis i c) * hc_heap (.basis j c)) n ∧ max m n + 1 ≤ 18022400
              from ⟨35, 35, hdprev, hdprod, by decide⟩)
        · simpa [Initializer64Safety.NumericSafe, Initializer64.executeCall, Initializer64.Call.target,
            Initializer64.Call.result, Initializer64Safety.capacity, Initializer64.Cell.toLayout,
            CellLayout64.Kind.capacity] using Initializer64Safety.digits_mono hdafter (by decide)
      have hsplit : (List.range (c + 1)).flatMap (Initializer64.gramStep i j) =
          (List.range c).flatMap (Initializer64.gramStep i j) ++ Initializer64.gramStep i j c := by
        simp [List.range_succ, List.flatMap_append]
      rw [hsplit, Initializer64Safety.safe_append, Initializer64.executeCalls_append]
      refine ⟨⟨hs_prev, hstep_safe⟩, ?_, ?_⟩
      · rw [Initializer64.gramStep_accumulator]; exact hsum_next
      · intro r col; rw [Initializer64.gramStep_basis]; exact hsb_prev r col
  obtain ⟨hsteps_safe, hsteps_sum, hsteps_sb⟩ := hsteps n (Nat.le_refl n)
  have hgram_digits : CellSafety64.Digits
      (Initializer64.executeCalls ((List.range n).flatMap (Initializer64.gramStep i j)) cleared (.wide 0)) 35 := by
    rw [hsteps_sum]
    have htri : |∑ t : Fin n, (basis.row ⟨i, hi'⟩)[t.val] * (basis.row ⟨j, hj'⟩)[t.val]| ≤
        ∑ t : Fin n, |(basis.row ⟨i, hi'⟩)[t.val] * (basis.row ⟨j, hj'⟩)[t.val]| := Finset.abs_sum_le_sum_abs _ _
    have ham : 2 * ∑ t : Fin n, |(basis.row ⟨i, hi'⟩)[t.val] * (basis.row ⟨j, hj'⟩)[t.val]| ≤
        rowNorm basis ⟨i, hi'⟩ + rowNorm basis ⟨j, hj'⟩ := by
      unfold rowNorm; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun t _ => am_gm_two_abs _ _
    have hle : |∑ t : Fin n, (basis.row ⟨i, hi'⟩)[t.val] * (basis.row ⟨j, hj'⟩)[t.val]| ≤ TargetBounds.rowLimit := by
      linarith [hrow ⟨i, hi'⟩, hrow ⟨j, hj'⟩]
    exact Initializer64Safety.digits_of_bits _ 1110 35 (by decide) (by decide)
      (hle.trans_lt (by unfold TargetBounds.rowLimit; decide))
  refine ⟨?_, ?_⟩
  · unfold Initializer64.gramCell
    rw [Initializer64Safety.safe_append, Initializer64Safety.safe_append]
    exact ⟨⟨⟨True.intro, True.intro⟩, hsteps_safe⟩, ⟨hgram_digits, True.intro⟩⟩
  · intro r col; rw [Initializer64.gramCell_basis]; exact hs2 r col

/-- Complete `Initializer64` safety for ANY basis satisfying `TargetBounds.Boundary (Core.initial basis)`
(no `EntryBound 2^{544}` needed — works directly after `fn_euclid128`!). -/
theorem w6_initializer_safe_of_boundary {n : Nat} (values : Heap) (basis : Hex.Matrix Int n n)
    (small : n ≤ 1024) (boundary : TargetBounds.Boundary (Core.initial basis))
    (stored : Initializer64.StoresBasis (project values) basis) :
    AllSafe ((Initializer64.plan n).map liftCall) values := by
  have hcanon : ∀ i j, i < n → j < n →
      |Hex.GramSchmidt.Int.getArrayEntry (Hex.GramSchmidt.Int.scaledCoeffRowsSchur basis) i j| ≤
        (if i = j then TargetBounds.A ^ (j + 1) else 2 ^ 6 * TargetBounds.A ^ (j + 1)) := by
    intro i j hi hj
    by_cases hji : j ≤ i
    · by_cases heq : i = j
      · subst heq
        simp only [ite_true]
        rw [TargetSchurBounds.canonical_diagonal basis i hi]
        have hd := boundary.determinant ⟨i + 1, by omega⟩
        rw [abs_of_pos hd.1]
        unfold TargetBounds.A; rw [← pow_mul]; exact hd.2
      · simp only [heq, ite_false]
        have hlt : j < i := by omega
        have hnu : Nu (Core.initial basis) ⟨i, hi⟩ ⟨j, hj⟩ =
            Hex.GramSchmidt.Int.getArrayEntry (Hex.GramSchmidt.Int.scaledCoeffRowsSchur basis) i j := by
          rw [← Hex.GramSchmidt.Int.scaledCoeffs_entry_eq_getArrayEntry basis ⟨i, hi⟩ ⟨j, hj⟩]
          exact (Core.initial_valid basis).ν_eq i j hi hj hlt
        have hb := boundary.coefficient ⟨i, hi⟩ ⟨j, hj⟩ hlt
        rw [hnu] at hb
        have hbd : TargetBounds.boundaryNuLimit j = 2 ^ 6 * TargetBounds.A ^ (j + 1) := by
          unfold TargetBounds.boundaryNuLimit TargetBounds.A
          rw [← pow_mul, ← pow_add]; congr 1; omega
        rw [← hbd]; exact hb.le
    · have hz : Hex.GramSchmidt.Int.getArrayEntry (Hex.GramSchmidt.Int.scaledCoeffRowsSchur basis) i j = 0 := by
        rw [← Hex.GramSchmidt.Int.scaledCoeffs_entry_eq_getArrayEntry basis ⟨i, hi⟩ ⟨j, hj⟩]
        exact Hex.GramSchmidt.Int.scaledCoeffs_upper basis i j hi hj (by omega)
      rw [hz, abs_zero]
      split_ifs <;> (unfold TargetBounds.A; positivity)
  have hcanon_digits : ∀ i j, i < n → j < n →
      CellSafety64.Digits (Hex.GramSchmidt.Int.getArrayEntry (Hex.GramSchmidt.Int.scaledCoeffRowsSchur basis) i j) 35137 := by
    intro i j hi hj
    have hb := hcanon i j hi hj
    have hle : |Hex.GramSchmidt.Int.getArrayEntry (Hex.GramSchmidt.Int.scaledCoeffRowsSchur basis) i j| ≤
        2 ^ 6 * TargetBounds.A ^ (j + 1) := by
      split_ifs at hb
      · have : (0 : Int) ≤ TargetBounds.A ^ (j + 1) := by unfold TargetBounds.A; positivity
        nlinarith
      · exact hb
    have hpow : (2 : Int) ^ 6 * TargetBounds.A ^ (j + 1) < (2 : Int) ^ (32 * 35137) := by
      rw [TargetBounds.A, ← pow_mul, ← pow_add]
      exact pow_lt_pow_right₀ (by decide) (by omega)
    exact Initializer64Safety.digits_of_bits _ (32 * 35137) 35137 (by decide) (by omega) (hle.trans_lt hpow)
  have hplan_safe : Initializer64Safety.SafeCalls (Initializer64.plan n) (project values) := by
    have hgram_safe := bdry_gramPlan_safe (project values) basis small boundary stored
    have grams := Initializer64.gramPlan_source (project values) basis stored
    have hschur_suffix : ∀ (after before : List (Nat × Nat)),
        before ++ after = Initializer64.schurEntries n →
        Initializer64Safety.SafeCalls (Initializer64.schurSteps after)
          (Initializer64.schurPrefixHeap before n (Initializer64.executeCalls (Initializer64.gramPlan n) (project values))) := by
      intro after
      induction after with
      | nil => intro _ _; trivial
      | cons entry after ih =>
        intro before split
        rcases entry with ⟨i, j⟩
        have active := Initializer64.schurEntries_bounds n i j (by rw [← split]; simp)
        have hcell : Initializer64Safety.SafeCalls (Initializer64.schurCell i j)
            (Initializer64.schurPrefixHeap before n (Initializer64.executeCalls (Initializer64.gramPlan n) (project values))) := by
          apply bdry_schurCell_safe i j _ (by omega) active.2
          · intro r c hr hc
            rw [Initializer64.schurPrefix_coefficient_source _ basis grams before after i j r c split hr hc]
            exact hcanon r c (by omega) (by omega)
          · intro p hp
            rw [Initializer64.schurPrefix_diagonal_source _ basis grams before after i j p split hp,
              TargetSchurBounds.canonical_diagonal basis p (by omega)]
            exact (boundary.determinant ⟨p + 1, by omega⟩).1
          · have hgi : Initializer64.schurPrefixHeap before n (Initializer64.executeCalls (Initializer64.gramPlan n) (project values)) (.gram i j) =
                ∑ t : Fin n, (basis.row ⟨i, active.1⟩)[t] * (basis.row ⟨j, by omega⟩)[t] := by
              have hgrid := Initializer64.grid_entry Initializer64.Cell.gram n i j
                (Initializer64.schurPrefixHeap before n (Initializer64.executeCalls (Initializer64.gramPlan n) (project values)))
                active.1 (by omega)
              rw [← hgrid, Initializer64Safety.schurPrefix_gram, grams]
              simp [Hex.GramSchmidt.Int.gramRows, Hex.GramSchmidt.Int.getArrayEntry, active.1, show j < n by omega,
                HexMatrixTheory.dotProduct_eq, dotProduct, HexMatrixTheory.vectorEquiv]
            rw [hgi]
            have htri : |∑ t : Fin n, (basis.row ⟨i, active.1⟩)[t] * (basis.row ⟨j, by omega⟩)[t]| ≤
                ∑ t : Fin n, |(basis.row ⟨i, active.1⟩)[t] * (basis.row ⟨j, by omega⟩)[t]| := Finset.abs_sum_le_sum_abs _ _
            have ham : 2 * ∑ t : Fin n, |(basis.row ⟨i, active.1⟩)[t] * (basis.row ⟨j, by omega⟩)[t]| ≤
                rowNorm basis ⟨i, active.1⟩ + rowNorm basis ⟨j, by omega⟩ := by
              unfold rowNorm; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_le_sum fun t _ => am_gm_two_abs _ _
            have hri : rowNorm basis ⟨i, active.1⟩ ≤ TargetBounds.rowLimit := boundary.rows ⟨i, active.1⟩
            have hrj : rowNorm basis ⟨j, by omega⟩ ≤ TargetBounds.rowLimit := boundary.rows ⟨j, by omega⟩
            have hle : |∑ t : Fin n, (basis.row ⟨i, active.1⟩)[t] * (basis.row ⟨j, by omega⟩)[t]| ≤ TargetBounds.rowLimit := by
              linarith
            exact Initializer64Safety.digits_of_bits _ 1110 35 (by decide) (by decide)
              (hle.trans_lt (by unfold TargetBounds.rowLimit; decide))
          · have stepSplit : (before ++ [(i, j)]) ++ after = Initializer64.schurEntries n := by
              simpa only [List.append_assoc, List.singleton_append] using split
            have source := Initializer64.schurPrefix_canonical n (before ++ [(i, j)]) after stepSplit _ _
              (Initializer64.schurPlan_source _ basis grams) i j active.1 (by omega)
              (Initializer64Safety.current_absent_after n before after i j split)
            rw [Initializer64Safety.schurPrefix_step] at source
            rw [source]
            exact hcanon_digits i j active.1 (by omega)
        have nextSplit : (before ++ [(i, j)]) ++ after = Initializer64.schurEntries n := by
          simpa only [List.append_assoc, List.singleton_append] using split
        have rest := ih (before ++ [(i, j)]) nextSplit
        rw [Initializer64Safety.schurPrefix_step] at rest
        change Initializer64Safety.SafeCalls (Initializer64.schurCell i j ++ Initializer64.schurSteps after) _
        exact (Initializer64Safety.safe_append _ _ _).mpr ⟨hcell, rest⟩
    have hschur_safe : Initializer64Safety.SafeCalls (Initializer64.schurPlan n)
        (Initializer64.executeCalls (Initializer64.gramPlan n) (project values)) := by
      rw [Initializer64.schurPlan_entries, Initializer64Safety.safe_append]
      refine ⟨Initializer64Safety.zeroNu_safe n _, ?_⟩
      simpa [Initializer64.schurPrefixHeap, Initializer64.schurSteps, Initializer64.executeCalls] using
        hschur_suffix (Initializer64.schurEntries n) [] (by simp)
    have schur := Initializer64.schurPlan_source _ basis grams
    rw [Initializer64.plan, Initializer64Safety.safe_append, Initializer64Safety.safe_append]
    refine ⟨⟨hgram_safe, hschur_safe⟩, ?_⟩
    rw [Initializer64.executeCalls_append]
    apply Initializer64Safety.determinantPlan_safe
    intro i hi
    have hgrid := Initializer64.grid_entry Initializer64.Cell.nu n i i
      (Initializer64.executeCalls (Initializer64.schurPlan n) (Initializer64.executeCalls (Initializer64.gramPlan n) (project values))) hi hi
    rw [← hgrid, schur]
    exact hcanon_digits i i hi hi
  apply lift_safe (Initializer64.plan n) values (project values) (project_refl values) hplan_safe
  · exact Initializer64.plan_allocated n small
  · intro call member source read equal
    apply Initializer64.plan_output_separation n call member
    rw [equal]; exact read

/-! ## Section 3: Decidable `ClosedAbove` CFG Traps & Direct Transport (`Startup`, `Init`, `HexLLL`, `Output`) -/

/-- State trap closed under every non-ECALL step of `CellImage64.image`: either `pc ∈ [lo..3024]`
or `pc ∈ [3025..3561]` (leaf subroutine) with return link `x1 ∈ [lo..3025]`. -/
def ClosedAbove (lo : Nat) (s : State) : Prop :=
  (∃ j, lo ≤ j ∧ j < 3025 ∧ s.pc = pcAt j) ∨
  ((∃ j, 3025 ≤ j ∧ j < 3562 ∧ s.pc = pcAt j) ∧ (∃ r, lo ≤ r ∧ r ≤ 3025 ∧ s.getReg .x1 = pcAt r))

private def isPCAtRange (a b : Nat) (w : Word) : Bool :=
  let n := w.toNat
  decide (0x1000 ≤ n ∧ n % 4 = 0 ∧ a ≤ (n - 0x1000) / 4 ∧ (n - 0x1000) / 4 < b)

private def instrNoWriteX1 (i : Instr) : Bool :=
  match i with
  | .SB .. | .SH .. | .SW .. | .SD ..
  | .BEQ .. | .BNE .. | .BLT .. | .BGE .. | .BLTU .. | .BGEU ..
  | .FENCE | .ECALL | .EBREAK => true
  | .ADD rd .. | .SUB rd .. | .SLL rd .. | .SLT rd .. | .SLTU rd ..
  | .XOR rd .. | .SRL rd .. | .SRA rd .. | .OR rd .. | .AND rd ..
  | .MUL rd .. | .MULH rd .. | .MULHSU rd .. | .MULHU rd ..
  | .DIV rd .. | .DIVU rd .. | .REM rd .. | .REMU rd ..
  | .ADDI rd .. | .SLTI rd .. | .SLTIU rd .. | .XORI rd .. | .ORI rd .. | .ANDI rd ..
  | .SLLI rd .. | .SRLI rd .. | .SRAI rd ..
  | .ADDIW rd .. | .SLLIW rd .. | .SRLIW rd .. | .SRAIW rd ..
  | .ADDW rd .. | .SUBW rd .. | .SLLW rd .. | .SRLW rd .. | .SRAW rd ..
  | .MULW rd .. | .DIVW rd .. | .DIVUW rd .. | .REMW rd .. | .REMUW rd ..
  | .LUI rd .. | .AUIPC rd .. | .JAL rd .. | .JALR rd ..
  | .LB rd .. | .LH rd .. | .LW rd .. | .LD rd ..
  | .LBU rd .. | .LHU rd .. | .LWU rd .. => rd != .x1
  | _ => false

private def mainBodyOk (lo idx : Nat) (w : BitVec 32) : Bool :=
  match decodeInstruction w with
  | none => false
  | some (.base .ECALL) => true
  | some (.base (.JAL .x0 off)) => isPCAtRange lo 3025 (pcAt idx + signExtend21 off)
  | some (.base (.JAL .x1 off)) =>
      decide (lo ≤ idx + 1 ∧ idx + 1 ≤ 3025) &&
      isPCAtRange 3025 3562 (pcAt idx + signExtend21 off)
  | some (.base (.JAL _ _)) => false
  | some (.base (.JALR ..)) => false
  | some (.base (.BEQ _ _ off)) | some (.base (.BNE _ _ off))
  | some (.base (.BLT _ _ off)) | some (.base (.BGE _ _ off))
  | some (.base (.BLTU _ _ off)) | some (.base (.BGEU _ _ off)) =>
      decide (lo ≤ idx + 1 ∧ idx + 1 < 3025) &&
      isPCAtRange lo 3025 (pcAt idx + signExtend13 off)
  | some (.base _) => decide (lo ≤ idx + 1 ∧ idx + 1 < 3025)
  | some (.word ..) | some (.sraiw ..) => decide (lo ≤ idx + 1 ∧ idx + 1 < 3025)

private def leafBodyOk (idx : Nat) (w : BitVec 32) : Bool :=
  match decodeInstruction w with
  | none => false
  | some (.base .ECALL) => true
  | some (.base (.JALR .x0 .x1 off)) => off == BitVec.ofNat 12 0
  | some (.base (.JALR ..)) => false
  | some (.base (.JAL .x0 off)) => isPCAtRange 3025 3562 (pcAt idx + signExtend21 off)
  | some (.base (.JAL ..)) => false
  | some (.base (.BEQ _ _ off)) | some (.base (.BNE _ _ off))
  | some (.base (.BLT _ _ off)) | some (.base (.BGE _ _ off))
  | some (.base (.BLTU _ _ off)) | some (.base (.BGEU _ _ off)) =>
      decide (3025 ≤ idx + 1 ∧ idx + 1 < 3562) &&
      isPCAtRange 3025 3562 (pcAt idx + signExtend13 off)
  | some (.base i) => decide (3025 ≤ idx + 1 ∧ idx + 1 < 3562) && instrNoWriteX1 i
  | some (.word _ rd _ _) => decide (3025 ≤ idx + 1 ∧ idx + 1 < 3562) && (rd != .x1)
  | some (.sraiw rd _ _) => decide (3025 ≤ idx + 1 ∧ idx + 1 < 3562) && (rd != .x1)

private def checkList (idx : Nat) (f : Nat → BitVec 32 → Bool) : List (BitVec 32) → Bool
  | [] => true
  | w :: ws => f idx w && checkList (idx + 1) f ws

private theorem checkList_getElem? {start idx : Nat} {f : Nat → BitVec 32 → Bool} {xs : List (BitVec 32)}
    (h : checkList start f xs = true) (hlo : start ≤ idx) (hlt : idx - start < xs.length) :
    ∃ w, xs[idx - start]? = some w ∧ f idx w = true := by
  induction xs generalizing start with
  | nil => simp at hlt
  | cons w ws ih =>
    simp only [checkList, Bool.and_eq_true] at h
    by_cases heq : idx = start
    · subst heq; exact ⟨w, by simp, h.1⟩
    · have hsub : idx - start = (idx - (start + 1)) + 1 := by omega
      rw [hsub, List.getElem?_cons_succ]
      exact ih h.2 (by omega) (by simp only [List.length_cons] at hlt; omega)

private def checkRange (lo hi : Nat) (f : Nat → BitVec 32 → Bool) : Bool :=
  checkList lo f ((CellImage64.image.code.drop lo).take (hi - lo))

private def isLeafReturnPos (idx : Nat) (w : BitVec 32) : Bool :=
  match decodeInstruction w with
  | some (.base (.JALR .x0 .x1 _)) => decide (3029 ≤ idx)
  | _ => true

private theorem cell_leaf_ok : checkRange 3025 3562 leafBodyOk = true := by decide
private theorem cell_main_338_ok : checkRange 338 3025 (mainBodyOk 338) = true := by decide
private theorem cell_main_988_ok : checkRange 988 3025 (mainBodyOk 988) = true := by decide
private theorem cell_main_989_ok : checkRange 989 3025 (mainBodyOk 989) = true := by decide
private theorem cell_ret_pos_ok : checkList 0 isLeafReturnPos CellImage64.image.code = true := by decide

theorem cell_jalr_return_ge_3029 {idx : Nat}
    (h : (CellImage64.image.code[idx]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 0))) :
    3029 ≤ idx ∧ idx < 3562 := by
  have hclen : CellImage64.image.code.length = 3562 := CellImage64.code_length
  have hlt : idx < CellImage64.image.code.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h
  obtain ⟨w, hw, hok⟩ := checkList_getElem? cell_ret_pos_ok (Nat.zero_le idx) (by simpa using hlt)
  rw [Nat.sub_zero] at hw
  rw [hw] at h
  unfold isLeafReturnPos at hok
  rw [show decodeInstruction w = some (.base (.JALR .x0 .x1 0)) from h] at hok
  exact ⟨of_decide_eq_true hok, by omega⟩

private theorem pcAt_of_isPCAtRange {a b : Nat} {w : Word} (h : isPCAtRange a b w = true) :
    ∃ j, a ≤ j ∧ j < b ∧ w = pcAt j := by
  unfold isPCAtRange at h
  have h' := of_decide_eq_true h
  refine ⟨(w.toNat - 0x1000) / 4, h'.2.2.1, h'.2.2.2, ?_⟩
  apply BitVec.eq_of_toNat_eq
  unfold pcAt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem fetch_cell_at {s : State} {j : Nat} (hj : j < 3562) (hpc : s.pc = pcAt j) :
    fetch CellImage64.image s = (CellImage64.image.code[j]?).bind decodeInstruction := by
  unfold fetch; rw [hpc]
  have hnat : (pcAt j).toNat = 0x1000 + 4 * j := by
    unfold pcAt; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcond : 0x1000 ≤ (pcAt j).toNat ∧ (pcAt j).toNat % 4 = 0 := by omega
  have hdiv : ((pcAt j).toNat - 0x1000) / 4 = j := by omega
  simp only [hcond, and_self, ↓reduceIte, hdiv]
  cases CellImage64.image.code[j]? <;> rfl

private theorem execInstrBr_getReg_x1_of_noWrite (s : State) (i : Instr) (h : instrNoWriteX1 i = true) :
    (execInstrBr s i).getReg .x1 = s.getReg .x1 := by
  have hset : ∀ (rd : Reg) (v : Word), (rd != .x1) = true → (s.setReg rd v).getReg .x1 = s.getReg .x1 := by
    intro rd v hne; exact getReg_setReg_ne s rd .x1 (by simpa using hne) v
  cases i <;> simp only [instrNoWriteX1] at h <;> try exact absurd h Bool.false_ne_true
  all_goals first
    | rfl
    | (simp only [execInstrBr, getReg_setPC]; exact hset _ _ h)
    | (simp only [execInstrBr]; split <;> rfl)
    | (simp only [execInstrBr, getReg_setPC, getReg_setMem])
    | (simp only [execInstrBr, getReg_setPC])

private theorem execInstrBr_pc_adv (s : State) (i : Instr)
    (h1 : ∀ rd off, i ≠ .JAL rd off) (h2 : ∀ rd rs off, i ≠ .JALR rd rs off)
    (h3 : ∀ r1 r2 off, i ≠ .BEQ r1 r2 off) (h4 : ∀ r1 r2 off, i ≠ .BNE r1 r2 off)
    (h5 : ∀ r1 r2 off, i ≠ .BLT r1 r2 off) (h6 : ∀ r1 r2 off, i ≠ .BGE r1 r2 off)
    (h7 : ∀ r1 r2 off, i ≠ .BLTU r1 r2 off) (h8 : ∀ r1 r2 off, i ≠ .BGEU r1 r2 off) :
    (execInstrBr s i).pc = s.pc + 4 := by
  cases i
  all_goals first
    | rfl
    | exact absurd rfl (h1 _ _)
    | exact absurd rfl (h2 _ _ _)
    | exact absurd rfl (h3 _ _ _)
    | exact absurd rfl (h4 _ _ _)
    | exact absurd rfl (h5 _ _ _)
    | exact absurd rfl (h6 _ _ _)
    | exact absurd rfl (h7 _ _ _)
    | exact absurd rfl (h8 _ _ _)

private theorem checkRange_at {lo hi idx : Nat} {f : Nat → BitVec 32 → Bool}
    (hall : checkRange lo hi f = true) (hhi_le : hi ≤ 3562) (hlo : lo ≤ idx) (hhi : idx < hi) :
    ∃ w, CellImage64.image.code[idx]? = some w ∧ f idx w = true := by
  have hclen : CellImage64.image.code.length = 3562 := CellImage64.code_length
  have hlen : ((CellImage64.image.code.drop lo).take (hi - lo)).length = hi - lo := by
    rw [List.length_take, List.length_drop, hclen]; omega
  obtain ⟨w, hw, hok⟩ := checkList_getElem? hall hlo (by omega)
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show lo + (idx - lo) = idx by omega] at hw
  exact ⟨w, hw, hok⟩

private theorem ordinaryStep_base_eq {s next : State} {op : Instr}
    (hord : ordinaryStep s (.base op) = some next) : next = execInstrBr s op := by
  unfold ordinaryStep at hord
  cases op <;> simp only at hord
  all_goals first
    | exact (Option.some.inj hord).symm
    | cases hord
    | (split at hord; exact (Option.some.inj hord).symm; cases hord)

theorem closedAbove_step {lo : Nat} (hmain : checkRange lo 3025 (mainBodyOk lo) = true)
    {s next : State} {instr : Instruction} (hclosed : ClosedAbove lo s)
    (hfetch : fetch CellImage64.image s = some instr) (hne : instr ≠ .base .ECALL)
    (hord : ordinaryStep s instr = some next) :
    ClosedAbove lo next := by
  rcases hclosed with ⟨j, hj1, hj2, hpc⟩ | ⟨⟨j, hj1, hj2, hpc⟩, ⟨r, hr1, hr2, hx1⟩⟩
  · -- Main region `[lo..3024]`
    obtain ⟨w, hw, hok⟩ := checkRange_at hmain (by omega) hj1 hj2
    rw [fetch_cell_at (by omega) hpc, hw] at hfetch
    unfold mainBodyOk at hok
    rw [show decodeInstruction w = some instr from hfetch] at hok
    cases instr with
    | base op =>
      have hnext := ordinaryStep_base_eq hord
      subst hnext
      cases op
      case ECALL => exact absurd rfl hne
      case JAL rd off =>
        cases rd
        case x0 =>
          obtain ⟨j', h1, h2, hpc'⟩ := pcAt_of_isPCAtRange hok
          exact Or.inl ⟨j', h1, h2, by simp only [execInstrBr, pc_setPC, hpc]; exact hpc'⟩
        case x1 =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          obtain ⟨j', h1, h2, hpc'⟩ := pcAt_of_isPCAtRange hok.2
          refine Or.inr ⟨⟨j', h1, h2, by simp only [execInstrBr, pc_setPC, hpc]; exact hpc'⟩,
            ⟨j + 1, hok.1.1, hok.1.2, ?_⟩⟩
          simp only [execInstrBr, getReg_setPC, hpc, pcAt_succ]
          exact getReg_setReg_self s .x1 (by decide) _
        all_goals cases hok
      case JALR rd rs off => cases hok
      case BEQ r1 r2 off =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨j', h1, h2, hpc'⟩ := pcAt_of_isPCAtRange hok.2
        simp only [execInstrBr]; split
        · exact Or.inl ⟨j', h1, h2, by rw [pc_setPC, hpc]; exact hpc'⟩
        · exact Or.inl ⟨j + 1, hok.1.1, hok.1.2, by rw [pc_setPC, hpc, pcAt_succ]⟩
      case BNE r1 r2 off =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨j', h1, h2, hpc'⟩ := pcAt_of_isPCAtRange hok.2
        simp only [execInstrBr]; split
        · exact Or.inl ⟨j', h1, h2, by rw [pc_setPC, hpc]; exact hpc'⟩
        · exact Or.inl ⟨j + 1, hok.1.1, hok.1.2, by rw [pc_setPC, hpc, pcAt_succ]⟩
      case BLT r1 r2 off =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨j', h1, h2, hpc'⟩ := pcAt_of_isPCAtRange hok.2
        simp only [execInstrBr]; split
        · exact Or.inl ⟨j', h1, h2, by rw [pc_setPC, hpc]; exact hpc'⟩
        · exact Or.inl ⟨j + 1, hok.1.1, hok.1.2, by rw [pc_setPC, hpc, pcAt_succ]⟩
      case BGE r1 r2 off =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨j', h1, h2, hpc'⟩ := pcAt_of_isPCAtRange hok.2
        simp only [execInstrBr]; split
        · exact Or.inl ⟨j', h1, h2, by rw [pc_setPC, hpc]; exact hpc'⟩
        · exact Or.inl ⟨j + 1, hok.1.1, hok.1.2, by rw [pc_setPC, hpc, pcAt_succ]⟩
      case BLTU r1 r2 off =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨j', h1, h2, hpc'⟩ := pcAt_of_isPCAtRange hok.2
        simp only [execInstrBr]; split
        · exact Or.inl ⟨j', h1, h2, by rw [pc_setPC, hpc]; exact hpc'⟩
        · exact Or.inl ⟨j + 1, hok.1.1, hok.1.2, by rw [pc_setPC, hpc, pcAt_succ]⟩
      case BGEU r1 r2 off =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨j', h1, h2, hpc'⟩ := pcAt_of_isPCAtRange hok.2
        simp only [execInstrBr]; split
        · exact Or.inl ⟨j', h1, h2, by rw [pc_setPC, hpc]; exact hpc'⟩
        · exact Or.inl ⟨j + 1, hok.1.1, hok.1.2, by rw [pc_setPC, hpc, pcAt_succ]⟩
      all_goals
        have hok' := of_decide_eq_true hok
        exact Or.inl ⟨j + 1, hok'.1, hok'.2, by rw [execInstrBr_pc_adv s _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hpc, pcAt_succ]⟩
    | word op rd rs1 rs2 =>
      have hok' := of_decide_eq_true hok
      unfold ordinaryStep at hord; injection hord with hnext; subst hnext
      exact Or.inl ⟨j + 1, hok'.1, hok'.2, by simp only [pc_setPC, hpc, pcAt_succ]⟩
    | sraiw rd rs sh =>
      have hok' := of_decide_eq_true hok
      unfold ordinaryStep at hord; injection hord with hnext; subst hnext
      exact Or.inl ⟨j + 1, hok'.1, hok'.2, by simp only [pc_setPC, hpc, pcAt_succ]⟩
  · -- Leaf region `[3025..3561]` with `x1 = pcAt r` (`lo ≤ r ≤ 3025`)
    obtain ⟨w, hw, hok⟩ := checkRange_at cell_leaf_ok (by omega) hj1 hj2
    rw [fetch_cell_at hj2 hpc, hw] at hfetch
    unfold leafBodyOk at hok
    rw [show decodeInstruction w = some instr from hfetch] at hok
    cases instr with
    | base op =>
      have hnext := ordinaryStep_base_eq hord
      subst hnext
      cases op
      case ECALL => exact absurd rfl hne
      case JALR rd rs off =>
        cases rd
        case x0 =>
          cases rs
          case x1 =>
            have hoff : off = BitVec.ofNat 12 0 := beq_iff_eq.mp hok
            subst hoff
            have hr_lt : r < 3025 ∨ r = 3025 := by omega
            have hpc_ret : (execInstrBr s (.JALR .x0 .x1 (BitVec.ofNat 12 0))).pc = pcAt r := by
              simp only [execInstrBr, pc_setPC, hx1, signExtend12_ofNat_small (v := 0) (by decide)]
              simpa only [BitVec.add_zero] using pcAt_even r
            rcases hr_lt with hlt | rfl
            · exact Or.inl ⟨r, hr1, hlt, hpc_ret⟩
            · exact Or.inr ⟨⟨3025, by omega, by omega, hpc_ret⟩, ⟨3025, hr1, le_rfl, by simp [execInstrBr, hx1]⟩⟩
          all_goals cases hok
        all_goals cases hok
      case JAL rd off =>
        cases rd
        case x0 =>
          obtain ⟨j', h1, h2, hpc'⟩ := pcAt_of_isPCAtRange hok
          exact Or.inr ⟨⟨j', h1, h2, by simp only [execInstrBr, pc_setPC, hpc]; exact hpc'⟩,
            ⟨r, hr1, hr2, by simp only [execInstrBr, getReg_setPC, setReg_x0]; exact hx1⟩⟩
        all_goals cases hok
      case BEQ r1 r2 off =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨j', h1, h2, hpc'⟩ := pcAt_of_isPCAtRange hok.2
        simp only [execInstrBr]; split
        · exact Or.inr ⟨⟨j', h1, h2, by rw [pc_setPC, hpc]; exact hpc'⟩, ⟨r, hr1, hr2, by rw [getReg_setPC]; exact hx1⟩⟩
        · exact Or.inr ⟨⟨j + 1, hok.1.1, hok.1.2, by rw [pc_setPC, hpc, pcAt_succ]⟩, ⟨r, hr1, hr2, by rw [getReg_setPC]; exact hx1⟩⟩
      case BNE r1 r2 off =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨j', h1, h2, hpc'⟩ := pcAt_of_isPCAtRange hok.2
        simp only [execInstrBr]; split
        · exact Or.inr ⟨⟨j', h1, h2, by rw [pc_setPC, hpc]; exact hpc'⟩, ⟨r, hr1, hr2, by rw [getReg_setPC]; exact hx1⟩⟩
        · exact Or.inr ⟨⟨j + 1, hok.1.1, hok.1.2, by rw [pc_setPC, hpc, pcAt_succ]⟩, ⟨r, hr1, hr2, by rw [getReg_setPC]; exact hx1⟩⟩
      case BLT r1 r2 off =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨j', h1, h2, hpc'⟩ := pcAt_of_isPCAtRange hok.2
        simp only [execInstrBr]; split
        · exact Or.inr ⟨⟨j', h1, h2, by rw [pc_setPC, hpc]; exact hpc'⟩, ⟨r, hr1, hr2, by rw [getReg_setPC]; exact hx1⟩⟩
        · exact Or.inr ⟨⟨j + 1, hok.1.1, hok.1.2, by rw [pc_setPC, hpc, pcAt_succ]⟩, ⟨r, hr1, hr2, by rw [getReg_setPC]; exact hx1⟩⟩
      case BGE r1 r2 off =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨j', h1, h2, hpc'⟩ := pcAt_of_isPCAtRange hok.2
        simp only [execInstrBr]; split
        · exact Or.inr ⟨⟨j', h1, h2, by rw [pc_setPC, hpc]; exact hpc'⟩, ⟨r, hr1, hr2, by rw [getReg_setPC]; exact hx1⟩⟩
        · exact Or.inr ⟨⟨j + 1, hok.1.1, hok.1.2, by rw [pc_setPC, hpc, pcAt_succ]⟩, ⟨r, hr1, hr2, by rw [getReg_setPC]; exact hx1⟩⟩
      case BLTU r1 r2 off =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨j', h1, h2, hpc'⟩ := pcAt_of_isPCAtRange hok.2
        simp only [execInstrBr]; split
        · exact Or.inr ⟨⟨j', h1, h2, by rw [pc_setPC, hpc]; exact hpc'⟩, ⟨r, hr1, hr2, by rw [getReg_setPC]; exact hx1⟩⟩
        · exact Or.inr ⟨⟨j + 1, hok.1.1, hok.1.2, by rw [pc_setPC, hpc, pcAt_succ]⟩, ⟨r, hr1, hr2, by rw [getReg_setPC]; exact hx1⟩⟩
      case BGEU r1 r2 off =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨j', h1, h2, hpc'⟩ := pcAt_of_isPCAtRange hok.2
        simp only [execInstrBr]; split
        · exact Or.inr ⟨⟨j', h1, h2, by rw [pc_setPC, hpc]; exact hpc'⟩, ⟨r, hr1, hr2, by rw [getReg_setPC]; exact hx1⟩⟩
        · exact Or.inr ⟨⟨j + 1, hok.1.1, hok.1.2, by rw [pc_setPC, hpc, pcAt_succ]⟩, ⟨r, hr1, hr2, by rw [getReg_setPC]; exact hx1⟩⟩
      all_goals
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        exact Or.inr ⟨⟨j + 1, hok.1.1, hok.1.2,
          by rw [execInstrBr_pc_adv s _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hpc, pcAt_succ]⟩,
          ⟨r, hr1, hr2, (execInstrBr_getReg_x1_of_noWrite s _ hok.2).trans hx1⟩⟩
    | word op rd rs1 rs2 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      unfold ordinaryStep at hord; injection hord with hnext; subst hnext
      exact Or.inr ⟨⟨j + 1, hok.1.1, hok.1.2, by simp only [pc_setPC, hpc, pcAt_succ]⟩,
        ⟨r, hr1, hr2, by simp only [getReg_setPC]; exact (getReg_setReg_ne s rd .x1 (by simpa using hok.2) _).trans hx1⟩⟩
    | sraiw rd rs sh =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      unfold ordinaryStep at hord; injection hord with hnext; subst hnext
      exact Or.inr ⟨⟨j + 1, hok.1.1, hok.1.2, by simp only [pc_setPC, hpc, pcAt_succ]⟩,
        ⟨r, hr1, hr2, by simp only [getReg_setPC]; exact (getReg_setReg_ne s rd .x1 (by simpa using hok.2) _).trans hx1⟩⟩

theorem closedAbove_cps {lo : Nat} (hmain : checkRange lo 3025 (mainBodyOk lo) = true)
    {base : MemoryRegions} {s t : State} {steps cycles : Nat}
    (hclosed : ClosedAbove lo s) (hcps : Cps CellImage64.image (some base) s t steps cycles) :
    ClosedAbove lo t := by
  induction steps generalizing s cycles with
  | zero =>
    have h0 := hcps 0; simp only [execute, Execution.charge] at h0; cases h0; exact hclosed
  | succ k ih =>
    obtain ⟨instr, next, cycles', hfetch, hne, _, hord, _, hrest⟩ := cps_peel_step hcps
    exact ih (closedAbove_step hmain hclosed hfetch hne hord) hrest

private theorem pcAt_ne_of_lt {i j : Nat} (hi : i < 3562) (hj : j < 3562) (hne : i ≠ j) :
    pcAt i ≠ pcAt j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  unfold pcAt at h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

private theorem closedAbove_pc_ne {lo idx : Nat} {s : State}
    (hclosed : ClosedAbove lo s) (hidx : idx < lo) (hlo : lo ≤ 3025) : s.pc ≠ pcAt idx := by
  rcases hclosed with ⟨j, hj1, hj2, hpc⟩ | ⟨⟨j, hj1, hj2, hpc⟩, _⟩
  · rw [hpc]; exact pcAt_ne_of_lt (by omega) (by omega) (by omega)
  · rw [hpc]; exact pcAt_ne_of_lt hj2 (by omega) (by omega)

/-- Split `Cps` at intermediate step `k' < steps` using determinism of `execute`! -/
private theorem cps_split_tail {img : Image} {regs : Option MemoryRegions}
    {s u t : State} {k' steps c' cycles : Nat}
    (hsu : Cps img regs s u k' c') (hst : Cps img regs s t steps cycles) (hk : k' ≤ steps) :
    ∃ c2, Cps img regs u t (steps - k') c2 := by
  refine ⟨cycles - c', fun fuel => ?_⟩
  have h1 := hst fuel
  have h2 := hsu ((steps - k') + fuel)
  rw [show k' + (steps - k' + fuel) = steps + fuel by omega] at h2
  rw [h2] at h1
  -- `((execute img (steps - k' + fuel) u regs).charge c') = (execute img fuel t regs).charge cycles`
  have hge : c' ≤ cycles := by
    have h0 := hst 0; have hu0 := hsu (steps - k')
    rw [show k' + (steps - k') = steps by omega] at hu0
    rw [Nat.add_zero] at h0; rw [hu0] at h0
    have hc := congrArg Execution.cycles h0
    simp only [Execution.charge, execute] at hc; omega
  cases hL : execute img (steps - k' + fuel) u regs with
  | mk ex1 st1 cy1 =>
    cases hR : execute img fuel t regs with
    | mk ex2 st2 cy2 =>
      rw [hL, hR] at h1
      simp only [Execution.charge, Execution.mk.injEq] at h1 ⊢
      obtain ⟨rfl, rfl, hcy⟩ := h1
      exact ⟨rfl, rfl, by omega⟩

/-- Transport `Startup+Input` (`0 → 337`) from ANY sub-region `baseRegs` directly to `w6Image cfg`
with ZERO step/cycle overhead and 100% preservation of all memory outside `baseRegs`! -/
theorem w6_transport_startup_any {cfg : W6Config} {baseRegs extRegs : MemoryRegions}
    (hsub : RegionsSub baseRegs extRegs)
    {s t : State} {steps cycles : Nat}
    (hcps : Cps CellImage64.image (some baseRegs) s t steps cycles)
    (htpc : t.pc = pcAt 337) :
    Cps (w6Image cfg) (some extRegs) s t steps cycles ∧
    (∀ target, OutsideRegions baseRegs target → t.getMem target = s.getMem target) := by
  apply transport_unhooked_segment (w6Image_patched cfg) hsub hcps
  intro k' u c' hsu hlt
  obtain ⟨c2, hut⟩ := cps_split_tail hsu hcps (Nat.le_of_lt hlt)
  have hnot : ∀ idx, 338 ≤ idx → idx < 3025 → u.pc ≠ pcAt idx := by
    intro idx h1 h2 heq
    have hc := closedAbove_cps cell_main_338_ok (Or.inl ⟨idx, h1, h2, heq⟩) hut
    exact closedAbove_pc_ne hc (by omega) (by omega) htpc
  exact ⟨hnot 988 (by omega) (by omega), hnot 2077 (by omega) (by omega),
    hnot 2081 (by omega) (by omega), hnot 2978 (by omega) (by omega), hnot 2989 (by omega) (by omega)⟩

/-- Transport `Startup+Input` (`0 → 337`) directly to `w6Image cfg` with ZERO step/cycle overhead
and 100% preservation of all W6 extra scratch memory! -/
theorem w6_transport_startup_input {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {s t : State} {steps cycles : Nat}
    (hcps : Cps CellImage64.image (some (w6TightRegs cfg p k a b)) s t steps cycles)
    (htpc : t.pc = pcAt 337) :
    Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t steps cycles ∧
    (∀ target, OutsideRegions (w6TightRegs cfg p k a b) target → t.getMem target = s.getMem target) :=
  w6_transport_startup_any (hs.tightRegions_sub hkp hp) hcps htpc

/-- Transport `Initializer64` (`337 → 988`) directly to `w6Image cfg` with ZERO step/cycle overhead
and 100% preservation of all W6 extra scratch memory! -/
theorem w6_transport_init {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {s t : State} {steps cycles : Nat}
    (hcps : Cps CellImage64.image (some (w6TightRegs cfg p k a b)) s t steps cycles)
    (htpc : t.pc = pcAt 988) :
    Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t steps cycles ∧
    (∀ target, OutsideRegions (w6TightRegs cfg p k a b) target → t.getMem target = s.getMem target) := by
  apply transport_unhooked_segment (w6Image_patched cfg) (hs.tightRegions_sub hkp hp) hcps
  intro k' u c' hsu hlt
  obtain ⟨c2, hut⟩ := cps_split_tail hsu hcps (Nat.le_of_lt hlt)
  have hnot_ge : ∀ idx, 989 ≤ idx → idx < 3025 → u.pc ≠ pcAt idx := by
    intro idx h1 h2 heq
    have hc := closedAbove_cps cell_main_989_ok (Or.inl ⟨idx, h1, h2, heq⟩) hut
    exact closedAbove_pc_ne hc (by omega) (by omega) htpc
  have hnot988 : u.pc ≠ pcAt 988 := by
    intro heq
    cases hdiff : steps - k' with
    | zero => omega
    | succ m =>
      rw [hdiff] at hut
      obtain ⟨instr, next, _, hfetch, _, _, hord, _, hrest⟩ := cps_peel_step hut
      have hf988 : fetch CellImage64.image u = some (.base (.ADDI .x21 .x0 1)) := by
        rw [fetch_cell_at (by decide) heq]; rfl
      rw [hf988] at hfetch; injection hfetch with hi; subst hi
      have hnext := ordinaryStep_base_eq hord; subst hnext
      have hpc989 : (execInstrBr u (.ADDI .x21 .x0 1)).pc = pcAt 989 := by
        simp only [execInstrBr, pc_setPC, heq, pcAt_succ]
      have hc := closedAbove_cps cell_main_989_ok (Or.inl ⟨989, by omega, by omega, hpc989⟩) hrest
      exact closedAbove_pc_ne hc (by omega) (by omega) htpc
  exact ⟨hnot988, hnot_ge 2077 (by omega) (by omega), hnot_ge 2081 (by omega) (by omega),
    hnot_ge 2978 (by omega) (by omega), hnot_ge 2989 (by omega) (by omega)⟩

/-- Transport full `HexLLL` (`988 → 2989`) when `CTRL_MODE = 0` directly to `w6Image cfg`
(at most `12×` steps/cycles) with 100% preservation of all W6 extra scratch memory! -/
theorem w6_transport_hexlll {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {s t : State} {steps cycles : Nat}
    (hspc : s.pc = pcAt 988) (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hmode : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_MODE) = 0#64)
    (hcps : Cps CellImage64.image (some (w6TightRegs cfg p k a b)) s t steps cycles)
    (htpc : t.pc = pcAt 2989) :
    ∃ steps' cycles',
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t steps' cycles' ∧
      steps' ≤ 12 * steps ∧ cycles' ≤ 12 * cycles ∧
      (∀ target, OutsideRegions (w6TightRegs cfg p k a b) target → t.getMem target = s.getMem target) := by
  have hmode_out : OutsideRegions (w6TightRegs cfg p k a b) (w6CtrlAddr (w6Heap cfg p k a b) CTRL_MODE) := by
    have hf := hs.layout_facts hkp hp
    exact w6Addr_outside_tightRegs (off := CTRL_MODE * 8) (by decide) (by decide) hf.2.2.2.1
  have hno0 : ∀ k' (u : State) (c' : Nat),
      Cps CellImage64.image (some (w6TightRegs cfg p k a b)) s u k' c' → k' < steps → u.pc ≠ pcAt 0 := by
    intro k' u c' hsu _
    have hc := closedAbove_cps cell_main_988_ok (Or.inl ⟨988, by omega, by omega, hspc⟩) hsu
    exact closedAbove_pc_ne hc (by omega) (by omega)
  have hnot_trap : ¬ OutputTrap t := by
    intro htrap
    rcases htrap with ⟨j, hj1, hj2, hpc⟩ | ⟨j, hj1, hj2, hpc⟩
    · exact pcAt_ne_of_lt (by omega) (by omega) (by omega) (htpc.symm.trans hpc)
    · exact pcAt_ne_of_lt (by omega) (by omega) (by omega) (htpc.symm.trans hpc.1)
  exact transport_hooked_core (w6Image_patched cfg) (hs.tightRegions_sub hkp hp)
    (w6_interior_hooks_pass_through hs hkp hp) hmode_out hx29 hmode hno0 hcps hnot_trap

/-- Transport `Output` (`2990 → HALT` with `x21 = 0`) directly to `w6Image cfg`! -/
theorem w6_transport_output {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {s last : State} {steps cycles : Nat}
    (hpc : s.pc = pcAt 2990) (hx21 : s.getReg .x21 = 0)
    (hrun : ∀ extra, execute CellImage64.image (steps + extra) (s.setPC (pcAt 2989)) (some (w6TightRegs cfg p k a b)) =
      { exit := .success, state := last, cycles := cycles }) :
    1 ≤ steps ∧ 1 ≤ cycles ∧
    ∀ extra, execute (w6Image cfg) ((steps - 1) + extra) s (some (w6ExtRegs cfg p k S a b)) =
      { exit := .success, state := last, cycles := cycles - 1 } :=
  transport_w6_output (w6Image_patched cfg) (hs.tightRegions_sub hkp hp) hpc hx21 hrun

#print axioms w6_phase_safe_realized
#print axioms w6_swap_safe_34
#print axioms w6_initializer_safe_of_boundary
#print axioms w6_transport_startup_input
#print axioms w6_transport_init
#print axioms w6_transport_hexlll
#print axioms w6_transport_output

end HermiteSVP.W6.CellSafety
