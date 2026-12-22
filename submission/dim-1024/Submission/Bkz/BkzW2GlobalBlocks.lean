import Submission.Bkz.BkzEnumWeights
import Submission.BkzMath.BkzW2Global
import Submission.TargetBounds

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz.W2GlobalBlocks

open scoped BigOperators
open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll ControlLoop64 StraightExecution CellLayout64 CellHeap64 CellControl64
open HermiteSVP.Bkz HermiteSVP.Bkz.Transport HermiteSVP.Bkz.Encode HermiteSVP.Bkz.Layout
open HermiteSVP.Bkz.Program HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState
open HermiteSVP.Bkz.EnumWeights HermiteSVP.Bkz.W2Global

/-! ## Section 1: Pure-`Nat` LLL Drop, Dual-Boundary Reset Fuel & `Real.exp` Upper Bound -/

private theorem sizeReduce_gramDet {n m : Nat} (s : Hex.Internal.LLLState n m)
    (hvalid : s.Valid) (k r : Nat) (hr : r ≤ n) :
    Hex.GramSchmidt.Int.gramDet (s.sizeReduce k).b r hr =
      Hex.GramSchmidt.Int.gramDet s.b r hr := by
  have hvalid' : (s.sizeReduce k).Valid := Hex.Internal.LLLState.sizeReduce_valid s k hvalid
  have hr' : r < n + 1 := Nat.lt_succ_of_le hr
  have hd : (s.sizeReduce k).d.get ⟨r, hr'⟩ = s.d.get ⟨r, hr'⟩ :=
    congrArg (fun d : _root_.Vector Nat (n + 1) => d.get ⟨r, hr'⟩)
      (Hex.Internal.LLLState.sizeReduce_d s k)
  rw [← hvalid'.d_eq r hr', hd, hvalid.d_eq r hr']

private theorem swapStep_b_eq_adjacentSwap {n m : Nat} (s : Hex.Internal.LLLState n m)
    (k : Nat) (hk : k < n) (hk0 : 0 < k) :
    (s.swapStep k).b = Hex.GramSchmidt.Int.adjacentSwap s.b ⟨k, hk⟩ hk0 := by
  unfold Hex.Internal.LLLState.swapStep
  rw [dite_eq_left hk, dite_eq_left hk0]

private theorem swapStep_gramDet_of_ne {n m : Nat} (s : Hex.Internal.LLLState n m)
    (k : Nat) (hk : k < n) (hk0 : 0 < k) (r : Nat) (hr : r ≤ n) (hrk : r ≠ k) :
    Hex.GramSchmidt.Int.gramDet (s.swapStep k).b r hr =
      Hex.GramSchmidt.Int.gramDet s.b r hr := by
  rw [swapStep_b_eq_adjacentSwap s k hk hk0]
  exact Hex.GramSchmidt.Int.gramDet_adjacentSwap_of_ne s.b ⟨k, hk⟩ hk0 r hr hrk

private theorem swapStep_gramDet_drop_99 {n m : Nat}
    (s : Hex.Internal.LLLState n m) (k : Nat) (hk : k < n) (hk0 : 0 < k)
    (hvalid : s.Valid) (hind : s.b.independent)
    (hfail : ¬ (Int.ofNat ((99 : Rat) / 100).den *
        (Int.ofNat (s.d.get ⟨k + 1, Nat.succ_lt_succ hk⟩) *
          Int.ofNat (s.d.get ⟨k - 1, Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk) (Nat.lt_succ_self n)⟩) +
          ((s.ν.getRow ⟨k, hk⟩).get ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk⟩) ^ 2) ≥
        ((99 : Rat) / 100).num * (Int.ofNat (s.d.get ⟨k, Nat.lt_succ_of_lt hk⟩) ^ 2))) :
    100 * Hex.GramSchmidt.Int.gramDet (s.swapStep k).b k (Nat.le_of_lt hk) <
      99 * Hex.GramSchmidt.Int.gramDet s.b k (Nat.le_of_lt hk) := by
  have hkm1lt : k - 1 < n := Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk
  let kFin : Fin n := ⟨k, hk⟩
  let km1 : Fin n := ⟨k - 1, hkm1lt⟩
  have hkm1_succ : km1.val + 1 = kFin.val := Nat.sub_add_cancel hk0
  have hprev : Hex.GramSchmidt.prevRow kFin hk0 = km1 := Fin.ext rfl
  have hdk_eq : s.d.get ⟨k, Nat.lt_succ_of_lt hk⟩ =
      Hex.GramSchmidt.Int.gramDet s.b k (Nat.le_of_lt hk) := hvalid.d_eq k (Nat.lt_succ_of_lt hk)
  have hdkPrev_eq : s.d.get ⟨k - 1, Nat.lt_trans hkm1lt (Nat.lt_succ_self n)⟩ =
      Hex.GramSchmidt.Int.gramDet s.b km1.val (Nat.le_of_lt hkm1lt) :=
    hvalid.d_eq (k - 1) (Nat.lt_trans hkm1lt (Nat.lt_succ_self n))
  have hdkNext_eq : s.d.get ⟨k + 1, Nat.succ_lt_succ hk⟩ =
      Hex.GramSchmidt.Int.gramDet s.b (k + 1) (Nat.succ_le_of_lt hk) :=
    hvalid.d_eq (k + 1) (Nat.succ_lt_succ hk)
  have hB_eq : (s.ν.getRow kFin).get km1 =
      Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs s.b) kFin km1 :=
    hvalid.ν_eq k (k - 1) hk hkm1lt (by omega)
  have hfail_lt := Int.lt_of_not_ge hfail
  have hden99 : ((99 : Rat) / 100).den = 100 := by norm_num
  have hnum99 : ((99 : Rat) / 100).num = 99 := by norm_num
  rw [hden99, hnum99, hdkNext_eq, hdkPrev_eq, hdk_eq, hB_eq] at hfail_lt
  have hprod := Hex.GramSchmidt.Int.gramDet_rowSwap_adjacent_pivot_product s.b km1 kFin hkm1_succ
  have hswap_eq :
      Hex.GramSchmidt.Int.gramDet (s.swapStep k).b k (Nat.le_of_lt hk) =
        Hex.GramSchmidt.Int.gramDet (Hex.Matrix.rowSwap s.b km1 kFin) k (Nat.le_of_lt hk) := by
    rw [swapStep_b_eq_adjacentSwap s k hk hk0]
    unfold Hex.GramSchmidt.Int.adjacentSwap; rw [hprev]
  have hmul_lt :
      (100 : Int) * ((Hex.GramSchmidt.Int.gramDet (s.swapStep k).b k (Nat.le_of_lt hk) : Nat) : Int) *
          ((Hex.GramSchmidt.Int.gramDet s.b k (Nat.le_of_lt hk) : Nat) : Int) <
        (99 : Int) * ((Hex.GramSchmidt.Int.gramDet s.b k (Nat.le_of_lt hk) : Nat) : Int) *
          ((Hex.GramSchmidt.Int.gramDet s.b k (Nat.le_of_lt hk) : Nat) : Int) := by
    rw [hswap_eq, mul_assoc]
    have hprod' :
        ((Hex.GramSchmidt.Int.gramDet (Hex.Matrix.rowSwap s.b km1 kFin) k (Nat.le_of_lt hk) : Nat) : Int) *
          ((Hex.GramSchmidt.Int.gramDet s.b k (Nat.le_of_lt hk) : Nat) : Int) =
        ((Hex.GramSchmidt.Int.gramDet s.b (k + 1) (Nat.succ_le_of_lt hk) : Nat) : Int) *
            ((Hex.GramSchmidt.Int.gramDet s.b km1.val (Nat.le_of_lt hkm1lt) : Nat) : Int) +
          (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs s.b) kFin km1) ^ 2 := hprod
    rw [hprod']
    have hfail' : (100 : Int) * (((Hex.GramSchmidt.Int.gramDet s.b (k + 1) (Nat.succ_le_of_lt hk) : Nat) : Int) *
        ((Hex.GramSchmidt.Int.gramDet s.b km1.val (Nat.le_of_lt hkm1lt) : Nat) : Int) +
        (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs s.b) kFin km1) ^ 2) <
        (99 : Int) * ((Hex.GramSchmidt.Int.gramDet s.b k (Nat.le_of_lt hk) : Nat) : Int) ^ 2 := by
      simpa [Int.ofNat_eq_natCast] using hfail_lt
    linarith [sq ((Hex.GramSchmidt.Int.gramDet s.b k (Nat.le_of_lt hk) : Nat) : Int)]
  have hdk_pos : (0 : Int) < ((Hex.GramSchmidt.Int.gramDet s.b k (Nat.le_of_lt hk) : Nat) : Int) := by
    exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos s.b hind k (Nat.le_of_lt hk) hk0
  have hlt_int := Int.lt_of_mul_lt_mul_right hmul_lt (le_of_lt hdk_pos)
  exact_mod_cast hlt_int

private theorem lllLoop_gramDet_eq_or_drop_99 {n m : Nat}
    (fuel : Nat) (s : Hex.Internal.LLLState n m) (k : Nat)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hvalid : s.Valid) (hind : s.b.independent)
    (r : Nat) (hr : r ≤ n) :
    Hex.GramSchmidt.Int.gramDet (Hex.Internal.lllLoop s k (99 / 100) (by norm_num) (by norm_num) hk hkn fuel) r hr =
      Hex.GramSchmidt.Int.gramDet s.b r hr ∨
    100 * Hex.GramSchmidt.Int.gramDet (Hex.Internal.lllLoop s k (99 / 100) (by norm_num) (by norm_num) hk hkn fuel) r hr <
      99 * Hex.GramSchmidt.Int.gramDet s.b r hr := by
  induction fuel generalizing s k hk hkn with
  | zero => exact Or.inl rfl
  | succ f ih =>
    simp only [Hex.Internal.lllLoop]
    by_cases hdone : k = n
    · rw [dite_eq_left hdone]; exact Or.inl rfl
    · rw [dite_eq_right hdone]
      have hlt : k < n := Nat.lt_of_le_of_ne hkn hdone
      have hk0 : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hk
      have hsR_valid : (s.sizeReduce k).Valid := Hex.Internal.LLLState.sizeReduce_valid s k hvalid
      have hsR_ind : (s.sizeReduce k).b.independent :=
        Hex.Internal.LLLState.sizeReduce_independent s k hind hvalid hsR_valid
      split_ifs with hcond
      · rcases ih (s.sizeReduce k) (k + 1) (Nat.succ_pos k) (Nat.succ_le_of_lt hlt) hsR_valid hsR_ind with heq | hdrop
        · exact Or.inl (heq.trans (sizeReduce_gramDet s hvalid k r hr))
        · rw [sizeReduce_gramDet s hvalid k r hr] at hdrop; exact Or.inr hdrop
      · have hsS_valid : ((s.sizeReduce k).swapStep k).Valid :=
          Hex.Internal.LLLState.swapStep_valid (s.sizeReduce k) k hsR_ind hsR_valid
        have hsS_ind : ((s.sizeReduce k).swapStep k).b.independent :=
          Hex.Internal.LLLState.swapStep_independent (s.sizeReduce k) k hsR_ind hsR_valid hk0 hlt
        have hk'n : max (k - 1) 1 ≤ n :=
          Nat.max_le.2 ⟨Nat.le_trans (Nat.sub_le k 1) hkn, Nat.le_trans hk hkn⟩
        by_cases hrk : r = k
        · subst hrk
          have hdrop1 := swapStep_gramDet_drop_99 (s.sizeReduce r) r hlt hk0 hsR_valid hsR_ind hcond
          have hle := (lllLoop_gramDet_le_and_fullDet (99 / 100) (by norm_num) (by norm_num) f
            ((s.sizeReduce r).swapStep r) (max (r - 1) 1) (Nat.le_max_right _ _) hk'n hsS_valid hsS_ind).1 r hr
          rw [sizeReduce_gramDet s hvalid r r hr] at hdrop1
          exact Or.inr (lt_of_le_of_lt (Nat.mul_le_mul_left 100 hle) hdrop1)
        · rcases ih ((s.sizeReduce k).swapStep k) (max (k - 1) 1) (Nat.le_max_right _ _) hk'n hsS_valid hsS_ind with heq | hdrop
          · exact Or.inl ((heq.trans (swapStep_gramDet_of_ne (s.sizeReduce k) k hlt hk0 r hr hrk)).trans
              (sizeReduce_gramDet s hvalid k r hr))
          · rw [swapStep_gramDet_of_ne (s.sizeReduce k) k hlt hk0 r hr hrk,
                sizeReduce_gramDet s hvalid k r hr] at hdrop
            exact Or.inr hdrop

theorem lllNative_gramDet_eq_or_drop_99 {n m : Nat} (b : Hex.Matrix Int n m)
    (hn : 1 ≤ n) (hind : b.independent) (r : Nat) (hr : r ≤ n) :
    Hex.GramSchmidt.Int.gramDet (Hex.lllNative b (99 / 100) (by norm_num) (by norm_num) hn) r hr =
      Hex.GramSchmidt.Int.gramDet b r hr ∨
    100 * Hex.GramSchmidt.Int.gramDet (Hex.lllNative b (99 / 100) (by norm_num) (by norm_num) hn) r hr <
      99 * Hex.GramSchmidt.Int.gramDet b r hr :=
  lllLoop_gramDet_eq_or_drop_99
    (Hex.Internal.lllFuel (Hex.Internal.LLLState.ofBasis b))
    (Hex.Internal.LLLState.ofBasis b) 1 le_rfl hn
    (HexLLLTheory.LLLState.ofBasis_valid b) hind r hr

/-- Exact pure-`Nat` dual-boundary drop reset fuel: `69 * (2196 * maxDim + 1)`.
Tracks the product `D[outerPos] * D[activeM] ≤ 2 ^ (2196 * maxDim)`. -/
def resetFuelMax (maxDim : Nat) : Nat := 69 * (2196 * maxDim + 1)

private theorem pow99_69_mul_2_lt : 99 ^ 69 * 2 < 100 ^ 69 := by decide

theorem det_prod_init_reset_fuel {maxDim k pos m : Nat}
    (hkm : k ≤ maxDim) (hpos : pos ≤ k) (hmk : m ≤ k)
    (sState : Hex.Internal.LLLState k k) (hbound : TargetBounds.Boundary sState) :
    99 ^ resetFuelMax maxDim *
        (Hex.GramSchmidt.Int.gramDet sState.b pos hpos *
         Hex.GramSchmidt.Int.gramDet sState.b m hmk) <
      100 ^ resetFuelMax maxDim := by
  have hvalid := hbound.valid
  have hdp := (hbound.determinant ⟨pos, by omega⟩).2
  have hdm := (hbound.determinant ⟨m, by omega⟩).2
  have hdp_nat : Hex.GramSchmidt.Int.gramDet sState.b pos hpos ≤ 2 ^ (1098 * maxDim) := by
    have h1 : ((Hex.GramSchmidt.Int.gramDet sState.b pos hpos : Nat) : Int) ≤ (2 : Int) ^ (1098 * pos) := by
      simpa [LLLBounds.D, hvalid.d_eq pos (by omega)] using hdp
    have h2 : ((Hex.GramSchmidt.Int.gramDet sState.b pos hpos : Nat) : Int) ≤ (2 : Int) ^ (1098 * maxDim) :=
      h1.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    exact_mod_cast h2
  have hdm_nat : Hex.GramSchmidt.Int.gramDet sState.b m hmk ≤ 2 ^ (1098 * maxDim) := by
    have h1 : ((Hex.GramSchmidt.Int.gramDet sState.b m hmk : Nat) : Int) ≤ (2 : Int) ^ (1098 * m) := by
      simpa [LLLBounds.D, hvalid.d_eq m (by omega)] using hdm
    have h2 : ((Hex.GramSchmidt.Int.gramDet sState.b m hmk : Nat) : Int) ≤ (2 : Int) ^ (1098 * maxDim) :=
      h1.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    exact_mod_cast h2
  have hprod_lt : Hex.GramSchmidt.Int.gramDet sState.b pos hpos *
      Hex.GramSchmidt.Int.gramDet sState.b m hmk < 2 ^ (2196 * maxDim + 1) := by
    calc Hex.GramSchmidt.Int.gramDet sState.b pos hpos *
          Hex.GramSchmidt.Int.gramDet sState.b m hmk
        ≤ 2 ^ (1098 * maxDim) * 2 ^ (1098 * maxDim) := Nat.mul_le_mul hdp_nat hdm_nat
      _ = 2 ^ (2196 * maxDim) := by rw [← pow_add]; congr 1; omega
      _ < 2 ^ (2196 * maxDim + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  let E := 2196 * maxDim + 1
  have hpow : (99 ^ 69 * 2) ^ E < (100 ^ 69) ^ E :=
    Nat.pow_lt_pow_left pow99_69_mul_2_lt (by omega)
  have h1 : 99 ^ resetFuelMax maxDim * 2 ^ E = (99 ^ 69 * 2) ^ E := by
    rw [mul_pow, ← pow_mul]; rfl
  have h2 : (100 ^ 69) ^ E = 100 ^ resetFuelMax maxDim := by
    rw [← pow_mul]; rfl
  calc 99 ^ resetFuelMax maxDim *
        (Hex.GramSchmidt.Int.gramDet sState.b pos hpos *
         Hex.GramSchmidt.Int.gramDet sState.b m hmk)
      < 99 ^ resetFuelMax maxDim * 2 ^ E :=
        Nat.mul_lt_mul_of_pos_left hprod_lt (pow_pos (by decide) _)
    _ = (99 ^ 69 * 2) ^ E := h1
    _ < (100 ^ 69) ^ E := hpow
    _ = 100 ^ resetFuelMax maxDim := h2

theorem reset_fuel_step {f d0 d1 : Nat} (hcur : 99 ^ f * d0 < 100 ^ f)
    (hd0 : 0 < d0) (hdrop : 100 * d1 < 99 * d0) :
    ∃ f', f = f' + 1 ∧ 99 ^ f' * d1 < 100 ^ f' := by
  cases f with
  | zero => simp at hcur; omega
  | succ f' =>
    refine ⟨f', rfl, ?_⟩
    have hmul : 100 * (99 ^ f' * d1) < 100 * 100 ^ f' := by
      calc 100 * (99 ^ f' * d1)
          = 99 ^ f' * (100 * d1) := by ring
        _ < 99 ^ f' * (99 * d0) := Nat.mul_lt_mul_of_pos_left hdrop (pow_pos (by decide) _)
        _ = 99 ^ (f' + 1) * d0 := by rw [pow_succ]; ring
        _ < 100 ^ (f' + 1) := hcur
        _ = 100 * 100 ^ f' := by rw [pow_succ]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul

theorem reset_fuel_drop_prod {a0 a1 b0 b1 : Nat}
    (ha0 : 0 < a0) (hb0 : 0 < b0) (ha : a1 ≤ a0) (hb : b1 ≤ b0)
    (hdrop : 100 * a1 < 99 * a0 ∨ 100 * b1 < 99 * b0) :
    100 * (a1 * b1) < 99 * (a0 * b0) := by
  rcases hdrop with hda | hdb
  · calc 100 * (a1 * b1)
        = (100 * a1) * b1 := by ring
      _ ≤ (100 * a1) * b0 := Nat.mul_le_mul_left _ hb
      _ < (99 * a0) * b0 := Nat.mul_lt_mul_of_pos_right hda hb0
      _ = 99 * (a0 * b0) := by ring
  · calc 100 * (a1 * b1)
        = a1 * (100 * b1) := by ring
      _ ≤ a0 * (100 * b1) := Nat.mul_le_mul_right _ ha
      _ < a0 * (99 * b0) := Nat.mul_lt_mul_of_pos_left hdb ha0
      _ = 99 * (a0 * b0) := by ring

/-- Upper bound `exp x ≤ (1 / (1 - x / n))^n` for any `x < n` (`n > 0`). -/
theorem exp_le_inv_one_sub_pow (n : Nat) (hn : 0 < n) {x : ℝ} (hx : x < (n : ℝ)) :
    Real.exp x ≤ (1 / (1 - x / (n : ℝ))) ^ n := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpos : 0 < 1 - x / (n : ℝ) := by
    have : x / (n : ℝ) < 1 := (div_lt_one hnR).mpr hx
    linarith
  have h1 : 1 - x / (n : ℝ) ≤ Real.exp (-(x / (n : ℝ))) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(x / (n : ℝ)))
  have h2 : Real.exp (x / (n : ℝ)) ≤ 1 / (1 - x / (n : ℝ)) := by
    rw [le_div_iff₀ hpos]
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (x / (n : ℝ))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    exact hmul
  have h3 := pow_le_pow_left₀ (Real.exp_pos _).le h2 n
  rw [← Real.exp_nat_mul] at h3
  have hmul_eq : (n : ℝ) * (x / (n : ℝ)) = x := mul_div_cancel₀ x hnR.ne'
  rwa [hmul_eq] at h3

/-- Pure-`Nat` check verifying `Real.exp ((u1 : ℝ) / 33554432) ≤ (gNum : ℝ) / (gDen : ℝ)` via `n = 128`. -/
def expHalfFixedCheck (u1 gNum gDen : Nat) : Bool :=
  let scale : Nat := 33554432 * 128
  decide (u1 < scale ∧ gDen * scale ^ 128 ≤ gNum * (scale - u1) ^ 128)

theorem exp_half_le_of_check {u1 gNum gDen : Nat} (hgDen : 0 < gDen)
    (hchk : expHalfFixedCheck u1 gNum gDen = true) :
    Real.exp (((u1 : ℝ) / 16777216) / 2) ≤ (gNum : ℝ) / (gDen : ℝ) := by
  unfold expHalfFixedCheck at hchk
  obtain ⟨hlt, hle⟩ := of_decide_eq_true hchk
  have hdiv_eq : ((u1 : ℝ) / 16777216) / 2 = (u1 : ℝ) / 33554432 := by ring
  rw [hdiv_eq]
  have hx : (u1 : ℝ) / 33554432 < (128 : ℝ) := by
    have hltR : (u1 : ℝ) < (33554432 * 128 : ℝ) := by exact_mod_cast hlt
    linarith
  have hexp := exp_le_inv_one_sub_pow 128 (by decide) hx
  simp only [Nat.cast_ofNat] at hexp
  have hsub_pos : (0 : ℝ) < ((33554432 * 128 - u1 : Nat) : ℝ) := by
    exact_mod_cast (show 0 < 33554432 * 128 - u1 by omega)
  have hsub_eq : 1 - ((u1 : ℝ) / 33554432) / (128 : ℝ) =
      ((33554432 * 128 - u1 : Nat) : ℝ) / (33554432 * 128 : ℝ) := by
    rw [Nat.cast_sub (Nat.le_of_lt hlt)]; push_cast; ring
  have hinv : (1 / (1 - ((u1 : ℝ) / 33554432) / (128 : ℝ))) ^ 128 =
      ((33554432 * 128 : ℝ) ^ 128) / (((33554432 * 128 - u1 : Nat) : ℝ) ^ 128) := by
    rw [hsub_eq, one_div_div, div_pow]
  rw [hinv] at hexp
  have hgDenR : (0 : ℝ) < (gDen : ℝ) := Nat.cast_pos.mpr hgDen
  have hleR : (gDen : ℝ) * (33554432 * 128 : ℝ) ^ 128 ≤
      (gNum : ℝ) * ((33554432 * 128 - u1 : Nat) : ℝ) ^ 128 := by exact_mod_cast hle
  have hrat : ((33554432 * 128 : ℝ) ^ 128) / (((33554432 * 128 - u1 : Nat) : ℝ) ^ 128) ≤
      (gNum : ℝ) / (gDen : ℝ) := by
    rw [div_le_div_iff₀ (pow_pos hsub_pos 128) hgDenR]
    linarith
  exact hexp.trans hrat

/-! ## Section 2: 44-Bit Macro Wrappers, Trampolines & `blk22` -/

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

private theorem ex_loadWordAddrConst {whole : Image} {regions : Option MemoryRegions} {start heap : Nat}
    (hb : start + 8 < 2 ^ 40) (rd : Reg) (hrd0 : rd ≠ .x0) (hrd29 : rd ≠ .x29)
    (base idx : Nat) (hv : base + 8 * idx < 2 ^ 44)
    (hcode : CodeSlice whole start (loadWordAddrConst rd base idx))
    (s : State) (hpc : s.pc = pcAt start) (hbase : s.getReg .x29 = BitVec.ofNat 64 heap) :
    ∃ t, Cps whole regions s t 8 8 ∧ t.pc = pcAt (start + 8) ∧ t.mem = s.mem ∧
      t.getReg rd = BitVec.ofNat 64 (heap + (base + 8 * idx)) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) :=
  ⟨_, loadWordAddrConst_at hb rd hrd0 hrd29 base idx hv hcode s hpc hbase⟩

private theorem ex_loadCellPtrConst {whole : Image} {regions : Option MemoryRegions} {start heap : Nat}
    (hb : start + 8 < 2 ^ 40) (rd : Reg) (hrd0 : rd ≠ .x0) (hrd29 : rd ≠ .x29)
    (base stride idx : Nat) (hv : base + 16 + stride * idx < 2 ^ 44)
    (hcode : CodeSlice whole start (loadCellPtrConst rd base stride idx))
    (s : State) (hpc : s.pc = pcAt start) (hbase : s.getReg .x29 = BitVec.ofNat 64 heap) :
    ∃ t, Cps whole regions s t 8 8 ∧ t.pc = pcAt (start + 8) ∧ t.mem = s.mem ∧
      t.getReg rd = BitVec.ofNat 64 (heap + (base + stride * idx) + 16) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) :=
  ⟨_, loadCellPtrConst_at hb rd hrd0 hrd29 base stride idx hv hcode s hpc hbase⟩

private theorem ex_loadCellPtrReg {whole : Image} {regions : Option MemoryRegions} {start heap idx : Nat}
    (hb : start + 15 < 2 ^ 40) (rd idxReg : Reg)
    (hrd0 : rd ≠ .x0) (hrd29 : rd ≠ .x29) (hrd31 : rd ≠ .x31) (hidx31 : idxReg ≠ .x31) (hidxRd : idxReg ≠ rd)
    (base stride : Nat) (hbv : base + 16 < 2 ^ 44) (hsv : stride < 2 ^ 33)
    (hcode : CodeSlice whole start (loadCellPtrReg rd idxReg base stride))
    (s : State) (hpc : s.pc = pcAt start) (hbase : s.getReg .x29 = BitVec.ofNat 64 heap)
    (hidx : s.getReg idxReg = BitVec.ofNat 64 idx) :
    ∃ t, Cps whole regions s t 15 16 ∧ t.pc = pcAt (start + 15) ∧ t.mem = s.mem ∧
      t.getReg rd = BitVec.ofNat 64 (heap + (base + stride * idx) + 16) ∧
      (∀ r, r ≠ rd → r ≠ .x31 → t.getReg r = s.getReg r) :=
  ⟨_, loadCellPtrReg_at hb rd idxReg hrd0 hrd29 hrd31 hidx31 hidxRd base stride hbv hsv hcode s hpc hbase hidx⟩

private theorem ex_load_persist {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap j : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : idx < 2 ^ 40) (rd : Reg) (hrd0 : rd ≠ .x0) (hj : j < 8)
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
    (hb : idx < 2 ^ 40) (rs : Reg) (hj : j < 8)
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

private theorem ex_isNegativeX20_live {cfg : BkzConfig} {regions : Option MemoryRegions} {start heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : start + 7 < 2 ^ 40) (hcode : CodeSlice (bkzImage cfg) start isNegativeX20)
    (s : State) (hpc : s.pc = pcAt start)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (ac : AnyCell) (hp : ac.placed cfg) (hl : IsLive live ac)
    (hptr : s.getReg .x20 = ac.pointer cfg heap) :
    ∃ t, Cps (bkzImage cfg) regions s t 7 7 ∧ t.pc = pcAt (start + 7) ∧ t.mem = s.mem ∧
      t.getReg .x2 = (if cells ac < 0 then 1 else 0) ∧
      (∀ r, r ∉ [.x2, .x3, .x4] → t.getReg r = s.getReg r) :=
  ⟨_, isNegativeX20_live hb hcode s hpc realizes acc ac hp hl hptr⟩

private theorem ex_isPositiveX20_live {cfg : BkzConfig} {regions : Option MemoryRegions} {start heap : Nat}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : start + 8 < 2 ^ 40) (hcode : CodeSlice (bkzImage cfg) start isPositiveX20)
    (s : State) (hpc : s.pc = pcAt start)
    (realizes : RealizesLive cfg s heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap)
    (ac : AnyCell) (hp : ac.placed cfg) (hl : IsLive live ac)
    (hptr : s.getReg .x20 = ac.pointer cfg heap) :
    ∃ t, Cps (bkzImage cfg) regions s t 8 8 ∧ t.pc = pcAt (start + 8) ∧ t.mem = s.mem ∧
      t.getReg .x2 = (if 0 < cells ac then 1 else 0) ∧
      (∀ r, r ∉ [.x2, .x3, .x4] → t.getReg r = s.getReg r) :=
  ⟨_, isPositiveX20_live hb hcode s hpc realizes acc ac hp hl hptr⟩

private theorem pc_add_signExtend13_8 (cur : Nat) :
    pcAt cur + signExtend13 8 = pcAt (cur + 2) := by
  have h8 : signExtend13 8 = BitVec.ofNat 64 8 := by decide
  rw [h8, pcAt, pcAt, ← BitVec.ofNat_add, show 4096 + 4 * cur + 8 = 4096 + 4 * (cur + 2) by omega]

/-- Reusable 2-instruction unsigned min clamp: `[.BLTU rd lim 8, .ADDI rd lim 0]`. -/
private theorem ex_minClamp {whole : Image} {regions : Option MemoryRegions} {start a b : Nat}
    (hb : start + 2 < 2 ^ 40) (rd lim : Reg) (hrd0 : rd ≠ .x0)
    (ha : a < 2 ^ 60) (hbv : b < 2 ^ 60)
    (h0 : (whole.code[start]?).bind decodeInstruction = some (.base (.BLTU rd lim 8)))
    (h1 : (whole.code[start + 1]?).bind decodeInstruction = some (.base (.ADDI rd lim 0)))
    (s : State) (hpc : s.pc = pcAt start)
    (hrd : s.getReg rd = BitVec.ofNat 64 a) (hlim : s.getReg lim = BitVec.ofNat 64 b) :
    ∃ t bs, Cps whole regions s t bs bs ∧ bs ≤ 2 ∧ t.pc = pcAt (start + 2) ∧ t.mem = s.mem ∧
      t.getReg rd = BitVec.ofNat 64 (min a b) ∧ (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have hbltu := step_at (whole := whole) (regions := regions) (by omega) (.BLTU rd lim 8)
    h0 s hpc (by cases regions <;> rfl) rfl
  by_cases hlt : a < b
  · have hult : (s.getReg rd).ult (s.getReg lim) = true := by
      rw [BitVec.ult_iff_toNat_lt, hrd, hlim, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hlt
    have hs_eq : execInstrBr s (.BLTU rd lim 8) = s.setPC (s.pc + signExtend13 8) := by
      simp [execInstrBr, hult]
    refine ⟨execInstrBr s (.BLTU rd lim 8), 1, hbltu, by omega, ?_,
      by rw [hs_eq]; rfl, ?_, fun r _ => by rw [hs_eq]; rfl⟩
    · rw [hs_eq]; change s.pc + signExtend13 8 = pcAt (start + 2); rw [hpc]; exact pc_add_signExtend13_8 start
    · rw [hs_eq]; change s.getReg rd = _; rw [hrd, Nat.min_eq_left (Nat.le_of_lt hlt)]
  · have hult : (s.getReg rd).ult (s.getReg lim) = false := by
      cases h : (s.getReg rd).ult (s.getReg lim)
      · rfl
      · exfalso
        have := (BitVec.ult_iff_toNat_lt).mp h
        rw [hrd, hlim, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        omega
    have hs_eq : execInstrBr s (.BLTU rd lim 8) = s.setPC (s.pc + 4) := by
      simp [execInstrBr, hult]
    let s1 := execInstrBr s (.BLTU rd lim 8)
    have hpc1 : s1.pc = pcAt (start + 1) := by
      change (execInstrBr s (.BLTU rd lim 8)).pc = _; rw [hs_eq]
      change s.pc + 4 = pcAt (start + 1); rw [hpc]; exact pc_add start 1
    have h1_lim : s1.getReg lim = BitVec.ofNat 64 b := by
      change (execInstrBr s (.BLTU rd lim 8)).getReg lim = _; rw [hs_eq]; exact hlim
    obtain ⟨s2, hc1, hpc2, hm1, hr2_rd, hr2⟩ := ex_addi (whole := whole) (regions := regions)
      (idx := start + 1) (by omega) rd lim hrd0 0 h1 s1 hpc1
    refine ⟨s2, 2, hbltu.trans hc1, by omega, hpc2, hm1.trans (by change (execInstrBr s _).mem = _; rw [hs_eq]; rfl),
      ?_, fun r hr => (hr2 r hr).trans (by change (execInstrBr s _).getReg r = _; rw [hs_eq]; rfl)⟩
    rw [hr2_rd, h1_lim, show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero,
      Nat.min_eq_right (Nat.le_of_not_lt hlt)]

/-- Reusable 6-instruction enum-slot launcher: stores `SLOT_POS/STOP/S/FOUND` and jumps to `IDX_COMPUTE_WEIGHTS`. -/
private theorem ex_launchEnum6 {cfg : BkzConfig} {regions : Option MemoryRegions}
    {start heap pos stop : Nat} {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hb : start + 6 < 2 ^ 18) (hle : pos ≤ stop) (hstop_lt : stop < 2 ^ 60)
    (hcode : CodeSlice (bkzImage cfg) start
      [ .SD .x29 .x21 (immediate SLOT_POS),
        .SD .x29 .x22 (immediate SLOT_STOP),
        .SUB .x23 .x22 .x21,
        .SD .x29 .x23 (immediate SLOT_S),
        .SD .x29 .x0 (immediate SLOT_FOUND),
        .JAL .x0 (jalOff (start + 5) IDX_COMPUTE_WEIGHTS) ])
    (s0 : State) (hpc : s0.pc = pcAt start)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (h21 : s0.getReg .x21 = BitVec.ofNat 64 pos)
    (h22 : s0.getReg .x22 = BitVec.ofNat 64 stop)
    (hreal : RealizesLive cfg s0 heap live cells words)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ t, Cps (bkzImage cfg) regions s0 t 6 6 ∧
      t.pc = pcAt IDX_COMPUTE_WEIGHTS ∧
      RealizesLive cfg t heap live cells words ∧
      t.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos ∧
      t.getMem (slotAddress heap SLOT_STOP) = BitVec.ofNat 64 stop ∧
      t.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos) ∧
      t.getMem (slotAddress heap SLOT_FOUND) = BitVec.ofNat 64 0 ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  obtain ⟨s1, hc0, hpc1, hreal1, h1_pos, h1_sl, hr1⟩ := ex_store_slot (cfg := cfg) (regions := regions)
    (idx := start) (by omega) .x21 (by unfold SLOT_POS; omega) hcode.head s0 hpc h29 hreal acc
  obtain ⟨s2, hc1, hpc2, hreal2, h2_stop, h2_sl, hr2⟩ := ex_store_slot (cfg := cfg) (regions := regions)
    (idx := start + 1) (by omega) .x22 (by unfold SLOT_STOP; omega) hcode.tail.head s1 hpc1
    ((hr1 .x29).trans h29) hreal1 acc
  obtain ⟨s3, hc2, hpc3, hm2, hr3_23, hr3⟩ := ex_sub (whole := bkzImage cfg) (regions := regions)
    (idx := start + 2) (by omega) .x23 .x22 .x21 (by decide) hcode.tail.tail.head s2 hpc2
  have h3_23 : s3.getReg .x23 = BitVec.ofNat 64 (stop - pos) := by
    rw [hr3_23, (hr2 .x22).trans ((hr1 .x22).trans h22), (hr2 .x21).trans ((hr1 .x21).trans h21)]
    exact bv_sub_nat hle (by omega)
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29 (by decide)).trans ((hr2 .x29).trans ((hr1 .x29).trans h29))
  obtain ⟨s4, hc3, hpc4, hreal4, h4_s, h4_sl, hr4⟩ := ex_store_slot (cfg := cfg) (regions := regions)
    (idx := start + 3) (by omega) .x23 (by unfold SLOT_S; omega) hcode.tail.tail.tail.head s3 hpc3
    h3_29 (hreal2.of_mem_eq hm2) acc
  obtain ⟨s5, hc4, hpc5, hreal5, h5_f, h5_sl, hr5⟩ := ex_store_slot (cfg := cfg) (regions := regions)
    (idx := start + 4) (by omega) .x0 (by unfold SLOT_FOUND; omega) hcode.tail.tail.tail.tail.head s4 hpc4
    ((hr4 .x29).trans h3_29) hreal4 acc
  obtain ⟨s6, hc5, hpc6, hm5, hr6⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
    (cur := start + 5) (tgt := IDX_COMPUTE_WEIGHTS) (by omega) (by unfold IDX_COMPUTE_WEIGHTS; omega)
    hcode.tail.tail.tail.tail.tail.head s5 hpc5
  have hsl : SlotsBelowEq heap 48 s0 s6 :=
    (((((SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_POS; omega) h1_sl).trans
      (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_STOP; omega) h2_sl)).trans
      (SlotsBelowEq.of_mem_eq hm2)).trans
      (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_S; omega) h4_sl)).trans
      (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_FOUND; omega) h5_sl)).trans
      (SlotsBelowEq.of_mem_eq hm5)
  refine ⟨s6, ((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5,
    hpc6, hreal5.of_mem_eq hm5, ?_, ?_, ?_, ?_, hsl,
    (hr6 .x29).trans ((hr5 .x29).trans ((hr4 .x29).trans h3_29)),
    (hr6 .x30).trans ((hr5 .x30).trans ((hr4 .x30).trans ((hr3 .x30 (by decide)).trans ((hr2 .x30).trans (hr1 .x30)))))⟩
  · exact (congrFun hm5 _).trans ((h5_sl SLOT_POS (by unfold SLOT_POS; omega) (by unfold SLOT_POS SLOT_FOUND; omega)).trans
      ((h4_sl SLOT_POS (by unfold SLOT_POS; omega) (by unfold SLOT_POS SLOT_S; omega)).trans
      ((congrFun hm2 _).trans ((h2_sl SLOT_POS (by unfold SLOT_POS; omega) (by unfold SLOT_POS SLOT_STOP; omega)).trans
      (h1_pos.trans h21)))))
  · exact (congrFun hm5 _).trans ((h5_sl SLOT_STOP (by unfold SLOT_STOP; omega) (by unfold SLOT_STOP SLOT_FOUND; omega)).trans
      ((h4_sl SLOT_STOP (by unfold SLOT_STOP; omega) (by unfold SLOT_STOP SLOT_S; omega)).trans
      ((congrFun hm2 _).trans (h2_stop.trans ((hr1 .x22).trans h22)))))
  · exact (congrFun hm5 _).trans ((h5_sl SLOT_S (by unfold SLOT_S; omega) (by unfold SLOT_S SLOT_FOUND; omega)).trans
      (h4_s.trans h3_23))
  · exact (congrFun hm5 _).trans (h5_f.trans (getReg_x0 s4))

private theorem bv_toNat_small {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem blk00_tramp_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    (s : State) (hpc : s.pc = pcAt IDX_ENTRY) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧
      t.pc = pcAt IDX_W2_ENTRY ∧ t.mem = s.mem ∧ (∀ r, t.getReg r = s.getReg r) :=
  ex_jal_x0 (whole := bkzImage cfg) (regions := regions) (by unfold IDX_ENTRY; omega)
    (by unfold IDX_W2_ENTRY; omega) (bkzBlockSlices cfg).b00.head s hpc

theorem blk01_tramp_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    (s : State) (hpc : s.pc = pcAt IDX_POS_LOOP) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧
      t.pc = pcAt IDX_W2_OUTER_LOOP ∧ t.mem = s.mem ∧ (∀ r, t.getReg r = s.getReg r) :=
  ex_jal_x0 (whole := bkzImage cfg) (regions := regions) (by unfold IDX_POS_LOOP; omega)
    (by unfold IDX_W2_OUTER_LOOP; omega) (bkzBlockSlices cfg).b01.head s hpc

theorem blk19_tramp_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    (s : State) (hpc : s.pc = pcAt IDX_REENTER_LLL) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧
      t.pc = pcAt IDX_W2_AFTER_INSERT ∧ t.mem = s.mem ∧ (∀ r, t.getReg r = s.getReg r) :=
  ex_jal_x0 (whole := bkzImage cfg) (regions := regions) (by unfold IDX_REENTER_LLL; omega)
    (by unfold IDX_W2_AFTER_INSERT; omega) (bkzBlockSlices cfg).b19.head s hpc

theorem blk20_tramp_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    (s : State) (hpc : s.pc = pcAt IDX_NO_IMPROVE) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧
      t.pc = pcAt IDX_W2_AFTER_NOIMP ∧ t.mem = s.mem ∧ (∀ r, t.getReg r = s.getReg r) :=
  ex_jal_x0 (whole := bkzImage cfg) (regions := regions) (by unfold IDX_NO_IMPROVE; omega)
    (by unfold IDX_W2_AFTER_NOIMP; omega) (bkzBlockSlices cfg).b20.head s hpc

theorem blk22_exit_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    (s0 : State) (hpc : s0.pc = pcAt IDX_EXIT) :
    ∃ t, Cps (bkzImage cfg) regions s0 t 2 2 ∧
      t.pc = pcAt RESUME_OUTPUT_IDX ∧ t.mem = s0.mem ∧
      t.getReg .x21 = 0 ∧ t.getReg .x29 = s0.getReg .x29 ∧ t.getReg .x30 = s0.getReg .x30 := by
  have hslices := (bkzBlockSlices cfg).b22
  unfold blk22_exit at hslices
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
    (idx := 5381) (by omega) .x21 .x0 (by decide) 0 hslices.head s0 hpc
  have h1_21 : s1.getReg .x21 = 0 := by rw [hr1_21, getReg_x0]; decide
  obtain ⟨s2, hc1, hpc2, hm1, hr2⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
    (by unfold IDX_EXIT; omega) (by unfold RESUME_OUTPUT_IDX; omega) hslices.tail.head s1 hpc1
  exact ⟨s2, hc0.trans hc1, hpc2, hm1.trans hm0, (hr2 .x21).trans h1_21,
    (hr2 .x29).trans (hr1 .x29 (by decide)), (hr2 .x30).trans (hr1 .x30 (by decide))⟩

/-! ## Section 3: Wave-2B Global Control Blocks `blk24..blk35` -/

/-- Block 24 (`w2_entry`, `5398..5412`): dispatches `mode ∈ {0, 1, 2}` to `ENTRY_FIRST / OUTER_LOOP / INNER_RESUME`. -/
theorem blk24_w2Entry_at {cfg : BkzConfig} {regions : Option MemoryRegions} {heap mode : Nat}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = false) (hmode : mode ≤ 2)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (hp0 : words ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 mode)
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_ENTRY)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ t bs, Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 16 ∧
      t.pc = pcAt (if mode = 0 then IDX_W2_ENTRY_FIRST
                   else if mode = 1 then IDX_W2_OUTER_LOOP
                   else IDX_W2_INNER_RESUME) ∧
      t.mem = s0.mem ∧ t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  have hs := (bkzBlockSlices cfg).b24; unfold blk24_w2Entry at hs
  simp only [hw3, Bool.false_eq_true, ↓reduceIte] at hs
  have ⟨p0, hs⟩ := hs.seq_cons_eq (next := 5406) (by unfold IDX_W2_ENTRY; rw [len_loadWordAddrConst])
  have ⟨p1, hs⟩ := hs.seq_cons_eq (next := 5407) rfl
  have ⟨p2, hs⟩ := hs.seq_cons_eq (next := 5409) (by rw [len_gateNe])
  have ⟨p3, hs⟩ := hs.seq_cons_eq (next := 5410) rfl
  have ⟨p4, hs⟩ := hs.seq_cons_eq (next := 5412) (by rw [len_gateNe])
  have ⟨p5, _⟩ := hs.seq_cons_eq (next := 5413) rfl
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 8; decide
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions)
    (start := 5398) (by omega) .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0
    (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p0 s0 hpc h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_load_persist (cfg := cfg) (regions := regions)
    (idx := 5406) (j := 0) (by omega) .x21 (by decide) (by decide) p1.head s1 hpc1 (hreal0.of_mem_eq hm0) acc hr1_18
  obtain ⟨s3, g0, hc2, hg0, hpc3, hm2, hr3⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_W2_ENTRY_FIRST; omega) .x21 .x0 p2 s2 hpc2
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 mode := hr2_21.trans hp0
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29))
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (hr3 .x30).trans ((hr2 .x30 (by decide)).trans (hr1 .x30 (by decide)))
  have hm03 : s3.mem = s0.mem := hm2.trans (hm1.trans hm0)
  by_cases hm_eq0 : mode = 0
  · have heq : s2.getReg .x21 = s2.getReg .x0 := by rw [h2_21, hm_eq0, getReg_x0]
    simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte] at hg0 hpc3; subst hg0
    exact ⟨s3, _, (hc0.trans hc1).trans hc2, by omega, by rw [ite_eq_left hm_eq0]; exact hpc3, hm03, h3_29, h3_30⟩
  · have hne0 : s2.getReg .x21 ≠ s2.getReg .x0 := by
      intro h; have := congrArg BitVec.toNat h
      rw [h2_21, getReg_x0, bv_toNat_small (by omega)] at this; simp at this; omega
    rw [ite_eq_left hne0] at hg0 hpc3; subst hg0
    obtain ⟨s4, hc3, hpc4, hm3, hr4_22, hr4⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
      (idx := 5409) (by omega) .x22 .x0 (by decide) 1 p3.head s3 hpc3
    have h4_21 : s4.getReg .x21 = BitVec.ofNat 64 mode := (hr4 .x21 (by decide)).trans ((hr3 .x21).trans h2_21)
    have h4_22 : s4.getReg .x22 = BitVec.ofNat 64 1 := by rw [hr4_22, getReg_x0]; decide
    obtain ⟨s5, g1, hc4, hg1, hpc5, hm4, hr5⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
      (by omega) (by unfold IDX_W2_OUTER_LOOP; omega) .x21 .x22 p4 s4 hpc4
    have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29).trans ((hr4 .x29 (by decide)).trans h3_29)
    have h5_30 : s5.getReg .x30 = s0.getReg .x30 := (hr5 .x30).trans ((hr4 .x30 (by decide)).trans h3_30)
    have hm05 : s5.mem = s0.mem := hm4.trans (hm3.trans hm03)
    by_cases hm_eq1 : mode = 1
    · have heq1 : s4.getReg .x21 = s4.getReg .x22 := by rw [h4_21, h4_22, hm_eq1]
      simp only [heq1, ne_eq, not_true_eq_false, ↓reduceIte] at hg1 hpc5; subst hg1
      exact ⟨s5, _, (((hc0.trans hc1).trans hc2).trans hc3).trans hc4, by omega,
        by rw [ite_eq_right hm_eq0, ite_eq_left hm_eq1]; exact hpc5, hm05, h5_29, h5_30⟩
    · have hne1 : s4.getReg .x21 ≠ s4.getReg .x22 := by
        intro h; have := congrArg BitVec.toNat h
        rw [h4_21, h4_22, bv_toNat_small (by omega), bv_toNat_small (by omega)] at this; omega
      rw [ite_eq_left hne1] at hg1 hpc5; subst hg1
      obtain ⟨s6, hc5, hpc6, hm5, hr6⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
        (cur := 5412) (tgt := IDX_W2_INNER_RESUME) (by omega) (by unfold IDX_W2_INNER_RESUME; omega) p5.head s5 hpc5
      exact ⟨s6, _, ((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5, by omega,
        by rw [ite_eq_right hm_eq0, ite_eq_right hm_eq1]; exact hpc6,
        hm5.trans hm05, (hr6 .x29).trans h5_29, (hr6 .x30).trans h5_30⟩

/-- Block 25 (`w2_entry_first`, `5413..5444`): exits for `k = 1`, else initializes `persist[0..3] := (1, 0, 0, 0)`. -/
theorem blk25_w2EntryFirst_at {cfg : BkzConfig} {regions : Option MemoryRegions} {heap k : Nat}
    (hcfg : cfg.valid) (hk1 : 1 ≤ k) (hk1024 : k ≤ 1024)
    (hβ2 : 2 ≤ cfg.beta) (htours_pos : 1 ≤ cfg.tours) (htours_lt : cfg.tours < 2 ^ 33)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_ENTRY_FIRST)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap) (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ (t : State) (bs : Nat) (words' : BkzWord → Word),
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 35 ∧
      t.pc = pcAt (if k = 1 then IDX_EXIT else IDX_W2_OUTER_LOOP) ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words' w) ∧
      (2 ≤ k →
        words' ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 1 ∧
        words' ⟨.persist, PERSIST_TOUR⟩ = BitVec.ofNat 64 0 ∧
        words' ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 0 ∧
        words' ⟨.persist, PERSIST_CHANGED⟩ = BitVec.ofNat 64 0) ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  have hs := (bkzBlockSlices cfg).b25; unfold blk25_w2EntryFirst at hs
  have ⟨p0, hs⟩ := hs.seq_cons_eq (next := 5414) (by unfold IDX_W2_ENTRY_FIRST; rfl)
  have ⟨p1, hs⟩ := hs.seq_cons_eq (next := 5416) (by rw [len_gateLtu])
  have ⟨p2, hs⟩ := hs.seq_cons_eq (next := 5417) rfl
  have ⟨p3, hs⟩ := hs.seq_cons_eq (next := 5422) (by rw [len_loadConst5])
  have ⟨p4, hs⟩ := hs.seq_cons_eq (next := 5424) (by rw [len_gateLtu])
  have ⟨p5, hs⟩ := hs.seq_cons_eq (next := 5429) (by rw [len_loadConst5])
  have ⟨p6, hs⟩ := hs.seq_cons_eq (next := 5431) (by rw [len_gateLtu])
  have ⟨p7, hs⟩ := hs.seq_cons_eq (next := 5439) (by rw [len_loadWordAddrConst])
  have ⟨p8, _⟩ := hs.seq_cons_eq (next := 5445) rfl
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
    (idx := 5413) (by omega) .x21 .x0 (by decide) 1 p0.head s0 hpc
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 1 := by rw [hr1_21, getReg_x0]; decide
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = BitVec.ofNat 64 k := (hr1 .x30 (by decide)).trans h30
  obtain ⟨s2, g1, hc1, hg1, hpc2, hm1, hr2⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_EXIT; omega) .x21 .x30 p1 s1 hpc1
  have h2_29 := (hr2 .x29).trans h1_29; have h2_30 := (hr2 .x30).trans h1_30
  have hm02 : s2.mem = s0.mem := hm1.trans hm0
  by_cases hk_eq1 : k = 1
  · have hnot : ¬ ((s1.getReg .x21).toNat < (s1.getReg .x30).toNat) := by
      rw [h1_21, h1_30, bv_toNat_small (by omega), bv_toNat_small (by omega)]; omega
    rw [ite_eq_right hnot] at hg1 hpc2; subst hg1
    exact ⟨s2, _, words, hc0.trans hc1, by omega, by rw [ite_eq_left hk_eq1]; exact hpc2,
      CellHeap64.realizes_of_memory hBaseReal hm02, fun w hw => (congrFun hm02 _).trans (hWords w hw),
      fun h => absurd h (by omega), SlotsBelowEq.of_mem_eq hm02, h2_29, h2_30⟩
  · have hlt1 : (s1.getReg .x21).toNat < (s1.getReg .x30).toNat := by
      rw [h1_21, h1_30, bv_toNat_small (by omega), bv_toNat_small (by omega)]; omega
    rw [ite_eq_left hlt1] at hg1 hpc2; subst hg1
    obtain ⟨s3, hc2, hpc3, hm2, hr3_21, hr3⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
      (idx := 5416) (by omega) .x21 .x0 (by decide) 1 p2.head s2 hpc2
    have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 1 := by rw [hr3_21, getReg_x0]; decide
    have hβ_lt : cfg.beta < 2 ^ 33 := by have := hcfg.2.1; have := hcfg.2.2.2.1; omega
    obtain ⟨s4, hc3, hpc4, hm3, hr4_22, hr4⟩ := ex_loadConst5 (whole := bkzImage cfg) (regions := regions)
      (start := 5417) (by omega) .x22 (by decide) cfg.beta hβ_lt p3 s3 hpc3
    obtain ⟨s5, g2, hc4, hg2, hpc5, hm4, hr5⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
      (by omega) (by unfold IDX_EXIT; omega) .x21 .x22 p4 s4 hpc4
    have hlt2 : (s4.getReg .x21).toNat < (s4.getReg .x22).toNat := by
      rw [(hr4 .x21 (by decide)).trans h3_21, hr4_22, bv_toNat_small (by omega), bv_toNat_small (by omega)]; omega
    rw [ite_eq_left hlt2] at hg2 hpc5; subst hg2
    obtain ⟨s6, hc5, hpc6, hm5, hr6_22, hr6⟩ := ex_loadConst5 (whole := bkzImage cfg) (regions := regions)
      (start := 5424) (by omega) .x22 (by decide) cfg.tours htours_lt p5 s5 hpc5
    obtain ⟨s7, g3, hc6, hg3, hpc7, hm6, hr7⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
      (by omega) (by unfold IDX_EXIT; omega) .x0 .x22 p6 s6 hpc6
    have hlt3 : (s6.getReg .x0).toNat < (s6.getReg .x22).toNat := by
      rw [getReg_x0, hr6_22, bv_toNat_small (by omega)]; simp; omega
    rw [ite_eq_left hlt3] at hg3 hpc7; subst hg3
    have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap :=
      (hr7 .x29).trans ((hr6 .x29 (by decide)).trans ((hr5 .x29).trans ((hr4 .x29 (by decide)).trans ((hr3 .x29 (by decide)).trans h2_29))))
    have h7_30 : s7.getReg .x30 = BitVec.ofNat 64 k :=
      (hr7 .x30).trans ((hr6 .x30 (by decide)).trans ((hr5 .x30).trans ((hr4 .x30 (by decide)).trans ((hr3 .x30 (by decide)).trans h2_30))))
    have hm07 : s7.mem = s0.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm02))))
    have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 8; decide
    obtain ⟨s8, hc7, hpc8, hm7, hr8_18, hr8⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions)
      (start := 5431) (by omega) .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0
      (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p7 s7 hpc7 h7_29
    obtain ⟨s9, hc8, hpc9, hm8, hr9_21, hr9⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
      (idx := 5439) (by omega) .x21 .x0 (by decide) 1 p8.head s8 hpc8
    have h9_21 : s9.getReg .x21 = BitVec.ofNat 64 1 := by rw [hr9_21, getReg_x0]; decide
    have h9_18 : s9.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap := (hr9 .x18 (by decide)).trans hr8_18
    have h9_29 := (hr9 .x29 (by decide)).trans ((hr8 .x29 (by decide)).trans h7_29)
    have h9_30 := (hr9 .x30 (by decide)).trans ((hr8 .x30 (by decide)).trans h7_30)
    obtain ⟨s10, hc9, hpc10, hreal10, hcf10, hr10⟩ := ex_store_persist (cfg := cfg) (regions := regions)
      (idx := 5440) (j := 0) (by omega) .x21 (by decide) p8.tail.head s9 hpc9 (hreal0.of_mem_eq (hm8.trans (hm7.trans hm07))) acc h9_18
    obtain ⟨s11, hc10, hpc11, hreal11, hcf11, hr11⟩ := ex_store_persist (cfg := cfg) (regions := regions)
      (idx := 5441) (j := 1) (by omega) .x0 (by decide) p8.tail.tail.head s10 hpc10 hreal10 acc ((hr10 .x18).trans h9_18)
    obtain ⟨s12, hc11, hpc12, hreal12, hcf12, hr12⟩ := ex_store_persist (cfg := cfg) (regions := regions)
      (idx := 5442) (j := 2) (by omega) .x0 (by decide) p8.tail.tail.tail.head s11 hpc11 hreal11 acc ((hr11 .x18).trans ((hr10 .x18).trans h9_18))
    obtain ⟨s13, hc12, hpc13, hreal13, hcf13, hr13⟩ := ex_store_persist (cfg := cfg) (regions := regions)
      (idx := 5443) (j := 3) (by omega) .x0 (by decide) p8.tail.tail.tail.tail.head s12 hpc12 hreal12 acc
      ((hr12 .x18).trans ((hr11 .x18).trans ((hr10 .x18).trans h9_18)))
    obtain ⟨s14, hc13, hpc14, hm13, hr14⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
      (cur := 5444) (tgt := IDX_W2_OUTER_LOOP) (by omega) (by unfold IDX_W2_OUTER_LOOP; omega)
      p8.tail.tail.tail.tail.tail.head s13 hpc13
    have hreal14 := hreal13.of_mem_eq hm13
    have hsl : SlotsBelowEq heap 48 s0 s14 :=
      ((((((SlotsBelowEq.of_mem_eq (hm8.trans (hm7.trans hm07))).trans (SlotsBelowEq.of_controlFrame (by omega) hcf10)).trans
        (SlotsBelowEq.of_controlFrame (by omega) hcf11)).trans
        (SlotsBelowEq.of_controlFrame (by omega) hcf12)).trans
        (SlotsBelowEq.of_controlFrame (by omega) hcf13)).trans
        (SlotsBelowEq.of_mem_eq hm13))
    refine ⟨s14, _, _, ((((((((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7).trans hc8).trans hc9).trans hc10).trans hc11).trans hc12).trans hc13,
      by omega, by rw [ite_eq_right hk_eq1]; exact hpc14, hreal14.toBase, hreal14.wordVal, fun _ => ?_, hsl,
      (hr14 .x29).trans ((hr13 .x29).trans ((hr12 .x29).trans ((hr11 .x29).trans ((hr10 .x29).trans h9_29)))),
      (hr14 .x30).trans ((hr13 .x30).trans ((hr12 .x30).trans ((hr11 .x30).trans ((hr10 .x30).trans h9_30))))⟩
    refine ⟨by simp [updateMap, PERSIST_ACTIVE, h9_21],
      by simp [updateMap, PERSIST_TOUR, getReg_x0],
      by simp [updateMap, PERSIST_POS, getReg_x0],
      by simp [updateMap, PERSIST_CHANGED, getReg_x0]⟩

/-- Block 26 (`w2_outer_loop`, `5445..5474`):
- `k - 1 ≤ outerPos` → `IDX_W2_OUTER_TOUR_END`;
- `outerPos < k - 1 ∧ cfg.tours1 ≤ outerTour` → `IDX_W2_STAGEB_SETUP`;
- `outerPos < k - 1 ∧ outerTour < cfg.tours1` → Stage-A `BKZ-40` launch at `IDX_COMPUTE_WEIGHTS`. -/
theorem blk26_w2OuterLoop_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k outerTour outerPos : Nat}
    (hcfg : cfg.valid) (hk2 : 2 ≤ k) (hk1024 : k ≤ 1024)
    (htour_lt : outerTour < 2 ^ 33) (hpos_lt : outerPos < 2 ^ 33) (ht1_lt : cfg.tours1 < 2 ^ 33)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (hp1 : words ⟨.persist, PERSIST_TOUR⟩ = BitVec.ofNat 64 outerTour)
    (hp2 : words ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 outerPos)
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_OUTER_LOOP)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap) (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    let stopA := min (outerPos + 40) k
    ∃ (t : State) (bs : Nat),
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 35 ∧
      t.pc = pcAt (if outerPos < k - 1 then
                     (if outerTour < cfg.tours1 then IDX_COMPUTE_WEIGHTS else IDX_W2_STAGEB_SETUP)
                   else IDX_W2_OUTER_TOUR_END) ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words w) ∧
      (outerPos < k - 1 ∧ outerTour < cfg.tours1 →
        t.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 outerPos ∧
        t.getMem (slotAddress heap SLOT_STOP) = BitVec.ofNat 64 stopA ∧
        t.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stopA - outerPos) ∧
        t.getMem (slotAddress heap SLOT_FOUND) = BitVec.ofNat 64 0) ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  dsimp only
  let stopA := min (outerPos + 40) k
  have hs := (bkzBlockSlices cfg).b26; unfold blk26_w2OuterLoop at hs
  have ⟨p0, hs⟩ := hs.seq_cons_eq (next := 5453) (by unfold IDX_W2_OUTER_LOOP; rw [len_loadWordAddrConst])
  have ⟨p1, hs⟩ := hs.seq_cons_eq (next := 5455) rfl
  have ⟨p2, hs⟩ := hs.seq_cons_eq (next := 5457) (by rw [len_gateLtu])
  have ⟨p3, hs⟩ := hs.seq_cons_eq (next := 5458) rfl
  have ⟨p4, hs⟩ := hs.seq_cons_eq (next := 5463) (by rw [len_loadConst5])
  have ⟨p5, hs⟩ := hs.seq_cons_eq (next := 5465) (by rw [len_gateLtu])
  have ⟨p6, _⟩ := hs.seq_cons_eq (next := 5475) rfl
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 8; decide
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions)
    (start := 5445) (by omega) .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0
    (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p0 s0 hpc h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_load_persist (cfg := cfg) (regions := regions)
    (idx := 5453) (j := 2) (by omega) .x21 (by decide) (by decide) p1.head s1 hpc1 (hreal0.of_mem_eq hm0) acc hr1_18
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 outerPos := hr2_21.trans hp2
  have h2_18 := (hr2 .x18 (by decide)).trans hr1_18
  have h2_29 := (hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29)
  have h2_30 := (hr2 .x30 (by decide)).trans ((hr1 .x30 (by decide)).trans h30)
  obtain ⟨s3, hc2, hpc3, hm2, hr3_22, hr3⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
    (idx := 5454) (by omega) .x22 .x30 (by decide) (-1) p1.tail.head s2 hpc2
  have h3_21 := (hr3 .x21 (by decide)).trans h2_21
  have h3_22 : s3.getReg .x22 = BitVec.ofNat 64 (k - 1) := by rw [hr3_22, h2_30]; exact bv_sub_one (by omega) (by omega)
  have h3_18 := (hr3 .x18 (by decide)).trans h2_18
  have h3_29 := (hr3 .x29 (by decide)).trans h2_29
  have h3_30 := (hr3 .x30 (by decide)).trans h2_30
  obtain ⟨s4, g1, hc3, hg1, hpc4, hm3, hr4⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_W2_OUTER_TOUR_END; omega) .x21 .x22 p2 s3 hpc3
  have hm04 : s4.mem = s0.mem := hm3.trans (hm2.trans (hm1.trans hm0))
  have h4_29 := (hr4 .x29).trans h3_29; have h4_30 := (hr4 .x30).trans h3_30
  by_cases hpos_lt_k : outerPos < k - 1
  · have hlt1 : (s3.getReg .x21).toNat < (s3.getReg .x22).toNat := by
      rw [h3_21, h3_22, bv_toNat_small (by omega), bv_toNat_small (by omega)]; exact hpos_lt_k
    rw [ite_eq_left hlt1] at hg1 hpc4; subst hg1
    obtain ⟨s5, hc4, hpc5, hm4, hr5_22, hr5⟩ := ex_load_persist (cfg := cfg) (regions := regions)
      (idx := 5457) (j := 1) (by omega) .x22 (by decide) (by decide) p3.head s4 hpc4 (hreal0.of_mem_eq hm04) acc ((hr4 .x18).trans h3_18)
    have h5_22 : s5.getReg .x22 = BitVec.ofNat 64 outerTour := hr5_22.trans hp1
    have h5_21 := (hr5 .x21 (by decide)).trans ((hr4 .x21).trans h3_21)
    have h5_29 := (hr5 .x29 (by decide)).trans h4_29; have h5_30 := (hr5 .x30 (by decide)).trans h4_30
    obtain ⟨s6, hc5, hpc6, hm5, hr6_23, hr6⟩ := ex_loadConst5 (whole := bkzImage cfg) (regions := regions)
      (start := 5458) (by omega) .x23 (by decide) cfg.tours1 ht1_lt p4 s5 hpc5
    have h6_21 := (hr6 .x21 (by decide)).trans h5_21; have h6_22 := (hr6 .x22 (by decide)).trans h5_22
    have h6_29 := (hr6 .x29 (by decide)).trans h5_29; have h6_30 := (hr6 .x30 (by decide)).trans h5_30
    obtain ⟨s7, g2, hc6, hg2, hpc7, hm6, hr7⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
      (by omega) (by unfold IDX_W2_STAGEB_SETUP; omega) .x22 .x23 p5 s6 hpc6
    have hm07 : s7.mem = s0.mem := hm6.trans (hm5.trans (hm4.trans hm04))
    have h7_21 := (hr7 .x21).trans h6_21; have h7_29 := (hr7 .x29).trans h6_29; have h7_30 := (hr7 .x30).trans h6_30
    by_cases hstA : outerTour < cfg.tours1
    · have hlt2 : (s6.getReg .x22).toNat < (s6.getReg .x23).toNat := by
        rw [h6_22, hr6_23, bv_toNat_small (by omega), bv_toNat_small (by omega)]; exact hstA
      rw [ite_eq_left hlt2] at hg2 hpc7; subst hg2
      obtain ⟨s8, hc7, hpc8, hm7, hr8_24, hr8⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
        (idx := 5465) (by omega) .x24 .x0 (by decide) 40 p6.head s7 hpc7
      have h8_24 : s8.getReg .x24 = BitVec.ofNat 64 40 := by rw [hr8_24, getReg_x0]; decide
      obtain ⟨s9, hc8, hpc9, hm8, hr9_22, hr9⟩ := ex_add (whole := bkzImage cfg) (regions := regions)
        (idx := 5466) (by omega) .x22 .x21 .x24 (by decide) p6.tail.head s8 hpc8
      have h9_22 : s9.getReg .x22 = BitVec.ofNat 64 (outerPos + 40) := by
        rw [hr9_22, (hr8 .x21 (by decide)).trans h7_21, h8_24]; exact bv_add_nat
      have h9_21 := (hr9 .x21 (by decide)).trans ((hr8 .x21 (by decide)).trans h7_21)
      have h9_29 := (hr9 .x29 (by decide)).trans ((hr8 .x29 (by decide)).trans h7_29)
      have h9_30 := (hr9 .x30 (by decide)).trans ((hr8 .x30 (by decide)).trans h7_30)
      obtain ⟨s10, bsM, hc9, hbsM, hpc10, hm9, hr10_22, hr10⟩ := ex_minClamp (whole := bkzImage cfg) (regions := regions)
        (start := 5467) (by omega) .x22 .x30 (by decide) (by omega) (by omega)
        p6.tail.tail.head p6.tail.tail.tail.head s9 hpc9 h9_22 h9_30
      have hm010 : s10.mem = s0.mem := hm9.trans (hm8.trans (hm7.trans hm07))
      obtain ⟨s11, hc10, hpc11, hreal11, hPos, hStop, hS, hF, hsl10, h11_29, h11_30⟩ :=
        ex_launchEnum6 (cfg := cfg) (regions := regions) (start := 5469) (by omega)
          (by omega) (by omega)
          p6.tail.tail.tail.tail s10 hpc10 ((hr10 .x29 (by decide)).trans h9_29)
          ((hr10 .x21 (by decide)).trans h9_21) hr10_22 (hreal0.of_mem_eq hm010) acc
      refine ⟨s11, _, (((((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7).trans hc8).trans hc9).trans hc10,
        by omega, by rw [ite_eq_left hpos_lt_k, ite_eq_left hstA]; exact hpc11,
        hreal11.toBase, hreal11.wordVal, fun _ => ⟨hPos, hStop, hS, hF⟩,
        (SlotsBelowEq.of_mem_eq hm010).trans hsl10, h11_29, h11_30.trans ((hr10 .x30 (by decide)).trans h9_30)⟩
    · have hnot2 : ¬ ((s6.getReg .x22).toNat < (s6.getReg .x23).toNat) := by
        rw [h6_22, hr6_23, bv_toNat_small (by omega), bv_toNat_small (by omega)]; exact hstA
      rw [ite_eq_right hnot2] at hg2 hpc7; subst hg2
      exact ⟨s7, _, (((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6,
        by omega, by rw [ite_eq_left hpos_lt_k, ite_eq_right hstA]; exact hpc7,
        CellHeap64.realizes_of_memory hBaseReal hm07, fun w hw => (congrFun hm07 _).trans (hWords w hw),
        fun h => absurd h.2 hstA, SlotsBelowEq.of_mem_eq hm07, h7_29, h7_30⟩
  · have hnot1 : ¬ ((s3.getReg .x21).toNat < (s3.getReg .x22).toNat) := by
      rw [h3_21, h3_22, bv_toNat_small (by omega), bv_toNat_small (by omega)]; exact hpos_lt_k
    rw [ite_eq_right hnot1] at hg1 hpc4; subst hg1
    exact ⟨s4, _, ((hc0.trans hc1).trans hc2).trans hc3, by omega,
      by rw [ite_eq_right hpos_lt_k]; exact hpc4,
      CellHeap64.realizes_of_memory hBaseReal hm04, fun w hw => (congrFun hm04 _).trans (hWords w hw),
      fun h => absurd h.1 hpos_lt_k, SlotsBelowEq.of_mem_eq hm04, h4_29, h4_30⟩

/-- Block 27 (`w2_stageB_setup`, `5475..5507`):
- `40 < stop - outerPos` → sets `persist[0,4,5,6,7] := (2, stop, 0, outerPos, 0)`, jumps to `IDX_W2_INNER_LOOP`;
- `stop - outerPos ≤ 40` → sets `SLOT_POS/STOP/S/FOUND`, jumps to `IDX_COMPUTE_WEIGHTS`. -/
theorem blk27_w2StageBSetup_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k outerPos : Nat}
    (hcfg : cfg.valid) (hpos_lt : outerPos < k - 1) (hk1024 : k ≤ 1024)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (hp2 : words ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 outerPos)
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_STAGEB_SETUP)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap) (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    let stopB := min (outerPos + cfg.beta) k
    let sB := stopB - outerPos
    ∃ (t : State) (bs : Nat) (words' : BkzWord → Word),
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 35 ∧
      t.pc = pcAt (if 40 < sB then IDX_W2_INNER_LOOP else IDX_COMPUTE_WEIGHTS) ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words' w) ∧
      (40 < sB →
        words' ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 2 ∧
        words' ⟨.persist, PERSIST_TOUR⟩ = words ⟨.persist, PERSIST_TOUR⟩ ∧
        words' ⟨.persist, PERSIST_POS⟩ = words ⟨.persist, PERSIST_POS⟩ ∧
        words' ⟨.persist, PERSIST_CHANGED⟩ = words ⟨.persist, PERSIST_CHANGED⟩ ∧
        words' ⟨.persist, PERSIST_INNER_M⟩ = BitVec.ofNat 64 stopB ∧
        words' ⟨.persist, PERSIST_INNER_TOUR⟩ = BitVec.ofNat 64 0 ∧
        words' ⟨.persist, PERSIST_INNER_POS⟩ = BitVec.ofNat 64 outerPos ∧
        words' ⟨.persist, PERSIST_INNER_CHANGED⟩ = BitVec.ofNat 64 0) ∧
      (sB ≤ 40 →
        words' = words ∧
        t.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 outerPos ∧
        t.getMem (slotAddress heap SLOT_STOP) = BitVec.ofNat 64 stopB ∧
        t.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 sB ∧
        t.getMem (slotAddress heap SLOT_FOUND) = BitVec.ofNat 64 0) ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  dsimp only
  let stopB := min (outerPos + cfg.beta) k
  let sB := stopB - outerPos
  have hs := (bkzBlockSlices cfg).b27; unfold blk27_w2StageBSetup at hs
  have ⟨p0, hs⟩ := hs.seq_cons_eq (next := 5483) (by unfold IDX_W2_STAGEB_SETUP; rw [len_loadWordAddrConst])
  have ⟨p1, hs⟩ := hs.seq_cons_eq (next := 5484) rfl
  have ⟨p2, hs⟩ := hs.seq_cons_eq (next := 5489) (by rw [len_loadConst5])
  have ⟨p3, hs⟩ := hs.seq_cons_eq (next := 5494) rfl
  have ⟨p4, hs⟩ := hs.seq_cons_eq (next := 5496) (by rw [len_gateLtu])
  have ⟨p5, _⟩ := hs.seq_cons_eq (next := 5508) rfl
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 8; decide
  have hβ_le : cfg.beta ≤ 1024 := le_trans hcfg.2.2.2.1 hcfg.2.1
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions)
    (start := 5475) (by omega) .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0
    (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p0 s0 hpc h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_load_persist (cfg := cfg) (regions := regions)
    (idx := 5483) (j := 2) (by omega) .x21 (by decide) (by decide) p1.head s1 hpc1 (hreal0.of_mem_eq hm0) acc hr1_18
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 outerPos := hr2_21.trans hp2
  have h2_18 := (hr2 .x18 (by decide)).trans hr1_18
  have h2_29 := (hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29)
  have h2_30 := (hr2 .x30 (by decide)).trans ((hr1 .x30 (by decide)).trans h30)
  obtain ⟨s3, hc2, hpc3, hm2, hr3_24, hr3⟩ := ex_loadConst5 (whole := bkzImage cfg) (regions := regions)
    (start := 5484) (by omega) .x24 (by decide) cfg.beta (by omega) p2 s2 hpc2
  obtain ⟨s4, hc3, hpc4, hm3, hr4_22, hr4⟩ := ex_add (whole := bkzImage cfg) (regions := regions)
    (idx := 5489) (by omega) .x22 .x21 .x24 (by decide) p3.head s3 hpc3
  have h4_22 : s4.getReg .x22 = BitVec.ofNat 64 (outerPos + cfg.beta) := by
    rw [hr4_22, (hr3 .x21 (by decide)).trans h2_21, hr3_24]; exact bv_add_nat
  have h4_18 := (hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans h2_18)
  have h4_21 := (hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans h2_21)
  have h4_29 := (hr4 .x29 (by decide)).trans ((hr3 .x29 (by decide)).trans h2_29)
  have h4_30 := (hr4 .x30 (by decide)).trans ((hr3 .x30 (by decide)).trans h2_30)
  obtain ⟨s5, bsM, hc4, hbsM, hpc5, hm4, hr5_22, hr5⟩ := ex_minClamp (whole := bkzImage cfg) (regions := regions)
    (start := 5490) (by omega) .x22 .x30 (by decide) (by omega) (by omega)
    p3.tail.head p3.tail.tail.head s4 hpc4 h4_22 h4_30
  have h5_18 := (hr5 .x18 (by decide)).trans h4_18; have h5_21 := (hr5 .x21 (by decide)).trans h4_21
  have h5_29 := (hr5 .x29 (by decide)).trans h4_29; have h5_30 := (hr5 .x30 (by decide)).trans h4_30
  obtain ⟨s6, hc5, hpc6, hm5, hr6_23, hr6⟩ := ex_sub (whole := bkzImage cfg) (regions := regions)
    (idx := 5492) (by omega) .x23 .x22 .x21 (by decide) p3.tail.tail.tail.head s5 hpc5
  have h6_23 : s6.getReg .x23 = BitVec.ofNat 64 sB := by
    rw [hr6_23, hr5_22, h5_21]; exact bv_sub_nat (by omega) (by omega)
  obtain ⟨s7, hc6, hpc7, hm6, hr7_24, hr7⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
    (idx := 5493) (by omega) .x24 .x0 (by decide) 40 p3.tail.tail.tail.tail.head s6 hpc6
  have h7_24 : s7.getReg .x24 = BitVec.ofNat 64 40 := by rw [hr7_24, getReg_x0]; decide
  have h7_23 := (hr7 .x23 (by decide)).trans h6_23
  have h7_22 := (hr7 .x22 (by decide)).trans ((hr6 .x22 (by decide)).trans hr5_22)
  have h7_21 := (hr7 .x21 (by decide)).trans ((hr6 .x21 (by decide)).trans h5_21)
  have h7_18 := (hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans h5_18)
  have h7_29 := (hr7 .x29 (by decide)).trans ((hr6 .x29 (by decide)).trans h5_29)
  have h7_30 := (hr7 .x30 (by decide)).trans ((hr6 .x30 (by decide)).trans h5_30)
  obtain ⟨s8, g1, hc7, hg1, hpc8, hm7, hr8⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_W2_STAGEB_DIRECT; omega) .x24 .x23 p4 s7 hpc7
  have hm08 : s8.mem = s0.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0))))))
  have h8_29 := (hr8 .x29).trans h7_29; have h8_30 := (hr8 .x30).trans h7_30
  have h8_18 := (hr8 .x18).trans h7_18; have h8_21 := (hr8 .x21).trans h7_21
  have h8_22 := (hr8 .x22).trans h7_22; have h8_23 := (hr8 .x23).trans h7_23
  by_cases hgt40 : 40 < sB
  · have hlt : (s7.getReg .x24).toNat < (s7.getReg .x23).toNat := by
      rw [h7_24, h7_23, bv_toNat_small (by omega), bv_toNat_small (by dsimp [sB, stopB]; omega)]; exact hgt40
    rw [ite_eq_left hlt] at hg1 hpc8; subst hg1
    obtain ⟨s9, hc8, hpc9, hm8, hr9_24, hr9⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
      (idx := 5496) (by omega) .x24 .x0 (by decide) 2 p5.head s8 hpc8
    have h9_24 : s9.getReg .x24 = BitVec.ofNat 64 2 := by rw [hr9_24, getReg_x0]; decide
    have h9_18 := (hr9 .x18 (by decide)).trans h8_18; have h9_21 := (hr9 .x21 (by decide)).trans h8_21
    have h9_22 := (hr9 .x22 (by decide)).trans h8_22
    have h9_29 := (hr9 .x29 (by decide)).trans h8_29; have h9_30 := (hr9 .x30 (by decide)).trans h8_30
    obtain ⟨s10, hc9, hpc10, hreal10, hcf10, hr10⟩ := ex_store_persist (cfg := cfg) (regions := regions)
      (idx := 5497) (j := 0) (by omega) .x24 (by decide) p5.tail.head s9 hpc9 (hreal0.of_mem_eq (hm8.trans hm08)) acc h9_18
    obtain ⟨s11, hc10, hpc11, hreal11, hcf11, hr11⟩ := ex_store_persist (cfg := cfg) (regions := regions)
      (idx := 5498) (j := 4) (by omega) .x22 (by decide) p5.tail.tail.head s10 hpc10 hreal10 acc ((hr10 .x18).trans h9_18)
    obtain ⟨s12, hc11, hpc12, hreal12, hcf12, hr12⟩ := ex_store_persist (cfg := cfg) (regions := regions)
      (idx := 5499) (j := 5) (by omega) .x0 (by decide) p5.tail.tail.tail.head s11 hpc11 hreal11 acc
      ((hr11 .x18).trans ((hr10 .x18).trans h9_18))
    obtain ⟨s13, hc12, hpc13, hreal13, hcf13, hr13⟩ := ex_store_persist (cfg := cfg) (regions := regions)
      (idx := 5500) (j := 6) (by omega) .x21 (by decide) p5.tail.tail.tail.tail.head s12 hpc12 hreal12 acc
      ((hr12 .x18).trans ((hr11 .x18).trans ((hr10 .x18).trans h9_18)))
    obtain ⟨s14, hc13, hpc14, hreal14, hcf14, hr14⟩ := ex_store_persist (cfg := cfg) (regions := regions)
      (idx := 5501) (j := 7) (by omega) .x0 (by decide) p5.tail.tail.tail.tail.tail.head s13 hpc13 hreal13 acc
      ((hr13 .x18).trans ((hr12 .x18).trans ((hr11 .x18).trans ((hr10 .x18).trans h9_18))))
    obtain ⟨s15, hc14, hpc15, hm14, hr15⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
      (cur := 5502) (tgt := IDX_W2_INNER_LOOP) (by omega) (by unfold IDX_W2_INNER_LOOP; omega)
      p5.tail.tail.tail.tail.tail.tail.head s14 hpc14
    have hreal15 := hreal14.of_mem_eq hm14
    have hsl : SlotsBelowEq heap 48 s0 s15 :=
      (((((((SlotsBelowEq.of_mem_eq (hm8.trans hm08)).trans (SlotsBelowEq.of_controlFrame (by omega) hcf10)).trans
        (SlotsBelowEq.of_controlFrame (by omega) hcf11)).trans
        (SlotsBelowEq.of_controlFrame (by omega) hcf12)).trans
        (SlotsBelowEq.of_controlFrame (by omega) hcf13)).trans
        (SlotsBelowEq.of_controlFrame (by omega) hcf14)).trans
        (SlotsBelowEq.of_mem_eq hm14))
    refine ⟨s15, _, _, (((((((((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7).trans hc8).trans hc9).trans hc10).trans hc11).trans hc12).trans hc13).trans hc14,
      by omega, by rw [ite_eq_left hgt40]; exact hpc15, hreal15.toBase, hreal15.wordVal, fun _ => ?_,
      fun h => absurd h (by omega), hsl,
      (hr15 .x29).trans ((hr14 .x29).trans ((hr13 .x29).trans ((hr12 .x29).trans ((hr11 .x29).trans ((hr10 .x29).trans h9_29))))),
      (hr15 .x30).trans ((hr14 .x30).trans ((hr13 .x30).trans ((hr12 .x30).trans ((hr11 .x30).trans ((hr10 .x30).trans h9_30)))))⟩
    have h10_22 := (hr10 .x22).trans h9_22
    have h12_21 := (hr12 .x21).trans ((hr11 .x21).trans ((hr10 .x21).trans h9_21))
    refine ⟨by simp [updateMap, PERSIST_ACTIVE, h9_24],
      by simp [updateMap, PERSIST_TOUR],
      by simp [updateMap, PERSIST_POS],
      by simp [updateMap, PERSIST_CHANGED],
      by simp [updateMap, PERSIST_INNER_M, h10_22],
      by simp [updateMap, PERSIST_INNER_TOUR, getReg_x0],
      by simp [updateMap, PERSIST_INNER_POS, h12_21],
      by simp [updateMap, PERSIST_INNER_CHANGED, getReg_x0]⟩
  · have hnot : ¬ ((s7.getReg .x24).toNat < (s7.getReg .x23).toNat) := by
      rw [h7_24, h7_23, bv_toNat_small (by omega), bv_toNat_small (by dsimp [sB, stopB]; omega)]; exact hgt40
    rw [ite_eq_right hnot] at hg1 hpc8; subst hg1
    have pDir : CodeSlice (bkzImage cfg) 5503
        [ .SD .x29 .x21 (immediate SLOT_POS), .SD .x29 .x22 (immediate SLOT_STOP),
          .SD .x29 .x23 (immediate SLOT_S), .SD .x29 .x0 (immediate SLOT_FOUND),
          .JAL .x0 (jalOff 5507 IDX_COMPUTE_WEIGHTS) ] :=
      p5.tail.tail.tail.tail.tail.tail.tail
    obtain ⟨s9, hc8, hpc9, hreal9, h9_pos, h9_sl, hr9⟩ := ex_store_slot (cfg := cfg) (regions := regions)
      (idx := 5503) (by omega) .x21 (by unfold SLOT_POS; omega) pDir.head s8 hpc8 h8_29 (hreal0.of_mem_eq hm08) acc
    obtain ⟨s10, hc9, hpc10, hreal10, h10_stop, h10_sl, hr10⟩ := ex_store_slot (cfg := cfg) (regions := regions)
      (idx := 5504) (by omega) .x22 (by unfold SLOT_STOP; omega) pDir.tail.head s9 hpc9 ((hr9 .x29).trans h8_29) hreal9 acc
    obtain ⟨s11, hc10, hpc11, hreal11, h11_s, h11_sl, hr11⟩ := ex_store_slot (cfg := cfg) (regions := regions)
      (idx := 5505) (by omega) .x23 (by unfold SLOT_S; omega) pDir.tail.tail.head s10 hpc10
      ((hr10 .x29).trans ((hr9 .x29).trans h8_29)) hreal10 acc
    obtain ⟨s12, hc11, hpc12, hreal12, h12_f, h12_sl, hr12⟩ := ex_store_slot (cfg := cfg) (regions := regions)
      (idx := 5506) (by omega) .x0 (by unfold SLOT_FOUND; omega) pDir.tail.tail.tail.head s11 hpc11
      ((hr11 .x29).trans ((hr10 .x29).trans ((hr9 .x29).trans h8_29))) hreal11 acc
    obtain ⟨s13, hc12, hpc13, hm12, hr13⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
      (cur := 5507) (tgt := IDX_COMPUTE_WEIGHTS) (by omega) (by unfold IDX_COMPUTE_WEIGHTS; omega)
      pDir.tail.tail.tail.tail.head s12 hpc12
    have hreal13 := hreal12.of_mem_eq hm12
    have hsl : SlotsBelowEq heap 48 s0 s13 :=
      ((((((SlotsBelowEq.of_mem_eq hm08).trans (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_POS; omega) h9_sl)).trans
        (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_STOP; omega) h10_sl)).trans
        (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_S; omega) h11_sl)).trans
        (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_FOUND; omega) h12_sl)).trans
        (SlotsBelowEq.of_mem_eq hm12))
    refine ⟨s13, _, words, (((((((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7).trans hc8).trans hc9).trans hc10).trans hc11).trans hc12,
      by omega, by rw [ite_eq_right hgt40]; exact hpc13, hreal13.toBase, hreal13.wordVal,
      fun h => absurd h hgt40, fun _ => ?_, hsl,
      (hr13 .x29).trans ((hr12 .x29).trans ((hr11 .x29).trans ((hr10 .x29).trans ((hr9 .x29).trans h8_29)))),
      (hr13 .x30).trans ((hr12 .x30).trans ((hr11 .x30).trans ((hr10 .x30).trans ((hr9 .x30).trans h8_30))))⟩
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · exact (congrFun hm12 _).trans ((h12_sl SLOT_POS (by unfold SLOT_POS; omega) (by unfold SLOT_POS SLOT_FOUND; omega)).trans
        ((h11_sl SLOT_POS (by unfold SLOT_POS; omega) (by unfold SLOT_POS SLOT_S; omega)).trans
        ((h10_sl SLOT_POS (by unfold SLOT_POS; omega) (by unfold SLOT_POS SLOT_STOP; omega)).trans (h9_pos.trans h8_21))))
    · exact (congrFun hm12 _).trans ((h12_sl SLOT_STOP (by unfold SLOT_STOP; omega) (by unfold SLOT_STOP SLOT_FOUND; omega)).trans
        ((h11_sl SLOT_STOP (by unfold SLOT_STOP; omega) (by unfold SLOT_STOP SLOT_S; omega)).trans
        (h10_stop.trans ((hr9 .x22).trans h8_22))))
    · exact (congrFun hm12 _).trans ((h12_sl SLOT_S (by unfold SLOT_S; omega) (by unfold SLOT_S SLOT_FOUND; omega)).trans
        (h11_s.trans ((hr10 .x23).trans ((hr9 .x23).trans h8_23))))
    · exact (congrFun hm12 _).trans (h12_f.trans (getReg_x0 s11))

/-- Block 28 (`w2_inner_loop`, `5508..5530`): inner Stage-1 `BKZ-40` loop on `[outerPos, activeM)`. -/
theorem blk28_w2InnerLoop_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k activeM innerPos : Nat}
    (hcfg : cfg.valid) (hm2 : 2 ≤ activeM) (hm1024 : activeM ≤ 1024) (hpos_lt : innerPos < 2 ^ 33)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (hp4 : words ⟨.persist, PERSIST_INNER_M⟩ = BitVec.ofNat 64 activeM)
    (hp6 : words ⟨.persist, PERSIST_INNER_POS⟩ = BitVec.ofNat 64 innerPos)
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_INNER_LOOP)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap) (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    let stopI := min (innerPos + 40) activeM
    ∃ (t : State) (bs : Nat),
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 28 ∧
      t.pc = pcAt (if innerPos < activeM - 1 then IDX_COMPUTE_WEIGHTS else IDX_W2_INNER_TOUR_END) ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words w) ∧
      (innerPos < activeM - 1 →
        t.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 innerPos ∧
        t.getMem (slotAddress heap SLOT_STOP) = BitVec.ofNat 64 stopI ∧
        t.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stopI - innerPos) ∧
        t.getMem (slotAddress heap SLOT_FOUND) = BitVec.ofNat 64 0) ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  dsimp only
  let stopI := min (innerPos + 40) activeM
  have hs := (bkzBlockSlices cfg).b28; unfold blk28_w2InnerLoop at hs
  have ⟨p0, hs⟩ := hs.seq_cons_eq (next := 5516) (by unfold IDX_W2_INNER_LOOP; rw [len_loadWordAddrConst])
  have ⟨p1, hs⟩ := hs.seq_cons_eq (next := 5519) rfl
  have ⟨p2, hs⟩ := hs.seq_cons_eq (next := 5521) (by rw [len_gateLtu])
  have ⟨p3, _⟩ := hs.seq_cons_eq (next := 5531) rfl
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 8; decide
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions)
    (start := 5508) (by omega) .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0
    (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p0 s0 hpc h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_load_persist (cfg := cfg) (regions := regions)
    (idx := 5516) (j := 6) (by omega) .x21 (by decide) (by decide) p1.head s1 hpc1 (hreal0.of_mem_eq hm0) acc hr1_18
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 innerPos := hr2_21.trans hp6
  obtain ⟨s3, hc2, hpc3, hm2, hr3_23, hr3⟩ := ex_load_persist (cfg := cfg) (regions := regions)
    (idx := 5517) (j := 4) (by omega) .x23 (by decide) (by decide) p1.tail.head s2 hpc2
    (hreal0.of_mem_eq (hm1.trans hm0)) acc ((hr2 .x18 (by decide)).trans hr1_18)
  have h3_23 : s3.getReg .x23 = BitVec.ofNat 64 activeM := hr3_23.trans hp4
  have h3_21 := (hr3 .x21 (by decide)).trans h2_21
  have h3_29 := (hr3 .x29 (by decide)).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29))
  have h3_30 := (hr3 .x30 (by decide)).trans ((hr2 .x30 (by decide)).trans ((hr1 .x30 (by decide)).trans h30))
  obtain ⟨s4, hc3, hpc4, hm3, hr4_22, hr4⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
    (idx := 5518) (by omega) .x22 .x23 (by decide) (-1) p1.tail.tail.head s3 hpc3
  have h4_21 := (hr4 .x21 (by decide)).trans h3_21
  have h4_22 : s4.getReg .x22 = BitVec.ofNat 64 (activeM - 1) := by rw [hr4_22, h3_23]; exact bv_sub_one (by omega) (by omega)
  have h4_23 := (hr4 .x23 (by decide)).trans h3_23
  have h4_29 := (hr4 .x29 (by decide)).trans h3_29; have h4_30 := (hr4 .x30 (by decide)).trans h3_30
  obtain ⟨s5, g1, hc4, hg1, hpc5, hm4, hr5⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_W2_INNER_TOUR_END; omega) .x21 .x22 p2 s4 hpc4
  have hm05 : s5.mem = s0.mem := hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0)))
  have h5_21 := (hr5 .x21).trans h4_21; have h5_23 := (hr5 .x23).trans h4_23
  have h5_29 := (hr5 .x29).trans h4_29; have h5_30 := (hr5 .x30).trans h4_30
  by_cases hlt_m : innerPos < activeM - 1
  · have hlt : (s4.getReg .x21).toNat < (s4.getReg .x22).toNat := by
      rw [h4_21, h4_22, bv_toNat_small (by omega), bv_toNat_small (by omega)]; exact hlt_m
    rw [ite_eq_left hlt] at hg1 hpc5; subst hg1
    obtain ⟨s6, hc5, hpc6, hm5, hr6_24, hr6⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
      (idx := 5521) (by omega) .x24 .x0 (by decide) 40 p3.head s5 hpc5
    have h6_24 : s6.getReg .x24 = BitVec.ofNat 64 40 := by rw [hr6_24, getReg_x0]; decide
    obtain ⟨s7, hc6, hpc7, hm6, hr7_22, hr7⟩ := ex_add (whole := bkzImage cfg) (regions := regions)
      (idx := 5522) (by omega) .x22 .x21 .x24 (by decide) p3.tail.head s6 hpc6
    have h7_22 : s7.getReg .x22 = BitVec.ofNat 64 (innerPos + 40) := by
      rw [hr7_22, (hr6 .x21 (by decide)).trans h5_21, h6_24]; exact bv_add_nat
    have h7_21 := (hr7 .x21 (by decide)).trans ((hr6 .x21 (by decide)).trans h5_21)
    have h7_23 := (hr7 .x23 (by decide)).trans ((hr6 .x23 (by decide)).trans h5_23)
    have h7_29 := (hr7 .x29 (by decide)).trans ((hr6 .x29 (by decide)).trans h5_29)
    have h7_30 := (hr7 .x30 (by decide)).trans ((hr6 .x30 (by decide)).trans h5_30)
    obtain ⟨s8, bsM, hc7, hbsM, hpc8, hm7, hr8_22, hr8⟩ := ex_minClamp (whole := bkzImage cfg) (regions := regions)
      (start := 5523) (by omega) .x22 .x23 (by decide) (by omega) (by omega)
      p3.tail.tail.head p3.tail.tail.tail.head s7 hpc7 h7_22 h7_23
    have hm08 : s8.mem = s0.mem := hm7.trans (hm6.trans (hm5.trans hm05))
    obtain ⟨s9, hc8, hpc9, hreal9, hPos, hStop, hS, hF, hsl8, h9_29, h9_30⟩ :=
      ex_launchEnum6 (cfg := cfg) (regions := regions) (start := 5525) (by omega)
        (by omega) (by omega)
        p3.tail.tail.tail.tail s8 hpc8 ((hr8 .x29 (by decide)).trans h7_29)
        ((hr8 .x21 (by decide)).trans h7_21) hr8_22 (hreal0.of_mem_eq hm08) acc
    exact ⟨s9, _, (((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7).trans hc8,
      by omega, by rw [ite_eq_left hlt_m]; exact hpc9, hreal9.toBase, hreal9.wordVal,
      fun _ => ⟨hPos, hStop, hS, hF⟩, (SlotsBelowEq.of_mem_eq hm08).trans hsl8,
      h9_29, h9_30.trans ((hr8 .x30 (by decide)).trans h7_30)⟩
  · have hnot : ¬ ((s4.getReg .x21).toNat < (s4.getReg .x22).toNat) := by
      rw [h4_21, h4_22, bv_toNat_small (by omega), bv_toNat_small (by omega)]; exact hlt_m
    rw [ite_eq_right hnot] at hg1 hpc5; subst hg1
    exact ⟨s5, _, (((hc0.trans hc1).trans hc2).trans hc3).trans hc4, by omega,
      by rw [ite_eq_right hlt_m]; exact hpc5,
      CellHeap64.realizes_of_memory hBaseReal hm05, fun w hw => (congrFun hm05 _).trans (hWords w hw),
      fun h => absurd h hlt_m, SlotsBelowEq.of_mem_eq hm05, h5_29, h5_30⟩

/-- Block 29 (`w2_inner_resume`, `5531..5671`): checks BOTH `D[activeM] < savedDm` and
`D[outerPos] < savedDp`. If either dropped, resets `(innerTour, innerPos, innerChanged) := (0, outerPos, 0)`;
otherwise advances `innerPos := innerPos + 1`. -/
theorem blk29_w2InnerResume_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k outerPos activeM innerPos : Nat}
    (hcfg : cfg.valid) (hβ2 : 2 ≤ cfg.beta) (hpm : outerPos < activeM) (hmk : activeM ≤ k)
    (hk1024 : k ≤ cfg.maxDim) (hip : innerPos < 2 ^ 33)
    {baseCells : Cell → Int} {words : BkzWord → Word} {savedDm savedDp : Int}
    (hp2 : words ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 outerPos)
    (hp4 : words ⟨.persist, PERSIST_INNER_M⟩ = BitVec.ofNat 64 activeM)
    (hp6 : words ⟨.persist, PERSIST_INNER_POS⟩ = BitVec.ofNat 64 innerPos)
    (hDm_lt : (baseCells ⟨.determinant, activeM⟩).natAbs < 2 ^ (32 * detLimbBound cfg))
    (hDp_lt : (baseCells ⟨.determinant, outerPos⟩).natAbs < 2 ^ (32 * detLimbBound cfg))
    (hSm_lt : savedDm.natAbs < 2 ^ (32 * detLimbBound cfg))
    (hSp_lt : savedDp.natAbs < 2 ^ (32 * detLimbBound cfg))
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_INNER_RESUME)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap) (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (hSavedM : Digit32Cell.Valid s0 ((AnyCell.bkz ⟨.bkzC, 0⟩).pointer cfg heap) cfg.capC ∧
               Digit32Cell.value s0 ((AnyCell.bkz ⟨.bkzC, 0⟩).pointer cfg heap) = savedDm)
    (hSavedP : Digit32Cell.Valid s0 ((AnyCell.bkz ⟨.bkzC, 1⟩).pointer cfg heap) cfg.capC ∧
               Digit32Cell.value s0 ((AnyCell.bkz ⟨.bkzC, 1⟩).pointer cfg heap) = savedDp)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    let dropped : Bool := decide (baseCells ⟨.determinant, activeM⟩ < savedDm) ||
                          decide (baseCells ⟨.determinant, outerPos⟩ < savedDp)
    ∃ (t : State) (bs cy : Nat) (baseCells' : Cell → Int) (words' : BkzWord → Word),
      Cps (bkzImage cfg) regions s0 t bs cy ∧
      bs ≤ 52 * detLimbBound cfg + 400 ∧ cy ≤ 52 * detLimbBound cfg + 400 ∧
      t.pc = pcAt IDX_W2_INNER_LOOP ∧
      CellHeap64.Realizes t heap baseCells' ∧
      (∀ c : Cell, c.kind ≠ .wide → baseCells' c = baseCells c) ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words' w) ∧
      (∀ i < 5, words' ⟨.persist, i⟩ = words ⟨.persist, i⟩) ∧
      (dropped = true →
        words' ⟨.persist, PERSIST_INNER_TOUR⟩ = BitVec.ofNat 64 0 ∧
        words' ⟨.persist, PERSIST_INNER_POS⟩ = BitVec.ofNat 64 outerPos ∧
        words' ⟨.persist, PERSIST_INNER_CHANGED⟩ = BitVec.ofNat 64 0) ∧
      (dropped = false →
        words' ⟨.persist, PERSIST_INNER_TOUR⟩ = words ⟨.persist, PERSIST_INNER_TOUR⟩ ∧
        words' ⟨.persist, PERSIST_INNER_POS⟩ = BitVec.ofNat 64 (innerPos + 1) ∧
        words' ⟨.persist, PERSIST_INNER_CHANGED⟩ = words ⟨.persist, PERSIST_INNER_CHANGED⟩) ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  dsimp only
  let dropM : Bool := decide (baseCells ⟨.determinant, activeM⟩ < savedDm)
  let dropP : Bool := decide (baseCells ⟨.determinant, outerPos⟩ < savedDp)
  let dropped : Bool := dropM || dropP
  have hs := (bkzBlockSlices cfg).b29; unfold blk29_w2InnerResume at hs
  have ⟨p0, hs⟩ := hs.seq_cons_eq (next := 5539) (by unfold IDX_W2_INNER_RESUME; rw [len_loadWordAddrConst])
  have ⟨p1, hs⟩ := hs.seq_cons_eq (next := 5540) rfl
  have ⟨p2, hs⟩ := hs.seq_cons_eq (next := 5555) (by rw [len_loadCellPtrReg])
  have ⟨p3, hs⟩ := hs.seq_cons_eq (next := 5563) (by rw [len_loadCellPtrConst])
  have ⟨p4, hs⟩ := hs.seq_cons_eq (next := 5571) (by rw [len_loadCellPtrConst])
  have ⟨p5, hs⟩ := hs.seq_cons_eq (next := 5572) rfl
  have ⟨p6, hs⟩ := hs.seq_cons_eq (next := 5580) (by rw [len_loadCellPtrConst])
  have ⟨p7, hs⟩ := hs.seq_cons_eq (next := 5587) (by rw [len_isNegativeX20])
  have ⟨p8, hs⟩ := hs.seq_cons_eq (next := 5589) (by rw [len_gateEq])
  have ⟨p9, hs⟩ := hs.seq_cons_eq (next := 5597) (by rw [len_loadWordAddrConst])
  have ⟨p10, hs⟩ := hs.seq_cons_eq (next := 5598) rfl
  have ⟨p11, hs⟩ := hs.seq_cons_eq (next := 5613) (by rw [len_loadCellPtrReg])
  have ⟨p12, hs⟩ := hs.seq_cons_eq (next := 5621) (by rw [len_loadCellPtrConst])
  have ⟨p13, hs⟩ := hs.seq_cons_eq (next := 5629) (by rw [len_loadCellPtrConst])
  have ⟨p14, hs⟩ := hs.seq_cons_eq (next := 5630) rfl
  have ⟨p15, hs⟩ := hs.seq_cons_eq (next := 5638) (by rw [len_loadCellPtrConst])
  have ⟨p16, hs⟩ := hs.seq_cons_eq (next := 5645) (by rw [len_isNegativeX20])
  have ⟨p17, hs⟩ := hs.seq_cons_eq (next := 5647) (by rw [len_gateEq])
  have ⟨p18, hs⟩ := hs.seq_cons_eq (next := 5655) (by rw [len_loadWordAddrConst])
  have ⟨p19, hs⟩ := hs.seq_cons_eq (next := 5659) rfl
  have ⟨p20, hs⟩ := hs.seq_cons_eq (next := 5667) (by rw [len_loadWordAddrConst])
  have ⟨p21, _⟩ := hs.seq_cons_eq (next := 5672) rfl
  let live0 : BkzCell → Prop := fun x => x = ⟨.bkzC, 0⟩ ∨ x = ⟨.bkzC, 1⟩
  let cells0 : AnyCell → Int := fun
    | .base c => baseCells c
    | .bkz bc => if bc = ⟨.bkzC, 0⟩ then savedDm else savedDp
  have hreal0 : RealizesLive cfg s0 heap live0 cells0 words := by
    refine ⟨fun ac hp hl => ?_, hWords⟩
    cases ac with
    | base c => exact hBaseReal c hp
    | bkz bc =>
      rcases hl with rfl | rfl
      · simpa [cells0, AnyCell.capacity, BkzCellKind.capacity] using hSavedM
      · simpa [cells0, AnyCell.capacity, BkzCellKind.capacity] using hSavedP
  have hmax1024 : cfg.maxDim ≤ 1024 := hcfg.2.1
  have hL_le : detLimbBound cfg ≤ 35137 := detLimbBound_le_35137 hmax1024
  have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 8; decide
  have hC0_p : (BkzCell.mk .bkzC 0).placed cfg := by show 0 < cfg.beta; omega
  have hC1_p : (BkzCell.mk .bkzC 1).placed cfg := by show 1 < cfg.beta; omega
  have hDm_p : (AnyCell.base ⟨.determinant, activeM⟩).placed cfg := by show activeM < 1025; omega
  have hDp_p : (AnyCell.base ⟨.determinant, outerPos⟩).placed cfg := by show outerPos < 1025; omega
  have hW0_p : (AnyCell.base ⟨.wide, 0⟩).placed cfg := by show 0 < 4; decide
  -- Helper tail for IDX_W2_INNER_RESET (5659..5671)
  have hreset_tail : ∀ (sr : State) (br : Cell → Int),
      sr.pc = pcAt IDX_W2_INNER_RESET →
      sr.getReg .x29 = BitVec.ofNat 64 heap → sr.getReg .x30 = BitVec.ofNat 64 k →
      CellHeap64.Realizes sr heap br →
      (∀ w : BkzWord, w.placed cfg → sr.getMem (w.address cfg heap) = words w) →
      ∃ (tr : State) (wr : BkzWord → Word), Cps (bkzImage cfg) regions sr tr 13 13 ∧
        tr.pc = pcAt IDX_W2_INNER_LOOP ∧
        CellHeap64.Realizes tr heap br ∧
        (∀ w : BkzWord, w.placed cfg → tr.getMem (w.address cfg heap) = wr w) ∧
        (∀ i < 5, wr ⟨.persist, i⟩ = words ⟨.persist, i⟩) ∧
        wr ⟨.persist, PERSIST_INNER_TOUR⟩ = BitVec.ofNat 64 0 ∧
        wr ⟨.persist, PERSIST_INNER_POS⟩ = BitVec.ofNat 64 outerPos ∧
        wr ⟨.persist, PERSIST_INNER_CHANGED⟩ = BitVec.ofNat 64 0 ∧
        SlotsBelowEq heap 48 sr tr ∧
        tr.getReg .x29 = BitVec.ofNat 64 heap ∧ tr.getReg .x30 = BitVec.ofNat 64 k := by
    intro sr br hpcR h29R h30R hRealR hWR
    let cr : AnyCell → Int := fun | .base c => br c | .bkz _ => 0
    have hrr : RealizesLive cfg sr heap (fun _ => False) cr words :=
      ⟨fun ac hp hl => by cases ac with | base c => exact hRealR c hp | bkz _ => exact False.elim hl, hWR⟩
    obtain ⟨r1, hcR0, hpcR1, hmR0, hrR1_18, hrR1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions)
      (start := 5659) (by omega) .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0
      (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p20 sr hpcR h29R
    obtain ⟨r2, hcR1, hpcR2, hmR1, hrR2_21, hrR2⟩ := ex_load_persist (cfg := cfg) (regions := regions)
      (idx := 5667) (j := 2) (by omega) .x21 (by decide) (by decide) p21.head r1 hpcR1 (hrr.of_mem_eq hmR0) acc hrR1_18
    have hr2_21 : r2.getReg .x21 = BitVec.ofNat 64 outerPos := hrR2_21.trans hp2
    have hr2_18 := (hrR2 .x18 (by decide)).trans hrR1_18
    obtain ⟨r3, hcR2, hpcR3, hrealR3, hcfR3, hrR3⟩ := ex_store_persist (cfg := cfg) (regions := regions)
      (idx := 5668) (j := 5) (by omega) .x0 (by decide) p21.tail.head r2 hpcR2 (hrr.of_mem_eq (hmR1.trans hmR0)) acc hr2_18
    obtain ⟨r4, hcR3, hpcR4, hrealR4, hcfR4, hrR4⟩ := ex_store_persist (cfg := cfg) (regions := regions)
      (idx := 5669) (j := 6) (by omega) .x21 (by decide) p21.tail.tail.head r3 hpcR3 hrealR3 acc ((hrR3 .x18).trans hr2_18)
    obtain ⟨r5, hcR4, hpcR5, hrealR5, hcfR5, hrR5⟩ := ex_store_persist (cfg := cfg) (regions := regions)
      (idx := 5670) (j := 7) (by omega) .x0 (by decide) p21.tail.tail.tail.head r4 hpcR4 hrealR4 acc
      ((hrR4 .x18).trans ((hrR3 .x18).trans hr2_18))
    obtain ⟨r6, hcR5, hpcR6, hmR5, hrR6⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
      (cur := 5671) (tgt := IDX_W2_INNER_LOOP) (by omega) (by unfold IDX_W2_INNER_LOOP; omega)
      p21.tail.tail.tail.tail.head r5 hpcR5
    have hrealR6 := hrealR5.of_mem_eq hmR5
    have hslR : SlotsBelowEq heap 48 sr r6 :=
      ((((SlotsBelowEq.of_mem_eq (hmR1.trans hmR0)).trans (SlotsBelowEq.of_controlFrame (by omega) hcfR3)).trans
        (SlotsBelowEq.of_controlFrame (by omega) hcfR4)).trans
        (SlotsBelowEq.of_controlFrame (by omega) hcfR5)).trans (SlotsBelowEq.of_mem_eq hmR5)
    refine ⟨r6, _, ((((hcR0.trans hcR1).trans hcR2).trans hcR3).trans hcR4).trans hcR5,
      hpcR6, hrealR6.toBase, hrealR6.wordVal, ?_,
      by simp [updateMap, PERSIST_INNER_TOUR, getReg_x0],
      by simp [updateMap, PERSIST_INNER_POS, (hrR3 .x21).trans hr2_21],
      by simp [updateMap, PERSIST_INNER_CHANGED, getReg_x0], hslR,
      (hrR6 .x29).trans ((hrR5 .x29).trans ((hrR4 .x29).trans ((hrR3 .x29).trans ((hrR2 .x29 (by decide)).trans ((hrR1 .x29 (by decide)).trans h29R))))),
      (hrR6 .x30).trans ((hrR5 .x30).trans ((hrR4 .x30).trans ((hrR3 .x30).trans ((hrR2 .x30 (by decide)).trans ((hrR1 .x30 (by decide)).trans h30R)))))⟩
    intro i hi
    have hne5 : (⟨.persist, i⟩ : BkzWord) ≠ ⟨.persist, 5⟩ := by intro h; cases h; omega
    have hne6 : (⟨.persist, i⟩ : BkzWord) ≠ ⟨.persist, 6⟩ := by intro h; cases h; omega
    have hne7 : (⟨.persist, i⟩ : BkzWord) ≠ ⟨.persist, 7⟩ := by intro h; cases h; omega
    simp [updateMap, hne5, hne6, hne7]
  -- Check 1: D[activeM] - bkzC[0]
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions)
    (start := 5531) (by omega) .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0
    (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p0 s0 hpc h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_load_persist (cfg := cfg) (regions := regions)
    (idx := 5539) (j := 4) (by omega) .x21 (by decide) (by decide) p1.head s1 hpc1 (hreal0.of_mem_eq hm0) acc hr1_18
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 activeM := hr2_21.trans hp4
  have h2_29 := (hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29)
  have h2_30 := (hr2 .x30 (by decide)).trans ((hr1 .x30 (by decide)).trans h30)
  obtain ⟨s3, hc2, hpc3, hm2, hr3_18, hr3⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions)
    (start := 5540) (by omega) .x18 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (by decide) (by decide) p2 s2 hpc2 h2_29 h2_21
  have h3_29 := (hr3 .x29 (by decide) (by decide)).trans h2_29
  have h3_30 := (hr3 .x30 (by decide) (by decide)).trans h2_30
  obtain ⟨s4, hc3, hpc4, hm3, hr4_19, hr4⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions)
    (start := 5555) (by omega) .x19 (by decide) (by decide) (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg) 0
    (bkzCell_const_lt cfg hcfg ⟨.bkzC, 0⟩ hC0_p) p3 s3 hpc3 h3_29
  have h4_29 := (hr4 .x29 (by decide)).trans h3_29; have h4_30 := (hr4 .x30 (by decide)).trans h3_30
  obtain ⟨s5, hc4, hpc5, hm4, hr5_20, hr5⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions)
    (start := 5563) (by omega) .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0
    (by decide) p4 s4 hpc4 h4_29
  have hm05 : s5.mem = s0.mem := hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0)))
  have hreal5 := hreal0.of_mem_eq hm05
  have h5_29 := (hr5 .x29 (by decide)).trans h4_29; have h5_30 := (hr5 .x30 (by decide)).trans h4_30
  have h5_18 : s5.getReg .x18 = (AnyCell.base ⟨.determinant, activeM⟩).pointer cfg heap :=
    (hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans hr3_18)
  have h5_19 : s5.getReg .x19 = (AnyCell.bkz ⟨.bkzC, 0⟩).pointer cfg heap := by
    rw [(hr5 .x19 (by decide)).trans hr4_19]
    unfold AnyCell.pointer BkzCell.pointer BkzCell.offset BkzCellKind.base BkzCellKind.stride; rfl
  have h5_20 : s5.getReg .x20 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := hr5_20
  have hLenDm := hreal5.usedLength_le (ac := .base ⟨.determinant, activeM⟩) hDm_p trivial (detLimbBound_pos cfg) hDm_lt
  have hLenSm := hreal5.usedLength_le (ac := .bkz ⟨.bkzC, 0⟩) hC0_p (Or.inl rfl) (detLimbBound_pos cfg) (by simpa [cells0] using hSm_lt)
  obtain ⟨s6, cySub1, hSub1, hcySub1⟩ := call_add_sub_live true (by omega) p5.head s5 hpc5 hreal5 acc
    (.base ⟨.determinant, activeM⟩) (.bkz ⟨.bkzC, 0⟩) (.base ⟨.wide, 0⟩)
    hDm_p trivial hC0_p (Or.inl rfl) hW0_p (by intro h; cases h) (by intro h; cases h) h5_18 h5_19 h5_20
    (Digit32Cell.usedLength s5 ((AnyCell.base ⟨.determinant, activeM⟩).pointer cfg heap))
    (Digit32Cell.usedLength s5 ((AnyCell.bkz ⟨.bkzC, 0⟩).pointer cfg heap)) rfl rfl
    (by change _ ≤ 18022400; omega)
  have h6_29 := (hSub1.registers .x29 (Or.inl rfl)).trans h5_29; have h6_30 := (hSub1.registers .x30 (Or.inr rfl)).trans h5_30
  obtain ⟨s7, hc6, hpc7, hm6, hr7_20, hr7⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions)
    (start := 5572) (by omega) .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0
    (by decide) p6 s6 hSub1.pc h6_29
  have h7_20 : s7.getReg .x20 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := hr7_20
  obtain ⟨s8, hc7, hpc8, hm7, hr8_2, hr8⟩ := ex_isNegativeX20_live (cfg := cfg) (regions := regions)
    (start := 5580) (by omega) p7 s7 hpc7 (hSub1.realizes.of_mem_eq hm6) acc (.base ⟨.wide, 0⟩) hW0_p trivial h7_20
  obtain ⟨s9, g1, hc8, hg1, hpc9, hm8, hr9⟩ := gateEq_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_W2_INNER_RESET; omega) .x2 .x0 p8 s8 hpc8
  have hm69 : s9.mem = s6.mem := hm8.trans (hm7.trans hm6)
  have hreal9 := hSub1.realizes.of_mem_eq hm69
  have h9_29 := (hr9 .x29).trans ((hr8 .x29 (by decide)).trans ((hr7 .x29 (by decide)).trans h6_29))
  have h9_30 := (hr9 .x30).trans ((hr8 .x30 (by decide)).trans ((hr7 .x30 (by decide)).trans h6_30))
  have hsl09 : SlotsBelowEq heap 48 s0 s9 :=
    ((SlotsBelowEq.of_mem_eq hm05).trans (SlotsBelowEq.of_controlFrame (by omega) hSub1.controls)).trans (SlotsBelowEq.of_mem_eq hm69)
  have h8_2 : s8.getReg .x2 = if baseCells ⟨.determinant, activeM⟩ < savedDm then 1 else 0 := by
    rw [hr8_2]; simp [updateMap, cells0, sub_lt_zero]
  by_cases hdm_lt : baseCells ⟨.determinant, activeM⟩ < savedDm
  · have hne : s8.getReg .x2 ≠ s8.getReg .x0 := by rw [h8_2, if_pos hdm_lt, getReg_x0]; decide
    rw [ite_eq_right hne] at hg1 hpc9
    subst hg1
    obtain ⟨tr, wr, hcR, hpcR, hRealR, hWR, hP04, hP5, hP6, hP7, hslR, hr29, hr30⟩ :=
      hreset_tail s9 _ hpc9 h9_29 h9_30 hreal9.toBase hreal9.wordVal
    refine ⟨tr, _, _, _, wr,
      (((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hSub1.execution).trans hc6).trans hc7).trans hc8 |>.trans hcR,
      by omega, by omega, hpcR, hRealR, fun c hc => by simp [updateMap, cells0, show c ≠ ⟨.wide, 0⟩ from fun h => hc (by rw [h])],
      hWR, hP04, fun _ => ⟨hP5, hP6, hP7⟩, fun h => by simp [hdm_lt] at h, hsl09.trans hslR, hr29, hr30⟩
  · have heq : s8.getReg .x2 = s8.getReg .x0 := by rw [h8_2, if_neg hdm_lt, getReg_x0]; rfl
    rw [ite_eq_left heq] at hg1 hpc9; subst hg1
    -- Check 2: D[outerPos] - bkzC[1]
    obtain ⟨s10, hc9, hpc10, hm9, hr10_18, hr10⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions)
      (start := 5589) (by omega) .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0
      (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p9 s9 hpc9 h9_29
    obtain ⟨s11, hc10, hpc11, hm10, hr11_21, hr11⟩ := ex_load_persist (cfg := cfg) (regions := regions)
      (idx := 5597) (j := 2) (by omega) .x21 (by decide) (by decide) p10.head s10 hpc10 (hreal9.of_mem_eq hm9) acc hr10_18
    have h11_21 : s11.getReg .x21 = BitVec.ofNat 64 outerPos := hr11_21.trans hp2
    have h11_29 := (hr11 .x29 (by decide)).trans ((hr10 .x29 (by decide)).trans h9_29)
    have h11_30 := (hr11 .x30 (by decide)).trans ((hr10 .x30 (by decide)).trans h9_30)
    obtain ⟨s12, hc11, hpc12, hm11, hr12_18, hr12⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions)
      (start := 5598) (by omega) .x18 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
      Kind.determinant.base Kind.determinant.stride (by decide) (by decide) p11 s11 hpc11 h11_29 h11_21
    have h12_29 := (hr12 .x29 (by decide) (by decide)).trans h11_29
    have h12_30 := (hr12 .x30 (by decide) (by decide)).trans h11_30
    obtain ⟨s13, hc12, hpc13, hm12, hr13_19, hr13⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions)
      (start := 5613) (by omega) .x19 (by decide) (by decide) (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg) 1
      (bkzCell_const_lt cfg hcfg ⟨.bkzC, 1⟩ hC1_p) p12 s12 hpc12 h12_29
    have h13_29 := (hr13 .x29 (by decide)).trans h12_29; have h13_30 := (hr13 .x30 (by decide)).trans h12_30
    obtain ⟨s14, hc13, hpc14, hm13, hr14_20, hr14⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions)
      (start := 5621) (by omega) .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0
      (by decide) p13 s13 hpc13 h13_29
    have hm9_14 : s14.mem = s9.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans hm9)))
    have hreal14 := hreal9.of_mem_eq hm9_14
    have h14_29 := (hr14 .x29 (by decide)).trans h13_29; have h14_30 := (hr14 .x30 (by decide)).trans h13_30
    have h14_18 : s14.getReg .x18 = (AnyCell.base ⟨.determinant, outerPos⟩).pointer cfg heap :=
      (hr14 .x18 (by decide)).trans ((hr13 .x18 (by decide)).trans hr12_18)
    have h14_19 : s14.getReg .x19 = (AnyCell.bkz ⟨.bkzC, 1⟩).pointer cfg heap := by
      rw [(hr14 .x19 (by decide)).trans hr13_19]
      unfold AnyCell.pointer BkzCell.pointer BkzCell.offset BkzCellKind.base BkzCellKind.stride; rfl
    have h14_20 : s14.getReg .x20 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := hr14_20
    have hLenDp := hreal14.usedLength_le (ac := .base ⟨.determinant, outerPos⟩) hDp_p trivial (detLimbBound_pos cfg)
      (by simp [updateMap, cells0]; exact hDp_lt)
    have hLenSp := hreal14.usedLength_le (ac := .bkz ⟨.bkzC, 1⟩) hC1_p (Or.inr rfl) (detLimbBound_pos cfg)
      (by simp [updateMap, cells0]; exact hSp_lt)
    obtain ⟨s15, cySub2, hSub2, hcySub2⟩ := call_add_sub_live true (by omega) p14.head s14 hpc14 hreal14 acc
      (.base ⟨.determinant, outerPos⟩) (.bkz ⟨.bkzC, 1⟩) (.base ⟨.wide, 0⟩)
      hDp_p trivial hC1_p (Or.inr rfl) hW0_p (by intro h; cases h) (by intro h; cases h) h14_18 h14_19 h14_20
      (Digit32Cell.usedLength s14 ((AnyCell.base ⟨.determinant, outerPos⟩).pointer cfg heap))
      (Digit32Cell.usedLength s14 ((AnyCell.bkz ⟨.bkzC, 1⟩).pointer cfg heap)) rfl rfl
      (by change _ ≤ 18022400; omega)
    have h15_29 := (hSub2.registers .x29 (Or.inl rfl)).trans h14_29; have h15_30 := (hSub2.registers .x30 (Or.inr rfl)).trans h14_30
    obtain ⟨s16, hc15, hpc16, hm15, hr16_20, hr16⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions)
      (start := 5630) (by omega) .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0
      (by decide) p15 s15 hSub2.pc h15_29
    have h16_20 : s16.getReg .x20 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := hr16_20
    obtain ⟨s17, hc16, hpc17, hm16, hr17_2, hr17⟩ := ex_isNegativeX20_live (cfg := cfg) (regions := regions)
      (start := 5638) (by omega) p16 s16 hpc16 (hSub2.realizes.of_mem_eq hm15) acc (.base ⟨.wide, 0⟩) hW0_p trivial h16_20
    obtain ⟨s18, g2, hc17, hg2, hpc18, hm17, hr18⟩ := gateEq_at (whole := bkzImage cfg) (regions := regions)
      (by omega) (by unfold IDX_W2_INNER_RESET; omega) .x2 .x0 p17 s17 hpc17
    have hm15_18 : s18.mem = s15.mem := hm17.trans (hm16.trans hm15)
    have hreal18 := hSub2.realizes.of_mem_eq hm15_18
    have h18_29 := (hr18 .x29).trans ((hr17 .x29 (by decide)).trans ((hr16 .x29 (by decide)).trans h15_29))
    have h18_30 := (hr18 .x30).trans ((hr17 .x30 (by decide)).trans ((hr16 .x30 (by decide)).trans h15_30))
    have hsl0_18 : SlotsBelowEq heap 48 s0 s18 :=
      ((hsl09.trans (SlotsBelowEq.of_mem_eq hm9_14)).trans (SlotsBelowEq.of_controlFrame (by omega) hSub2.controls)).trans
        (SlotsBelowEq.of_mem_eq hm15_18)
    have h17_2 : s17.getReg .x2 = if baseCells ⟨.determinant, outerPos⟩ < savedDp then 1 else 0 := by
      rw [hr17_2]; simp [updateMap, cells0, sub_lt_zero]
    have hCps0_18 := (((((((((((((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hSub1.execution).trans hc6).trans hc7).trans hc8).trans hc9).trans hc10).trans hc11).trans hc12).trans hc13).trans hSub2.execution).trans hc15).trans hc16).trans hc17)
    by_cases hdp_lt : baseCells ⟨.determinant, outerPos⟩ < savedDp
    · have hne2 : s17.getReg .x2 ≠ s17.getReg .x0 := by rw [h17_2, if_pos hdp_lt, getReg_x0]; decide
      rw [ite_eq_right hne2] at hg2 hpc18; subst hg2
      obtain ⟨tr, wr, hcR, hpcR, hRealR, hWR, hP04, hP5, hP6, hP7, hslR, hr29, hr30⟩ :=
        hreset_tail s18 _ hpc18 h18_29 h18_30 hreal18.toBase hreal18.wordVal
      refine ⟨tr, _, _, _, wr, hCps0_18.trans hcR, by omega, by omega, hpcR, hRealR,
        fun c hc => by simp [updateMap, cells0, show c ≠ ⟨.wide, 0⟩ from fun h => hc (by rw [h])],
        hWR, hP04, fun _ => ⟨hP5, hP6, hP7⟩, fun h => by simp [hdp_lt] at h, hsl0_18.trans hslR, hr29, hr30⟩
    · have heq2 : s17.getReg .x2 = s17.getReg .x0 := by rw [h17_2, if_neg hdp_lt, getReg_x0]; rfl
      rw [ite_eq_left heq2] at hg2 hpc18; subst hg2
      obtain ⟨s19, hc18, hpc19, hm18, hr19_18, hr19⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions)
        (start := 5647) (by omega) .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0
        (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p18 s18 hpc18 h18_29
      obtain ⟨s20, hc19, hpc20, hm19, hr20_21, hr20⟩ := ex_load_persist (cfg := cfg) (regions := regions)
        (idx := 5655) (j := 6) (by omega) .x21 (by decide) (by decide) p19.head s19 hpc19 (hreal18.of_mem_eq hm18) acc hr19_18
      obtain ⟨s21, hc20, hpc21, hm20, hr21_21, hr21⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
        (idx := 5656) (by omega) .x21 .x21 (by decide) 1 p19.tail.head s20 hpc20
      have h21_21 : s21.getReg .x21 = BitVec.ofNat 64 (innerPos + 1) := by rw [hr21_21, hr20_21.trans hp6]; exact bv_add_one
      have h21_18 := (hr21 .x18 (by decide)).trans ((hr20 .x18 (by decide)).trans hr19_18)
      obtain ⟨s22, hc21, hpc22, hreal22, hcf22, hr22⟩ := ex_store_persist (cfg := cfg) (regions := regions)
        (idx := 5657) (j := 6) (by omega) .x21 (by decide) p19.tail.tail.head s21 hpc21
        (hreal18.of_mem_eq (hm20.trans (hm19.trans hm18))) acc h21_18
      obtain ⟨s23, hc22, hpc23, hm22, hr23⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
        (cur := 5658) (tgt := IDX_W2_INNER_LOOP) (by omega) (by unfold IDX_W2_INNER_LOOP; omega)
        p19.tail.tail.tail.head s22 hpc22
      have hreal23 := hreal22.of_mem_eq hm22
      refine ⟨s23, _, _, _, _, ((((hCps0_18.trans hc18).trans hc19).trans hc20).trans hc21).trans hc22,
        by omega, by omega, hpc23, hreal23.toBase,
        fun c hc => by simp [updateMap, cells0, show c ≠ ⟨.wide, 0⟩ from fun h => hc (by rw [h])],
        hreal23.wordVal,
        fun i hi => by have hne6 : (⟨.persist, i⟩ : BkzWord) ≠ ⟨.persist, 6⟩ := (by intro h; cases h; omega); simp [updateMap, hne6],
        fun h => by simp [hdm_lt, hdp_lt] at h,
        fun _ => ⟨by simp [updateMap, PERSIST_INNER_TOUR], by simp [updateMap, PERSIST_INNER_POS, h21_21],
                  by simp [updateMap, PERSIST_INNER_CHANGED]⟩,
        ((hsl0_18.trans (SlotsBelowEq.of_mem_eq (hm20.trans (hm19.trans hm18)))).trans
          (SlotsBelowEq.of_controlFrame (by omega) hcf22)).trans (SlotsBelowEq.of_mem_eq hm22),
        (hr23 .x29).trans ((hr22 .x29).trans ((hr21 .x29 (by decide)).trans ((hr20 .x29 (by decide)).trans ((hr19 .x29 (by decide)).trans h18_29)))),
        (hr23 .x30).trans ((hr22 .x30).trans ((hr21 .x30 (by decide)).trans ((hr20 .x30 (by decide)).trans ((hr19 .x30 (by decide)).trans h18_30))))⟩

/-- Block 30 (`w2_inner_tour_end`, `5672..5692`): advances `innerTour`; exits to `IDX_W2_TRIM_CHECK` if
`innerChanged = false ∨ 4 ≤ innerTour + 1`, else resets `innerPos := outerPos, innerChanged := 0` and loops. -/
theorem blk30_w2InnerTourEnd_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k outerPos innerTour : Nat} (innerChanged : Bool)
    (hcfg : cfg.valid) (htour_lt : innerTour < 2 ^ 33)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (hp2 : words ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 outerPos)
    (hp5 : words ⟨.persist, PERSIST_INNER_TOUR⟩ = BitVec.ofNat 64 innerTour)
    (hp7 : words ⟨.persist, PERSIST_INNER_CHANGED⟩ = BitVec.ofNat 64 (if innerChanged then 1 else 0))
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_INNER_TOUR_END)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap) (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    let cont : Bool := innerChanged && decide (innerTour + 1 < 4)
    ∃ (t : State) (bs : Nat) (words' : BkzWord → Word),
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 25 ∧
      t.pc = pcAt (if cont then IDX_W2_INNER_LOOP else IDX_W2_TRIM_CHECK) ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words' w) ∧
      (∀ i < 5, words' ⟨.persist, i⟩ = words ⟨.persist, i⟩) ∧
      words' ⟨.persist, PERSIST_INNER_TOUR⟩ = BitVec.ofNat 64 (innerTour + 1) ∧
      (cont = true →
        words' ⟨.persist, PERSIST_INNER_POS⟩ = BitVec.ofNat 64 outerPos ∧
        words' ⟨.persist, PERSIST_INNER_CHANGED⟩ = BitVec.ofNat 64 0) ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  dsimp only
  let cont : Bool := innerChanged && decide (innerTour + 1 < 4)
  have hs := (bkzBlockSlices cfg).b30; unfold blk30_w2InnerTourEnd at hs
  have ⟨p0, hs⟩ := hs.seq_cons_eq (next := 5680) (by unfold IDX_W2_INNER_TOUR_END; rw [len_loadWordAddrConst])
  have ⟨p1, hs⟩ := hs.seq_cons_eq (next := 5684) rfl
  have ⟨p2, hs⟩ := hs.seq_cons_eq (next := 5686) (by rw [len_gateNe])
  have ⟨p3, hs⟩ := hs.seq_cons_eq (next := 5687) rfl
  have ⟨p4, hs⟩ := hs.seq_cons_eq (next := 5689) (by rw [len_gateLtu])
  have ⟨p5, _⟩ := hs.seq_cons_eq (next := 5693) rfl
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 8; decide
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions)
    (start := 5672) (by omega) .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0
    (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p0 s0 hpc h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_load_persist (cfg := cfg) (regions := regions)
    (idx := 5680) (j := 5) (by omega) .x21 (by decide) (by decide) p1.head s1 hpc1 (hreal0.of_mem_eq hm0) acc hr1_18
  obtain ⟨s3, hc2, hpc3, hm2, hr3_21, hr3⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
    (idx := 5681) (by omega) .x21 .x21 (by decide) 1 p1.tail.head s2 hpc2
  have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 (innerTour + 1) := by rw [hr3_21, hr2_21.trans hp5]; exact bv_add_one
  have h3_18 := (hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans hr1_18)
  have h3_29 := (hr3 .x29 (by decide)).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29))
  have h3_30 := (hr3 .x30 (by decide)).trans ((hr2 .x30 (by decide)).trans ((hr1 .x30 (by decide)).trans h30))
  obtain ⟨s4, hc3, hpc4, hreal4, hcf4, hr4⟩ := ex_store_persist (cfg := cfg) (regions := regions)
    (idx := 5682) (j := 5) (by omega) .x21 (by decide) p1.tail.tail.head s3 hpc3
    (hreal0.of_mem_eq (hm2.trans (hm1.trans hm0))) acc h3_18
  obtain ⟨s5, hc4, hpc5, hm4, hr5_22, hr5⟩ := ex_load_persist (cfg := cfg) (regions := regions)
    (idx := 5683) (j := 7) (by omega) .x22 (by decide) (by decide) p1.tail.tail.tail.head s4 hpc4 hreal4 acc ((hr4 .x18).trans h3_18)
  have h5_22 : s5.getReg .x22 = BitVec.ofNat 64 (if innerChanged then 1 else 0) := by
    rw [hr5_22]; simp [updateMap]; simpa [PERSIST_INNER_CHANGED] using hp7
  obtain ⟨s6, g1, hc5, hg1, hpc6, hm5, hr6⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_W2_TRIM_CHECK; omega) .x22 .x0 p2 s5 hpc5
  have hreal6 := hreal4.of_mem_eq (hm5.trans hm4)
  have h6_18 := (hr6 .x18).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18).trans h3_18))
  have h6_21 := (hr6 .x21).trans ((hr5 .x21 (by decide)).trans ((hr4 .x21).trans h3_21))
  have h6_29 := (hr6 .x29).trans ((hr5 .x29 (by decide)).trans ((hr4 .x29).trans h3_29))
  have h6_30 := (hr6 .x30).trans ((hr5 .x30 (by decide)).trans ((hr4 .x30).trans h3_30))
  have hsl06 : SlotsBelowEq heap 48 s0 s6 :=
    ((SlotsBelowEq.of_mem_eq (hm2.trans (hm1.trans hm0))).trans (SlotsBelowEq.of_controlFrame (by omega) hcf4)).trans
      (SlotsBelowEq.of_mem_eq (hm5.trans hm4))
  cases innerChanged with
  | false =>
    have heq : s5.getReg .x22 = s5.getReg .x0 := by rw [h5_22, getReg_x0]; rfl
    simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte] at hg1 hpc6; subst hg1
    refine ⟨s6, _, _, ((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5, by omega,
      by simp; exact hpc6, hreal6.toBase, hreal6.wordVal,
      fun i hi => by have hne : (⟨.persist, i⟩ : BkzWord) ≠ ⟨.persist, 5⟩ := (by intro h; cases h; omega); simp [updateMap, hne],
      by simp [updateMap, PERSIST_INNER_TOUR, h3_21], fun h => by simp at h, hsl06, h6_29, h6_30⟩
  | true =>
    have hne : s5.getReg .x22 ≠ s5.getReg .x0 := by rw [h5_22, getReg_x0]; decide
    rw [ite_eq_left hne] at hg1 hpc6; subst hg1
    obtain ⟨s7, hc6, hpc7, hm6, hr7_23, hr7⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
      (idx := 5686) (by omega) .x23 .x0 (by decide) 4 p3.head s6 hpc6
    have h7_23 : s7.getReg .x23 = BitVec.ofNat 64 4 := by rw [hr7_23, getReg_x0]; decide
    have h7_21 := (hr7 .x21 (by decide)).trans h6_21
    obtain ⟨s8, g2, hc7, hg2, hpc8, hm7, hr8⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
      (by omega) (by unfold IDX_W2_TRIM_CHECK; omega) .x21 .x23 p4 s7 hpc7
    have hreal8 := hreal6.of_mem_eq (hm7.trans hm6)
    have h8_18 := (hr8 .x18).trans ((hr7 .x18 (by decide)).trans h6_18)
    have h8_29 := (hr8 .x29).trans ((hr7 .x29 (by decide)).trans h6_29)
    have h8_30 := (hr8 .x30).trans ((hr7 .x30 (by decide)).trans h6_30)
    have hsl08 := hsl06.trans (SlotsBelowEq.of_mem_eq (hm7.trans hm6))
    by_cases hlt4 : innerTour + 1 < 4
    · have hlt : (s7.getReg .x21).toNat < (s7.getReg .x23).toNat := by
        rw [h7_21, h7_23, bv_toNat_small (by omega), bv_toNat_small (by omega)]; exact hlt4
      rw [ite_eq_left hlt] at hg2 hpc8; subst hg2
      obtain ⟨s9, hc8, hpc9, hm8, hr9_24, hr9⟩ := ex_load_persist (cfg := cfg) (regions := regions)
        (idx := 5689) (j := 2) (by omega) .x24 (by decide) (by decide) p5.head s8 hpc8 hreal8 acc h8_18
      have h9_24 : s9.getReg .x24 = BitVec.ofNat 64 outerPos := by rw [hr9_24]; simp [updateMap]; simpa [PERSIST_POS] using hp2
      have h9_18 := (hr9 .x18 (by decide)).trans h8_18
      obtain ⟨s10, hc9, hpc10, hreal10, hcf10, hr10⟩ := ex_store_persist (cfg := cfg) (regions := regions)
        (idx := 5690) (j := 6) (by omega) .x24 (by decide) p5.tail.head s9 hpc9 (hreal8.of_mem_eq hm8) acc h9_18
      obtain ⟨s11, hc10, hpc11, hreal11, hcf11, hr11⟩ := ex_store_persist (cfg := cfg) (regions := regions)
        (idx := 5691) (j := 7) (by omega) .x0 (by decide) p5.tail.tail.head s10 hpc10 hreal10 acc ((hr10 .x18).trans h9_18)
      obtain ⟨s12, hc11, hpc12, hm11, hr12⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
        (cur := 5692) (tgt := IDX_W2_INNER_LOOP) (by omega) (by unfold IDX_W2_INNER_LOOP; omega)
        p5.tail.tail.tail.head s11 hpc11
      have hreal12 := hreal11.of_mem_eq hm11
      refine ⟨s12, _, _, ((((((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7).trans hc8).trans hc9).trans hc10).trans hc11,
        by omega, by simp [hlt4]; exact hpc12, hreal12.toBase, hreal12.wordVal,
        fun i hi => by
          have h5 : (⟨.persist, i⟩ : BkzWord) ≠ ⟨.persist, 5⟩ := by intro h; cases h; omega
          have h6 : (⟨.persist, i⟩ : BkzWord) ≠ ⟨.persist, 6⟩ := by intro h; cases h; omega
          have h7 : (⟨.persist, i⟩ : BkzWord) ≠ ⟨.persist, 7⟩ := by intro h; cases h; omega
          simp [updateMap, h5, h6, h7],
        by simp [updateMap, PERSIST_INNER_TOUR, h3_21],
        fun _ => ⟨by simp [updateMap, PERSIST_INNER_POS, h9_24], by simp [updateMap, PERSIST_INNER_CHANGED, getReg_x0]⟩,
        (((hsl08.trans (SlotsBelowEq.of_mem_eq hm8)).trans (SlotsBelowEq.of_controlFrame (by omega) hcf10)).trans
          (SlotsBelowEq.of_controlFrame (by omega) hcf11)).trans (SlotsBelowEq.of_mem_eq hm11),
        (hr12 .x29).trans ((hr11 .x29).trans ((hr10 .x29).trans ((hr9 .x29 (by decide)).trans h8_29))),
        (hr12 .x30).trans ((hr11 .x30).trans ((hr10 .x30).trans ((hr9 .x30 (by decide)).trans h8_30)))⟩
    · have hnot : ¬ ((s7.getReg .x21).toNat < (s7.getReg .x23).toNat) := by
        rw [h7_21, h7_23, bv_toNat_small (by omega), bv_toNat_small (by omega)]; exact hlt4
      rw [ite_eq_right hnot] at hg2 hpc8; subst hg2
      refine ⟨s8, _, _, ((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7,
        by omega, by simp [hlt4]; exact hpc8, hreal8.toBase, hreal8.wordVal,
        fun i hi => by have h5 : (⟨.persist, i⟩ : BkzWord) ≠ ⟨.persist, 5⟩ := (by intro h; cases h; omega); simp [updateMap, h5],
        by simp [updateMap, PERSIST_INNER_TOUR, h3_21], fun h => by simp [hlt4] at h, hsl08, h8_29, h8_30⟩

/-- Block 31 (`w2_trim_check`, `5693..5855`): checks `D[activeM] * D[outerPos] > D[activeM-1] * D[outerPos+1]`.
If not, jumps to `IDX_W2_STAGE2_LAUNCH` keeping `activeM`. If so, decrements `activeM` and jumps to
`IDX_W2_STAGE2_LAUNCH` when `activeM - 1 - outerPos ≤ 40`, else resets inner Stage-1 and loops. -/
theorem blk31_w2TrimCheck_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k outerPos activeM : Nat}
    (hcfg : cfg.valid) (hβ2 : 2 ≤ cfg.beta) (hgt40 : outerPos + 40 < activeM) (hmk : activeM ≤ k)
    (hk1024 : k ≤ cfg.maxDim)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (hp2 : words ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 outerPos)
    (hp4 : words ⟨.persist, PERSIST_INNER_M⟩ = BitVec.ofNat 64 activeM)
    (hDm_lt : (baseCells ⟨.determinant, activeM⟩).natAbs < 2 ^ (32 * detLimbBound cfg))
    (hDp_lt : (baseCells ⟨.determinant, outerPos⟩).natAbs < 2 ^ (32 * detLimbBound cfg))
    (hDm1_lt : (baseCells ⟨.determinant, activeM - 1⟩).natAbs < 2 ^ (32 * detLimbBound cfg))
    (hDp1_lt : (baseCells ⟨.determinant, outerPos + 1⟩).natAbs < 2 ^ (32 * detLimbBound cfg))
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_TRIM_CHECK)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap) (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    let doTrim : Bool := decide (baseCells ⟨.determinant, activeM - 1⟩ * baseCells ⟨.determinant, outerPos + 1⟩ <
                                 baseCells ⟨.determinant, activeM⟩ * baseCells ⟨.determinant, outerPos⟩)
    let m' : Nat := if doTrim then activeM - 1 else activeM
    let loopAgain : Bool := doTrim && decide (40 < activeM - 1 - outerPos)
    ∃ (t : State) (bs cy : Nat) (baseCells' : Cell → Int) (words' : BkzWord → Word),
      Cps (bkzImage cfg) regions s0 t bs cy ∧
      bs ≤ 28 * (detLimbBound cfg) ^ 2 + 120 * detLimbBound cfg + 500 ∧
      cy ≤ 28 * (detLimbBound cfg) ^ 2 + 120 * detLimbBound cfg + 500 ∧
      t.pc = pcAt (if loopAgain then IDX_W2_INNER_LOOP else IDX_W2_STAGE2_LAUNCH) ∧
      CellHeap64.Realizes t heap baseCells' ∧
      (∀ c : Cell, c.kind ≠ .wide → baseCells' c = baseCells c) ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words' w) ∧
      (∀ i < 4, words' ⟨.persist, i⟩ = words ⟨.persist, i⟩) ∧
      words' ⟨.persist, PERSIST_INNER_M⟩ = BitVec.ofNat 64 m' ∧
      (loopAgain = true →
        words' ⟨.persist, PERSIST_INNER_TOUR⟩ = BitVec.ofNat 64 0 ∧
        words' ⟨.persist, PERSIST_INNER_POS⟩ = BitVec.ofNat 64 outerPos ∧
        words' ⟨.persist, PERSIST_INNER_CHANGED⟩ = BitVec.ofNat 64 0) ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  dsimp only
  let doTrim : Bool := decide (baseCells ⟨.determinant, activeM - 1⟩ * baseCells ⟨.determinant, outerPos + 1⟩ <
                               baseCells ⟨.determinant, activeM⟩ * baseCells ⟨.determinant, outerPos⟩)
  let m' : Nat := if doTrim then activeM - 1 else activeM
  let loopAgain : Bool := doTrim && decide (40 < activeM - 1 - outerPos)
  have hs := (bkzBlockSlices cfg).b31; unfold blk31_w2TrimCheck at hs
  have ⟨p0, hs⟩ := hs.seq_cons_eq (next := 5701) (by unfold IDX_W2_TRIM_CHECK; rw [len_loadWordAddrConst])
  have ⟨p1, hs⟩ := hs.seq_cons_eq (next := 5703) rfl
  have ⟨p2, hs⟩ := hs.seq_cons_eq (next := 5718) (by rw [len_loadCellPtrReg])
  have ⟨p3, hs⟩ := hs.seq_cons_eq (next := 5733) (by rw [len_loadCellPtrReg])
  have ⟨p4, hs⟩ := hs.seq_cons_eq (next := 5741) (by rw [len_loadCellPtrConst])
  have ⟨p5, hs⟩ := hs.seq_cons_eq (next := 5742) rfl
  have ⟨p6, hs⟩ := hs.seq_cons_eq (next := 5750) (by rw [len_loadWordAddrConst])
  have ⟨p7, hs⟩ := hs.seq_cons_eq (next := 5754) rfl
  have ⟨p8, hs⟩ := hs.seq_cons_eq (next := 5769) (by rw [len_loadCellPtrReg])
  have ⟨p9, hs⟩ := hs.seq_cons_eq (next := 5784) (by rw [len_loadCellPtrReg])
  have ⟨p10, hs⟩ := hs.seq_cons_eq (next := 5792) (by rw [len_loadCellPtrConst])
  have ⟨p11, hs⟩ := hs.seq_cons_eq (next := 5793) rfl
  have ⟨p12, hs⟩ := hs.seq_cons_eq (next := 5801) (by rw [len_loadCellPtrConst])
  have ⟨p13, hs⟩ := hs.seq_cons_eq (next := 5809) (by rw [len_loadCellPtrConst])
  have ⟨p14, hs⟩ := hs.seq_cons_eq (next := 5817) (by rw [len_loadCellPtrConst])
  have ⟨p15, hs⟩ := hs.seq_cons_eq (next := 5818) rfl
  have ⟨p16, hs⟩ := hs.seq_cons_eq (next := 5826) (by rw [len_loadCellPtrConst])
  have ⟨p17, hs⟩ := hs.seq_cons_eq (next := 5834) (by rw [len_isPositiveX20])
  have ⟨p18, hs⟩ := hs.seq_cons_eq (next := 5836) (by rw [len_gateNe])
  have ⟨p19, hs⟩ := hs.seq_cons_eq (next := 5844) (by rw [len_loadWordAddrConst])
  have ⟨p20, hs⟩ := hs.seq_cons_eq (next := 5850) rfl
  have ⟨p21, hs⟩ := hs.seq_cons_eq (next := 5852) (by rw [len_gateLtu])
  have ⟨p22, _⟩ := hs.seq_cons_eq (next := 5856) rfl
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  have hmax1024 : cfg.maxDim ≤ 1024 := hcfg.2.1
  have hcapP : 2 * detLimbBound cfg ≤ cfg.capP := by
    have h1 := capP_ge hmax1024
    have h2 : 2 * detLimbBound cfg ≤ (cfg.beta + 1) * detLimbBound cfg :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hcapW : 2 * detLimbBound cfg + 1 ≤ Kind.wide.capacity := by
    have h1 := wide_ge_capP hcfg; have h2 := capP_ge hmax1024
    have h3 : 2 * detLimbBound cfg ≤ (cfg.beta + 1) * detLimbBound cfg := Nat.mul_le_mul_right _ (by omega)
    omega
  have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 8; decide
  have hP0_p : (BkzCell.mk .bkzPartial 0).placed cfg := by show 0 < cfg.beta + 1; omega
  have hP1_p : (BkzCell.mk .bkzPartial 1).placed cfg := by show 1 < cfg.beta + 1; omega
  have hDm_p : (AnyCell.base ⟨.determinant, activeM⟩).placed cfg := by show activeM < 1025; omega
  have hDp_p : (AnyCell.base ⟨.determinant, outerPos⟩).placed cfg := by show outerPos < 1025; omega
  have hDm1_p : (AnyCell.base ⟨.determinant, activeM - 1⟩).placed cfg := by show activeM - 1 < 1025; omega
  have hDp1_p : (AnyCell.base ⟨.determinant, outerPos + 1⟩).placed cfg := by show outerPos + 1 < 1025; omega
  have hW0_p : (AnyCell.base ⟨.wide, 0⟩).placed cfg := by show 0 < 4; decide
  -- Product 1: bkzPartial[0] := D[activeM] * D[outerPos]
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions)
    (start := 5693) (by omega) .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0
    (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p0 s0 hpc h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_load_persist (cfg := cfg) (regions := regions)
    (idx := 5701) (j := 4) (by omega) .x21 (by decide) (by decide) p1.head s1 hpc1 (hreal0.of_mem_eq hm0) acc hr1_18
  obtain ⟨s3, hc2, hpc3, hm2, hr3_22, hr3⟩ := ex_load_persist (cfg := cfg) (regions := regions)
    (idx := 5702) (j := 2) (by omega) .x22 (by decide) (by decide) p1.tail.head s2 hpc2
    (hreal0.of_mem_eq (hm1.trans hm0)) acc ((hr2 .x18 (by decide)).trans hr1_18)
  have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 activeM := (hr3 .x21 (by decide)).trans (hr2_21.trans hp4)
  have h3_22 : s3.getReg .x22 = BitVec.ofNat 64 outerPos := hr3_22.trans hp2
  have h3_29 := (hr3 .x29 (by decide)).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29))
  have h3_30 := (hr3 .x30 (by decide)).trans ((hr2 .x30 (by decide)).trans ((hr1 .x30 (by decide)).trans h30))
  obtain ⟨s4, hc3, hpc4, hm3, hr4_18, hr4⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions)
    (start := 5703) (by omega) .x18 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (by decide) (by decide) p2 s3 hpc3 h3_29 h3_21
  have h4_29 := (hr4 .x29 (by decide) (by decide)).trans h3_29
  have h4_30 := (hr4 .x30 (by decide) (by decide)).trans h3_30
  obtain ⟨s5, hc4, hpc5, hm4, hr5_19, hr5⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions)
    (start := 5718) (by omega) .x19 .x22 (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (by decide) (by decide) p3 s4 hpc4 h4_29 ((hr4 .x22 (by decide) (by decide)).trans h3_22)
  have h5_29 := (hr5 .x29 (by decide) (by decide)).trans h4_29
  have h5_30 := (hr5 .x30 (by decide) (by decide)).trans h4_30
  obtain ⟨s6, hc5, hpc6, hm5, hr6_20, hr6⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions)
    (start := 5733) (by omega) .x20 (by decide) (by decide) (BkzCellKind.bkzPartial.base cfg) (BkzCellKind.bkzPartial.stride cfg) 0
    (bkzCell_const_lt cfg hcfg ⟨.bkzPartial, 0⟩ hP0_p) p4 s5 hpc5 h5_29
  have hm06 : s6.mem = s0.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0))))
  have hreal6 := hreal0.of_mem_eq hm06
  have h6_29 := (hr6 .x29 (by decide)).trans h5_29; have h6_30 := (hr6 .x30 (by decide)).trans h5_30
  have h6_18 : s6.getReg .x18 = (AnyCell.base ⟨.determinant, activeM⟩).pointer cfg heap :=
    (hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide) (by decide)).trans hr4_18)
  have h6_19 : s6.getReg .x19 = (AnyCell.base ⟨.determinant, outerPos⟩).pointer cfg heap :=
    (hr6 .x19 (by decide)).trans hr5_19
  have h6_20 : s6.getReg .x20 = (AnyCell.bkz ⟨.bkzPartial, 0⟩).pointer cfg heap := by
    rw [hr6_20]; unfold AnyCell.pointer BkzCell.pointer BkzCell.offset BkzCellKind.base BkzCellKind.stride; rfl
  have hLenDm := hreal6.usedLength_le (ac := .base ⟨.determinant, activeM⟩) hDm_p trivial (detLimbBound_pos cfg) hDm_lt
  have hLenDp := hreal6.usedLength_le (ac := .base ⟨.determinant, outerPos⟩) hDp_p trivial (detLimbBound_pos cfg) hDp_lt
  obtain ⟨s7, stM1, cyM1, hMul1, hstM1, hcyM1⟩ := call_mul_live (by omega) p5.head s6 hpc6 hreal6 acc
    (.base ⟨.determinant, activeM⟩) (.base ⟨.determinant, outerPos⟩) (.bkz ⟨.bkzPartial, 0⟩)
    hDm_p trivial hDp_p trivial hP0_p (by intro h; cases h) (by intro h; cases h) h6_18 h6_19 h6_20
    (Digit32Cell.usedLength s6 ((AnyCell.base ⟨.determinant, activeM⟩).pointer cfg heap))
    (Digit32Cell.usedLength s6 ((AnyCell.base ⟨.determinant, outerPos⟩).pointer cfg heap)) rfl rfl (by change _ ≤ cfg.capP; omega)
  have hcyM1_le : cyM1 ≤ 14 * (detLimbBound cfg) ^ 2 + 32 * detLimbBound cfg + 18 := by
    have hmul : Digit32Cell.usedLength s6 ((AnyCell.base ⟨.determinant, activeM⟩).pointer cfg heap) *
        Digit32Cell.usedLength s6 ((AnyCell.base ⟨.determinant, outerPos⟩).pointer cfg heap) ≤ (detLimbBound cfg) ^ 2 := by
      rw [pow_two]; exact Nat.mul_le_mul hLenDm hLenDp
    have h14 : 14 * Digit32Cell.usedLength s6 ((AnyCell.base ⟨.determinant, activeM⟩).pointer cfg heap) *
        Digit32Cell.usedLength s6 ((AnyCell.base ⟨.determinant, outerPos⟩).pointer cfg heap) ≤ 14 * (detLimbBound cfg) ^ 2 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 14 hmul
    omega
  have h7_29 := (hMul1.registers .x29 (Or.inl rfl)).trans h6_29; have h7_30 := (hMul1.registers .x30 (Or.inr rfl)).trans h6_30
  -- Product 2: bkzPartial[1] := D[activeM - 1] * D[outerPos + 1]
  obtain ⟨s8, hc7, hpc8, hm7, hr8_18, hr8⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions)
    (start := 5742) (by omega) .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0
    (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p6 s7 hMul1.pc h7_29
  obtain ⟨s9, hc8, hpc9, hm8, hr9_21, hr9⟩ := ex_load_persist (cfg := cfg) (regions := regions)
    (idx := 5750) (j := 4) (by omega) .x21 (by decide) (by decide) p7.head s8 hpc8 (hMul1.realizes.of_mem_eq hm7) acc hr8_18
  obtain ⟨s10, hc9, hpc10, hm9, hr10_21, hr10⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
    (idx := 5751) (by omega) .x21 .x21 (by decide) (-1) p7.tail.head s9 hpc9
  have h10_21 : s10.getReg .x21 = BitVec.ofNat 64 (activeM - 1) := by rw [hr10_21, hr9_21.trans hp4]; exact bv_sub_one (by omega) (by omega)
  have h10_18 := (hr10 .x18 (by decide)).trans ((hr9 .x18 (by decide)).trans hr8_18)
  obtain ⟨s11, hc10, hpc11, hm10, hr11_22, hr11⟩ := ex_load_persist (cfg := cfg) (regions := regions)
    (idx := 5752) (j := 2) (by omega) .x22 (by decide) (by decide) p7.tail.tail.head s10 hpc10
    (hMul1.realizes.of_mem_eq (hm9.trans (hm8.trans hm7))) acc h10_18
  obtain ⟨s12, hc11, hpc12, hm11, hr12_22, hr12⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
    (idx := 5753) (by omega) .x22 .x22 (by decide) 1 p7.tail.tail.tail.head s11 hpc11
  have h12_21 := (hr12 .x21 (by decide)).trans ((hr11 .x21 (by decide)).trans h10_21)
  have h12_22 : s12.getReg .x22 = BitVec.ofNat 64 (outerPos + 1) := by rw [hr12_22, hr11_22.trans hp2]; exact bv_add_one
  have h12_29 := (hr12 .x29 (by decide)).trans ((hr11 .x29 (by decide)).trans ((hr10 .x29 (by decide)).trans ((hr9 .x29 (by decide)).trans ((hr8 .x29 (by decide)).trans h7_29))))
  have h12_30 := (hr12 .x30 (by decide)).trans ((hr11 .x30 (by decide)).trans ((hr10 .x30 (by decide)).trans ((hr9 .x30 (by decide)).trans ((hr8 .x30 (by decide)).trans h7_30))))
  obtain ⟨s13, hc12, hpc13, hm12, hr13_18, hr13⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions)
    (start := 5754) (by omega) .x18 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (by decide) (by decide) p8 s12 hpc12 h12_29 h12_21
  have h13_29 := (hr13 .x29 (by decide) (by decide)).trans h12_29
  have h13_30 := (hr13 .x30 (by decide) (by decide)).trans h12_30
  obtain ⟨s14, hc13, hpc14, hm13, hr14_19, hr14⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions)
    (start := 5769) (by omega) .x19 .x22 (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (by decide) (by decide) p9 s13 hpc13 h13_29 ((hr13 .x22 (by decide) (by decide)).trans h12_22)
  have h14_29 := (hr14 .x29 (by decide) (by decide)).trans h13_29
  have h14_30 := (hr14 .x30 (by decide) (by decide)).trans h13_30
  obtain ⟨s15, hc14, hpc15, hm14, hr15_20, hr15⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions)
    (start := 5784) (by omega) .x20 (by decide) (by decide) (BkzCellKind.bkzPartial.base cfg) (BkzCellKind.bkzPartial.stride cfg) 1
    (bkzCell_const_lt cfg hcfg ⟨.bkzPartial, 1⟩ hP1_p) p10 s14 hpc14 h14_29
  have hm7_15 : s15.mem = s7.mem := hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans hm7))))))
  have hreal15 := hMul1.realizes.of_mem_eq hm7_15
  have h15_29 := (hr15 .x29 (by decide)).trans h14_29; have h15_30 := (hr15 .x30 (by decide)).trans h14_30
  have h15_18 : s15.getReg .x18 = (AnyCell.base ⟨.determinant, activeM - 1⟩).pointer cfg heap :=
    (hr15 .x18 (by decide)).trans ((hr14 .x18 (by decide) (by decide)).trans hr13_18)
  have h15_19 : s15.getReg .x19 = (AnyCell.base ⟨.determinant, outerPos + 1⟩).pointer cfg heap :=
    (hr15 .x19 (by decide)).trans hr14_19
  have h15_20 : s15.getReg .x20 = (AnyCell.bkz ⟨.bkzPartial, 1⟩).pointer cfg heap := by
    rw [hr15_20]; unfold AnyCell.pointer BkzCell.pointer BkzCell.offset BkzCellKind.base BkzCellKind.stride; rfl
  have hLenDm1 := hreal15.usedLength_le (ac := .base ⟨.determinant, activeM - 1⟩) hDm1_p trivial (detLimbBound_pos cfg) (by simp [updateMap, cells0]; exact hDm1_lt)
  have hLenDp1 := hreal15.usedLength_le (ac := .base ⟨.determinant, outerPos + 1⟩) hDp1_p trivial (detLimbBound_pos cfg) (by simp [updateMap, cells0]; exact hDp1_lt)
  obtain ⟨s16, stM2, cyM2, hMul2, hstM2, hcyM2⟩ := call_mul_live (by omega) p11.head s15 hpc15 hreal15 acc
    (.base ⟨.determinant, activeM - 1⟩) (.base ⟨.determinant, outerPos + 1⟩) (.bkz ⟨.bkzPartial, 1⟩)
    hDm1_p trivial hDp1_p trivial hP1_p (by intro h; cases h) (by intro h; cases h) h15_18 h15_19 h15_20
    (Digit32Cell.usedLength s15 ((AnyCell.base ⟨.determinant, activeM - 1⟩).pointer cfg heap))
    (Digit32Cell.usedLength s15 ((AnyCell.base ⟨.determinant, outerPos + 1⟩).pointer cfg heap)) rfl rfl (by change _ ≤ cfg.capP; omega)
  have hcyM2_le : cyM2 ≤ 14 * (detLimbBound cfg) ^ 2 + 32 * detLimbBound cfg + 18 := by
    have hmul : Digit32Cell.usedLength s15 ((AnyCell.base ⟨.determinant, activeM - 1⟩).pointer cfg heap) *
        Digit32Cell.usedLength s15 ((AnyCell.base ⟨.determinant, outerPos + 1⟩).pointer cfg heap) ≤ (detLimbBound cfg) ^ 2 := by
      rw [pow_two]; exact Nat.mul_le_mul hLenDm1 hLenDp1
    have h14 : 14 * Digit32Cell.usedLength s15 ((AnyCell.base ⟨.determinant, activeM - 1⟩).pointer cfg heap) *
        Digit32Cell.usedLength s15 ((AnyCell.base ⟨.determinant, outerPos + 1⟩).pointer cfg heap) ≤ 14 * (detLimbBound cfg) ^ 2 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 14 hmul
    omega
  have h16_29 := (hMul2.registers .x29 (Or.inl rfl)).trans h15_29; have h16_30 := (hMul2.registers .x30 (Or.inr rfl)).trans h15_30
  -- Difference: wide[0] := bkzPartial[0] - bkzPartial[1]
  obtain ⟨s17, hc16, hpc17, hm16, hr17_18, hr17⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions)
    (start := 5793) (by omega) .x18 (by decide) (by decide) (BkzCellKind.bkzPartial.base cfg) (BkzCellKind.bkzPartial.stride cfg) 0
    (bkzCell_const_lt cfg hcfg ⟨.bkzPartial, 0⟩ hP0_p) p12 s16 hMul2.pc h16_29
  obtain ⟨s18, hc17, hpc18, hm17, hr18_19, hr18⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions)
    (start := 5801) (by omega) .x19 (by decide) (by decide) (BkzCellKind.bkzPartial.base cfg) (BkzCellKind.bkzPartial.stride cfg) 1
    (bkzCell_const_lt cfg hcfg ⟨.bkzPartial, 1⟩ hP1_p) p13 s17 hpc17 ((hr17 .x29 (by decide)).trans h16_29)
  obtain ⟨s19, hc18, hpc19, hm18, hr19_20, hr19⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions)
    (start := 5809) (by omega) .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0
    (by decide) p14 s18 hpc18 ((hr18 .x29 (by decide)).trans ((hr17 .x29 (by decide)).trans h16_29))
  have hm16_19 : s19.mem = s16.mem := hm18.trans (hm17.trans hm16)
  have hreal19 := hMul2.realizes.of_mem_eq hm16_19
  have h19_29 := (hr19 .x29 (by decide)).trans ((hr18 .x29 (by decide)).trans ((hr17 .x29 (by decide)).trans h16_29))
  have h19_30 := (hr19 .x30 (by decide)).trans ((hr18 .x30 (by decide)).trans ((hr17 .x30 (by decide)).trans h16_30))
  have h19_18 : s19.getReg .x18 = (AnyCell.bkz ⟨.bkzPartial, 0⟩).pointer cfg heap := by
    rw [(hr19 .x18 (by decide)).trans ((hr18 .x18 (by decide)).trans hr17_18)]
    unfold AnyCell.pointer BkzCell.pointer BkzCell.offset BkzCellKind.base BkzCellKind.stride; rfl
  have h19_19 : s19.getReg .x19 = (AnyCell.bkz ⟨.bkzPartial, 1⟩).pointer cfg heap := by
    rw [(hr19 .x19 (by decide)).trans hr18_19]
    unfold AnyCell.pointer BkzCell.pointer BkzCell.offset BkzCellKind.base BkzCellKind.stride; rfl
  have h19_20 : s19.getReg .x20 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := hr19_20
  have hProd0_lt : (baseCells ⟨.determinant, activeM⟩ * baseCells ⟨.determinant, outerPos⟩).natAbs <
      2 ^ (32 * (2 * detLimbBound cfg)) := by
    rw [Int.natAbs_mul, show 32 * (2 * detLimbBound cfg) = 32 * detLimbBound cfg + 32 * detLimbBound cfg by omega, pow_add]
    exact Nat.mul_lt_mul'' hDm_lt hDp_lt
  have hProd1_lt : (baseCells ⟨.determinant, activeM - 1⟩ * baseCells ⟨.determinant, outerPos + 1⟩).natAbs <
      2 ^ (32 * (2 * detLimbBound cfg)) := by
    rw [Int.natAbs_mul, show 32 * (2 * detLimbBound cfg) = 32 * detLimbBound cfg + 32 * detLimbBound cfg by omega, pow_add]
    exact Nat.mul_lt_mul'' hDm1_lt hDp1_lt
  have hLenP0 := hreal19.usedLength_le (L := 2 * detLimbBound cfg) (ac := .bkz ⟨.bkzPartial, 0⟩) hP0_p (Or.inl (Or.inr rfl))
    (Nat.mul_pos (by decide) (detLimbBound_pos cfg)) (by simp [updateMap, cells0]; exact hProd0_lt)
  have hLenP1 := hreal19.usedLength_le (L := 2 * detLimbBound cfg) (ac := .bkz ⟨.bkzPartial, 1⟩) hP1_p (Or.inr rfl)
    (Nat.mul_pos (by decide) (detLimbBound_pos cfg)) (by simp [updateMap, cells0]; exact hProd1_lt)
  obtain ⟨s20, cySub, hSub, hcySub⟩ := call_add_sub_live true (by omega) p15.head s19 hpc19 hreal19 acc
    (.bkz ⟨.bkzPartial, 0⟩) (.bkz ⟨.bkzPartial, 1⟩) (.base ⟨.wide, 0⟩)
    hP0_p (Or.inl (Or.inr rfl)) hP1_p (Or.inr rfl) hW0_p (by intro h; cases h) (by intro h; cases h) h19_18 h19_19 h19_20
    (Digit32Cell.usedLength s19 ((AnyCell.bkz ⟨.bkzPartial, 0⟩).pointer cfg heap))
    (Digit32Cell.usedLength s19 ((AnyCell.bkz ⟨.bkzPartial, 1⟩).pointer cfg heap)) rfl rfl (by change _ ≤ Kind.wide.capacity; omega)
  have h20_29 := (hSub.registers .x29 (Or.inl rfl)).trans h19_29; have h20_30 := (hSub.registers .x30 (Or.inr rfl)).trans h19_30
  obtain ⟨s21, hc20, hpc21, hm20, hr21_20, hr21⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions)
    (start := 5818) (by omega) .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0
    (by decide) p16 s20 hSub.pc h20_29
  have h21_20 : s21.getReg .x20 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := hr21_20
  obtain ⟨s22, hc21, hpc22, hm21, hr22_2, hr22⟩ := ex_isPositiveX20_live (cfg := cfg) (regions := regions)
    (start := 5826) (by omega) p17 s21 hpc21 (hSub.realizes.of_mem_eq hm20) acc (.base ⟨.wide, 0⟩) hW0_p trivial h21_20
  obtain ⟨s23, g1, hc22, hg1, hpc23, hm22, hr23⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_W2_STAGE2_LAUNCH; omega) .x2 .x0 p18 s22 hpc22
  have hm20_23 : s23.mem = s20.mem := hm22.trans (hm21.trans hm20)
  have hreal23 := hSub.realizes.of_mem_eq hm20_23
  have h23_29 := (hr23 .x29).trans ((hr22 .x29 (by decide)).trans ((hr21 .x29 (by decide)).trans h20_29))
  have h23_30 := (hr23 .x30).trans ((hr22 .x30 (by decide)).trans ((hr21 .x30 (by decide)).trans h20_30))
  have hsl0_23 : SlotsBelowEq heap 48 s0 s23 :=
    ((((((SlotsBelowEq.of_mem_eq hm06).trans (SlotsBelowEq.of_controlFrame (by omega) hMul1.controls)).trans
      (SlotsBelowEq.of_mem_eq hm7_15)).trans (SlotsBelowEq.of_controlFrame (by omega) hMul2.controls)).trans
      (SlotsBelowEq.of_mem_eq hm16_19)).trans (SlotsBelowEq.of_controlFrame (by omega) hSub.controls)).trans
      (SlotsBelowEq.of_mem_eq hm20_23)
  have hCps0_23 := (((((((((((((((((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hMul1.execution).trans hc7).trans hc8).trans hc9).trans hc10).trans hc11).trans hc12).trans hc13).trans hc14).trans hMul2.execution).trans hc16).trans hc17).trans hc18).trans hSub.execution).trans hc20).trans hc21).trans hc22
  have h22_2 : s22.getReg .x2 = if baseCells ⟨.determinant, activeM - 1⟩ * baseCells ⟨.determinant, outerPos + 1⟩ <
      baseCells ⟨.determinant, activeM⟩ * baseCells ⟨.determinant, outerPos⟩ then 1 else 0 := by
    rw [hr22_2]; simp [updateMap, cells0, sub_pos]
  by_cases htrim : baseCells ⟨.determinant, activeM - 1⟩ * baseCells ⟨.determinant, outerPos + 1⟩ <
      baseCells ⟨.determinant, activeM⟩ * baseCells ⟨.determinant, outerPos⟩
  · have hne : s22.getReg .x2 ≠ s22.getReg .x0 := by rw [h22_2, if_pos htrim, getReg_x0]; decide
    rw [ite_eq_left hne] at hg1 hpc23; subst hg1
    obtain ⟨s24, hc23, hpc24, hm23, hr24_18, hr24⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions)
      (start := 5836) (by omega) .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0
      (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p19 s23 hpc23 h23_29
    obtain ⟨s25, hc24, hpc25, hm24, hr25_21, hr25⟩ := ex_load_persist (cfg := cfg) (regions := regions)
      (idx := 5844) (j := 4) (by omega) .x21 (by decide) (by decide) p20.head s24 hpc24 (hreal23.of_mem_eq hm23) acc hr24_18
    obtain ⟨s26, hc25, hpc26, hm25, hr26_21, hr26⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
      (idx := 5845) (by omega) .x21 .x21 (by decide) (-1) p20.tail.head s25 hpc25
    have h26_21 : s26.getReg .x21 = BitVec.ofNat 64 (activeM - 1) := by rw [hr26_21, hr25_21.trans hp4]; exact bv_sub_one (by omega) (by omega)
    have h26_18 := (hr26 .x18 (by decide)).trans ((hr25 .x18 (by decide)).trans hr24_18)
    obtain ⟨s27, hc26, hpc27, hreal27, hcf27, hr27⟩ := ex_store_persist (cfg := cfg) (regions := regions)
      (idx := 5846) (j := 4) (by omega) .x21 (by decide) p20.tail.tail.head s26 hpc26
      (hreal23.of_mem_eq (hm25.trans (hm24.trans hm23))) acc h26_18
    obtain ⟨s28, hc27, hpc28, hm27, hr28_22, hr28⟩ := ex_load_persist (cfg := cfg) (regions := regions)
      (idx := 5847) (j := 2) (by omega) .x22 (by decide) (by decide) p20.tail.tail.tail.head s27 hpc27 hreal27 acc ((hr27 .x18).trans h26_18)
    have h28_22 : s28.getReg .x22 = BitVec.ofNat 64 outerPos := by rw [hr28_22]; simp [updateMap]; simpa [PERSIST_POS] using hp2
    have h28_21 := (hr28 .x21 (by decide)).trans ((hr27 .x21).trans h26_21)
    obtain ⟨s29, hc28, hpc29, hm28, hr29_23, hr29⟩ := ex_sub (whole := bkzImage cfg) (regions := regions)
      (idx := 5848) (by omega) .x23 .x21 .x22 (by decide) p20.tail.tail.tail.tail.head s28 hpc28
    have h29_23 : s29.getReg .x23 = BitVec.ofNat 64 (activeM - 1 - outerPos) := by
      rw [hr29_23, h28_21, h28_22]; exact bv_sub_nat (by omega) (by omega)
    obtain ⟨s30, hc29, hpc30, hm29, hr30_24, hr30⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
      (idx := 5849) (by omega) .x24 .x0 (by decide) 40 p20.tail.tail.tail.tail.tail.head s29 hpc29
    have h30_24 : s30.getReg .x24 = BitVec.ofNat 64 40 := by rw [hr30_24, getReg_x0]; decide
    have h30_23 := (hr30 .x23 (by decide)).trans h29_23
    have h30_22 := (hr30 .x22 (by decide)).trans ((hr29 .x22 (by decide)).trans h28_22)
    have h30_18 := (hr30 .x18 (by decide)).trans ((hr29 .x18 (by decide)).trans ((hr28 .x18 (by decide)).trans ((hr27 .x18).trans h26_18)))
    have h30_29 := (hr30 .x29 (by decide)).trans ((hr29 .x29 (by decide)).trans ((hr28 .x29 (by decide)).trans ((hr27 .x29).trans
      ((hr26 .x29 (by decide)).trans ((hr25 .x29 (by decide)).trans ((hr24 .x29 (by decide)).trans h23_29))))))
    have h30_30 := (hr30 .x30 (by decide)).trans ((hr29 .x30 (by decide)).trans ((hr28 .x30 (by decide)).trans ((hr27 .x30).trans
      ((hr26 .x30 (by decide)).trans ((hr25 .x30 (by decide)).trans ((hr24 .x30 (by decide)).trans h23_30))))))
    obtain ⟨s31, g2, hc30, hg2, hpc31, hm30, hr31⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
      (by omega) (by unfold IDX_W2_STAGE2_LAUNCH; omega) .x24 .x23 p21 s30 hpc30
    have hm27_31 : s31.mem = s27.mem := hm30.trans (hm29.trans (hm28.trans hm27))
    have hreal31 := hreal27.of_mem_eq hm27_31
    have h31_18 := (hr31 .x18).trans h30_18; have h31_22 := (hr31 .x22).trans h30_22
    have h31_29 := (hr31 .x29).trans h30_29; have h31_30 := (hr31 .x30).trans h30_30
    have hsl0_31 : SlotsBelowEq heap 48 s0 s31 :=
      ((hsl0_23.trans (SlotsBelowEq.of_mem_eq (hm25.trans (hm24.trans hm23)))).trans
        (SlotsBelowEq.of_controlFrame (by omega) hcf27)).trans (SlotsBelowEq.of_mem_eq hm27_31)
    have hCps0_31 := (((((((hCps0_23.trans hc23).trans hc24).trans hc25).trans hc26).trans hc27).trans hc28).trans hc29).trans hc30
    by_cases hgt40' : 40 < activeM - 1 - outerPos
    · have hlt : (s30.getReg .x24).toNat < (s30.getReg .x23).toNat := by
        rw [h30_24, h30_23, bv_toNat_small (by omega), bv_toNat_small (by omega)]; exact hgt40'
      rw [ite_eq_left hlt] at hg2 hpc31; subst hg2
      obtain ⟨s32, hc31, hpc32, hreal32, hcf32, hr32⟩ := ex_store_persist (cfg := cfg) (regions := regions)
        (idx := 5852) (j := 5) (by omega) .x0 (by decide) p22.head s31 hpc31 hreal31 acc h31_18
      obtain ⟨s33, hc32, hpc33, hreal33, hcf33, hr33⟩ := ex_store_persist (cfg := cfg) (regions := regions)
        (idx := 5853) (j := 6) (by omega) .x22 (by decide) p22.tail.head s32 hpc32 hreal32 acc ((hr32 .x18).trans h31_18)
      obtain ⟨s34, hc33, hpc34, hreal34, hcf34, hr34⟩ := ex_store_persist (cfg := cfg) (regions := regions)
        (idx := 5854) (j := 7) (by omega) .x0 (by decide) p22.tail.tail.head s33 hpc33 hreal33 acc
        ((hr33 .x18).trans ((hr32 .x18).trans h31_18))
      obtain ⟨s35, hc34, hpc35, hm34, hr35⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
        (cur := 5855) (tgt := IDX_W2_INNER_LOOP) (by omega) (by unfold IDX_W2_INNER_LOOP; omega)
        p22.tail.tail.tail.head s34 hpc34
      have hreal35 := hreal34.of_mem_eq hm34
      refine ⟨s35, _, _, _, _, (((hCps0_31.trans hc31).trans hc32).trans hc33).trans hc34,
        by omega, by omega, by simp [htrim, hgt40']; exact hpc35, hreal35.toBase,
        fun c hc => by simp [updateMap, cells0, show c ≠ ⟨.wide, 0⟩ from fun h => hc (by rw [h])],
        hreal35.wordVal,
        fun i hi => by
          have h4 : (⟨.persist, i⟩ : BkzWord) ≠ ⟨.persist, 4⟩ := by intro h; cases h; omega
          have h5 : (⟨.persist, i⟩ : BkzWord) ≠ ⟨.persist, 5⟩ := by intro h; cases h; omega
          have h6 : (⟨.persist, i⟩ : BkzWord) ≠ ⟨.persist, 6⟩ := by intro h; cases h; omega
          have h7 : (⟨.persist, i⟩ : BkzWord) ≠ ⟨.persist, 7⟩ := by intro h; cases h; omega
          simp [updateMap, h4, h5, h6, h7],
        by simp [htrim, updateMap, PERSIST_INNER_M, h26_21],
        fun _ => ⟨by simp [updateMap, PERSIST_INNER_TOUR, getReg_x0],
                  by simp [updateMap, PERSIST_INNER_POS, (hr32 .x22).trans h31_22],
                  by simp [updateMap, PERSIST_INNER_CHANGED, getReg_x0]⟩,
        (((hsl0_31.trans (SlotsBelowEq.of_controlFrame (by omega) hcf32)).trans
          (SlotsBelowEq.of_controlFrame (by omega) hcf33)).trans
          (SlotsBelowEq.of_controlFrame (by omega) hcf34)).trans (SlotsBelowEq.of_mem_eq hm34),
        (hr35 .x29).trans ((hr34 .x29).trans ((hr33 .x29).trans ((hr32 .x29).trans h31_29))),
        (hr35 .x30).trans ((hr34 .x30).trans ((hr33 .x30).trans ((hr32 .x30).trans h31_30)))⟩
    · have hnot : ¬ ((s30.getReg .x24).toNat < (s30.getReg .x23).toNat) := by
        rw [h30_24, h30_23, bv_toNat_small (by omega), bv_toNat_small (by omega)]; exact hgt40'
      rw [ite_eq_right hnot] at hg2 hpc31; subst hg2
      refine ⟨s31, _, _, _, _, hCps0_31, by omega, by omega, by simp [htrim, hgt40']; exact hpc31, hreal31.toBase,
        fun c hc => by simp [updateMap, cells0, show c ≠ ⟨.wide, 0⟩ from fun h => hc (by rw [h])],
        hreal31.wordVal,
        fun i hi => by have h4 : (⟨.persist, i⟩ : BkzWord) ≠ ⟨.persist, 4⟩ := (by intro h; cases h; omega); simp [updateMap, h4],
        by simp [htrim, updateMap, PERSIST_INNER_M, h26_21],
        fun h => by simp [htrim, hgt40'] at h, hsl0_31, h31_29, h31_30⟩
  · have heq : s22.getReg .x2 = s22.getReg .x0 := by rw [h22_2, if_neg htrim, getReg_x0]; rfl
    simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte] at hg1 hpc23; subst hg1
    refine ⟨s23, _, _, _, words, hCps0_23, by omega, by omega, by simp [htrim]; exact hpc23, hreal23.toBase,
      fun c hc => by simp [updateMap, cells0, show c ≠ ⟨.wide, 0⟩ from fun h => hc (by rw [h])],
      hreal23.wordVal, fun _ _ => rfl, by simp [htrim, hp4],
      fun h => by simp [htrim] at h, hsl0_23, h23_29, h23_30⟩

/-- Block 32 (`w2_stage2_launch`, `5856..5873`): switches `mode := 1`, sets `SLOT_POS/STOP/S/FOUND`
for `[outerPos, activeM)`, and jumps to `IDX_COMPUTE_WEIGHTS`. -/
theorem blk32_w2Stage2Launch_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k outerPos activeM : Nat}
    (hcfg : cfg.valid) (hle : outerPos ≤ activeM) (hm1024 : activeM ≤ 1024)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (hp2 : words ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 outerPos)
    (hp4 : words ⟨.persist, PERSIST_INNER_M⟩ = BitVec.ofNat 64 activeM)
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_STAGE2_LAUNCH)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap) (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ (t : State) (words' : BkzWord → Word),
      Cps (bkzImage cfg) regions s0 t 18 18 ∧
      t.pc = pcAt IDX_COMPUTE_WEIGHTS ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words' w) ∧
      words' ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 1 ∧
      (∀ i, 1 ≤ i → i < 8 → words' ⟨.persist, i⟩ = words ⟨.persist, i⟩) ∧
      t.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 outerPos ∧
      t.getMem (slotAddress heap SLOT_STOP) = BitVec.ofNat 64 activeM ∧
      t.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (activeM - outerPos) ∧
      t.getMem (slotAddress heap SLOT_FOUND) = BitVec.ofNat 64 0 ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  have hs := (bkzBlockSlices cfg).b32; unfold blk32_w2Stage2Launch at hs
  have ⟨p0, hs⟩ := hs.seq_cons_eq (next := 5864) (by unfold IDX_W2_STAGE2_LAUNCH; rw [len_loadWordAddrConst])
  have ⟨p1, _⟩ := hs.seq_cons_eq (next := 5874) rfl
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 8; decide
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions)
    (start := 5856) (by omega) .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0
    (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p0 s0 hpc h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_24, hr2⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
    (idx := 5864) (by omega) .x24 .x0 (by decide) 1 p1.head s1 hpc1
  have h2_24 : s2.getReg .x24 = BitVec.ofNat 64 1 := by rw [hr2_24, getReg_x0]; decide
  have h2_18 := (hr2 .x18 (by decide)).trans hr1_18
  obtain ⟨s3, hc2, hpc3, hreal3, hcf3, hr3⟩ := ex_store_persist (cfg := cfg) (regions := regions)
    (idx := 5865) (j := 0) (by omega) .x24 (by decide) p1.tail.head s2 hpc2
    (hreal0.of_mem_eq (hm1.trans hm0)) acc h2_18
  obtain ⟨s4, hc3, hpc4, hm3, hr4_21, hr4⟩ := ex_load_persist (cfg := cfg) (regions := regions)
    (idx := 5866) (j := 2) (by omega) .x21 (by decide) (by decide) p1.tail.tail.head s3 hpc3 hreal3 acc ((hr3 .x18).trans h2_18)
  have h4_21 : s4.getReg .x21 = BitVec.ofNat 64 outerPos := by rw [hr4_21]; simp [updateMap]; simpa [PERSIST_POS] using hp2
  obtain ⟨s5, hc4, hpc5, hm4, hr5_22, hr5⟩ := ex_load_persist (cfg := cfg) (regions := regions)
    (idx := 5867) (j := 4) (by omega) .x22 (by decide) (by decide) p1.tail.tail.tail.head s4 hpc4
    (hreal3.of_mem_eq hm3) acc ((hr4 .x18 (by decide)).trans ((hr3 .x18).trans h2_18))
  have h5_22 : s5.getReg .x22 = BitVec.ofNat 64 activeM := by rw [hr5_22]; simp [updateMap]; simpa [PERSIST_INNER_M] using hp4
  have h5_21 := (hr5 .x21 (by decide)).trans h4_21
  have h5_29 := (hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans ((hr3 .x29).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29))))
  have h5_30 := (hr5 .x30 (by decide)).trans ((hr4 .x30 (by decide)).trans ((hr3 .x30).trans ((hr2 .x30 (by decide)).trans ((hr1 .x30 (by decide)).trans h30))))
  obtain ⟨s6, hc5, hpc6, hreal6, hPos, hStop, hS, hF, hsl5, h6_29, h6_30⟩ :=
    ex_launchEnum6 (cfg := cfg) (regions := regions) (start := 5868) (by omega) hle (by omega)
      p1.tail.tail.tail.tail s5 hpc5 h5_29 h5_21 h5_22 (hreal3.of_mem_eq (hm4.trans hm3)) acc
  exact ⟨s6, _, ((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5, hpc6,
    hreal6.toBase, hreal6.wordVal, by simp [updateMap, PERSIST_ACTIVE, h2_24],
    fun i hi _ => by have hne : (⟨.persist, i⟩ : BkzWord) ≠ ⟨.persist, 0⟩ := (by intro h; cases h; omega); simp [updateMap, hne],
    hPos, hStop, hS, hF,
    (((SlotsBelowEq.of_mem_eq (hm1.trans hm0)).trans (SlotsBelowEq.of_controlFrame (by omega) hcf3)).trans
      (SlotsBelowEq.of_mem_eq (hm4.trans hm3))).trans hsl5, h6_29, h6_30.trans h5_30⟩

/-- Block 33 (`w2_after_insert`, `mode = 1` outer path, `5874..5950`): sets `outerChanged := 1`,
advances `outerPos := outerPos + 1`, and jumps to `REENTRY_INIT_IDX`. -/
theorem blk33_w2AfterInsert_outer_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k outerPos : Nat}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = false) (hpos_lt : outerPos < 2 ^ 33)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (hp0 : words ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 1)
    (hp2 : words ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 outerPos)
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_AFTER_INSERT)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap) (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ (t : State) (bs : Nat) (words' : BkzWord → Word),
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 20 ∧
      t.pc = pcAt REENTRY_INIT_IDX ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words' w) ∧
      words' ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 1 ∧
      words' ⟨.persist, PERSIST_TOUR⟩ = words ⟨.persist, PERSIST_TOUR⟩ ∧
      words' ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 (outerPos + 1) ∧
      words' ⟨.persist, PERSIST_CHANGED⟩ = BitVec.ofNat 64 1 ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  have hs := (bkzBlockSlices cfg).b33; unfold blk33_w2AfterInsert at hs
  simp only [hw3, Bool.false_eq_true, ↓reduceIte] at hs
  have ⟨p0, hs⟩ := hs.seq_cons_eq (next := 5882) (by unfold IDX_W2_AFTER_INSERT; rw [len_loadWordAddrConst])
  have ⟨p1, hs⟩ := hs.seq_cons_eq (next := 5885) rfl
  have ⟨p2, hs⟩ := hs.seq_cons_eq (next := 5887) (by rw [len_gateNe])
  have ⟨_, hs⟩ := hs.seq_cons_eq (next := 5889) rfl
  have ⟨_, hs⟩ := hs.seq_cons_eq (next := 5904) (by rw [len_loadCellPtrReg])
  have ⟨_, hs⟩ := hs.seq_cons_eq (next := 5912) (by rw [len_loadCellPtrConst])
  have ⟨_, hs⟩ := hs.seq_cons_eq (next := 5913) rfl
  have ⟨_, hs⟩ := hs.seq_cons_eq (next := 5921) (by rw [len_loadWordAddrConst])
  have ⟨_, hs⟩ := hs.seq_cons_eq (next := 5922) rfl
  have ⟨_, hs⟩ := hs.seq_cons_eq (next := 5937) (by rw [len_loadCellPtrReg])
  have ⟨_, hs⟩ := hs.seq_cons_eq (next := 5945) (by rw [len_loadCellPtrConst])
  have ⟨pTail, _⟩ := hs.seq_cons_eq (next := 5951) rfl
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 8; decide
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions)
    (start := 5874) (by omega) .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0
    (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p0 s0 hpc h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
    (idx := 5882) (by omega) .x21 .x0 (by decide) 1 p1.head s1 hpc1
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 1 := by rw [hr2_21, getReg_x0]; decide
  have h2_18 := (hr2 .x18 (by decide)).trans hr1_18
  obtain ⟨s3, hc2, hpc3, hreal3, hcf3, hr3⟩ := ex_store_persist (cfg := cfg) (regions := regions)
    (idx := 5883) (j := 3) (by omega) .x21 (by decide) p1.tail.head s2 hpc2 (hreal0.of_mem_eq (hm1.trans hm0)) acc h2_18
  obtain ⟨s4, hc3, hpc4, hm3, hr4_22, hr4⟩ := ex_load_persist (cfg := cfg) (regions := regions)
    (idx := 5884) (j := 0) (by omega) .x22 (by decide) (by decide) p1.tail.tail.head s3 hpc3 hreal3 acc ((hr3 .x18).trans h2_18)
  have h4_22 : s4.getReg .x22 = BitVec.ofNat 64 1 := by rw [hr4_22]; simp [updateMap]; simpa [PERSIST_ACTIVE] using hp0
  have h4_21 := (hr4 .x21 (by decide)).trans ((hr3 .x21).trans h2_21)
  obtain ⟨s5, g1, hc4, hg1, hpc5, hm4, hr5⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_W2_AFTER_INS_OUTER; omega) .x22 .x21 p2 s4 hpc4
  have heq : s4.getReg .x22 = s4.getReg .x21 := by rw [h4_22, h4_21]
  simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte] at hg1 hpc5; subst hg1
  have hreal5 := hreal3.of_mem_eq (hm4.trans hm3)
  have h5_18 := (hr5 .x18).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18).trans h2_18))
  have h5_29 := (hr5 .x29).trans ((hr4 .x29 (by decide)).trans ((hr3 .x29).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29))))
  have h5_30 := (hr5 .x30).trans ((hr4 .x30 (by decide)).trans ((hr3 .x30).trans ((hr2 .x30 (by decide)).trans ((hr1 .x30 (by decide)).trans h30))))
  have pOut := pTail.tail.tail
  obtain ⟨s6, hc5, hpc6, hm5, hr6_22, hr6⟩ := ex_load_persist (cfg := cfg) (regions := regions)
    (idx := 5947) (j := 2) (by omega) .x22 (by decide) (by decide) pOut.head s5 hpc5 hreal5 acc h5_18
  obtain ⟨s7, hc6, hpc7, hm6, hr7_22, hr7⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
    (idx := 5948) (by omega) .x22 .x22 (by decide) 1 pOut.tail.head s6 hpc6
  have h7_22 : s7.getReg .x22 = BitVec.ofNat 64 (outerPos + 1) := by
    rw [hr7_22, hr6_22]
    simp only [updateMap, show (⟨.persist, 2⟩ : BkzWord) ≠ ⟨.persist, 3⟩ by decide, ↓reduceIte]
    rw [show words ⟨.persist, 2⟩ = BitVec.ofNat 64 outerPos from by simpa [PERSIST_POS] using hp2]
    exact bv_add_one
  have h7_18 := (hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans h5_18)
  obtain ⟨s8, hc7, hpc8, hreal8, hcf8, hr8⟩ := ex_store_persist (cfg := cfg) (regions := regions)
    (idx := 5949) (j := 2) (by omega) .x22 (by decide) pOut.tail.tail.head s7 hpc7
    (hreal5.of_mem_eq (hm6.trans hm5)) acc h7_18
  obtain ⟨s9, hc8, hpc9, hm8, hr9⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
    (cur := 5950) (tgt := REENTRY_INIT_IDX) (by omega) (by unfold REENTRY_INIT_IDX; omega)
    pOut.tail.tail.tail.head s8 hpc8
  have hreal9 := hreal8.of_mem_eq hm8
  refine ⟨s9, _, _, (((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7).trans hc8,
    by omega, hpc9, hreal9.toBase, hreal9.wordVal,
    by simp [updateMap, PERSIST_ACTIVE]; simpa [PERSIST_ACTIVE] using hp0,
    by simp [updateMap, PERSIST_TOUR],
    by simp [updateMap, PERSIST_POS, h7_22],
    by simp [updateMap, PERSIST_CHANGED, h2_21],
    ((((SlotsBelowEq.of_mem_eq (hm1.trans hm0)).trans (SlotsBelowEq.of_controlFrame (by omega) hcf3)).trans
      (SlotsBelowEq.of_mem_eq ((hm6.trans hm5).trans (hm4.trans hm3)))).trans
      (SlotsBelowEq.of_controlFrame (by omega) hcf8)).trans (SlotsBelowEq.of_mem_eq hm8),
    (hr9 .x29).trans ((hr8 .x29).trans ((hr7 .x29 (by decide)).trans ((hr6 .x29 (by decide)).trans h5_29))),
    (hr9 .x30).trans ((hr8 .x30).trans ((hr7 .x30 (by decide)).trans ((hr6 .x30 (by decide)).trans h5_30)))⟩

/-- Block 33 (`w2_after_insert`, `mode = 2` inner path, `5874..5946`): sets `outerChanged := 1`,
`innerChanged := 1`, snapshots `bkzC[0] := D[activeM]` and `bkzC[1] := D[outerPos]`, and jumps to `REENTRY_INIT_IDX`. -/
theorem blk33_w2AfterInsert_inner_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k outerPos activeM : Nat}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = false) (hβ2 : 2 ≤ cfg.beta) (hpm : outerPos < activeM) (hmk : activeM ≤ k)
    (hk1024 : k ≤ cfg.maxDim)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (hp0 : words ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 2)
    (hp2 : words ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 outerPos)
    (hp4 : words ⟨.persist, PERSIST_INNER_M⟩ = BitVec.ofNat 64 activeM)
    (hDm_lt : (baseCells ⟨.determinant, activeM⟩).natAbs < 2 ^ (32 * detLimbBound cfg))
    (hDp_lt : (baseCells ⟨.determinant, outerPos⟩).natAbs < 2 ^ (32 * detLimbBound cfg))
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_AFTER_INSERT)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap) (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ (t : State) (bs cy : Nat) (words' : BkzWord → Word),
      Cps (bkzImage cfg) regions s0 t bs cy ∧
      bs ≤ 12 * detLimbBound cfg + 120 ∧ cy ≤ 12 * detLimbBound cfg + 120 ∧
      t.pc = pcAt REENTRY_INIT_IDX ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words' w) ∧
      words' ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 2 ∧
      words' ⟨.persist, PERSIST_TOUR⟩ = words ⟨.persist, PERSIST_TOUR⟩ ∧
      words' ⟨.persist, PERSIST_POS⟩ = words ⟨.persist, PERSIST_POS⟩ ∧
      words' ⟨.persist, PERSIST_CHANGED⟩ = BitVec.ofNat 64 1 ∧
      words' ⟨.persist, PERSIST_INNER_M⟩ = words ⟨.persist, PERSIST_INNER_M⟩ ∧
      words' ⟨.persist, PERSIST_INNER_TOUR⟩ = words ⟨.persist, PERSIST_INNER_TOUR⟩ ∧
      words' ⟨.persist, PERSIST_INNER_POS⟩ = words ⟨.persist, PERSIST_INNER_POS⟩ ∧
      words' ⟨.persist, PERSIST_INNER_CHANGED⟩ = BitVec.ofNat 64 1 ∧
      (Digit32Cell.Valid t ((AnyCell.bkz ⟨.bkzC, 0⟩).pointer cfg heap) cfg.capC ∧
       Digit32Cell.value t ((AnyCell.bkz ⟨.bkzC, 0⟩).pointer cfg heap) = baseCells ⟨.determinant, activeM⟩) ∧
      (Digit32Cell.Valid t ((AnyCell.bkz ⟨.bkzC, 1⟩).pointer cfg heap) cfg.capC ∧
       Digit32Cell.value t ((AnyCell.bkz ⟨.bkzC, 1⟩).pointer cfg heap) = baseCells ⟨.determinant, outerPos⟩) ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  have hs := (bkzBlockSlices cfg).b33; unfold blk33_w2AfterInsert at hs
  simp only [hw3, Bool.false_eq_true, ↓reduceIte] at hs
  have ⟨p0, hs⟩ := hs.seq_cons_eq (next := 5882) (by unfold IDX_W2_AFTER_INSERT; rw [len_loadWordAddrConst])
  have ⟨p1, hs⟩ := hs.seq_cons_eq (next := 5885) rfl
  have ⟨p2, hs⟩ := hs.seq_cons_eq (next := 5887) (by rw [len_gateNe])
  have ⟨p3, hs⟩ := hs.seq_cons_eq (next := 5889) rfl
  have ⟨p4, hs⟩ := hs.seq_cons_eq (next := 5904) (by rw [len_loadCellPtrReg])
  have ⟨p5, hs⟩ := hs.seq_cons_eq (next := 5912) (by rw [len_loadCellPtrConst])
  have ⟨p6, hs⟩ := hs.seq_cons_eq (next := 5913) rfl
  have ⟨p7, hs⟩ := hs.seq_cons_eq (next := 5921) (by rw [len_loadWordAddrConst])
  have ⟨p8, hs⟩ := hs.seq_cons_eq (next := 5922) rfl
  have ⟨p9, hs⟩ := hs.seq_cons_eq (next := 5937) (by rw [len_loadCellPtrReg])
  have ⟨p10, hs⟩ := hs.seq_cons_eq (next := 5945) (by rw [len_loadCellPtrConst])
  have ⟨p11, _⟩ := hs.seq_cons_eq (next := 5951) rfl
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  have hmax1024 : cfg.maxDim ≤ 1024 := hcfg.2.1
  have hcapC : detLimbBound cfg ≤ cfg.capC := by have := capC_ge hmax1024; omega
  have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 8; decide
  have hC0_p : (BkzCell.mk .bkzC 0).placed cfg := by show 0 < cfg.beta; omega
  have hC1_p : (BkzCell.mk .bkzC 1).placed cfg := by show 1 < cfg.beta; omega
  have hDm_p : (AnyCell.base ⟨.determinant, activeM⟩).placed cfg := by show activeM < 1025; omega
  have hDp_p : (AnyCell.base ⟨.determinant, outerPos⟩).placed cfg := by show outerPos < 1025; omega
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions)
    (start := 5874) (by omega) .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0
    (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p0 s0 hpc h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
    (idx := 5882) (by omega) .x21 .x0 (by decide) 1 p1.head s1 hpc1
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 1 := by rw [hr2_21, getReg_x0]; decide
  have h2_18 := (hr2 .x18 (by decide)).trans hr1_18
  obtain ⟨s3, hc2, hpc3, hreal3, hcf3, hr3⟩ := ex_store_persist (cfg := cfg) (regions := regions)
    (idx := 5883) (j := 3) (by omega) .x21 (by decide) p1.tail.head s2 hpc2 (hreal0.of_mem_eq (hm1.trans hm0)) acc h2_18
  obtain ⟨s4, hc3, hpc4, hm3, hr4_22, hr4⟩ := ex_load_persist (cfg := cfg) (regions := regions)
    (idx := 5884) (j := 0) (by omega) .x22 (by decide) (by decide) p1.tail.tail.head s3 hpc3 hreal3 acc ((hr3 .x18).trans h2_18)
  have h4_22 : s4.getReg .x22 = BitVec.ofNat 64 2 := by rw [hr4_22]; simp [updateMap]; simpa [PERSIST_ACTIVE] using hp0
  have h4_21 := (hr4 .x21 (by decide)).trans ((hr3 .x21).trans h2_21)
  obtain ⟨s5, g1, hc4, hg1, hpc5, hm4, hr5⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_W2_AFTER_INS_OUTER; omega) .x22 .x21 p2 s4 hpc4
  have hne : s4.getReg .x22 ≠ s4.getReg .x21 := by rw [h4_22, h4_21]; decide
  rw [ite_eq_left hne] at hg1 hpc5; subst hg1
  have hreal5 := hreal3.of_mem_eq (hm4.trans hm3)
  have h5_18 := (hr5 .x18).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18).trans h2_18))
  have h5_21 := (hr5 .x21).trans h4_21
  have h5_29 := (hr5 .x29).trans ((hr4 .x29 (by decide)).trans ((hr3 .x29).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29))))
  have h5_30 := (hr5 .x30).trans ((hr4 .x30 (by decide)).trans ((hr3 .x30).trans ((hr2 .x30 (by decide)).trans ((hr1 .x30 (by decide)).trans h30))))
  obtain ⟨s6, hc5, hpc6, hreal6, hcf6, hr6⟩ := ex_store_persist (cfg := cfg) (regions := regions)
    (idx := 5887) (j := 7) (by omega) .x21 (by decide) p3.head s5 hpc5 hreal5 acc h5_18
  obtain ⟨s7, hc6, hpc7, hm6, hr7_23, hr7⟩ := ex_load_persist (cfg := cfg) (regions := regions)
    (idx := 5888) (j := 4) (by omega) .x23 (by decide) (by decide) p3.tail.head s6 hpc6 hreal6 acc ((hr6 .x18).trans h5_18)
  have h7_23 : s7.getReg .x23 = BitVec.ofNat 64 activeM := by rw [hr7_23]; simp [updateMap]; simpa [PERSIST_INNER_M] using hp4
  have h7_29 := (hr7 .x29 (by decide)).trans ((hr6 .x29).trans h5_29)
  have h7_30 := (hr7 .x30 (by decide)).trans ((hr6 .x30).trans h5_30)
  obtain ⟨s8, hc7, hpc8, hm7, hr8_18, hr8⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions)
    (start := 5889) (by omega) .x18 .x23 (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (by decide) (by decide) p4 s7 hpc7 h7_29 h7_23
  obtain ⟨s9, hc8, hpc9, hm8, hr9_20, hr9⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions)
    (start := 5904) (by omega) .x20 (by decide) (by decide) (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg) 0
    (bkzCell_const_lt cfg hcfg ⟨.bkzC, 0⟩ hC0_p) p5 s8 hpc8 ((hr8 .x29 (by decide) (by decide)).trans h7_29)
  have hreal9 := hreal6.of_mem_eq (hm8.trans (hm7.trans hm6))
  have h9_29 := (hr9 .x29 (by decide)).trans ((hr8 .x29 (by decide) (by decide)).trans h7_29)
  have h9_30 := (hr9 .x30 (by decide)).trans ((hr8 .x30 (by decide) (by decide)).trans h7_30)
  have h9_18 : s9.getReg .x18 = (AnyCell.base ⟨.determinant, activeM⟩).pointer cfg heap :=
    (hr9 .x18 (by decide)).trans hr8_18
  have h9_20 : s9.getReg .x20 = (AnyCell.bkz ⟨.bkzC, 0⟩).pointer cfg heap := by
    rw [hr9_20]; unfold AnyCell.pointer BkzCell.pointer BkzCell.offset BkzCellKind.base BkzCellKind.stride; rfl
  have hLenDm := hreal9.usedLength_le (ac := .base ⟨.determinant, activeM⟩) hDm_p trivial (detLimbBound_pos cfg) hDm_lt
  obtain ⟨s10, hCp1, _⟩ := call_copy_live (by omega) p6.head s9 hpc9 hreal9 acc
    (.base ⟨.determinant, activeM⟩) (.bkz ⟨.bkzC, 0⟩) hDm_p trivial hC0_p (by intro h; cases h) h9_18 h9_20
    (Digit32Cell.usedLength s9 ((AnyCell.base ⟨.determinant, activeM⟩).pointer cfg heap)) rfl (by change _ ≤ cfg.capC; omega)
  have h10_29 := (hCp1.registers .x29 (Or.inl rfl)).trans h9_29; have h10_30 := (hCp1.registers .x30 (Or.inr rfl)).trans h9_30
  -- Second copy: D[outerPos] -> bkzC[1]
  obtain ⟨s11, hc10, hpc11, hm10, hr11_18, hr11⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions)
    (start := 5913) (by omega) .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0
    (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p7 s10 hCp1.pc h10_29
  obtain ⟨s12, hc11, hpc12, hm11, hr12_23, hr12⟩ := ex_load_persist (cfg := cfg) (regions := regions)
    (idx := 5921) (j := 2) (by omega) .x23 (by decide) (by decide) p8.head s11 hpc11 (hCp1.realizes.of_mem_eq hm10) acc hr11_18
  have h12_23 : s12.getReg .x23 = BitVec.ofNat 64 outerPos := by rw [hr12_23]; simp [updateMap]; simpa [PERSIST_POS] using hp2
  have h12_29 := (hr12 .x29 (by decide)).trans ((hr11 .x29 (by decide)).trans h10_29)
  have h12_30 := (hr12 .x30 (by decide)).trans ((hr11 .x30 (by decide)).trans h10_30)
  obtain ⟨s13, hc12, hpc13, hm12, hr13_18, hr13⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions)
    (start := 5922) (by omega) .x18 .x23 (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (by decide) (by decide) p9 s12 hpc12 h12_29 h12_23
  obtain ⟨s14, hc13, hpc14, hm13, hr14_20, hr14⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions)
    (start := 5937) (by omega) .x20 (by decide) (by decide) (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg) 1
    (bkzCell_const_lt cfg hcfg ⟨.bkzC, 1⟩ hC1_p) p10 s13 hpc13 ((hr13 .x29 (by decide) (by decide)).trans h12_29)
  have hreal14 := hCp1.realizes.of_mem_eq (hm13.trans (hm12.trans (hm11.trans hm10)))
  have h14_29 := (hr14 .x29 (by decide)).trans ((hr13 .x29 (by decide) (by decide)).trans h12_29)
  have h14_30 := (hr14 .x30 (by decide)).trans ((hr13 .x30 (by decide) (by decide)).trans h12_30)
  have h14_18 : s14.getReg .x18 = (AnyCell.base ⟨.determinant, outerPos⟩).pointer cfg heap :=
    (hr14 .x18 (by decide)).trans hr13_18
  have h14_20 : s14.getReg .x20 = (AnyCell.bkz ⟨.bkzC, 1⟩).pointer cfg heap := by
    rw [hr14_20]; unfold AnyCell.pointer BkzCell.pointer BkzCell.offset BkzCellKind.base BkzCellKind.stride; rfl
  have hLenDp := hreal14.usedLength_le (ac := .base ⟨.determinant, outerPos⟩) hDp_p trivial (detLimbBound_pos cfg) (by simp [updateMap, cells0]; exact hDp_lt)
  obtain ⟨s15, hCp2, _⟩ := call_copy_live (by omega) p11.head s14 hpc14 hreal14 acc
    (.base ⟨.determinant, outerPos⟩) (.bkz ⟨.bkzC, 1⟩) hDp_p trivial hC1_p (by intro h; cases h) h14_18 h14_20
    (Digit32Cell.usedLength s14 ((AnyCell.base ⟨.determinant, outerPos⟩).pointer cfg heap)) rfl (by change _ ≤ cfg.capC; omega)
  obtain ⟨s16, hc15, hpc16, hm15, hr16⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
    (cur := 5946) (tgt := REENTRY_INIT_IDX) (by omega) (by unfold REENTRY_INIT_IDX; omega)
    p11.tail.head s15 hCp2.pc
  have hreal16 := hCp2.realizes.of_mem_eq hm15
  have hbase16 : CellHeap64.Realizes s16 heap baseCells := by
    intro c hc
    simpa [updateMap, cells0] using hreal16.toBase c hc
  have hC0_16 : Digit32Cell.Valid s16 ((AnyCell.bkz ⟨.bkzC, 0⟩).pointer cfg heap) cfg.capC ∧
      Digit32Cell.value s16 ((AnyCell.bkz ⟨.bkzC, 0⟩).pointer cfg heap) = baseCells ⟨.determinant, activeM⟩ := by
    have := hreal16.cellValid (.bkz ⟨.bkzC, 0⟩) hC0_p (Or.inl (Or.inr rfl))
    simpa [updateMap, show (AnyCell.bkz ⟨.bkzC, 0⟩) ≠ (.bkz ⟨.bkzC, 1⟩) by decide, cells0,
      AnyCell.capacity, BkzCellKind.capacity] using this
  have hC1_16 : Digit32Cell.Valid s16 ((AnyCell.bkz ⟨.bkzC, 1⟩).pointer cfg heap) cfg.capC ∧
      Digit32Cell.value s16 ((AnyCell.bkz ⟨.bkzC, 1⟩).pointer cfg heap) = baseCells ⟨.determinant, outerPos⟩ := by
    have := hreal16.cellValid (.bkz ⟨.bkzC, 1⟩) hC1_p (Or.inr rfl)
    simpa [updateMap, cells0, AnyCell.capacity, BkzCellKind.capacity] using this
  have hsl : SlotsBelowEq heap 48 s0 s16 :=
    ((((((((SlotsBelowEq.of_mem_eq (hm1.trans hm0)).trans (SlotsBelowEq.of_controlFrame (by omega) hcf3)).trans
      (SlotsBelowEq.of_mem_eq (hm4.trans hm3))).trans (SlotsBelowEq.of_controlFrame (by omega) hcf6)).trans
      (SlotsBelowEq.of_mem_eq (hm8.trans (hm7.trans hm6)))).trans (SlotsBelowEq.of_controlFrame (by omega) hCp1.controls)).trans
      (SlotsBelowEq.of_mem_eq (hm13.trans (hm12.trans (hm11.trans hm10))))).trans
      (SlotsBelowEq.of_controlFrame (by omega) hCp2.controls)).trans (SlotsBelowEq.of_mem_eq hm15)
  refine ⟨s16, _, _, _,
    (((((((((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7).trans hc8).trans hCp1.execution).trans hc10).trans hc11).trans hc12).trans hc13).trans hCp2.execution |>.trans hc15,
    by omega, by omega, hpc16, hbase16, hreal16.wordVal,
    by simp [updateMap, PERSIST_ACTIVE]; simpa [PERSIST_ACTIVE] using hp0,
    by simp [updateMap, PERSIST_TOUR],
    by simp [updateMap, PERSIST_POS],
    by simp [updateMap, PERSIST_CHANGED, h2_21],
    by simp [updateMap, PERSIST_INNER_M],
    by simp [updateMap, PERSIST_INNER_TOUR],
    by simp [updateMap, PERSIST_INNER_POS],
    by simp [updateMap, PERSIST_INNER_CHANGED, h5_21],
    hC0_16, hC1_16, hsl,
    (hr16 .x29).trans ((hCp2.registers .x29 (Or.inl rfl)).trans h14_29),
    (hr16 .x30).trans ((hCp2.registers .x30 (Or.inr rfl)).trans h14_30)⟩

/-- Block 34 (`w2_after_noimp`, `5951..5970`):
- `mode = 1` → advances `outerPos := outerPos + 1`, jumps to `IDX_W2_OUTER_LOOP`;
- `mode = 2` → advances `innerPos := innerPos + 1`, jumps to `IDX_W2_INNER_LOOP`. -/
theorem blk34_w2AfterNoImp_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k mode outerPos innerPos : Nat}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = false) (hmode : mode = 1 ∨ mode = 2)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (hp0 : words ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 mode)
    (hp2 : words ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 outerPos)
    (hp6 : words ⟨.persist, PERSIST_INNER_POS⟩ = BitVec.ofNat 64 innerPos)
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_AFTER_NOIMP)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap) (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ (t : State) (bs : Nat) (words' : BkzWord → Word),
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 20 ∧
      t.pc = pcAt (if mode = 1 then IDX_W2_OUTER_LOOP else IDX_W2_INNER_LOOP) ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words' w) ∧
      (mode = 1 →
        words' ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 (outerPos + 1) ∧
        ∀ i < 8, i ≠ PERSIST_POS → words' ⟨.persist, i⟩ = words ⟨.persist, i⟩) ∧
      (mode = 2 →
        words' ⟨.persist, PERSIST_INNER_POS⟩ = BitVec.ofNat 64 (innerPos + 1) ∧
        ∀ i < 8, i ≠ PERSIST_INNER_POS → words' ⟨.persist, i⟩ = words ⟨.persist, i⟩) ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  have hs := (bkzBlockSlices cfg).b34; unfold blk34_w2AfterNoImp at hs
  simp only [hw3, Bool.false_eq_true, ↓reduceIte] at hs
  have ⟨p0, hs⟩ := hs.seq_cons_eq (next := 5959) (by unfold IDX_W2_AFTER_NOIMP; rw [len_loadWordAddrConst])
  have ⟨p1, hs⟩ := hs.seq_cons_eq (next := 5961) rfl
  have ⟨p2, hs⟩ := hs.seq_cons_eq (next := 5963) (by rw [len_gateNe])
  have ⟨p3, _⟩ := hs.seq_cons_eq (next := 5971) rfl
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 8; decide
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions)
    (start := 5951) (by omega) .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0
    (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p0 s0 hpc h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_load_persist (cfg := cfg) (regions := regions)
    (idx := 5959) (j := 0) (by omega) .x21 (by decide) (by decide) p1.head s1 hpc1 (hreal0.of_mem_eq hm0) acc hr1_18
  obtain ⟨s3, hc2, hpc3, hm2, hr3_22, hr3⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
    (idx := 5960) (by omega) .x22 .x0 (by decide) 1 p1.tail.head s2 hpc2
  have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 mode := (hr3 .x21 (by decide)).trans (hr2_21.trans hp0)
  have h3_22 : s3.getReg .x22 = BitVec.ofNat 64 1 := by rw [hr3_22, getReg_x0]; decide
  have h3_18 := (hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans hr1_18)
  have h3_29 := (hr3 .x29 (by decide)).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29))
  have h3_30 := (hr3 .x30 (by decide)).trans ((hr2 .x30 (by decide)).trans ((hr1 .x30 (by decide)).trans h30))
  obtain ⟨s4, g1, hc3, hg1, hpc4, hm3, hr4⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_W2_NOIMP_OUTER; omega) .x21 .x22 p2 s3 hpc3
  have hm04 : s4.mem = s0.mem := hm3.trans (hm2.trans (hm1.trans hm0))
  have h4_18 := (hr4 .x18).trans h3_18
  have h4_29 := (hr4 .x29).trans h3_29; have h4_30 := (hr4 .x30).trans h3_30
  rcases hmode with rfl | rfl
  · have heq : s3.getReg .x21 = s3.getReg .x22 := by rw [h3_21, h3_22]
    simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte] at hg1 hpc4; subst hg1
    have pOut := p3.tail.tail.tail.tail
    obtain ⟨s5, hc4, hpc5, hm4, hr5_23, hr5⟩ := ex_load_persist (cfg := cfg) (regions := regions)
      (idx := 5967) (j := 2) (by omega) .x23 (by decide) (by decide) pOut.head s4 hpc4 (hreal0.of_mem_eq hm04) acc h4_18
    obtain ⟨s6, hc5, hpc6, hm5, hr6_23, hr6⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
      (idx := 5968) (by omega) .x23 .x23 (by decide) 1 pOut.tail.head s5 hpc5
    have h6_23 : s6.getReg .x23 = BitVec.ofNat 64 (outerPos + 1) := by rw [hr6_23, hr5_23.trans hp2]; exact bv_add_one
    obtain ⟨s7, hc6, hpc7, hreal7, hcf7, hr7⟩ := ex_store_persist (cfg := cfg) (regions := regions)
      (idx := 5969) (j := 2) (by omega) .x23 (by decide) pOut.tail.tail.head s6 hpc6
      (hreal0.of_mem_eq (hm5.trans (hm4.trans hm04))) acc ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans h4_18))
    obtain ⟨s8, hc7, hpc8, hm7, hr8⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
      (cur := 5970) (tgt := IDX_W2_OUTER_LOOP) (by omega) (by unfold IDX_W2_OUTER_LOOP; omega)
      pOut.tail.tail.tail.head s7 hpc7
    have hreal8 := hreal7.of_mem_eq hm7
    refine ⟨s8, _, _, ((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7,
      by omega, by simp; exact hpc8, hreal8.toBase, hreal8.wordVal,
      fun _ => ⟨by simp [updateMap, PERSIST_POS, h6_23],
                fun i _ hne => by have hw : (⟨.persist, i⟩ : BkzWord) ≠ ⟨.persist, 2⟩ := (by intro h; cases h; exact hne rfl); simp [updateMap, hw]⟩,
      fun h => by omega,
      ((SlotsBelowEq.of_mem_eq (hm5.trans (hm4.trans hm04))).trans (SlotsBelowEq.of_controlFrame (by omega) hcf7)).trans
        (SlotsBelowEq.of_mem_eq hm7),
      (hr8 .x29).trans ((hr7 .x29).trans ((hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans h4_29))),
      (hr8 .x30).trans ((hr7 .x30).trans ((hr6 .x30 (by decide)).trans ((hr5 .x30 (by decide)).trans h4_30)))⟩
  · have hne : s3.getReg .x21 ≠ s3.getReg .x22 := by rw [h3_21, h3_22]; decide
    rw [ite_eq_left hne] at hg1 hpc4; subst hg1
    obtain ⟨s5, hc4, hpc5, hm4, hr5_23, hr5⟩ := ex_load_persist (cfg := cfg) (regions := regions)
      (idx := 5963) (j := 6) (by omega) .x23 (by decide) (by decide) p3.head s4 hpc4 (hreal0.of_mem_eq hm04) acc h4_18
    obtain ⟨s6, hc5, hpc6, hm5, hr6_23, hr6⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
      (idx := 5964) (by omega) .x23 .x23 (by decide) 1 p3.tail.head s5 hpc5
    have h6_23 : s6.getReg .x23 = BitVec.ofNat 64 (innerPos + 1) := by rw [hr6_23, hr5_23.trans hp6]; exact bv_add_one
    obtain ⟨s7, hc6, hpc7, hreal7, hcf7, hr7⟩ := ex_store_persist (cfg := cfg) (regions := regions)
      (idx := 5965) (j := 6) (by omega) .x23 (by decide) p3.tail.tail.head s6 hpc6
      (hreal0.of_mem_eq (hm5.trans (hm4.trans hm04))) acc ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans h4_18))
    obtain ⟨s8, hc7, hpc8, hm7, hr8⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
      (cur := 5966) (tgt := IDX_W2_INNER_LOOP) (by omega) (by unfold IDX_W2_INNER_LOOP; omega)
      p3.tail.tail.tail.head s7 hpc7
    have hreal8 := hreal7.of_mem_eq hm7
    refine ⟨s8, _, _, ((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7,
      by omega, by simp; exact hpc8, hreal8.toBase, hreal8.wordVal,
      fun h => by omega,
      fun _ => ⟨by simp [updateMap, PERSIST_INNER_POS, h6_23],
                fun i _ hne => by have hw : (⟨.persist, i⟩ : BkzWord) ≠ ⟨.persist, 6⟩ := (by intro h; cases h; exact hne rfl); simp [updateMap, hw]⟩,
      ((SlotsBelowEq.of_mem_eq (hm5.trans (hm4.trans hm04))).trans (SlotsBelowEq.of_controlFrame (by omega) hcf7)).trans
        (SlotsBelowEq.of_mem_eq hm7),
      (hr8 .x29).trans ((hr7 .x29).trans ((hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans h4_29))),
      (hr8 .x30).trans ((hr7 .x30).trans ((hr6 .x30 (by decide)).trans ((hr5 .x30 (by decide)).trans h4_30)))⟩

/-- Block 35 (`w2_outer_tour_end`, `5971..6003`): advances `outerTour`; fast-forwards Stage-A to Stage-B
on unchanged Stage-A tour, or exits to `IDX_EXIT` on unchanged Stage-B tour or when `outerTour + 1 ≥ cfg.tours`. -/
theorem blk35_w2OuterTourEnd_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k outerTour : Nat} (outerChanged : Bool)
    (hcfg : cfg.valid) (htour_lt : outerTour < cfg.tours)
    (ht1_lt : cfg.tours1 < cfg.tours) (ht_lt : cfg.tours < 2 ^ 33)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (hp1 : words ⟨.persist, PERSIST_TOUR⟩ = BitVec.ofNat 64 outerTour)
    (hp3 : words ⟨.persist, PERSIST_CHANGED⟩ = BitVec.ofNat 64 (if outerChanged then 1 else 0))
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_OUTER_TOUR_END)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap) (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    let nextTour : Nat := if !outerChanged && decide (outerTour < cfg.tours1) then cfg.tours1 else outerTour + 1
    let doExit : Bool := (!outerChanged && decide (cfg.tours1 ≤ outerTour)) || decide (cfg.tours ≤ nextTour)
    ∃ (t : State) (bs : Nat) (words' : BkzWord → Word),
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 40 ∧
      t.pc = pcAt (if doExit then IDX_EXIT else IDX_W2_OUTER_LOOP) ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words' w) ∧
      (doExit = false →
        words' ⟨.persist, PERSIST_ACTIVE⟩ = words ⟨.persist, PERSIST_ACTIVE⟩ ∧
        words' ⟨.persist, PERSIST_TOUR⟩ = BitVec.ofNat 64 nextTour ∧
        words' ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 0 ∧
        words' ⟨.persist, PERSIST_CHANGED⟩ = BitVec.ofNat 64 0) ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  dsimp only
  let nextTour : Nat := if !outerChanged && decide (outerTour < cfg.tours1) then cfg.tours1 else outerTour + 1
  let doExit : Bool := (!outerChanged && decide (cfg.tours1 ≤ outerTour)) || decide (cfg.tours ≤ nextTour)
  have hs := (bkzBlockSlices cfg).b35; unfold blk35_w2OuterTourEnd at hs
  have ⟨p0, hs⟩ := hs.seq_cons_eq (next := 5979) (by unfold IDX_W2_OUTER_TOUR_END; rw [len_loadWordAddrConst])
  have ⟨p1, hs⟩ := hs.seq_cons_eq (next := 5983) rfl
  have ⟨p2, hs⟩ := hs.seq_cons_eq (next := 5985) (by rw [len_gateEq])
  have ⟨p3, hs⟩ := hs.seq_cons_eq (next := 5990) (by rw [len_loadConst5])
  have ⟨p4, hs⟩ := hs.seq_cons_eq (next := 5992) (by rw [len_gateLtu])
  have ⟨p5, hs⟩ := hs.seq_cons_eq (next := 5994) rfl
  have ⟨p6, hs⟩ := hs.seq_cons_eq (next := 5999) (by rw [len_loadConst5])
  have ⟨p7, hs⟩ := hs.seq_cons_eq (next := 6001) (by rw [len_gateLtu])
  have ⟨p8, _⟩ := hs.seq_cons_eq (next := 6004) rfl
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 8; decide
  -- Helper tail from IDX_W2_OUTER_CHECK_DONE (5994)
  have hcheck_tail : ∀ (sc : State) (wc : BkzWord → Word) (tval : Nat),
      tval < 2 ^ 33 → sc.pc = pcAt IDX_W2_OUTER_CHECK_DONE →
      sc.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap →
      sc.getReg .x21 = BitVec.ofNat 64 tval →
      sc.getReg .x29 = BitVec.ofNat 64 heap → sc.getReg .x30 = BitVec.ofNat 64 k →
      RealizesLive cfg sc heap (fun _ => False) cells0 wc →
      wc ⟨.persist, PERSIST_ACTIVE⟩ = words ⟨.persist, PERSIST_ACTIVE⟩ →
      wc ⟨.persist, PERSIST_TOUR⟩ = BitVec.ofNat 64 tval →
      ∃ (tc : State) (bsc : Nat) (wc' : BkzWord → Word), Cps (bkzImage cfg) regions sc tc bsc bsc ∧ bsc ≤ 12 ∧
        tc.pc = pcAt (if tval < cfg.tours then IDX_W2_OUTER_LOOP else IDX_EXIT) ∧
        CellHeap64.Realizes tc heap baseCells ∧
        (∀ w : BkzWord, w.placed cfg → tc.getMem (w.address cfg heap) = wc' w) ∧
        (tval < cfg.tours →
          wc' ⟨.persist, PERSIST_ACTIVE⟩ = words ⟨.persist, PERSIST_ACTIVE⟩ ∧
          wc' ⟨.persist, PERSIST_TOUR⟩ = BitVec.ofNat 64 tval ∧
          wc' ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 0 ∧
          wc' ⟨.persist, PERSIST_CHANGED⟩ = BitVec.ofNat 64 0) ∧
        SlotsBelowEq heap 48 sc tc ∧
        tc.getReg .x29 = BitVec.ofNat 64 heap ∧ tc.getReg .x30 = BitVec.ofNat 64 k := by
    intro sc wc tval htval hpcC h18C h21C h29C h30C hrealC hw0C hw1C
    obtain ⟨c1, hcC0, hpcC1, hmC0, hrC1_22, hrC1⟩ := ex_loadConst5 (whole := bkzImage cfg) (regions := regions)
      (start := 5994) (by omega) .x22 (by decide) cfg.tours ht_lt p6 sc hpcC
    have hc1_21 := (hrC1 .x21 (by decide)).trans h21C
    have hc1_18 := (hrC1 .x18 (by decide)).trans h18C
    have hc1_29 := (hrC1 .x29 (by decide)).trans h29C; have hc1_30 := (hrC1 .x30 (by decide)).trans h30C
    obtain ⟨c2, gC, hcC1, hgC, hpcC2, hmC1, hrC2⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
      (by omega) (by unfold IDX_EXIT; omega) .x21 .x22 p7 c1 hpcC1
    have hrealC2 := hrealC.of_mem_eq (hmC1.trans hmC0)
    have hc2_18 := (hrC2 .x18).trans hc1_18
    have hc2_29 := (hrC2 .x29).trans hc1_29; have hc2_30 := (hrC2 .x30).trans hc1_30
    by_cases hltT : tval < cfg.tours
    · have hlt : (c1.getReg .x21).toNat < (c1.getReg .x22).toNat := by
        rw [hc1_21, hrC1_22, bv_toNat_small (by omega), bv_toNat_small (by omega)]; exact hltT
      rw [ite_eq_left hlt] at hgC hpcC2; subst hgC
      obtain ⟨c3, hcC2, hpcC3, hrealC3, hcfC3, hrC3⟩ := ex_store_persist (cfg := cfg) (regions := regions)
        (idx := 6001) (j := 2) (by omega) .x0 (by decide) p8.head c2 hpcC2 hrealC2 acc hc2_18
      obtain ⟨c4, hcC3, hpcC4, hrealC4, hcfC4, hrC4⟩ := ex_store_persist (cfg := cfg) (regions := regions)
        (idx := 6002) (j := 3) (by omega) .x0 (by decide) p8.tail.head c3 hpcC3 hrealC3 acc ((hrC3 .x18).trans hc2_18)
      obtain ⟨c5, hcC4, hpcC5, hmC4, hrC5⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
        (cur := 6003) (tgt := IDX_W2_OUTER_LOOP) (by omega) (by unfold IDX_W2_OUTER_LOOP; omega)
        p8.tail.tail.head c4 hpcC4
      have hrealC5 := hrealC4.of_mem_eq hmC4
      refine ⟨c5, _, _, (((hcC0.trans hcC1).trans hcC2).trans hcC3).trans hcC4, by omega,
        by rw [ite_eq_left hltT]; exact hpcC5, hrealC5.toBase, hrealC5.wordVal,
        fun _ => ⟨by simp [updateMap, PERSIST_ACTIVE]; simpa [PERSIST_ACTIVE] using hw0C,
                  by simp [updateMap, PERSIST_TOUR]; simpa [PERSIST_TOUR] using hw1C,
                  by simp [updateMap, PERSIST_POS, getReg_x0], by simp [updateMap, PERSIST_CHANGED, getReg_x0]⟩,
        (((SlotsBelowEq.of_mem_eq (hmC1.trans hmC0)).trans (SlotsBelowEq.of_controlFrame (by omega) hcfC3)).trans
          (SlotsBelowEq.of_controlFrame (by omega) hcfC4)).trans (SlotsBelowEq.of_mem_eq hmC4),
        (hrC5 .x29).trans ((hrC4 .x29).trans ((hrC3 .x29).trans hc2_29)),
        (hrC5 .x30).trans ((hrC4 .x30).trans ((hrC3 .x30).trans hc2_30))⟩
    · have hnot : ¬ ((c1.getReg .x21).toNat < (c1.getReg .x22).toNat) := by
        rw [hc1_21, hrC1_22, bv_toNat_small (by omega), bv_toNat_small (by omega)]; exact hltT
      rw [ite_eq_right hnot] at hgC hpcC2; subst hgC
      exact ⟨c2, _, wc, hcC0.trans hcC1, by omega, by rw [ite_eq_right hltT]; exact hpcC2,
        hrealC2.toBase, hrealC2.wordVal, fun h => absurd h hltT, SlotsBelowEq.of_mem_eq (hmC1.trans hmC0), hc2_29, hc2_30⟩
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions)
    (start := 5971) (by omega) .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0
    (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p0 s0 hpc h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_load_persist (cfg := cfg) (regions := regions)
    (idx := 5979) (j := 1) (by omega) .x21 (by decide) (by decide) p1.head s1 hpc1 (hreal0.of_mem_eq hm0) acc hr1_18
  obtain ⟨s3, hc2, hpc3, hm2, hr3_21, hr3⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
    (idx := 5980) (by omega) .x21 .x21 (by decide) 1 p1.tail.head s2 hpc2
  have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 (outerTour + 1) := by rw [hr3_21, hr2_21.trans hp1]; exact bv_add_one
  have h3_18 := (hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans hr1_18)
  have h3_29 := (hr3 .x29 (by decide)).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29))
  have h3_30 := (hr3 .x30 (by decide)).trans ((hr2 .x30 (by decide)).trans ((hr1 .x30 (by decide)).trans h30))
  obtain ⟨s4, hc3, hpc4, hreal4, hcf4, hr4⟩ := ex_store_persist (cfg := cfg) (regions := regions)
    (idx := 5981) (j := 1) (by omega) .x21 (by decide) p1.tail.tail.head s3 hpc3
    (hreal0.of_mem_eq (hm2.trans (hm1.trans hm0))) acc h3_18
  obtain ⟨s5, hc4, hpc5, hm4, hr5_22, hr5⟩ := ex_load_persist (cfg := cfg) (regions := regions)
    (idx := 5982) (j := 3) (by omega) .x22 (by decide) (by decide) p1.tail.tail.tail.head s4 hpc4 hreal4 acc ((hr4 .x18).trans h3_18)
  have h5_22 : s5.getReg .x22 = BitVec.ofNat 64 (if outerChanged then 1 else 0) := by
    rw [hr5_22]; simp [updateMap]; simpa [PERSIST_CHANGED] using hp3
  obtain ⟨s6, g1, hc5, hg1, hpc6, hm5, hr6⟩ := gateEq_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_W2_OUTER_CHECK_DONE; omega) .x22 .x0 p2 s5 hpc5
  have hreal6 := hreal4.of_mem_eq (hm5.trans hm4)
  have h6_18 := (hr6 .x18).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18).trans h3_18))
  have h6_21 := (hr6 .x21).trans ((hr5 .x21 (by decide)).trans ((hr4 .x21).trans h3_21))
  have h6_29 := (hr6 .x29).trans ((hr5 .x29 (by decide)).trans ((hr4 .x29).trans h3_29))
  have h6_30 := (hr6 .x30).trans ((hr5 .x30 (by decide)).trans ((hr4 .x30).trans h3_30))
  have hsl06 : SlotsBelowEq heap 48 s0 s6 :=
    ((SlotsBelowEq.of_mem_eq (hm2.trans (hm1.trans hm0))).trans (SlotsBelowEq.of_controlFrame (by omega) hcf4)).trans
      (SlotsBelowEq.of_mem_eq (hm5.trans hm4))
  cases outerChanged with
  | true =>
    have hne : s5.getReg .x22 ≠ s5.getReg .x0 := by rw [h5_22, getReg_x0]; decide
    rw [ite_eq_right hne] at hg1 hpc6; subst hg1
    obtain ⟨tc, bsc, wc', hcC, hbsc, hpcC, hRealC, hWC, hOkC, hslC, h29C, h30C⟩ :=
      hcheck_tail s6 _ (outerTour + 1) (by omega) hpc6 h6_18 h6_21 h6_29 h6_30 hreal6
        (by simp [updateMap, PERSIST_ACTIVE]) (by simp [updateMap, PERSIST_TOUR, h3_21])
    refine ⟨tc, _, wc', (((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hcC, by omega,
      ?_, hRealC, hWC, ?_, hsl06.trans hslC, h29C, h30C⟩
    · by_cases h : outerTour + 1 < cfg.tours
      · simpa [h, Nat.not_le.mpr h] using hpcC
      · simpa [h, Nat.le_of_not_lt h] using hpcC
    · intro hne_exit
      have h : outerTour + 1 < cfg.tours := by
        by_contra hc; simp [Nat.le_of_not_lt hc] at hne_exit
      simpa using hOkC h
  | false =>
    have heq : s5.getReg .x22 = s5.getReg .x0 := by rw [h5_22, getReg_x0]; rfl
    rw [ite_eq_left heq] at hg1 hpc6; subst hg1
    obtain ⟨s7, hc6, hpc7, hm6, hr7_23, hr7⟩ := ex_loadConst5 (whole := bkzImage cfg) (regions := regions)
      (start := 5985) (by omega) .x23 (by decide) (cfg.tours1 + 1) (by omega) p3 s6 hpc6
    have h7_21 := (hr7 .x21 (by decide)).trans h6_21
    have h7_18 := (hr7 .x18 (by decide)).trans h6_18
    have h7_29 := (hr7 .x29 (by decide)).trans h6_29; have h7_30 := (hr7 .x30 (by decide)).trans h6_30
    obtain ⟨s8, g2, hc7, hg2, hpc8, hm7, hr8⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
      (by omega) (by unfold IDX_EXIT; omega) .x21 .x23 p4 s7 hpc7
    have hreal8 := hreal6.of_mem_eq (hm7.trans hm6)
    have h8_18 := (hr8 .x18).trans h7_18; have h8_23 := (hr8 .x23).trans hr7_23
    have h8_29 := (hr8 .x29).trans h7_29; have h8_30 := (hr8 .x30).trans h7_30
    have hsl08 := hsl06.trans (SlotsBelowEq.of_mem_eq (hm7.trans hm6))
    by_cases hstA : outerTour < cfg.tours1
    · have hlt : (s7.getReg .x21).toNat < (s7.getReg .x23).toNat := by
        rw [h7_21, hr7_23, bv_toNat_small (by omega), bv_toNat_small (by omega)]; omega
      rw [ite_eq_left hlt] at hg2 hpc8; subst hg2
      obtain ⟨s9, hc8, hpc9, hm8, hr9_21, hr9⟩ := ex_addi (whole := bkzImage cfg) (regions := regions)
        (idx := 5992) (by omega) .x21 .x23 (by decide) (-1) p5.head s8 hpc8
      have h9_21 : s9.getReg .x21 = BitVec.ofNat 64 cfg.tours1 := by
        rw [hr9_21, h8_23]; simpa using bv_sub_one (n := cfg.tours1 + 1) (by omega) (by omega)
      have h9_18 := (hr9 .x18 (by decide)).trans h8_18
      obtain ⟨s10, hc9, hpc10, hreal10, hcf10, hr10⟩ := ex_store_persist (cfg := cfg) (regions := regions)
        (idx := 5993) (j := 1) (by omega) .x21 (by decide) p5.tail.head s9 hpc9 (hreal8.of_mem_eq hm8) acc h9_18
      obtain ⟨tc, bsc, wc', hcC, hbsc, hpcC, hRealC, hWC, hOkC, hslC, h29C, h30C⟩ :=
        hcheck_tail s10 _ cfg.tours1 (by omega) hpc10 ((hr10 .x18).trans h9_18) ((hr10 .x21).trans h9_21)
          ((hr10 .x29).trans ((hr9 .x29 (by decide)).trans h8_29)) ((hr10 .x30).trans ((hr9 .x30 (by decide)).trans h8_30))
          hreal10 (by simp [updateMap, PERSIST_ACTIVE]) (by simp [updateMap, PERSIST_TOUR, h9_21])
      refine ⟨tc, _, wc', (((((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7).trans hc8).trans hc9).trans hcC,
        by omega, by simpa [hstA, Nat.not_le.mpr hstA, Nat.not_le.mpr ht1_lt, ht1_lt] using hpcC, hRealC, hWC,
        fun _ => by simpa [hstA] using hOkC ht1_lt,
        ((hsl08.trans (SlotsBelowEq.of_mem_eq hm8)).trans (SlotsBelowEq.of_controlFrame (by omega) hcf10)).trans hslC,
        h29C, h30C⟩
    · have hnot : ¬ ((s7.getReg .x21).toNat < (s7.getReg .x23).toNat) := by
        rw [h7_21, hr7_23, bv_toNat_small (by omega), bv_toNat_small (by omega)]; omega
      rw [ite_eq_right hnot] at hg2 hpc8; subst hg2
      exact ⟨s8, _, _, ((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7,
        by omega, by simp [Nat.le_of_not_lt hstA]; exact hpc8, hreal8.toBase, hreal8.wordVal,
        fun h => by simp [Nat.le_of_not_lt hstA] at h, hsl08, h8_29, h8_30⟩

#print axioms lllNative_gramDet_eq_or_drop_99
#print axioms det_prod_init_reset_fuel
#print axioms blk24_w2Entry_at
#print axioms blk25_w2EntryFirst_at
#print axioms blk26_w2OuterLoop_at
#print axioms blk27_w2StageBSetup_at
#print axioms blk28_w2InnerLoop_at
#print axioms blk29_w2InnerResume_at
#print axioms blk30_w2InnerTourEnd_at
#print axioms blk31_w2TrimCheck_at
#print axioms blk32_w2Stage2Launch_at
#print axioms blk33_w2AfterInsert_outer_at
#print axioms blk33_w2AfterInsert_inner_at
#print axioms blk34_w2AfterNoImp_at
#print axioms blk35_w2OuterTourEnd_at

end HermiteSVP.Bkz.W2GlobalBlocks
