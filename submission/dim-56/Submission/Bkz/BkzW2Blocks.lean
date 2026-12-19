import Submission.Bkz.BkzEnumWeights
import Submission.BkzMath.CohnElkiesBounds64

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz.W2Blocks

open scoped BigOperators
open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll ControlLoop64 StraightExecution CellLayout64 CellHeap64 CellControl64
open HermiteSVP.Bkz HermiteSVP.Bkz.Transport HermiteSVP.Bkz.Encode HermiteSVP.Bkz.Layout
open HermiteSVP.Bkz.Program HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState
open HermiteSVP.Bkz.EnumWeights

/-! ## Section 2B: Pure-`Nat` LLL Drop & Reset Termination + `Real.exp` Upper Bound -/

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

/-- Exact pure-`Nat` boundary-drop reset fuel per prefix dimension `m`: `69 * 4481 = 309,189`. -/
def resetFuelInit : Nat := 69 * 4481

private theorem pow99_69_mul_2_lt : 99 ^ 69 * 2 < 100 ^ 69 := by decide

theorem det_init_reset_fuel {k m : Nat} (hk64 : k ≤ 64) (hmk : m ≤ k)
    (sState : Hex.Internal.LLLState k k) (hvalid : sState.Valid) (hdet : DetPow32Bound sState) :
    99 ^ resetFuelInit * Hex.GramSchmidt.Int.gramDet sState.b m hmk < 100 ^ resetFuelInit := by
  have hd_pow := hdet ⟨m, by omega⟩
  rw [hvalid.d_eq m (by omega)] at hd_pow
  have hexp : 7 * m * (k - m) + 2240 * m ≤ 2240 * 64 := by
    have h1 : 7 * m * (k - m) + 2240 * m ≤ 2240 * k := detBitExp_le_2240 hk64 hmk
    omega
  have hd_le_pow : ((Hex.GramSchmidt.Int.gramDet sState.b m hmk : Nat) : Int) ^ 32 ≤
      ((2 ^ 4480 : Nat) : Int) ^ 32 := by
    calc ((Hex.GramSchmidt.Int.gramDet sState.b m hmk : Nat) : Int) ^ 32
        ≤ (2 : Int) ^ (7 * m * (k - m) + 2240 * m) := hd_pow
      _ ≤ (2 : Int) ^ (2240 * 64) := pow_le_pow_right₀ (by norm_num) hexp
      _ = ((2 ^ 4480 : Nat) : Int) ^ 32 := by push_cast; rw [← pow_mul, show 2240 * 64 = 4480 * 32 by decide]
  have hd_le_nat : Hex.GramSchmidt.Int.gramDet sState.b m hmk ≤ 2 ^ 4480 := by
    have hnat : (Hex.GramSchmidt.Int.gramDet sState.b m hmk) ^ 32 ≤ (2 ^ 4480) ^ 32 := by exact_mod_cast hd_le_pow
    exact (Nat.pow_le_pow_iff_left (by decide : 32 ≠ 0)).mp hnat
  have hd_lt : Hex.GramSchmidt.Int.gramDet sState.b m hmk < 2 ^ 4481 := by
    calc Hex.GramSchmidt.Int.gramDet sState.b m hmk
        ≤ 2 ^ 4480 := hd_le_nat
      _ < 2 ^ 4481 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hpow : (99 ^ 69 * 2) ^ 4481 < (100 ^ 69) ^ 4481 :=
    Nat.pow_lt_pow_left pow99_69_mul_2_lt (by decide)
  have h1 : 99 ^ resetFuelInit * 2 ^ 4481 = (99 ^ 69 * 2) ^ 4481 := by
    rw [mul_pow, ← pow_mul, show 69 * 4481 = resetFuelInit from rfl]
  have h2 : (100 ^ 69) ^ 4481 = 100 ^ resetFuelInit := by
    rw [← pow_mul, show 69 * 4481 = resetFuelInit from rfl]
  calc 99 ^ resetFuelInit * Hex.GramSchmidt.Int.gramDet sState.b m hmk
      < 99 ^ resetFuelInit * 2 ^ 4481 := Nat.mul_lt_mul_of_pos_left hd_lt (pow_pos (by decide) _)
    _ = (99 ^ 69 * 2) ^ 4481 := h1
    _ < (100 ^ 69) ^ 4481 := hpow
    _ = 100 ^ resetFuelInit := h2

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

/-- 5-line upper bound `exp x ≤ (1 / (1 - x / n))^n` for any `x < n` (`n > 0`). -/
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
  have hsub_pos : (0 : ℝ) < ((33554432 * 128 - u1 : Nat) : ℝ) := by exact_mod_cast (show 0 < 33554432 * 128 - u1 by omega)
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

/-- `gramDet (euclideanInsert b 0 m z) 1 ≤ gramDet b 1` whenever `blockClearedNorm z ≤ blockClearedNorm e_0`. -/
theorem euclideanInsert_gramDet_one_le {k m : Nat} {hk : 1 ≤ k} (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (z : Fin (m - 0) → Int) (hz : z ≠ 0)
    (hle : blockClearedNorm (Hex.Internal.LLLState.ofBasis b) 0 m hmk z ≤
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) 0 m hmk (blockUnit0 0 m)) :
    Hex.GramSchmidt.Int.gramDet (euclideanInsert b 0 m z) 1 hk ≤
      Hex.GramSchmidt.Int.gramDet b 1 hk := by
  let sState := Hex.Internal.LLLState.ofBasis b
  have hvalid : sState.Valid := HexLLLTheory.LLLState.ofBasis_valid b
  have h1 := euclideanInsert_gramDet_le_projected b 0 m (by omega) hmk hind z hz
  have hopt_rat : ((blockClearedNorm sState 0 m hmk z : Int) : Rat) ≤
      ((blockClearedNorm sState 0 m hmk (blockUnit0 0 m) : Int) : Rat) := by exact_mod_cast hle
  rw [bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind 0 m hmk,
      bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind 0 m hmk] at hopt_rat
  have hP_pos : (0 : Rat) < (blockProd sState 0 m hmk : Rat) := by
    exact_mod_cast blockProd_pos sState hvalid hind 0 m hmk
  have hproj_le : projectedNormSq b 0 m z ≤ projectedNormSq b 0 m (blockUnit0 0 m) := by
    rw [projectedNormSq_eq_projBlockNormSq b 0 m (by omega) hmk z,
        projectedNormSq_eq_projBlockNormSq b 0 m (by omega) hmk (blockUnit0 0 m)]
    exact (mul_le_mul_iff_right₀ hP_pos).mp hopt_rat
  have hu0 : projectedNormSq b 0 m (blockUnit0 0 m) = (Hex.GramSchmidt.Int.gramDet b 1 hk : Rat) := by
    rw [projectedNormSq_eq_projBlockNormSq b 0 m (by omega) hmk (blockUnit0 0 m),
        projBlockNormSq_unit0 b 0 m (by omega) hmk,
        Hex.GramSchmidt.Int.basis_normSq b hind 0 (by omega),
        Hex.GramSchmidt.Int.gramDet_zero]
    simp
  have hd0 : (Hex.GramSchmidt.Int.gramDet b 0 (by omega) : Rat) = 1 := by
    rw [Hex.GramSchmidt.Int.gramDet_zero]; rfl
  rw [hd0, one_mul] at h1
  have hrat : (Hex.GramSchmidt.Int.gramDet (euclideanInsert b 0 m z) 1 hk : Rat) ≤
      (Hex.GramSchmidt.Int.gramDet b 1 hk : Rat) := h1.trans (hproj_le.trans_eq hu0)
  exact_mod_cast hrat

/-! ## Section 3: Wave-2 Control Blocks (`blk00/19/20/21` Trampolines & `blk24..blk32`, `blk22`) -/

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

private theorem ex_loadCellPtrConst {whole : Image} {regions : Option MemoryRegions} {start heap : Nat}
    (hb : start + 6 < 2 ^ 40) (rd : Reg) (hrd0 : rd ≠ .x0) (hrd29 : rd ≠ .x29)
    (base stride idx : Nat) (hv : base + 16 + stride * idx < 2 ^ 33)
    (hcode : CodeSlice whole start (loadCellPtrConst rd base stride idx))
    (s : State) (hpc : s.pc = pcAt start) (hbase : s.getReg .x29 = BitVec.ofNat 64 heap) :
    ∃ t, Cps whole regions s t 6 6 ∧ t.pc = pcAt (start + 6) ∧ t.mem = s.mem ∧
      t.getReg rd = BitVec.ofNat 64 (heap + (base + stride * idx) + 16) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) :=
  ⟨_, loadCellPtrConst_at hb rd hrd0 hrd29 base stride idx hv hcode s hpc hbase⟩

private theorem ex_loadCellPtrReg {whole : Image} {regions : Option MemoryRegions} {start heap idx : Nat}
    (hb : start + 13 < 2 ^ 40) (rd idxReg : Reg)
    (hrd0 : rd ≠ .x0) (hrd29 : rd ≠ .x29) (hrd31 : rd ≠ .x31) (hidx31 : idxReg ≠ .x31) (hidxRd : idxReg ≠ rd)
    (base stride : Nat) (hbv : base + 16 < 2 ^ 33) (hsv : stride < 2 ^ 33)
    (hcode : CodeSlice whole start (loadCellPtrReg rd idxReg base stride))
    (s : State) (hpc : s.pc = pcAt start) (hbase : s.getReg .x29 = BitVec.ofNat 64 heap)
    (hidx : s.getReg idxReg = BitVec.ofNat 64 idx) :
    ∃ t, Cps whole regions s t 13 14 ∧ t.pc = pcAt (start + 13) ∧ t.mem = s.mem ∧
      t.getReg rd = BitVec.ofNat 64 (heap + (base + stride * idx) + 16) ∧
      (∀ r, r ≠ rd → r ≠ .x31 → t.getReg r = s.getReg r) :=
  ⟨_, loadCellPtrReg_at hb rd idxReg hrd0 hrd29 hrd31 hidx31 hidxRd base stride hbv hsv hcode s hpc hbase hidx⟩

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

theorem blk00_tramp_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    (s : State) (hpc : s.pc = pcAt IDX_ENTRY) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧
      t.pc = pcAt IDX_W2_ENTRY ∧ t.mem = s.mem ∧ (∀ r, t.getReg r = s.getReg r) :=
  ex_jal_x0 (whole := bkzImage cfg) (regions := regions) (by unfold IDX_ENTRY; omega)
    (by unfold IDX_W2_ENTRY; omega) (bkzBlockSlices cfg).b00.head s hpc

theorem blk19_tramp_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    (s : State) (hpc : s.pc = pcAt IDX_REENTER_LLL) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧
      t.pc = pcAt IDX_W2_REENTER ∧ t.mem = s.mem ∧ (∀ r, t.getReg r = s.getReg r) :=
  ex_jal_x0 (whole := bkzImage cfg) (regions := regions) (by unfold IDX_REENTER_LLL; omega)
    (by unfold IDX_W2_REENTER; omega) (bkzBlockSlices cfg).b19.head s hpc

theorem blk20_tramp_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    (s : State) (hpc : s.pc = pcAt IDX_NO_IMPROVE) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧
      t.pc = pcAt IDX_W2_NO_IMPROVE ∧ t.mem = s.mem ∧ (∀ r, t.getReg r = s.getReg r) :=
  ex_jal_x0 (whole := bkzImage cfg) (regions := regions) (by unfold IDX_NO_IMPROVE; omega)
    (by unfold IDX_W2_NO_IMPROVE; omega) (bkzBlockSlices cfg).b20.head s hpc

theorem blk21_tramp_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    (s : State) (hpc : s.pc = pcAt IDX_TOUR_END) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧
      t.pc = pcAt IDX_W2_TOUR_END ∧ t.mem = s.mem ∧ (∀ r, t.getReg r = s.getReg r) :=
  ex_jal_x0 (whole := bkzImage cfg) (regions := regions) (by unfold IDX_TOUR_END; omega)
    (by unfold IDX_W2_TOUR_END; omega) (bkzBlockSlices cfg).b21.head s hpc

theorem blk22_exit_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    (s0 : State) (hpc : s0.pc = pcAt IDX_EXIT) :
    ∃ t, Cps (bkzImage cfg) regions s0 t 2 2 ∧
      t.pc = pcAt RESUME_OUTPUT_IDX ∧ t.mem = s0.mem ∧
      t.getReg .x21 = 0 ∧ t.getReg .x29 = s0.getReg .x29 ∧ t.getReg .x30 = s0.getReg .x30 := by
  have hslices := (bkzBlockSlices cfg).b22
  unfold blk22_exit at hslices
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 5123) (by omega)
    .x21 .x0 (by decide) 0 hslices.head s0 hpc
  have h1_21 : s1.getReg .x21 = 0 := by rw [hr1_21, getReg_x0]; decide
  obtain ⟨s2, hc1, hpc2, hm1, hr2⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
    (by unfold IDX_EXIT; omega) (by unfold RESUME_OUTPUT_IDX; omega) hslices.tail.head s1 hpc1
  exact ⟨s2, hc0.trans hc1, hpc2, hm1.trans hm0, (hr2 .x21).trans h1_21,
    (hr2 .x29).trans (hr1 .x29 (by decide)), (hr2 .x30).trans (hr1 .x30 (by decide))⟩

/-- Block 24 (first entry, `persist[0] = 0`): branches straight to `IDX_W2_ENTRY_FIRST = 5200`. -/
theorem blk24_w2Entry_first_at {cfg : BkzConfig} {regions : Option MemoryRegions} {heap : Nat}
    (hcfg : cfg.valid) {baseCells : Cell → Int} {words : BkzWord → Word}
    (hp0 : words ⟨.persist, PERSIST_ACTIVE⟩ = 0#64)
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_ENTRY)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ t bs, Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 10 ∧
      t.pc = pcAt IDX_W2_ENTRY_FIRST ∧ t.mem = s0.mem ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  have hs := (bkzBlockSlices cfg).b24; unfold blk24_w2Entry at hs
  have ⟨p0, hs⟩ := hs.seq_cons_eq (next := 5146) (by unfold IDX_W2_ENTRY; rw [len_loadWordAddrConst])
  have ⟨p1, hs⟩ := hs.seq_cons_eq (next := 5147) rfl
  have ⟨p2, _⟩ := hs.seq_cons_eq (next := 5149) (by rw [len_gateNe])
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 4; decide
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions) (start := 5140) (by omega)
    .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0 (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p0 s0 hpc h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_load_persist (cfg := cfg) (regions := regions) (idx := 5146) (j := 0) (by omega)
    .x21 (by decide) (by decide) p1.head s1 hpc1 (hreal0.of_mem_eq hm0) acc hr1_18
  obtain ⟨s3, g0, hc2, hg0, hpc3, hm2, hr3⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_W2_ENTRY_FIRST; omega) .x21 .x0 p2 s2 hpc2
  have heq0 : s2.getReg .x21 = s2.getReg .x0 := by rw [hr2_21.trans hp0, getReg_x0]
  simp only [heq0, ne_eq, not_true_eq_false, ↓reduceIte] at hg0 hpc3; subst hg0
  exact ⟨s3, _, (hc0.trans hc1).trans hc2, by omega, hpc3, hm2.trans (hm1.trans hm0),
    (hr3 .x29).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29)),
    (hr3 .x30).trans ((hr2 .x30 (by decide)).trans (hr1 .x30 (by decide)))⟩

/-- Block 25 (`w2_entry_first`, `5200..5220`):
- `k = 1` → `IDX_EXIT`;
- `2 ≤ k ≤ stage1Beta cfg` → `IDX_W2_SVP_LAUNCH_K`;
- `stage1Beta cfg < k` → `persist[0] := k`, `SLOT_TOUR/POS/CHANGED := 0`, `IDX_W2_POS_LOOP`. -/
theorem blk25_w2EntryFirst_at {cfg : BkzConfig} {regions : Option MemoryRegions} {heap k : Nat}
    (hcfg : cfg.valid) (hk1 : 1 ≤ k) (hk256 : k ≤ 256)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_ENTRY_FIRST)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap) (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ (t : State) (bs : Nat) (words' : BkzWord → Word),
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 25 ∧
      t.pc = pcAt (if k = 1 then IDX_EXIT
                   else if k ≤ stage1Beta cfg then IDX_W2_SVP_LAUNCH_K
                   else IDX_W2_POS_LOOP) ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words' w) ∧
      (stage1Beta cfg < k →
        words' ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 k ∧
        t.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 0 ∧
        t.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 0 ∧
        t.getMem (slotAddress heap SLOT_CHANGED) = BitVec.ofNat 64 0) ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  have hs := (bkzBlockSlices cfg).b25; unfold blk25_w2EntryFirst at hs
  have ⟨p0, hs⟩ := hs.seq_cons_eq (next := 5201) (by unfold IDX_W2_ENTRY_FIRST; rfl)
  have ⟨p1, hs⟩ := hs.seq_cons_eq (next := 5203) (by rw [len_gateLtu])
  have ⟨p2, hs⟩ := hs.seq_cons_eq (next := 5208) (by rw [len_loadConst5])
  have ⟨p3, hs⟩ := hs.seq_cons_eq (next := 5210) (by rw [len_gateLtu])
  have ⟨p4, hs⟩ := hs.seq_cons_eq (next := 5216) (by rw [len_loadWordAddrConst])
  have ⟨p5, _⟩ := hs.seq_cons_eq (next := 5221) rfl
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 5200) (by omega)
    .x21 .x0 (by decide) 1 p0.head s0 hpc
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 1 := by rw [hr1_21, getReg_x0]; decide
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = BitVec.ofNat 64 k := (hr1 .x30 (by decide)).trans h30
  obtain ⟨s2, g1, hc1, hg1, hpc2, hm1, hr2⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_EXIT; omega) .x21 .x30 p1 s1 hpc1
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29).trans h1_29
  have h2_30 : s2.getReg .x30 = BitVec.ofNat 64 k := (hr2 .x30).trans h1_30
  have hm02 : s2.mem = s0.mem := hm1.trans hm0
  by_cases hk_eq1 : k = 1
  · have hnot : ¬ ((s1.getReg .x21).toNat < (s1.getReg .x30).toNat) := by
      rw [h1_21, h1_30, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnot] at hg1 hpc2; subst hg1
    have hsb : stage1Beta cfg ≤ 40 := by unfold stage1Beta; split_ifs <;> omega
    exact ⟨s2, 3, words, hc0.trans hc1, by omega, by rw [ite_eq_left hk_eq1]; exact hpc2,
      CellHeap64.realizes_of_memory hBaseReal hm02, fun w hw => (congrFun hm02 _).trans (hWords w hw),
      fun h => by exfalso; unfold stage1Beta at h; have := hcfg.2.2.1; split_ifs at h <;> omega,
      SlotsBelowEq.of_mem_eq hm02, h2_29, h2_30⟩
  · have hlt1 : (s1.getReg .x21).toNat < (s1.getReg .x30).toNat := by
      rw [h1_21, h1_30, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_left hlt1] at hg1 hpc2; subst hg1
    have hsb_lt : stage1Beta cfg < 2 ^ 33 := by unfold stage1Beta; split_ifs <;> omega
    obtain ⟨s3, hc2, hpc3, hm2, hr3_22, hr3⟩ := ex_loadConst5 (whole := bkzImage cfg) (regions := regions) (start := 5203) (by omega)
      .x22 (by decide) (stage1Beta cfg) hsb_lt p2 s2 hpc2
    have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29 (by decide)).trans h2_29
    have h3_30 : s3.getReg .x30 = BitVec.ofNat 64 k := (hr3 .x30 (by decide)).trans h2_30
    obtain ⟨s4, g2, hc3, hg2, hpc4, hm3, hr4⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
      (by omega) (by unfold IDX_W2_SVP_LAUNCH_K; omega) .x22 .x30 p3 s3 hpc3
    have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29).trans h3_29
    have h4_30 : s4.getReg .x30 = BitVec.ofNat 64 k := (hr4 .x30).trans h3_30
    have hm04 : s4.mem = s0.mem := hm3.trans (hm2.trans hm02)
    by_cases hkle : k ≤ stage1Beta cfg
    · have hnot2 : ¬ ((s3.getReg .x22).toNat < (s3.getReg .x30).toNat) := by
        rw [hr3_22, h3_30, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [ite_eq_right hnot2] at hg2 hpc4; subst hg2
      exact ⟨s4, _, words, ((hc0.trans hc1).trans hc2).trans hc3, by omega,
        by rw [ite_eq_right hk_eq1, ite_eq_left hkle]; exact hpc4,
        CellHeap64.realizes_of_memory hBaseReal hm04, fun w hw => (congrFun hm04 _).trans (hWords w hw),
        fun h => absurd h (by omega), SlotsBelowEq.of_mem_eq hm04, h4_29, h4_30⟩
    · have hlt2 : (s3.getReg .x22).toNat < (s3.getReg .x30).toNat := by
        rw [hr3_22, h3_30, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [ite_eq_left hlt2] at hg2 hpc4; subst hg2
      have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 4; decide
      obtain ⟨s5, hc4, hpc5, hm4, hr5_18, hr5⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions) (start := 5210) (by omega)
        .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0 (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p4 s4 hpc4 h4_29
      have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29 (by decide)).trans h4_29
      have h5_30 : s5.getReg .x30 = BitVec.ofNat 64 k := (hr5 .x30 (by decide)).trans h4_30
      obtain ⟨s6, hc5, hpc6, hreal6, hcf6, hr6⟩ := ex_store_persist (cfg := cfg) (regions := regions) (idx := 5216) (j := 0) (by omega)
        .x30 (by decide) p5.head s5 hpc5 (hreal0.of_mem_eq (hm4.trans hm04)) acc hr5_18
      have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap := (hr6 .x29).trans h5_29
      have h6_30 : s6.getReg .x30 = BitVec.ofNat 64 k := (hr6 .x30).trans h5_30
      obtain ⟨s7, hc6, hpc7, hreal7, h7_tour, h7_sl, hr7⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5217) (by omega)
        .x0 (by unfold SLOT_TOUR; omega) p5.tail.head s6 hpc6 h6_29 hreal6 acc
      obtain ⟨s8, hc7, hpc8, hreal8, h8_pos, h8_sl, hr8⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5218) (by omega)
        .x0 (by unfold SLOT_POS; omega) p5.tail.tail.head s7 hpc7 ((hr7 .x29).trans h6_29) hreal7 acc
      obtain ⟨s9, hc8, hpc9, hreal9, h9_ch, h9_sl, hr9⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5219) (by omega)
        .x0 (by unfold SLOT_CHANGED; omega) p5.tail.tail.tail.head s8 hpc8 ((hr8 .x29).trans ((hr7 .x29).trans h6_29)) hreal8 acc
      obtain ⟨s10, hc9, hpc10, hm9, hr10⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
        (by omega) (by unfold IDX_W2_POS_LOOP; omega) p5.tail.tail.tail.tail.head s9 hpc9
      have hreal10 := hreal9.of_mem_eq hm9
      have hsl_0_10 : SlotsBelowEq heap 48 s0 s10 :=
        (((((SlotsBelowEq.of_mem_eq (hm4.trans hm04)).trans (SlotsBelowEq.of_controlFrame (by omega) hcf6)).trans
          (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_TOUR; omega) h7_sl)).trans
          (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_POS; omega) h8_sl)).trans
          (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_CHANGED; omega) h9_sl)).trans
          (SlotsBelowEq.of_mem_eq hm9)
      refine ⟨s10, _, updateMap words ⟨.persist, 0⟩ (s5.getReg .x30),
        ((((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7).trans hc8).trans hc9,
        by omega, by rw [ite_eq_right hk_eq1, ite_eq_right hkle]; exact hpc10,
        hreal10.toBase, hreal10.wordVal, fun _ => ?_, hsl_0_10,
        (hr10 .x29).trans ((hr9 .x29).trans ((hr8 .x29).trans ((hr7 .x29).trans h6_29))),
        (hr10 .x30).trans ((hr9 .x30).trans ((hr8 .x30).trans ((hr7 .x30).trans h6_30)))⟩
      refine ⟨by simp [updateMap, PERSIST_ACTIVE, h5_30], ?_, ?_, ?_⟩
      · exact (congrFun hm9 _).trans ((h9_sl SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_CHANGED; omega)).trans
          ((h8_sl SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_POS; omega)).trans (h7_tour.trans (getReg_x0 s6))))
      · exact (congrFun hm9 _).trans ((h9_sl SLOT_POS (by unfold SLOT_POS; omega) (by unfold SLOT_POS SLOT_CHANGED; omega)).trans
          (h8_pos.trans (getReg_x0 s7)))
      · exact (congrFun hm9 _).trans (h9_ch.trans (getReg_x0 s8))

/-- Block 24 (resume entry, `persist[0] = m ≥ 2`): restores `(tour, pos, changed)`, computes
`wide[0] := D_new[m] - bkzC[0]`, and resets `(tour, pos, changed) := (0, 0, 0)` iff `D_new[m] < savedD`. -/
theorem blk24_w2Entry_resume_at {cfg : BkzConfig} {regions : Option MemoryRegions} {heap k m tour pos : Nat}
    (hcfg : cfg.valid) (hm2 : 2 ≤ m) (hmk : m ≤ k) (hk256 : k ≤ 256) (changed : Bool)
    {baseCells : Cell → Int} {words : BkzWord → Word} {savedD : Int}
    (hp0 : words ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 m)
    (hp1 : words ⟨.persist, PERSIST_TOUR⟩ = BitVec.ofNat 64 tour)
    (hp2 : words ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 pos)
    (hp3 : words ⟨.persist, PERSIST_CHANGED⟩ = BitVec.ofNat 64 (if changed then 1 else 0))
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_ENTRY)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap) (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (hSaved : Digit32Cell.Valid s0 ((AnyCell.bkz ⟨.bkzC, 0⟩).pointer cfg heap) (cfg.capC) ∧
              Digit32Cell.value s0 ((AnyCell.bkz ⟨.bkzC, 0⟩).pointer cfg heap) = savedD)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    let dropped : Bool := decide (baseCells ⟨.determinant, m⟩ < savedD)
    ∃ (t : State) (bs cy : Nat) (baseCells' : Cell → Int),
      Cps (bkzImage cfg) regions s0 t bs cy ∧ bs ≤ 40000 ∧ cy ≤ 40000 ∧
      t.pc = pcAt IDX_W2_POS_LOOP ∧
      CellHeap64.Realizes t heap baseCells' ∧
      (∀ c : Cell, c.kind ≠ .wide → baseCells' c = baseCells c) ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words w) ∧
      t.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 (if dropped then 0 else tour) ∧
      t.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 (if dropped then 0 else pos) ∧
      t.getMem (slotAddress heap SLOT_CHANGED) = BitVec.ofNat 64 (if dropped then 0 else if changed then 1 else 0) ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  dsimp only
  let dropped : Bool := decide (baseCells ⟨.determinant, m⟩ < savedD)
  have hs := (bkzBlockSlices cfg).b24; unfold blk24_w2Entry at hs
  have ⟨p0, hs⟩ := hs.seq_cons_eq (next := 5146) (by unfold IDX_W2_ENTRY; rw [len_loadWordAddrConst])
  have ⟨p1, hs⟩ := hs.seq_cons_eq (next := 5147) rfl
  have ⟨p2, hs⟩ := hs.seq_cons_eq (next := 5149) (by rw [len_gateNe])
  have ⟨p3, hs⟩ := hs.seq_cons_eq (next := 5155) rfl
  have ⟨p4, hs⟩ := hs.seq_cons_eq (next := 5168) (by rw [len_loadCellPtrReg])
  have ⟨p5, hs⟩ := hs.seq_cons_eq (next := 5174) (by rw [len_loadCellPtrConst])
  have ⟨p6, hs⟩ := hs.seq_cons_eq (next := 5180) (by rw [len_loadCellPtrConst])
  have ⟨p7, hs⟩ := hs.seq_cons_eq (next := 5181) rfl
  have ⟨p8, hs⟩ := hs.seq_cons_eq (next := 5187) (by rw [len_loadCellPtrConst])
  have ⟨p9, hs⟩ := hs.seq_cons_eq (next := 5194) (by rw [len_isNegativeX20])
  have ⟨p10, hs⟩ := hs.seq_cons_eq (next := 5196) (by rw [len_gateNe])
  have ⟨p11, _⟩ := hs.seq_cons_eq (next := 5200) rfl
  let live0 : BkzCell → Prop := fun x => x = ⟨.bkzC, 0⟩
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => savedD
  have hreal0 : RealizesLive cfg s0 heap live0 cells0 words := by
    refine ⟨fun ac hp hl => ?_, hWords⟩
    cases ac with
    | base c => exact hBaseReal c hp
    | bkz bc =>
      have hbc : bc = ⟨.bkzC, 0⟩ := hl
      subst hbc; exact hSaved
  have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 4; decide
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions) (start := 5140) (by omega)
    .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0 (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p0 s0 hpc h29
  have h1_29 := (hr1 .x29 (by decide)).trans h29; have h1_30 := (hr1 .x30 (by decide)).trans h30
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_load_persist (cfg := cfg) (regions := regions) (idx := 5146) (j := 0) (by omega)
    .x21 (by decide) (by decide) p1.head s1 hpc1 (hreal0.of_mem_eq hm0) acc hr1_18
  have h2_18 := (hr2 .x18 (by decide)).trans hr1_18; have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 m := hr2_21.trans hp0
  have h2_29 := (hr2 .x29 (by decide)).trans h1_29; have h2_30 := (hr2 .x30 (by decide)).trans h1_30
  obtain ⟨s3, g0, hc2, hg0, hpc3, hm2, hr3⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_W2_ENTRY_FIRST; omega) .x21 .x0 p2 s2 hpc2
  have hne0 : s2.getReg .x21 ≠ s2.getReg .x0 := by
    intro h; rw [h2_21, getReg_x0] at h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simp at this; omega
  rw [ite_eq_left hne0] at hg0 hpc3; subst hg0
  have h3_18 := (hr3 .x18).trans h2_18; have h3_21 := (hr3 .x21).trans h2_21
  have h3_29 := (hr3 .x29).trans h2_29; have h3_30 := (hr3 .x30).trans h2_30
  have hm03 : s3.mem = s0.mem := hm2.trans (hm1.trans hm0)
  -- Restore `SLOT_TOUR/POS/CHANGED` from `persist[1..3]` (`5149..5154`)
  obtain ⟨s4, hc3, hpc4, hm3, hr4_22, hr4⟩ := ex_load_persist (cfg := cfg) (regions := regions) (idx := 5149) (j := 1) (by omega)
    .x22 (by decide) (by decide) p3.head s3 hpc3 (hreal0.of_mem_eq hm03) acc h3_18
  obtain ⟨s5, hc4, hpc5, hreal5, h5_tour, h5_sl, hr5⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5150) (by omega)
    .x22 (by unfold SLOT_TOUR; omega) p3.tail.head s4 hpc4 ((hr4 .x29 (by decide)).trans h3_29) (hreal0.of_mem_eq (hm3.trans hm03)) acc
  obtain ⟨s6, hc5, hpc6, hm5, hr6_23, hr6⟩ := ex_load_persist (cfg := cfg) (regions := regions) (idx := 5151) (j := 2) (by omega)
    .x23 (by decide) (by decide) p3.tail.tail.head s5 hpc5 hreal5 acc ((hr5 .x18).trans ((hr4 .x18 (by decide)).trans h3_18))
  obtain ⟨s7, hc6, hpc7, hreal7, h7_pos, h7_sl, hr7⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5152) (by omega)
    .x23 (by unfold SLOT_POS; omega) p3.tail.tail.tail.head s6 hpc6 ((hr6 .x29 (by decide)).trans ((hr5 .x29).trans ((hr4 .x29 (by decide)).trans h3_29))) (hreal5.of_mem_eq hm5) acc
  obtain ⟨s8, hc7, hpc8, hm7, hr8_24, hr8⟩ := ex_load_persist (cfg := cfg) (regions := regions) (idx := 5153) (j := 3) (by omega)
    .x24 (by decide) (by decide) p3.tail.tail.tail.tail.head s7 hpc7 hreal7 acc
    ((hr7 .x18).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18).trans ((hr4 .x18 (by decide)).trans h3_18))))
  obtain ⟨s9, hc8, hpc9, hreal9, h9_ch, h9_sl, hr9⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5154) (by omega)
    .x24 (by unfold SLOT_CHANGED; omega) p3.tail.tail.tail.tail.tail.head s8 hpc8
    ((hr8 .x29 (by decide)).trans ((hr7 .x29).trans ((hr6 .x29 (by decide)).trans ((hr5 .x29).trans ((hr4 .x29 (by decide)).trans h3_29)))))
    (hreal7.of_mem_eq hm7) acc
  have h9_21 : s9.getReg .x21 = BitVec.ofNat 64 m :=
    (hr9 .x21).trans ((hr8 .x21 (by decide)).trans ((hr7 .x21).trans ((hr6 .x21 (by decide)).trans ((hr5 .x21).trans ((hr4 .x21 (by decide)).trans h3_21)))))
  have h9_29 : s9.getReg .x29 = BitVec.ofNat 64 heap :=
    (hr9 .x29).trans ((hr8 .x29 (by decide)).trans ((hr7 .x29).trans ((hr6 .x29 (by decide)).trans ((hr5 .x29).trans ((hr4 .x29 (by decide)).trans h3_29)))))
  have h9_30 : s9.getReg .x30 = BitVec.ofNat 64 k :=
    (hr9 .x30).trans ((hr8 .x30 (by decide)).trans ((hr7 .x30).trans ((hr6 .x30 (by decide)).trans ((hr5 .x30).trans ((hr4 .x30 (by decide)).trans h3_30)))))
  have h9_tour : s9.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 tour :=
    (h9_sl SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_CHANGED; omega)).trans
      ((congrFun hm7 _).trans ((h7_sl SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_POS; omega)).trans
        ((congrFun hm5 _).trans (h5_tour.trans (hr4_22.trans hp1)))))
  have h9_pos : s9.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos :=
    (h9_sl SLOT_POS (by unfold SLOT_POS; omega) (by unfold SLOT_POS SLOT_CHANGED; omega)).trans
      ((congrFun hm7 _).trans (h7_pos.trans (hr6_23.trans hp2)))
  have h9_ch : s9.getMem (slotAddress heap SLOT_CHANGED) = BitVec.ofNat 64 (if changed then 1 else 0) :=
    h9_ch.trans (hr8_24.trans hp3)
  have hsl_09 : SlotsBelowEq heap 48 s0 s9 :=
    (((((SlotsBelowEq.of_mem_eq (hm3.trans hm03)).trans
      (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_TOUR; omega) h5_sl)).trans
      (SlotsBelowEq.of_mem_eq hm5)).trans
      (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_POS; omega) h7_sl)).trans
      (SlotsBelowEq.of_mem_eq hm7)).trans
      (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_CHANGED; omega) h9_sl)
  -- Load pointers for `LEAF_SUB(D[m], bkzC[0], wide[0])` (`5155..5180`)
  have hdet_bv : Kind.determinant.base + 16 < 2 ^ 33 := by decide
  have hdet_sv : Kind.determinant.stride < 2 ^ 33 := by decide
  have hbkzC0_p : (AnyCell.bkz ⟨.bkzC, 0⟩).placed cfg := by change 0 < cfg.beta; exact hcfg.2.2.1
  have hwide0_p : (AnyCell.base ⟨.wide, 0⟩).placed cfg := by show 0 < 4; decide
  have hdetM_p : (AnyCell.base ⟨.determinant, m⟩).placed cfg := by change m < 257; omega
  obtain ⟨s10, hc9, hpc10, hm9, hr10_18, hr10⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 5155) (idx := m) (by omega)
    .x18 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride hdet_bv hdet_sv p4 s9 hpc9 h9_29 h9_21
  have h10_29 := (hr10 .x29 (by decide) (by decide)).trans h9_29
  have h10_30 := (hr10 .x30 (by decide) (by decide)).trans h9_30
  obtain ⟨s11, hc10, hpc11, hm10, hr11_19, hr11⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 5168) (by omega)
    .x19 (by decide) (by decide) (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg) 0
    (bkzCell_const_lt cfg hcfg ⟨.bkzC, 0⟩ hbkzC0_p) p5 s10 hpc10 h10_29
  have h11_18 := (hr11 .x18 (by decide)).trans hr10_18
  have h11_29 := (hr11 .x29 (by decide)).trans h10_29
  have h11_30 := (hr11 .x30 (by decide)).trans h10_30
  obtain ⟨s12, hc11, hpc12, hm11, hr12_20, hr12⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 5174) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (by decide) p6 s11 hpc11 h11_29
  have h12_18 := (hr12 .x18 (by decide)).trans h11_18
  have h12_19 := (hr12 .x19 (by decide)).trans hr11_19
  have h12_29 := (hr12 .x29 (by decide)).trans h11_29
  have h12_30 := (hr12 .x30 (by decide)).trans h11_30
  have hm9_12 : s12.mem = s9.mem := hm11.trans (hm10.trans hm9)
  have hreal12 := hreal9.of_mem_eq hm9_12
  let lenA := Digit32Cell.usedLength s12 ((AnyCell.base ⟨.determinant, m⟩).pointer cfg heap)
  let lenB := Digit32Cell.usedLength s12 ((AnyCell.bkz ⟨.bkzC, 0⟩).pointer cfg heap)
  have hlenA_le : lenA ≤ 1345 := (hreal12.cellValid (.base ⟨.determinant, m⟩) hdetM_p trivial).1.fits
  have hlenB_le : lenB ≤ 1377 := (hreal12.cellValid (.bkz ⟨.bkzC, 0⟩) hbkzC0_p rfl).1.fits.trans (Nat.min_le_left 1377 _)
  obtain ⟨s13, cySub, hSub, hcySub⟩ := call_add_sub_live (cfg := cfg) (regions := regions) (caller := 5180) (heap := heap)
    true (by omega) p7.head s12 hpc12 hreal12 acc
    (.base ⟨.determinant, m⟩) (.bkz ⟨.bkzC, 0⟩) (.base ⟨.wide, 0⟩)
    hdetM_p trivial hbkzC0_p rfl hwide0_p
    (baseCell_ne_of_kind (by decide)) (base_ne_bkz _ _)
    h12_18 h12_19 hr12_20 lenA lenB rfl rfl (by change max lenA lenB + 1 ≤ 172720; omega)
  have h13_29 : s13.getReg .x29 = BitVec.ofNat 64 heap := (hSub.registers .x29 (Or.inl rfl)).trans h12_29
  have h13_30 : s13.getReg .x30 = BitVec.ofNat 64 k := (hSub.registers .x30 (Or.inr rfl)).trans h12_30
  have h13_tour : s13.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 tour :=
    (hSub.controls SLOT_TOUR (by unfold SLOT_TOUR; omega)).trans ((congrFun hm9_12 _).trans h9_tour)
  have h13_pos : s13.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos :=
    (hSub.controls SLOT_POS (by unfold SLOT_POS; omega)).trans ((congrFun hm9_12 _).trans h9_pos)
  have h13_ch : s13.getMem (slotAddress heap SLOT_CHANGED) = BitVec.ofNat 64 (if changed then 1 else 0) :=
    (hSub.controls SLOT_CHANGED (by unfold SLOT_CHANGED; omega)).trans ((congrFun hm9_12 _).trans h9_ch)
  have hsl_0_13 : SlotsBelowEq heap 48 s0 s13 :=
    (hsl_09.trans (SlotsBelowEq.of_mem_eq hm9_12)).trans (SlotsBelowEq.of_controlFrame (by omega) hSub.controls)
  -- `5181..5195`: reload `wide[0]`, `isNegativeX20`, `gateNe .x2 .x0 5194 IDX_W2_POS_LOOP`
  obtain ⟨s14, hc13, hpc14, hm13, hr14_20, hr14⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 5181) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (by decide) p8 s13 hSub.pc h13_29
  have h14_29 := (hr14 .x29 (by decide)).trans h13_29; have h14_30 := (hr14 .x30 (by decide)).trans h13_30
  obtain ⟨s15, hcNeg, hpc15, hm14_15, h15_2_raw, hr15⟩ := ex_isNegativeX20_live (cfg := cfg) (regions := regions) (start := 5187) (by omega) p9 s14 hpc14
    (hSub.realizes.of_mem_eq hm13) acc (.base ⟨.wide, 0⟩) hwide0_p trivial hr14_20
  have h15_2 : s15.getReg .x2 = (if baseCells ⟨.determinant, m⟩ - savedD < 0 then 1 else 0) := by
    simpa [updateMap, cells0] using h15_2_raw
  have h15_29 := (hr15 .x29 (by decide)).trans h14_29
  have h15_30 := (hr15 .x30 (by decide)).trans h14_30
  have hm13_15 : s15.mem = s13.mem := hm14_15.trans hm13
  obtain ⟨s16, g1, hc15, hg1, hpc16, hm15, hr16⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_W2_POS_LOOP; omega) .x2 .x0 p10 s15 hpc15
  have h16_29 := (hr16 .x29).trans h15_29; have h16_30 := (hr16 .x30).trans h15_30
  have hm13_16 : s16.mem = s13.mem := hm15.trans hm13_15
  have hbaseFrame : ∀ c : Cell, c.kind ≠ .wide →
      (fun c => updateMap cells0 (.base ⟨.wide, 0⟩) (cells0 (.base ⟨.determinant, m⟩) - cells0 (.bkz ⟨.bkzC, 0⟩)) (.base c)) c = baseCells c := by
    intro c hc
    have hne : AnyCell.base c ≠ AnyCell.base ⟨.wide, 0⟩ := fun h => hc (congrArg Cell.kind (AnyCell.base.inj h))
    simp [updateMap, hne, cells0]
  have hcySub_le : cySub ≤ 36000 := by
    have : max lenA lenB ≤ 1377 := max_le (by omega) hlenB_le
    omega
  by_cases hlt : baseCells ⟨.determinant, m⟩ < savedD
  · have hdrop_t : decide (baseCells ⟨.determinant, m⟩ < savedD) = true := decide_eq_true hlt
    have h15_2_one : s15.getReg .x2 = 1 := by rw [h15_2, ite_eq_left (by omega)]
    have hne_x0 : s15.getReg .x2 ≠ s15.getReg .x0 := by rw [h15_2_one, getReg_x0]; decide
    rw [ite_eq_left hne_x0] at hg1 hpc16; subst hg1
    have hreal16 := hSub.realizes.of_mem_eq hm13_16
    obtain ⟨s17, hc16, hpc17, hreal17, h17_t, h17_sl, hr17⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5196) (by omega)
      .x0 (by unfold SLOT_TOUR; omega) p11.head s16 hpc16 h16_29 hreal16 acc
    obtain ⟨s18, hc17, hpc18, hreal18, h18_p, h18_sl, hr18⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5197) (by omega)
      .x0 (by unfold SLOT_POS; omega) p11.tail.head s17 hpc17 ((hr17 .x29).trans h16_29) hreal17 acc
    obtain ⟨s19, hc18, hpc19, hreal19, h19_c, h19_sl, hr19⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5198) (by omega)
      .x0 (by unfold SLOT_CHANGED; omega) p11.tail.tail.head s18 hpc18 ((hr18 .x29).trans ((hr17 .x29).trans h16_29)) hreal18 acc
    obtain ⟨s20, hc19, hpc20, hm19, hr20⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
      (by omega) (by unfold IDX_W2_POS_LOOP; omega) p11.tail.tail.tail.head s19 hpc19
    have hreal20 := hreal19.of_mem_eq hm19
    refine ⟨s20, _, _, _,
      ((((((((((((((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7).trans hc8).trans
        hc9).trans hc10).trans hc11).trans hSub.execution).trans hc13).trans hcNeg).trans hc15).trans hc16).trans hc17).trans hc18).trans hc19,
      by omega, by omega, hpc20, hreal20.toBase, hbaseFrame, hreal20.wordVal, ?_, ?_, ?_, ?_,
      (hr20 .x29).trans ((hr19 .x29).trans ((hr18 .x29).trans ((hr17 .x29).trans h16_29))),
      (hr20 .x30).trans ((hr19 .x30).trans ((hr18 .x30).trans ((hr17 .x30).trans h16_30)))⟩
    · simp only [hdrop_t, ↓reduceIte]; exact (congrFun hm19 _).trans ((h19_sl SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_CHANGED; omega)).trans
        ((h18_sl SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_POS; omega)).trans (h17_t.trans (getReg_x0 s16))))
    · simp only [hdrop_t, ↓reduceIte]; exact (congrFun hm19 _).trans ((h19_sl SLOT_POS (by unfold SLOT_POS; omega) (by unfold SLOT_POS SLOT_CHANGED; omega)).trans
        (h18_p.trans (getReg_x0 s17)))
    · simp only [hdrop_t, ↓reduceIte]; exact (congrFun hm19 _).trans (h19_c.trans (getReg_x0 s18))
    · exact ((((hsl_0_13.trans (SlotsBelowEq.of_mem_eq hm13_16)).trans
        (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_TOUR; omega) h17_sl)).trans
        (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_POS; omega) h18_sl)).trans
        (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_CHANGED; omega) h19_sl)).trans
        (SlotsBelowEq.of_mem_eq hm19)
  · have hdrop_f : decide (baseCells ⟨.determinant, m⟩ < savedD) = false := decide_eq_false hlt
    have h15_2_zero : s15.getReg .x2 = 0 := by rw [h15_2, ite_eq_right (by omega)]
    have heq_x0 : s15.getReg .x2 = s15.getReg .x0 := by rw [h15_2_zero, getReg_x0]; rfl
    simp only [heq_x0, ne_eq, not_true_eq_false, ↓reduceIte] at hg1 hpc16; subst hg1
    have hreal16 := hSub.realizes.of_mem_eq hm13_16
    refine ⟨s16, _, _, _,
      ((((((((((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7).trans hc8).trans
        hc9).trans hc10).trans hc11).trans hSub.execution).trans hc13).trans hcNeg).trans hc15,
      by omega, by omega, hpc16, hreal16.toBase, hbaseFrame, hreal16.wordVal,
      by simp only [hdrop_f, Bool.false_eq_true, ↓reduceIte]; exact (congrFun hm13_16 _).trans h13_tour,
      by simp only [hdrop_f, Bool.false_eq_true, ↓reduceIte]; exact (congrFun hm13_16 _).trans h13_pos,
      by simp only [hdrop_f, Bool.false_eq_true, ↓reduceIte]; exact (congrFun hm13_16 _).trans h13_ch,
      hsl_0_13.trans (SlotsBelowEq.of_mem_eq hm13_16), h16_29, h16_30⟩

/-- Block 26 (`w2_pos_loop`, `5221..5231`): tests `pos < m - 1`, branching to `IDX_W2_BLOCK_SETUP` or `IDX_W2_TOUR_END`. -/
theorem blk26_w2PosLoop_at {cfg : BkzConfig} {regions : Option MemoryRegions} {heap m pos : Nat}
    (hcfg : cfg.valid) (hm2 : 2 ≤ m) (hm256 : m ≤ 256) (hpos : pos ≤ m - 1)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (hp0 : words ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 m)
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_POS_LOOP)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ t bs, Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 12 ∧
      t.pc = pcAt (if pos < m - 1 then IDX_W2_BLOCK_SETUP else IDX_W2_TOUR_END) ∧
      t.mem = s0.mem ∧ t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  have hs := (bkzBlockSlices cfg).b26; unfold blk26_w2PosLoop at hs
  have ⟨p0, hs⟩ := hs.seq_cons_eq (next := 5227) (by unfold IDX_W2_POS_LOOP; rw [len_loadWordAddrConst])
  have ⟨p1, hs⟩ := hs.seq_cons_eq (next := 5230) rfl
  have ⟨p2, _⟩ := hs.seq_cons_eq (next := 5232) (by rw [len_gateLtu])
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 4; decide
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions) (start := 5221) (by omega)
    .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0 (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p0 s0 hpc h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 5227) (by omega)
    .x21 (by decide) (by unfold SLOT_POS; omega) p1.head s1 hpc1 ((hr1 .x29 (by decide)).trans h29) acc
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 pos := hr2_21.trans ((congrFun hm0 _).trans hPos)
  obtain ⟨s3, hc2, hpc3, hm2, hr3_22, hr3⟩ := ex_load_persist (cfg := cfg) (regions := regions) (idx := 5228) (j := 0) (by omega)
    .x22 (by decide) (by decide) p1.tail.head s2 hpc2 (hreal0.of_mem_eq (hm1.trans hm0)) acc ((hr2 .x18 (by decide)).trans hr1_18)
  have h3_21 := (hr3 .x21 (by decide)).trans h2_21; have h3_22 : s3.getReg .x22 = BitVec.ofNat 64 m := hr3_22.trans hp0
  obtain ⟨s4, hc3, hpc4, hm3, hr4_22, hr4⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 5229) (by omega)
    .x22 .x22 (by decide) (-1) p1.tail.tail.head s3 hpc3
  have h4_21 := (hr4 .x21 (by decide)).trans h3_21
  have h4_22 : s4.getReg .x22 = BitVec.ofNat 64 (m - 1) := by rw [hr4_22, h3_22]; exact bv_sub_one (by omega) (by omega)
  obtain ⟨s5, g, hc4, hg, hpc5, hm4, hr5⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_W2_TOUR_END; omega) .x21 .x22 p2 s4 hpc4
  have hlt_iff : ((s4.getReg .x21).toNat < (s4.getReg .x22).toNat) ↔ (pos < m - 1) := by
    rw [h4_21, h4_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hg_le : g ≤ 2 := by rw [hg]; split_ifs <;> omega
  have hpc_eq : s5.pc = pcAt (if pos < m - 1 then IDX_W2_BLOCK_SETUP else IDX_W2_TOUR_END) := by
    rw [hpc5]; by_cases h : pos < m - 1
    · rw [ite_eq_left (hlt_iff.mpr h), ite_eq_left h]; unfold IDX_W2_BLOCK_SETUP; rfl
    · rw [ite_eq_right (mt hlt_iff.mp h), ite_eq_right h]
  exact ⟨s5, _, (((hc0.trans hc1).trans hc2).trans hc3).trans hc4, by omega, hpc_eq,
    hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0))),
    (hr5 .x29).trans ((hr4 .x29 (by decide)).trans ((hr3 .x29 (by decide)).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29)))),
    (hr5 .x30).trans ((hr4 .x30 (by decide)).trans ((hr3 .x30 (by decide)).trans ((hr2 .x30 (by decide)).trans (hr1 .x30 (by decide)))))⟩

/-- Block 27 (`w2_block_setup`, `5232..5252`): sets `SLOT_STOP := min (pos + stage1Beta cfg) m`,
`SLOT_S := stop - pos`, `SLOT_FOUND := 0`, jumping to `IDX_COMPUTE_WEIGHTS`. -/
theorem blk27_w2BlockSetup_at {cfg : BkzConfig} {regions : Option MemoryRegions} {heap m pos : Nat}
    (hcfg : cfg.valid) (hm256 : m ≤ 256) (hpos : pos + 1 < m)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (hp0 : words ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 m)
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_BLOCK_SETUP)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    let stop := min (pos + stage1Beta cfg) m
    ∃ t bs, Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 24 ∧
      t.pc = pcAt IDX_COMPUTE_WEIGHTS ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words w) ∧
      t.getMem (slotAddress heap SLOT_STOP) = BitVec.ofNat 64 stop ∧
      t.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos) ∧
      t.getMem (slotAddress heap SLOT_FOUND) = BitVec.ofNat 64 0 ∧
      SlotsBelowEq heap 50 s0 t ∧
      t.getMem (slotAddress heap SLOT_CHANGED) = s0.getMem (slotAddress heap SLOT_CHANGED) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  dsimp only
  let stop := min (pos + stage1Beta cfg) m
  have hs := (bkzBlockSlices cfg).b27; unfold blk27_w2BlockSetup at hs
  have ⟨p0, hs⟩ := hs.seq_cons_eq (next := 5238) (by unfold IDX_W2_BLOCK_SETUP; rw [len_loadWordAddrConst])
  have ⟨p1, hs⟩ := hs.seq_cons_eq (next := 5240) rfl
  have ⟨p2, hs⟩ := hs.seq_cons_eq (next := 5245) (by rw [len_loadConst5])
  have ⟨p3, _⟩ := hs.seq_cons_eq (next := 5253) rfl
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 4; decide
  have hsb_le : stage1Beta cfg ≤ 40 := by unfold stage1Beta; split_ifs <;> omega
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions) (start := 5232) (by omega)
    .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0 (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p0 s0 hpc h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 5238) (by omega)
    .x21 (by decide) (by unfold SLOT_POS; omega) p1.head s1 hpc1 ((hr1 .x29 (by decide)).trans h29) acc
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 pos := hr2_21.trans ((congrFun hm0 _).trans hPos)
  obtain ⟨s3, hc2, hpc3, hm2, hr3_23, hr3⟩ := ex_load_persist (cfg := cfg) (regions := regions) (idx := 5239) (j := 0) (by omega)
    .x23 (by decide) (by decide) p1.tail.head s2 hpc2 (hreal0.of_mem_eq (hm1.trans hm0)) acc ((hr2 .x18 (by decide)).trans hr1_18)
  have h3_21 := (hr3 .x21 (by decide)).trans h2_21; have h3_23 : s3.getReg .x23 = BitVec.ofNat 64 m := hr3_23.trans hp0
  have h3_29 := (hr3 .x29 (by decide)).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29))
  have h3_30 := (hr3 .x30 (by decide)).trans ((hr2 .x30 (by decide)).trans (hr1 .x30 (by decide)))
  obtain ⟨s4, hc3, hpc4, hm3, hr4_22, hr4⟩ := ex_loadConst5 (whole := bkzImage cfg) (regions := regions) (start := 5240) (by omega)
    .x22 (by decide) (stage1Beta cfg) (by omega) p2 s3 hpc3
  have h4_21 := (hr4 .x21 (by decide)).trans h3_21; have h4_23 := (hr4 .x23 (by decide)).trans h3_23
  have h4_29 := (hr4 .x29 (by decide)).trans h3_29; have h4_30 := (hr4 .x30 (by decide)).trans h3_30
  obtain ⟨s5, hc4, hpc5, hm4, hr5_22, hr5⟩ := ex_add (whole := bkzImage cfg) (regions := regions) (idx := 5245) (by omega)
    .x22 .x21 .x22 (by decide) p3.head s4 hpc4
  have h5_21 := (hr5 .x21 (by decide)).trans h4_21
  have h5_22 : s5.getReg .x22 = BitVec.ofNat 64 (pos + stage1Beta cfg) := by rw [hr5_22, h4_21, hr4_22, ← BitVec.ofNat_add]
  have h5_23 := (hr5 .x23 (by decide)).trans h4_23
  have h5_29 := (hr5 .x29 (by decide)).trans h4_29; have h5_30 := (hr5 .x30 (by decide)).trans h4_30
  -- Branch `BLTU x22 x23 8` (`5246`) + `ADDI x22 x23 0` (`5247`) → `5248` with `x22 = min (pos + stage1Beta) m`
  have hbltu := step_at (whole := bkzImage cfg) (regions := regions) (by omega) (.BLTU .x22 .x23 8)
    p3.tail.head s5 hpc5 (by cases regions <;> rfl) rfl
  have hmin_step : ∃ s7 bsM, Cps (bkzImage cfg) regions s5 s7 bsM bsM ∧ bsM ≤ 2 ∧
      s7.pc = pcAt 5248 ∧ s7.mem = s5.mem ∧
      s7.getReg .x21 = BitVec.ofNat 64 pos ∧ s7.getReg .x22 = BitVec.ofNat 64 stop ∧
      s7.getReg .x29 = BitVec.ofNat 64 heap ∧ s7.getReg .x30 = s0.getReg .x30 := by
    by_cases hlt : pos + stage1Beta cfg < m
    · have hult : (s5.getReg .x22).ult (s5.getReg .x23) = true := by
        rw [BitVec.ult_iff_toNat_lt, h5_22, h5_23, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hlt
      have hs_eq : execInstrBr s5 (.BLTU .x22 .x23 8) = s5.setPC (s5.pc + signExtend13 8) := by simp [execInstrBr, hult]
      refine ⟨execInstrBr s5 (.BLTU .x22 .x23 8), 1, hbltu, by omega, ?_,
        by rw [hs_eq]; rfl, by rw [hs_eq]; exact h5_21, ?_, by rw [hs_eq]; exact h5_29, by rw [hs_eq]; exact h5_30⟩
      · rw [hs_eq]; change s5.pc + signExtend13 8 = pcAt 5248; rw [hpc5]; exact pc_add_signExtend13_8 5246
      · rw [hs_eq]; change s5.getReg .x22 = _; rw [h5_22]; congr 1; dsimp [stop]; omega
    · have hult : (s5.getReg .x22).ult (s5.getReg .x23) = false := by
        cases h : (s5.getReg .x22).ult (s5.getReg .x23)
        · rfl
        · have hv := BitVec.ult_iff_toNat_lt.mp h
          rw [h5_22, h5_23, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      let s6 := execInstrBr s5 (.BLTU .x22 .x23 8)
      have hs6_eq : s6 = s5.setPC (s5.pc + 4) := by simp [s6, execInstrBr, hult]
      have hpc6 : s6.pc = pcAt 5247 := by rw [hs6_eq]; change s5.pc + 4 = _; rw [hpc5]; exact pc_add 5246 1
      obtain ⟨s7, hc6, hpc7, hm6, hr7_22, hr7⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 5247) (by omega)
        .x22 .x23 (by decide) 0 p3.tail.tail.head s6 hpc6
      have h7_22 : s7.getReg .x22 = BitVec.ofNat 64 stop := by
        rw [hr7_22, show s6.getReg .x23 = BitVec.ofNat 64 m by rw [hs6_eq]; exact h5_23]
        have h0 : signExtend12 (0 : BitVec 12) = 0#64 := by decide
        rw [h0, BitVec.add_zero]; congr 1; dsimp [stop]; omega
      exact ⟨s7, 2, hbltu.trans hc6, by omega, hpc7, hm6.trans (by rw [hs6_eq]; rfl),
        (hr7 .x21 (by decide)).trans (by rw [hs6_eq]; exact h5_21), h7_22,
        (hr7 .x29 (by decide)).trans (by rw [hs6_eq]; exact h5_29),
        (hr7 .x30 (by decide)).trans (by rw [hs6_eq]; exact h5_30)⟩
  obtain ⟨s7, bsM, hcM, hbsM, hpc7, hm57, h7_21, h7_22, h7_29, h7_30⟩ := hmin_step
  have hm07 : s7.mem = s0.mem := hm57.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0))))
  obtain ⟨s8, hc7, hpc8, hreal8, h8_stop, h8_sl, hr8⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5248) (by omega)
    .x22 (by unfold SLOT_STOP; omega) p3.tail.tail.tail.head s7 hpc7 h7_29 (hreal0.of_mem_eq hm07) acc
  obtain ⟨s9, hc8, hpc9, hm8, hr9_23, hr9⟩ := ex_sub (whole := bkzImage cfg) (regions := regions) (idx := 5249) (by omega)
    .x23 .x22 .x21 (by decide) p3.tail.tail.tail.tail.head s8 hpc8
  have h9_23 : s9.getReg .x23 = BitVec.ofNat 64 (stop - pos) := by
    rw [hr9_23, (hr8 .x22).trans h7_22, (hr8 .x21).trans h7_21]
    have hle : pos ≤ stop := by dsimp [stop]; omega
    have hadd : BitVec.ofNat 64 (stop - pos) + BitVec.ofNat 64 pos = BitVec.ofNat 64 stop := by
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel hle]
    exact (eq_sub_of_add_eq hadd).symm
  obtain ⟨s10, hc9, hpc10, hreal10, h10_s, h10_sl, hr10⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5250) (by omega)
    .x23 (by unfold SLOT_S; omega) p3.tail.tail.tail.tail.tail.head s9 hpc9 ((hr9 .x29 (by decide)).trans ((hr8 .x29).trans h7_29)) (hreal8.of_mem_eq hm8) acc
  obtain ⟨s11, hc10, hpc11, hreal11, h11_f, h11_sl, hr11⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5251) (by omega)
    .x0 (by unfold SLOT_FOUND; omega) p3.tail.tail.tail.tail.tail.tail.head s10 hpc10
    ((hr10 .x29).trans ((hr9 .x29 (by decide)).trans ((hr8 .x29).trans h7_29))) hreal10 acc
  obtain ⟨s12, hc11, hpc12, hm11, hr12⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_COMPUTE_WEIGHTS; omega) p3.tail.tail.tail.tail.tail.tail.tail.head s11 hpc11
  have hreal12 := hreal11.of_mem_eq hm11
  have hsl_0_12 : SlotsBelowEq heap 50 s0 s12 :=
    ((((((SlotsBelowEq.of_mem_eq hm07).trans
      (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_STOP; omega) h8_sl)).trans
      (SlotsBelowEq.of_mem_eq hm8)).trans
      (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_S; omega) h10_sl)).trans
      (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_FOUND; omega) h11_sl)).trans
      (SlotsBelowEq.of_mem_eq hm11))
  refine ⟨s12, _, (((((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hcM).trans hc7).trans hc8).trans hc9).trans hc10).trans hc11,
    by omega, hpc12, hreal12.toBase, hreal12.wordVal, ?_, ?_, ?_, hsl_0_12, ?_,
    (hr12 .x29).trans ((hr11 .x29).trans ((hr10 .x29).trans ((hr9 .x29 (by decide)).trans ((hr8 .x29).trans h7_29)))),
    (hr12 .x30).trans ((hr11 .x30).trans ((hr10 .x30).trans ((hr9 .x30 (by decide)).trans ((hr8 .x30).trans h7_30))))⟩
  · exact (congrFun hm11 _).trans ((h11_sl SLOT_STOP (by unfold SLOT_STOP; omega) (by unfold SLOT_STOP SLOT_FOUND; omega)).trans
      ((h10_sl SLOT_STOP (by unfold SLOT_STOP; omega) (by unfold SLOT_STOP SLOT_S; omega)).trans ((congrFun hm8 _).trans (h8_stop.trans h7_22))))
  · exact (congrFun hm11 _).trans ((h11_sl SLOT_S (by unfold SLOT_S; omega) (by unfold SLOT_S SLOT_FOUND; omega)).trans (h10_s.trans h9_23))
  · exact (congrFun hm11 _).trans (h11_f.trans (getReg_x0 s10))
  · exact (congrFun hm11 _).trans ((h11_sl SLOT_CHANGED (by unfold SLOT_CHANGED; omega) (by unfold SLOT_CHANGED SLOT_FOUND; omega)).trans
      ((h10_sl SLOT_CHANGED (by unfold SLOT_CHANGED; omega) (by unfold SLOT_CHANGED SLOT_S; omega)).trans
        ((congrFun hm8 _).trans ((h8_sl SLOT_CHANGED (by unfold SLOT_CHANGED; omega) (by unfold SLOT_CHANGED SLOT_STOP; omega)).trans (congrFun hm07 _)))))

/-- Block 28 (phase 1, `persist[0] = 1`): exits immediately to `IDX_EXIT` with memory untouched! -/
theorem blk28_w2Reenter_phase1_at {cfg : BkzConfig} {regions : Option MemoryRegions} {heap : Nat}
    (hcfg : cfg.valid) {baseCells : Cell → Int} {words : BkzWord → Word}
    (hp0 : words ⟨.persist, PERSIST_ACTIVE⟩ = 1#64)
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_REENTER)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ t bs, Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 12 ∧
      t.pc = pcAt IDX_EXIT ∧ t.mem = s0.mem ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  have hs := (bkzBlockSlices cfg).b28; unfold blk28_w2Reenter at hs
  have ⟨p0, hs⟩ := hs.seq_cons_eq (next := 5259) (by unfold IDX_W2_REENTER; rw [len_loadWordAddrConst])
  have ⟨p1, hs⟩ := hs.seq_cons_eq (next := 5261) rfl
  have ⟨p2, _⟩ := hs.seq_cons_eq (next := 5263) (by rw [len_gateNe])
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 4; decide
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions) (start := 5253) (by omega)
    .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0 (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p0 s0 hpc h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_load_persist (cfg := cfg) (regions := regions) (idx := 5259) (j := 0) (by omega)
    .x21 (by decide) (by decide) p1.head s1 hpc1 (hreal0.of_mem_eq hm0) acc hr1_18
  obtain ⟨s3, hc2, hpc3, hm2, hr3_22, hr3⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 5260) (by omega)
    .x22 .x0 (by decide) 1 p1.tail.head s2 hpc2
  obtain ⟨s4, g0, hc3, hg0, hpc4, hm3, hr4⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_EXIT; omega) .x21 .x22 p2 s3 hpc3
  have heq : s3.getReg .x21 = s3.getReg .x22 := by
    rw [(hr3 .x21 (by decide)).trans (hr2_21.trans hp0), hr3_22, getReg_x0]; decide
  simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte] at hg0 hpc4; subst hg0
  exact ⟨s4, _, ((hc0.trans hc1).trans hc2).trans hc3, by omega, hpc4, hm3.trans (hm2.trans (hm1.trans hm0)),
    (hr4 .x29).trans ((hr3 .x29 (by decide)).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29))),
    (hr4 .x30).trans ((hr3 .x30 (by decide)).trans ((hr2 .x30 (by decide)).trans (hr1 .x30 (by decide))))⟩

/-- Block 28 (Stage 1, `persist[0] = m ≥ 2`): copies `D[m] -> bkzC[0]`, saves `(tour, pos+1, 1)` to
`persist[1..3]`, and jumps to `REENTRY_INIT_IDX = 337`. -/
theorem blk28_w2Reenter_stage1_at {cfg : BkzConfig} {regions : Option MemoryRegions} {heap m tour pos : Nat}
    (hcfg : cfg.valid) (hm2 : 2 ≤ m) (hm256 : m ≤ 256) (hpos_lt : pos < 2 ^ 60)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (hp0 : words ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 m)
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_REENTER)
    (hDlen : Digit32Cell.usedLength s0 ((AnyCell.base ⟨.determinant, m⟩).pointer cfg heap) ≤ cfg.capC)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hTour : s0.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 tour)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ (t : State) (bs cy : Nat) (words' : BkzWord → Word),
      Cps (bkzImage cfg) regions s0 t bs cy ∧ bs ≤ 9000 ∧ cy ≤ 9000 ∧
      t.pc = pcAt REENTRY_INIT_IDX ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words' w) ∧
      words' ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 m ∧
      words' ⟨.persist, PERSIST_TOUR⟩ = BitVec.ofNat 64 tour ∧
      words' ⟨.persist, PERSIST_POS⟩ = BitVec.ofNat 64 (pos + 1) ∧
      words' ⟨.persist, PERSIST_CHANGED⟩ = BitVec.ofNat 64 1 ∧
      Digit32Cell.Valid t ((AnyCell.bkz ⟨.bkzC, 0⟩).pointer cfg heap) (cfg.capC) ∧
      Digit32Cell.value t ((AnyCell.bkz ⟨.bkzC, 0⟩).pointer cfg heap) = baseCells ⟨.determinant, m⟩ ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  have hs := (bkzBlockSlices cfg).b28; unfold blk28_w2Reenter at hs
  have ⟨p0, hs⟩ := hs.seq_cons_eq (next := 5259) (by unfold IDX_W2_REENTER; rw [len_loadWordAddrConst])
  have ⟨p1, hs⟩ := hs.seq_cons_eq (next := 5261) rfl
  have ⟨p2, hs⟩ := hs.seq_cons_eq (next := 5263) (by rw [len_gateNe])
  have ⟨p3, hs⟩ := hs.seq_cons_eq (next := 5276) (by rw [len_loadCellPtrReg])
  have ⟨p4, hs⟩ := hs.seq_cons_eq (next := 5282) (by rw [len_loadCellPtrConst])
  have ⟨p5, hs⟩ := hs.seq_cons_eq (next := 5283) rfl
  have ⟨p6, hs⟩ := hs.seq_cons_eq (next := 5289) (by rw [len_loadWordAddrConst])
  have ⟨p7, _⟩ := hs.seq_cons_eq (next := 5299) rfl
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 4; decide
  have hbkzC0_p : (AnyCell.bkz ⟨.bkzC, 0⟩).placed cfg := by change 0 < cfg.beta; exact hcfg.2.2.1
  have hdetM_p : (AnyCell.base ⟨.determinant, m⟩).placed cfg := by change m < 257; omega
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions) (start := 5253) (by omega)
    .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0 (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p0 s0 hpc h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_load_persist (cfg := cfg) (regions := regions) (idx := 5259) (j := 0) (by omega)
    .x21 (by decide) (by decide) p1.head s1 hpc1 (hreal0.of_mem_eq hm0) acc hr1_18
  obtain ⟨s3, hc2, hpc3, hm2, hr3_22, hr3⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 5260) (by omega)
    .x22 .x0 (by decide) 1 p1.tail.head s2 hpc2
  have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 m := (hr3 .x21 (by decide)).trans (hr2_21.trans hp0)
  have h3_22 : s3.getReg .x22 = 1#64 := by rw [hr3_22, getReg_x0]; decide
  obtain ⟨s4, g0, hc3, hg0, hpc4, hm3, hr4⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_EXIT; omega) .x21 .x22 p2 s3 hpc3
  have hne1 : s3.getReg .x21 ≠ s3.getReg .x22 := by
    intro h; rw [h3_21, h3_22] at h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simp at this; omega
  rw [ite_eq_left hne1] at hg0 hpc4; subst hg0
  have h4_21 := (hr4 .x21).trans h3_21
  have h4_29 := (hr4 .x29).trans ((hr3 .x29 (by decide)).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29)))
  have h4_30 := (hr4 .x30).trans ((hr3 .x30 (by decide)).trans ((hr2 .x30 (by decide)).trans (hr1 .x30 (by decide))))
  obtain ⟨s5, hc4, hpc5, hm4, hr5_18, hr5⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 5263) (idx := m) (by omega)
    .x18 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (by decide) (by decide) p3 s4 hpc4 h4_29 h4_21
  have h5_29 := (hr5 .x29 (by decide) (by decide)).trans h4_29
  have h5_30 := (hr5 .x30 (by decide) (by decide)).trans h4_30
  obtain ⟨s6, hc5, hpc6, hm5, hr6_20, hr6⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 5276) (by omega)
    .x20 (by decide) (by decide) (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg) 0
    (bkzCell_const_lt cfg hcfg ⟨.bkzC, 0⟩ hbkzC0_p) p4 s5 hpc5 h5_29
  have h6_18 := (hr6 .x18 (by decide)).trans hr5_18
  have h6_29 := (hr6 .x29 (by decide)).trans h5_29
  have h6_30 := (hr6 .x30 (by decide)).trans h5_30
  have hm06 : s6.mem = s0.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0))))
  let cnt := Digit32Cell.usedLength s6 ((AnyCell.base ⟨.determinant, m⟩).pointer cfg heap)
  have hcnt_eq : cnt = Digit32Cell.usedLength s0 ((AnyCell.base ⟨.determinant, m⟩).pointer cfg heap) :=
    congrArg BitVec.toNat (congrFun hm06 _)
  have hcnt_le_capC : cnt ≤ cfg.capC := hcnt_eq ▸ hDlen
  have hcnt_le_1377 : cnt ≤ 1377 := hcnt_le_capC.trans (Nat.min_le_left 1377 _)
  obtain ⟨s7, hCopy, _⟩ := call_copy_live (cfg := cfg) (regions := regions) (caller := 5282) (heap := heap)
    (by omega) p5.head s6 hpc6 (hreal0.of_mem_eq hm06) acc
    (.base ⟨.determinant, m⟩) (.bkz ⟨.bkzC, 0⟩) hdetM_p trivial hbkzC0_p (bkz_ne_base _ _)
    h6_18 hr6_20 cnt rfl hcnt_le_capC
  have h7_29 := (hCopy.registers .x29 (Or.inl rfl)).trans h6_29
  have h7_30 := (hCopy.registers .x30 (Or.inr rfl)).trans h6_30
  have h7_tour : s7.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 tour :=
    (hCopy.controls SLOT_TOUR (by unfold SLOT_TOUR; omega)).trans ((congrFun hm06 _).trans hTour)
  have h7_pos : s7.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos :=
    (hCopy.controls SLOT_POS (by unfold SLOT_POS; omega)).trans ((congrFun hm06 _).trans hPos)
  have hsl_07 : SlotsBelowEq heap 48 s0 s7 :=
    (SlotsBelowEq.of_mem_eq hm06).trans (SlotsBelowEq.of_controlFrame (by omega) hCopy.controls)
  -- `5283..5298`: reload `x18 = persist[0]`, store slots + `persist[1..3]`, `JAL REENTRY_INIT_IDX`
  obtain ⟨s8, hc7, hpc8, hm7, hr8_18, hr8⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions) (start := 5283) (by omega)
    .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0 (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p6 s7 hCopy.pc h7_29
  have h8_29 := (hr8 .x29 (by decide)).trans h7_29; have h8_30 := (hr8 .x30 (by decide)).trans h7_30
  obtain ⟨s9, hc8, hpc9, hm8, hr9_21, hr9⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 5289) (by omega)
    .x21 .x0 (by decide) 1 p7.head s8 hpc8
  have h9_21 : s9.getReg .x21 = BitVec.ofNat 64 1 := by rw [hr9_21, getReg_x0]; decide
  have h9_18 := (hr9 .x18 (by decide)).trans hr8_18
  have h9_29 := (hr9 .x29 (by decide)).trans h8_29; have h9_30 := (hr9 .x30 (by decide)).trans h8_30
  obtain ⟨s10, hc9, hpc10, hreal10, _, h10_sl, hr10⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5290) (by omega)
    .x21 (by unfold SLOT_CHANGED; omega) p7.tail.head s9 hpc9 h9_29 (hCopy.realizes.of_mem_eq (hm8.trans hm7)) acc
  obtain ⟨s11, hc10, hpc11, hm10, hr11_22, hr11⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 5291) (by omega)
    .x22 (by decide) (by unfold SLOT_POS; omega) p7.tail.tail.head s10 hpc10 ((hr10 .x29).trans h9_29) acc
  have h11_22 : s11.getReg .x22 = BitVec.ofNat 64 pos :=
    hr11_22.trans ((h10_sl SLOT_POS (by unfold SLOT_POS; omega) (by unfold SLOT_POS SLOT_CHANGED; omega)).trans
      ((congrFun (hm8.trans hm7) _).trans h7_pos))
  obtain ⟨s12, hc11, hpc12, hm11, hr12_22, hr12⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 5292) (by omega)
    .x22 .x22 (by decide) 1 p7.tail.tail.tail.head s11 hpc11
  have h12_22 : s12.getReg .x22 = BitVec.ofNat 64 (pos + 1) := by rw [hr12_22, h11_22]; exact bv_add_one
  obtain ⟨s13, hc12, hpc13, hreal13, _, h13_sl, hr13⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5293) (by omega)
    .x22 (by unfold SLOT_POS; omega) p7.tail.tail.tail.tail.head s12 hpc12
    ((hr12 .x29 (by decide)).trans ((hr11 .x29 (by decide)).trans ((hr10 .x29).trans h9_29)))
    (hreal10.of_mem_eq (hm11.trans hm10)) acc
  obtain ⟨s14, hc13, hpc14, hm13, hr14_23, hr14⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 5294) (by omega)
    .x23 (by decide) (by unfold SLOT_TOUR; omega) p7.tail.tail.tail.tail.tail.head s13 hpc13
    ((hr13 .x29).trans ((hr12 .x29 (by decide)).trans ((hr11 .x29 (by decide)).trans ((hr10 .x29).trans h9_29)))) acc
  have h14_23 : s14.getReg .x23 = BitVec.ofNat 64 tour :=
    hr14_23.trans ((h13_sl SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_POS; omega)).trans
      ((congrFun (hm11.trans hm10) _).trans ((h10_sl SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_CHANGED; omega)).trans
        ((congrFun (hm8.trans hm7) _).trans h7_tour))))
  have h14_18 : s14.getReg .x18 = (BkzWord.mk .persist 0).address cfg heap :=
    (hr14 .x18 (by decide)).trans ((hr13 .x18).trans ((hr12 .x18 (by decide)).trans ((hr11 .x18 (by decide)).trans ((hr10 .x18).trans h9_18))))
  have h14_21 : s14.getReg .x21 = BitVec.ofNat 64 1 :=
    (hr14 .x21 (by decide)).trans ((hr13 .x21).trans ((hr12 .x21 (by decide)).trans ((hr11 .x21 (by decide)).trans ((hr10 .x21).trans h9_21))))
  have h14_22 : s14.getReg .x22 = BitVec.ofNat 64 (pos + 1) :=
    (hr14 .x22 (by decide)).trans ((hr13 .x22).trans h12_22)
  have h14_29 : s14.getReg .x29 = BitVec.ofNat 64 heap :=
    (hr14 .x29 (by decide)).trans ((hr13 .x29).trans ((hr12 .x29 (by decide)).trans ((hr11 .x29 (by decide)).trans ((hr10 .x29).trans h9_29))))
  have h14_30 : s14.getReg .x30 = s0.getReg .x30 :=
    (hr14 .x30 (by decide)).trans ((hr13 .x30).trans ((hr12 .x30 (by decide)).trans ((hr11 .x30 (by decide)).trans ((hr10 .x30).trans h9_30))))
  obtain ⟨s15, hc14, hpc15, hreal15, hcf15, hr15⟩ := ex_store_persist (cfg := cfg) (regions := regions) (idx := 5295) (j := 1) (by omega)
    .x23 (by decide) p7.tail.tail.tail.tail.tail.tail.head s14 hpc14 (hreal13.of_mem_eq hm13) acc h14_18
  obtain ⟨s16, hc15, hpc16, hreal16, hcf16, hr16⟩ := ex_store_persist (cfg := cfg) (regions := regions) (idx := 5296) (j := 2) (by omega)
    .x22 (by decide) p7.tail.tail.tail.tail.tail.tail.tail.head s15 hpc15 hreal15 acc ((hr15 .x18).trans h14_18)
  obtain ⟨s17, hc16, hpc17, hreal17, hcf17, hr17⟩ := ex_store_persist (cfg := cfg) (regions := regions) (idx := 5297) (j := 3) (by omega)
    .x21 (by decide) p7.tail.tail.tail.tail.tail.tail.tail.tail.head s16 hpc16 hreal16 acc ((hr16 .x18).trans ((hr15 .x18).trans h14_18))
  obtain ⟨s18, hc17, hpc18, hm17, hr18⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold REENTRY_INIT_IDX; omega) p7.tail.tail.tail.tail.tail.tail.tail.tail.tail.head s17 hpc17
  have hreal18 := hreal17.of_mem_eq hm17
  have hbase18 : CellHeap64.Realizes s18 heap baseCells := by
    have htb := hreal18.toBase
    have hfn : (fun c => updateMap cells0 (.bkz ⟨.bkzC, 0⟩) (cells0 (.base ⟨.determinant, m⟩)) (.base c)) = baseCells := by
      funext c; simp [updateMap, base_ne_bkz, cells0]
    rwa [hfn] at htb
  have hsaved18 := hreal18.cellValid (.bkz ⟨.bkzC, 0⟩) hbkzC0_p (Or.inr rfl)
  simp only [updateMap, ↓reduceIte, cells0] at hsaved18
  have hsl_0_18 : SlotsBelowEq heap 48 s0 s18 :=
    ((((((((hsl_07.trans (SlotsBelowEq.of_mem_eq (hm8.trans hm7))).trans
      (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_CHANGED; omega) h10_sl)).trans
      (SlotsBelowEq.of_mem_eq (hm11.trans hm10))).trans
      (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_POS; omega) h13_sl)).trans
      (SlotsBelowEq.of_mem_eq hm13)).trans
      (SlotsBelowEq.of_controlFrame (by omega) hcf15)).trans
      (SlotsBelowEq.of_controlFrame (by omega) hcf16)).trans
      (SlotsBelowEq.of_controlFrame (by omega) hcf17)).trans
      (SlotsBelowEq.of_mem_eq hm17)
  refine ⟨s18, _, _, _,
    ((((((((((((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hCopy.execution).trans hc7).trans hc8).trans
      hc9).trans hc10).trans hc11).trans hc12).trans hc13).trans hc14).trans hc15).trans hc16).trans hc17,
    by omega, by omega, hpc18, hbase18, hreal18.wordVal,
    by simp [updateMap, PERSIST_ACTIVE]; exact hp0,
    by simp [updateMap, PERSIST_TOUR, h14_23],
    by simp [updateMap, PERSIST_POS, (hr15 .x22).trans h14_22],
    by simp [updateMap, PERSIST_CHANGED, (hr16 .x21).trans ((hr15 .x21).trans h14_21)],
    hsaved18.1, hsaved18.2, hsl_0_18,
    (hr18 .x29).trans ((hr17 .x29).trans ((hr16 .x29).trans ((hr15 .x29).trans h14_29))),
    (hr18 .x30).trans ((hr17 .x30).trans ((hr16 .x30).trans ((hr15 .x30).trans h14_30)))⟩

/-- Block 29 (phase 1, `persist[0] = 1`): exits immediately to `IDX_EXIT`! -/
theorem blk29_w2NoImprove_phase1_at {cfg : BkzConfig} {regions : Option MemoryRegions} {heap : Nat}
    (hcfg : cfg.valid) {baseCells : Cell → Int} {words : BkzWord → Word}
    (hp0 : words ⟨.persist, PERSIST_ACTIVE⟩ = 1#64)
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_NO_IMPROVE)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ t bs, Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 12 ∧
      t.pc = pcAt IDX_EXIT ∧ t.mem = s0.mem ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  have hs := (bkzBlockSlices cfg).b29; unfold blk29_w2NoImprove at hs
  have ⟨p0, hs⟩ := hs.seq_cons_eq (next := 5305) (by unfold IDX_W2_NO_IMPROVE; rw [len_loadWordAddrConst])
  have ⟨p1, hs⟩ := hs.seq_cons_eq (next := 5307) rfl
  have ⟨p2, _⟩ := hs.seq_cons_eq (next := 5309) (by rw [len_gateNe])
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 4; decide
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions) (start := 5299) (by omega)
    .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0 (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p0 s0 hpc h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_load_persist (cfg := cfg) (regions := regions) (idx := 5305) (j := 0) (by omega)
    .x21 (by decide) (by decide) p1.head s1 hpc1 (hreal0.of_mem_eq hm0) acc hr1_18
  obtain ⟨s3, hc2, hpc3, hm2, hr3_22, hr3⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 5306) (by omega)
    .x22 .x0 (by decide) 1 p1.tail.head s2 hpc2
  obtain ⟨s4, g0, hc3, hg0, hpc4, hm3, hr4⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_EXIT; omega) .x21 .x22 p2 s3 hpc3
  have heq : s3.getReg .x21 = s3.getReg .x22 := by
    rw [(hr3 .x21 (by decide)).trans (hr2_21.trans hp0), hr3_22, getReg_x0]; decide
  simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte] at hg0 hpc4; subst hg0
  exact ⟨s4, _, ((hc0.trans hc1).trans hc2).trans hc3, by omega, hpc4, hm3.trans (hm2.trans (hm1.trans hm0)),
    (hr4 .x29).trans ((hr3 .x29 (by decide)).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29))),
    (hr4 .x30).trans ((hr3 .x30 (by decide)).trans ((hr2 .x30 (by decide)).trans (hr1 .x30 (by decide))))⟩

/-- Block 29 (Stage 1, `persist[0] = m ≥ 2`): increments `SLOT_POS := pos + 1` and jumps to `IDX_W2_POS_LOOP`. -/
theorem blk29_w2NoImprove_stage1_at {cfg : BkzConfig} {regions : Option MemoryRegions} {heap m pos : Nat}
    (hcfg : cfg.valid) (hm2 : 2 ≤ m) (hm256 : m ≤ 256) (hpos : pos < 2 ^ 60)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (hp0 : words ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 m)
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_NO_IMPROVE)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ t bs, Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 16 ∧
      t.pc = pcAt IDX_W2_POS_LOOP ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words w) ∧
      t.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 (pos + 1) ∧
      (∀ slot < 64, slot ≠ SLOT_POS → t.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot)) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  have hs := (bkzBlockSlices cfg).b29; unfold blk29_w2NoImprove at hs
  have ⟨p0, hs⟩ := hs.seq_cons_eq (next := 5305) (by unfold IDX_W2_NO_IMPROVE; rw [len_loadWordAddrConst])
  have ⟨p1, hs⟩ := hs.seq_cons_eq (next := 5307) rfl
  have ⟨p2, hs⟩ := hs.seq_cons_eq (next := 5309) (by rw [len_gateNe])
  have ⟨p3, _⟩ := hs.seq_cons_eq (next := 5313) rfl
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 4; decide
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions) (start := 5299) (by omega)
    .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0 (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p0 s0 hpc h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_load_persist (cfg := cfg) (regions := regions) (idx := 5305) (j := 0) (by omega)
    .x21 (by decide) (by decide) p1.head s1 hpc1 (hreal0.of_mem_eq hm0) acc hr1_18
  obtain ⟨s3, hc2, hpc3, hm2, hr3_22, hr3⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 5306) (by omega)
    .x22 .x0 (by decide) 1 p1.tail.head s2 hpc2
  have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 m := (hr3 .x21 (by decide)).trans (hr2_21.trans hp0)
  have h3_22 : s3.getReg .x22 = 1#64 := by rw [hr3_22, getReg_x0]; decide
  obtain ⟨s4, g0, hc3, hg0, hpc4, hm3, hr4⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_EXIT; omega) .x21 .x22 p2 s3 hpc3
  have hne1 : s3.getReg .x21 ≠ s3.getReg .x22 := by
    intro h; rw [h3_21, h3_22] at h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simp at this; omega
  rw [ite_eq_left hne1] at hg0 hpc4; subst hg0
  have h4_29 := (hr4 .x29).trans ((hr3 .x29 (by decide)).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29)))
  have h4_30 := (hr4 .x30).trans ((hr3 .x30 (by decide)).trans ((hr2 .x30 (by decide)).trans (hr1 .x30 (by decide))))
  have hm04 : s4.mem = s0.mem := hm3.trans (hm2.trans (hm1.trans hm0))
  obtain ⟨s5, hc4, hpc5, hm4, hr5_21, hr5⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 5309) (by omega)
    .x21 (by decide) (by unfold SLOT_POS; omega) p3.head s4 hpc4 h4_29 acc
  obtain ⟨s6, hc5, hpc6, hm5, hr6_21, hr6⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 5310) (by omega)
    .x21 .x21 (by decide) 1 p3.tail.head s5 hpc5
  have h6_21 : s6.getReg .x21 = BitVec.ofNat 64 (pos + 1) := by
    rw [hr6_21, hr5_21.trans ((congrFun hm04 _).trans hPos)]; exact bv_add_one
  obtain ⟨s7, hc6, hpc7, hreal7, h7_pos, h7_sl, hr7⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5311) (by omega)
    .x21 (by unfold SLOT_POS; omega) p3.tail.tail.head s6 hpc6
    ((hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans h4_29))
    (hreal0.of_mem_eq (hm5.trans (hm4.trans hm04))) acc
  obtain ⟨s8, hc7, hpc8, hm7, hr8⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_W2_POS_LOOP; omega) p3.tail.tail.tail.head s7 hpc7
  have hreal8 := hreal7.of_mem_eq hm7
  exact ⟨s8, _, ((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7,
    by omega, hpc8, hreal8.toBase, hreal8.wordVal, (congrFun hm7 _).trans (h7_pos.trans h6_21),
    fun slot hlt hne => (congrFun hm7 _).trans ((h7_sl slot hlt hne).trans (congrFun (hm5.trans (hm4.trans hm04)) _)),
    (hr8 .x29).trans ((hr7 .x29).trans ((hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans h4_29))),
    (hr8 .x30).trans ((hr7 .x30).trans ((hr6 .x30 (by decide)).trans ((hr5 .x30 (by decide)).trans h4_30)))⟩

/-- Block 30 (`w2_tour_end`, `5313..5328`): advances Stage-1 tour or jumps to `IDX_W2_TRIM_CHECK`. -/
theorem blk30_w2TourEnd_at {cfg : BkzConfig} {regions : Option MemoryRegions} {heap tour : Nat}
    (htours_lt : cfg.tours < 2 ^ 33) (htour_lt : tour < cfg.tours) (changed : Bool)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_TOUR_END)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hTour : s0.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 tour)
    (hCh : s0.getMem (slotAddress heap SLOT_CHANGED) = BitVec.ofNat 64 (if changed then 1 else 0))
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    let cont : Bool := changed && decide (tour + 1 < cfg.tours)
    ∃ t bs, Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 18 ∧
      t.pc = pcAt (if cont then IDX_W2_POS_LOOP else IDX_W2_TRIM_CHECK) ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words w) ∧
      (cont = true →
        t.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 (tour + 1) ∧
        t.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 0 ∧
        t.getMem (slotAddress heap SLOT_CHANGED) = BitVec.ofNat 64 0) ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  dsimp only
  have hs := (bkzBlockSlices cfg).b30; unfold blk30_w2TourEnd at hs
  have ⟨p0, hs⟩ := hs.seq_cons_eq (next := 5317) (by unfold IDX_W2_TOUR_END; rfl)
  have ⟨p1, hs⟩ := hs.seq_cons_eq (next := 5319) (by rw [len_gateNe])
  have ⟨p2, hs⟩ := hs.seq_cons_eq (next := 5324) (by rw [len_loadConst5])
  have ⟨p3, hs⟩ := hs.seq_cons_eq (next := 5326) (by rw [len_gateLtu])
  have ⟨p4, _⟩ := hs.seq_cons_eq (next := 5329) rfl
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 5313) (by omega)
    .x21 (by decide) (by unfold SLOT_TOUR; omega) p0.head s0 hpc h29 acc
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 5314) (by omega)
    .x21 .x21 (by decide) 1 p0.tail.head s1 hpc1
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 (tour + 1) := by rw [hr2_21, hr1_21.trans hTour]; exact bv_add_one
  have h2_29 := (hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29)
  have h2_30 := (hr2 .x30 (by decide)).trans (hr1 .x30 (by decide))
  obtain ⟨s3, hc2, hpc3, hreal3, h3_tour, h3_sl, hr3⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5315) (by omega)
    .x21 (by unfold SLOT_TOUR; omega) p0.tail.tail.head s2 hpc2 h2_29 (hreal0.of_mem_eq (hm1.trans hm0)) acc
  have h3_21 := (hr3 .x21).trans h2_21; have h3_29 := (hr3 .x29).trans h2_29; have h3_30 := (hr3 .x30).trans h2_30
  have hsl_03 : SlotsBelowEq heap 48 s0 s3 :=
    (SlotsBelowEq.of_mem_eq (hm1.trans hm0)).trans (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_TOUR; omega) h3_sl)
  obtain ⟨s4, hc3, hpc4, hm3, hr4_22, hr4⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 5316) (by omega)
    .x22 (by decide) (by unfold SLOT_CHANGED; omega) p0.tail.tail.tail.head s3 hpc3 h3_29 acc
  have h4_21 := (hr4 .x21 (by decide)).trans h3_21
  have h4_22 : s4.getReg .x22 = BitVec.ofNat 64 (if changed then 1 else 0) :=
    hr4_22.trans ((h3_sl SLOT_CHANGED (by unfold SLOT_CHANGED; omega) (by unfold SLOT_CHANGED SLOT_TOUR; omega)).trans ((congrFun (hm1.trans hm0) _).trans hCh))
  have h4_29 := (hr4 .x29 (by decide)).trans h3_29; have h4_30 := (hr4 .x30 (by decide)).trans h3_30
  obtain ⟨s5, g1, hc4, hg1, hpc5, hm4, hr5⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_W2_TRIM_CHECK; omega) .x22 .x0 p1 s4 hpc4
  cases changed with
  | false =>
    have heq0 : s4.getReg .x22 = s4.getReg .x0 := by rw [h4_22, getReg_x0]; rfl
    simp only [heq0, ne_eq, not_true_eq_false, ↓reduceIte] at hg1 hpc5; subst hg1
    have hreal5 := hreal3.of_mem_eq (hm4.trans hm3)
    exact ⟨s5, 6, (((hc0.trans hc1).trans hc2).trans hc3).trans hc4, by omega, hpc5,
      hreal5.toBase, hreal5.wordVal, fun h => Bool.noConfusion h,
      hsl_03.trans (SlotsBelowEq.of_mem_eq (hm4.trans hm3)), (hr5 .x29).trans h4_29, (hr5 .x30).trans h4_30⟩
  | true =>
    have hne0 : s4.getReg .x22 ≠ s4.getReg .x0 := by rw [h4_22, getReg_x0]; decide
    rw [ite_eq_left hne0] at hg1 hpc5; subst hg1
    obtain ⟨s6, hc5, hpc6, hm5, hr6_22, hr6⟩ := ex_loadConst5 (whole := bkzImage cfg) (regions := regions) (start := 5319) (by omega)
      .x22 (by decide) cfg.tours htours_lt p2 s5 hpc5
    have h6_21 := (hr6 .x21 (by decide)).trans ((hr5 .x21).trans h4_21)
    have h6_29 := (hr6 .x29 (by decide)).trans ((hr5 .x29).trans h4_29)
    have h6_30 := (hr6 .x30 (by decide)).trans ((hr5 .x30).trans h4_30)
    obtain ⟨s7, g2, hc6, hg2, hpc7, hm6, hr7⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
      (by omega) (by unfold IDX_W2_TRIM_CHECK; omega) .x21 .x22 p3 s6 hpc6
    have hm37 : s7.mem = s3.mem := hm6.trans (hm5.trans (hm4.trans hm3))
    have hlt_iff : ((s6.getReg .x21).toNat < (s6.getReg .x22).toNat) ↔ (tour + 1 < cfg.tours) := by
      rw [h6_21, hr6_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases hmore : tour + 1 < cfg.tours
    · rw [ite_eq_left (hlt_iff.mpr hmore)] at hg2 hpc7; subst hg2
      obtain ⟨s8, hc7, hpc8, hreal8, h8_pos, h8_sl, hr8⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5326) (by omega)
        .x0 (by unfold SLOT_POS; omega) p4.head s7 hpc7 ((hr7 .x29).trans h6_29) (hreal3.of_mem_eq hm37) acc
      obtain ⟨s9, hc8, hpc9, hreal9, h9_ch, h9_sl, hr9⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5327) (by omega)
        .x0 (by unfold SLOT_CHANGED; omega) p4.tail.head s8 hpc8 ((hr8 .x29).trans ((hr7 .x29).trans h6_29)) hreal8 acc
      obtain ⟨s10, hc9, hpc10, hm9, hr10⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
        (by omega) (by unfold IDX_W2_POS_LOOP; omega) p4.tail.tail.head s9 hpc9
      have hreal10 := hreal9.of_mem_eq hm9
      have hcont_t : (true && decide (tour + 1 < cfg.tours)) = true := by simp [hmore]
      refine ⟨s10, _, (((((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7).trans hc8).trans hc9),
        by omega, by rw [hcont_t]; exact hpc10, hreal10.toBase, hreal10.wordVal, fun _ => ?_,
        (((hsl_03.trans (SlotsBelowEq.of_mem_eq hm37)).trans
          (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_POS; omega) h8_sl)).trans
          (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_CHANGED; omega) h9_sl)).trans (SlotsBelowEq.of_mem_eq hm9),
        (hr10 .x29).trans ((hr9 .x29).trans ((hr8 .x29).trans ((hr7 .x29).trans h6_29))),
        (hr10 .x30).trans ((hr9 .x30).trans ((hr8 .x30).trans ((hr7 .x30).trans h6_30)))⟩
      exact ⟨(congrFun hm9 _).trans ((h9_sl SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_CHANGED; omega)).trans
          ((h8_sl SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_POS; omega)).trans ((congrFun hm37 _).trans (h3_tour.trans h2_21)))),
        (congrFun hm9 _).trans ((h9_sl SLOT_POS (by unfold SLOT_POS; omega) (by unfold SLOT_POS SLOT_CHANGED; omega)).trans (h8_pos.trans (getReg_x0 s7))),
        (congrFun hm9 _).trans (h9_ch.trans (getReg_x0 s8))⟩
    · rw [ite_eq_right (mt hlt_iff.mp hmore)] at hg2 hpc7; subst hg2
      have hreal7 := hreal3.of_mem_eq hm37
      have hcont_f : (true && decide (tour + 1 < cfg.tours)) = false := by simp [hmore]
      exact ⟨s7, 12, (((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6,
        by omega, by rw [hcont_f]; exact hpc7, hreal7.toBase, hreal7.wordVal,
        fun h => by rw [hcont_f] at h; exact Bool.noConfusion h,
        hsl_03.trans (SlotsBelowEq.of_mem_eq hm37), (hr7 .x29).trans h6_29, (hr7 .x30).trans h6_30⟩

private theorem digit32_value_lt_pow : ∀ (ws : List Word), Digit32.Digits ws → Digit32.value ws < 2 ^ (32 * ws.length)
  | [], _ => by simp [Digit32.value]
  | w :: ws, hw => by
      have hw0 : w.toNat < 2 ^ 32 := hw w List.mem_cons_self
      have ih := digit32_value_lt_pow ws (fun u hu => hw u (List.mem_cons_of_mem w hu))
      simp only [Digit32.value, Digit32.base, List.length_cons]
      have hpow : 2 ^ (32 * (ws.length + 1)) = 2 ^ 32 * 2 ^ (32 * ws.length) := by
        rw [Nat.mul_add, Nat.mul_one, pow_add, Nat.mul_comm]
      rw [hpow]
      nlinarith

private theorem digit32Cell_natAbs_lt_pow {s : State} {ptr : Word} {cap : Nat}
    (hv : Digit32Cell.Valid s ptr cap) : (Digit32Cell.value s ptr).natAbs < 2 ^ (32 * cap) := by
  have hval_abs : (Digit32Cell.value s ptr).natAbs = Digit32.value (Digit32Cell.words s ptr) := by
    unfold Digit32Cell.value Digit32Cell.signedValue
    cases Digit32Cell.sign s ptr <;> simp
  rw [hval_abs]
  have hlt := digit32_value_lt_pow (Digit32Cell.words s ptr) hv.digits
  have hlen : (Digit32Cell.words s ptr).length ≤ cap := by
    rw [Digit32Cell.words, LimbMemory.readWords_length]; exact hv.fits
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 32 hlen))

/-- Block 31 (`w2_trim_check`, `5329..5431`): checks `D[m] > D[m-1]*D[1]`.
- If `D[m] ≤ D[m-1]*D[1]` → jumps to `IDX_W2_SVP_LAUNCH_M` with `persist[0] = m`.
- If `D[m] > D[m-1]*D[1]` → decrements `persist[0] := m - 1`:
  - if `m - 1 ≤ stage1Beta cfg` → jumps to `IDX_W2_SVP_LAUNCH_M` with `persist[0] = m - 1`;
  - else (`stage1Beta cfg < m - 1`) → resets `(tour, pos, changed) := (0, 0, 0)` and jumps to `IDX_W2_POS_LOOP`. -/
theorem blk31_w2TrimCheck_at {cfg : BkzConfig} {regions : Option MemoryRegions} {heap m : Nat}
    (hcfg : cfg.valid) (hm2 : 2 ≤ m) (hm256 : m ≤ 256)
    {baseCells : Cell → Int} {words : BkzWord → Word}
    (hp0 : words ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 m)
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_TRIM_CHECK)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    let trimmed : Bool := decide (baseCells ⟨.determinant, m - 1⟩ * baseCells ⟨.determinant, 1⟩ < baseCells ⟨.determinant, m⟩)
    ∃ (t : State) (bs cy : Nat) (baseCells' : Cell → Int) (words' : BkzWord → Word),
      Cps (bkzImage cfg) regions s0 t bs cy ∧ bs ≤ 26000000 ∧ cy ≤ 26000000 ∧
      t.pc = pcAt (if !trimmed then IDX_W2_SVP_LAUNCH_M
                   else if stage1Beta cfg < m - 1 then IDX_W2_POS_LOOP
                   else IDX_W2_SVP_LAUNCH_M) ∧
      CellHeap64.Realizes t heap baseCells' ∧
      (∀ c : Cell, c.kind ≠ .wide → baseCells' c = baseCells c) ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words' w) ∧
      words' ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 (if trimmed then m - 1 else m) ∧
      (trimmed = true → stage1Beta cfg < m - 1 →
        t.getMem (slotAddress heap SLOT_TOUR) = BitVec.ofNat 64 0 ∧
        t.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 0 ∧
        t.getMem (slotAddress heap SLOT_CHANGED) = BitVec.ofNat 64 0) ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  dsimp only
  have hs := (bkzBlockSlices cfg).b31; unfold blk31_w2TrimCheck at hs
  have ⟨p0, hs⟩ := hs.seq_cons_eq (next := 5335) (by unfold IDX_W2_TRIM_CHECK; rw [len_loadWordAddrConst])
  have ⟨p1, hs⟩ := hs.seq_cons_eq (next := 5337) rfl
  have ⟨p2, hs⟩ := hs.seq_cons_eq (next := 5350) (by rw [len_loadCellPtrReg])
  have ⟨p3, hs⟩ := hs.seq_cons_eq (next := 5356) (by rw [len_loadCellPtrConst])
  have ⟨p4, hs⟩ := hs.seq_cons_eq (next := 5362) (by rw [len_loadCellPtrConst])
  have ⟨p5, hs⟩ := hs.seq_cons_eq (next := 5363) rfl
  have ⟨p6, hs⟩ := hs.seq_cons_eq (next := 5369) (by rw [len_loadWordAddrConst])
  have ⟨p7, hs⟩ := hs.seq_cons_eq (next := 5370) rfl
  have ⟨p8, hs⟩ := hs.seq_cons_eq (next := 5383) (by rw [len_loadCellPtrReg])
  have ⟨p9, hs⟩ := hs.seq_cons_eq (next := 5389) (by rw [len_loadCellPtrConst])
  have ⟨p10, hs⟩ := hs.seq_cons_eq (next := 5395) (by rw [len_loadCellPtrConst])
  have ⟨p11, hs⟩ := hs.seq_cons_eq (next := 5396) rfl
  have ⟨p12, hs⟩ := hs.seq_cons_eq (next := 5402) (by rw [len_loadCellPtrConst])
  have ⟨p13, hs⟩ := hs.seq_cons_eq (next := 5410) (by rw [len_isPositiveX20])
  have ⟨p14, hs⟩ := hs.seq_cons_eq (next := 5412) (by rw [len_gateNe])
  have ⟨p15, hs⟩ := hs.seq_cons_eq (next := 5418) (by rw [len_loadWordAddrConst])
  have ⟨p16, hs⟩ := hs.seq_cons_eq (next := 5421) rfl
  have ⟨p17, hs⟩ := hs.seq_cons_eq (next := 5426) (by rw [len_loadConst5])
  have ⟨p18, hs⟩ := hs.seq_cons_eq (next := 5428) (by rw [len_gateLtu])
  have ⟨p19, _⟩ := hs.seq_cons_eq (next := 5432) rfl
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 4; decide
  have hdetM1_p : (AnyCell.base ⟨.determinant, m - 1⟩).placed cfg := by change m - 1 < 257; omega
  have hdet1_p : (AnyCell.base ⟨.determinant, 1⟩).placed cfg := by show 1 < 257; decide
  have hdetM_p : (AnyCell.base ⟨.determinant, m⟩).placed cfg := by change m < 257; omega
  have hwide0_p : (AnyCell.base ⟨.wide, 0⟩).placed cfg := by show 0 < 4; decide
  have hwide1_p : (AnyCell.base ⟨.wide, 1⟩).placed cfg := by show 1 < 4; decide
  -- `wide[0] := D[m-1] * D[1]` (`5329..5362`)
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions) (start := 5329) (by omega)
    .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0 (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p0 s0 hpc h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_load_persist (cfg := cfg) (regions := regions) (idx := 5335) (j := 0) (by omega)
    .x21 (by decide) (by decide) p1.head s1 hpc1 (hreal0.of_mem_eq hm0) acc hr1_18
  obtain ⟨s3, hc2, hpc3, hm2, hr3_22, hr3⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 5336) (by omega)
    .x22 .x21 (by decide) (-1) p1.tail.head s2 hpc2
  have h3_22 : s3.getReg .x22 = BitVec.ofNat 64 (m - 1) := by rw [hr3_22, hr2_21.trans hp0]; exact bv_sub_one (by omega) (by omega)
  have h3_29 := (hr3 .x29 (by decide)).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29))
  have h3_30 := (hr3 .x30 (by decide)).trans ((hr2 .x30 (by decide)).trans (hr1 .x30 (by decide)))
  obtain ⟨s4, hc3, hpc4, hm3, hr4_18, hr4⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 5337) (idx := m - 1) (by omega)
    .x18 .x22 (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (by decide) (by decide) p2 s3 hpc3 h3_29 h3_22
  obtain ⟨s5, hc4, hpc5, hm4, hr5_19, hr5⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 5350) (by omega)
    .x19 (by decide) (by decide) Kind.determinant.base Kind.determinant.stride 1 (by decide) p3 s4 hpc4 ((hr4 .x29 (by decide) (by decide)).trans h3_29)
  obtain ⟨s6, hc5, hpc6, hm5, hr6_20, hr6⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 5356) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (by decide) p4 s5 hpc5 ((hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide) (by decide)).trans h3_29))
  have h6_18 := (hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans hr4_18)
  have h6_19 := (hr6 .x19 (by decide)).trans hr5_19
  have h6_29 := (hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide) (by decide)).trans h3_29))
  have h6_30 := (hr6 .x30 (by decide)).trans ((hr5 .x30 (by decide)).trans ((hr4 .x30 (by decide) (by decide)).trans h3_30))
  have hm06 : s6.mem = s0.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0))))
  have hreal6 := hreal0.of_mem_eq hm06
  let lm1 := Digit32Cell.usedLength s6 ((AnyCell.base ⟨.determinant, m - 1⟩).pointer cfg heap)
  let l1 := Digit32Cell.usedLength s6 ((AnyCell.base ⟨.determinant, 1⟩).pointer cfg heap)
  have hlm1 : lm1 ≤ 1345 := (hreal6.cellValid (.base ⟨.determinant, m - 1⟩) hdetM1_p trivial).1.fits
  have hl1 : l1 ≤ 1345 := (hreal6.cellValid (.base ⟨.determinant, 1⟩) hdet1_p trivial).1.fits
  obtain ⟨s7, stMul, cyMul, hMul, hstMul, hcyMul⟩ := call_mul_live (cfg := cfg) (regions := regions) (caller := 5362) (heap := heap)
    (by omega) p5.head s6 hpc6 hreal6 acc
    (.base ⟨.determinant, m - 1⟩) (.base ⟨.determinant, 1⟩) (.base ⟨.wide, 0⟩)
    hdetM1_p trivial hdet1_p trivial hwide0_p (baseCell_ne_of_kind (by decide)) (baseCell_ne_of_kind (by decide))
    h6_18 h6_19 hr6_20 lm1 l1 rfl rfl (by change lm1 + l1 ≤ 172720; omega)
  have h7_29 := (hMul.registers .x29 (Or.inl rfl)).trans h6_29
  have h7_30 := (hMul.registers .x30 (Or.inr rfl)).trans h6_30
  have hcyMul_le : cyMul ≤ 25500000 := by
    have hmul_le : lm1 * l1 ≤ 1345 * 1345 := Nat.mul_le_mul hlm1 hl1
    have hmul14 : 14 * lm1 * l1 ≤ 14 * 1345 * 1345 := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 14 hmul_le
    omega
  -- `wide[1] := D[m] - wide[0]` (`5363..5395`)
  obtain ⟨s8, hc7, hpc8, hm7, hr8_18, hr8⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions) (start := 5363) (by omega)
    .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0 (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p6 s7 hMul.pc h7_29
  obtain ⟨s9, hc8, hpc9, hm8, hr9_21, hr9⟩ := ex_load_persist (cfg := cfg) (regions := regions) (idx := 5369) (j := 0) (by omega)
    .x21 (by decide) (by decide) p7.head s8 hpc8 (hMul.realizes.of_mem_eq hm7) acc hr8_18
  have h9_21 : s9.getReg .x21 = BitVec.ofNat 64 m := hr9_21.trans hp0
  have h9_29 := (hr9 .x29 (by decide)).trans ((hr8 .x29 (by decide)).trans h7_29)
  have h9_30 := (hr9 .x30 (by decide)).trans ((hr8 .x30 (by decide)).trans h7_30)
  obtain ⟨s10, hc9, hpc10, hm9, hr10_18, hr10⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 5370) (idx := m) (by omega)
    .x18 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (by decide) (by decide) p8 s9 hpc9 h9_29 h9_21
  obtain ⟨s11, hc10, hpc11, hm10, hr11_19, hr11⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 5383) (by omega)
    .x19 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (by decide) p9 s10 hpc10 ((hr10 .x29 (by decide) (by decide)).trans h9_29)
  obtain ⟨s12, hc11, hpc12, hm11, hr12_20, hr12⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 5389) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (by decide) p10 s11 hpc11 ((hr11 .x29 (by decide)).trans ((hr10 .x29 (by decide) (by decide)).trans h9_29))
  have h12_18 := (hr12 .x18 (by decide)).trans ((hr11 .x18 (by decide)).trans hr10_18)
  have h12_19 := (hr12 .x19 (by decide)).trans hr11_19
  have h12_29 := (hr12 .x29 (by decide)).trans ((hr11 .x29 (by decide)).trans ((hr10 .x29 (by decide) (by decide)).trans h9_29))
  have h12_30 := (hr12 .x30 (by decide)).trans ((hr11 .x30 (by decide)).trans ((hr10 .x30 (by decide) (by decide)).trans h9_30))
  have hm7_12 : s12.mem = s7.mem := hm11.trans (hm10.trans (hm9.trans (hm8.trans hm7)))
  have hreal12 := hMul.realizes.of_mem_eq hm7_12
  let lM := Digit32Cell.usedLength s12 ((AnyCell.base ⟨.determinant, m⟩).pointer cfg heap)
  let lW0 := Digit32Cell.usedLength s12 ((AnyCell.base ⟨.wide, 0⟩).pointer cfg heap)
  have hlM : lM ≤ 1345 := (hreal12.cellValid (.base ⟨.determinant, m⟩) hdetM_p trivial).1.fits
  -- `|wide[0]| = |D[m-1] * D[1]| < 2^(32*1345) * 2^(32*1345) = 2^(32*2690)` so `lW0 ≤ 2690`!
  have hlW0 : lW0 ≤ 2690 := by
    apply hreal12.usedLength_le hwide0_p trivial (by decide)
    have hm1_lt : (baseCells ⟨.determinant, m - 1⟩).natAbs < 2 ^ (32 * 1345) := by
      have hv := (hreal6.cellValid (.base ⟨.determinant, m - 1⟩) hdetM1_p trivial)
      have hv2 : Digit32Cell.value s6 ((AnyCell.base ⟨.determinant, m - 1⟩).pointer cfg heap) =
          baseCells ⟨.determinant, m - 1⟩ := hv.2
      rw [← hv2]; exact digit32Cell_natAbs_lt_pow hv.1
    have h1_lt : (baseCells ⟨.determinant, 1⟩).natAbs < 2 ^ (32 * 1345) := by
      have hv := (hreal6.cellValid (.base ⟨.determinant, 1⟩) hdet1_p trivial)
      have hv2 : Digit32Cell.value s6 ((AnyCell.base ⟨.determinant, 1⟩).pointer cfg heap) =
          baseCells ⟨.determinant, 1⟩ := hv.2
      rw [← hv2]; exact digit32Cell_natAbs_lt_pow hv.1
    simp only [updateMap, ↓reduceIte, cells0, Int.natAbs_mul]
    calc (baseCells ⟨.determinant, m - 1⟩).natAbs * (baseCells ⟨.determinant, 1⟩).natAbs
        < 2 ^ (32 * 1345) * 2 ^ (32 * 1345) := Nat.mul_lt_mul'' hm1_lt h1_lt
      _ = 2 ^ (32 * 2690) := by rw [← pow_add, show 32 * 1345 + 32 * 1345 = 32 * 2690 by decide]
  obtain ⟨s13, cySub, hSub, hcySub⟩ := call_add_sub_live (cfg := cfg) (regions := regions) (caller := 5395) (heap := heap)
    true (by omega) p11.head s12 hpc12 hreal12 acc
    (.base ⟨.determinant, m⟩) (.base ⟨.wide, 0⟩) (.base ⟨.wide, 1⟩)
    hdetM_p trivial hwide0_p trivial hwide1_p
    (baseCell_ne_of_kind (by decide)) (fun h => by injection h with h'; injection h'; omega)
    h12_18 h12_19 hr12_20 lM lW0 rfl rfl (by change max lM lW0 + 1 ≤ 172720; omega)
  have hcySub_le : cySub ≤ 80000 := by have : max lM lW0 ≤ 2690 := max_le (by omega) hlW0; omega
  have h13_29 := (hSub.registers .x29 (Or.inl rfl)).trans h12_29
  have h13_30 := (hSub.registers .x30 (Or.inr rfl)).trans h12_30
  have hsl_0_13 : SlotsBelowEq heap 48 s0 s13 :=
    (((SlotsBelowEq.of_mem_eq hm06).trans (SlotsBelowEq.of_controlFrame (by omega) hMul.controls)).trans
      (SlotsBelowEq.of_mem_eq hm7_12)).trans (SlotsBelowEq.of_controlFrame (by omega) hSub.controls)
  -- `5396..5411`: `loadCellPtrConst wide[1]`, `isPositiveX20`, `gateNe .x2 .x0 5410 IDX_W2_SVP_LAUNCH_M`
  obtain ⟨s14, hc13, hpc14, hm13, hr14_20, hr14⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 5396) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (by decide) p12 s13 hSub.pc h13_29
  have h14_29 := (hr14 .x29 (by decide)).trans h13_29; have h14_30 := (hr14 .x30 (by decide)).trans h13_30
  obtain ⟨s15, hcPos, hpc15, hm14_15, h15_2_raw, hr15⟩ := ex_isPositiveX20_live (cfg := cfg) (regions := regions) (start := 5402) (by omega) p13 s14 hpc14
    (hSub.realizes.of_mem_eq hm13) acc (.base ⟨.wide, 1⟩) hwide1_p trivial hr14_20
  have h15_2 : s15.getReg .x2 = (if 0 < baseCells ⟨.determinant, m⟩ - baseCells ⟨.determinant, m - 1⟩ * baseCells ⟨.determinant, 1⟩ then 1 else 0) := by
    have hne : AnyCell.base ⟨.determinant, m⟩ ≠ AnyCell.base ⟨.wide, 0⟩ := baseCell_ne_of_kind (by decide)
    simpa [updateMap, hne, cells0] using h15_2_raw
  have h15_29 := (hr15 .x29 (by decide)).trans h14_29
  have h15_30 := (hr15 .x30 (by decide)).trans h14_30
  have hm13_15 : s15.mem = s13.mem := hm14_15.trans hm13
  obtain ⟨s16, g1, hc15, hg1, hpc16, hm15, hr16⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_W2_SVP_LAUNCH_M; omega) .x2 .x0 p14 s15 hpc15
  have h16_29 := (hr16 .x29).trans h15_29; have h16_30 := (hr16 .x30).trans h15_30
  have hm13_16 : s16.mem = s13.mem := hm15.trans hm13_15
  have hreal16 := hSub.realizes.of_mem_eq hm13_16
  have hbaseFrame : ∀ (v : Int) (c : Cell), c.kind ≠ .wide →
      (fun c => (updateMap (updateMap cells0 (.base ⟨.wide, 0⟩) (cells0 (.base ⟨.determinant, m - 1⟩) * cells0 (.base ⟨.determinant, 1⟩)))
        (.base ⟨.wide, 1⟩) v) (.base c)) c = baseCells c := by
    intro v c hc
    have hne0 : AnyCell.base c ≠ AnyCell.base ⟨.wide, 0⟩ := fun h => hc (congrArg Cell.kind (AnyCell.base.inj h))
    have hne1 : AnyCell.base c ≠ AnyCell.base ⟨.wide, 1⟩ := fun h => hc (congrArg Cell.kind (AnyCell.base.inj h))
    simp [updateMap, hne0, hne1, cells0]
  have hc0_16 : Cps (bkzImage cfg) regions s0 s16 (6 + 1 + 1 + 13 + 6 + 6 + stMul + 6 + 1 + 13 + 6 + 6 + cySub + 6 + 8 + g1)
      (6 + 1 + 1 + 14 + 6 + 6 + cyMul + 6 + 1 + 14 + 6 + 6 + cySub + 6 + 8 + g1) :=
    ((((((((((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hMul.execution).trans hc7).trans hc8).trans
      hc9).trans hc10).trans hc11).trans hSub.execution).trans hc13).trans hcPos).trans hc15
  by_cases hgt : baseCells ⟨.determinant, m - 1⟩ * baseCells ⟨.determinant, 1⟩ < baseCells ⟨.determinant, m⟩
  · have htr_t : decide (baseCells ⟨.determinant, m - 1⟩ * baseCells ⟨.determinant, 1⟩ < baseCells ⟨.determinant, m⟩) = true := decide_eq_true hgt
    have h15_2_one : s15.getReg .x2 = 1 := by rw [h15_2, ite_eq_left (by omega)]
    have hne_x0 : s15.getReg .x2 ≠ s15.getReg .x0 := by rw [h15_2_one, getReg_x0]; decide
    rw [ite_eq_left hne_x0] at hg1 hpc16; subst hg1
    -- `5412..5427`: `persist[0] := m - 1`, `gateLtu (stage1Beta cfg) (m - 1) 5426 IDX_W2_SVP_LAUNCH_M`
    obtain ⟨s17, hc16, hpc17, hm16, hr17_18, hr17⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions) (start := 5412) (by omega)
      .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0 (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p15 s16 hpc16 h16_29
    obtain ⟨s18, hc17, hpc18, hm17, hr18_21, hr18⟩ := ex_load_persist (cfg := cfg) (regions := regions) (idx := 5418) (j := 0) (by omega)
      .x21 (by decide) (by decide) p16.head s17 hpc17 (hreal16.of_mem_eq hm16) acc hr17_18
    obtain ⟨s19, hc18, hpc19, hm18, hr19_21, hr19⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 5419) (by omega)
      .x21 .x21 (by decide) (-1) p16.tail.head s18 hpc18
    have h19_21 : s19.getReg .x21 = BitVec.ofNat 64 (m - 1) := by rw [hr19_21, hr18_21.trans hp0]; exact bv_sub_one (by omega) (by omega)
    have h19_18 := (hr19 .x18 (by decide)).trans ((hr18 .x18 (by decide)).trans hr17_18)
    have h19_29 := (hr19 .x29 (by decide)).trans ((hr18 .x29 (by decide)).trans ((hr17 .x29 (by decide)).trans h16_29))
    have h19_30 := (hr19 .x30 (by decide)).trans ((hr18 .x30 (by decide)).trans ((hr17 .x30 (by decide)).trans h16_30))
    obtain ⟨s20, hc19, hpc20, hreal20, hcf20, hr20⟩ := ex_store_persist (cfg := cfg) (regions := regions) (idx := 5420) (j := 0) (by omega)
      .x21 (by decide) p16.tail.tail.head s19 hpc19 (hreal16.of_mem_eq (hm18.trans (hm17.trans hm16))) acc h19_18
    have hsb_lt : stage1Beta cfg < 2 ^ 33 := by unfold stage1Beta; split_ifs <;> omega
    obtain ⟨s21, hc20, hpc21, hm20, hr21_22, hr21⟩ := ex_loadConst5 (whole := bkzImage cfg) (regions := regions) (start := 5421) (by omega)
      .x22 (by decide) (stage1Beta cfg) hsb_lt p17 s20 hpc20
    have h21_21 := (hr21 .x21 (by decide)).trans ((hr20 .x21).trans h19_21)
    have h21_29 := (hr21 .x29 (by decide)).trans ((hr20 .x29).trans h19_29)
    have h21_30 := (hr21 .x30 (by decide)).trans ((hr20 .x30).trans h19_30)
    obtain ⟨s22, g2, hc21, hg2, hpc22, hm21, hr22⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
      (by omega) (by unfold IDX_W2_SVP_LAUNCH_M; omega) .x22 .x21 p18 s21 hpc21
    have h22_29 := (hr22 .x29).trans h21_29; have h22_30 := (hr22 .x30).trans h21_30
    have hreal22 := hreal20.of_mem_eq (hm21.trans hm20)
    have hsl_0_22 : SlotsBelowEq heap 48 s0 s22 :=
      (((hsl_0_13.trans (SlotsBelowEq.of_mem_eq (hm18.trans (hm17.trans (hm16.trans hm13_16))))).trans
        (SlotsBelowEq.of_controlFrame (by omega) hcf20)).trans (SlotsBelowEq.of_mem_eq (hm21.trans hm20)))
    have hlt_iff : ((s21.getReg .x22).toNat < (s21.getReg .x21).toNat) ↔ (stage1Beta cfg < m - 1) := by
      rw [hr21_22, h21_21, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases hcont : stage1Beta cfg < m - 1
    · rw [ite_eq_left (hlt_iff.mpr hcont)] at hg2 hpc22; subst hg2
      obtain ⟨s23, hc22, hpc23, hreal23, h23_t, h23_sl, hr23⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5428) (by omega)
        .x0 (by unfold SLOT_TOUR; omega) p19.head s22 hpc22 h22_29 hreal22 acc
      obtain ⟨s24, hc23, hpc24, hreal24, h24_p, h24_sl, hr24⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5429) (by omega)
        .x0 (by unfold SLOT_POS; omega) p19.tail.head s23 hpc23 ((hr23 .x29).trans h22_29) hreal23 acc
      obtain ⟨s25, hc24, hpc25, hreal25, h25_c, h25_sl, hr25⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5430) (by omega)
        .x0 (by unfold SLOT_CHANGED; omega) p19.tail.tail.head s24 hpc24 ((hr24 .x29).trans ((hr23 .x29).trans h22_29)) hreal24 acc
      obtain ⟨s26, hc25, hpc26, hm25, hr26⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
        (by omega) (by unfold IDX_W2_POS_LOOP; omega) p19.tail.tail.tail.head s25 hpc25
      have hreal26 := hreal25.of_mem_eq hm25
      refine ⟨s26, _, _, _, _,
        (((((((((hc0_16.trans hc16).trans hc17).trans hc18).trans hc19).trans hc20).trans hc21).trans hc22).trans hc23).trans hc24).trans hc25,
        by omega, by omega, by simp [htr_t, hcont, hpc26], hreal26.toBase, hbaseFrame _, hreal26.wordVal,
        by simp [htr_t, updateMap, PERSIST_ACTIVE, h19_21], fun _ _ => ?_,
        (((hsl_0_22.trans (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_TOUR; omega) h23_sl)).trans
          (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_POS; omega) h24_sl)).trans
          (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_CHANGED; omega) h25_sl)).trans (SlotsBelowEq.of_mem_eq hm25),
        (hr26 .x29).trans ((hr25 .x29).trans ((hr24 .x29).trans ((hr23 .x29).trans h22_29))),
        (hr26 .x30).trans ((hr25 .x30).trans ((hr24 .x30).trans ((hr23 .x30).trans h22_30)))⟩
      exact ⟨(congrFun hm25 _).trans ((h25_sl SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_CHANGED; omega)).trans
          ((h24_sl SLOT_TOUR (by unfold SLOT_TOUR; omega) (by unfold SLOT_TOUR SLOT_POS; omega)).trans (h23_t.trans (getReg_x0 s22)))),
        (congrFun hm25 _).trans ((h25_sl SLOT_POS (by unfold SLOT_POS; omega) (by unfold SLOT_POS SLOT_CHANGED; omega)).trans (h24_p.trans (getReg_x0 s23))),
        (congrFun hm25 _).trans (h25_c.trans (getReg_x0 s24))⟩
    · rw [ite_eq_right (mt hlt_iff.mp hcont)] at hg2 hpc22; subst hg2
      exact ⟨s22, _, _, _, _,
        (((((hc0_16.trans hc16).trans hc17).trans hc18).trans hc19).trans hc20).trans hc21,
        by omega, by omega, by simp [htr_t, hcont, hpc22], hreal22.toBase, hbaseFrame _, hreal22.wordVal,
        by simp [htr_t, updateMap, PERSIST_ACTIVE, h19_21], fun _ h => absurd h hcont, hsl_0_22, h22_29, h22_30⟩
  · have htr_f : decide (baseCells ⟨.determinant, m - 1⟩ * baseCells ⟨.determinant, 1⟩ < baseCells ⟨.determinant, m⟩) = false := decide_eq_false hgt
    have h15_2_zero : s15.getReg .x2 = 0 := by rw [h15_2, ite_eq_right (by omega)]
    have heq_x0 : s15.getReg .x2 = s15.getReg .x0 := by rw [h15_2_zero, getReg_x0]; rfl
    simp only [heq_x0, ne_eq, not_true_eq_false, ↓reduceIte] at hg1 hpc16; subst hg1
    exact ⟨s16, _, _, _, _, hc0_16, by omega, by omega, by simp [htr_f, hpc16],
      hreal16.toBase, hbaseFrame _, hreal16.wordVal, by simp [htr_f]; exact hp0,
      fun h => by rw [htr_f] at h; exact Bool.noConfusion h,
      hsl_0_13.trans (SlotsBelowEq.of_mem_eq hm13_16), h16_29, h16_30⟩

/-- Shared tail of Block 32 starting at `IDX_W2_SVP_GO = 5441`. -/
private theorem blk32_svpGo_at {cfg : BkzConfig} {regions : Option MemoryRegions} {heap m : Nat}
    (hcfg : cfg.valid) {baseCells : Cell → Int} {words : BkzWord → Word}
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_SVP_GO)
    (h21 : s0.getReg .x21 = BitVec.ofNat 64 m)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ (t : State) (bs : Nat) (words' : BkzWord → Word),
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 16 ∧
      t.pc = pcAt IDX_COMPUTE_WEIGHTS ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words' w) ∧
      words' ⟨.persist, PERSIST_ACTIVE⟩ = 1#64 ∧
      t.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 0 ∧
      t.getMem (slotAddress heap SLOT_STOP) = BitVec.ofNat 64 m ∧
      t.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 m ∧
      t.getMem (slotAddress heap SLOT_FOUND) = BitVec.ofNat 64 0 ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  have hs := (bkzBlockSlices cfg).b32; unfold blk32_w2SvpLaunch at hs
  have ⟨_, hs⟩ := hs.seq_cons_eq (next := 5434) (by unfold IDX_W2_SVP_LAUNCH_K; rfl)
  have ⟨_, hs⟩ := hs.seq_cons_eq (next := 5440) (by rw [len_loadWordAddrConst])
  have ⟨_, hs⟩ := hs.seq_cons_eq (next := 5441) rfl
  have ⟨p0, hs⟩ := hs.seq_cons_eq (next := 5447) (by rw [len_loadWordAddrConst])
  have ⟨p1, _⟩ := hs.seq_cons_eq (next := 5454) rfl
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 4; decide
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions) (start := 5441) (by omega)
    .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0 (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p0 s0 hpc h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_22, hr2⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 5447) (by omega)
    .x22 .x0 (by decide) 1 p1.head s1 hpc1
  have h2_22 : s2.getReg .x22 = 1#64 := by rw [hr2_22, getReg_x0]; decide
  have h2_18 := (hr2 .x18 (by decide)).trans hr1_18
  have h2_21 := (hr2 .x21 (by decide)).trans ((hr1 .x21 (by decide)).trans h21)
  have h2_29 := (hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29)
  have h2_30 := (hr2 .x30 (by decide)).trans (hr1 .x30 (by decide))
  obtain ⟨s3, hc2, hpc3, hreal3, hcf3, hr3⟩ := ex_store_persist (cfg := cfg) (regions := regions) (idx := 5448) (j := 0) (by omega)
    .x22 (by decide) p1.tail.head s2 hpc2 (hreal0.of_mem_eq (hm1.trans hm0)) acc h2_18
  obtain ⟨s4, hc3, hpc4, hreal4, h4_pos, h4_sl, hr4⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5449) (by omega)
    .x0 (by unfold SLOT_POS; omega) p1.tail.tail.head s3 hpc3 ((hr3 .x29).trans h2_29) hreal3 acc
  obtain ⟨s5, hc4, hpc5, hreal5, h5_stop, h5_sl, hr5⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5450) (by omega)
    .x21 (by unfold SLOT_STOP; omega) p1.tail.tail.tail.head s4 hpc4 ((hr4 .x29).trans ((hr3 .x29).trans h2_29)) hreal4 acc
  obtain ⟨s6, hc5, hpc6, hreal6, h6_s, h6_sl, hr6⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5451) (by omega)
    .x21 (by unfold SLOT_S; omega) p1.tail.tail.tail.tail.head s5 hpc5 ((hr5 .x29).trans ((hr4 .x29).trans ((hr3 .x29).trans h2_29))) hreal5 acc
  obtain ⟨s7, hc6, hpc7, hreal7, h7_f, h7_sl, hr7⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 5452) (by omega)
    .x0 (by unfold SLOT_FOUND; omega) p1.tail.tail.tail.tail.tail.head s6 hpc6
    ((hr6 .x29).trans ((hr5 .x29).trans ((hr4 .x29).trans ((hr3 .x29).trans h2_29)))) hreal6 acc
  obtain ⟨s8, hc7, hpc8, hm7, hr8⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_COMPUTE_WEIGHTS; omega) p1.tail.tail.tail.tail.tail.tail.head s7 hpc7
  have hreal8 := hreal7.of_mem_eq hm7
  have h4_21 := (hr4 .x21).trans ((hr3 .x21).trans h2_21)
  have h5_21 := (hr5 .x21).trans h4_21
  refine ⟨s8, _, updateMap words ⟨.persist, 0⟩ (s2.getReg .x22), ((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7,
    by omega, hpc8, hreal8.toBase, hreal8.wordVal, by simp [updateMap, PERSIST_ACTIVE, h2_22], ?_, ?_, ?_, ?_, ?_,
    (hr8 .x29).trans ((hr7 .x29).trans ((hr6 .x29).trans ((hr5 .x29).trans ((hr4 .x29).trans ((hr3 .x29).trans h2_29))))),
    (hr8 .x30).trans ((hr7 .x30).trans ((hr6 .x30).trans ((hr5 .x30).trans ((hr4 .x30).trans ((hr3 .x30).trans h2_30)))))⟩
  · exact (congrFun hm7 _).trans ((h7_sl SLOT_POS (by unfold SLOT_POS; omega) (by unfold SLOT_POS SLOT_FOUND; omega)).trans
      ((h6_sl SLOT_POS (by unfold SLOT_POS; omega) (by unfold SLOT_POS SLOT_S; omega)).trans
        ((h5_sl SLOT_POS (by unfold SLOT_POS; omega) (by unfold SLOT_POS SLOT_STOP; omega)).trans (h4_pos.trans (getReg_x0 s3)))))
  · exact (congrFun hm7 _).trans ((h7_sl SLOT_STOP (by unfold SLOT_STOP; omega) (by unfold SLOT_STOP SLOT_FOUND; omega)).trans
      ((h6_sl SLOT_STOP (by unfold SLOT_STOP; omega) (by unfold SLOT_STOP SLOT_S; omega)).trans (h5_stop.trans h4_21)))
  · exact (congrFun hm7 _).trans ((h7_sl SLOT_S (by unfold SLOT_S; omega) (by unfold SLOT_S SLOT_FOUND; omega)).trans (h6_s.trans h5_21))
  · exact (congrFun hm7 _).trans (h7_f.trans (getReg_x0 s6))
  · exact (((((SlotsBelowEq.of_mem_eq (hm1.trans hm0)).trans (SlotsBelowEq.of_controlFrame (by omega) hcf3)).trans
      (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_POS; omega) h4_sl)).trans
      (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_STOP; omega) h5_sl)).trans
      (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_S; omega) h6_sl)).trans
      ((SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_FOUND; omega) h7_sl).trans (SlotsBelowEq.of_mem_eq hm7))

theorem blk32_w2SvpLaunch_k_at {cfg : BkzConfig} {regions : Option MemoryRegions} {heap k : Nat}
    (hcfg : cfg.valid) {baseCells : Cell → Int} {words : BkzWord → Word}
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_SVP_LAUNCH_K)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap) (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ (t : State) (bs : Nat) (words' : BkzWord → Word),
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 20 ∧
      t.pc = pcAt IDX_COMPUTE_WEIGHTS ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words' w) ∧
      words' ⟨.persist, PERSIST_ACTIVE⟩ = 1#64 ∧
      t.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 0 ∧
      t.getMem (slotAddress heap SLOT_STOP) = BitVec.ofNat 64 k ∧
      t.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 k ∧
      t.getMem (slotAddress heap SLOT_FOUND) = BitVec.ofNat 64 0 ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = BitVec.ofNat 64 k := by
  have hs := (bkzBlockSlices cfg).b32; unfold blk32_w2SvpLaunch at hs
  have ⟨p0, _⟩ := hs.seq_cons_eq (next := 5434) (by unfold IDX_W2_SVP_LAUNCH_K; rfl)
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 5432) (by omega)
    .x21 .x30 (by decide) 0 p0.head s0 hpc
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 k := by
    rw [hr1_21, h30, show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero]
  obtain ⟨s2, hc1, hpc2, hm1, hr2⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
    (by unfold IDX_W2_SVP_LAUNCH_K; omega) (by unfold IDX_W2_SVP_GO; omega) p0.tail.head s1 hpc1
  have hm02 : s2.mem = s0.mem := hm1.trans hm0
  obtain ⟨s3, bs, w', hc2, hbs, hpc3, hR3, hW3, hp1, hP, hSt, hS, hF, hsl, h3_29, h3_30⟩ :=
    blk32_svpGo_at hcfg s2 hpc2 ((hr2 .x21).trans h1_21) ((hr2 .x29).trans ((hr1 .x29 (by decide)).trans h29))
      (CellHeap64.realizes_of_memory hBaseReal hm02) (fun w hw => (congrFun hm02 _).trans (hWords w hw)) acc
  exact ⟨s3, _, w', (hc0.trans hc1).trans hc2, by omega, hpc3, hR3, hW3, hp1, hP, hSt, hS, hF,
    (SlotsBelowEq.of_mem_eq hm02).trans hsl, h3_29, h3_30.trans ((hr2 .x30).trans ((hr1 .x30 (by decide)).trans h30))⟩

theorem blk32_w2SvpLaunch_m_at {cfg : BkzConfig} {regions : Option MemoryRegions} {heap m : Nat}
    (hcfg : cfg.valid) {baseCells : Cell → Int} {words : BkzWord → Word}
    (hp0 : words ⟨.persist, PERSIST_ACTIVE⟩ = BitVec.ofNat 64 m)
    (s0 : State) (hpc : s0.pc = pcAt IDX_W2_SVP_LAUNCH_M)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hBaseReal : CellHeap64.Realizes s0 heap baseCells)
    (hWords : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words w)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    ∃ (t : State) (bs : Nat) (words' : BkzWord → Word),
      Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 25 ∧
      t.pc = pcAt IDX_COMPUTE_WEIGHTS ∧
      CellHeap64.Realizes t heap baseCells ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words' w) ∧
      words' ⟨.persist, PERSIST_ACTIVE⟩ = 1#64 ∧
      t.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 0 ∧
      t.getMem (slotAddress heap SLOT_STOP) = BitVec.ofNat 64 m ∧
      t.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 m ∧
      t.getMem (slotAddress heap SLOT_FOUND) = BitVec.ofNat 64 0 ∧
      SlotsBelowEq heap 48 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧ t.getReg .x30 = s0.getReg .x30 := by
  have hs := (bkzBlockSlices cfg).b32; unfold blk32_w2SvpLaunch at hs
  have ⟨_, hs⟩ := hs.seq_cons_eq (next := 5434) (by unfold IDX_W2_SVP_LAUNCH_K; rfl)
  have ⟨p0, hs⟩ := hs.seq_cons_eq (next := 5440) (by rw [len_loadWordAddrConst])
  have ⟨p1, _⟩ := hs.seq_cons_eq (next := 5441) rfl
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal c hp | bkz _ => exact False.elim hl, hWords⟩
  have hp0_p : (BkzWord.mk .persist 0).placed cfg := by show 0 < 4; decide
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions) (start := 5434) (by omega)
    .x18 (by decide) (by decide) (BkzWordKind.persist.base cfg) 0 (bkzWord_const_lt cfg hcfg ⟨.persist, 0⟩ hp0_p) p0 s0 hpc h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_load_persist (cfg := cfg) (regions := regions) (idx := 5440) (j := 0) (by omega)
    .x21 (by decide) (by decide) p1.head s1 hpc1 (hreal0.of_mem_eq hm0) acc hr1_18
  have hm02 : s2.mem = s0.mem := hm1.trans hm0
  obtain ⟨s3, bs, w', hc2, hbs, hpc3, hR3, hW3, hp1, hP, hSt, hS, hF, hsl, h3_29, h3_30⟩ :=
    blk32_svpGo_at hcfg s2 hpc2 (hr2_21.trans hp0) ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29))
      (CellHeap64.realizes_of_memory hBaseReal hm02) (fun w hw => (congrFun hm02 _).trans (hWords w hw)) acc
  exact ⟨s3, _, w', (hc0.trans hc1).trans hc2, by omega, hpc3, hR3, hW3, hp1, hP, hSt, hS, hF,
    (SlotsBelowEq.of_mem_eq hm02).trans hsl, h3_29, h3_30.trans ((hr2 .x30 (by decide)).trans (hr1 .x30 (by decide)))⟩


#print axioms lllNative_gramDet_eq_or_drop_99
#print axioms blk24_w2Entry_resume_at
#print axioms blk28_w2Reenter_stage1_at
#print axioms blk31_w2TrimCheck_at

end HermiteSVP.Bkz.W2Blocks
