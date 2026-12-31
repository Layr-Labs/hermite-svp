import Submission.W6.W8Poly180

/-!
# Wave-14 Self-Dual BKZ Stage A Split-Chord Bound `U_SD` & Mode B `(1+η)` Transfer (`W14SdbkzChord`)

Pure-math Lean 4.36.0 leaf (imports ONLY `W8Poly180`; zero RV64IM / `W6Coroutine` / `Compressor` deps,
compiling in parallel at `t = 0`).

Provides:
1. **`blockPotR D pos s r`**: normalized log-Gram-determinant potential (definitionally identical to
   `W6CoroutineB2.blockPot st pos s hstop r` when `D q := ((D st ⟨q, _⟩ : Int) : ℝ)`).
2. **`modeB_dual_step_to_blockPot`**: exact algebraic transfer from a Mode B dual-SVP call
   (`‖w‖ ≤ 2^δ * ((1 + η) / (1 - η)) * γ_p(L) * (D(a)/D(c))^{1/(2L)}`) + `dual_euclid` insertion +
   LLL prefix monotonicity (`D'' ≤ D'`) directly to the backward Gauss–Seidel recurrence:
     `g'(c - 1) ≤ (1 / L) * g(a) + ((L - 1) / L) * g'(c) + (lnGbCENat180 L + epsD) / D24`
   with exact `-A / s` cancellation and honest squared-norm `2 * ln((1 + η) / (1 - η)) ≈ 4η` pricing.
3. **Pure-`Nat` `O(T · s)` `sdbkzIterUQ24_180`**: `T_inner` tours of (forward primal sweep + backward
   dual sweep) followed by `m = s - b_prev` final forward primal calls, with:
   - `gsPrimalTourEps_sound`, `gsDualTourEps_sound`, `gsPrimalPrefixEps_sound`,
   - `sdbkz_stageA_split_chord_sound` (preserving `D(pos + m)` across Stage B unimodular `[0, m)` / `[m, s)`
     and seam Lovász swaps `D'(pos + m) ≤ D(pos + m)`),
   - `gsPrimalTourEps_mono` & `gsDualTourEps_mono` (dimension monotonicity `2 ≤ k ≤ n` for both primal
     and dual sweeps — used directly by `W14OuterSched`!).

Strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`.
-/

set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 4800000

namespace HermiteSVP.W14.SdbkzChord

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyConstrs HermiteSVP.W8.Poly180

/-! ## Section 1: Normalized Block Potential `blockPotR` & Mode B Dual Step Transfer -/

/-- Normalized block log-potential `g(D, pos, s, r) = log(D(pos + r) / D(pos)) - (r / s) * log(D(pos + s) / D(pos))`. -/
noncomputable def blockPotR (D : Nat → ℝ) (pos s r : Nat) : ℝ :=
  if r ≤ s then
    Real.log (D (pos + r) / D pos) - ((r : ℝ) / (s : ℝ)) * Real.log (D (pos + s) / D pos)
  else 0

theorem blockPotR_zero {D : Nat → ℝ} {pos s : Nat} (hD0 : 0 < D pos) :
    blockPotR D pos s 0 = 0 := by
  unfold blockPotR
  rw [if_pos (Nat.zero_le s)]
  simp only [Nat.add_zero, div_self hD0.ne', Real.log_one, Nat.cast_zero, zero_div, zero_mul, sub_zero]

theorem blockPotR_s {D : Nat → ℝ} {pos s : Nat} (hs : 1 ≤ s) :
    blockPotR D pos s s = 0 := by
  unfold blockPotR
  rw [if_pos le_rfl]
  have hsne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_self hsne, one_mul, sub_self]

theorem blockPotR_mono_D {D1 D2 : Nat → ℝ} {pos s r : Nat} (hr : r ≤ s)
    (hD1 : 0 < D1 (pos + r)) (hD2 : 0 < D2 (pos + r))
    (h0_pos : 0 < D1 pos)
    (h0_eq : D2 pos = D1 pos) (hs_eq : D2 (pos + s) = D1 (pos + s))
    (hle : D2 (pos + r) ≤ D1 (pos + r)) :
    blockPotR D2 pos s r ≤ blockPotR D1 pos s r := by
  unfold blockPotR
  rw [if_pos hr, if_pos hr, h0_eq, hs_eq]
  have hlog : Real.log (D2 (pos + r) / D1 pos) ≤ Real.log (D1 (pos + r) / D1 pos) :=
    Real.log_le_log (div_pos hD2 h0_pos) (div_le_div_of_nonneg_right hle h0_pos.le)
  linarith

/-- Squared-norm log conversion of Mode B's unsquared `2^δ * ((1 + η) / (1 - η))` factor:
    `Real.log ((2^δ * ((1 + η) / (1 - η)))^2 * exp(epsP / D24)) = 2*δ*ln 2 + 2*ln((1+η)/(1-η)) + epsP/D24`. -/
theorem modeB_sq_distortion_log_le {η δ : ℝ} {epsP epsD : Nat}
    (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hbd : 2 * δ * Real.log 2 + 2 * Real.log ((1 + η) / (1 - η)) + (epsP : ℝ) / (D24 : ℝ) ≤
      (epsD : ℝ) / (D24 : ℝ)) :
    Real.log (((2 : ℝ) ^ δ * ((1 + η) / (1 - η))) ^ 2 * Real.exp ((epsP : ℝ) / (D24 : ℝ))) ≤
      (epsD : ℝ) / (D24 : ℝ) := by
  have h2d : 0 < (2 : ℝ) ^ δ := Real.rpow_pos_of_pos (by norm_num) δ
  have hfrac : 0 < (1 + η) / (1 - η) := div_pos (by linarith) (by linarith)
  have hprod : 0 < (2 : ℝ) ^ δ * ((1 + η) / (1 - η)) := mul_pos h2d hfrac
  rw [Real.log_mul (pow_pos hprod 2).ne' (Real.exp_pos _).ne',
      Real.log_pow, Real.log_mul h2d.ne' hfrac.ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_exp]
  push_cast
  linarith

/-- **Mode B Dual Step → `blockPotR` Backward Gauss–Seidel Recurrence:**
Given pre-step Gram determinants `D_pre` and post-(dual-insertion + optional LLL) Gram determinants `D_post`
on `[pos, pos + s)` with `0 ≤ a < c ≤ s`, `L = c - a ≥ 2`, `L ≤ 180`:
- endpoints `D(pos), D(pos + s), D(pos + c)` are preserved (`D_post = D_pre` at `pos`, `pos + s`, `pos + c`),
- `D_post (pos + c - 1) / D_post (pos + c) ≤ exp(epsD / D24) * γ_CE(L) * (D_pre (pos + a) / D_post (pos + c))^(1/L)`,
proves the exact backward Gauss–Seidel step with `-A / s` cancellation:
  `blockPotR D_post pos s (c - 1) ≤ (1 / L) * blockPotR D_pre pos s a + ((L - 1) / L) * blockPotR D_post pos s c + (lnGbCENat180 L + epsD) / D24`. -/
theorem modeB_dual_step_to_blockPot {D_pre D_post : Nat → ℝ} {pos s a c epsD : Nat}
    (hs : 1 ≤ s) (hac : a + 2 ≤ c) (hcs : c ≤ s) (hL180 : c - a ≤ 180)
    (hD_pre : ∀ r ≤ s, 0 < D_pre (pos + r))
    (hD_post : ∀ r ≤ s, 0 < D_post (pos + r))
    (h0_eq : D_post pos = D_pre pos)
    (hs_eq : D_post (pos + s) = D_pre (pos + s))
    (hdual : D_post (pos + (c - 1)) / D_post (pos + c) ≤
      Real.exp ((epsD : ℝ) / (D24 : ℝ)) * ((gammaBarRatCE180 (c - a) : Rat) : ℝ) *
        (D_pre (pos + a) / D_post (pos + c)) ^ ((1 : ℝ) / ((c - a : Nat) : ℝ))) :
    let L := c - a
    blockPotR D_post pos s (c - 1) ≤
      (1 : ℝ) / (L : ℝ) * blockPotR D_pre pos s a +
      ((L - 1 : Nat) : ℝ) / (L : ℝ) * blockPotR D_post pos s c +
      ((lnGbCENat180 L + epsD : Nat) : ℝ) / (D24 : ℝ) := by
  intro L
  have hL2 : 2 ≤ L := by dsimp only [L]; omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD0_pos : 0 < D_pre pos := by simpa using hD_pre 0 (Nat.zero_le s)
  have hDa_pos : 0 < D_pre (pos + a) := hD_pre a (by omega)
  have hDc_pos : 0 < D_post (pos + c) := hD_post c hcs
  have hDcm1_pos : 0 < D_post (pos + (c - 1)) := hD_post (c - 1) (by omega)
  have hgb_pos : 0 < ((gammaBarRatCE180 L : Rat) : ℝ) :=
    gammaBarRatCE180_pos_real (by omega) hL180
  have hlog_dual :
      Real.log (D_post (pos + (c - 1)) / D_post (pos + c)) ≤
        ((lnGbCENat180 L + epsD : Nat) : ℝ) / (D24 : ℝ) +
        (1 : ℝ) / (L : ℝ) * Real.log (D_pre (pos + a) / D_post (pos + c)) := by
    have hlog1 := Real.log_le_log (div_pos hDcm1_pos hDc_pos) hdual
    rw [Real.log_mul (mul_pos (Real.exp_pos _) hgb_pos).ne'
          (Real.rpow_pos_of_pos (div_pos hDa_pos hDc_pos) _).ne',
        Real.log_mul (Real.exp_pos _).ne' hgb_pos.ne',
        Real.log_exp, Real.log_rpow (div_pos hDa_pos hDc_pos)] at hlog1
    have hce : Real.log ((gammaBarRatCE180 L : Rat) : ℝ) ≤ (lnGbCENat180 L : ℝ) / (D24 : ℝ) := by
      unfold D24; exact lnGbCENat180_spec hL2 hL180
    push_cast; rw [add_div]
    linarith
  have hlog_div : ∀ (x y : ℝ), 0 < x → 0 < y →
      Real.log (x / y) = Real.log (x / D_pre pos) - Real.log (y / D_pre pos) := fun x y hx hy => by
    rw [← Real.log_div (div_pos hx hD0_pos).ne' (div_pos hy hD0_pos).ne']
    congr 1; rw [div_div_div_cancel_right₀ hD0_pos.ne']
  rw [hlog_div _ _ hDcm1_pos hDc_pos, hlog_div _ _ hDa_pos hDc_pos] at hlog_dual
  unfold blockPotR
  rw [if_pos (by omega : c - 1 ≤ s), if_pos (by omega : a ≤ s), if_pos hcs, h0_eq, hs_eq]
  set A : ℝ := Real.log (D_pre (pos + s) / D_pre pos)
  have hLm1 : ((L - 1 : Nat) : ℝ) / (L : ℝ) = 1 - (1 : ℝ) / (L : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [hL_pos.ne']
  have hcm1 : ((c - 1 : Nat) : ℝ) = (c : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hL_eq : (L : ℝ) = (c : ℝ) - (a : ℝ) := by
    dsimp only [L]; rw [Nat.cast_sub (by omega)]
  have hlin : (1 : ℝ) / (L : ℝ) * ((a : ℝ) / (s : ℝ)) +
      ((L - 1 : Nat) : ℝ) / (L : ℝ) * ((c : ℝ) / (s : ℝ)) = ((c - 1 : Nat) : ℝ) / (s : ℝ) := by
    rw [hLm1, hcm1]
    field_simp [hL_pos.ne', hs_pos.ne']
    rw [hL_eq]; ring
  have hA : (1 : ℝ) / (L : ℝ) * (((a : ℝ) / (s : ℝ)) * A) +
      ((L - 1 : Nat) : ℝ) / (L : ℝ) * (((c : ℝ) / (s : ℝ)) * A) = (((c - 1 : Nat) : ℝ) / (s : ℝ)) * A := by
    calc _ = ((1 : ℝ) / (L : ℝ) * ((a : ℝ) / (s : ℝ)) +
          ((L - 1 : Nat) : ℝ) / (L : ℝ) * ((c : ℝ) / (s : ℝ))) * A := by ring
      _ = _ := by rw [hlin]
  rw [hLm1] at hA ⊢
  linarith

/-! ## Section 2: Parameterized Pure-`Nat` Primal Tour, Backward Dual Tour, & `SDBKZ` Stage A -/

/-- Parameterized `O(s)` forward primal Gauss–Seidel tour (`epsP` Q24 slack). -/
def gsPrimalTourEpsAux (s b_prev epsP : Nat) : Nat → Nat → Nat → List Nat → List Nat → List Nat
  | 0, _, _, _, acc => (0 :: acc).reverse
  | rem + 1, i, prev, tail, acc =>
    let L := fastMin b_prev (s - i)
    let sTail := match Nat.blt (i + b_prev) s with | true => tail.headD 0 | false => 0
    let val : Nat := ((L - 1) * prev + sTail + L - 1) / L + lnGbHiLit180 L + epsP
    let tail' := match Nat.blt (i + b_prev) s with | true => tail.drop 1 | false => tail
    gsPrimalTourEpsAux s b_prev epsP rem (i + 1) val tail' (val :: acc)

def gsPrimalTourEps (s b_prev epsP : Nat) (S : List Nat) : List Nat :=
  gsPrimalTourEpsAux s b_prev epsP (s - 1) 0 0 (S.drop b_prev) [0]

/-- Parameterized `O(s)` backward dual Gauss–Seidel tour (`c = s, s-1, ..., 2`, `epsD` Q24 slack).
    Builds `out = [0, out[1], ..., out[s-1], 0]` by prepending from right (`c = s`) to left (`c = 2`). -/
def gsDualTourEpsAux (s b_prev epsD : Nat) (S : List Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => 0 :: acc
  | rem + 1, prevD, acc =>
    let c := rem + 2
    let L := fastMin b_prev c
    let a := c - L
    let sHead := S.getD a 0
    let val : Nat := (sHead + (L - 1) * prevD + L - 1) / L + lnGbHiLit180 L + epsD
    gsDualTourEpsAux s b_prev epsD S rem val (val :: acc)

def gsDualTourEps (s b_prev epsD : Nat) (S : List Nat) : List Nat :=
  gsDualTourEpsAux s b_prev epsD S (s - 1) 0 [0]

/-- Final `m` forward primal prefix calls (`i = 0, ..., m - 1`) updating `S[1..m]` from `S[i + b_prev]`. -/
def gsPrimalPrefixEpsAux (s b_prev epsP : Nat) (S : List Nat) : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, acc => acc.reverse ++ S.drop acc.length
  | rem + 1, i, prev, acc =>
    let L := fastMin b_prev (s - i)
    let sTail := if i + b_prev < s then S.getD (i + b_prev) 0 else 0
    let val : Nat := ((L - 1) * prev + sTail + L - 1) / L + lnGbHiLit180 L + epsP
    gsPrimalPrefixEpsAux s b_prev epsP S rem (i + 1) val (val :: acc)

def gsPrimalPrefixEps (s b_prev m epsP : Nat) (S : List Nat) : List Nat :=
  gsPrimalPrefixEpsAux s b_prev epsP S m 0 0 [0]

/-- `T_inner` Self-Dual tours (forward primal + backward dual) starting from `S`. -/
def sdbkzToursAux (s b_prev epsP epsD : Nat) : Nat → List Nat → List Nat
  | 0, S => S
  | t + 1, S => sdbkzToursAux s b_prev epsP epsD t (gsDualTourEps s b_prev epsD (gsPrimalTourEps s b_prev epsP S))

/-- **Master `SDBKZ` Stage A Split-Chord Profile `U_SD`:**
    Starts from `gsInitList180 s`, runs `T_inner` (primal + dual) tours, then `m = s - b_prev` final primal calls! -/
def sdbkzIterUQ24_180 (s b_prev T_inner epsP epsD : Nat) : List Nat :=
  gsPrimalPrefixEps s b_prev (s - b_prev) epsP
    (sdbkzToursAux s b_prev epsP epsD T_inner (gsInitList180 s))

/-! ### Exact Length & Entry Specifications -/

private theorem gsPrimalTourEpsAux_length (s b_prev epsP : Nat) :
    ∀ rem i prev tail acc, (gsPrimalTourEpsAux s b_prev epsP rem i prev tail acc).length = rem + acc.length + 1
  | 0, _, _, _, acc => by simp [gsPrimalTourEpsAux]
  | r + 1, i, prev, tail, acc => by
    unfold gsPrimalTourEpsAux; dsimp only
    rw [gsPrimalTourEpsAux_length s b_prev epsP r]; simp; omega

private theorem gsPrimalTourEpsAux_spec (s b_prev epsP : Nat) :
    ∀ (rem i prev : Nat) (tail acc : List Nat),
      i + rem + 1 = s →
      acc.length = i + 1 →
      acc.headD 0 = prev →
      let out := gsPrimalTourEpsAux s b_prev epsP rem i prev tail acc
      out.length = s + 1 ∧
      out.getD s 0 = 0 ∧
      (∀ r ≤ i, out.getD r 0 = acc.reverse.getD r 0) ∧
      (∀ k < rem,
        let j := i + k
        let L := min b_prev (s - j)
        let sTail := if j + b_prev < s then tail.getD k 0 else 0
        out.getD (j + 1) 0 = ((L - 1) * out.getD j 0 + sTail + L - 1) / L + lnGbCENat180 L + epsP)
  | 0, i, prev, tail, acc, hsum, hlen, _ => by
    unfold gsPrimalTourEpsAux; dsimp only
    have hi_eq : i + 1 = s := by omega
    have hrev_len : acc.reverse.length = s := by simp [hlen, hi_eq]
    refine ⟨by simp [hlen, hi_eq], ?_, ?_, fun k hk => by omega⟩
    · simp only [List.reverse_cons, List.getD, List.getElem?_append_right (by rw [hrev_len])]; simp [hrev_len]
    · intro r hr; simp only [List.reverse_cons, List.getD]; rw [List.getElem?_append_left (by rw [hrev_len]; omega)]
  | r + 1, i, prev, tail, acc, hsum, hlen, hhead => by
    unfold gsPrimalTourEpsAux; dsimp only
    let L0 := fastMin b_prev (s - i)
    let sTail0 := match Nat.blt (i + b_prev) s with | true => tail.headD 0 | false => 0
    let val0 := ((L0 - 1) * prev + sTail0 + L0 - 1) / L0 + lnGbHiLit180 L0 + epsP
    let tail' := match Nat.blt (i + b_prev) s with | true => tail.drop 1 | false => tail
    have hih := gsPrimalTourEpsAux_spec s b_prev epsP r (i + 1) val0 tail' (val0 :: acc)
      (by omega) (by simp [hlen]) rfl
    obtain ⟨hout_len, hout_s, hout_pre, hout_rec⟩ := hih
    have hacc_rev : (val0 :: acc).reverse = acc.reverse ++ [val0] := by simp
    have hrev_len : acc.reverse.length = i + 1 := by simp [hlen]
    have hprev_eq : acc.reverse.getD i 0 = prev := by
      cases acc with
      | nil => simp at hlen
      | cons hd tl =>
        simp only [List.headD] at hhead; subst hhead
        simp only [List.reverse_cons, List.length_cons] at hlen ⊢
        have htl : tl.reverse.length = i := by simp; omega
        simp only [List.getD, List.getElem?_append_right (by rw [htl])]; simp [htl]
    refine ⟨hout_len, hout_s, ?_, ?_⟩
    · intro idx hidx
      rw [hout_pre idx (by omega), hacc_rev]
      simp only [List.getD]; rw [List.getElem?_append_left (by rw [hrev_len]; omega)]
    · intro k hk
      cases k with
      | zero =>
        simp only [Nat.add_zero]
        have h1 := hout_pre (i + 1) (le_refl _)
        have h2 := hout_pre i (by omega)
        rw [hacc_rev] at h1 h2
        have hget1 : (acc.reverse ++ [val0]).getD (i + 1) 0 = val0 := by
          simp only [List.getD, List.getElem?_append_right (by rw [hrev_len])]; simp [hrev_len]
        have hget2 : (acc.reverse ++ [val0]).getD i 0 = prev := by
          rw [← hprev_eq]; simp only [List.getD]; rw [List.getElem?_append_left (by rw [hrev_len]; omega)]
        rw [h1, hget1, h2, hget2]
        dsimp only [val0, sTail0, L0]
        rw [fastMin_eq, lnGbHiLit180_eq_all]
        by_cases hlt : i + b_prev < s
        · have hb : Nat.blt (i + b_prev) s = true := Nat.ble_eq_true_of_le hlt
          simp only [hb, hlt, ↓reduceIte]
          have hhd : tail.headD 0 = tail.getD 0 0 := by cases tail <;> rfl
          rw [hhd]
        · have hb : Nat.blt (i + b_prev) s = false := by
            cases h : Nat.blt (i + b_prev) s
            · rfl
            · exact absurd (Nat.le_of_ble_eq_true h) hlt
          simp only [hb, hlt, ↓reduceIte]
      | succ k' =>
        have hrec := hout_rec k' (by omega)
        have hidx : i + 1 + k' = i + (k' + 1) := by omega
        rw [hidx] at hrec
        by_cases hlt : i + (k' + 1) + b_prev < s
        · have hlt0 : i + b_prev < s := by omega
          have hb0 : Nat.blt (i + b_prev) s = true := Nat.ble_eq_true_of_le hlt0
          have hdrop : tail'.getD k' 0 = tail.getD (k' + 1) 0 := by
            dsimp only [tail']; simp only [hb0]
            simp only [List.getD, List.getElem?_drop, Nat.add_comm 1 k']
          simp only [hlt, ↓reduceIte, hdrop] at hrec ⊢
          exact hrec
        · simp only [hlt, ↓reduceIte] at hrec ⊢
          exact hrec

private theorem gsDualTourEpsAux_spec (s b_prev epsD : Nat) (S : List Nat) :
    ∀ (rem prevD : Nat) (acc : List Nat),
      rem + acc.length = s →
      1 ≤ acc.length →
      acc.headD 0 = prevD →
      let out := gsDualTourEpsAux s b_prev epsD S rem prevD acc
      out.length = s + 1 ∧
      out.getD 0 0 = 0 ∧
      (∀ r, rem + 1 ≤ r → r ≤ s → out.getD r 0 = acc.getD (r - (rem + 1)) 0) ∧
      (∀ c, 2 ≤ c → c ≤ rem + 1 →
        let L := min b_prev c
        out.getD (c - 1) 0 = (S.getD (c - L) 0 + (L - 1) * out.getD c 0 + L - 1) / L + lnGbCENat180 L + epsD)
  | 0, prevD, acc, hlen, _, _ => by
    unfold gsDualTourEpsAux; dsimp only
    refine ⟨by simp only [List.length_cons]; omega, rfl, ?_, fun c hc1 hc2 => by omega⟩
    intro r hr1 _
    cases r with
    | zero => omega
    | succ r' => simp [List.getD]
  | r + 1, prevD, acc, hlen, hacc1, hhead => by
    unfold gsDualTourEpsAux; dsimp only
    let c0 := r + 2
    let L0 := fastMin b_prev c0
    let val0 := (S.getD (c0 - L0) 0 + (L0 - 1) * prevD + L0 - 1) / L0 + lnGbHiLit180 L0 + epsD
    have hih := gsDualTourEpsAux_spec s b_prev epsD S r val0 (val0 :: acc)
      (by simp; omega) (by simp) rfl
    obtain ⟨hout_len, hout_0, hout_suf, hout_rec⟩ := hih
    refine ⟨hout_len, hout_0, ?_, ?_⟩
    · intro idx h1 h2
      have hs := hout_suf idx (by omega) h2
      rw [hs]
      have hsub : idx - (r + 1) = (idx - (r + 2)) + 1 := by omega
      rw [hsub]; simp [List.getD]
    · intro c hc1 hc2
      by_cases hceq : c = r + 2
      · subst hceq
        have h1 := hout_suf (r + 1) (le_refl _) (by omega)
        have h2 := hout_suf (r + 2) (by omega) (by omega)
        simp only [Nat.sub_self, show r + 2 - (r + 1) = 1 by omega] at h1 h2
        have hget0 : (val0 :: acc).getD 0 0 = val0 := rfl
        have hget1 : (val0 :: acc).getD 1 0 = prevD := by
          cases acc with
          | nil => simp at hacc1
          | cons hd tl => simp only [List.headD] at hhead; subst hhead; rfl
        rw [show r + 2 - 1 = r + 1 by omega, h1, hget0, h2, hget1]
        dsimp only [val0, L0, c0]
        rw [fastMin_eq, lnGbHiLit180_eq_all]
      · exact hout_rec c hc1 (by omega)

theorem gsDualTourEps_spec {s b_prev epsD : Nat} (hs : 1 ≤ s) (S : List Nat) :
    let out := gsDualTourEps s b_prev epsD S
    out.length = s + 1 ∧
    out.getD 0 0 = 0 ∧
    out.getD s 0 = 0 ∧
    (∀ c, 2 ≤ c → c ≤ s →
      let L := min b_prev c
      out.getD (c - 1) 0 = (S.getD (c - L) 0 + (L - 1) * out.getD c 0 + L - 1) / L + lnGbCENat180 L + epsD) := by
  have h := gsDualTourEpsAux_spec s b_prev epsD S (s - 1) 0 [0] (by simp; omega) (by decide) rfl
  obtain ⟨hlen, h0, hsuf, hrec⟩ := h
  refine ⟨hlen, h0, ?_, fun c hc1 hc2 => hrec c hc1 (by omega)⟩
  have h1 := hsuf s (by omega) le_rfl
  rw [show s - (s - 1 + 1) = 0 by omega] at h1
  exact h1

private theorem gsPrimalPrefixEpsAux_spec (s b_prev epsP : Nat) (S : List Nat) :
    ∀ (rem i prev : Nat) (acc : List Nat),
      i + rem ≤ s →
      acc.length = i + 1 →
      acc.headD 0 = prev →
      let out := gsPrimalPrefixEpsAux s b_prev epsP S rem i prev acc
      (∀ r ≤ i, out.getD r 0 = acc.reverse.getD r 0) ∧
      (∀ r, i + rem < r → out.getD r 0 = S.getD r 0) ∧
      (∀ k < rem,
        let j := i + k
        let L := min b_prev (s - j)
        let sTail := if j + b_prev < s then S.getD (j + b_prev) 0 else 0
        out.getD (j + 1) 0 = ((L - 1) * out.getD j 0 + sTail + L - 1) / L + lnGbCENat180 L + epsP)
  | 0, i, prev, acc, _, hlen, _ => by
    unfold gsPrimalPrefixEpsAux; dsimp only
    have hrev_len : acc.reverse.length = i + 1 := by simp [hlen]
    refine ⟨?_, ?_, fun k hk => by omega⟩
    · intro r hr
      simp only [List.getD]
      rw [List.getElem?_append_left (by rw [hrev_len]; omega)]
    · intro r hr
      simp only [List.getD]
      rw [List.getElem?_append_right (by rw [hrev_len]; omega), List.getElem?_drop, hrev_len, hlen,
        show i + 1 + (r - (i + 1)) = r by omega]
  | r + 1, i, prev, acc, hsum, hlen, hhead => by
    unfold gsPrimalPrefixEpsAux; dsimp only
    let L0 := fastMin b_prev (s - i)
    let sTail0 := if i + b_prev < s then S.getD (i + b_prev) 0 else 0
    let val0 := ((L0 - 1) * prev + sTail0 + L0 - 1) / L0 + lnGbHiLit180 L0 + epsP
    have hih := gsPrimalPrefixEpsAux_spec s b_prev epsP S r (i + 1) val0 (val0 :: acc)
      (by omega) (by simp [hlen]) rfl
    obtain ⟨hout_pre, hout_post, hout_rec⟩ := hih
    have hacc_rev : (val0 :: acc).reverse = acc.reverse ++ [val0] := by simp
    have hrev_len : acc.reverse.length = i + 1 := by simp [hlen]
    have hprev_eq : acc.reverse.getD i 0 = prev := by
      cases acc with
      | nil => simp at hlen
      | cons hd tl =>
        simp only [List.headD] at hhead; subst hhead
        simp only [List.reverse_cons, List.length_cons] at hlen ⊢
        have htl : tl.reverse.length = i := by simp; omega
        simp only [List.getD, List.getElem?_append_right (by rw [htl])]; simp [htl]
    refine ⟨?_, ?_, ?_⟩
    · intro idx hidx
      rw [hout_pre idx (by omega), hacc_rev]
      simp only [List.getD]; rw [List.getElem?_append_left (by rw [hrev_len]; omega)]
    · intro idx hidx
      exact hout_post idx (by omega)
    · intro k hk
      cases k with
      | zero =>
        simp only [Nat.add_zero]
        have h1 := hout_pre (i + 1) (le_refl _)
        have h2 := hout_pre i (by omega)
        rw [hacc_rev] at h1 h2
        have hget1 : (acc.reverse ++ [val0]).getD (i + 1) 0 = val0 := by
          simp only [List.getD, List.getElem?_append_right (by rw [hrev_len])]; simp [hrev_len]
        have hget2 : (acc.reverse ++ [val0]).getD i 0 = prev := by
          rw [← hprev_eq]; simp only [List.getD]; rw [List.getElem?_append_left (by rw [hrev_len]; omega)]
        rw [h1, hget1, h2, hget2]
        dsimp only [val0, sTail0, L0]
        rw [fastMin_eq, lnGbHiLit180_eq_all]
      | succ k' =>
        have hrec := hout_rec k' (by omega)
        have hidx : i + 1 + k' = i + (k' + 1) := by omega
        rwa [hidx] at hrec

theorem gsPrimalPrefixEps_spec {s b_prev m epsP : Nat} (hm : m ≤ s) (S : List Nat) :
    let out := gsPrimalPrefixEps s b_prev m epsP S
    out.getD 0 0 = 0 ∧
    (∀ r, m < r → out.getD r 0 = S.getD r 0) ∧
    (∀ i < m,
      let L := min b_prev (s - i)
      let sTail := if i + b_prev < s then S.getD (i + b_prev) 0 else 0
      out.getD (i + 1) 0 = ((L - 1) * out.getD i 0 + sTail + L - 1) / L + lnGbCENat180 L + epsP) := by
  have h := gsPrimalPrefixEpsAux_spec s b_prev epsP S m 0 0 [0] (by omega) rfl rfl
  refine ⟨by simpa [gsPrimalPrefixEps] using h.1 0 (le_refl 0),
    fun r hr => h.2.1 r (by omega),
    fun i hi => by simpa [gsPrimalPrefixEps] using h.2.2 i hi⟩

/-! ### Soundness Theorems (`gsPrimalTourEps_sound`, `gsDualTourEps_sound`, `gsPrimalPrefixEps_sound`, `sdbkz_stageA_split_chord_sound`) -/

private theorem ceil_div_comb_le {L a b : Nat} {x y : ℝ} (hL : 0 < L)
    (hx : x ≤ (a : ℝ) / (D24 : ℝ)) (hy : y ≤ (b : ℝ) / (D24 : ℝ)) :
    ((L - 1 : Nat) : ℝ) / (L : ℝ) * x + (1 : ℝ) / (L : ℝ) * y ≤
      ((((L - 1) * a + b + L - 1) / L : Nat) : ℝ) / (D24 : ℝ) := by
  have hd_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
  have hL_R : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hceil : (((L - 1 : Nat) : ℝ) * (a : ℝ) + (b : ℝ)) / (L : ℝ) ≤
      ((((L - 1) * a + b + L - 1) / L : Nat) : ℝ) := by
    rw [div_le_iff₀ hL_R]
    have hnat : (L - 1) * a + b ≤ (((L - 1) * a + b + L - 1) / L) * L := by
      have hdm := Nat.div_add_mod ((L - 1) * a + b + L - 1) L
      have hmod := Nat.mod_lt ((L - 1) * a + b + L - 1) hL
      rw [Nat.mul_comm] at hdm; omega
    exact_mod_cast hnat
  have hm1 := mul_le_mul_of_nonneg_left hx (div_nonneg (Nat.cast_nonneg (L - 1)) hL_R.le)
  have hm2 := mul_le_mul_of_nonneg_left hy (div_nonneg (zero_le_one (α := ℝ)) hL_R.le)
  have hrew : ((L - 1 : Nat) : ℝ) / (L : ℝ) * ((a : ℝ) / (D24 : ℝ)) +
      (1 : ℝ) / (L : ℝ) * ((b : ℝ) / (D24 : ℝ)) =
      ((((L - 1 : Nat) : ℝ) * (a : ℝ) + (b : ℝ)) / (L : ℝ)) / (D24 : ℝ) := by ring
  have hdiv := div_le_div_of_nonneg_right hceil hd_pos.le
  linarith

/-- Soundness of one forward primal Gauss–Seidel tour with arbitrary Q24 slack `epsP`. -/
theorem gsPrimalTourEps_sound {s b_prev epsP : Nat} (hs : 2 ≤ s) (hb2 : 2 ≤ b_prev)
    {S : List Nat} {g g' : Nat → ℝ}
    (hg_le : ∀ r ≤ s, g r ≤ (S.getD r 0 : ℝ) / (D24 : ℝ))
    (hg'_0 : g' 0 = 0) (hg'_s : g' s = 0) (hgs : g s = 0)
    (hstep : ∀ i < s - 1,
      let L := min b_prev (s - i)
      g' (i + 1) ≤ ((L - 1 : Nat) : ℝ) / (L : ℝ) * g' i + (1 : ℝ) / (L : ℝ) * g (i + L) +
        ((lnGbCENat180 L + epsP : Nat) : ℝ) / (D24 : ℝ)) :
    ∀ r ≤ s, g' r ≤ ((gsPrimalTourEps s b_prev epsP S).getD r 0 : ℝ) / (D24 : ℝ) := by
  have hspec := gsPrimalTourEpsAux_spec s b_prev epsP (s - 1) 0 0 (S.drop b_prev) [0] (by omega) rfl rfl
  obtain ⟨_, hout_s, hout_0, hout_rec⟩ := hspec
  change ∀ r ≤ s, g' r ≤ ((gsPrimalTourEpsAux s b_prev epsP (s - 1) 0 0 (S.drop b_prev) [0]).getD r 0 : ℝ) / (D24 : ℝ)
  set out := gsPrimalTourEpsAux s b_prev epsP (s - 1) 0 0 (S.drop b_prev) [0]
  intro r hr
  induction r with
  | zero => rw [hg'_0, hout_0 0 (le_refl 0)]; simp
  | succ i ih =>
    by_cases his : i + 1 = s
    · subst his; rw [hg'_s, hout_s]; simp
    · have hi_lt : i < s - 1 := by omega
      have hrec := hout_rec i hi_lt
      simp only [Nat.zero_add] at hrec
      have hst := hstep i hi_lt
      set L := min b_prev (s - i)
      have hL_pos : 0 < L := by dsimp only [L]; omega
      have hgtail : g (i + L) ≤ ((if i + b_prev < s then (S.drop b_prev).getD i 0 else 0 : Nat) : ℝ) / (D24 : ℝ) := by
        by_cases hlt : i + b_prev < s
        · simp only [hlt, ↓reduceIte]
          have hLeq : L = b_prev := by dsimp only [L]; omega
          have hget : (S.drop b_prev).getD i 0 = S.getD (i + b_prev) 0 := by
            simp [List.getD, List.getElem?_drop, Nat.add_comm]
          rw [hLeq, hget]; exact hg_le (i + b_prev) (by omega)
        · simp only [hlt, ↓reduceIte, Nat.cast_zero, zero_div]
          have hLeq : i + L = s := by dsimp only [L]; omega
          rw [hLeq, hgs]
      have hcomb := ceil_div_comb_le hL_pos (ih (by omega)) hgtail
      dsimp only at hst
      rw [hrec]; push_cast at hst ⊢
      rw [add_div] at hst
      rw [add_div, add_div]
      linarith

/-- Soundness of one backward dual Gauss–Seidel tour (`c = s, ..., 2`) with Q24 slack `epsD`. -/
theorem gsDualTourEps_sound {s b_prev epsD : Nat} (hs : 2 ≤ s) (hb2 : 2 ≤ b_prev)
    {S : List Nat} {g g' : Nat → ℝ}
    (hg_le : ∀ r ≤ s, g r ≤ (S.getD r 0 : ℝ) / (D24 : ℝ))
    (hg'_0 : g' 0 = 0) (hg'_s : g' s = 0)
    (hstep : ∀ c, 2 ≤ c → c ≤ s →
      let L := min b_prev c
      g' (c - 1) ≤ (1 : ℝ) / (L : ℝ) * g (c - L) + ((L - 1 : Nat) : ℝ) / (L : ℝ) * g' c +
        ((lnGbCENat180 L + epsD : Nat) : ℝ) / (D24 : ℝ)) :
    ∀ r ≤ s, g' r ≤ ((gsDualTourEps s b_prev epsD S).getD r 0 : ℝ) / (D24 : ℝ) := by
  obtain ⟨_, hout_0, hout_s, hout_rec⟩ := gsDualTourEps_spec (b_prev := b_prev) (epsD := epsD) (by omega : 1 ≤ s) S
  set out := gsDualTourEps s b_prev epsD S
  -- Downward induction on `d = s - r` (`d = 0 .. s`)!
  have hd : ∀ d ≤ s, g' (s - d) ≤ (out.getD (s - d) 0 : ℝ) / (D24 : ℝ) := by
    intro d
    induction d with
    | zero => intro _; rw [Nat.sub_zero, hg'_s, hout_s]; simp
    | succ d' ih =>
      intro hd1
      by_cases h0 : s - (d' + 1) = 0
      · rw [h0, hg'_0, hout_0]; simp
      · set c := s - d'
        have hc2 : 2 ≤ c := by dsimp only [c]; omega
        have hcs : c ≤ s := by dsimp only [c]; omega
        have hcm1 : s - (d' + 1) = c - 1 := by dsimp only [c]; omega
        rw [hcm1]
        have hrec := hout_rec c hc2 hcs
        have hst := hstep c hc2 hcs
        set L := min b_prev c
        have hL_pos : 0 < L := by dsimp only [L]; omega
        have hgc : g' c ≤ (out.getD c 0 : ℝ) / (D24 : ℝ) := ih (by omega)
        have hga : g (c - L) ≤ (S.getD (c - L) 0 : ℝ) / (D24 : ℝ) := hg_le (c - L) (by omega)
        have hcomb := ceil_div_comb_le hL_pos hgc hga
        have hcomm : (S.getD (c - L) 0 + (L - 1) * out.getD c 0 + L - 1) =
            ((L - 1) * out.getD c 0 + S.getD (c - L) 0 + L - 1) := by omega
        dsimp only at hst
        rw [hrec, hcomm]; push_cast at hst ⊢
        rw [add_div] at hst
        rw [add_div, add_div]
        linarith
  intro r hr
  have h := hd (s - r) (by omega)
  rwa [Nat.sub_sub_self hr] at h

/-- Soundness of the final `m` forward primal prefix calls (`i = 0 .. m - 1`) ending Stage A. -/
theorem gsPrimalPrefixEps_sound {s b_prev m epsP : Nat} (hb2 : 2 ≤ b_prev) (hm : m ≤ s)
    {S : List Nat} {g g' : Nat → ℝ}
    (hg_le : ∀ r ≤ s, g r ≤ (S.getD r 0 : ℝ) / (D24 : ℝ))
    (hg'_0 : g' 0 = 0) (hgs : g s = 0)
    (hstep : ∀ i < m,
      let L := min b_prev (s - i)
      g' (i + 1) ≤ ((L - 1 : Nat) : ℝ) / (L : ℝ) * g' i + (1 : ℝ) / (L : ℝ) * g (i + L) +
        ((lnGbCENat180 L + epsP : Nat) : ℝ) / (D24 : ℝ)) :
    ∀ r ≤ m, g' r ≤ ((gsPrimalPrefixEps s b_prev m epsP S).getD r 0 : ℝ) / (D24 : ℝ) := by
  have hspec := gsPrimalPrefixEpsAux_spec s b_prev epsP S m 0 0 [0] (by omega) rfl rfl
  obtain ⟨hout_0, _, hout_rec⟩ := hspec
  change ∀ r ≤ m, g' r ≤ ((gsPrimalPrefixEpsAux s b_prev epsP S m 0 0 [0]).getD r 0 : ℝ) / (D24 : ℝ)
  set out := gsPrimalPrefixEpsAux s b_prev epsP S m 0 0 [0]
  intro r hr
  induction r with
  | zero => rw [hg'_0, hout_0 0 (le_refl 0)]; simp
  | succ i ih =>
    have hi_lt : i < m := by omega
    have hrec := hout_rec i hi_lt
    simp only [Nat.zero_add] at hrec
    have hst := hstep i hi_lt
    set L := min b_prev (s - i)
    have hL_pos : 0 < L := by dsimp only [L]; omega
    have hgtail : g (i + L) ≤ ((if i + b_prev < s then S.getD (i + b_prev) 0 else 0 : Nat) : ℝ) / (D24 : ℝ) := by
      by_cases hlt : i + b_prev < s
      · simp only [hlt, ↓reduceIte]
        have hLeq : L = b_prev := by dsimp only [L]; omega
        rw [hLeq]; exact hg_le (i + b_prev) (by omega)
      · simp only [hlt, ↓reduceIte, Nat.cast_zero, zero_div]
        have hLeq : i + L = s := by dsimp only [L]; omega
        rw [hLeq, hgs]
    have hcomb := ceil_div_comb_le hL_pos (ih (by omega)) hgtail
    dsimp only at hst
    rw [hrec]; push_cast at hst ⊢
    rw [add_div] at hst
    rw [add_div, add_div]
    linarith

/-- **Master `SDBKZ` Stage A Split-Chord Bound (`U_SD`):**
    Given:
    - `g_after_A` satisfying `g_after_A m ≤ (sdbkzIterUQ24_180 s b_prev T_inner epsP epsD).getD m 0 / D24`
      (established by chaining `T_inner` calls of `gsPrimalTourEps_sound` + `gsDualTourEps_sound`
      and one `gsPrimalPrefixEps_sound`),
    - Stage B preserving `D(pos), D(pos + s)` and never increasing `D(pos + m)`
      (true for `Dual-HKZ[0, m)`, `Primal-HKZ[m, s)`, and every seam Lovász swap at `(m - 1, m)`!),
    proves the exact `W14DpHkzHyp.hsplit_U` inequality in normalized `z` coordinates! -/
theorem sdbkz_stageA_split_chord_sound {s b_prev m T_inner epsP epsD : Nat}
    {D_A D_B : Nat → ℝ} {pos : Nat}
    (hs : 2 ≤ s) (_hm_eq : m = s - b_prev) (hm1 : 1 ≤ m) (hms : m < s)
    (hD_A_pos : 0 < D_A pos ∧ 0 < D_A (pos + m) ∧ 0 < D_A (pos + s))
    (hD_B_pos : ∀ r ≤ s, 0 < D_B (pos + r))
    (h0_eq : D_B pos = D_A pos) (hs_eq : D_B (pos + s) = D_A (pos + s))
    (hm_le : D_B (pos + m) ≤ D_A (pos + m))
    (hA_bound : blockPotR D_A pos s m ≤
      ((sdbkzIterUQ24_180 s b_prev T_inner epsP epsD).getD m 0 : ℝ) / (D24 : ℝ)) :
    let avg : ℝ := Real.log (D_B (pos + s) / D_B pos) / (s : ℝ)
    let z : Nat → ℝ := fun j => Real.log (D_B (pos + (j + 1)) / D_B (pos + j)) - avg
    ((s - m : Nat) : ℝ) * (∑ j ∈ Finset.Ico 0 m, z j) -
    (m : ℝ) * (∑ j ∈ Finset.Ico m s, z j) ≤
      ((s : Int) * ((sdbkzIterUQ24_180 s b_prev T_inner epsP epsD).getD m 0 : Int) : ℝ) / (D24 : ℝ) := by
  intro avg z
  have hBm_pos : 0 < D_B (pos + m) := hD_B_pos m (by omega)
  have hB0_pos : 0 < D_B pos := by simpa using hD_B_pos 0 (Nat.zero_le s)
  have hBs_pos : 0 < D_B (pos + s) := hD_B_pos s le_rfl
  have hpot_B : blockPotR D_B pos s m ≤
      ((sdbkzIterUQ24_180 s b_prev T_inner epsP epsD).getD m 0 : ℝ) / (D24 : ℝ) :=
    (blockPotR_mono_D (by omega) hD_A_pos.2.1 hBm_pos hD_A_pos.1 h0_eq hs_eq hm_le).trans hA_bound
  have hsum_tele : ∀ a b, a ≤ b → b ≤ s →
      ∑ j ∈ Finset.Ico a b, Real.log (D_B (pos + (j + 1)) / D_B (pos + j)) =
        Real.log (D_B (pos + b) / D_B (pos + a)) := by
    intro a b hab hbs
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; simp [div_self hB0_pos.ne']
    | succ b' ih =>
      by_cases hab' : a = b' + 1
      · subst hab'; simp [div_self (hD_B_pos (b' + 1) hbs).ne']
      · have hico : Finset.Ico a (b' + 1) = insert b' (Finset.Ico a b') := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hico, Finset.sum_insert (by simp), ih (by omega) (by omega),
            ← Real.log_mul (div_pos (hD_B_pos (b' + 1) hbs) (hD_B_pos b' (by omega))).ne'
              (div_pos (hD_B_pos b' (by omega)) (hD_B_pos a (by omega))).ne']
        congr 1; field_simp [(hD_B_pos b' (by omega)).ne', (hD_B_pos a (by omega)).ne']
  have hsum_z : ∀ a b, a ≤ b → b ≤ s →
      ∑ j ∈ Finset.Ico a b, z j = Real.log (D_B (pos + b) / D_B (pos + a)) - ((b - a : Nat) : ℝ) * avg :=
    fun a b hab hbs => by
      simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hsum_tele a b hab hbs]
  rw [hsum_z 0 m (Nat.zero_le m) (by omega), hsum_z m s (by omega) le_rfl, Nat.sub_zero, Nat.add_zero]
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_split : Real.log (D_B (pos + s) / D_B (pos + m)) =
      Real.log (D_B (pos + s) / D_B pos) - Real.log (D_B (pos + m) / D_B pos) := by
    rw [← Real.log_div (div_pos hBs_pos hB0_pos).ne' (div_pos hBm_pos hB0_pos).ne']
    congr 1; rw [div_div_div_cancel_right₀ hB0_pos.ne']
  have hsm_cast : ((s - m : Nat) : ℝ) = (s : ℝ) - (m : ℝ) := by rw [Nat.cast_sub (by omega)]
  unfold blockPotR at hpot_B
  rw [if_pos (by omega : m ≤ s)] at hpot_B
  have hlhs : ((s - m : Nat) : ℝ) * (Real.log (D_B (pos + m) / D_B pos) - (m : ℝ) * avg) -
      (m : ℝ) * (Real.log (D_B (pos + s) / D_B (pos + m)) - ((s - m : Nat) : ℝ) * avg) =
      (s : ℝ) * (Real.log (D_B (pos + m) / D_B pos) - ((m : ℝ) / (s : ℝ)) * Real.log (D_B (pos + s) / D_B pos)) := by
    rw [hlog_split, hsm_cast]; field_simp [hs_pos.ne']; ring
  rw [hlhs]
  have hmul := mul_le_mul_of_nonneg_left hpot_B hs_pos.le
  push_cast
  linarith [show (s : ℝ) * (((sdbkzIterUQ24_180 s b_prev T_inner epsP epsD).getD m 0 : ℝ) / (D24 : ℝ)) =
      (s : ℝ) * ((sdbkzIterUQ24_180 s b_prev T_inner epsP epsD).getD m 0 : ℝ) / (D24 : ℝ) by ring]

/-! ## Section 3: Exact Dimension Monotonicity `2 ≤ k ≤ n` (Primal & Backward Dual) -/

/-- Exact single primal-tour monotonicity in both `S` and dimension `2 ≤ k ≤ n`. -/
theorem gsPrimalTourEps_mono {k n β epsP : Nat} (hk : 2 ≤ k) (hkn : k ≤ n) (hβ2 : 2 ≤ β) (hβ180 : β ≤ 180)
    {Sk Sn : List Nat}
    (hle : ∀ r ≤ k, Sk.getD r 0 ≤ Sn.getD r 0) :
    let Tk := gsPrimalTourEps k β epsP Sk
    let Tn := gsPrimalTourEps n β epsP Sn
    Tk.length = k + 1 ∧ Tn.length = n + 1 ∧ ∀ r ≤ k, Tk.getD r 0 ≤ Tn.getD r 0 := by
  have hsk := gsPrimalTourEpsAux_spec k β epsP (k - 1) 0 0 (Sk.drop β) [0] (by omega) rfl rfl
  have hsn := gsPrimalTourEpsAux_spec n β epsP (n - 1) 0 0 (Sn.drop β) [0] (by omega) rfl rfl
  obtain ⟨hlk, hsk_end, hsk_0, hsk_rec⟩ := hsk
  obtain ⟨hln, _, hsn_0, hsn_rec⟩ := hsn
  change (gsPrimalTourEpsAux k β epsP (k - 1) 0 0 (Sk.drop β) [0]).length = k + 1 ∧
         (gsPrimalTourEpsAux n β epsP (n - 1) 0 0 (Sn.drop β) [0]).length = n + 1 ∧
         ∀ r ≤ k, (gsPrimalTourEpsAux k β epsP (k - 1) 0 0 (Sk.drop β) [0]).getD r 0 ≤
                  (gsPrimalTourEpsAux n β epsP (n - 1) 0 0 (Sn.drop β) [0]).getD r 0
  set Tk := gsPrimalTourEpsAux k β epsP (k - 1) 0 0 (Sk.drop β) [0]
  set Tn := gsPrimalTourEpsAux n β epsP (n - 1) 0 0 (Sn.drop β) [0]
  refine ⟨hlk, hln, ?_⟩
  intro r hr
  induction r with
  | zero => rw [hsk_0 0 (le_refl 0), hsn_0 0 (le_refl 0)]
  | succ i ih =>
    by_cases hik : i + 1 = k
    · subst hik; rw [hsk_end]; exact Nat.zero_le _
    · have hi_lt : i < k - 1 := by omega
      have htk := hsk_rec i hi_lt
      have htn := hsn_rec i (by omega)
      simp only [Nat.zero_add] at htk htn
      rw [htk, htn]
      set Lk := min β (k - i)
      set Ln := min β (n - i)
      have hce : lnGbCENat180 Lk ≤ lnGbCENat180 Ln := lnGbCENat180_mono (by omega) (by omega) (by omega)
      have hprev : Tk.getD i 0 ≤ Tn.getD i 0 := ih (by omega)
      have hdiv : ((Lk - 1) * Tk.getD i 0 + (if i + β < k then (Sk.drop β).getD i 0 else 0) + Lk - 1) / Lk ≤
                  ((Ln - 1) * Tn.getD i 0 + (if i + β < n then (Sn.drop β).getD i 0 else 0) + Ln - 1) / Ln := by
        by_cases hlt_k : i + β < k
        · have hlt_n : i + β < n := by omega
          have hLeq : Lk = Ln := by dsimp only [Lk, Ln]; omega
          rw [hLeq]
          simp only [hlt_k, hlt_n, ↓reduceIte]
          have htail : (Sk.drop β).getD i 0 ≤ (Sn.drop β).getD i 0 := by
            simp only [List.getD, List.getElem?_drop]; exact hle (β + i) (by omega)
          exact Nat.div_le_div_right (by have := Nat.mul_le_mul_left (Ln - 1) hprev; omega)
        · simp only [hlt_k, ↓reduceIte, Nat.add_zero]
          have hLk_pos : 0 < Lk := by dsimp only [Lk]; omega
          have hLn_pos : 0 < Ln := by dsimp only [Ln]; omega
          set A := Tk.getD i 0
          set B := Tn.getD i 0
          set q := ((Lk - 1) * A + Lk - 1) / Lk
          have hq_le : q * Lk ≤ (Lk - 1) * A + Lk - 1 := by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
          have hqA : q ≤ A := by
            have h1 : 1 ≤ (Lk - 1) * A + Lk := by omega
            have hlt : (Lk - 1) * A + Lk - 1 < (A + 1) * Lk := by zify [h1, hLk_pos]; nlinarith
            have hlt' : (Lk - 1) * A + Lk - 1 < Lk * (A + 1) := by rw [Nat.mul_comm Lk (A + 1)]; exact hlt
            have : q < A + 1 := Nat.div_lt_of_lt_mul hlt'
            omega
          have hqLn : q * Ln ≤ (Ln - 1) * B + Ln - 1 := by
            have hLkLn : Lk ≤ Ln := by dsimp only [Lk, Ln]; omega
            have hsplit : q * Ln = q * (Ln - Lk) + q * Lk := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hLkLn]
            have hm1 : q * (Ln - Lk) ≤ A * (Ln - Lk) := Nat.mul_le_mul_right _ hqA
            have hm2 : A * (Ln - Lk) + (Lk - 1) * A = (Ln - 1) * A := by
              zify [hLkLn, hLk_pos, hLn_pos]; ring
            have hm3 : (Ln - 1) * A ≤ (Ln - 1) * B := Nat.mul_le_mul_left _ hprev
            omega
          have h1 : q ≤ ((Ln - 1) * B + Ln - 1) / Ln :=
            (Nat.le_div_iff_mul_le hLn_pos).mpr hqLn
          exact h1.trans (Nat.div_le_div_right (by omega))
      omega

/-- **Exact single backward dual-tour monotonicity in both `S` and dimension `2 ≤ k ≤ n`:**
    Even cleaner than primal! For every `c ≤ k`, both `k` and `n` share the IDENTICAL block length
    `L = min β c` and start index `a = c - L`! -/
theorem gsDualTourEps_mono {k n β epsD : Nat} (hk : 2 ≤ k) (hkn : k ≤ n)
    {Sk Sn : List Nat}
    (hle : ∀ r ≤ k, Sk.getD r 0 ≤ Sn.getD r 0) :
    let Tk := gsDualTourEps k β epsD Sk
    let Tn := gsDualTourEps n β epsD Sn
    Tk.length = k + 1 ∧ Tn.length = n + 1 ∧ ∀ r ≤ k, Tk.getD r 0 ≤ Tn.getD r 0 := by
  obtain ⟨hlk, hk0, hks, hkrec⟩ := gsDualTourEps_spec (b_prev := β) (epsD := epsD) (by omega : 1 ≤ k) Sk
  obtain ⟨hln, hn0, _, hnrec⟩ := gsDualTourEps_spec (b_prev := β) (epsD := epsD) (by omega : 1 ≤ n) Sn
  set Tk := gsDualTourEps k β epsD Sk
  set Tn := gsDualTourEps n β epsD Sn
  refine ⟨hlk, hln, ?_⟩
  have hd : ∀ d ≤ k, Tk.getD (k - d) 0 ≤ Tn.getD (k - d) 0 := by
    intro d
    induction d with
    | zero => intro _; rw [Nat.sub_zero, hks]; exact Nat.zero_le _
    | succ d' ih =>
      intro hd1
      by_cases h0 : k - (d' + 1) = 0
      · rw [h0, hk0, hn0]
      · set c := k - d'
        have hc2 : 2 ≤ c := by dsimp only [c]; omega
        have hck : c ≤ k := by dsimp only [c]; omega
        rw [show k - (d' + 1) = c - 1 by dsimp only [c]; omega]
        rw [hkrec c hc2 hck, hnrec c hc2 (by omega)]
        set L := min β c
        have hhead : Sk.getD (c - L) 0 ≤ Sn.getD (c - L) 0 := hle (c - L) (by omega)
        have hprev : Tk.getD c 0 ≤ Tn.getD c 0 := ih (by omega)
        have hmul : (L - 1) * Tk.getD c 0 ≤ (L - 1) * Tn.getD c 0 := Nat.mul_le_mul_left (L - 1) hprev
        have hdiv := Nat.div_le_div_right (c := L) (by omega : Sk.getD (c - L) 0 + (L - 1) * Tk.getD c 0 + L - 1 ≤ Sn.getD (c - L) 0 + (L - 1) * Tn.getD c 0 + L - 1)
        omega
  intro r hr
  have h := hd (k - r) (by omega)
  rwa [Nat.sub_sub_self hr] at h

theorem gsPrimalTourEps_getD_s {s b_prev epsP : Nat} (hs : 1 ≤ s) (S : List Nat) :
    (gsPrimalTourEps s b_prev epsP S).getD s 0 = 0 :=
  (gsPrimalTourEpsAux_spec s b_prev epsP (s - 1) 0 0 (S.drop b_prev) [0] (by omega) rfl rfl).2.1

theorem gsDualTourEps_getD_s {s b_prev epsD : Nat} (hs : 1 ≤ s) (S : List Nat) :
    (gsDualTourEps s b_prev epsD S).getD s 0 = 0 :=
  (gsDualTourEps_spec hs S).2.2.1

#print axioms modeB_sq_distortion_log_le
#print axioms modeB_dual_step_to_blockPot
#print axioms gsPrimalTourEps_sound
#print axioms gsDualTourEps_sound
#print axioms gsPrimalPrefixEps_sound
#print axioms sdbkz_stageA_split_chord_sound
#print axioms gsPrimalTourEps_mono
#print axioms gsDualTourEps_mono

end HermiteSVP.W14.SdbkzChord
