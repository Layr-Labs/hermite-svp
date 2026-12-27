import Submission.BkzMath.Zubrilina
import Submission.BkzMath.DelsarteZubrilina

/-!
# Joint Delsarte–Zubrilina (`Joint-DZ`) Bound on Hermite's Constant

Unifies Zubrilina's `2Λ` parity-coset decomposition (`arXiv:2610.35830`) on `[2, E_M)` with
Delsarte's global antipodal spherical-code LP bound on the short radial shells `[1, E_{j+1}) ⊂ [1, 2)`.

In pure Zubrilina, every nonzero parity coset is charged `max(κ_∅, κ_0, …, κ_{J-1})`, multiplying
the short-bin excess `Δ_j ≥ max(0, κ_j - κ_∅)` by all `2^d - 1` cosets. In reality, each short
coset contributes a unique positive-representative vector `v_s` with `‖v_s‖² < 2`, and the set of
all short positive representatives in `[1, E_{j+1})` simultaneously:
1. injects into the `2^d - 1` nonzero parity classes (hence `≤ 2^d - 1`), AND
2. projects to an antipodal spherical code on `S^{d-1}` with squared cosine
   `≤ (1 - 1 / (2 E_{j+1}))²` (hence `≤ shortCaps j` via Delsarte's LP bound).

Summing by parts over `j = 0, …, J - 1` replaces `(2^d - 1) * max(κ_∅, κ_j)` by
`(2^d - 1) * κ_∅ + ∑_{j < J} (Δ_j - Δ_{j+1}) * shortCaps j`, eliminating the `2^d` blowup on
short vectors (up to `660,000×` smaller at `d = 48` near `E = 1.005`) while retaining Zubrilina's
full `[2, E_M)` parity-coset cancellation!
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace HermiteSVP.Bkz.JointDZ

open scoped BigOperators Nat
open HermiteSVP.Bkz.CohnElkies
open HermiteSVP.Bkz.Zubrilina
open HermiteSVP.Bkz.DelsarteZubrilina

private theorem sum_by_parts_short {J : Nat} (Δ : Fin J → ℝ) (m : Fin J → ℝ) :
    (∑ l : Fin J, Δ l * m l) =
      ∑ j : Fin J, (Δ j - Zubrilina.gExt Δ (j.val + 1)) *
        (∑ l : Fin J, if l.val ≤ j.val then m l else 0) := by
  have htele : ∀ l : Fin J,
      (∑ j : Fin J, if l.val ≤ j.val then (Δ j - Zubrilina.gExt Δ (j.val + 1)) else 0) = Δ l := by
    intro l
    rw [← Finset.sum_filter]
    have hbij :
        (∑ j ∈ Finset.univ.filter (fun j : Fin J => l.val ≤ j.val),
            (Δ j - Zubrilina.gExt Δ (j.val + 1))) =
          ∑ k ∈ Finset.Ico l.val J, (Zubrilina.gExt Δ k - Zubrilina.gExt Δ (k + 1)) := by
      refine Finset.sum_bij'
        (fun (j : Fin J) _ => j.val)
        (fun k hk => ⟨k, (Finset.mem_Ico.mp hk).2⟩)
        (fun j hj => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
        (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩)
        (fun _ _ => rfl) (fun _ _ => rfl) ?_
      intro j _; simp [Zubrilina.gExt, j.isLt]
    rw [hbij, sum_Ico_sub_succ (fun k => Zubrilina.gExt Δ k) (Nat.le_of_lt l.isLt)]
    simp [Zubrilina.gExt, l.isLt]
  calc
    (∑ l : Fin J, Δ l * m l)
        = ∑ l : Fin J,
            (∑ j : Fin J, if l.val ≤ j.val then (Δ j - Zubrilina.gExt Δ (j.val + 1)) else 0) * m l :=
          Finset.sum_congr rfl fun l _ => by rw [htele l]
    _ = ∑ l : Fin J, ∑ j : Fin J,
          if l.val ≤ j.val then (Δ j - Zubrilina.gExt Δ (j.val + 1)) * m l else 0 := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    _ = ∑ j : Fin J, ∑ l : Fin J,
          if l.val ≤ j.val then (Δ j - Zubrilina.gExt Δ (j.val + 1)) * m l else 0 :=
          Finset.sum_comm
    _ = ∑ j : Fin J, (Δ j - Zubrilina.gExt Δ (j.val + 1)) *
          (∑ l : Fin J, if l.val ≤ j.val then m l else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by split_ifs <;> ring

/-- **Joint Delsarte–Zubrilina (`Joint-DZ`) Master Theorem for Upper-Triangular Bases**:
Combines `2Λ` parity-coset bounds on `[2, E_M)` (`κEmpty`, `zubKappaShort`) with global antipodal
Delsarte spherical-code bounds `shortCaps j` (capped at `2^d - 1`) on the short shells `[1, E_{j+1})`. -/
theorem joint_dz_upperTriangular {d : Nat} (hd : 2 ≤ d)
    (R : Fin d → Fin d → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    {deg : Nat} (c : Fin deg → ℝ) {τ0 : ℝ} (hτ0 : 0 < τ0)
    {M J : Nat} (_hJ_pos : 0 < J) (hJM : J < M)
    (E : Fin (M + 1) → ℝ)
    (hE0 : E ⟨0, Nat.zero_lt_succ M⟩ = 1)
    (hE_mono : StrictMono E)
    (hEJ : E ⟨J, by omega⟩ = 2)
    (hEM_lt : E ⟨M, Nat.lt_succ_self M⟩ < 4)
    (hEM_welch : (d : ℝ) * (zubC (E ⟨M, Nat.lt_succ_self M⟩)) ^ 2 < 1)
    (g : Fin M → ℝ)
    (hg_nn : ∀ b : Fin M, 0 ≤ g b)
    (hg_anti : ∀ b₁ b₂ : Fin M, J ≤ b₁.val → b₁ ≤ b₂ → g b₂ ≤ g b₁)
    {κEmpty : ℝ} (hκEmpty_nn : 0 ≤ κEmpty)
    (hκEmpty_le : zubKappaEmpty d J E g ≤ κEmpty)
    (Δ : Fin J → ℝ)
    (hΔ_nn : ∀ j : Fin J, 0 ≤ Δ j)
    (hΔ_anti : ∀ j₁ j₂ : Fin J, j₁ ≤ j₂ → Δ j₂ ≤ Δ j₁)
    (hκShort_le : ∀ j : Fin J, zubKappaShort d J E g ⟨j.val, by omega⟩ ≤ κEmpty + Δ j)
    (shortCaps : Fin J → Nat)
    (hshortCap : ∀ (j : Fin J) (N : Nat) (u : Fin N → Fin d → ℝ),
      (∀ i : Fin N, ∑ a : Fin d, (u i a) ^ 2 = 1) →
      (∀ i l : Fin N, i ≠ l →
        (∑ a : Fin d, u i a * u l a) ^ 2 ≤ (1 - 1 / (2 * E ⟨j.val + 1, by omega⟩)) ^ 2) →
      N ≤ 2 ^ d - 1 →
      N ≤ shortCaps j)
    (hP0 : 0 < ∑ k : Fin deg, c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val 0)
    (hQ0 : 0 < ∑ k : Fin deg, (-1 : ℝ) ^ k.val * c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val 0)
    (hQ_ge : ∀ u : ℝ, 0 ≤ u → 0 ≤ ∑ k : Fin deg, (-1 : ℝ) ^ k.val * c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val u)
    (hP_bin : ∀ (b : Fin M) (u : ℝ), τ0 * E b.castSucc ≤ u → u ≤ τ0 * E b.succ →
      (∑ k : Fin deg, c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val u) * Real.exp (-u / 2) ≤ g b)
    (hP_tail : ∀ u : ℝ, τ0 * E ⟨M, Nat.lt_succ_self M⟩ ≤ u →
      ∑ k : Fin deg, c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val u ≤ 0) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧
      primalSq R v 0 ≤
        (τ0 / (2 * Real.pi)) *
          (((∑ k : Fin deg, c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val 0) +
            2 * (((2 ^ d - 1 : Nat) : ℝ) * κEmpty +
              ∑ j : Fin J, (Δ j - Zubrilina.gExt Δ (j.val + 1)) * (shortCaps j : ℝ))) /
           (∑ k : Fin deg, (-1 : ℝ) ^ k.val * c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val 0)) ^ ((2 : ℝ) / (d : ℝ)) *
          (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  classical
  have hd_pos : 0 < d := by omega
  have hd_ge1 : 1 ≤ d := by omega
  let P : ℝ → ℝ := fun u => ∑ k : Fin deg, c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val u
  let Q : ℝ → ℝ := fun u => ∑ k : Fin deg, (-1 : ℝ) ^ k.val * c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val u
  have hΔ_diff_nn : ∀ j : Fin J, 0 ≤ Δ j - Zubrilina.gExt Δ (j.val + 1) := by
    intro j; dsimp only [Zubrilina.gExt]
    split_ifs with hlt
    · have := hΔ_anti j ⟨j.val + 1, hlt⟩ (show j ≤ ⟨j.val + 1, hlt⟩ by simp [Fin.le_def])
      linarith
    · linarith [hΔ_nn j]
  let totalBonus : ℝ :=
    ((2 ^ d - 1 : Nat) : ℝ) * κEmpty +
      ∑ j : Fin J, (Δ j - Zubrilina.gExt Δ (j.val + 1)) * (shortCaps j : ℝ)
  have hBonus_nn : 0 ≤ totalBonus := by
    dsimp only [totalBonus]
    refine add_nonneg (mul_nonneg (Nat.cast_nonneg _) hκEmpty_nn)
      (Finset.sum_nonneg fun j _ => mul_nonneg (hΔ_diff_nn j) (Nat.cast_nonneg _))
  let Peff : ℝ := P 0 + 2 * totalBonus
  have hPeff_pos : 0 < Peff := by dsimp only [Peff]; linarith
  let Bnd : ℝ := (τ0 / (2 * Real.pi)) * (Peff / Q 0) ^ ((2 : ℝ) / (d : ℝ)) *
    (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ))
  by_contra hnone
  push Not at hnone
  -- Step 1: Extract a shortest nonzero lattice vector `v0`
  let e0 : Fin d → ℤ := fun i => if i.val = 0 then 1 else 0
  have he0_ne : e0 ≠ 0 := by
    intro h; have := congrFun h ⟨0, hd_pos⟩; simp [e0] at this
  let M0 : ℝ := primalSq R e0 0
  have hfin_bound : ∀ C : ℝ, {v : Fin d → ℤ | primalSq R v 0 ≤ C}.Finite := by
    intro C
    have hs := (primal_gaussian_summable_and_le d R hR_upper hR_pos one_pos 0).1
    have hlt := hs.tendsto_cofinite_zero
    have hev := hlt.eventually (Metric.ball_mem_nhds 0 (Real.exp_pos (-Real.pi * C)))
    refine (Filter.mem_cofinite.mp hev).subset fun v hv => ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Real.dist_eq, sub_zero,
      abs_of_pos (Real.exp_pos _), not_lt] at hv ⊢
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hfin0 := hfin_bound M0
  let S0 : Finset (Fin d → ℤ) := hfin0.toFinset.erase 0
  have hS0_ne : S0.Nonempty :=
    ⟨e0, Finset.mem_erase.mpr ⟨he0_ne, hfin0.mem_toFinset.mpr (show primalSq R e0 0 ≤ M0 from le_rfl)⟩⟩
  obtain ⟨v0, hv0S, hv0_min⟩ := S0.exists_min_image (fun v => primalSq R v 0) hS0_ne
  have hv0_ne : v0 ≠ 0 := (Finset.mem_erase.mp hv0S).1
  have hv0_all : ∀ v : Fin d → ℤ, v ≠ 0 → primalSq R v0 0 ≤ primalSq R v 0 := by
    intro v hv
    by_cases hle : primalSq R v 0 ≤ M0
    · exact hv0_min v (Finset.mem_erase.mpr ⟨hv, hfin0.mem_toFinset.mpr hle⟩)
    · push Not at hle
      exact (hfin0.mem_toFinset.mp (Finset.mem_erase.mp hv0S).2).trans hle.le
  have hdet_pos : 0 < ∏ i : Fin d, R i i := Finset.prod_pos fun i _ => hR_pos i
  have hBnd_pos : 0 < Bnd := by
    dsimp only [Bnd]
    have hdet2 : 0 < ∏ i : Fin d, R i i ^ 2 := Finset.prod_pos fun i _ => sq_pos_of_pos (hR_pos i)
    positivity
  have hv0_gt : Bnd < primalSq R v0 0 := hnone v0 hv0_ne
  have hv0_pos : 0 < primalSq R v0 0 := hBnd_pos.trans hv0_gt
  -- Step 2: Normalized lattice coordinates `y v` with minimum squared norm `1`
  let l0 : ℝ := Real.sqrt (primalSq R v0 0)
  have hl0_sq : l0 ^ 2 = primalSq R v0 0 := Real.sq_sqrt hv0_pos.le
  let y : (Fin d → ℤ) → (Fin d → ℝ) := fun v i => (∑ j : Fin d, R i j * (v j : ℝ)) / l0
  let ysq : (Fin d → ℤ) → ℝ := fun v => ∑ i : Fin d, (y v i) ^ 2
  have hysq_eq : ∀ v : Fin d → ℤ, ysq v = primalSq R v 0 / primalSq R v0 0 := by
    intro v; dsimp only [ysq, y]; simp only [div_pow, hl0_sq]; rw [← Finset.sum_div]; congr 1; simp [primalSq]
  have hysq_ge_one : ∀ v : Fin d → ℤ, v ≠ 0 → 1 ≤ ysq v := by
    intro v hv; rw [hysq_eq, one_le_div hv0_pos]; exact hv0_all v hv
  have hy_add : ∀ v w : Fin d → ℤ, ∀ i : Fin d, y (v + w) i = y v i + y w i := by
    intro v w i; dsimp only [y]; rw [← add_div, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply, Int.cast_add]; ring
  have hy_sub : ∀ v w : Fin d → ℤ, ∀ i : Fin d, y (v - w) i = y v i - y w i := by
    intro v w i; dsimp only [y]; rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply, Int.cast_sub]; ring
  have hy_neg : ∀ v : Fin d → ℤ, ∀ i : Fin d, y (-v) i = -y v i := by
    intro v i; dsimp only [y]; rw [← neg_div, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => by simp only [Pi.neg_apply, Int.cast_neg]; ring
  have hysq_neg : ∀ v : Fin d → ℤ, ysq (-v) = ysq v := by
    intro v; dsimp only [ysq]; refine Finset.sum_congr rfl fun i _ => by rw [hy_neg, neg_sq]
  have hy_two_mul : ∀ v : Fin d → ℤ, ∀ i : Fin d, y (fun j => 2 * v j) i = 2 * y v i := by
    intro v i; dsimp only [y]; rw [mul_div_assoc', Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ => by push_cast; ring
  have hysq_even_ge_four : ∀ v : Fin d → ℤ, v ≠ 0 → parity v = (fun _ => false) → 4 ≤ ysq v := by
    intro v hv hp
    have hev := (parity_zero_iff v).mp hp
    let v' : Fin d → ℤ := fun j => v j / 2
    have hv_eq : v = fun j => 2 * v' j := by ext j; dsimp [v']; have := hev j; omega
    have hv'_ne : v' ≠ 0 := by intro h0; apply hv; rw [hv_eq]; ext j; simp [h0]
    have hysq4 : ysq v = 4 * ysq v' := by
      conv_lhs => rw [hv_eq]
      dsimp only [ysq]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [hy_two_mul]; ring
    rw [hysq4]; linarith [hysq_ge_one v' hv'_ne]
  have hlat_ip : ∀ v w : Fin d → ℤ, v ≠ w → v ≠ -w →
      2 * |∑ i : Fin d, y v i * y w i| ≤ ysq v + ysq w - 1 := by
    intro v w hne hneneg
    have hvp_ne : v + w ≠ 0 := by
      intro h0; apply hneneg; ext j
      have := congrFun h0 j; simp only [Pi.add_apply, Pi.zero_apply] at this
      simp only [Pi.neg_apply]; omega
    have hvm_ne : v - w ≠ 0 := sub_ne_zero.mpr hne
    have h1p : 1 ≤ ysq (v + w) := hysq_ge_one (v + w) hvp_ne
    have h1m : 1 ≤ ysq (v - w) := hysq_ge_one (v - w) hvm_ne
    have hexp_p : ysq (v + w) = ysq v + ysq w + 2 * ∑ i : Fin d, y v i * y w i := by
      dsimp only [ysq]; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [hy_add]; ring
    have hexp_m : ysq (v - w) = ysq v + ysq w - 2 * ∑ i : Fin d, y v i * y w i := by
      dsimp only [ysq]; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [hy_sub]; ring
    rw [hexp_p] at h1p; rw [hexp_m] at h1m
    have habs_le : |∑ i : Fin d, y v i * y w i| ≤ (ysq v + ysq w - 1) / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hcoset_ip : ∀ v w : Fin d → ℤ, parity v = parity w → v ≠ w → v ≠ -w →
      2 * |∑ i : Fin d, y v i * y w i| ≤ ysq v + ysq w - 4 := by
    intro v w hp hne hneneg
    have hev := parity_eq_iff_add_even v w hp
    have hvp_ne : v + w ≠ 0 := by
      intro h0; apply hneneg; ext j
      have := congrFun h0 j; simp only [Pi.add_apply, Pi.zero_apply] at this
      simp only [Pi.neg_apply]; omega
    have hvm_ne : v - w ≠ 0 := sub_ne_zero.mpr hne
    have h4p : 4 ≤ ysq (v + w) := hysq_even_ge_four (v + w) hvp_ne ((parity_zero_iff _).mpr fun j => (hev j).1)
    have h4m : 4 ≤ ysq (v - w) := hysq_even_ge_four (v - w) hvm_ne ((parity_zero_iff _).mpr fun j => (hev j).2)
    have hexp_p : ysq (v + w) = ysq v + ysq w + 2 * ∑ i : Fin d, y v i * y w i := by
      dsimp only [ysq]; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [hy_add]; ring
    have hexp_m : ysq (v - w) = ysq v + ysq w - 2 * ∑ i : Fin d, y v i * y w i := by
      dsimp only [ysq]; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [hy_sub]; ring
    rw [hexp_p] at h4p; rw [hexp_m] at h4m
    have habs_le : |∑ i : Fin d, y v i * y w i| ≤ (ysq v + ysq w - 4) / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  -- Step 3: Scaled upper-triangular matrix `Rs` and Laguerre Poisson summation
  let s : ℝ := Real.sqrt (τ0 / (2 * Real.pi * primalSq R v0 0))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hτ0 (by positivity))
  have hs_sq : s ^ 2 = τ0 / (2 * Real.pi * primalSq R v0 0) :=
    Real.sq_sqrt (div_nonneg hτ0.le (by positivity))
  let Rs : Fin d → Fin d → ℝ := fun i j => s * R i j
  have hRs_upper : ∀ i j, j < i → Rs i j = 0 := fun i j hij => by simp [Rs, hR_upper i j hij]
  have hRs_pos : ∀ i, 0 < Rs i i := fun i => mul_pos hs_pos (hR_pos i)
  have hRs_primal : ∀ v, primalSq Rs v 0 = s ^ 2 * primalSq R v 0 := by
    intro v; unfold primalSq Rs; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by simp only [Pi.zero_apply, add_zero, mul_assoc, ← Finset.mul_sum, mul_pow]
  have hRs_arg : ∀ v : Fin d → ℤ, 2 * Real.pi * primalSq Rs v 0 = τ0 * ysq v := by
    intro v; rw [hRs_primal, hs_sq, hysq_eq]; field_simp [Real.pi_pos.ne', hv0_pos.ne']
  have hRs_exp : ∀ v : Fin d → ℤ, -Real.pi * primalSq Rs v 0 = -(τ0 * ysq v) / 2 := by
    intro v; linarith [hRs_arg v]
  let hfun : (Fin d → ℤ) → ℝ := fun v =>
    P (2 * Real.pi * primalSq Rs v 0) * Real.exp (-Real.pi * primalSq Rs v 0)
  have hhfun_eq : ∀ v : Fin d → ℤ, hfun v = P (τ0 * ysq v) * Real.exp (-(τ0 * ysq v) / 2) := by
    intro v; dsimp only [hfun]; rw [hRs_arg, hRs_exp]
  have hhfun_even : ∀ v : Fin d → ℤ, hfun (-v) = hfun v := by
    intro v; rw [hhfun_eq, hhfun_eq, hysq_neg]
  have hpois := fun k : Fin deg => laguerre_poisson_upperTriangular hd_pos Rs hRs_upper hRs_pos k.val
  have hsumP : Summable hfun := by
    have : hfun = fun v => ∑ k : Fin deg, c k *
        (laguerrePoly ((d : ℝ) / 2 - 1) k.val (2 * Real.pi * primalSq Rs v 0) *
          Real.exp (-Real.pi * primalSq Rs v 0)) := by
      ext v; dsimp only [hfun, P]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [this]; exact summable_sum fun k _ => (hpois k).1.mul_left (c k)
  have hsumQ : Summable (fun w : Fin d → ℤ =>
      Q (2 * Real.pi * dualSq Rs w 0) * Real.exp (-Real.pi * dualSq Rs w 0)) := by
    have : (fun w : Fin d → ℤ => Q (2 * Real.pi * dualSq Rs w 0) * Real.exp (-Real.pi * dualSq Rs w 0)) =
        fun w => ∑ k : Fin deg, ((-1 : ℝ) ^ k.val * c k) *
          (laguerrePoly ((d : ℝ) / 2 - 1) k.val (2 * Real.pi * dualSq Rs w 0) *
            Real.exp (-Real.pi * dualSq Rs w 0)) := by
      ext w; dsimp only [Q]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [this]; exact summable_sum fun k _ => (hpois k).2.1.mul_left _
  have hPQ_eq : (∑' v : Fin d → ℤ, hfun v) =
      (1 / (∏ i : Fin d, Rs i i)) *
        (∑' w : Fin d → ℤ, Q (2 * Real.pi * dualSq Rs w 0) * Real.exp (-Real.pi * dualSq Rs w 0)) := by
    have hL : (∑' v : Fin d → ℤ, hfun v) =
        ∑ k : Fin deg, c k * ∑' v : Fin d → ℤ,
          laguerrePoly ((d : ℝ) / 2 - 1) k.val (2 * Real.pi * primalSq Rs v 0) *
            Real.exp (-Real.pi * primalSq Rs v 0) := by
      have : hfun = fun v => ∑ k : Fin deg, c k *
          (laguerrePoly ((d : ℝ) / 2 - 1) k.val (2 * Real.pi * primalSq Rs v 0) *
            Real.exp (-Real.pi * primalSq Rs v 0)) := by
        ext v; dsimp only [hfun, P]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, Summable.tsum_finsetSum (fun k _ => (hpois k).1.mul_left _)]
      refine Finset.sum_congr rfl fun k _ => tsum_mul_left
    have hR : (∑' w : Fin d → ℤ, Q (2 * Real.pi * dualSq Rs w 0) * Real.exp (-Real.pi * dualSq Rs w 0)) =
        ∑ k : Fin deg, ((-1 : ℝ) ^ k.val * c k) * ∑' w : Fin d → ℤ,
          laguerrePoly ((d : ℝ) / 2 - 1) k.val (2 * Real.pi * dualSq Rs w 0) *
            Real.exp (-Real.pi * dualSq Rs w 0) := by
      have : (fun w : Fin d → ℤ => Q (2 * Real.pi * dualSq Rs w 0) * Real.exp (-Real.pi * dualSq Rs w 0)) =
          fun w => ∑ k : Fin deg, ((-1 : ℝ) ^ k.val * c k) *
            (laguerrePoly ((d : ℝ) / 2 - 1) k.val (2 * Real.pi * dualSq Rs w 0) *
              Real.exp (-Real.pi * dualSq Rs w 0)) := by
        ext w; dsimp only [Q]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, Summable.tsum_finsetSum (fun k _ => (hpois k).2.1.mul_left _)]
      refine Finset.sum_congr rfl fun k _ => tsum_mul_left
    rw [hL, hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [(hpois k).2.2]; ring
  -- Step 4: Per-coset bound `∑_{RC_p} hfun v ≤ κEmpty + ∑_{RC_p} shortBonus v`
  let EM : ℝ := E ⟨M, Nat.lt_succ_self M⟩
  have hfinEM := hfin_bound (EM * primalSq R v0 0)
  let Fset : Finset (Fin d → ℤ) := (hfinEM.toFinset.erase 0).filter (fun v => ysq v < EM)
  have hmem_Fset : ∀ v : Fin d → ℤ, v ∈ Fset ↔ v ≠ 0 ∧ ysq v < EM := by
    intro v
    simp only [Fset, Finset.mem_filter, Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hne, _⟩, hlt⟩; exact ⟨hne, hlt⟩
    · rintro ⟨hne, hlt⟩
      refine ⟨⟨hne, ?_⟩, hlt⟩
      rw [hysq_eq] at hlt; exact ((div_lt_iff₀ hv0_pos).mp hlt).le
  let shortBonus : (Fin d → ℤ) → ℝ := fun v =>
    ∑ j : Fin J, if E ⟨j.val, by omega⟩ ≤ ysq v ∧ ysq v < E ⟨j.val + 1, by omega⟩ then Δ j else 0
  have hshortBonus_zero : ∀ v : Fin d → ℤ, 2 ≤ ysq v → shortBonus v = 0 := by
    intro v h2
    dsimp only [shortBonus]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hle2 : E ⟨j.val + 1, by omega⟩ ≤ 2 := by
      rw [← hEJ]; exact hE_mono.monotone (show (⟨j.val + 1, by omega⟩ : Fin (M + 1)) ≤ ⟨J, by omega⟩ by
        change j.val + 1 ≤ J; omega)
    have hnot : ¬ (E ⟨j.val, by omega⟩ ≤ ysq v ∧ ysq v < E ⟨j.val + 1, by omega⟩) := fun h => by linarith
    simp [hnot]
  have hshortBonus_bin : ∀ (v : Fin d → ℤ) (j0 : Fin J),
      E ⟨j0.val, by omega⟩ ≤ ysq v → ysq v < E ⟨j0.val + 1, by omega⟩ → shortBonus v = Δ j0 := by
    intro v j0 hlo hhi
    dsimp only [shortBonus]
    rw [Finset.sum_eq_single j0]
    · simp [hlo, hhi]
    · intro j _ hjne
      have hnot : ¬ (E ⟨j.val, by omega⟩ ≤ ysq v ∧ ysq v < E ⟨j.val + 1, by omega⟩) := by
        rintro ⟨hl, hh⟩
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · have : E ⟨j.val + 1, by omega⟩ ≤ E ⟨j0.val, by omega⟩ :=
            hE_mono.monotone (show (⟨j.val + 1, by omega⟩ : Fin (M + 1)) ≤ ⟨j0.val, by omega⟩ by
              change j.val + 1 ≤ j0.val; exact hlt)
          linarith
        · have : E ⟨j0.val + 1, by omega⟩ ≤ E ⟨j.val, by omega⟩ :=
            hE_mono.monotone (show (⟨j0.val + 1, by omega⟩ : Fin (M + 1)) ≤ ⟨j.val, by omega⟩ by
              change j0.val + 1 ≤ j.val; exact hgt)
          linarith
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ j0) h
  have hcoset_bound : ∀ p : Fin d → Bool, p ≠ (fun _ => false) →
      (∑ v ∈ Fset.filter (fun v => parity v = p), hfun v) ≤
        2 * (κEmpty + ∑ v ∈ (Fset.filter (fun v => parity v = p)).filter isPosRep, shortBonus v) := by
    intro p hp_ne
    let C : Finset (Fin d → ℤ) := Fset.filter (fun v => parity v = p)
    have h0C : (0 : Fin d → ℤ) ∉ C := fun h => ((hmem_Fset 0).mp (Finset.mem_filter.mp h).1).1 rfl
    have hnegC : ∀ v, v ∈ C → -v ∈ C := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvF, hvP⟩
      rcases (hmem_Fset v).mp hvF with ⟨hv0, hvlt⟩
      exact Finset.mem_filter.mpr ⟨(hmem_Fset (-v)).mpr ⟨neg_ne_zero.mpr hv0, by rwa [hysq_neg]⟩, by rwa [parity_neg]⟩
    let RC : Finset (Fin d → ℤ) := C.filter isPosRep
    rw [sum_neg_inv_eq_two_mul_posRep C h0C hnegC hfun hhfun_even]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hRC_mem : ∀ v ∈ RC, v ≠ 0 ∧ 1 ≤ ysq v ∧ ysq v < EM ∧ parity v = p ∧ isPosRep v := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvC, hvpos⟩
      rcases Finset.mem_filter.mp hvC with ⟨hvF, hvP⟩
      rcases (hmem_Fset v).mp hvF with ⟨hv0, hvlt⟩
      exact ⟨hv0, hysq_ge_one v hv0, hvlt, hvP, hvpos⟩
    have hcard_B : ∀ (b : Fin M), J ≤ b.val →
        (RC.filter (fun v => ysq v < E b.succ)).card ≤ zubB d (E b.succ) := by
      intro b hbJ
      let Sub : Finset (Fin d → ℤ) := RC.filter (fun v => ysq v < E b.succ)
      let eSub : Fin Sub.card ≃ Sub := (Fintype.equivFinOfCardEq (Fintype.card_coe Sub)).symm
      let Sval : ℝ := E b.succ
      have hS_gt2 : 2 < Sval := by
        rw [← hEJ]
        exact hE_mono (show (⟨J, by omega⟩ : Fin (M + 1)) < b.succ by change J < b.val + 1; omega)
      have hS_leM : Sval ≤ EM :=
        hE_mono.monotone (show b.succ ≤ ⟨M, Nat.lt_succ_self M⟩ by change b.val + 1 ≤ M; omega)
      have hS_lt4 : Sval < 4 := lt_of_le_of_lt hS_leM hEM_lt
      have hS_pos : 0 < Sval := by linarith
      have hcS_nn : 0 ≤ zubC Sval := by
        dsimp only [zubC]; have : 2 / Sval ≤ 1 := (div_le_one hS_pos).mpr (by linarith); linarith
      have hcS_leM : zubC Sval ≤ zubC EM := by
        dsimp only [zubC]; have : 2 / EM ≤ 2 / Sval := div_le_div_of_nonneg_left (by norm_num) hS_pos hS_leM; linarith
      have hdcS : (d : ℝ) * (zubC Sval) ^ 2 < 1 := by
        have hsq : (zubC Sval) ^ 2 ≤ (zubC EM) ^ 2 := by nlinarith
        nlinarith [show (0 : ℝ) ≤ (d : ℝ) by positivity]
      let u : Fin Sub.card → Fin d → ℝ := fun i a => y (eSub i).val a / Real.sqrt (ysq (eSub i).val)
      have hu_norm : ∀ i : Fin Sub.card, ∑ a : Fin d, (u i a) ^ 2 = 1 := by
        intro i
        have hi := hRC_mem (eSub i).val (Finset.mem_filter.mp (eSub i).property).1
        have hpos : 0 < ysq (eSub i).val := by linarith [hi.2.1]
        dsimp only [u]; simp only [div_pow, Real.sq_sqrt hpos.le, ← Finset.sum_div]; exact div_self hpos.ne'
      have hu_ip : ∀ i j : Fin Sub.card, i ≠ j → |∑ a : Fin d, u i a * u j a| ≤ zubC Sval := by
        intro i j hij
        let vi := (eSub i).val; let vj := (eSub j).val
        have hvi_f := Finset.mem_filter.mp (eSub i).property
        have hvj_f := Finset.mem_filter.mp (eSub j).property
        have hvi := hRC_mem vi hvi_f.1; have hvj := hRC_mem vj hvj_f.1
        have hne : vi ≠ vj := fun h => hij (eSub.injective (Subtype.ext h))
        have hneneg : vi ≠ -vj := fun h => isPosRep_not_neg hvj.2.2.2.2 (h ▸ hvi.2.2.2.2)
        have hip := hcoset_ip vi vj (hvi.2.2.2.1.trans hvj.2.2.2.1.symm) hne hneneg
        have hri_pos : 0 < Real.sqrt (ysq vi) := Real.sqrt_pos.mpr (by linarith [hvi.2.1])
        have hrj_pos : 0 < Real.sqrt (ysq vj) := Real.sqrt_pos.mpr (by linarith [hvj.2.1])
        have hsum_eq : (∑ a : Fin d, u i a * u j a) =
            (∑ a : Fin d, y vi a * y vj a) / (Real.sqrt (ysq vi) * Real.sqrt (ysq vj)) := by
          dsimp only [u, vi, vj]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => by ring
        rw [hsum_eq, abs_div, abs_of_pos (mul_pos hri_pos hrj_pos)]
        have hstep1 : |∑ a : Fin d, y vi a * y vj a| / (Real.sqrt (ysq vi) * Real.sqrt (ysq vj)) ≤
            ((Real.sqrt (ysq vi)) ^ 2 + (Real.sqrt (ysq vj)) ^ 2 - 4) /
              (2 * Real.sqrt (ysq vi) * Real.sqrt (ysq vj)) := by
          rw [Real.sq_sqrt (by linarith [hvi.2.1]), Real.sq_sqrt (by linarith [hvj.2.1])]
          rw [div_le_div_iff₀ (mul_pos hri_pos hrj_pos) (by positivity)]
          nlinarith [mul_pos hri_pos hrj_pos]
        have hstep2 := cosBound_mono hri_pos hrj_pos
          (Real.sqrt_le_sqrt hvi_f.2.le) (Real.sqrt_le_sqrt hvj_f.2.le)
          (by rw [Real.sq_sqrt hS_pos.le]; exact hS_lt4.le)
          (by rw [Real.sq_sqrt hS_pos.le]; exact hS_lt4.le)
        have hF_eq : ((Real.sqrt Sval) ^ 2 + (Real.sqrt Sval) ^ 2 - 4) /
            (2 * Real.sqrt Sval * Real.sqrt Sval) = zubC Sval := by
          rw [Real.sq_sqrt hS_pos.le]
          have hmul : 2 * Real.sqrt Sval * Real.sqrt Sval = 2 * Sval := by
            rw [mul_assoc, Real.mul_self_sqrt hS_pos.le]
          rw [hmul]; dsimp only [zubC]; field_simp [hS_pos.ne']; ring
        exact (hstep1.trans hstep2).trans_eq hF_eq
      exact Nat.le_floor (welch_card_le hd_ge1 u hcS_nn hdcS hu_norm hu_ip)
    let RCb : Fin M → Finset (Fin d → ℤ) := fun b =>
      RC.filter (fun v => E b.castSucc ≤ ysq v ∧ ysq v < E b.succ)
    have hRCb_disj : ∀ (Sidx : Finset (Fin M)), Set.PairwiseDisjoint (↑Sidx) RCb := by
      intro Sidx b₁ _ b₂ _ hne
      change Disjoint (RCb b₁) (RCb b₂)
      rw [Finset.disjoint_left]; intro v hv₁ hv₂
      rcases (Finset.mem_filter.mp hv₁).2 with ⟨hlo₁, hhi₁⟩
      rcases (Finset.mem_filter.mp hv₂).2 with ⟨hlo₂, hhi₂⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : E b₁.succ ≤ E b₂.castSucc :=
          hE_mono.monotone (show b₁.succ ≤ b₂.castSucc by change b₁.val + 1 ≤ b₂.val; exact hlt)
        linarith
      · have : E b₂.succ ≤ E b₁.castSucc :=
          hE_mono.monotone (show b₂.succ ≤ b₁.castSucc by change b₂.val + 1 ≤ b₁.val; exact hgt)
        linarith
    have hRC_sum_le : (∑ v ∈ RC, hfun v) ≤ ∑ b : Fin M, g b * ((RCb b).card : ℝ) := by
      have hcover : RC = Finset.univ.biUnion RCb := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, RCb, Finset.mem_filter]
        constructor
        · intro hv; have hm := hRC_mem v hv
          obtain ⟨b, hlo, hhi⟩ := exists_bin_of_Ico E hE_mono (by rw [hE0]; exact hm.2.1) hm.2.2.1
          exact ⟨b, hv, hlo, hhi⟩
        · rintro ⟨_, hv, _⟩; exact hv
      conv_lhs => rw [hcover]
      rw [Finset.sum_biUnion (hRCb_disj Finset.univ)]
      refine Finset.sum_le_sum fun b _ => ?_
      calc
        (∑ v ∈ RCb b, hfun v) ≤ ∑ _v ∈ RCb b, g b := by
          refine Finset.sum_le_sum fun v hv => ?_
          rcases (Finset.mem_filter.mp hv).2 with ⟨hlo, hhi⟩
          rw [hhfun_eq]
          exact hP_bin b (τ0 * ysq v) (mul_le_mul_of_nonneg_left hlo hτ0.le)
            (mul_le_mul_of_nonneg_left hhi.le hτ0.le)
        _ = g b * ((RCb b).card : ℝ) := by simp [mul_comm]
    have hsplit_short_long :
        (∑ b : Fin M, g b * ((RCb b).card : ℝ)) =
          (∑ b : Fin M, if b.val < J then g b * ((RCb b).card : ℝ) else 0) +
            (∑ b : Fin M, if J ≤ b.val then g b * ((RCb b).card : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by
        by_cases h : b.val < J
        · have h' : ¬ J ≤ b.val := by omega
          simp [h, h']
        · have h' : J ≤ b.val := by omega
          simp [h, h']
    have hN_card : ∀ b : Fin M, J ≤ b.val →
        (∑ l : Fin M, if J ≤ l.val ∧ l.val ≤ b.val then ((RCb l).card : ℝ) else 0) =
          ((RC.filter (fun v => 2 ≤ ysq v ∧ ysq v < E b.succ)).card : ℝ) := by
      intro b hbJ
      let idxSet : Finset (Fin M) := Finset.univ.filter (fun l : Fin M => J ≤ l.val ∧ l.val ≤ b.val)
      have hset_eq : RC.filter (fun v => 2 ≤ ysq v ∧ ysq v < E b.succ) = idxSet.biUnion RCb := by
        ext v; simp only [Finset.mem_filter, Finset.mem_biUnion, idxSet, Finset.mem_univ, true_and, RCb]
        constructor
        · rintro ⟨hv, h2, hhi⟩; have hm := hRC_mem v hv
          obtain ⟨l, hlo_l, hhi_l⟩ := exists_bin_of_Ico E hE_mono (by rw [hE0]; exact hm.2.1) hm.2.2.1
          have hlJ : J ≤ l.val := by
            by_contra hlt
            have : E l.succ ≤ E ⟨J, by omega⟩ :=
              hE_mono.monotone (show l.succ ≤ ⟨J, by omega⟩ by change l.val + 1 ≤ J; omega)
            rw [hEJ] at this; linarith
          have hlb : l.val ≤ b.val := by
            by_contra hgt
            have : E b.succ ≤ E l.castSucc :=
              hE_mono.monotone (show b.succ ≤ l.castSucc by change b.val + 1 ≤ l.val; omega)
            linarith
          exact ⟨l, ⟨hlJ, hlb⟩, hv, hlo_l, hhi_l⟩
        · rintro ⟨l, ⟨hlJ, hlb⟩, hv, hlo_l, hhi_l⟩
          refine ⟨hv, ?_, ?_⟩
          · have : E ⟨J, by omega⟩ ≤ E l.castSucc :=
              hE_mono.monotone (show (⟨J, by omega⟩ : Fin (M + 1)) ≤ l.castSucc by change J ≤ l.val; omega)
            rw [hEJ] at this; linarith
          · have : E l.succ ≤ E b.succ :=
              hE_mono.monotone (show l.succ ≤ b.succ by change l.val + 1 ≤ b.val + 1; omega)
            linarith
      rw [hset_eq, Finset.card_biUnion (hRCb_disj idxSet), Nat.cast_sum, Finset.sum_filter]
    have hg_diff_nn : ∀ b : Fin M, J ≤ b.val → 0 ≤ g b - Zubrilina.gExt g (b.val + 1) := by
      intro b hbJ; dsimp only [Zubrilina.gExt]
      split_ifs with hlt
      · have := hg_anti b ⟨b.val + 1, hlt⟩ hbJ (show b ≤ ⟨b.val + 1, hlt⟩ by simp [Fin.le_def])
        linarith
      · linarith [hg_nn b]
    let ShortSet : Finset (Fin d → ℤ) := RC.filter (fun v => ysq v < 2)
    have hShort_subsing : ∀ v₁ ∈ ShortSet, ∀ v₂ ∈ ShortSet, v₁ = v₂ := by
      intro v₁ hv₁ v₂ hv₂; by_contra hne
      rcases Finset.mem_filter.mp hv₁ with ⟨h1RC, h1lt⟩
      rcases Finset.mem_filter.mp hv₂ with ⟨h2RC, h2lt⟩
      have hm1 := hRC_mem v₁ h1RC; have hm2 := hRC_mem v₂ h2RC
      have hneneg : v₁ ≠ -v₂ := fun h => isPosRep_not_neg hm2.2.2.2.2 (h ▸ hm1.2.2.2.2)
      have hip := hcoset_ip v₁ v₂ (hm1.2.2.2.1.trans hm2.2.2.2.1.symm) hne hneneg
      linarith [abs_nonneg (∑ i : Fin d, y v₁ i * y v₂ i)]
    by_cases hShort_empty : ShortSet = ∅
    · have hshort_zero : (∑ b : Fin M, if b.val < J then g b * ((RCb b).card : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        split_ifs with hb
        · have hemp : RCb b = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
            rcases Finset.mem_filter.mp hv with ⟨hvRC, _, hhi⟩
            have hle2 : E b.succ ≤ 2 := by
              rw [← hEJ]; exact hE_mono.monotone (show b.succ ≤ ⟨J, by omega⟩ by simp [Fin.le_def]; omega)
            have hmemS : v ∈ ShortSet := Finset.mem_filter.mpr ⟨hvRC, lt_of_lt_of_le hhi hle2⟩
            rw [hShort_empty] at hmemS; exact Finset.notMem_empty v hmemS
          simp [hemp]
        · rfl
      have hbonus_nn : 0 ≤ ∑ v ∈ RC, shortBonus v :=
        Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun j _ => by split_ifs <;> [exact hΔ_nn j; exact le_rfl]
      refine hRC_sum_le.trans ?_
      rw [hsplit_short_long, hshort_zero, zero_add, sum_by_parts_tail hJM.le]
      have hle_ke : (∑ b : Fin M, if J ≤ b.val then
          (g b - Zubrilina.gExt g (b.val + 1)) *
            (∑ l : Fin M, if J ≤ l.val ∧ l.val ≤ b.val then ((RCb l).card : ℝ) else 0) else 0) ≤ κEmpty := by
        refine (Finset.sum_le_sum fun b _ => ?_).trans hκEmpty_le
        split_ifs with hbJ
        · rw [hN_card b hbJ]
          refine mul_le_mul_of_nonneg_left ?_ (hg_diff_nn b hbJ)
          have hsub : RC.filter (fun v => 2 ≤ ysq v ∧ ysq v < E b.succ) ⊆
              RC.filter (fun v => ysq v < E b.succ) := fun v hv =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2.2⟩
          exact_mod_cast (Finset.card_le_card hsub).trans (hcard_B b hbJ)
        · exact le_rfl
      linarith
    · obtain ⟨vs, hvs_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hShort_empty
      rcases Finset.mem_filter.mp hvs_mem with ⟨hvs_RC, hvs_lt2⟩
      have hvs_info := hRC_mem vs hvs_RC
      obtain ⟨j, hj_lo, hj_hi⟩ :=
        exists_bin_of_Ico E hE_mono (by rw [hE0]; exact hvs_info.2.1) hvs_info.2.2.1
      have hj_ltJ : j.val < J := by
        by_contra hge
        have : E ⟨J, by omega⟩ ≤ E j.castSucc :=
          hE_mono.monotone (show (⟨J, by omega⟩ : Fin (M + 1)) ≤ j.castSucc by simp [Fin.le_def]; omega)
        rw [hEJ] at this; linarith
      let jF : Fin J := ⟨j.val, hj_ltJ⟩
      have hbonus_eq : (∑ v ∈ RC, shortBonus v) = Δ jF := by
        rw [Finset.sum_eq_single vs]
        · exact hshortBonus_bin vs jF hj_lo hj_hi
        · intro v hvRC hvne
          have h2 : 2 ≤ ysq v := by
            by_contra hlt2; push Not at hlt2
            exact hvne (hShort_subsing v (Finset.mem_filter.mpr ⟨hvRC, hlt2⟩) vs hvs_mem)
          exact hshortBonus_zero v h2
        · intro h; exact absurd hvs_RC h
      have hshort_eq : (∑ b : Fin M, if b.val < J then g b * ((RCb b).card : ℝ) else 0) = g j := by
        have hterm : ∀ b : Fin M,
            (if b.val < J then g b * ((RCb b).card : ℝ) else 0) = if b = j then g j else 0 := by
          intro b
          by_cases hbj : b = j
          · subst hbj; simp only [hj_ltJ, ↓reduceIte]
            have hsing : RCb b = {vs} := by
              ext v; simp only [RCb, Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨hvRC, _, hhi⟩
                have hle2 : E b.succ ≤ 2 := by
                  rw [← hEJ]; exact hE_mono.monotone (show b.succ ≤ ⟨J, by omega⟩ by simp [Fin.le_def]; omega)
                exact hShort_subsing v (Finset.mem_filter.mpr ⟨hvRC, lt_of_lt_of_le hhi hle2⟩) vs hvs_mem
              · rintro rfl; exact ⟨hvs_RC, hj_lo, hj_hi⟩
            simp [hsing]
          · simp only [hbj, ↓reduceIte]
            split_ifs with hbJ
            · have hemp : RCb b = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
                rcases Finset.mem_filter.mp hv with ⟨hvRC, hlo, hhi⟩
                have hle2 : E b.succ ≤ 2 := by
                  rw [← hEJ]; exact hE_mono.monotone (show b.succ ≤ ⟨J, by omega⟩ by simp [Fin.le_def]; omega)
                have hveq := hShort_subsing v (Finset.mem_filter.mpr ⟨hvRC, lt_of_lt_of_le hhi hle2⟩) vs hvs_mem
                subst hveq
                rcases lt_or_gt_of_ne hbj with hlt | hgt
                · have : E b.succ ≤ E j.castSucc :=
                    hE_mono.monotone (show b.succ ≤ j.castSucc by simp [Fin.le_def]; exact hlt)
                  linarith only [hhi, hj_lo, this]
                · have : E j.succ ≤ E b.castSucc :=
                    hE_mono.monotone (show j.succ ≤ b.castSucc by simp [Fin.le_def]; exact hgt)
                  linarith only [hlo, hj_hi, this]
              simp [hemp]
            · rfl
        rw [Finset.sum_congr rfl fun b _ => hterm b]; simp
      have hcard_A : ∀ b : Fin M, J ≤ b.val →
          (RC.filter (fun v => 2 ≤ ysq v ∧ ysq v < E b.succ)).card ≤ zubA d (E j.succ) (E b.succ) := by
        intro b hbJ
        let LongB : Finset (Fin d → ℤ) := RC.filter (fun v => 2 ≤ ysq v ∧ ysq v < E b.succ)
        let AllB : Finset (Fin d → ℤ) := RC.filter (fun v => ysq v < E b.succ)
        let Aval : ℝ := E j.succ; let Sval : ℝ := E b.succ
        have hA_gt1 : 1 < Aval := by
          rw [← hE0]; exact hE_mono (show (⟨0, Nat.zero_lt_succ M⟩ : Fin (M + 1)) < j.succ by change 0 < j.val + 1; omega)
        have hA_le2 : Aval ≤ 2 := by
          rw [← hEJ]; exact hE_mono.monotone (show j.succ ≤ ⟨J, by omega⟩ by change j.val + 1 ≤ J; omega)
        have hS_gt2 : 2 < Sval := by
          rw [← hEJ]; exact hE_mono (show (⟨J, by omega⟩ : Fin (M + 1)) < b.succ by change J < b.val + 1; omega)
        have hS_leM : Sval ≤ EM :=
          hE_mono.monotone (show b.succ ≤ ⟨M, Nat.lt_succ_self M⟩ by change b.val + 1 ≤ M; omega)
        have hS_lt4 : Sval < 4 := lt_of_le_of_lt hS_leM hEM_lt
        have hvs_AllB : vs ∈ AllB := Finset.mem_filter.mpr ⟨hvs_RC, lt_trans hvs_lt2 hS_gt2⟩
        have hLong_eq : LongB = AllB.erase vs := by
          ext v; simp only [LongB, AllB, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hvRC, h2, hhi⟩; exact ⟨fun h => by subst h; linarith only [h2, hvs_lt2], hvRC, hhi⟩
          · rintro ⟨hne, hvRC, hhi⟩; refine ⟨hvRC, ?_, hhi⟩
            by_contra hlt2; push Not at hlt2
            exact hne (hShort_subsing v (Finset.mem_filter.mpr ⟨hvRC, hlt2⟩) vs hvs_mem)
        have hle_Bm1 : LongB.card ≤ zubB d Sval - 1 := by
          rw [hLong_eq, Finset.card_erase_of_mem hvs_AllB]
          exact Nat.sub_le_sub_right (hcard_B b hbJ) 1
        unfold zubA
        split_ifs with hAS4 hcp_lt
        · have hemp : LongB = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
            rcases Finset.mem_filter.mp hv with ⟨hvRC, h2, hhi⟩
            have hvi := hRC_mem v hvRC
            have hne : v ≠ vs := fun h => by subst h; linarith only [h2, hvs_lt2]
            have hneneg : v ≠ -vs := fun h => isPosRep_not_neg hvs_info.2.2.2.2 (h ▸ hvi.2.2.2.2)
            have hip := hcoset_ip v vs (hvi.2.2.2.1.trans hvs_info.2.2.2.1.symm) hne hneneg
            have habs := abs_nonneg (∑ i : Fin d, y v i * y vs i)
            linarith only [hip, hAS4, hhi, hj_hi, habs]
          change LongB.card ≤ 0; rw [hemp]; simp
        · refine le_min hle_Bm1 ?_
          push Not at hAS4
          have hA_pos : 0 < Aval := lt_trans zero_lt_one hA_gt1
          have hS_pos : 0 < Sval := lt_trans (by norm_num : (0 : ℝ) < 2) hS_gt2
          have hca_pos : 0 < (Aval + Sval - 4) / (2 * Real.sqrt Aval * Real.sqrt Sval) :=
            div_pos (by linarith only [hAS4]) (by positivity)
          have hca_lt1 : (Aval + Sval - 4) / (2 * Real.sqrt Aval * Real.sqrt Sval) < 1 := by
            rw [div_lt_one (by positivity)]
            have hrtA_ge1 : 1 ≤ Real.sqrt Aval := by
              rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hA_gt1.le
            have hrtS_lt2 : Real.sqrt Sval < 2 := by
              rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_lt_sqrt hS_pos.le hS_lt4
            have hdiff_lt2 : Real.sqrt Sval - Real.sqrt Aval < 2 := by linarith only [hrtA_ge1, hrtS_lt2]
            have hdiff_nn : 0 ≤ Real.sqrt Sval - Real.sqrt Aval := by
              have hle := Real.sqrt_le_sqrt (show Aval ≤ Sval by linarith only [hA_le2, hS_gt2])
              linarith only [hle]
            have hsq : (Real.sqrt Sval - Real.sqrt Aval) ^ 2 < 4 := by nlinarith only [hdiff_lt2, hdiff_nn]
            have hexp : (Real.sqrt Sval - Real.sqrt Aval) ^ 2 =
                Sval + Aval - 2 * Real.sqrt Aval * Real.sqrt Sval := by
              calc
                (Real.sqrt Sval - Real.sqrt Aval) ^ 2
                    = (Real.sqrt Sval) ^ 2 + (Real.sqrt Aval) ^ 2 - 2 * Real.sqrt Aval * Real.sqrt Sval := by ring
                _ = Sval + Aval - 2 * Real.sqrt Aval * Real.sqrt Sval := by
                      rw [Real.sq_sqrt hS_pos.le, Real.sq_sqrt hA_pos.le]
            linarith only [hsq, hexp]
          let ca : ℝ := (Aval + Sval - 4) / (2 * Real.sqrt Aval * Real.sqrt Sval)
          have hca_sq : ca ^ 2 = zubCaSq Aval Sval := by
            dsimp only [ca, zubCaSq]; rw [div_pow]; congr 1
            have : (2 * Real.sqrt Aval * Real.sqrt Sval) ^ 2 =
                4 * (Real.sqrt Aval) ^ 2 * (Real.sqrt Sval) ^ 2 := by ring
            rw [this, Real.sq_sqrt hA_pos.le, Real.sq_sqrt hS_pos.le]
          have h1mca2 : 0 < 1 - ca ^ 2 := by nlinarith only [hca_pos, hca_lt1]
          have hcS_nn : 0 ≤ zubC Sval := by
            dsimp only [zubC]
            have h2div : 2 / Sval ≤ 1 := (div_le_one hS_pos).mpr hS_gt2.le
            linarith only [h2div]
          have hcp_nn : 0 ≤ zubCp Aval Sval := by
            dsimp only [zubCp]; rw [← hca_sq]; exact div_nonneg (add_nonneg hcS_nn (sq_nonneg _)) h1mca2.le
          let eLong : Fin LongB.card ≃ LongB :=
            (Fintype.equivFinOfCardEq (Fintype.card_coe LongB)).symm
          let u : Fin d → ℝ := fun a => y vs a / Real.sqrt (ysq vs)
          have hu_norm : ∑ a : Fin d, (u a) ^ 2 = 1 := by
            have hpos : 0 < ysq vs := lt_of_lt_of_le zero_lt_one hvs_info.2.1
            dsimp only [u]; simp only [div_pow, Real.sq_sqrt hpos.le, ← Finset.sum_div]; exact div_self hpos.ne'
          let ui : Fin LongB.card → Fin d → ℝ := fun i a =>
            y (eLong i).val a / Real.sqrt (ysq (eLong i).val)
          have hui_norm : ∀ i : Fin LongB.card, ∑ a : Fin d, (ui i a) ^ 2 = 1 := by
            intro i
            have hi := hRC_mem (eLong i).val (Finset.mem_filter.mp (eLong i).property).1
            have hpos : 0 < ysq (eLong i).val := lt_of_lt_of_le zero_lt_one hi.2.1
            dsimp only [ui]; simp only [div_pow, Real.sq_sqrt hpos.le, ← Finset.sum_div]; exact div_self hpos.ne'
          let η : Fin LongB.card → ℝ := fun i => ∑ a : Fin d, ui i a * u a
          have hη_le : ∀ i : Fin LongB.card, |η i| ≤ ca := by
            intro i
            let vi := (eLong i).val
            have hvi_f := Finset.mem_filter.mp (eLong i).property
            have hvi := hRC_mem vi hvi_f.1
            have hne : vi ≠ vs := fun h => by subst h; linarith only [hvi_f.2.1, hvs_lt2]
            have hneneg : vi ≠ -vs := fun h => isPosRep_not_neg hvs_info.2.2.2.2 (h ▸ hvi.2.2.2.2)
            have hip := hcoset_ip vi vs (hvi.2.2.2.1.trans hvs_info.2.2.2.1.symm) hne hneneg
            have hri_pos : 0 < Real.sqrt (ysq vi) := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hvi.2.1)
            have hrs_pos : 0 < Real.sqrt (ysq vs) := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hvs_info.2.1)
            have hsum_eq : η i =
                (∑ a : Fin d, y vi a * y vs a) / (Real.sqrt (ysq vi) * Real.sqrt (ysq vs)) := by
              dsimp only [η, ui, u, vi]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => by ring
            rw [hsum_eq, abs_div, abs_of_pos (mul_pos hri_pos hrs_pos)]
            have hstep1 : |∑ a : Fin d, y vi a * y vs a| / (Real.sqrt (ysq vi) * Real.sqrt (ysq vs)) ≤
                ((Real.sqrt (ysq vs)) ^ 2 + (Real.sqrt (ysq vi)) ^ 2 - 4) /
                  (2 * Real.sqrt (ysq vs) * Real.sqrt (ysq vi)) := by
              rw [Real.sq_sqrt (le_trans zero_le_one hvi.2.1), Real.sq_sqrt (le_trans zero_le_one hvs_info.2.1)]
              rw [div_le_div_iff₀ (mul_pos hri_pos hrs_pos) (by positivity)]
              have hm := mul_pos hri_pos hrs_pos
              nlinarith only [hip, hm]
            have hstep2 := cosBound_mono hrs_pos hri_pos
              (Real.sqrt_le_sqrt hj_hi.le) (Real.sqrt_le_sqrt hvi_f.2.2.le)
              (by rw [Real.sq_sqrt hA_pos.le]; linarith only [hA_le2])
              (by rw [Real.sq_sqrt hS_pos.le]; exact hS_lt4.le)
            have hF_eq : ((Real.sqrt Aval) ^ 2 + (Real.sqrt Sval) ^ 2 - 4) /
                (2 * Real.sqrt Aval * Real.sqrt Sval) = ca := by
              rw [Real.sq_sqrt hA_pos.le, Real.sq_sqrt hS_pos.le]
            exact (hstep1.trans hstep2).trans_eq hF_eq
          have h1mη_pos : ∀ i : Fin LongB.card, 0 < 1 - (η i) ^ 2 := by
            intro i; have h := hη_le i; have ha := abs_nonneg (η i)
            have hsq : (η i) ^ 2 ≤ ca ^ 2 := by rw [← sq_abs (η i)]; nlinarith only [h, ha]
            linarith only [hsq, h1mca2]
          let z : Fin LongB.card → Fin d → ℝ := fun i a =>
            (ui i a - η i * u a) / Real.sqrt (1 - (η i) ^ 2)
          have hz_norm : ∀ i : Fin LongB.card, ∑ a : Fin d, (z i a) ^ 2 = 1 := by
            intro i; dsimp only [z]; simp only [div_pow, Real.sq_sqrt (h1mη_pos i).le, ← Finset.sum_div]
            have hnum : (∑ a : Fin d, (ui i a - η i * u a) ^ 2) = 1 - (η i) ^ 2 := by
              have hpt : ∀ a : Fin d,
                  (ui i a - η i * u a) ^ 2 =
                    (ui i a) ^ 2 - (2 * η i) * (ui i a * u a) + (η i) ^ 2 * (u a) ^ 2 := fun a => by ring
              have hexp : (∑ a : Fin d, (ui i a - η i * u a) ^ 2) =
                  (∑ a : Fin d, (ui i a) ^ 2) - (2 * η i) * (∑ a : Fin d, ui i a * u a) +
                    (η i) ^ 2 * (∑ a : Fin d, (u a) ^ 2) := by
                simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
              rw [hexp, hui_norm i, hu_norm]
              change 1 - (2 * η i) * η i + (η i) ^ 2 * 1 = 1 - (η i) ^ 2; ring
            rw [hnum, div_self (h1mη_pos i).ne']
          have hz_ortho : ∀ i : Fin LongB.card, ∑ a : Fin d, z i a * u a = 0 := by
            intro i; dsimp only [z]
            have h1 : (∑ a : Fin d, (ui i a - η i * u a) / Real.sqrt (1 - (η i) ^ 2) * u a) =
                (∑ a : Fin d, (ui i a * u a - η i * (u a) ^ 2)) / Real.sqrt (1 - (η i) ^ 2) := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => by ring
            rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hu_norm]
            have : (∑ a : Fin d, ui i a * u a) = η i := rfl
            rw [this]; simp
          have hz_ip : ∀ i l : Fin LongB.card, i ≠ l →
              |∑ a : Fin d, z i a * z l a| ≤ zubCp Aval Sval := by
            intro i l hil
            let vi := (eLong i).val; let vl := (eLong l).val
            have hvi_f := Finset.mem_filter.mp (eLong i).property
            have hvl_f := Finset.mem_filter.mp (eLong l).property
            have hvi := hRC_mem vi hvi_f.1; have hvl := hRC_mem vl hvl_f.1
            have hne : vi ≠ vl := fun h => hil (eLong.injective (Subtype.ext h))
            have hneneg : vi ≠ -vl := fun h => isPosRep_not_neg hvl.2.2.2.2 (h ▸ hvi.2.2.2.2)
            have hip := hcoset_ip vi vl (hvi.2.2.2.1.trans hvl.2.2.2.1.symm) hne hneneg
            have hri_pos : 0 < Real.sqrt (ysq vi) := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hvi.2.1)
            have hrl_pos : 0 < Real.sqrt (ysq vl) := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hvl.2.1)
            have hui_ip : |∑ a : Fin d, ui i a * ui l a| ≤ zubC Sval := by
              have hsum_eq : (∑ a : Fin d, ui i a * ui l a) =
                  (∑ a : Fin d, y vi a * y vl a) / (Real.sqrt (ysq vi) * Real.sqrt (ysq vl)) := by
                dsimp only [ui, vi, vl]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => by ring
              rw [hsum_eq, abs_div, abs_of_pos (mul_pos hri_pos hrl_pos)]
              have hstep1 : |∑ a : Fin d, y vi a * y vl a| / (Real.sqrt (ysq vi) * Real.sqrt (ysq vl)) ≤
                  ((Real.sqrt (ysq vi)) ^ 2 + (Real.sqrt (ysq vl)) ^ 2 - 4) /
                    (2 * Real.sqrt (ysq vi) * Real.sqrt (ysq vl)) := by
                rw [Real.sq_sqrt (le_trans zero_le_one hvi.2.1), Real.sq_sqrt (le_trans zero_le_one hvl.2.1)]
                rw [div_le_div_iff₀ (mul_pos hri_pos hrl_pos) (by positivity)]
                have hm := mul_pos hri_pos hrl_pos
                nlinarith only [hip, hm]
              have hstep2 := cosBound_mono hri_pos hrl_pos
                (Real.sqrt_le_sqrt hvi_f.2.2.le) (Real.sqrt_le_sqrt hvl_f.2.2.le)
                (by rw [Real.sq_sqrt hS_pos.le]; exact hS_lt4.le)
                (by rw [Real.sq_sqrt hS_pos.le]; exact hS_lt4.le)
              have hF_eq : ((Real.sqrt Sval) ^ 2 + (Real.sqrt Sval) ^ 2 - 4) /
                  (2 * Real.sqrt Sval * Real.sqrt Sval) = zubC Sval := by
                rw [Real.sq_sqrt hS_pos.le]
                have hmul : 2 * Real.sqrt Sval * Real.sqrt Sval = 2 * Sval := by
                  rw [mul_assoc, Real.mul_self_sqrt hS_pos.le]
                rw [hmul]; dsimp only [zubC]; field_simp [hS_pos.ne']; ring
              exact (hstep1.trans hstep2).trans_eq hF_eq
            have hzip_eq : (∑ a : Fin d, z i a * z l a) =
                ((∑ a : Fin d, ui i a * ui l a) - η i * η l) /
                  (Real.sqrt (1 - (η i) ^ 2) * Real.sqrt (1 - (η l) ^ 2)) := by
              dsimp only [z]
              have h1 : (∑ a : Fin d, (ui i a - η i * u a) / Real.sqrt (1 - (η i) ^ 2) *
                  ((ui l a - η l * u a) / Real.sqrt (1 - (η l) ^ 2))) =
                  (∑ a : Fin d, (ui i a - η i * u a) * (ui l a - η l * u a)) /
                    (Real.sqrt (1 - (η i) ^ 2) * Real.sqrt (1 - (η l) ^ 2)) := by
                rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => by ring
              rw [h1]; congr 1
              have hpt : ∀ a : Fin d,
                  (ui i a - η i * u a) * (ui l a - η l * u a) =
                    ui i a * ui l a - η i * (ui l a * u a) - η l * (ui i a * u a) +
                      (η i * η l) * (u a) ^ 2 := fun a => by ring
              have h2 : (∑ a : Fin d, (ui i a - η i * u a) * (ui l a - η l * u a)) =
                  (∑ a : Fin d, ui i a * ui l a) - η i * (∑ a : Fin d, ui l a * u a) -
                    η l * (∑ a : Fin d, ui i a * u a) + (η i * η l) * (∑ a : Fin d, (u a) ^ 2) := by
                simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
              rw [h2, hu_norm]
              change (∑ a : Fin d, ui i a * ui l a) - η i * η l - η l * η i + (η i * η l) * 1 =
                (∑ a : Fin d, ui i a * ui l a) - η i * η l; ring
            have hden_pos : 0 < Real.sqrt (1 - (η i) ^ 2) * Real.sqrt (1 - (η l) ^ 2) :=
              mul_pos (Real.sqrt_pos.mpr (h1mη_pos i)) (Real.sqrt_pos.mpr (h1mη_pos l))
            rw [hzip_eq, abs_div, abs_of_pos hden_pos]
            have hnum_le : |(∑ a : Fin d, ui i a * ui l a) - η i * η l| ≤ zubC Sval + ca ^ 2 := by
              calc
                |(∑ a : Fin d, ui i a * ui l a) - η i * η l|
                    ≤ |∑ a : Fin d, ui i a * ui l a| + |η i * η l| := abs_sub _ _
                _ = |∑ a : Fin d, ui i a * ui l a| + |η i| * |η l| := by rw [abs_mul]
                _ ≤ zubC Sval + ca * ca :=
                      add_le_add hui_ip (mul_le_mul (hη_le i) (hη_le l) (abs_nonneg _) hca_pos.le)
                _ = zubC Sval + ca ^ 2 := by ring
            have hden_ge : 1 - ca ^ 2 ≤ Real.sqrt (1 - (η i) ^ 2) * Real.sqrt (1 - (η l) ^ 2) := by
              have hle_i : 1 - ca ^ 2 ≤ 1 - (η i) ^ 2 := by
                have h := hη_le i; have ha := abs_nonneg (η i); rw [← sq_abs (η i)]; nlinarith only [h, ha]
              have hle_l : 1 - ca ^ 2 ≤ 1 - (η l) ^ 2 := by
                have h := hη_le l; have ha := abs_nonneg (η l); rw [← sq_abs (η l)]; nlinarith only [h, ha]
              calc
                1 - ca ^ 2 = Real.sqrt (1 - ca ^ 2) * Real.sqrt (1 - ca ^ 2) :=
                  (Real.mul_self_sqrt h1mca2.le).symm
                _ ≤ Real.sqrt (1 - (η i) ^ 2) * Real.sqrt (1 - (η l) ^ 2) :=
                  mul_le_mul (Real.sqrt_le_sqrt hle_i) (Real.sqrt_le_sqrt hle_l)
                    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            dsimp only [zubCp]; rw [← hca_sq]
            calc
              |(∑ a : Fin d, ui i a * ui l a) - η i * η l| /
                  (Real.sqrt (1 - (η i) ^ 2) * Real.sqrt (1 - (η l) ^ 2))
                  ≤ (zubC Sval + ca ^ 2) /
                      (Real.sqrt (1 - (η i) ^ 2) * Real.sqrt (1 - (η l) ^ 2)) :=
                    div_le_div_of_nonneg_right hnum_le hden_pos.le
              _ ≤ (zubC Sval + ca ^ 2) / (1 - ca ^ 2) :=
                    div_le_div_of_nonneg_left (add_nonneg hcS_nn (sq_nonneg _)) h1mca2 hden_ge
          exact Nat.le_floor (ortho_welch_card_le hd u z hcp_nn hcp_lt hu_norm hz_norm hz_ortho hz_ip)
        · exact hle_Bm1
      rw [hbonus_eq]
      refine hRC_sum_le.trans ?_
      rw [hsplit_short_long, hshort_eq, sum_by_parts_tail hJM.le]
      have hj_eq : (⟨jF.val, by omega⟩ : Fin M) = j := Fin.ext rfl
      refine (add_le_add (le_refl (g j)) (Finset.sum_le_sum fun b _ => ?_)).trans (hj_eq ▸ hκShort_le jF)
      split_ifs with hbJ
      · rw [hN_card b hbJ]
        refine mul_le_mul_of_nonneg_left ?_ (hg_diff_nn b hbJ)
        exact_mod_cast hcard_A b hbJ
      · exact le_rfl
  -- Step 5: Sum over all nonzero parity classes and bound global short-shell bonus via Delsarte + Abel summation
  let NonzeroPar : Finset (Fin d → Bool) := Finset.univ.erase (fun _ => false)
  have hmaps_Fset : ∀ v ∈ Fset, parity v ∈ NonzeroPar := by
    intro v hv
    rcases (hmem_Fset v).mp hv with ⟨hv0, hvlt⟩
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro hp0; have h4 := hysq_even_ge_four v hv0 hp0; linarith only [h4, hvlt, hEM_lt]
  have hcard_par : NonzeroPar.card = 2 ^ d - 1 := by
    simp [NonzeroPar, Finset.card_erase_of_mem, Fintype.card_pi]
  let RCall : Finset (Fin d → ℤ) := Fset.filter isPosRep
  have hRCall_mem : ∀ v ∈ RCall, v ≠ 0 ∧ 1 ≤ ysq v ∧ ysq v < EM ∧ isPosRep v := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvF, hvpos⟩
    rcases (hmem_Fset v).mp hvF with ⟨hv0, hvlt⟩
    exact ⟨hv0, hysq_ge_one v hv0, hvlt, hvpos⟩
  -- Global antipodal Delsarte + parity-injection bound on each cumulative short shell `RCall.filter (ysq · < E_{j+1})`
  have hshort_cap_all : ∀ j : Fin J,
      (RCall.filter (fun v => ysq v < E ⟨j.val + 1, by omega⟩)).card ≤ shortCaps j := by
    intro j
    let Sub : Finset (Fin d → ℤ) := RCall.filter (fun v => ysq v < E ⟨j.val + 1, by omega⟩)
    let Ej : ℝ := E ⟨j.val + 1, by omega⟩
    have hEj_le2 : Ej ≤ 2 := by
      rw [← hEJ]
      exact hE_mono.monotone (show (⟨j.val + 1, by omega⟩ : Fin (M + 1)) ≤ ⟨J, by omega⟩ by
        change j.val + 1 ≤ J; omega)
    have hcard_le_par : Sub.card ≤ 2 ^ d - 1 := by
      rw [← hcard_par]
      refine Finset.card_le_card_of_injOn parity (fun v hv => hmaps_Fset v (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1) ?_
      intro v₁ hv₁ v₂ hv₂ hpar
      by_contra hne
      have h1_f := Finset.mem_filter.mp (Finset.mem_coe.mp hv₁)
      have h2_f := Finset.mem_filter.mp (Finset.mem_coe.mp hv₂)
      have hm1 := hRCall_mem v₁ h1_f.1
      have hm2 := hRCall_mem v₂ h2_f.1
      have hneneg : v₁ ≠ -v₂ := fun h => isPosRep_not_neg hm2.2.2.2 (h ▸ hm1.2.2.2)
      have hip := hcoset_ip v₁ v₂ hpar hne hneneg
      have hlt1 : ysq v₁ < 2 := lt_of_lt_of_le h1_f.2 hEj_le2
      have hlt2 : ysq v₂ < 2 := lt_of_lt_of_le h2_f.2 hEj_le2
      have habs := abs_nonneg (∑ i : Fin d, y v₁ i * y v₂ i)
      linarith only [hip, hlt1, hlt2, habs]
    let eSub : Fin Sub.card ≃ Sub := (Fintype.equivFinOfCardEq (Fintype.card_coe Sub)).symm
    let u : Fin Sub.card → Fin d → ℝ := fun i a => y (eSub i).val a / Real.sqrt (ysq (eSub i).val)
    have hu_norm : ∀ i : Fin Sub.card, ∑ a : Fin d, (u i a) ^ 2 = 1 := by
      intro i
      have hi := hRCall_mem (eSub i).val (Finset.mem_filter.mp (eSub i).property).1
      have hpos : 0 < ysq (eSub i).val := lt_of_lt_of_le zero_lt_one hi.2.1
      dsimp only [u]; simp only [div_pow, Real.sq_sqrt hpos.le, ← Finset.sum_div]; exact div_self hpos.ne'
    have hu_ip : ∀ i l : Fin Sub.card, i ≠ l →
        (∑ a : Fin d, u i a * u l a) ^ 2 ≤ (1 - 1 / (2 * Ej)) ^ 2 := by
      intro i l hil
      let vi := (eSub i).val; let vl := (eSub l).val
      have hvi_f := Finset.mem_filter.mp (eSub i).property
      have hvl_f := Finset.mem_filter.mp (eSub l).property
      have hvi := hRCall_mem vi hvi_f.1; have hvl := hRCall_mem vl hvl_f.1
      have hne : vi ≠ vl := fun h => hil (eSub.injective (Subtype.ext h))
      have hneneg : vi ≠ -vl := fun h => isPosRep_not_neg hvl.2.2.2 (h ▸ hvi.2.2.2)
      have hip := hlat_ip vi vl hne hneneg
      have hri_pos : 0 < Real.sqrt (ysq vi) := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hvi.2.1)
      have hrl_pos : 0 < Real.sqrt (ysq vl) := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hvl.2.1)
      have hsum_eq : (∑ a : Fin d, u i a * u l a) =
          (∑ a : Fin d, y vi a * y vl a) / (Real.sqrt (ysq vi) * Real.sqrt (ysq vl)) := by
        dsimp only [u, vi, vl]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => by ring
      have habs_le : |∑ a : Fin d, u i a * u l a| ≤ 1 - 1 / (2 * Ej) := by
        rw [hsum_eq, abs_div, abs_of_pos (mul_pos hri_pos hrl_pos)]
        have hstep1 : |∑ a : Fin d, y vi a * y vl a| / (Real.sqrt (ysq vi) * Real.sqrt (ysq vl)) ≤
            (ysq vi + ysq vl - 1) / (2 * Real.sqrt (ysq vi) * Real.sqrt (ysq vl)) := by
          rw [div_le_div_iff₀ (mul_pos hri_pos hrl_pos) (by positivity)]
          have hm := mul_pos hri_pos hrl_pos
          nlinarith only [hip, hm]
        exact hstep1.trans (angular_sep_shell hvi.2.1 hvi_f.2.le hvl.2.1 hvl_f.2.le hEj_le2)
      rw [← sq_abs (∑ a : Fin d, u i a * u l a)]
      have ha := abs_nonneg (∑ a : Fin d, u i a * u l a)
      nlinarith only [habs_le, ha]
    exact hshortCap j Sub.card u hu_norm hu_ip hcard_le_par
  -- Evaluate global `∑ v ∈ RCall, shortBonus v` via Abel summation over `Fin J`
  let ShortBin : Fin J → Finset (Fin d → ℤ) := fun j =>
    RCall.filter (fun v => E ⟨j.val, by omega⟩ ≤ ysq v ∧ ysq v < E ⟨j.val + 1, by omega⟩)
  have hShortBin_disj : ∀ (Sidx : Finset (Fin J)), Set.PairwiseDisjoint (↑Sidx) ShortBin := by
    intro Sidx j₁ _ j₂ _ hne
    change Disjoint (ShortBin j₁) (ShortBin j₂)
    rw [Finset.disjoint_left]; intro v hv₁ hv₂
    rcases (Finset.mem_filter.mp hv₁).2 with ⟨hlo₁, hhi₁⟩
    rcases (Finset.mem_filter.mp hv₂).2 with ⟨hlo₂, hhi₂⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : E ⟨j₁.val + 1, by omega⟩ ≤ E ⟨j₂.val, by omega⟩ :=
        hE_mono.monotone (show (⟨j₁.val + 1, by omega⟩ : Fin (M + 1)) ≤ ⟨j₂.val, by omega⟩ by
          change j₁.val + 1 ≤ j₂.val; exact hlt)
      linarith only [hhi₁, hlo₂, this]
    · have : E ⟨j₂.val + 1, by omega⟩ ≤ E ⟨j₁.val, by omega⟩ :=
        hE_mono.monotone (show (⟨j₂.val + 1, by omega⟩ : Fin (M + 1)) ≤ ⟨j₁.val, by omega⟩ by
          change j₂.val + 1 ≤ j₁.val; exact hgt)
      linarith only [hhi₂, hlo₁, this]
  have hShortCum_card : ∀ j : Fin J,
      (∑ l : Fin J, if l.val ≤ j.val then ((ShortBin l).card : ℝ) else 0) =
        ((RCall.filter (fun v => ysq v < E ⟨j.val + 1, by omega⟩)).card : ℝ) := by
    intro j
    let idxSet : Finset (Fin J) := Finset.univ.filter (fun l : Fin J => l.val ≤ j.val)
    have hset_eq : RCall.filter (fun v => ysq v < E ⟨j.val + 1, by omega⟩) = idxSet.biUnion ShortBin := by
      ext v; simp only [Finset.mem_filter, Finset.mem_biUnion, idxSet, Finset.mem_univ, true_and, ShortBin]
      constructor
      · rintro ⟨hv, hhi⟩; have hm := hRCall_mem v hv
        obtain ⟨b, hlo_b, hhi_b⟩ := exists_bin_of_Ico E hE_mono (by rw [hE0]; exact hm.2.1) hm.2.2.1
        have hbj : b.val ≤ j.val := by
          by_contra hgt
          have : E ⟨j.val + 1, by omega⟩ ≤ E b.castSucc :=
            hE_mono.monotone (show (⟨j.val + 1, by omega⟩ : Fin (M + 1)) ≤ b.castSucc by
              change j.val + 1 ≤ b.val; omega)
          linarith only [hhi, hlo_b, this]
        exact ⟨⟨b.val, by omega⟩, hbj, hv, hlo_b, hhi_b⟩
      · rintro ⟨l, hlj, hv, _, hhi_l⟩
        have : E ⟨l.val + 1, by omega⟩ ≤ E ⟨j.val + 1, by omega⟩ :=
          hE_mono.monotone (show (⟨l.val + 1, by omega⟩ : Fin (M + 1)) ≤ ⟨j.val + 1, by omega⟩ by
            change l.val + 1 ≤ j.val + 1; omega)
        exact ⟨hv, lt_of_lt_of_le hhi_l this⟩
    rw [hset_eq, Finset.card_biUnion (hShortBin_disj idxSet), Nat.cast_sum, Finset.sum_filter]
  have hGlobalBonus_le :
      (∑ v ∈ RCall, shortBonus v) ≤
        ∑ j : Fin J, (Δ j - Zubrilina.gExt Δ (j.val + 1)) * (shortCaps j : ℝ) := by
    have hswap : (∑ v ∈ RCall, shortBonus v) = ∑ j : Fin J, Δ j * ((ShortBin j).card : ℝ) := by
      dsimp only [shortBonus]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter]
      simp [ShortBin, mul_comm]
    rw [hswap, sum_by_parts_short]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hShortCum_card j]
    refine mul_le_mul_of_nonneg_left ?_ (hΔ_diff_nn j)
    exact_mod_cast hshort_cap_all j
  have hFset_le : (∑ v ∈ Fset, hfun v) ≤ 2 * totalBonus := by
    have hFset_par : (∑ v ∈ Fset, hfun v) =
        ∑ p ∈ NonzeroPar, ∑ v ∈ Fset.filter (fun v => parity v = p), hfun v :=
      (Finset.sum_fiberwise_of_maps_to hmaps_Fset hfun).symm
    have hRCall_par :
        (∑ p ∈ NonzeroPar, ∑ v ∈ (Fset.filter (fun v => parity v = p)).filter isPosRep, shortBonus v) =
          ∑ v ∈ RCall, shortBonus v := by
      have hfilt : ∀ p : Fin d → Bool,
          (Fset.filter (fun v => parity v = p)).filter isPosRep =
            RCall.filter (fun v => parity v = p) := by
        intro p; ext v; simp only [RCall, Finset.mem_filter]; tauto
      simp_rw [hfilt]
      exact Finset.sum_fiberwise_of_maps_to
        (fun v hv => hmaps_Fset v (Finset.mem_filter.mp hv).1) shortBonus
    rw [hFset_par]
    calc
      (∑ p ∈ NonzeroPar, ∑ v ∈ Fset.filter (fun v => parity v = p), hfun v)
          ≤ ∑ p ∈ NonzeroPar,
              (2 * (κEmpty + ∑ v ∈ (Fset.filter (fun v => parity v = p)).filter isPosRep, shortBonus v)) :=
            Finset.sum_le_sum fun p hp => hcoset_bound p (Finset.mem_erase.mp hp).1
      _ = 2 * ((NonzeroPar.card : ℝ) * κEmpty +
            ∑ p ∈ NonzeroPar, ∑ v ∈ (Fset.filter (fun v => parity v = p)).filter isPosRep, shortBonus v) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = 2 * (((2 ^ d - 1 : Nat) : ℝ) * κEmpty + ∑ v ∈ RCall, shortBonus v) := by
            rw [hcard_par, hRCall_par]
      _ ≤ 2 * totalBonus := by
            dsimp only [totalBonus]; linarith only [hGlobalBonus_le]
  -- Step 6: Upper-bound primal sum, lower-bound dual sum, and derive contradiction
  have hLHS_le : (∑' v : Fin d → ℤ, hfun v) ≤ Peff := by
    let hmaj : (Fin d → ℤ) → ℝ := fun v =>
      if v = 0 then P 0 else if v ∈ Fset then hfun v else 0
    have h0_eq : hfun 0 = P 0 := by dsimp only [hfun]; simp [primalSq]
    have hle_ind : ∀ v : Fin d → ℤ, hfun v ≤ hmaj v := by
      intro v; dsimp only [hmaj]
      split_ifs with hv0 hvF
      · subst hv0; exact h0_eq.le
      · exact le_rfl
      · rw [hhfun_eq]
        have hge : EM ≤ ysq v := by
          by_contra hlt; push Not at hlt; exact hvF ((hmem_Fset v).mpr ⟨hv0, hlt⟩)
        exact mul_nonpos_of_nonpos_of_nonneg
          (hP_tail (τ0 * ysq v) (mul_le_mul_of_nonneg_left hge hτ0.le))
          (Real.exp_pos _).le
    have hsum_maj : Summable hmaj := by
      refine summable_of_ne_finset_zero (s := insert 0 Fset) fun v hv => ?_
      simp only [Finset.mem_insert, not_or] at hv; simp [hmaj, hv.1, hv.2]
    have htsum_maj : (∑' v : Fin d → ℤ, hmaj v) = P 0 + ∑ v ∈ Fset, hfun v := by
      rw [tsum_eq_sum (s := insert 0 Fset) fun v hv => by
        simp only [Finset.mem_insert, not_or] at hv; simp [hmaj, hv.1, hv.2]]
      have h0notF : (0 : Fin d → ℤ) ∉ Fset := fun h => ((hmem_Fset 0).mp h).1 rfl
      rw [Finset.sum_insert h0notF]
      congr 1
      · simp [hmaj]
      · refine Finset.sum_congr rfl fun v hv => ?_
        have hne : v ≠ 0 := ((hmem_Fset v).mp hv).1
        simp [hmaj, hne, hv]
    calc
      (∑' v : Fin d → ℤ, hfun v) ≤ ∑' v : Fin d → ℤ, hmaj v :=
        hsumP.tsum_le_tsum hle_ind hsum_maj
      _ = P 0 + ∑ v ∈ Fset, hfun v := htsum_maj
      _ ≤ Peff := by dsimp only [Peff]; linarith only [hFset_le]
  have hRHS_ge : (1 / (∏ i : Fin d, Rs i i)) * Q 0 ≤
      (1 / (∏ i : Fin d, Rs i i)) *
        (∑' w : Fin d → ℤ, Q (2 * Real.pi * dualSq Rs w 0) * Real.exp (-Real.pi * dualSq Rs w 0)) := by
    have hdetRs : 0 < ∏ i : Fin d, Rs i i := Finset.prod_pos fun i _ => hRs_pos i
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hdual0 : dualSq Rs 0 0 = 0 := by simp [dualSq, dualCoord_zero]
    have hge_ind : ∀ w : Fin d → ℤ,
        (if w = 0 then Q 0 else 0) ≤
          Q (2 * Real.pi * dualSq Rs w 0) * Real.exp (-Real.pi * dualSq Rs w 0) := by
      intro w
      split_ifs with hw
      · subst hw; simp [hdual0]
      · refine mul_nonneg (hQ_ge _ ?_) (Real.exp_pos _).le
        have : 0 ≤ dualSq Rs w 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        positivity
    have hsum_ind : Summable (fun w : Fin d → ℤ => if w = 0 then Q 0 else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun w hw => if_neg (Finset.notMem_singleton.mp hw)
    calc Q 0 = ∑' w : Fin d → ℤ, if w = 0 then Q 0 else 0 := by simp
      _ ≤ ∑' w : Fin d → ℤ, Q (2 * Real.pi * dualSq Rs w 0) * Real.exp (-Real.pi * dualSq Rs w 0) :=
        hsum_ind.tsum_le_tsum hge_ind hsumQ
  have hdetRs_eq : (∏ i : Fin d, Rs i i) = s ^ d * ∏ i : Fin d, R i i := by
    simp [Rs, Finset.prod_mul_distrib]
  have hdetRs_pos : 0 < ∏ i : Fin d, Rs i i := Finset.prod_pos fun i _ => hRs_pos i
  have hkey : Q 0 / Peff ≤ s ^ d * ∏ i : Fin d, R i i := by
    have h1 : (1 / (∏ i : Fin d, Rs i i)) * Q 0 ≤ Peff := hRHS_ge.trans (hPQ_eq ▸ hLHS_le)
    rw [hdetRs_eq] at h1 hdetRs_pos
    rw [div_le_iff₀ hPeff_pos]
    rw [one_div_mul_eq_div, div_le_iff₀ hdetRs_pos] at h1
    linarith only [h1]
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hpow_le : (Q 0 / Peff) ^ ((2 : ℝ) / (d : ℝ)) ≤
      (s ^ d * ∏ i : Fin d, R i i) ^ ((2 : ℝ) / (d : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hkey (by positivity)
  have hrhs_simp : (s ^ d * ∏ i : Fin d, R i i) ^ ((2 : ℝ) / (d : ℝ)) =
      s ^ 2 * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
    rw [Real.mul_rpow (pow_nonneg hs_pos.le d) hdet_pos.le]
    congr 1
    · rw [← Real.rpow_natCast s d, ← Real.rpow_mul hs_pos.le]
      have : (d : ℝ) * (2 / (d : ℝ)) = 2 := by field_simp [hd_posR.ne']
      rw [this]; norm_cast
    · have hprod2 : (∏ i : Fin d, R i i ^ 2) = (∏ i : Fin d, R i i) ^ 2 := by rw [Finset.prod_pow]
      rw [hprod2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hdet_pos.le]
      congr 1; ring
  rw [hrhs_simp, hs_sq] at hpow_le
  have hinv_eq : ((Q 0 / Peff) ^ ((2 : ℝ) / (d : ℝ)))⁻¹ = (Peff / Q 0) ^ ((2 : ℝ) / (d : ℝ)) := by
    rw [← Real.inv_rpow (by positivity), inv_div]
  have hle_Bnd : primalSq R v0 0 ≤ Bnd := by
    dsimp only [Bnd]
    have hq_pos : 0 < (Q 0 / Peff) ^ ((2 : ℝ) / (d : ℝ)) :=
      Real.rpow_pos_of_pos (div_pos hQ0 hPeff_pos) _
    have h1 : (Q 0 / Peff) ^ ((2 : ℝ) / (d : ℝ)) * primalSq R v0 0 ≤
        (τ0 / (2 * Real.pi)) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hpow_le hv0_pos.le
      have hrw : τ0 / (2 * Real.pi * primalSq R v0 0) *
          (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) * primalSq R v0 0 =
          (τ0 / (2 * Real.pi)) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
        field_simp [Real.pi_pos.ne', hv0_pos.ne']
      linarith only [hmul, hrw]
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hq_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul, hinv_eq] at h2
    linarith only [h2]
  linarith only [hle_Bnd, hv0_gt]

end HermiteSVP.Bkz.JointDZ
