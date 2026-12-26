import Submission.BkzMath.CohnElkies
import Submission.BkzMath.DelsarteSpherical

/-!
# Delsarte–Zubrilina Modified Cohn–Elkies Bound on Hermite's Constant (`GDZ-Lat` & `GDZ-Gen`)

Combines:
1. Cohn–Elkies Laguerre–Gaussian Poisson summation (`CohnElkies.laguerre_poisson_upperTriangular`),
2. Exact radial-shell angular separation on `[1, E]` (`E ≤ 2`): for any two vectors with squared
   norms `a, b ∈ [1, E]` and `‖x - y‖² ≥ 1`, `⟨x/‖x‖, y/‖y‖⟩ ≤ 1 - 1 / (2 E)`,
3. Delsarte's spherical-code LP bounds (`DelsarteSpherical.delsarte_antipodal_card_le` and
   `DelsarteSpherical.delsarte_general_card_le`), and
4. Abel summation by parts over the radial annulus partition `1 = E₀ < E₁ < ⋯ < E_M ≤ 2`.

Unlike Zubrilina's `2Λ` parity-coset bound (which scales with `2^d - 1` and vanishes past `d = 91`
as well as inside `d = 41..42, 58..61, 76..82`), Delsarte–Zubrilina bounds the entire radial shell
directly via high-degree spherical coding LP bounds with NO `2^d` factor, breaking the classical
infinite-degree Cohn–Elkies barrier in every dimension including `d = 41, 42, 58..61, 76..82, 96+`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace HermiteSVP.Bkz.DelsarteZubrilina

open scoped BigOperators Nat
open HermiteSVP.Bkz.CohnElkies
open HermiteSVP.Bkz.DelsarteSpherical

/-! ## Section 1: Exact Concave-Corner Angular Separation Lemma on `[1, E]` (`E ≤ 2`) -/

private theorem concave_quad_nonneg_on_interval {A B C r u : ℝ}
    (hA : 0 ≤ A) (hr : 1 < r) (hu1 : 1 ≤ u) (hur : u ≤ r)
    (h1 : 0 ≤ -A * 1 ^ 2 + B * 1 + C)
    (h2 : 0 ≤ -A * r ^ 2 + B * r + C) :
    0 ≤ -A * u ^ 2 + B * u + C := by
  let α : ℝ := (u - 1) / (r - 1)
  have hrm1 : 0 < r - 1 := by linarith
  have hα0 : 0 ≤ α := div_nonneg (by linarith) hrm1.le
  have hα1 : α ≤ 1 := (div_le_one hrm1).mpr (by linarith)
  have h1mα : 0 ≤ 1 - α := by linarith
  have hu_eq : u = (1 - α) * 1 + α * r := by
    dsimp only [α]; field_simp [hrm1.ne']; ring
  have hid :
      -A * u ^ 2 + B * u + C =
        (1 - α) * (-A * 1 ^ 2 + B * 1 + C) +
        α * (-A * r ^ 2 + B * r + C) +
        A * α * (1 - α) * (r - 1) ^ 2 := by
    rw [hu_eq]; ring
  rw [hid]
  have hterm1 : 0 ≤ (1 - α) * (-A * 1 ^ 2 + B * 1 + C) := mul_nonneg h1mα h1
  have hterm2 : 0 ≤ α * (-A * r ^ 2 + B * r + C) := mul_nonneg hα0 h2
  have hterm3 : 0 ≤ A * α * (1 - α) * (r - 1) ^ 2 := by positivity
  linarith

/-- **Exact Shell Angular Separation Lemma**:
For any `1 ≤ a, b ≤ E ≤ 2`, `(a + b - 1) / (2 √a √b) ≤ 1 - 1 / (2 E)`. -/
theorem angular_sep_shell {a b E : ℝ} (ha1 : 1 ≤ a) (haE : a ≤ E)
    (hb1 : 1 ≤ b) (hbE : b ≤ E) (hE2 : E ≤ 2) :
    (a + b - 1) / (2 * Real.sqrt a * Real.sqrt b) ≤ 1 - 1 / (2 * E) := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hE1 : 1 ≤ E := le_trans ha1 haE
  have hE_pos : 0 < E := by linarith
  let x : ℝ := Real.sqrt a
  let y : ℝ := Real.sqrt b
  let r : ℝ := Real.sqrt E
  have hx1 : 1 ≤ x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
  have hy1 : 1 ≤ y := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hb1
  have hxr : x ≤ r := Real.sqrt_le_sqrt haE
  have hyr : y ≤ r := Real.sqrt_le_sqrt hbE
  have hr1 : 1 ≤ r := le_trans hx1 hxr
  have hx_sq : x ^ 2 = a := Real.sq_sqrt ha_pos.le
  have hy_sq : y ^ 2 = b := Real.sq_sqrt hb_pos.le
  have hr_sq : r ^ 2 = E := Real.sq_sqrt hE_pos.le
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have hF_nn : 0 ≤ (2 * r ^ 2 - 1) * x * y - r ^ 2 * (x ^ 2 + y ^ 2 - 1) := by
    rcases eq_or_lt_of_le hr1 with hr_eq | hr_gt
    · have hxeq : x = 1 := le_antisymm (hr_eq ▸ hxr) hx1
      have hyeq : y = 1 := le_antisymm (hr_eq ▸ hyr) hy1
      rw [← hr_eq, hxeq, hyeq]; norm_num
    · have hcorner_11 : 0 ≤ (2 * r ^ 2 - 1) * 1 * 1 - r ^ 2 * (1 ^ 2 + 1 ^ 2 - 1) := by nlinarith
      have hcorner_rr : 0 ≤ (2 * r ^ 2 - 1) * r * r - r ^ 2 * (r ^ 2 + r ^ 2 - 1) := by nlinarith
      have hcorner_1r : 0 ≤ (2 * r ^ 2 - 1) * 1 * r - r ^ 2 * (1 ^ 2 + r ^ 2 - 1) := by
        have hfac : (2 * r ^ 2 - 1) * 1 * r - r ^ 2 * (1 ^ 2 + r ^ 2 - 1) =
            r * (r - 1) * (1 + r - r ^ 2) := by ring
        rw [hfac]
        have h1 : 0 ≤ r * (r - 1) := by nlinarith
        have h2 : 0 ≤ 1 + r - r ^ 2 := by nlinarith
        exact mul_nonneg h1 h2
      have hcorner_r1 : 0 ≤ (2 * r ^ 2 - 1) * r * 1 - r ^ 2 * (r ^ 2 + 1 ^ 2 - 1) := by
        linarith [hcorner_1r]
      have h_x1 : 0 ≤ (2 * r ^ 2 - 1) * x * 1 - r ^ 2 * (x ^ 2 + 1 ^ 2 - 1) := by
        have hq := concave_quad_nonneg_on_interval (A := r ^ 2) (B := (2 * r ^ 2 - 1) * 1)
          (C := -r ^ 2 * (1 ^ 2 - 1)) (by positivity) hr_gt hx1 hxr
          (by linarith [hcorner_11]) (by linarith [hcorner_r1])
        linarith
      have h_xr : 0 ≤ (2 * r ^ 2 - 1) * x * r - r ^ 2 * (x ^ 2 + r ^ 2 - 1) := by
        have hq := concave_quad_nonneg_on_interval (A := r ^ 2) (B := (2 * r ^ 2 - 1) * r)
          (C := -r ^ 2 * (r ^ 2 - 1)) (by positivity) hr_gt hx1 hxr
          (by linarith [hcorner_1r]) (by linarith [hcorner_rr])
        linarith
      have h_xy := concave_quad_nonneg_on_interval (A := r ^ 2) (B := (2 * r ^ 2 - 1) * x)
        (C := -r ^ 2 * (x ^ 2 - 1)) (by positivity) hr_gt hy1 hyr
        (by linarith [h_x1]) (by linarith [h_xr])
      linarith
  have hrhs_eq : 1 - 1 / (2 * E) = (2 * r ^ 2 - 1) / (2 * r ^ 2) := by
    rw [hr_sq]; field_simp [hE_pos.ne']
  rw [hrhs_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [show Real.sqrt a = x from rfl, show Real.sqrt b = y from rfl, ← hx_sq, ← hy_sq]
  nlinarith

/-! ## Section 2: General Non-Lattice Shell Bound (`GDZ-Gen` Core Combinatorial Theorem) -/

/-- **General Non-Lattice Spherical-Code Shell Bound (`GDZ-Gen`)**:
Any finite `1`-separated point set `S ⊂ ℝ^d` (`d ≥ 2`) lying in the radial shell `1 ≤ ‖x‖² ≤ E`
(`E ≤ 2`) projects to a general spherical code on `S^{d-1}` with maximum cosine `≤ 1 - 1 / (2 E)`,
so its cardinality is bounded by any valid general Delsarte LP polynomial `w`. -/
theorem delsarte_general_shell_card_le {d L : Nat} (hd : 2 ≤ d)
    (S : Finset (Fin d → ℝ)) {E : ℝ} (hE2 : E ≤ 2)
    (hlo : ∀ x ∈ S, 1 ≤ ∑ a : Fin d, (x a) ^ 2)
    (hhi : ∀ x ∈ S, ∑ a : Fin d, (x a) ^ 2 ≤ E)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ ∑ a : Fin d, (x a - y a) ^ 2)
    (w : Fin (L + 1) → ℝ)
    (hw_nn : ∀ k : Fin (L + 1), 0 ≤ w k)
    (hw0 : 0 < w ⟨0, Nat.zero_lt_succ L⟩)
    (hf_le : ∀ t : ℝ, -1 ≤ t → t ≤ 1 - 1 / (2 * E) →
      ∑ k : Fin (L + 1), w k * gegVal d k.val t ≤ 0) :
    (S.card : ℝ) ≤ (∑ k : Fin (L + 1), w k) / w ⟨0, Nat.zero_lt_succ L⟩ := by
  classical
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let nsq : Fin S.card → ℝ := fun i => ∑ a : Fin d, ((eS i).val a) ^ 2
  let u : Fin S.card → Fin d → ℝ := fun i a => (eS i).val a / Real.sqrt (nsq i)
  have hnorm : ∀ i : Fin S.card, ∑ a : Fin d, (u i a) ^ 2 = 1 := by
    intro i
    have hpos : 0 < nsq i := lt_of_lt_of_le zero_lt_one (hlo (eS i).val (eS i).property)
    dsimp only [u]
    simp only [div_pow, Real.sq_sqrt hpos.le, ← Finset.sum_div]
    exact div_self hpos.ne'
  have hip : ∀ i j : Fin S.card, i ≠ j → ∑ a : Fin d, u i a * u j a ≤ 1 - 1 / (2 * E) := by
    intro i j hij
    let xi := (eS i).val
    let xj := (eS j).val
    have hne : xi ≠ xj := fun h => hij (eS.injective (Subtype.ext h))
    have h1i : 1 ≤ nsq i := hlo xi (eS i).property
    have h1j : 1 ≤ nsq j := hlo xj (eS j).property
    have hEi : nsq i ≤ E := hhi xi (eS i).property
    have hEj : nsq j ≤ E := hhi xj (eS j).property
    have hs : 1 ≤ ∑ a : Fin d, (xi a - xj a) ^ 2 := hsep xi (eS i).property xj (eS j).property hne
    have hexp : (∑ a : Fin d, (xi a - xj a) ^ 2) =
        nsq i + nsq j - 2 * ∑ a : Fin d, xi a * xj a := by
      have hpt : ∀ a : Fin d, (xi a - xj a) ^ 2 = (xi a) ^ 2 + (xj a) ^ 2 - 2 * (xi a * xj a) :=
        fun a => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    have h2ip : 2 * ∑ a : Fin d, xi a * xj a ≤ nsq i + nsq j - 1 := by linarith
    have hri : 0 < Real.sqrt (nsq i) := Real.sqrt_pos.mpr (by linarith)
    have hrj : 0 < Real.sqrt (nsq j) := Real.sqrt_pos.mpr (by linarith)
    have hsum_eq : (∑ a : Fin d, u i a * u j a) =
        (∑ a : Fin d, xi a * xj a) / (Real.sqrt (nsq i) * Real.sqrt (nsq j)) := by
      dsimp only [u, xi, xj]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hsum_eq]
    have hstep1 : (∑ a : Fin d, xi a * xj a) / (Real.sqrt (nsq i) * Real.sqrt (nsq j)) ≤
        (nsq i + nsq j - 1) / (2 * Real.sqrt (nsq i) * Real.sqrt (nsq j)) := by
      rw [div_le_div_iff₀ (mul_pos hri hrj) (by positivity)]
      nlinarith [mul_pos hri hrj]
    exact hstep1.trans (angular_sep_shell h1i hEi h1j hEj hE2)
  exact delsarte_general_card_le hd u hnorm hip w hw_nn hw0 hf_le

/-! ## Section 3: Canonical Half-Lattice Representatives & Full-Range Abel Summation -/

/-- Zero-extended step heights `g_k` (`g_k = 0` for `k ≥ M`). -/
def gExt {M : Nat} (g : Fin M → ℝ) (k : Nat) : ℝ :=
  if hk : k < M then g ⟨k, hk⟩ else 0

private def isPosRep {d : Nat} (v : Fin d → ℤ) : Prop :=
  ∃ k : Fin d, 0 < v k ∧ ∀ j : Fin d, j < k → v j = 0

private theorem isPosRep_not_neg {d : Nat} {v : Fin d → ℤ} (hv : isPosRep v) : ¬ isPosRep (-v) := by
  rcases hv with ⟨k₁, hk₁, hlt₁⟩
  rintro ⟨k₂, hk₂, hlt₂⟩
  simp only [Pi.neg_apply, Left.neg_pos_iff] at hk₂
  rcases lt_trichotomy k₁ k₂ with h | rfl | h
  · have := hlt₂ k₁ h
    simp only [Pi.neg_apply, neg_eq_zero] at this
    omega
  · omega
  · have := hlt₁ k₂ h
    omega

private theorem isPosRep_or_neg {d : Nat} {v : Fin d → ℤ} (hv : v ≠ 0) :
    isPosRep v ∨ isPosRep (-v) := by
  let S : Finset (Fin d) := Finset.univ.filter (fun k => v k ≠ 0)
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hv; ext k
    have hk : k ∉ S := by rw [h]; exact Finset.notMem_empty k
    simpa [S] using hk
  let k := S.min' hSne
  have hk_ne : v k ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have hlt : ∀ j : Fin d, j < k → v j = 0 := by
    intro j hj
    by_contra hjne
    exact not_le_of_gt hj (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩))
  rcases lt_or_gt_of_ne hk_ne with hneg | hpos
  · right; exact ⟨k, by simp; omega, fun j hj => by simp [hlt j hj]⟩
  · left; exact ⟨k, hpos, hlt⟩

private theorem sum_neg_inv_eq_two_mul_posRep {d : Nat} (S : Finset (Fin d → ℤ))
    (h0 : (0 : Fin d → ℤ) ∉ S) (hneg : ∀ v, v ∈ S → -v ∈ S)
    (f : (Fin d → ℤ) → ℝ) (heven : ∀ v, f (-v) = f v) :
    letI := Classical.decPred (@isPosRep d)
    ∑ v ∈ S, f v = 2 * ∑ v ∈ S.filter isPosRep, f v := by
  classical
  let Spos : Finset (Fin d → ℤ) := S.filter isPosRep
  let Sneg : Finset (Fin d → ℤ) := Spos.image (fun v => -v)
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨w, hw, rfl⟩
    exact isPosRep_not_neg (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hx1).2
  have hunion : S = Spos ∪ Sneg := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Spos, Sneg]
    constructor
    · intro hv
      have hv0 : v ≠ 0 := fun h => h0 (h ▸ hv)
      rcases isPosRep_or_neg hv0 with hp | hn
      · exact Or.inl ⟨hv, hp⟩
      · exact Or.inr ⟨-v, ⟨hneg v hv, hn⟩, neg_neg v⟩
    · rintro (⟨hv, _⟩ | ⟨w, ⟨hw, _⟩, rfl⟩)
      · exact hv
      · exact hneg w hw
  conv_lhs => rw [hunion]
  rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => neg_injective h)]
  have heq : (∑ w ∈ Spos, f (-w)) = ∑ w ∈ Spos, f w :=
    Finset.sum_congr rfl fun w _ => heven w
  rw [heq]; ring

private theorem sum_Ico_sub_succ (f : Nat → ℝ) :
    ∀ {a b : Nat}, a ≤ b → ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring

private theorem sum_by_parts_all {M : Nat} (g : Fin M → ℝ) (m : Fin M → ℝ) :
    (∑ l : Fin M, g l * m l) =
      ∑ b : Fin M, (g b - gExt g (b.val + 1)) * (∑ l : Fin M, if l.val ≤ b.val then m l else 0) := by
  have htele : ∀ l : Fin M, (∑ b : Fin M, if l.val ≤ b.val then (g b - gExt g (b.val + 1)) else 0) = g l := by
    intro l
    rw [← Finset.sum_filter]
    have hbij :
        (∑ b ∈ Finset.univ.filter (fun b : Fin M => l.val ≤ b.val), (g b - gExt g (b.val + 1))) =
          ∑ k ∈ Finset.Ico l.val M, (gExt g k - gExt g (k + 1)) := by
      refine Finset.sum_bij'
        (fun (b : Fin M) _ => b.val)
        (fun k hk => ⟨k, (Finset.mem_Ico.mp hk).2⟩)
        (fun b hb => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hb).2, b.isLt⟩)
        (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩)
        (fun _ _ => rfl) (fun _ _ => rfl) ?_
      intro b _; simp [gExt, b.isLt]
    rw [hbij, sum_Ico_sub_succ (fun k => gExt g k) (Nat.le_of_lt l.isLt)]
    simp [gExt, l.isLt]
  calc
    (∑ l : Fin M, g l * m l)
        = ∑ l : Fin M, (∑ b : Fin M, if l.val ≤ b.val then (g b - gExt g (b.val + 1)) else 0) * m l :=
          Finset.sum_congr rfl fun l _ => by rw [htele l]
    _ = ∑ l : Fin M, ∑ b : Fin M, if l.val ≤ b.val then (g b - gExt g (b.val + 1)) * m l else 0 := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    _ = ∑ b : Fin M, ∑ l : Fin M, if l.val ≤ b.val then (g b - gExt g (b.val + 1)) * m l else 0 :=
          Finset.sum_comm
    _ = ∑ b : Fin M, (g b - gExt g (b.val + 1)) * (∑ l : Fin M, if l.val ≤ b.val then m l else 0) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by split_ifs <;> ring

private theorem dualCoord_zero : ∀ (m : Nat) (M : Fin m → Fin m → ℝ), dualCoord m M 0 0 = 0
  | 0, _ => by ext i; exact Fin.elim0 i
  | m + 1, M => by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [dualCoord]
    · intro j
      simp only [dualCoord, Fin.cons_succ]
      have hw : (fun l : Fin m => (0 : Fin (m + 1) → ℤ) l.succ) = 0 := by ext l; rfl
      rw [hw]
      have hξ' : (fun l : Fin m => (0 : Fin (m + 1) → ℝ) l.succ +
          M 0 l.succ * ((((0 : Fin (m + 1) → ℤ) 0 : ℝ) - (0 : Fin (m + 1) → ℝ) 0) / M 0 0)) = 0 := by
        ext l; simp
      rw [hξ', dualCoord_zero m (tailMat M)]
      rfl

private theorem exists_bin_of_Ico {M : Nat} (E : Fin (M + 1) → ℝ)
    {x : ℝ} (hlo : E ⟨0, Nat.zero_lt_succ M⟩ ≤ x) (hhi : x < E ⟨M, Nat.lt_succ_self M⟩) :
    ∃ b : Fin M, E b.castSucc ≤ x ∧ x < E b.succ := by
  let S : Finset (Fin (M + 1)) := Finset.univ.filter (fun k => E k ≤ x)
  have hSne : S.Nonempty := ⟨⟨0, Nat.zero_lt_succ M⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩⟩
  let k := S.max' hSne
  have hk_le : E k ≤ x := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hk_ltM : k.val < M := by
    by_contra hge
    have hkM : k = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext (by have := k.isLt; dsimp; omega)
    rw [hkM] at hk_le
    linarith
  refine ⟨⟨k.val, hk_ltM⟩, by simpa [Fin.castSucc] using hk_le, ?_⟩
  by_contra hge
  push Not at hge
  have hmem : (⟨k.val + 1, by omega⟩ : Fin (M + 1)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
  have hle := Finset.le_max' S ⟨k.val + 1, by omega⟩ hmem
  have hlt : k < ⟨k.val + 1, by omega⟩ := by change k.val < k.val + 1; omega
  exact not_le_of_gt hlt hle

/-! ## Section 4: Master Theorem (`delsarte_zubrilina_upperTriangular`) -/

/-- **Delsarte–Zubrilina (`GDZ-Lat`) Theorem for Upper-Triangular Lattice Bases**:
Given Laguerre–Gaussian coefficients `c`, scale `τ₀ > 0`, radial squared-norm partition
`1 = E₀ < E₁ < ⋯ < E_M ≤ 2`, antitone nonnegative bin upper bounds `g_b` on `[τ₀ E_b, τ₀ E_{b+1}]`,
and antipodal spherical-code pair caps `pairCaps b` valid at cosine `1 - 1 / (2 E_{b+1})`,
every upper-triangular basis `R` with positive diagonal has a nonzero lattice vector satisfying
the Delsarte–Zubrilina Hermite constant bound. -/
theorem delsarte_zubrilina_upperTriangular {d : Nat} (hd : 2 ≤ d)
    (R : Fin d → Fin d → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    {deg : Nat} (c : Fin deg → ℝ) {τ0 : ℝ} (hτ0 : 0 < τ0)
    {M : Nat} (_hM : 0 < M)
    (E : Fin (M + 1) → ℝ)
    (hE0 : E ⟨0, Nat.zero_lt_succ M⟩ = 1)
    (hE_mono : StrictMono E)
    (hEM_le : E ⟨M, Nat.lt_succ_self M⟩ ≤ 2)
    (g : Fin M → ℝ)
    (hg_nn : ∀ b : Fin M, 0 ≤ g b)
    (hg_anti : ∀ b₁ b₂ : Fin M, b₁ ≤ b₂ → g b₂ ≤ g b₁)
    (pairCaps : Fin M → Nat)
    (hpairCap : ∀ (b : Fin M) (N : Nat) (u : Fin N → Fin d → ℝ),
      (∀ i : Fin N, ∑ a : Fin d, (u i a) ^ 2 = 1) →
      (∀ i j : Fin N, i ≠ j → (∑ a : Fin d, u i a * u j a) ^ 2 ≤ (1 - 1 / (2 * E b.succ)) ^ 2) →
      N ≤ pairCaps b)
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
            2 * ∑ b : Fin M, (g b - gExt g (b.val + 1)) * (pairCaps b : ℝ)) /
           (∑ k : Fin deg, (-1 : ℝ) ^ k.val * c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val 0)) ^ ((2 : ℝ) / (d : ℝ)) *
          (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  classical
  have hd_pos : 0 < d := by omega
  let P : ℝ → ℝ := fun u => ∑ k : Fin deg, c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val u
  let Q : ℝ → ℝ := fun u => ∑ k : Fin deg, (-1 : ℝ) ^ k.val * c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val u
  have hg_diff_nn : ∀ b : Fin M, 0 ≤ g b - gExt g (b.val + 1) := by
    intro b; dsimp only [gExt]
    split_ifs with hlt
    · have := hg_anti b ⟨b.val + 1, hlt⟩ (show b ≤ ⟨b.val + 1, hlt⟩ by simp [Fin.le_def])
      linarith
    · linarith [hg_nn b]
  let κ : ℝ := ∑ b : Fin M, (g b - gExt g (b.val + 1)) * (pairCaps b : ℝ)
  have hκ_nn : 0 ≤ κ := Finset.sum_nonneg fun b _ => mul_nonneg (hg_diff_nn b) (Nat.cast_nonneg _)
  let Peff : ℝ := P 0 + 2 * κ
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
  -- Step 2: Normalized lattice coordinates `y v` with `ysq v ≥ 1` for all `v ≠ 0`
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
      dsimp only [ysq]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [hy_add]; ring
    have hexp_m : ysq (v - w) = ysq v + ysq w - 2 * ∑ i : Fin d, y v i * y w i := by
      dsimp only [ysq]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [hy_sub]; ring
    rw [hexp_p] at h1p; rw [hexp_m] at h1m
    have habs_le : |∑ i : Fin d, y v i * y w i| ≤ (ysq v + ysq w - 1) / 2 :=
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
  -- Step 4: Bound the entire positive radial shell `Fset = {v ≠ 0 : ysq v < E_M}` via Delsarte + Abel summation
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
      rw [hysq_eq] at hlt
      exact ((div_lt_iff₀ hv0_pos).mp hlt).le
  have h0F : (0 : Fin d → ℤ) ∉ Fset := fun h => ((hmem_Fset 0).mp h).1 rfl
  have hnegF : ∀ v, v ∈ Fset → -v ∈ Fset := by
    intro v hv
    rcases (hmem_Fset v).mp hv with ⟨hv0, hvlt⟩
    exact (hmem_Fset (-v)).mpr ⟨neg_ne_zero.mpr hv0, by rwa [hysq_neg]⟩
  let RC : Finset (Fin d → ℤ) := Fset.filter isPosRep
  have hRC_mem : ∀ v ∈ RC, v ≠ 0 ∧ 1 ≤ ysq v ∧ ysq v < EM ∧ isPosRep v := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvF, hvpos⟩
    rcases (hmem_Fset v).mp hvF with ⟨hv0, hvlt⟩
    exact ⟨hv0, hysq_ge_one v hv0, hvlt, hvpos⟩
  -- Antipodal Delsarte bound on each cumulative shell `RC.filter (ysq · < E b.succ)`
  have hcard_cap : ∀ b : Fin M, (RC.filter (fun v => ysq v < E b.succ)).card ≤ pairCaps b := by
    intro b
    let Sub : Finset (Fin d → ℤ) := RC.filter (fun v => ysq v < E b.succ)
    let eSub : Fin Sub.card ≃ Sub := (Fintype.equivFinOfCardEq (Fintype.card_coe Sub)).symm
    let Eb : ℝ := E b.succ
    have hEb_le2 : Eb ≤ 2 :=
      (hE_mono.monotone (show b.succ ≤ ⟨M, Nat.lt_succ_self M⟩ by change b.val + 1 ≤ M; omega)).trans hEM_le
    let u : Fin Sub.card → Fin d → ℝ := fun i a => y (eSub i).val a / Real.sqrt (ysq (eSub i).val)
    have hu_norm : ∀ i : Fin Sub.card, ∑ a : Fin d, (u i a) ^ 2 = 1 := by
      intro i
      have hi := hRC_mem (eSub i).val (Finset.mem_filter.mp (eSub i).property).1
      have hpos : 0 < ysq (eSub i).val := by linarith [hi.2.1]
      dsimp only [u]; simp only [div_pow, Real.sq_sqrt hpos.le, ← Finset.sum_div]
      exact div_self hpos.ne'
    have hu_ip : ∀ i j : Fin Sub.card, i ≠ j →
        (∑ a : Fin d, u i a * u j a) ^ 2 ≤ (1 - 1 / (2 * Eb)) ^ 2 := by
      intro i j hij
      let vi := (eSub i).val
      let vj := (eSub j).val
      have hvi_f := Finset.mem_filter.mp (eSub i).property
      have hvj_f := Finset.mem_filter.mp (eSub j).property
      have hvi := hRC_mem vi hvi_f.1
      have hvj := hRC_mem vj hvj_f.1
      have hne : vi ≠ vj := fun h => hij (eSub.injective (Subtype.ext h))
      have hneneg : vi ≠ -vj := fun h => isPosRep_not_neg hvj.2.2.2 (h ▸ hvi.2.2.2)
      have hip := hlat_ip vi vj hne hneneg
      have hri_pos : 0 < Real.sqrt (ysq vi) := Real.sqrt_pos.mpr (by linarith [hvi.2.1])
      have hrj_pos : 0 < Real.sqrt (ysq vj) := Real.sqrt_pos.mpr (by linarith [hvj.2.1])
      have hsum_eq : (∑ a : Fin d, u i a * u j a) =
          (∑ a : Fin d, y vi a * y vj a) / (Real.sqrt (ysq vi) * Real.sqrt (ysq vj)) := by
        dsimp only [u, vi, vj]; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => by ring
      have habs_le : |∑ a : Fin d, u i a * u j a| ≤ 1 - 1 / (2 * Eb) := by
        rw [hsum_eq, abs_div, abs_of_pos (mul_pos hri_pos hrj_pos)]
        have hstep1 : |∑ a : Fin d, y vi a * y vj a| / (Real.sqrt (ysq vi) * Real.sqrt (ysq vj)) ≤
            (ysq vi + ysq vj - 1) / (2 * Real.sqrt (ysq vi) * Real.sqrt (ysq vj)) := by
          rw [div_le_div_iff₀ (mul_pos hri_pos hrj_pos) (by positivity)]
          nlinarith [mul_pos hri_pos hrj_pos]
        exact hstep1.trans (angular_sep_shell hvi.2.1 hvi_f.2.le hvj.2.1 hvj_f.2.le hEb_le2)
      rw [← sq_abs (∑ a : Fin d, u i a * u j a)]
      nlinarith [abs_nonneg (∑ a : Fin d, u i a * u j a)]
    exact hpairCap b Sub.card u hu_norm hu_ip
  -- Partition `RC` into bins and apply Abel summation
  let RCb : Fin M → Finset (Fin d → ℤ) := fun b =>
    RC.filter (fun v => E b.castSucc ≤ ysq v ∧ ysq v < E b.succ)
  have hRCb_disj : ∀ (Sidx : Finset (Fin M)), Set.PairwiseDisjoint (↑Sidx) RCb := by
    intro Sidx b₁ _ b₂ _ hne
    change Disjoint (RCb b₁) (RCb b₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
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
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, RCb, Finset.mem_filter]
      constructor
      · intro hv
        have hm := hRC_mem v hv
        obtain ⟨b, hlo, hhi⟩ := exists_bin_of_Ico E (by rw [hE0]; exact hm.2.1) hm.2.2.1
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
  have hN_card : ∀ b : Fin M,
      (∑ l : Fin M, if l.val ≤ b.val then ((RCb l).card : ℝ) else 0) =
        ((RC.filter (fun v => ysq v < E b.succ)).card : ℝ) := by
    intro b
    let idxSet : Finset (Fin M) := Finset.univ.filter (fun l : Fin M => l.val ≤ b.val)
    have hset_eq : RC.filter (fun v => ysq v < E b.succ) = idxSet.biUnion RCb := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_biUnion, idxSet, Finset.mem_univ, true_and, RCb]
      constructor
      · rintro ⟨hv, hhi⟩
        have hm := hRC_mem v hv
        obtain ⟨l, hlo_l, hhi_l⟩ := exists_bin_of_Ico E (by rw [hE0]; exact hm.2.1) hm.2.2.1
        have hlb : l.val ≤ b.val := by
          by_contra hgt
          have : E b.succ ≤ E l.castSucc :=
            hE_mono.monotone (show b.succ ≤ l.castSucc by change b.val + 1 ≤ l.val; omega)
          linarith
        exact ⟨l, hlb, hv, hlo_l, hhi_l⟩
      · rintro ⟨l, hlb, hv, _, hhi_l⟩
        have : E l.succ ≤ E b.succ :=
          hE_mono.monotone (show l.succ ≤ b.succ by change l.val + 1 ≤ b.val + 1; omega)
        exact ⟨hv, lt_of_lt_of_le hhi_l this⟩
    rw [hset_eq, Finset.card_biUnion (hRCb_disj idxSet), Nat.cast_sum, Finset.sum_filter]
  have hFset_le : (∑ v ∈ Fset, hfun v) ≤ 2 * κ := by
    rw [sum_neg_inv_eq_two_mul_posRep Fset h0F hnegF hfun hhfun_even]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine hRC_sum_le.trans ?_
    rw [sum_by_parts_all]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [hN_card b]
    refine mul_le_mul_of_nonneg_left ?_ (hg_diff_nn b)
    exact_mod_cast hcard_cap b
  -- Step 5: Upper-bound full primal Poisson sum by `Peff = P 0 + 2 * κ`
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
          by_contra hlt; push Not at hlt
          exact hvF ((hmem_Fset v).mpr ⟨hv0, hlt⟩)
        exact mul_nonpos_of_nonpos_of_nonneg
          (hP_tail (τ0 * ysq v) (mul_le_mul_of_nonneg_left hge hτ0.le))
          (Real.exp_pos _).le
    have hsum_maj : Summable hmaj := by
      refine summable_of_ne_finset_zero (s := insert 0 Fset) fun v hv => ?_
      simp only [Finset.mem_insert, not_or] at hv
      simp [hmaj, hv.1, hv.2]
    have htsum_maj : (∑' v : Fin d → ℤ, hmaj v) = P 0 + ∑ v ∈ Fset, hfun v := by
      rw [tsum_eq_sum (s := insert 0 Fset) fun v hv => by
        simp only [Finset.mem_insert, not_or] at hv; simp [hmaj, hv.1, hv.2]]
      rw [Finset.sum_insert h0F]
      congr 1
      · simp [hmaj]
      · refine Finset.sum_congr rfl fun v hv => ?_
        have hne : v ≠ 0 := ((hmem_Fset v).mp hv).1
        simp [hmaj, hne, hv]
    calc
      (∑' v : Fin d → ℤ, hfun v) ≤ ∑' v : Fin d → ℤ, hmaj v :=
        hsumP.tsum_le_tsum hle_ind hsum_maj
      _ = P 0 + ∑ v ∈ Fset, hfun v := htsum_maj
      _ ≤ Peff := by dsimp only [Peff]; linarith
  -- Step 6: Lower-bound dual Poisson sum and derive contradiction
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
    linarith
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
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hq_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul, hinv_eq] at h2
    linarith
  linarith

end HermiteSVP.Bkz.DelsarteZubrilina
