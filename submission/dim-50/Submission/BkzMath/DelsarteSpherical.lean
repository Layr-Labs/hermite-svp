import Submission.BkzMath.CohnElkiesCert
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Delsarte Spherical-Code LP Bounds via Fischer Inner Product (Zero Harmonics / Zero Analysis)

This module gives a completely self-contained, elementary algebraic proof of Delsarte's
spherical-code linear programming upper bound for BOTH general and antipodal spherical codes
on `S^{d-1}` (`d ≥ 2`), using only multivariate polynomials `MvPolynomial (Fin d) ℝ`,
formal partial derivatives `MvPolynomial.pderiv`, and the positive-definite Fischer inner
product `⟨f, g⟩_F = ∑_m (∏_a m_a!) f_m g_m`.

Key components:
1. Normalized Gegenbauer polynomials `gegVal d k t` (with `gegVal d k 1 = 1`).
2. Homogeneous harmonic Gegenbauer polynomials `gegHarm d k u : MvPolynomial (Fin d) ℝ`
   satisfying `laplacian (gegHarm d k u) = 0` and
   `fischerIP (gegHarm d k u) (gegHarm d k v) = leadCoeff d k * k! * gegVal d k ⟨u, v⟩`,
   immediately proving positive semidefiniteness `gegVal_psd` for all `d ≥ 2` and `k ≥ 0`.
3. Master spherical-code LP theorems `delsarte_general_card_le` and `delsarte_antipodal_card_le`.
4. Pure-integer (`Int`/`Nat`, zero `Rat`/`gcd`) Gegenbauer SOS certificate checkers
   `checkDelsarteAntiI` and `checkDelsarteGenI` with full soundness proofs and a kernel
   `decide` check certifying the exact kissing number `240` (`120` antipodal pairs) of `E_8`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace HermiteSVP.Bkz.DelsarteSpherical

open scoped BigOperators Nat
open MvPolynomial HermiteSVP.Bkz.CohnElkiesCert

/-! ## Section 1: Normalized Gegenbauer Polynomials `gegVal d k t` -/

/-- Normalized Gegenbauer polynomial `P_k^{(d)}(t)` on `S^{d-1}` with `P_k^{(d)}(1) = 1` (`d ≥ 2`). -/
noncomputable def gegVal (d : Nat) : Nat → ℝ → ℝ
  | 0, _ => 1
  | 1, t => t
  | k + 2, t =>
    (((2 * k + d : Nat) : ℝ) / ((k + d - 1 : Nat) : ℝ)) * t * gegVal d (k + 1) t -
    (((k + 1 : Nat) : ℝ) / ((k + d - 1 : Nat) : ℝ)) * gegVal d k t

theorem gegVal_one {d : Nat} (hd : 2 ≤ d) : ∀ k : Nat, gegVal d k 1 = 1 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      simp only [gegVal, ih (k + 1) (by omega), ih k (by omega), mul_one]
      have hden : ((k + d - 1 : Nat) : ℝ) ≠ 0 := by exact_mod_cast (show k + d - 1 ≠ 0 by omega)
      have hnum : ((2 * k + d : Nat) : ℝ) - ((k + 1 : Nat) : ℝ) = ((k + d - 1 : Nat) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ k + d)]
        push_cast; ring
      rw [← sub_div, hnum, div_self hden]

theorem gegVal_neg (d : Nat) : ∀ (k : Nat) (t : ℝ), gegVal d k (-t) = (-1 : ℝ) ^ k * gegVal d k t := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro t
    match k with
    | 0 => simp [gegVal]
    | 1 => simp [gegVal]
    | k + 2 =>
      simp only [gegVal, ih (k + 1) (by omega), ih k (by omega), pow_succ]
      ring

theorem gegVal_even_neg (d m : Nat) (t : ℝ) : gegVal d (2 * m) (-t) = gegVal d (2 * m) t := by
  rw [gegVal_neg, pow_mul]
  norm_num

/-! ## Section 2: Zero-Harmonics Fischer Inner Product & `gegVal_psd` -/

private noncomputable def monomFac {d : Nat} (m : Fin d →₀ ℕ) : ℝ :=
  ∏ a : Fin d, ((m a).factorial : ℝ)

private theorem monomFac_nonneg {d : Nat} (m : Fin d →₀ ℕ) : 0 ≤ monomFac m :=
  Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _

private theorem monomFac_zero {d : Nat} : monomFac (0 : Fin d →₀ ℕ) = 1 := by
  simp [monomFac]

private theorem monomFac_add_single {d : Nat} (m : Fin d →₀ ℕ) (a : Fin d) :
    monomFac (m + Finsupp.single a (1 : ℕ)) = ((m a : ℝ) + 1) * monomFac m := by
  unfold monomFac
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  have hrest :
      (∏ b ∈ Finset.univ.erase a, (((m + Finsupp.single a (1 : ℕ)) b).factorial : ℝ)) =
      ∏ b ∈ Finset.univ.erase a, ((m b).factorial : ℝ) := by
    refine Finset.prod_congr rfl fun b hb => ?_
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hb), add_zero]
  rw [hrest, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  push_cast
  ring

/-- Positive-definite Fischer inner product on `MvPolynomial (Fin d) ℝ`. -/
private noncomputable def fischerIP {d : Nat} (f g : MvPolynomial (Fin d) ℝ) : ℝ :=
  ∑ m ∈ f.support, monomFac m * f.coeff m * g.coeff m

private theorem fischerIP_eq_sum_of_subset {d : Nat} {f g : MvPolynomial (Fin d) ℝ}
    {S : Finset (Fin d →₀ ℕ)} (hS : f.support ⊆ S) :
    fischerIP f g = ∑ m ∈ S, monomFac m * f.coeff m * g.coeff m :=
  Finset.sum_subset hS fun m _ hm => by
    rw [MvPolynomial.notMem_support_iff.mp hm]; ring

private theorem fischerIP_self_nonneg {d : Nat} (f : MvPolynomial (Fin d) ℝ) :
    0 ≤ fischerIP f f :=
  Finset.sum_nonneg fun m _ => by
    have hm : 0 ≤ monomFac m := monomFac_nonneg m
    have hsq : 0 ≤ f.coeff m * f.coeff m := mul_self_nonneg _
    nlinarith

private theorem fischerIP_zero_left {d : Nat} (g : MvPolynomial (Fin d) ℝ) :
    fischerIP 0 g = 0 := by
  simp [fischerIP]

private theorem fischerIP_zero_right {d : Nat} (f : MvPolynomial (Fin d) ℝ) :
    fischerIP f 0 = 0 := by
  simp [fischerIP]

private theorem fischerIP_add_left {d : Nat} (f₁ f₂ g : MvPolynomial (Fin d) ℝ) :
    fischerIP (f₁ + f₂) g = fischerIP f₁ g + fischerIP f₂ g := by
  classical
  let S := f₁.support ∪ f₂.support
  rw [fischerIP_eq_sum_of_subset (S := S) MvPolynomial.support_add,
      fischerIP_eq_sum_of_subset (S := S) Finset.subset_union_left,
      fischerIP_eq_sum_of_subset (S := S) Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => by simp; ring

private theorem fischerIP_add_right {d : Nat} (f g₁ g₂ : MvPolynomial (Fin d) ℝ) :
    fischerIP f (g₁ + g₂) = fischerIP f g₁ + fischerIP f g₂ := by
  unfold fischerIP
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => by simp; ring

private theorem fischerIP_C_mul_left {d : Nat} (r : ℝ) (f g : MvPolynomial (Fin d) ℝ) :
    fischerIP (C r * f) g = r * fischerIP f g := by
  have hsub : (C r * f).support ⊆ f.support := by
    intro m hm
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [MvPolynomial.coeff_C_mul] at hm
    exact right_ne_zero_of_mul hm
  rw [fischerIP_eq_sum_of_subset hsub]
  unfold fischerIP
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.coeff_C_mul]; ring

private theorem fischerIP_sum_left {d : Nat} {ι : Type*} (s : Finset ι)
    (F : ι → MvPolynomial (Fin d) ℝ) (g : MvPolynomial (Fin d) ℝ) :
    fischerIP (∑ i ∈ s, F i) g = ∑ i ∈ s, fischerIP (F i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischerIP_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, fischerIP_add_left, ih, Finset.sum_insert ha]

private theorem fischerIP_sum_right {d : Nat} {ι : Type*} (f : MvPolynomial (Fin d) ℝ)
    (s : Finset ι) (G : ι → MvPolynomial (Fin d) ℝ) :
    fischerIP f (∑ j ∈ s, G j) = ∑ j ∈ s, fischerIP f (G j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischerIP_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, fischerIP_add_right, ih, Finset.sum_insert ha]

private theorem fischerIP_one_C {d : Nat} (r : ℝ) :
    fischerIP (1 : MvPolynomial (Fin d) ℝ) (C r) = r := by
  unfold fischerIP
  rw [MvPolynomial.support_one, Finset.sum_singleton, monomFac_zero, MvPolynomial.coeff_zero_C]
  simp

private theorem fischerIP_X_mul {d : Nat} (a : Fin d) (f g : MvPolynomial (Fin d) ℝ) :
    fischerIP (X a * f) g = fischerIP f (pderiv a g) := by
  unfold fischerIP
  rw [MvPolynomial.support_X_mul, Finset.sum_map]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [addLeftEmbedding_apply, MvPolynomial.coeff_X_mul]
  rw [add_comm (Finsupp.single a 1) m, monomFac_add_single, MvPolynomial.coeff_pderiv]
  ring

private noncomputable def linForm {d : Nat} (u : Fin d → ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ a : Fin d, C (u a) * X a

private noncomputable def normSqPoly {d : Nat} : MvPolynomial (Fin d) ℝ :=
  ∑ a : Fin d, X a ^ 2

private noncomputable def dirDeriv {d : Nat} (u : Fin d → ℝ) (f : MvPolynomial (Fin d) ℝ) :
    MvPolynomial (Fin d) ℝ :=
  ∑ a : Fin d, C (u a) * pderiv a f

private noncomputable def eulerOp {d : Nat} (f : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ a : Fin d, X a * pderiv a f

private noncomputable def laplacian {d : Nat} (f : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ a : Fin d, pderiv a (pderiv a f)

private theorem fischerIP_linForm_mul {d : Nat} (u : Fin d → ℝ) (f g : MvPolynomial (Fin d) ℝ) :
    fischerIP (linForm u * f) g = fischerIP f (dirDeriv u g) := by
  unfold linForm dirDeriv
  rw [Finset.sum_mul, fischerIP_sum_left, fischerIP_sum_right]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc, fischerIP_C_mul_left, fischerIP_X_mul]
  unfold fischerIP
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.coeff_C_mul]; ring

private theorem fischerIP_normSqPoly_mul {d : Nat} (f g : MvPolynomial (Fin d) ℝ) :
    fischerIP (normSqPoly * f) g = fischerIP f (laplacian g) := by
  unfold normSqPoly laplacian
  rw [Finset.sum_mul, fischerIP_sum_left, fischerIP_sum_right]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sq, mul_assoc, fischerIP_X_mul, fischerIP_X_mul]

private theorem coeff_X_mul_pderiv {d : Nat} (b : Fin d) (f : MvPolynomial (Fin d) ℝ)
    (m : Fin d →₀ ℕ) :
    (X b * pderiv b f).coeff m = (m b : ℝ) * f.coeff m := by
  classical
  rw [MvPolynomial.coeff_X_mul']
  split_ifs with hb
  · rw [MvPolynomial.coeff_pderiv]
    have hpos : 0 < m b := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hb)
    have hsub : m - Finsupp.single b 1 + Finsupp.single b 1 = m := by
      ext c
      by_cases hcb : c = b
      · subst hcb; simp; omega
      · simp [Finsupp.single_eq_of_ne hcb]
    rw [hsub, Finsupp.tsub_apply, Finsupp.single_eq_same]
    have hcast : ((m b - 1 : Nat) : ℝ) + 1 = (m b : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m b)]; push_cast; ring
    rw [hcast]; ring
  · have hz : m b = 0 := by simpa [Finsupp.mem_support_iff] using hb
    simp [hz]

private theorem coeff_eulerOp {d : Nat} (f : MvPolynomial (Fin d) ℝ) (m : Fin d →₀ ℕ) :
    (eulerOp f).coeff m = (∑ b : Fin d, (m b : ℝ)) * f.coeff m := by
  unfold eulerOp
  rw [MvPolynomial.coeff_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => coeff_X_mul_pderiv b f m

private theorem eq_C_of_eulerOp_zero {d : Nat} {f : MvPolynomial (Fin d) ℝ}
    (hf : eulerOp f = 0) : f = C (f.coeff 0) := by
  classical
  ext m
  by_cases hm : m = 0
  · subst hm; simp
  · rw [MvPolynomial.coeff_C_of_ne_zero hm]
    have hex : ∃ b : Fin d, m b ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hm (Finsupp.ext hall)
    obtain ⟨b, hb⟩ := hex
    have hpos : (0 : ℝ) < ∑ c : Fin d, (m c : ℝ) :=
      Finset.sum_pos' (fun c _ => Nat.cast_nonneg _)
        ⟨b, Finset.mem_univ b, Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)⟩
    have h0 : (eulerOp f).coeff m = 0 := by rw [hf]; simp
    rw [coeff_eulerOp] at h0
    exact (mul_eq_zero.mp h0).resolve_left hpos.ne'

private theorem eulerOp_pderiv {d : Nat} {k : Nat} {f : MvPolynomial (Fin d) ℝ}
    (hf : eulerOp f = C ((k + 1 : Nat) : ℝ) * f) (a : Fin d) :
    eulerOp (pderiv a f) = C (k : ℝ) * pderiv a f := by
  ext m
  rw [coeff_eulerOp, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv]
  have h1 := congrArg (fun p : MvPolynomial (Fin d) ℝ => p.coeff (m + Finsupp.single a 1)) hf
  rw [coeff_eulerOp, MvPolynomial.coeff_C_mul] at h1
  have hsum : (∑ b : Fin d, ((m + Finsupp.single a (1 : ℕ)) b : ℝ)) = (∑ b : Fin d, (m b : ℝ)) + 1 := by
    have hterm : ∀ b : Fin d,
        ((m + Finsupp.single a (1 : ℕ)) b : ℝ) = (m b : ℝ) + if b = a then 1 else 0 := by
      intro b
      by_cases hba : b = a
      · subst hba
        rw [Finsupp.add_apply, Finsupp.single_eq_same]
        simp
      · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hba, add_zero]
        simp [hba]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp
  rw [hsum] at h1
  push_cast at h1
  have h2 : (∑ b : Fin d, (m b : ℝ)) * f.coeff (m + Finsupp.single a 1) =
      (k : ℝ) * f.coeff (m + Finsupp.single a 1) := by linear_combination h1
  calc
    (∑ b : Fin d, (m b : ℝ)) * (f.coeff (m + Finsupp.single a 1) * ((m a : ℝ) + 1))
        = ((∑ b : Fin d, (m b : ℝ)) * f.coeff (m + Finsupp.single a 1)) * ((m a : ℝ) + 1) := by ring
    _ = ((k : ℝ) * f.coeff (m + Finsupp.single a 1)) * ((m a : ℝ) + 1) := by rw [h2]
    _ = (k : ℝ) * (f.coeff (m + Finsupp.single a 1) * ((m a : ℝ) + 1)) := by ring

private theorem eulerOp_add {d : Nat} (f g : MvPolynomial (Fin d) ℝ) :
    eulerOp (f + g) = eulerOp f + eulerOp g := by
  unfold eulerOp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => by rw [map_add, mul_add]

private theorem eulerOp_sub {d : Nat} (f g : MvPolynomial (Fin d) ℝ) :
    eulerOp (f - g) = eulerOp f - eulerOp g := by
  unfold eulerOp
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => by rw [map_sub, mul_sub]

private theorem eulerOp_C_mul {d : Nat} (r : ℝ) (f : MvPolynomial (Fin d) ℝ) :
    eulerOp (C r * f) = C r * eulerOp f := by
  unfold eulerOp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by rw [MvPolynomial.pderiv_C_mul]; ring

private theorem eulerOp_mul {d : Nat} (f g : MvPolynomial (Fin d) ℝ) :
    eulerOp (f * g) = eulerOp f * g + f * eulerOp g := by
  unfold eulerOp
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => by rw [MvPolynomial.pderiv_mul]; ring

private theorem eulerOp_one {d : Nat} : eulerOp (1 : MvPolynomial (Fin d) ℝ) = 0 := by
  unfold eulerOp; simp [MvPolynomial.pderiv_one]

private theorem eulerOp_linForm {d : Nat} (u : Fin d → ℝ) :
    eulerOp (linForm u) = linForm u := by
  unfold eulerOp linForm
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  have hterm : ∀ b : Fin d, pderiv a (C (u b) * X b) = if b = a then C (u a) else 0 := by
    intro b
    rw [MvPolynomial.pderiv_C_mul]
    by_cases hba : b = a
    · subst hba; simp
    · simp [MvPolynomial.pderiv_X_of_ne hba, hba]
  simp_rw [hterm]
  simp [mul_comm]

private theorem eulerOp_normSqPoly {d : Nat} :
    eulerOp (normSqPoly (d := d)) = C 2 * normSqPoly := by
  unfold eulerOp normSqPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  have hterm : ∀ b : Fin d, pderiv a (X b ^ 2 : MvPolynomial (Fin d) ℝ) =
      if b = a then C 2 * X a else 0 := by
    intro b
    rw [sq, MvPolynomial.pderiv_mul]
    by_cases hba : b = a
    · subst hba; simp [two_mul, map_ofNat]
    · simp [MvPolynomial.pderiv_X_of_ne hba, hba]
  simp_rw [hterm]
  simp [sq]; ring

private theorem eulerOp_dirDeriv {d : Nat} {k : Nat} (u : Fin d → ℝ) {f : MvPolynomial (Fin d) ℝ}
    (hf : eulerOp f = C ((k + 1 : Nat) : ℝ) * f) :
    eulerOp (dirDeriv u f) = C (k : ℝ) * dirDeriv u f := by
  unfold dirDeriv
  have hsum : ∀ s : Finset (Fin d),
      eulerOp (∑ a ∈ s, C (u a) * pderiv a f) = ∑ a ∈ s, eulerOp (C (u a) * pderiv a f) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [eulerOp]
    | insert a s ha ih => rw [Finset.sum_insert ha, eulerOp_add, ih, Finset.sum_insert ha]
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [eulerOp_C_mul, eulerOp_pderiv hf a]; ring

private theorem eval_dirDeriv_eq_eval_eulerOp {d : Nat} (u : Fin d → ℝ) (f : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.eval u (dirDeriv u f) = MvPolynomial.eval u (eulerOp f) := by
  unfold dirDeriv eulerOp
  rw [MvPolynomial.eval_sum, MvPolynomial.eval_sum]
  refine Finset.sum_congr rfl fun a _ => by simp

private theorem fischerIP_linForm_pow {d : Nat} (u : Fin d → ℝ) :
    ∀ (k : Nat) (g : MvPolynomial (Fin d) ℝ),
      eulerOp g = C (k : ℝ) * g →
      fischerIP ((linForm u) ^ k) g = (k.factorial : ℝ) * MvPolynomial.eval u g
  | 0, g, hg => by
      have hg0 : eulerOp g = 0 := by simpa using hg
      have hC := eq_C_of_eulerOp_zero hg0
      rw [hC, pow_zero, fischerIP_one_C, MvPolynomial.eval_C]
      simp
  | k + 1, g, hg => by
      rw [pow_succ', fischerIP_linForm_mul,
        fischerIP_linForm_pow u k (dirDeriv u g) (eulerOp_dirDeriv u hg),
        eval_dirDeriv_eq_eval_eulerOp, hg, MvPolynomial.eval_mul, MvPolynomial.eval_C,
        Nat.factorial_succ]
      push_cast; ring

-- Calculus identities for `dirDeriv` and `laplacian`
private theorem dirDeriv_add {d : Nat} (u : Fin d → ℝ) (f g : MvPolynomial (Fin d) ℝ) :
    dirDeriv u (f + g) = dirDeriv u f + dirDeriv u g := by
  unfold dirDeriv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => by rw [map_add, mul_add]

private theorem dirDeriv_sub {d : Nat} (u : Fin d → ℝ) (f g : MvPolynomial (Fin d) ℝ) :
    dirDeriv u (f - g) = dirDeriv u f - dirDeriv u g := by
  unfold dirDeriv
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => by rw [map_sub, mul_sub]

private theorem dirDeriv_C_mul {d : Nat} (u : Fin d → ℝ) (r : ℝ) (f : MvPolynomial (Fin d) ℝ) :
    dirDeriv u (C r * f) = C r * dirDeriv u f := by
  unfold dirDeriv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by rw [MvPolynomial.pderiv_C_mul]; ring

private theorem dirDeriv_mul {d : Nat} (u : Fin d → ℝ) (f g : MvPolynomial (Fin d) ℝ) :
    dirDeriv u (f * g) = dirDeriv u f * g + f * dirDeriv u g := by
  unfold dirDeriv
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => by rw [MvPolynomial.pderiv_mul]; ring

private theorem dirDeriv_one {d : Nat} (u : Fin d → ℝ) :
    dirDeriv u (1 : MvPolynomial (Fin d) ℝ) = 0 := by
  unfold dirDeriv; simp [MvPolynomial.pderiv_one]

private theorem pderiv_linForm {d : Nat} (u : Fin d → ℝ) (a : Fin d) :
    pderiv a (linForm u) = C (u a) := by
  unfold linForm
  rw [map_sum]
  have hterm : ∀ b : Fin d, pderiv a (C (u b) * X b) = if b = a then C (u a) else 0 := by
    intro b
    rw [MvPolynomial.pderiv_C_mul]
    by_cases hba : b = a
    · subst hba; simp
    · simp [MvPolynomial.pderiv_X_of_ne hba, hba]
  simp_rw [hterm]
  simp

private theorem pderiv_normSqPoly {d : Nat} (a : Fin d) :
    pderiv a (normSqPoly (d := d)) = C 2 * X a := by
  unfold normSqPoly
  rw [map_sum]
  have hterm : ∀ b : Fin d, pderiv a (X b ^ 2 : MvPolynomial (Fin d) ℝ) =
      if b = a then C 2 * X a else 0 := by
    intro b
    rw [sq, MvPolynomial.pderiv_mul]
    by_cases hba : b = a
    · subst hba; simp [two_mul, map_ofNat]
    · simp [MvPolynomial.pderiv_X_of_ne hba, hba]
  simp_rw [hterm]
  simp

private theorem dirDeriv_linForm {d : Nat} (u : Fin d → ℝ) (hu : ∑ a : Fin d, (u a) ^ 2 = 1) :
    dirDeriv u (linForm u) = 1 := by
  unfold dirDeriv
  simp_rw [pderiv_linForm, ← map_mul, ← map_sum]
  have hsq : (∑ a : Fin d, u a * u a) = 1 := by simpa [sq] using hu
  rw [hsq, map_one]

private theorem dirDeriv_normSqPoly {d : Nat} (u : Fin d → ℝ) :
    dirDeriv u (normSqPoly (d := d)) = C 2 * linForm u := by
  unfold dirDeriv linForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by rw [pderiv_normSqPoly]; ring

private theorem laplacian_add {d : Nat} (f g : MvPolynomial (Fin d) ℝ) :
    laplacian (f + g) = laplacian f + laplacian g := by
  unfold laplacian
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => by rw [map_add, map_add]

private theorem laplacian_sub {d : Nat} (f g : MvPolynomial (Fin d) ℝ) :
    laplacian (f - g) = laplacian f - laplacian g := by
  unfold laplacian
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => by rw [map_sub, map_sub]

private theorem laplacian_C_mul {d : Nat} (r : ℝ) (f : MvPolynomial (Fin d) ℝ) :
    laplacian (C r * f) = C r * laplacian f := by
  unfold laplacian
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_C_mul]

private theorem laplacian_one {d : Nat} : laplacian (1 : MvPolynomial (Fin d) ℝ) = 0 := by
  unfold laplacian; simp [MvPolynomial.pderiv_one]

private theorem laplacian_linForm {d : Nat} (u : Fin d → ℝ) :
    laplacian (linForm u) = 0 := by
  unfold laplacian
  refine Finset.sum_eq_zero fun a _ => by rw [pderiv_linForm, MvPolynomial.pderiv_C]

private theorem laplacian_linForm_mul {d : Nat} (u : Fin d → ℝ) (f : MvPolynomial (Fin d) ℝ) :
    laplacian (linForm u * f) = C 2 * dirDeriv u f + linForm u * laplacian f := by
  unfold laplacian dirDeriv
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.pderiv_mul, pderiv_linForm, map_add, MvPolynomial.pderiv_C_mul,
    MvPolynomial.pderiv_mul, pderiv_linForm]
  have h2 : (C 2 : MvPolynomial (Fin d) ℝ) = 2 := map_ofNat C 2
  rw [h2]; ring

private theorem laplacian_normSqPoly_mul {d : Nat} (f : MvPolynomial (Fin d) ℝ) :
    laplacian (normSqPoly * f) =
      C (2 * (d : ℝ)) * f + C 4 * eulerOp f + normSqPoly * laplacian f := by
  unfold laplacian eulerOp
  have h2d : C (2 * (d : ℝ)) * f = ∑ _a : Fin d, C 2 * f := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← map_natCast C d, ← mul_assoc, ← map_mul, mul_comm (d : ℝ) 2]
  rw [h2d, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.pderiv_mul, pderiv_normSqPoly, map_add, mul_assoc (C 2),
    MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_mul, pderiv_normSqPoly]
  have h2 : (C 2 : MvPolynomial (Fin d) ℝ) = 2 := map_ofNat C 2
  have h4 : (C 4 : MvPolynomial (Fin d) ℝ) = 4 := map_ofNat C 4
  rw [h2, h4]; ring

/-- Homogeneous harmonic Gegenbauer polynomial `H_k^{(d)}(u; X) : MvPolynomial (Fin d) ℝ`. -/
private noncomputable def gegHarm (d : Nat) : Nat → (Fin d → ℝ) → MvPolynomial (Fin d) ℝ
  | 0, _ => 1
  | 1, u => linForm u
  | k + 2, u =>
    C (((2 * k + d : Nat) : ℝ) / ((k + d - 1 : Nat) : ℝ)) * (linForm u * gegHarm d (k + 1) u) -
    C (((k + 1 : Nat) : ℝ) / ((k + d - 1 : Nat) : ℝ)) * (normSqPoly * gegHarm d k u)

private noncomputable def leadCoeff (d : Nat) : Nat → ℝ
  | 0 => 1
  | 1 => 1
  | k + 2 => (((2 * k + d : Nat) : ℝ) / ((k + d - 1 : Nat) : ℝ)) * leadCoeff d (k + 1)

private theorem leadCoeff_pos {d : Nat} (hd : 2 ≤ d) : ∀ k : Nat, 0 < leadCoeff d k
  | 0 => by simp [leadCoeff]
  | 1 => by simp [leadCoeff]
  | k + 2 => by
      dsimp only [leadCoeff]
      have h1 : (0 : ℝ) < ((2 * k + d : Nat) : ℝ) := by exact_mod_cast (show 0 < 2 * k + d by omega)
      have h2 : (0 : ℝ) < ((k + d - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < k + d - 1 by omega)
      exact mul_pos (div_pos h1 h2) (leadCoeff_pos hd (k + 1))

private theorem eval_gegHarm {d : Nat} (u v : Fin d → ℝ) (hu : ∑ a : Fin d, (u a) ^ 2 = 1) :
    ∀ k : Nat, MvPolynomial.eval u (gegHarm d k v) = gegVal d k (∑ a : Fin d, u a * v a) := by
  have hlin : MvPolynomial.eval u (linForm v) = ∑ a : Fin d, u a * v a := by
    unfold linForm
    rw [MvPolynomial.eval_sum]
    refine Finset.sum_congr rfl fun a _ => by simp [mul_comm]
  have hnsq : MvPolynomial.eval u (normSqPoly (d := d)) = 1 := by
    unfold normSqPoly
    rw [MvPolynomial.eval_sum]
    simpa using hu
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [gegHarm, gegVal]
    | 1 => simpa [gegHarm, gegVal] using hlin
    | k + 2 =>
      dsimp only [gegHarm, gegVal]
      rw [map_sub, map_mul, map_mul, map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C,
        hlin, hnsq, ih (k + 1) (by omega), ih k (by omega)]
      ring

private theorem gegHarm_lead_decomp (d : Nat) (u : Fin d → ℝ) :
    ∀ k : Nat, ∃ q : MvPolynomial (Fin d) ℝ,
      gegHarm d k u = C (leadCoeff d k) * (linForm u) ^ k + normSqPoly * q := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => exact ⟨0, by simp [gegHarm, leadCoeff]⟩
    | 1 => exact ⟨0, by simp [gegHarm, leadCoeff]⟩
    | k + 2 =>
      obtain ⟨q1, hq1⟩ := ih (k + 1) (by omega)
      let c1 : ℝ := ((2 * k + d : Nat) : ℝ) / ((k + d - 1 : Nat) : ℝ)
      let c2 : ℝ := ((k + 1 : Nat) : ℝ) / ((k + d - 1 : Nat) : ℝ)
      refine ⟨C c1 * (linForm u * q1) - C c2 * gegHarm d k u, ?_⟩
      change C c1 * (linForm u * gegHarm d (k + 1) u) - C c2 * (normSqPoly * gegHarm d k u) =
        C (c1 * leadCoeff d (k + 1)) * (linForm u) ^ (k + 2) +
          normSqPoly * (C c1 * (linForm u * q1) - C c2 * gegHarm d k u)
      rw [hq1, map_mul, pow_succ']
      ring

private theorem gegHarm_props {d : Nat} (hd : 2 ≤ d) (u : Fin d → ℝ)
    (hu : ∑ a : Fin d, (u a) ^ 2 = 1) :
    ∀ k : Nat,
      eulerOp (gegHarm d k u) = C (k : ℝ) * gegHarm d k u ∧
      laplacian (gegHarm d k u) = 0 ∧
      (∀ m : Nat, k = m + 1 → dirDeriv u (gegHarm d k u) = C (k : ℝ) * gegHarm d m u) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 =>
      refine ⟨by simp [gegHarm, eulerOp_one], by simp [gegHarm, laplacian_one], fun _ h => by omega⟩
    | 1 =>
      refine ⟨by simp [gegHarm, eulerOp_linForm], by simp [gegHarm, laplacian_linForm], fun m hm => ?_⟩
      have hm0 : m = 0 := by omega
      subst hm0
      simp [gegHarm, dirDeriv_linForm u hu]
    | k + 2 =>
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      let den : ℝ := ((k + d - 1 : Nat) : ℝ)
      have hden_ne : den ≠ 0 := by dsimp [den]; exact_mod_cast (show k + d - 1 ≠ 0 by omega)
      let c1 : ℝ := ((2 * k + d : Nat) : ℝ) / den
      let c2 : ℝ := ((k + 1 : Nat) : ℝ) / den
      have hdef : gegHarm d (k + 2) u =
          C c1 * (linForm u * gegHarm d (k + 1) u) - C c2 * (normSqPoly * gegHarm d k u) := rfl
      -- 1. Euler homogeneity of degree `k + 2`
      have heul : eulerOp (gegHarm d (k + 2) u) = C ((k + 2 : Nat) : ℝ) * gegHarm d (k + 2) u := by
        rw [hdef, eulerOp_sub, eulerOp_C_mul, eulerOp_C_mul, eulerOp_mul, eulerOp_mul,
          eulerOp_linForm, eulerOp_normSqPoly, ih1.1, ih0.1]
        have h1 : (C 1 : MvPolynomial (Fin d) ℝ) + C ((k + 1 : Nat) : ℝ) = C ((k + 2 : Nat) : ℝ) := by
          rw [← map_add]; congr 1; push_cast; ring
        have h2 : (C 2 : MvPolynomial (Fin d) ℝ) + C (k : ℝ) = C ((k + 2 : Nat) : ℝ) := by
          rw [← map_add]; congr 1; push_cast; ring
        calc
          C c1 * (linForm u * gegHarm d (k + 1) u + linForm u * (C ((k + 1 : Nat) : ℝ) * gegHarm d (k + 1) u)) -
              C c2 * (C 2 * normSqPoly * gegHarm d k u + normSqPoly * (C (k : ℝ) * gegHarm d k u))
              = C c1 * ((C 1 + C ((k + 1 : Nat) : ℝ)) * (linForm u * gegHarm d (k + 1) u)) -
                C c2 * ((C 2 + C (k : ℝ)) * (normSqPoly * gegHarm d k u)) := by
                  simp only [map_one]; ring
          _ = C ((k + 2 : Nat) : ℝ) *
                (C c1 * (linForm u * gegHarm d (k + 1) u) - C c2 * (normSqPoly * gegHarm d k u)) := by
                  rw [h1, h2]; ring
      -- 2. Harmonicity `laplacian = 0`
      have hlap : laplacian (gegHarm d (k + 2) u) = 0 := by
        rw [hdef, laplacian_sub, laplacian_C_mul, laplacian_C_mul, laplacian_linForm_mul,
          laplacian_normSqPoly_mul, ih1.2.1, ih0.2.1, ih0.1, ih1.2.2 k rfl]
        have hcoef :
            c1 * (2 * ((k + 1 : Nat) : ℝ)) - c2 * (2 * (d : ℝ) + 4 * (k : ℝ)) = 0 := by
          dsimp only [c1, c2]
          push_cast; field_simp [hden_ne]; ring
        calc
          C c1 * (C 2 * (C ((k + 1 : Nat) : ℝ) * gegHarm d k u) + linForm u * 0) -
              C c2 * (C (2 * (d : ℝ)) * gegHarm d k u + C 4 * (C (k : ℝ) * gegHarm d k u) + normSqPoly * 0)
              = C (c1 * (2 * ((k + 1 : Nat) : ℝ)) - c2 * (2 * (d : ℝ) + 4 * (k : ℝ))) * gegHarm d k u := by
                  simp only [mul_zero, add_zero, map_sub, map_add, map_mul]; ring
          _ = 0 := by rw [hcoef, map_zero, zero_mul]
      -- 3. Directional derivative `dirDeriv u (gegHarm d (k + 2) u) = (k + 2) * gegHarm d (k + 1) u`
      have hdir : ∀ m : Nat, k + 2 = m + 1 →
          dirDeriv u (gegHarm d (k + 2) u) = C ((k + 2 : Nat) : ℝ) * gegHarm d m u := by
        intro m hm
        have hm_eq : m = k + 1 := by omega
        subst hm_eq
        -- Helper: `dirDeriv u (normSqPoly * gegHarm d k u) = (2k+d) L H_k - (k+d-2) H_{k+1}`
        have hdir_nsq :
            dirDeriv u (normSqPoly * gegHarm d k u) =
              C ((2 * k + d : Nat) : ℝ) * (linForm u * gegHarm d k u) -
              C ((k + d - 2 : Nat) : ℝ) * gegHarm d (k + 1) u := by
          rw [dirDeriv_mul, dirDeriv_normSqPoly]
          cases k with
          | zero =>
            simp only [gegHarm, dirDeriv_one, mul_zero, add_zero, mul_one]
            have hcoef : (2 : ℝ) = ((2 * 0 + d : Nat) : ℝ) - ((0 + d - 2 : Nat) : ℝ) := by
              rw [Nat.zero_add, Nat.cast_sub hd]; push_cast; ring
            calc
              C 2 * linForm u = C (((2 * 0 + d : Nat) : ℝ) - ((0 + d - 2 : Nat) : ℝ)) * linForm u := by
                rw [← hcoef]
              _ = C ((2 * 0 + d : Nat) : ℝ) * linForm u - C ((0 + d - 2 : Nat) : ℝ) * linForm u := by
                rw [map_sub, sub_mul]
          | succ k' =>
            rw [ih0.2.2 k' rfl]
            have hden' : ((k' + d - 1 : Nat) : ℝ) ≠ 0 := by
              exact_mod_cast (show k' + d - 1 ≠ 0 by omega)
            have hrel :
                C ((k' + 1 : Nat) : ℝ) * (normSqPoly * gegHarm d k' u) =
                  C ((2 * k' + d : Nat) : ℝ) * (linForm u * gegHarm d (k' + 1) u) -
                  C ((k' + d - 1 : Nat) : ℝ) * gegHarm d (k' + 2) u := by
              have hrec : gegHarm d (k' + 2) u =
                  C (((2 * k' + d : Nat) : ℝ) / ((k' + d - 1 : Nat) : ℝ)) *
                    (linForm u * gegHarm d (k' + 1) u) -
                  C (((k' + 1 : Nat) : ℝ) / ((k' + d - 1 : Nat) : ℝ)) *
                    (normSqPoly * gegHarm d k' u) := rfl
              have hmul := congrArg (C ((k' + d - 1 : Nat) : ℝ) * ·) hrec
              have hsimp1 :
                  (C ((k' + d - 1 : Nat) : ℝ) : MvPolynomial (Fin d) ℝ) *
                    C (((2 * k' + d : Nat) : ℝ) / ((k' + d - 1 : Nat) : ℝ)) =
                  C ((2 * k' + d : Nat) : ℝ) := by
                rw [← map_mul, mul_div_cancel₀ _ hden']
              have hsimp2 :
                  (C ((k' + d - 1 : Nat) : ℝ) : MvPolynomial (Fin d) ℝ) *
                    C (((k' + 1 : Nat) : ℝ) / ((k' + d - 1 : Nat) : ℝ)) =
                  C ((k' + 1 : Nat) : ℝ) := by
                rw [← map_mul, mul_div_cancel₀ _ hden']
              rw [mul_sub, ← mul_assoc, hsimp1] at hmul
              rw [← mul_assoc (C ((k' + d - 1 : Nat) : ℝ))
                (C (((k' + 1 : Nat) : ℝ) / ((k' + d - 1 : Nat) : ℝ))), hsimp2] at hmul
              exact eq_sub_of_add_eq (by linear_combination hmul)
            have hstep : normSqPoly * (C ((k' + 1 : Nat) : ℝ) * gegHarm d k' u) =
                C ((k' + 1 : Nat) : ℝ) * (normSqPoly * gegHarm d k' u) := by ring
            rw [hstep, hrel]
            have h2k : (2 : ℝ) + ((2 * k' + d : Nat) : ℝ) = ((2 * (k' + 1) + d : Nat) : ℝ) := by
              push_cast; ring
            have hkd : ((k' + d - 1 : Nat) : ℝ) = ((k' + 1 + d - 2 : Nat) : ℝ) := by
              congr 1; omega
            rw [← hkd]
            calc
              C 2 * linForm u * gegHarm d (k' + 1) u +
                  (C ((2 * k' + d : Nat) : ℝ) * (linForm u * gegHarm d (k' + 1) u) -
                    C ((k' + d - 1 : Nat) : ℝ) * gegHarm d (k' + 2) u)
                  = (C 2 + C ((2 * k' + d : Nat) : ℝ)) * (linForm u * gegHarm d (k' + 1) u) -
                      C ((k' + d - 1 : Nat) : ℝ) * gegHarm d (k' + 2) u := by ring
              _ = C ((2 * (k' + 1) + d : Nat) : ℝ) * (linForm u * gegHarm d (k' + 1) u) -
                    C ((k' + d - 1 : Nat) : ℝ) * gegHarm d (k' + 2) u := by
                      rw [← map_add, h2k]
        rw [hdef, dirDeriv_sub, dirDeriv_C_mul, dirDeriv_C_mul, dirDeriv_mul,
          dirDeriv_linForm u hu, ih1.2.2 k rfl, hdir_nsq]
        have hcoefH :
            c1 + c2 * ((k + d - 2 : Nat) : ℝ) = ((k + 2 : Nat) : ℝ) := by
          dsimp only [c1, c2, den]
          rw [Nat.cast_sub (by omega : 2 ≤ k + d), Nat.cast_sub (by omega : 1 ≤ k + d)]
          have hden' : (k : ℝ) + (d : ℝ) - 1 ≠ 0 := by
            have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
            have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            linarith
          push_cast; field_simp [hden']; ring
        have hcoefL :
            c1 * ((k + 1 : Nat) : ℝ) - c2 * ((2 * k + d : Nat) : ℝ) = 0 := by
          dsimp only [c1, c2]
          field_simp [hden_ne]; ring
        calc
          C c1 * (1 * gegHarm d (k + 1) u + linForm u * (C ((k + 1 : Nat) : ℝ) * gegHarm d k u)) -
              C c2 * (C ((2 * k + d : Nat) : ℝ) * (linForm u * gegHarm d k u) -
                C ((k + d - 2 : Nat) : ℝ) * gegHarm d (k + 1) u)
              = C (c1 + c2 * ((k + d - 2 : Nat) : ℝ)) * gegHarm d (k + 1) u +
                  C (c1 * ((k + 1 : Nat) : ℝ) - c2 * ((2 * k + d : Nat) : ℝ)) *
                    (linForm u * gegHarm d k u) := by
                      simp only [one_mul, map_add, map_sub, map_mul]; ring
          _ = C ((k + 2 : Nat) : ℝ) * gegHarm d (k + 1) u := by
                rw [hcoefH, hcoefL, map_zero, zero_mul, add_zero]
      exact ⟨heul, hlap, hdir⟩

private theorem fischerIP_gegHarm {d : Nat} (hd : 2 ≤ d) (k : Nat) (u v : Fin d → ℝ)
    (hu : ∑ a : Fin d, (u a) ^ 2 = 1) (hv : ∑ a : Fin d, (v a) ^ 2 = 1) :
    fischerIP (gegHarm d k u) (gegHarm d k v) =
      leadCoeff d k * (k.factorial : ℝ) * gegVal d k (∑ a : Fin d, u a * v a) := by
  obtain ⟨q, hq⟩ := gegHarm_lead_decomp d u k
  have hv_props := gegHarm_props hd v hv k
  rw [hq, fischerIP_add_left, fischerIP_C_mul_left, fischerIP_normSqPoly_mul,
    hv_props.2.1, fischerIP_zero_right, add_zero,
    fischerIP_linForm_pow u k (gegHarm d k v) hv_props.1,
    eval_gegHarm u v hu k]
  ring

/-- **Schoenberg–Gegenbauer Positive Semidefiniteness (Zero Harmonics)**:
For any dimension `d ≥ 2`, degree `k ≥ 0`, and unit vectors `u₁, …, u_N ∈ S^{d-1}`,
`∑_{i, j} P_k^{(d)}(⟨u_i, u_j⟩) ≥ 0`. -/
theorem gegVal_psd {d N : Nat} (hd : 2 ≤ d) (k : Nat) (u : Fin N → Fin d → ℝ)
    (hnorm : ∀ i : Fin N, ∑ a : Fin d, (u i a) ^ 2 = 1) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, gegVal d k (∑ a : Fin d, u i a * u j a) := by
  let S : MvPolynomial (Fin d) ℝ := ∑ i : Fin N, gegHarm d k (u i)
  have hnn : 0 ≤ fischerIP S S := fischerIP_self_nonneg S
  have hexp : fischerIP S S =
      (leadCoeff d k * (k.factorial : ℝ)) *
        ∑ i : Fin N, ∑ j : Fin N, gegVal d k (∑ a : Fin d, u i a * u j a) := by
    dsimp only [S]
    rw [fischerIP_sum_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fischerIP_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => fischerIP_gegHarm hd k (u i) (u j) (hnorm i) (hnorm j)
  rw [hexp] at hnn
  have hpos : 0 < leadCoeff d k * (k.factorial : ℝ) :=
    mul_pos (leadCoeff_pos hd k) (Nat.cast_pos.mpr (Nat.factorial_pos k))
  exact nonneg_of_mul_nonneg_right hnn hpos

/-! ## Section 3: Master Delsarte Spherical-Code LP Bounds (General & Antipodal) -/

/-- **Delsarte (1977) General Spherical-Code LP Bound**:
For any `N` unit vectors on `S^{d-1}` (`d ≥ 2`) with `⟨u_i, u_j⟩ ≤ c` for `i ≠ j`, and any
nonnegative Gegenbauer weights `w_0, …, w_L` with `w_0 > 0` such that
`f(t) = ∑_k w_k P_k^{(d)}(t) ≤ 0` on `[-1, c]`, we have `w_0 * N ≤ ∑_k w_k`. -/
theorem delsarte_general_card_le {d N L : Nat} (hd : 2 ≤ d)
    (u : Fin N → Fin d → ℝ) {c : ℝ}
    (hnorm : ∀ i : Fin N, ∑ a : Fin d, (u i a) ^ 2 = 1)
    (hip : ∀ i j : Fin N, i ≠ j → ∑ a : Fin d, u i a * u j a ≤ c)
    (w : Fin (L + 1) → ℝ)
    (hw_nn : ∀ k : Fin (L + 1), 0 ≤ w k)
    (hw0 : 0 < w ⟨0, Nat.zero_lt_succ L⟩)
    (hf_le : ∀ t : ℝ, -1 ≤ t → t ≤ c → ∑ k : Fin (L + 1), w k * gegVal d k.val t ≤ 0) :
    (N : ℝ) ≤ (∑ k : Fin (L + 1), w k) / w ⟨0, Nat.zero_lt_succ L⟩ := by
  by_cases hN0 : N = 0
  · subst hN0
    simp only [Nat.cast_zero]
    exact div_nonneg (Finset.sum_nonneg fun k _ => hw_nn k) hw0.le
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
  let f : ℝ → ℝ := fun t => ∑ k : Fin (L + 1), w k * gegVal d k.val t
  -- Lower bound: `∑_{i,j} f(⟨u_i, u_j⟩) ≥ w_0 * N^2`
  have hlow : w ⟨0, Nat.zero_lt_succ L⟩ * (N : ℝ) ^ 2 ≤
      ∑ i : Fin N, ∑ j : Fin N, f (∑ a : Fin d, u i a * u j a) := by
    have hswap :
        (∑ i : Fin N, ∑ j : Fin N, f (∑ a : Fin d, u i a * u j a)) =
          ∑ k : Fin (L + 1), w k * ∑ i : Fin N, ∑ j : Fin N, gegVal d k.val (∑ a : Fin d, u i a * u j a) := by
      dsimp only [f]
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [hswap]
    have hterm_nn : ∀ k ∈ (Finset.univ : Finset (Fin (L + 1))),
        0 ≤ w k * ∑ i : Fin N, ∑ j : Fin N, gegVal d k.val (∑ a : Fin d, u i a * u j a) :=
      fun k _ => mul_nonneg (hw_nn k) (gegVal_psd hd k.val u hnorm)
    have h0 := Finset.single_le_sum hterm_nn (Finset.mem_univ (⟨0, Nat.zero_lt_succ L⟩ : Fin (L + 1)))
    simpa [gegVal, sq] using h0
  -- Upper bound: `∑_{i,j} f(⟨u_i, u_j⟩) ≤ N * f(1) = N * ∑_k w_k`
  have hge_neg1 : ∀ i j : Fin N, -1 ≤ ∑ a : Fin d, u i a * u j a := by
    intro i j
    have hnn : 0 ≤ ∑ a : Fin d, (u i a + u j a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : (∑ a : Fin d, (u i a + u j a) ^ 2) =
        (∑ a : Fin d, (u i a) ^ 2) + 2 * (∑ a : Fin d, u i a * u j a) + (∑ a : Fin d, (u j a) ^ 2) := by
      have hpt : ∀ a : Fin d, (u i a + u j a) ^ 2 = (u i a) ^ 2 + 2 * (u i a * u j a) + (u j a) ^ 2 :=
        fun a => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, hnorm i, hnorm j] at hnn
    linarith
  have hf1 : f 1 = ∑ k : Fin (L + 1), w k := by
    dsimp only [f]
    refine Finset.sum_congr rfl fun k _ => by rw [gegVal_one hd k.val, mul_one]
  have hhigh : (∑ i : Fin N, ∑ j : Fin N, f (∑ a : Fin d, u i a * u j a)) ≤
      (N : ℝ) * ∑ k : Fin (L + 1), w k := by
    have hstep :
        (∑ i : Fin N, ∑ j : Fin N, f (∑ a : Fin d, u i a * u j a)) ≤
          ∑ i : Fin N, ∑ j : Fin N, if i = j then f 1 else 0 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with hij
      · subst hij
        have h1 : ∑ a : Fin d, u i a * u i a = 1 := by simpa [sq] using hnorm i
        rw [h1]
      · exact hf_le _ (hge_neg1 i j) (hip i j hij)
    refine hstep.trans_eq ?_
    simp [hf1]
  have hmul : (N : ℝ) * (w ⟨0, Nat.zero_lt_succ L⟩ * (N : ℝ)) ≤
      (N : ℝ) * (∑ k : Fin (L + 1), w k) := by nlinarith
  have hlin := le_of_mul_le_mul_left hmul hNpos
  exact (le_div_iff₀ hw0).mpr (by linarith)

/-- **Delsarte Antipodal-Pair Spherical-Code LP Bound**:
For any `M` unit vectors on `S^{d-1}` (`d ≥ 2`) with `|⟨u_i, u_j⟩| ≤ c` for `i ≠ j`, and any
nonnegative even-degree Gegenbauer weights `w_0, …, w_L` with `w_0 > 0` such that
`f(t) = ∑_m w_m P_{2m}^{(d)}(t) ≤ 0` for all `t` with `t² ≤ c²`, we have `M ≤ (∑_m w_m) / w_0`. -/
theorem delsarte_antipodal_card_le {d M L : Nat} (hd : 2 ≤ d)
    (u : Fin M → Fin d → ℝ) {cSq : ℝ}
    (hnorm : ∀ i : Fin M, ∑ a : Fin d, (u i a) ^ 2 = 1)
    (hip : ∀ i j : Fin M, i ≠ j → (∑ a : Fin d, u i a * u j a) ^ 2 ≤ cSq)
    (w : Fin (L + 1) → ℝ)
    (hw_nn : ∀ m : Fin (L + 1), 0 ≤ w m)
    (hw0 : 0 < w ⟨0, Nat.zero_lt_succ L⟩)
    (hf_le : ∀ t : ℝ, t ^ 2 ≤ cSq → ∑ m : Fin (L + 1), w m * gegVal d (2 * m.val) t ≤ 0) :
    (M : ℝ) ≤ (∑ m : Fin (L + 1), w m) / w ⟨0, Nat.zero_lt_succ L⟩ := by
  by_cases hM0 : M = 0
  · subst hM0
    simp only [Nat.cast_zero]
    exact div_nonneg (Finset.sum_nonneg fun m _ => hw_nn m) hw0.le
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM0
  let f : ℝ → ℝ := fun t => ∑ m : Fin (L + 1), w m * gegVal d (2 * m.val) t
  have hlow : w ⟨0, Nat.zero_lt_succ L⟩ * (M : ℝ) ^ 2 ≤
      ∑ i : Fin M, ∑ j : Fin M, f (∑ a : Fin d, u i a * u j a) := by
    have hswap :
        (∑ i : Fin M, ∑ j : Fin M, f (∑ a : Fin d, u i a * u j a)) =
          ∑ m : Fin (L + 1), w m * ∑ i : Fin M, ∑ j : Fin M, gegVal d (2 * m.val) (∑ a : Fin d, u i a * u j a) := by
      dsimp only [f]
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [hswap]
    have hterm_nn : ∀ m ∈ (Finset.univ : Finset (Fin (L + 1))),
        0 ≤ w m * ∑ i : Fin M, ∑ j : Fin M, gegVal d (2 * m.val) (∑ a : Fin d, u i a * u j a) :=
      fun m _ => mul_nonneg (hw_nn m) (gegVal_psd hd (2 * m.val) u hnorm)
    have h0 := Finset.single_le_sum hterm_nn (Finset.mem_univ (⟨0, Nat.zero_lt_succ L⟩ : Fin (L + 1)))
    simpa [gegVal, sq] using h0
  have hf1 : f 1 = ∑ m : Fin (L + 1), w m := by
    dsimp only [f]
    refine Finset.sum_congr rfl fun m _ => by rw [gegVal_one hd (2 * m.val), mul_one]
  have hhigh : (∑ i : Fin M, ∑ j : Fin M, f (∑ a : Fin d, u i a * u j a)) ≤
      (M : ℝ) * ∑ m : Fin (L + 1), w m := by
    have hstep :
        (∑ i : Fin M, ∑ j : Fin M, f (∑ a : Fin d, u i a * u j a)) ≤
          ∑ i : Fin M, ∑ j : Fin M, if i = j then f 1 else 0 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with hij
      · subst hij
        have h1 : ∑ a : Fin d, u i a * u i a = 1 := by simpa [sq] using hnorm i
        rw [h1]
      · exact hf_le _ (hip i j hij)
    refine hstep.trans_eq ?_
    simp [hf1]
  have hmul : (M : ℝ) * (w ⟨0, Nat.zero_lt_succ L⟩ * (M : ℝ)) ≤
      (M : ℝ) * (∑ m : Fin (L + 1), w m) := by nlinarith
  have hlin := le_of_mul_le_mul_left hmul hMpos
  exact (le_div_iff₀ hw0).mpr (by linarith)

/-! ## Section 4: Pure-Integer Interval Möbius & Gegenbauer Certificate Verifiers -/

/-- Exact integer interval Möbius pair `(F, (den * (1 + y))^N)` for `[loNum/den, hiNum/den]`. -/
def polyMobiusIntervalPair (loNum hiNum den : Nat) : List Int → List Int × List Int
  | [] => ([], [1])
  | [c] => ([c], [1])
  | c :: c' :: rest =>
    let (q, denPow) := polyMobiusIntervalPair loNum hiNum den (c' :: rest)
    let denPow' := polyMulI [(den : Int), (den : Int)] denPow
    (polyAddI (polyScaleI c denPow') (polyMulI [(loNum : Int), (hiNum : Int)] q), denPow')

/-- Exact integer interval Möbius transform:
`F(y) = (den * (1 + y))^N * P((loNum + hiNum * y) / (den * (1 + y)))`. -/
def polyMobiusIntervalI (P : List Int) (loNum hiNum den : Nat) : List Int :=
  (polyMobiusIntervalPair loNum hiNum den P).1

private theorem polyEvalR_mobiusIntervalPair (loNum hiNum den : Nat) (hden : 0 < den)
    {y : ℝ} (hy : 0 ≤ y) :
    ∀ P : List Int,
      let res := polyMobiusIntervalPair loNum hiNum den P
      polyEvalR res.2 y = ((den : ℝ) * (1 + y)) ^ (P.length - 1) ∧
      polyEvalR res.1 y =
        ((den : ℝ) * (1 + y)) ^ (P.length - 1) *
          polyEvalR P (((loNum : ℝ) + (hiNum : ℝ) * y) / ((den : ℝ) * (1 + y)))
  | [] => by simp [polyMobiusIntervalPair, polyEvalR]
  | [c] => by simp [polyMobiusIntervalPair, polyEvalR]
  | c :: c' :: rest => by
      have ih := polyEvalR_mobiusIntervalPair loNum hiNum den hden hy (c' :: rest)
      rcases ih with ⟨hdp, hq⟩
      have hden_pos : (0 : ℝ) < (den : ℝ) * (1 + y) :=
        mul_pos (by exact_mod_cast hden) (by linarith)
      simp only [polyMobiusIntervalPair, polyEvalR_mul, polyEvalR_add, polyEvalR_scale,
        List.length_cons, Nat.add_sub_cancel] at hdp hq ⊢
      have hlin_den : polyEvalR [(den : Int), (den : Int)] y = (den : ℝ) * (1 + y) := by
        simp only [polyEvalR, Int.cast_natCast, mul_zero, add_zero]; ring
      have hlin_num : polyEvalR [(loNum : Int), (hiNum : Int)] y = (loNum : ℝ) + (hiNum : ℝ) * y := by
        simp only [polyEvalR, Int.cast_natCast, mul_zero, add_zero]; ring
      constructor
      · rw [hdp, hlin_den, mul_comm, pow_succ]
      · rw [hdp, hq, hlin_den, hlin_num]
        have hmul_div :
            ((loNum : ℝ) + (hiNum : ℝ) * y) * (((den : ℝ) * (1 + y)) ^ rest.length *
              polyEvalR (c' :: rest) (((loNum : ℝ) + (hiNum : ℝ) * y) / ((den : ℝ) * (1 + y)))) =
            ((den : ℝ) * (1 + y)) ^ (rest.length + 1) *
              (((loNum : ℝ) + (hiNum : ℝ) * y) / ((den : ℝ) * (1 + y)) *
                polyEvalR (c' :: rest) (((loNum : ℝ) + (hiNum : ℝ) * y) / ((den : ℝ) * (1 + y)))) := by
          rw [pow_succ]; field_simp [hden_pos.ne']
        rw [hmul_div, pow_succ]
        conv_rhs => rw [polyEvalR]
        ring

theorem polyEvalR_mobiusIntervalI (P : List Int) (loNum hiNum den : Nat) (hden : 0 < den)
    {y : ℝ} (hy : 0 ≤ y) :
    polyEvalR (polyMobiusIntervalI P loNum hiNum den) y =
      ((den : ℝ) * (1 + y)) ^ (P.length - 1) *
        polyEvalR P (((loNum : ℝ) + (hiNum : ℝ) * y) / ((den : ℝ) * (1 + y))) :=
  (polyEvalR_mobiusIntervalPair loNum hiNum den hden hy P).2

theorem continuous_polyEvalR (p : List Int) : Continuous (polyEvalR p) := by
  induction p with
  | nil =>
    change Continuous (fun _ : ℝ => (0 : ℝ))
    exact continuous_const
  | cons a as ih =>
    change Continuous (fun x : ℝ => (a : ℝ) + x * polyEvalR as x)
    exact continuous_const.add (continuous_id.mul ih)

/-- Closed-interval nonnegativity `[loNum/den, hiNum/den]` from a pure-integer Möbius SOS witness. -/
theorem checkIntervalNonnegI_sound (P : List Int) (loNum hiNum den : Nat) (w : SosWitnessI)
    (hden : 0 < den) (hlt : loNum < hiNum)
    (hchk : checkSosI (polyMobiusIntervalI P loNum hiNum den) w = true) :
    ∀ u : ℝ, (loNum : ℝ) / (den : ℝ) ≤ u → u ≤ (hiNum : ℝ) / (den : ℝ) → 0 ≤ polyEvalR P u := by
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hlo_lt_hi : (loNum : ℝ) / (den : ℝ) < (hiNum : ℝ) / (den : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast hlt) hdenR
  have hhalf : ∀ t : ℝ, (loNum : ℝ) / (den : ℝ) ≤ t → t < (hiNum : ℝ) / (den : ℝ) →
      0 ≤ polyEvalR P t := by
    intro t htlo hthi
    let y : ℝ := (t - (loNum : ℝ) / (den : ℝ)) / ((hiNum : ℝ) / (den : ℝ) - t)
    have hy_nn : 0 ≤ y := div_nonneg (by linarith) (by linarith)
    have hsos := checkSosI_sound _ w hchk y hy_nn
    rw [polyEvalR_mobiusIntervalI P loNum hiNum den hden hy_nn] at hsos
    have ht_eq : ((loNum : ℝ) + (hiNum : ℝ) * y) / ((den : ℝ) * (1 + y)) = t := by
      have h1y : 1 + y ≠ 0 := by linarith
      have hsub : (hiNum : ℝ) / (den : ℝ) - t ≠ 0 := by linarith
      have hsub2 : (hiNum : ℝ) - t * (den : ℝ) ≠ 0 := by
        have := (lt_div_iff₀ hdenR).mp hthi; linarith
      rw [div_eq_iff (mul_ne_zero hdenR.ne' h1y)]
      dsimp only [y]
      field_simp [hdenR.ne', hsub, hsub2, h1y]
      ring
    rw [ht_eq] at hsos
    have hfac_pos : (0 : ℝ) < ((den : ℝ) * (1 + y)) ^ (P.length - 1) :=
      pow_pos (mul_pos hdenR (by linarith)) _
    exact nonneg_of_mul_nonneg_right hsos hfac_pos
  intro u hlo hhi
  by_cases hlt_u : u < (hiNum : ℝ) / (den : ℝ)
  · exact hhalf u hlo hlt_u
  · by_contra hneg
    push Not at hneg
    have hcont := (continuous_polyEvalR P).continuousAt (x := u)
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont (-polyEvalR P u) (by linarith)
    let step : ℝ := min (δ / 2) (((hiNum : ℝ) / (den : ℝ) - (loNum : ℝ) / (den : ℝ)) / 2)
    have hstep_pos : 0 < step := lt_min (by linarith) (by linarith)
    have hstep_ltδ : step < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hstep_le : step ≤ (hiNum : ℝ) / (den : ℝ) - (loNum : ℝ) / (den : ℝ) :=
      (min_le_right _ _).trans (by linarith)
    let u' : ℝ := u - step
    have hdist : dist u' u < δ := by
      rw [Real.dist_eq]
      have : u' - u = -step := by dsimp only [u']; ring
      rw [this, abs_neg, abs_of_pos hstep_pos]
      exact hstep_ltδ
    have hclose := hδ hdist
    rw [Real.dist_eq] at hclose
    have hu'_neg : polyEvalR P u' < 0 := by have := (abs_lt.mp hclose).2; linarith
    have hu'_nn : 0 ≤ polyEvalR P u' :=
      hhalf u' (by dsimp only [u']; linarith) (by dsimp only [u']; linarith)
    linarith

/-- Step multiplier `gegDen d (k + 1) / gegDen d k`. -/
def gegStepRatio (d : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => k + d - 1

/-- Common denominator `D_k` of the exact integer Gegenbauer polynomial `gegPolyI d k`. -/
def gegDen (d : Nat) : Nat → Nat
  | 0 => 1
  | 1 => 1
  | k + 2 => (k + d - 1) * gegDen d (k + 1)

private theorem gegDen_pos {d : Nat} (hd : 2 ≤ d) : ∀ k : Nat, 0 < gegDen d k
  | 0 => by simp [gegDen]
  | 1 => by simp [gegDen]
  | k + 2 => Nat.mul_pos (by omega) (gegDen_pos hd (k + 1))

private theorem gegDen_succ (d : Nat) : ∀ k : Nat, gegDen d (k + 1) = gegStepRatio d k * gegDen d k
  | 0 => rfl
  | _ + 1 => rfl

/-- Exact integer quotient `D_n / D_j` for `j ≤ n` (computed by pure multiplication). -/
def gegDenQuot (d : Nat) : Nat → Nat → Nat
  | _, 0 => 1
  | j, n + 1 => if n < j then 1 else gegStepRatio d n * gegDenQuot d j n

private theorem gegDen_mul_quot (d : Nat) :
    ∀ {j n : Nat}, j ≤ n → gegDen d j * gegDenQuot d j n = gegDen d n
  | j, 0, hjn => by
      have hj0 : j = 0 := Nat.le_zero.mp hjn
      subst hj0; rfl
  | j, n + 1, hjn => by
      dsimp only [gegDenQuot]
      split_ifs with hlt
      · have hjeq : j = n + 1 := by omega
        subst hjeq; simp
      · have hjle : j ≤ n := by omega
        rw [gegDen_succ d n, ← gegDen_mul_quot d hjle]; ring

/-- Exact integer Gegenbauer polynomial `A_k(t) = D_k * P_k^{(d)}(t) ∈ ℤ[t]`. -/
def gegPolyI (d : Nat) : Nat → List Int
  | 0 => [1]
  | 1 => [0, 1]
  | k + 2 =>
    polyAddI
      (0 :: polyScaleI ((2 * k + d : Nat) : Int) (gegPolyI d (k + 1)))
      (polyScaleI (-(((k + 1) * gegStepRatio d k : Nat) : Int)) (gegPolyI d k))

theorem polyEvalR_gegPolyI {d : Nat} (hd : 2 ≤ d) :
    ∀ (k : Nat) (t : ℝ), polyEvalR (gegPolyI d k) t = (gegDen d k : ℝ) * gegVal d k t := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro t
    match k with
    | 0 => simp [gegPolyI, gegDen, gegVal, polyEvalR]
    | 1 => simp [gegPolyI, gegDen, gegVal, polyEvalR]
    | k + 2 =>
      dsimp only [gegPolyI, gegDen, gegVal]
      rw [polyEvalR_add, polyEvalR, polyEvalR_scale, polyEvalR_scale,
        ih (k + 1) (by omega), ih k (by omega)]
      have hden_ne : ((k + d - 1 : Nat) : ℝ) ≠ 0 := by exact_mod_cast (show k + d - 1 ≠ 0 by omega)
      have hstep : (gegDen d (k + 1) : ℝ) = (gegStepRatio d k : ℝ) * (gegDen d k : ℝ) := by
        exact_mod_cast gegDen_succ d k
      push_cast
      rw [hstep]
      field_simp [hden_ne]
      ring

/-- Check that every odd-degree coefficient of `p` is zero. -/
def isEvenPoly : List Int → Bool
  | [] => true
  | [_] => true
  | _ :: b :: rest => (b == 0) && isEvenPoly rest

/-- Extract the even-index coefficients `[c_0, c_2, c_4, …]` of an even polynomial. -/
def extractEven : List Int → List Int
  | [] => []
  | [a] => [a]
  | a :: _ :: rest => a :: extractEven rest

theorem polyEvalR_extractEven : ∀ (p : List Int), isEvenPoly p = true →
    ∀ t : ℝ, polyEvalR (extractEven p) (t ^ 2) = polyEvalR p t
  | [], _, _ => rfl
  | [a], _, _ => by simp [extractEven, polyEvalR]
  | a :: b :: rest, he, t => by
      simp only [isEvenPoly, Bool.and_eq_true, beq_iff_eq] at he
      rcases he with ⟨hb, hrest⟩
      subst hb
      simp only [extractEven, polyEvalR, polyEvalR_extractEven rest hrest t, Int.cast_zero, zero_add]
      ring

/-- Build `-D_{2L} * ∑_{m=0}^L w_m * P_{2m}^{(d)}(t)` in `ℤ[t]` (exact integer polynomial). -/
def buildEvenGegNegAux (d degMax : Nat) : Nat → List Nat → List Int
  | _, [] => []
  | m, wm :: rest =>
    let sc : Int := -((wm * gegDenQuot d (2 * m) degMax : Nat) : Int)
    polyAddI (polyScaleI sc (gegPolyI d (2 * m))) (buildEvenGegNegAux d degMax (m + 1) rest)

private theorem polyEvalR_buildEvenGegNegAux {d : Nat} (hd : 2 ≤ d) (degMax : Nat) :
    ∀ (m0 : Nat) (ws : List Nat) (_hle : 2 * (m0 + ws.length - 1) ≤ degMax) (t : ℝ),
      polyEvalR (buildEvenGegNegAux d degMax m0 ws) t =
        -((gegDen d degMax : ℝ) *
          ∑ i : Fin ws.length, ((ws[i.val] : Nat) : ℝ) * gegVal d (2 * (m0 + i.val)) t)
  | _, [], _, _ => by simp [buildEvenGegNegAux, polyEvalR]
  | m0, wm :: rest, hle, t => by
      simp only [buildEvenGegNegAux, polyEvalR_add, polyEvalR_scale, polyEvalR_gegPolyI hd,
        List.length_cons, Fin.sum_univ_succ]
      have h0 : 2 * m0 ≤ degMax := by simp only [List.length_cons] at hle; omega
      have hq0 : (gegDen d (2 * m0) : ℝ) * (gegDenQuot d (2 * m0) degMax : ℝ) =
          (gegDen d degMax : ℝ) := by exact_mod_cast gegDen_mul_quot d h0
      cases rest with
      | nil =>
        simp only [buildEvenGegNegAux, polyEvalR, add_zero, List.length_nil, Finset.univ_eq_empty,
          Finset.sum_empty, Fin.val_zero, List.getElem_cons_zero]
        push_cast
        calc
          -((wm : ℝ) * (gegDenQuot d (2 * m0) degMax : ℝ)) *
              ((gegDen d (2 * m0) : ℝ) * gegVal d (2 * m0) t)
              = -((gegDen d (2 * m0) : ℝ) * (gegDenQuot d (2 * m0) degMax : ℝ) *
                  ((wm : ℝ) * gegVal d (2 * m0) t)) := by ring
          _ = -((gegDen d degMax : ℝ) * ((wm : ℝ) * gegVal d (2 * m0) t)) := by rw [hq0]
      | cons w1 rest' =>
        have hrec := polyEvalR_buildEvenGegNegAux hd degMax (m0 + 1) (w1 :: rest')
          (by simp only [List.length_cons] at hle ⊢; omega) t
        rw [hrec]
        have hsum_eq :
            ∑ i : Fin (w1 :: rest').length,
              (((w1 :: rest')[i.val] : Nat) : ℝ) * gegVal d (2 * (m0 + 1 + i.val)) t =
            ∑ i : Fin (w1 :: rest').length,
              (((wm :: w1 :: rest')[i.succ.val] : Nat) : ℝ) * gegVal d (2 * (m0 + i.succ.val)) t := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hk : m0 + 1 + i.val = m0 + (i.val + 1) := by omega
          simp [Fin.val_succ, hk]
        rw [hsum_eq]
        simp only [Fin.val_zero, Nat.add_zero, List.getElem_cons_zero]
        push_cast
        calc
          -((wm : ℝ) * (gegDenQuot d (2 * m0) degMax : ℝ)) *
              ((gegDen d (2 * m0) : ℝ) * gegVal d (2 * m0) t) +
            -((gegDen d degMax : ℝ) *
              ∑ i : Fin (w1 :: rest').length,
                (((wm :: w1 :: rest')[i.succ.val] : Nat) : ℝ) * gegVal d (2 * (m0 + i.succ.val)) t)
              = -((gegDen d (2 * m0) : ℝ) * (gegDenQuot d (2 * m0) degMax : ℝ) *
                  ((wm : ℝ) * gegVal d (2 * m0) t)) +
                -((gegDen d degMax : ℝ) *
                  ∑ i : Fin (w1 :: rest').length,
                    (((wm :: w1 :: rest')[i.succ.val] : Nat) : ℝ) * gegVal d (2 * (m0 + i.succ.val)) t) := by ring
          _ = -((gegDen d degMax : ℝ) *
                ((wm : ℝ) * gegVal d (2 * m0) t +
                  ∑ i : Fin (w1 :: rest').length,
                    (((wm :: w1 :: rest')[i.succ.val] : Nat) : ℝ) * gegVal d (2 * (m0 + i.succ.val)) t)) := by
                rw [hq0]; ring

/-- Pure-integer antipodal Delsarte LP certificate for `|⟨u_i, u_j⟩|² ≤ cSqNum / cSqDen`. -/
structure DelsarteAntiCertI where
  weights : List Nat
  wSos : SosWitnessI

/-- Pure-integer checker certifying that any antipodal spherical code on `S^{d-1}` with
`⟨u_i, u_j⟩² ≤ cSqNum / cSqDen` has at most `pairCap` antipodal pairs. -/
def checkDelsarteAntiI (d cSqNum cSqDen pairCap : Nat) (cert : DelsarteAntiCertI) : Bool :=
  if decide (2 ≤ d) && decide (0 < cSqNum) && decide (0 < cSqDen) &&
     decide (0 < cert.weights.length) then
    let w0 := cert.weights.headD 0
    if decide (0 < w0) && decide (cert.weights.sum < w0 * (pairCap + 1)) then
      let degMax := 2 * (cert.weights.length - 1)
      let Fraw := buildEvenGegNegAux d degMax 0 cert.weights
      if isEvenPoly Fraw then
        let Fu := extractEven Fraw
        checkSosI (polyMobiusIntervalI Fu 0 cSqNum cSqDen) cert.wSos
      else false
    else false
  else false

private theorem list_sum_eq_fin_sum (ws : List Nat) :
    (ws.sum : ℝ) = ∑ i : Fin ws.length, ((ws[i.val] : Nat) : ℝ) := by
  induction ws with
  | nil => simp
  | cons a rest ih =>
    simp only [List.sum_cons, Nat.cast_add, List.length_cons, Fin.sum_univ_succ,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]

/-- **Soundness of `checkDelsarteAntiI`**: any passing certificate certifies `M ≤ pairCap`. -/
theorem checkDelsarteAntiI_sound {d M cSqNum cSqDen pairCap : Nat} (cert : DelsarteAntiCertI)
    (hchk : checkDelsarteAntiI d cSqNum cSqDen pairCap cert = true)
    (u : Fin M → Fin d → ℝ)
    (hnorm : ∀ i : Fin M, ∑ a : Fin d, (u i a) ^ 2 = 1)
    (hip : ∀ i j : Fin M, i ≠ j → (∑ a : Fin d, u i a * u j a) ^ 2 ≤ (cSqNum : ℝ) / (cSqDen : ℝ)) :
    M ≤ pairCap := by
  unfold checkDelsarteAntiI at hchk
  split at hchk
  · rename_i h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    rcases h1 with ⟨⟨⟨hd, hcN⟩, hcD⟩, hwLen⟩
    dsimp only at hchk
    split at hchk
    · rename_i h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      rcases h2 with ⟨hw0, hsumLt⟩
      set degMax := 2 * (cert.weights.length - 1)
      set Fraw := buildEvenGegNegAux d degMax 0 cert.weights
      split at hchk
      · rename_i heven
        set Fu := extractEven Fraw
        let L := cert.weights.length - 1
        have hlen : cert.weights.length = L + 1 := by omega
        let w : Fin (L + 1) → ℝ := fun m => ((cert.weights[m.val]'(by omega) : Nat) : ℝ)
        have hw_nn : ∀ m : Fin (L + 1), 0 ≤ w m := fun m => Nat.cast_nonneg _
        have hw0_eq : w ⟨0, Nat.zero_lt_succ L⟩ = (cert.weights.headD 0 : ℝ) := by
          cases hws : cert.weights with
          | nil => rw [hws] at hwLen; simp at hwLen
          | cons a rest => simp [w, hws]
        have hw0_pos : 0 < w ⟨0, Nat.zero_lt_succ L⟩ := by rw [hw0_eq]; exact_mod_cast hw0
        have hFu_nn := checkIntervalNonnegI_sound Fu 0 cSqNum cSqDen cert.wSos hcD hcN hchk
        have hf_le : ∀ t : ℝ, t ^ 2 ≤ (cSqNum : ℝ) / (cSqDen : ℝ) →
            ∑ m : Fin (L + 1), w m * gegVal d (2 * m.val) t ≤ 0 := by
          intro t ht
          have hnn := hFu_nn (t ^ 2) (by simp [sq_nonneg]) ht
          have hev := polyEvalR_extractEven Fraw heven t
          have hraw := polyEvalR_buildEvenGegNegAux hd degMax 0 cert.weights (by dsimp [degMax]; omega) t
          rw [hev, hraw] at hnn
          have hDpos : (0 : ℝ) < (gegDen d degMax : ℝ) := by exact_mod_cast gegDen_pos hd degMax
          have hsum_cast :
              (∑ i : Fin cert.weights.length, ((cert.weights[i.val] : Nat) : ℝ) * gegVal d (2 * (0 + i.val)) t) =
              ∑ m : Fin (L + 1), w m * gegVal d (2 * m.val) t := by
            refine Finset.sum_bij'
              (fun i _ => ⟨i.val, by omega⟩) (fun m _ => ⟨m.val, by omega⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
              (fun _ _ => rfl) (fun _ _ => rfl) (fun i _ => by simp [w])
          rw [hsum_cast] at hnn
          have hneg : 0 ≤ (gegDen d degMax : ℝ) * -(∑ m : Fin (L + 1), w m * gegVal d (2 * m.val) t) := by
            linarith
          have := nonneg_of_mul_nonneg_right hneg hDpos
          linarith
        have hcard := delsarte_antipodal_card_le hd u hnorm hip w hw_nn hw0_pos hf_le
        have hsum_eq : (∑ m : Fin (L + 1), w m) = (cert.weights.sum : ℝ) := by
          rw [list_sum_eq_fin_sum]
          refine Finset.sum_bij'
            (fun m _ => ⟨m.val, by omega⟩) (fun i _ => ⟨i.val, by omega⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
            (fun _ _ => rfl) (fun _ _ => rfl) (fun m _ => by simp [w])
        rw [hsum_eq, hw0_eq] at hcard
        have hlt_real : (cert.weights.sum : ℝ) / (cert.weights.headD 0 : ℝ) < ((pairCap + 1 : Nat) : ℝ) := by
          rw [div_lt_iff₀ (by exact_mod_cast hw0)]
          have hcast : (cert.weights.sum : ℝ) < ((cert.weights.headD 0 * (pairCap + 1) : Nat) : ℝ) :=
            Nat.cast_lt.mpr hsumLt
          rw [Nat.cast_mul] at hcast
          linarith
        have hMlt : (M : ℝ) < ((pairCap + 1 : Nat) : ℝ) := lt_of_le_of_lt hcard hlt_real
        have hMnat : M < pairCap + 1 := by exact_mod_cast hMlt
        omega
      · simp at hchk
    · simp at hchk
  · simp at hchk

/-! ## Section 4b: Pure-Integer General Spherical-Code LP Checker (`checkDelsarteGenI`) -/

/-- Build `-D_L * ∑_{k=0}^L w_k * P_k^{(d)}(t)` in `ℤ[t]`. -/
def buildGegNegAux (d degMax : Nat) : Nat → List Nat → List Int
  | _, [] => []
  | k, wk :: rest =>
    let sc : Int := -((wk * gegDenQuot d k degMax : Nat) : Int)
    polyAddI (polyScaleI sc (gegPolyI d k)) (buildGegNegAux d degMax (k + 1) rest)

private theorem polyEvalR_buildGegNegAux {d : Nat} (hd : 2 ≤ d) (degMax : Nat) :
    ∀ (k0 : Nat) (ws : List Nat) (_hle : k0 + ws.length - 1 ≤ degMax) (t : ℝ),
      polyEvalR (buildGegNegAux d degMax k0 ws) t =
        -((gegDen d degMax : ℝ) *
          ∑ i : Fin ws.length, ((ws[i.val] : Nat) : ℝ) * gegVal d (k0 + i.val) t)
  | _, [], _, _ => by simp [buildGegNegAux, polyEvalR]
  | k0, wk :: rest, hle, t => by
      simp only [buildGegNegAux, polyEvalR_add, polyEvalR_scale, polyEvalR_gegPolyI hd,
        List.length_cons, Fin.sum_univ_succ]
      have h0 : k0 ≤ degMax := by simp only [List.length_cons] at hle; omega
      have hq0 : (gegDen d k0 : ℝ) * (gegDenQuot d k0 degMax : ℝ) = (gegDen d degMax : ℝ) := by
        exact_mod_cast gegDen_mul_quot d h0
      cases rest with
      | nil =>
        simp only [buildGegNegAux, polyEvalR, add_zero, List.length_nil, Finset.univ_eq_empty,
          Finset.sum_empty, Fin.val_zero, List.getElem_cons_zero]
        push_cast
        calc
          -((wk : ℝ) * (gegDenQuot d k0 degMax : ℝ)) * ((gegDen d k0 : ℝ) * gegVal d k0 t)
              = -((gegDen d k0 : ℝ) * (gegDenQuot d k0 degMax : ℝ) * ((wk : ℝ) * gegVal d k0 t)) := by ring
          _ = -((gegDen d degMax : ℝ) * ((wk : ℝ) * gegVal d k0 t)) := by rw [hq0]
      | cons w1 rest' =>
        have hrec := polyEvalR_buildGegNegAux hd degMax (k0 + 1) (w1 :: rest')
          (by simp only [List.length_cons] at hle ⊢; omega) t
        rw [hrec]
        have hsum_eq :
            ∑ i : Fin (w1 :: rest').length, (((w1 :: rest')[i.val] : Nat) : ℝ) * gegVal d (k0 + 1 + i.val) t =
            ∑ i : Fin (w1 :: rest').length, (((wk :: w1 :: rest')[i.succ.val] : Nat) : ℝ) * gegVal d (k0 + i.succ.val) t := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hk : k0 + 1 + i.val = k0 + (i.val + 1) := by omega
          simp [Fin.val_succ, hk]
        rw [hsum_eq]
        simp only [Fin.val_zero, Nat.add_zero, List.getElem_cons_zero]
        push_cast
        calc
          -((wk : ℝ) * (gegDenQuot d k0 degMax : ℝ)) * ((gegDen d k0 : ℝ) * gegVal d k0 t) +
            -((gegDen d degMax : ℝ) *
              ∑ i : Fin (w1 :: rest').length,
                (((wk :: w1 :: rest')[i.succ.val] : Nat) : ℝ) * gegVal d (k0 + i.succ.val) t)
              = -((gegDen d k0 : ℝ) * (gegDenQuot d k0 degMax : ℝ) * ((wk : ℝ) * gegVal d k0 t)) +
                -((gegDen d degMax : ℝ) *
                  ∑ i : Fin (w1 :: rest').length,
                    (((wk :: w1 :: rest')[i.succ.val] : Nat) : ℝ) * gegVal d (k0 + i.succ.val) t) := by ring
          _ = -((gegDen d degMax : ℝ) *
                ((wk : ℝ) * gegVal d k0 t +
                  ∑ i : Fin (w1 :: rest').length,
                    (((wk :: w1 :: rest')[i.succ.val] : Nat) : ℝ) * gegVal d (k0 + i.succ.val) t)) := by
                rw [hq0]; ring

/-- Shift polynomial `P(t)` to `Q(x) = P(x - 1)` in `ℤ[x]` (mapping `t ∈ [-1, c]` to `x ∈ [0, 1 + c]`). -/
def polyShiftMinusOneI : List Int → List Int
  | [] => []
  | c :: rest => polyAddI [c] (polyMulI [-1, 1] (polyShiftMinusOneI rest))

theorem polyEvalR_shiftMinusOneI (p : List Int) (x : ℝ) :
    polyEvalR (polyShiftMinusOneI p) x = polyEvalR p (x - 1) := by
  induction p with
  | nil => rfl
  | cons c rest ih =>
    simp only [polyShiftMinusOneI, polyEvalR_add, polyEvalR_mul, polyEvalR, ih]
    ring

/-- Pure-integer general (non-antipodal) Delsarte LP certificate for `⟨u_i, u_j⟩ ≤ cNum / cDen` (`0 ≤ cNum`). -/
structure DelsarteGenCertI where
  weights : List Nat
  wSos : SosWitnessI

def checkDelsarteGenI (d cNum cDen cardCap : Nat) (cert : DelsarteGenCertI) : Bool :=
  if decide (2 ≤ d) && decide (0 < cDen) && decide (0 < cert.weights.length) then
    let w0 := cert.weights.headD 0
    if decide (0 < w0) && decide (cert.weights.sum < w0 * (cardCap + 1)) then
      let degMax := cert.weights.length - 1
      let Fraw := buildGegNegAux d degMax 0 cert.weights
      let Fshift := polyShiftMinusOneI Fraw
      checkSosI (polyMobiusIntervalI Fshift 0 (cDen + cNum) cDen) cert.wSos
    else false
  else false

/-- **Soundness of `checkDelsarteGenI`**: certifies `N ≤ cardCap` for general non-antipodal spherical codes. -/
theorem checkDelsarteGenI_sound {d N cNum cDen cardCap : Nat} (cert : DelsarteGenCertI)
    (hchk : checkDelsarteGenI d cNum cDen cardCap cert = true)
    (u : Fin N → Fin d → ℝ)
    (hnorm : ∀ i : Fin N, ∑ a : Fin d, (u i a) ^ 2 = 1)
    (hip : ∀ i j : Fin N, i ≠ j → ∑ a : Fin d, u i a * u j a ≤ (cNum : ℝ) / (cDen : ℝ)) :
    N ≤ cardCap := by
  unfold checkDelsarteGenI at hchk
  split at hchk
  · rename_i h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    rcases h1 with ⟨⟨hd, hcD⟩, hwLen⟩
    dsimp only at hchk
    split at hchk
    · rename_i h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      rcases h2 with ⟨hw0, hsumLt⟩
      set degMax := cert.weights.length - 1
      set Fraw := buildGegNegAux d degMax 0 cert.weights
      set Fshift := polyShiftMinusOneI Fraw
      let L := cert.weights.length - 1
      have hlen : cert.weights.length = L + 1 := by omega
      let w : Fin (L + 1) → ℝ := fun k => ((cert.weights[k.val]'(by omega) : Nat) : ℝ)
      have hw_nn : ∀ k : Fin (L + 1), 0 ≤ w k := fun k => Nat.cast_nonneg _
      have hw0_eq : w ⟨0, Nat.zero_lt_succ L⟩ = (cert.weights.headD 0 : ℝ) := by
        cases hws : cert.weights with
        | nil => rw [hws] at hwLen; simp at hwLen
        | cons a rest => simp [w, hws]
      have hw0_pos : 0 < w ⟨0, Nat.zero_lt_succ L⟩ := by rw [hw0_eq]; exact_mod_cast hw0
      have hFshift_nn := checkIntervalNonnegI_sound Fshift 0 (cDen + cNum) cDen cert.wSos hcD
        (by omega) hchk
      have hf_le : ∀ t : ℝ, -1 ≤ t → t ≤ (cNum : ℝ) / (cDen : ℝ) →
          ∑ k : Fin (L + 1), w k * gegVal d k.val t ≤ 0 := by
        intro t ht1 htc
        have hx_lo : (0 : ℝ) / (cDen : ℝ) ≤ t + 1 := by simp; linarith
        have hx_hi : t + 1 ≤ ((cDen + cNum : Nat) : ℝ) / (cDen : ℝ) := by
          have hcDR : (0 : ℝ) < (cDen : ℝ) := by exact_mod_cast hcD
          rw [Nat.cast_add, add_div, div_self hcDR.ne']; linarith
        have hnn := hFshift_nn (t + 1) hx_lo hx_hi
        rw [polyEvalR_shiftMinusOneI, show t + 1 - 1 = t by ring,
          polyEvalR_buildGegNegAux hd degMax 0 cert.weights (by dsimp [degMax]; omega) t] at hnn
        have hDpos : (0 : ℝ) < (gegDen d degMax : ℝ) := by exact_mod_cast gegDen_pos hd degMax
        have hsum_cast :
            (∑ i : Fin cert.weights.length, ((cert.weights[i.val] : Nat) : ℝ) * gegVal d (0 + i.val) t) =
            ∑ k : Fin (L + 1), w k * gegVal d k.val t := by
          refine Finset.sum_bij'
            (fun i _ => ⟨i.val, by omega⟩) (fun k _ => ⟨k.val, by omega⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
            (fun _ _ => rfl) (fun _ _ => rfl) (fun i _ => by simp [w])
        rw [hsum_cast] at hnn
        have hneg : 0 ≤ (gegDen d degMax : ℝ) * -(∑ k : Fin (L + 1), w k * gegVal d k.val t) := by
          linarith
        have := nonneg_of_mul_nonneg_right hneg hDpos
        linarith
      have hcard := delsarte_general_card_le hd u hnorm hip w hw_nn hw0_pos hf_le
      have hsum_eq : (∑ k : Fin (L + 1), w k) = (cert.weights.sum : ℝ) := by
        rw [list_sum_eq_fin_sum]
        refine Finset.sum_bij'
          (fun k _ => ⟨k.val, by omega⟩) (fun i _ => ⟨i.val, by omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun k _ => by simp [w])
      rw [hsum_eq, hw0_eq] at hcard
      have hlt_real : (cert.weights.sum : ℝ) / (cert.weights.headD 0 : ℝ) < ((cardCap + 1 : Nat) : ℝ) := by
        rw [div_lt_iff₀ (by exact_mod_cast hw0)]
        have hcast : (cert.weights.sum : ℝ) < ((cert.weights.headD 0 * (cardCap + 1) : Nat) : ℝ) :=
          Nat.cast_lt.mpr hsumLt
        rw [Nat.cast_mul] at hcast
        linarith
      have hNlt : (N : ℝ) < ((cardCap + 1 : Nat) : ℝ) := lt_of_le_of_lt hcard hlt_real
      have hNnat : N < cardCap + 1 := by exact_mod_cast hNlt
      omega
    · simp at hchk
  · simp at hchk

/-! ## Section 5: Kernel `decide` Sanity Test (`E_8` Exact Antipodal Kissing Number `120` Pairs = `240` Vectors) -/

/-- Exact `E_8` Delsarte polynomial `1*P_0 + 35*P_2 + 84*P_4 = 160 * t^2 * (t^2 - 1/4) ≤ 0` on `t² ∈ [0, 1/4]`. -/
private def e8AntiCert : DelsarteAntiCertI where
  weights := [1, 35, 84]
  wSos := ⟨1, [], [], [], [0, 80640, 0]⟩

private theorem e8AntiCert_ok : checkDelsarteAntiI 8 1 4 120 e8AntiCert = true := by decide

/-- Formal kernel proof that any antipodal spherical code on `S^7` with `|⟨u_i, u_j⟩| ≤ 1/2`
has at most `120` antipodal pairs (`240` vectors, sharp for `E_8`). -/
theorem e8_antipodal_kissing_le_120 {M : Nat} (u : Fin M → Fin 8 → ℝ)
    (hnorm : ∀ i : Fin M, ∑ a : Fin 8, (u i a) ^ 2 = 1)
    (hip : ∀ i j : Fin M, i ≠ j → (∑ a : Fin 8, u i a * u j a) ^ 2 ≤ (1 : ℝ) / 4) :
    M ≤ 120 :=
  checkDelsarteAntiI_sound e8AntiCert e8AntiCert_ok u hnorm (by simpa using hip)

end HermiteSVP.Bkz.DelsarteSpherical
