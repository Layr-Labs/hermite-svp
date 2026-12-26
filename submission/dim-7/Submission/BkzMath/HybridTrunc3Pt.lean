import Submission.BkzMath.Zubrilina

/-!
# Hybrid Zubrilina (2026) `2Λ` + Compactly Truncated Lattice Three-Point SDP Bound (`HybridTrunc3Pt`)

This module proves the master theorem `hybridTrunc3Pt_upperTriangular`, combining:
1. A 1D Laguerre-Gaussian radial function `f₂(x) = P₂(τ₀ |x|²) e^{-τ₀ |x|² / 2}` via
   `CohnElkies.laguerre_poisson_upperTriangular` (zero 2D Fourier transform!).
2. A compactly truncated `O(d)`-invariant positive-definite 3-point lattice kernel
   `f₃(x, y) = p₃(|x|², |y|², ⟨x, y⟩) e^{-τ₀ (|x|² + |y|²) / 2}` supported on the finite
   lattice ball `S = {v ∈ ℤ^d : |y(v)|² < E_r}`, where `p₃` is a sum of rank-1 squares
   weighted by integer-normalized homogeneous Gegenbauer polynomials `G2_ℓ(|x|², |y|², ⟨x, y⟩)`.
3. Purely algebraic finite-dimensional harmonic tensor proof of `gegenbauerHomogInt_psd`
   (zero spherical harmonics, zero measure theory, zero integrals — strictly elementary `Finset`
   sums over `Fin ℓ → Fin d`!).
4. Lattice closure (`|x ± y|² ≥ 1` for distinct non-opposite `x, y ∈ Λ \ {0}`) plus
   1D antipodal nonpositivity `p₃(s, s, -s) ≤ 0` and Zubrilina's `2Λ` parity-coset bound
   (`Zubrilina.zubrilina_fset_sum_le`) on the combined radial envelope
   `h(v) = f₂(y v) + 1_{|y v|² < E_r} (2 f₃(y v, 0) + f₃(y v, y v))`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz.HybridTrunc3Pt

open scoped BigOperators Nat
open HermiteSVP.Bkz.CohnElkies
open HermiteSVP.Bkz.Zubrilina

/-! ## Section 1: Homogeneous Gegenbauer Polynomials (Real & Integer-Normalized) -/

/-- Normalized homogeneous Gegenbauer polynomial `H_ℓ(u, v, t)` satisfying `H_ℓ(s, s, s) = s^ℓ`. -/
noncomputable def gegenbauerHomog (d : Nat) : Nat → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 1
  | 1, _, _, t => t
  | m + 2, u, v, t =>
      (((2 * m + d : Nat) : ℝ) * t * gegenbauerHomog d (m + 1) u v t -
        ((m + 1 : Nat) : ℝ) * (u * v) * gegenbauerHomog d m u v t) /
      ((m + d - 1 : Nat) : ℝ)

/-- Exact positive integer normalization factor `D2_ℓ` clearing all denominators of `2^ℓ H_ℓ`. -/
def gegenbauerD2 (d : Nat) : Nat → Nat
  | 0 => 1
  | 1 => 2 * (d - 2)
  | m + 2 => 2 * (m + d - 1) * gegenbauerD2 d (m + 1)

theorem gegenbauerD2_pos {d : Nat} (hd : 3 ≤ d) : ∀ ℓ : Nat, 0 < gegenbauerD2 d ℓ
  | 0 => by simp [gegenbauerD2]
  | 1 => by simp [gegenbauerD2]; omega
  | m + 2 => by
      simp only [gegenbauerD2]
      exact Nat.mul_pos (by omega) (gegenbauerD2_pos hd (m + 1))

/-- Integer-normalized homogeneous Gegenbauer polynomial `G2_ℓ(u, v, t) = D2_ℓ * H_ℓ(u, v, t)`
(so `G2_ℓ` is an exact integer polynomial in `4 u v` and `t`). -/
noncomputable def gegenbauerHomogInt (d : Nat) : Nat → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 1
  | 1, _, _, t => (2 * (d - 2) : Nat) * t
  | m + 2, u, v, t =>
      ((2 * (2 * m + d) : Nat) : ℝ) * t * gegenbauerHomogInt d (m + 1) u v t -
        (((m + 1) * (m + d - 2) : Nat) : ℝ) * (4 * u * v) * gegenbauerHomogInt d m u v t

theorem gegenbauerHomogInt_eq {d : Nat} (hd : 3 ≤ d) (u v t : ℝ) :
    ∀ ℓ : Nat, gegenbauerHomogInt d ℓ u v t = (gegenbauerD2 d ℓ : ℝ) * gegenbauerHomog d ℓ u v t := by
  intro ℓ
  induction ℓ using Nat.strongRecOn with
  | ind ℓ ih =>
    match ℓ with
    | 0 => simp [gegenbauerHomogInt, gegenbauerD2, gegenbauerHomog]
    | 1 => simp [gegenbauerHomogInt, gegenbauerD2, gegenbauerHomog]
    | m + 2 =>
      rw [gegenbauerHomogInt, gegenbauerD2, gegenbauerHomog]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      have hden : ((m + d - 1 : Nat) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m + d - 1 ≠ 0)
      have hd2_step : (gegenbauerD2 d (m + 1) : ℝ) =
          (2 : ℝ) * ((m + d - 2 : Nat) : ℝ) * (gegenbauerD2 d m : ℝ) := by
        cases m with
        | zero => simp [gegenbauerD2]
        | succ k =>
          simp only [gegenbauerD2, Nat.cast_mul, Nat.cast_ofNat]
          have : k + 1 + d - 2 = k + d - 1 := by omega
          rw [this]
      push_cast
      rw [hd2_step]
      field_simp [hden]
      ring

theorem gegenbauerHomogInt_symm (d : Nat) (u v t : ℝ) :
    ∀ ℓ : Nat, gegenbauerHomogInt d ℓ u v t = gegenbauerHomogInt d ℓ v u t := by
  intro ℓ
  induction ℓ using Nat.strongRecOn with
  | ind ℓ ih =>
    match ℓ with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      simp only [gegenbauerHomogInt, ih (m + 1) (by omega), ih m (by omega)]
      ring

theorem gegenbauerHomog_diag {d : Nat} (hd : 3 ≤ d) (s : ℝ) :
    ∀ ℓ : Nat, gegenbauerHomog d ℓ s s s = s ^ ℓ := by
  intro ℓ
  induction ℓ using Nat.strongRecOn with
  | ind ℓ ih =>
    match ℓ with
    | 0 => simp [gegenbauerHomog]
    | 1 => simp [gegenbauerHomog]
    | m + 2 =>
      rw [gegenbauerHomog, ih (m + 1) (by omega), ih m (by omega)]
      have hden : ((m + d - 1 : Nat) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m + d - 1 ≠ 0)
      have hsub : ((m + d - 1 : Nat) : ℝ) = (m : ℝ) + (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hnum : ((2 * m + d : Nat) : ℝ) = 2 * (m : ℝ) + (d : ℝ) := by push_cast; ring
      rw [hsub] at hden ⊢
      rw [hnum]
      push_cast
      field_simp [hden]
      ring

theorem gegenbauerHomog_anti {d : Nat} (hd : 3 ≤ d) (s : ℝ) :
    ∀ ℓ : Nat, gegenbauerHomog d ℓ s s (-s) = (-1 : ℝ) ^ ℓ * s ^ ℓ := by
  intro ℓ
  induction ℓ using Nat.strongRecOn with
  | ind ℓ ih =>
    match ℓ with
    | 0 => simp [gegenbauerHomog]
    | 1 => simp [gegenbauerHomog]
    | m + 2 =>
      rw [gegenbauerHomog, ih (m + 1) (by omega), ih m (by omega)]
      have hden : ((m + d - 1 : Nat) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m + d - 1 ≠ 0)
      have hsub : ((m + d - 1 : Nat) : ℝ) = (m : ℝ) + (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hnum : ((2 * m + d : Nat) : ℝ) = 2 * (m : ℝ) + (d : ℝ) := by push_cast; ring
      rw [hsub] at hden ⊢
      rw [hnum]
      push_cast
      field_simp [hden]
      ring

theorem gegenbauerHomogInt_diag {d : Nat} (hd : 3 ≤ d) (s : ℝ) (ℓ : Nat) :
    gegenbauerHomogInt d ℓ s s s = (gegenbauerD2 d ℓ : ℝ) * s ^ ℓ := by
  rw [gegenbauerHomogInt_eq hd, gegenbauerHomog_diag hd]

theorem gegenbauerHomogInt_anti {d : Nat} (hd : 3 ≤ d) (s : ℝ) (ℓ : Nat) :
    gegenbauerHomogInt d ℓ s s (-s) = (-1 : ℝ) ^ ℓ * (gegenbauerD2 d ℓ : ℝ) * s ^ ℓ := by
  rw [gegenbauerHomogInt_eq hd, gegenbauerHomog_anti hd]; ring

theorem gegenbauerHomogInt_axis (d : Nat) (s : ℝ) :
    ∀ ℓ : Nat, gegenbauerHomogInt d ℓ s 0 0 = if ℓ = 0 then 1 else 0
  | 0 => by simp [gegenbauerHomogInt]
  | 1 => by simp [gegenbauerHomogInt]
  | m + 2 => by simp [gegenbauerHomogInt]

/-! ## Section 2: Pure-Algebraic Harmonic Symmetric Tensor Proof of `gegenbauerHomogInt_psd` -/

/-- Equivalence `(Fin d × (Fin n → Fin d)) ≃ (Fin (n + 1) → Fin d)` via `Fin.insertNth`. -/
private def piInsertEquiv {d n : Nat} (p : Fin (n + 1)) :
    (Fin d × (Fin n → Fin d)) ≃ (Fin (n + 1) → Fin d) where
  toFun := fun x => Fin.insertNth (α := fun _ => Fin d) p x.1 x.2
  invFun := fun i => (i p, fun k => i (p.succAbove k))
  left_inv := by
    rintro ⟨a, j⟩
    ext
    · simp [Fin.insertNth_apply_same]
    · simp [Fin.insertNth_apply_succAbove]
  right_inv := by
    intro i; ext k
    by_cases hk : k = p
    · subst hk; simp [Fin.insertNth_apply_same]
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hk
      simp [Fin.insertNth_apply_succAbove]

/-- Induced permutation on `Fin n` obtained by deleting index `p` from `σ : Equiv.Perm (Fin (n+1))`. -/
private noncomputable def permDrop {n : Nat} (σ : Equiv.Perm (Fin (n + 1))) (p : Fin (n + 1)) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun k =>
      (Fin.exists_succAbove_eq (x := σ (p.succAbove k)) (y := σ p)
        (fun h => Fin.succAbove_ne p k (σ.injective h))).choose)
    (by
      have hinj : Function.Injective (fun k : Fin n =>
          (Fin.exists_succAbove_eq (x := σ (p.succAbove k)) (y := σ p)
            (fun h => Fin.succAbove_ne p k (σ.injective h))).choose) := by
        intro k₁ k₂ h
        dsimp only at h
        have h1 := (Fin.exists_succAbove_eq (x := σ (p.succAbove k₁)) (y := σ p)
            (fun h0 => Fin.succAbove_ne p k₁ (σ.injective h0))).choose_spec
        have h2 := (Fin.exists_succAbove_eq (x := σ (p.succAbove k₂)) (y := σ p)
            (fun h0 => Fin.succAbove_ne p k₂ (σ.injective h0))).choose_spec
        have heq : σ (p.succAbove k₁) = σ (p.succAbove k₂) := by rw [← h1, ← h2, h]
        exact Fin.succAbove_right_injective (σ.injective heq)
      exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)

private theorem permDrop_spec {n : Nat} (σ : Equiv.Perm (Fin (n + 1))) (p : Fin (n + 1)) (k : Fin n) :
    (σ p).succAbove (permDrop σ p k) = σ (p.succAbove k) := by
  dsimp only [permDrop, Equiv.ofBijective_apply]
  exact (Fin.exists_succAbove_eq (x := σ (p.succAbove k)) (y := σ p)
    (fun h => Fin.succAbove_ne p k (σ.injective h))).choose_spec

/-- Contraction coefficient `c_m = (d + m - 3) / (d + 2m - 4)` (`c_1 = 1, c_2 = (d-1)/d, ...`). -/
private noncomputable def cCoeff (d m : Nat) : ℝ :=
  ((d + m - 3 : Nat) : ℝ) / ((d + 2 * m - 4 : Nat) : ℝ)

/-- Ordered-pair trace subtraction coefficient `β_ℓ = c_{ℓ+1} / ((ℓ + 2)(d + 2ℓ))`. -/
private noncomputable def betaCoeff (d ℓ : Nat) : ℝ :=
  cCoeff d (ℓ + 1) / (((ℓ + 2 : Nat) : ℝ) * ((d + 2 * ℓ : Nat) : ℝ))

/-- Positive scale `γ_ℓ` relating `⟨harmT d ℓ x, y^{⊗ ℓ}⟩ = γ_ℓ * H_ℓ(|x|², |y|², ⟨x, y⟩)`. -/
private noncomputable def gammaCoeff (d : Nat) : Nat → ℝ
  | 0 => 1
  | 1 => 1
  | m + 2 => gammaCoeff d (m + 1) * (((d + m - 1 : Nat) : ℝ) / ((d + 2 * m : Nat) : ℝ))

private theorem gammaCoeff_pos {d : Nat} (hd : 3 ≤ d) : ∀ ℓ : Nat, 0 < gammaCoeff d ℓ
  | 0 => by simp [gammaCoeff]
  | 1 => by simp [gammaCoeff]
  | m + 2 => by
      simp only [gammaCoeff]
      refine mul_pos (gammaCoeff_pos hd (m + 1)) (div_pos ?_ ?_)
      · exact_mod_cast (by omega : 0 < d + m - 1)
      · exact_mod_cast (by omega : 0 < d + 2 * m)

/-- Explicit harmonic symmetric projection `A_ℓ(x) : (Fin ℓ → Fin d) → ℝ` of `x^{⊗ ℓ}`. -/
private noncomputable def harmT (d : Nat) : (ℓ : Nat) → (Fin d → ℝ) → (Fin ℓ → Fin d) → ℝ
  | 0, _, _ => 1
  | 1, x, i => x (i 0)
  | ℓ + 2, x, i =>
      (1 / ((ℓ + 2 : Nat) : ℝ)) *
        (∑ p : Fin (ℓ + 2), x (i p) * harmT d (ℓ + 1) x (i ∘ p.succAbove)) -
      betaCoeff d ℓ * (∑ a : Fin d, (x a) ^ 2) *
        (∑ p : Fin (ℓ + 2), ∑ q : Fin (ℓ + 1),
          (if i p = i (p.succAbove q) then (1 : ℝ) else 0) *
            harmT d ℓ x (i ∘ p.succAbove ∘ q.succAbove))

private theorem harmT_symm (d : Nat) (x : Fin d → ℝ) :
    ∀ (ℓ : Nat) (i : Fin ℓ → Fin d) (σ : Equiv.Perm (Fin ℓ)),
      harmT d ℓ x (i ∘ σ) = harmT d ℓ x i := by
  intro ℓ
  induction ℓ using Nat.strongRecOn with
  | ind ℓ ih =>
    match ℓ with
    | 0 => intro i σ; rfl
    | 1 =>
      intro i σ
      simp only [harmT, Function.comp_apply]
      have h0 : σ 0 = 0 := Subsingleton.elim _ _
      rw [h0]
    | m + 2 =>
      intro i σ
      unfold harmT
      congr 1
      · congr 1
        have h1 : ∀ p : Fin (m + 2),
            x ((i ∘ σ) p) * harmT d (m + 1) x ((i ∘ σ) ∘ p.succAbove) =
              x (i (σ p)) * harmT d (m + 1) x (i ∘ (σ p).succAbove) := by
          intro p
          have hcomp : (i ∘ σ) ∘ p.succAbove = (i ∘ (σ p).succAbove) ∘ (permDrop σ p) := by
            ext k; simp [Function.comp_apply, permDrop_spec]
          rw [hcomp, ih (m + 1) (by omega)]
          rfl
        simp_rw [h1]
        exact Equiv.sum_comp σ (fun p => x (i p) * harmT d (m + 1) x (i ∘ p.succAbove))
      · congr 1
        have h2 : ∀ p : Fin (m + 2),
            (∑ q : Fin (m + 1),
              (if (i ∘ σ) p = (i ∘ σ) (p.succAbove q) then (1 : ℝ) else 0) *
                harmT d m x ((i ∘ σ) ∘ p.succAbove ∘ q.succAbove)) =
            (∑ q' : Fin (m + 1),
              (if i (σ p) = i ((σ p).succAbove q') then (1 : ℝ) else 0) *
                harmT d m x (i ∘ (σ p).succAbove ∘ q'.succAbove)) := by
          intro p
          let τ := permDrop σ p
          have hq : ∀ q : Fin (m + 1),
              (if (i ∘ σ) p = (i ∘ σ) (p.succAbove q) then (1 : ℝ) else 0) *
                  harmT d m x ((i ∘ σ) ∘ p.succAbove ∘ q.succAbove) =
              (if i (σ p) = i ((σ p).succAbove (τ q)) then (1 : ℝ) else 0) *
                  harmT d m x (i ∘ (σ p).succAbove ∘ (τ q).succAbove) := by
            intro q
            have harg : σ (p.succAbove q) = (σ p).succAbove (τ q) := (permDrop_spec σ p q).symm
            have hcomp : (i ∘ σ) ∘ p.succAbove ∘ q.succAbove =
                (i ∘ (σ p).succAbove ∘ (τ q).succAbove) ∘ (permDrop τ q) := by
              ext k
              simp only [Function.comp_apply]
              rw [permDrop_spec τ q k, ← permDrop_spec σ p (q.succAbove k)]
            rw [hcomp, ih m (by omega)]
            simp only [Function.comp_apply, harg]
          simp_rw [hq]
          exact Equiv.sum_comp τ (fun q' =>
            (if i (σ p) = i ((σ p).succAbove q') then (1 : ℝ) else 0) *
              harmT d m x (i ∘ (σ p).succAbove ∘ q'.succAbove))
        simp_rw [h2]
        exact Equiv.sum_comp σ (fun p => ∑ q' : Fin (m + 1),
          (if i p = i (p.succAbove q') then (1 : ℝ) else 0) *
            harmT d m x (i ∘ p.succAbove ∘ q'.succAbove))

/-- Swapping `0` into any position `s` permutes `Fin.cons (j s) (j ∘ s.succAbove)` back to `j`. -/
private theorem harmT_cons_succAbove {d n : Nat} (x : Fin d → ℝ)
    (j : Fin (n + 1) → Fin d) (s : Fin (n + 1)) :
    harmT d (n + 1) x (Fin.cons (α := fun _ => Fin d) (j s) (j ∘ s.succAbove)) = harmT d (n + 1) x j := by
  let f : Fin (n + 1) → Fin (n + 1) := Fin.cons (α := fun _ => Fin (n + 1)) s (fun k => s.succAbove k)
  let σ : Equiv.Perm (Fin (n + 1)) :=
    Equiv.ofBijective f
      (by
        have hinj : Function.Injective f := by
          intro a b hab
          induction a using Fin.cases with
          | zero =>
            induction b using Fin.cases with
            | zero => rfl
            | succ b' =>
              exfalso; dsimp only [f] at hab; rw [Fin.cons_zero, Fin.cons_succ] at hab
              exact Fin.succAbove_ne s b' hab.symm
          | succ a' =>
            induction b using Fin.cases with
            | zero =>
              exfalso; dsimp only [f] at hab; rw [Fin.cons_zero, Fin.cons_succ] at hab
              exact Fin.succAbove_ne s a' hab
            | succ b' =>
              dsimp only [f] at hab; rw [Fin.cons_succ, Fin.cons_succ] at hab
              exact congrArg Fin.succ (Fin.succAbove_right_injective hab)
        exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)
  have hcomp : Fin.cons (α := fun _ => Fin d) (j s) (j ∘ s.succAbove) = j ∘ σ := by
    funext k
    have hσ : σ k = f k := rfl
    simp only [Function.comp_apply, hσ]
    induction k using Fin.cases with
    | zero => simp [f]
    | succ k' => simp [f]
  rw [hcomp]
  exact harmT_symm d x (n + 1) j σ

/-- Strong induction proving simultaneous contraction with `x` and `(0, 1)`-tracelessness. -/
private theorem harmT_contract_and_traceless {d : Nat} (hd : 3 ≤ d) (x : Fin d → ℝ) :
    ∀ ℓ : Nat,
      (∀ (j : Fin ℓ → Fin d),
        ∑ a : Fin d, x a * harmT d (ℓ + 1) x (Fin.cons a j) =
          cCoeff d (ℓ + 1) * (∑ a : Fin d, (x a) ^ 2) * harmT d ℓ x j) ∧
      (∀ (m : Nat) (_hm : ℓ = m + 1) (j : Fin m → Fin d),
        ∑ a : Fin d, harmT d (m + 2) x (Fin.cons a (Fin.cons a j)) = 0) := by
  intro ℓ
  induction ℓ using Nat.strongRecOn with
  | ind ℓ ih =>
    match ℓ with
    | 0 =>
      constructor
      · intro j
        have hc1 : cCoeff d 1 = 1 := by
          unfold cCoeff
          have h1 : d + 1 - 3 = d - 2 := by omega
          have h2 : d + 2 * 1 - 4 = d - 2 := by omega
          rw [h1, h2]
          exact div_self (by exact_mod_cast (by omega : d - 2 ≠ 0))
        rw [hc1, one_mul]
        simp only [harmT, Fin.cons_zero, mul_one, sq]
      · intro m hm; omega
    | k + 1 =>
      have ih_con_k := (ih k (by omega)).1
      have ih_tr_all : ∀ (m : Nat), m < k → ∀ (j : Fin m → Fin d),
          ∑ a : Fin d, harmT d (m + 2) x (Fin.cons a (Fin.cons a j)) = 0 :=
        fun m hm j => (ih (m + 1) (by omega)).2 m rfl j
      -- Part A: Tracelessness at level `k + 2`
      have htr_succ : ∀ j : Fin k → Fin d,
          ∑ a : Fin d, harmT d (k + 2) x (Fin.cons a (Fin.cons a j)) = 0 := by
        intro j
        simp only [harmT, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hS1 :
            (∑ a : Fin d, ∑ p : Fin (k + 2),
              x ((Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) p) *
                harmT d (k + 1) x ((Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) ∘ p.succAbove)) =
            2 * cCoeff d (k + 1) * (∑ a : Fin d, (x a) ^ 2) * harmT d k x j := by
          cases k with
          | zero =>
            have hsplit : ∀ a : Fin d,
                (∑ p : Fin 2,
                  x ((Fin.cons a (Fin.cons a j) : Fin 2 → Fin d) p) *
                    harmT d 1 x ((Fin.cons a (Fin.cons a j) : Fin 2 → Fin d) ∘ p.succAbove)) =
                2 * (x a * harmT d 1 x (Fin.cons a j)) := by
              intro a
              rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
              have h0 : Fin.cons (α := fun _ => Fin d) a (Fin.cons (α := fun _ => Fin d) a j) ∘
                  (0 : Fin 2).succAbove = Fin.cons (α := fun _ => Fin d) a j := by
                ext t; simp [Fin.succAbove_zero]
              have h1 : Fin.cons (α := fun _ => Fin d) a (Fin.cons (α := fun _ => Fin d) a j) ∘
                  ((0 : Fin 1).succ).succAbove = Fin.cons (α := fun _ => Fin d) a j := by
                ext t; induction t using Fin.cases with
                | zero => simp [Fin.succAbove]
                | succ t' => exact Fin.elim0 t'
              simp only [Fin.cons_zero, Fin.cons_succ, h0, h1, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
              ring
            simp_rw [hsplit, ← Finset.mul_sum]
            rw [ih_con_k j]; ring
          | succ k' =>
            have hsplit : ∀ a : Fin d,
                (∑ p : Fin (k' + 3),
                  x ((Fin.cons a (Fin.cons a j) : Fin (k' + 3) → Fin d) p) *
                    harmT d (k' + 2) x ((Fin.cons a (Fin.cons a j) : Fin (k' + 3) → Fin d) ∘ p.succAbove)) =
                2 * (x a * harmT d (k' + 2) x (Fin.cons a j)) +
                  ∑ r : Fin (k' + 1), x (j r) *
                    harmT d (k' + 2) x (Fin.cons a (Fin.cons a (j ∘ r.succAbove))) := by
              intro a
              rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
              have h0 : Fin.cons (α := fun _ => Fin d) a (Fin.cons (α := fun _ => Fin d) a j) ∘
                  (0 : Fin (k' + 3)).succAbove = Fin.cons (α := fun _ => Fin d) a j := by
                ext t; simp [Fin.succAbove_zero]
              have h1 : Fin.cons (α := fun _ => Fin d) a (Fin.cons (α := fun _ => Fin d) a j) ∘
                  ((0 : Fin (k' + 2)).succ).succAbove = Fin.cons (α := fun _ => Fin d) a j := by
                funext t; induction t using Fin.cases with
                | zero => simp [Fin.succ_succAbove_zero]
                | succ t' => simp [Fin.succ_succAbove_succ, Fin.succAbove_zero]
              have hr : ∀ r : Fin (k' + 1),
                  Fin.cons (α := fun _ => Fin d) a (Fin.cons (α := fun _ => Fin d) a j) ∘ r.succ.succ.succAbove =
                    Fin.cons (α := fun _ => Fin d) a (Fin.cons (α := fun _ => Fin d) a (j ∘ r.succAbove)) := by
                intro r; funext t
                induction t using Fin.cases with
                | zero => simp [Fin.succ_succAbove_zero]
                | succ t₁ =>
                  induction t₁ using Fin.cases with
                  | zero => simp [Fin.succ_succAbove_succ, Fin.succ_succAbove_zero]
                  | succ t₂ => simp [Fin.succ_succAbove_succ, Function.comp_apply]
              simp only [Fin.cons_zero, Fin.cons_succ, h0, h1, hr]
              ring
            simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [Finset.sum_comm]
            have htail : (∑ r : Fin (k' + 1), ∑ a : Fin d,
                x (j r) * harmT d (k' + 2) x (Fin.cons a (Fin.cons a (j ∘ r.succAbove)))) = 0 := by
              refine Finset.sum_eq_zero fun r _ => ?_
              rw [← Finset.mul_sum, ih_tr_all k' (by omega) (j ∘ r.succAbove), mul_zero]
            rw [htail, add_zero, ih_con_k j]; ring
        have hS2 :
            (∑ a : Fin d, ∑ p : Fin (k + 2), ∑ q : Fin (k + 1),
              (if (Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) p =
                  (Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) (p.succAbove q) then (1 : ℝ) else 0) *
                harmT d k x ((Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) ∘ p.succAbove ∘ q.succAbove)) =
            ((2 * d + 4 * k : Nat) : ℝ) * harmT d k x j := by
          rw [Finset.sum_comm]
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          have hp0 :
              (∑ a : Fin d, ∑ q : Fin (k + 1),
                (if (Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) 0 =
                    (Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) ((0 : Fin (k + 2)).succAbove q) then (1 : ℝ) else 0) *
                  harmT d k x ((Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) ∘ (0 : Fin (k + 2)).succAbove ∘ q.succAbove)) =
              ((d + k : Nat) : ℝ) * harmT d k x j := by
            rw [Finset.sum_comm, Fin.sum_univ_succ]
            have hq0 :
                (∑ a : Fin d,
                  (if (Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) 0 =
                      (Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) ((0 : Fin (k + 2)).succAbove 0) then (1 : ℝ) else 0) *
                    harmT d k x ((Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) ∘ (0 : Fin (k + 2)).succAbove ∘ (0 : Fin (k + 1)).succAbove)) =
                (d : ℝ) * harmT d k x j := by
              have hc : ∀ a : Fin d,
                  (Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) ∘ (0 : Fin (k + 2)).succAbove ∘ (0 : Fin (k + 1)).succAbove = j := by
                intro a; funext t; simp [Fin.succAbove_zero]
              simp_rw [hc]; simp [Fin.succAbove_zero]
            have hqs :
                (∑ q : Fin k, ∑ a : Fin d,
                  (if (Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) 0 =
                      (Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) ((0 : Fin (k + 2)).succAbove q.succ) then (1 : ℝ) else 0) *
                    harmT d k x ((Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) ∘ (0 : Fin (k + 2)).succAbove ∘ q.succ.succAbove)) =
                (k : ℝ) * harmT d k x j := by
              cases k with
              | zero => simp
              | succ k' =>
                have hterm : ∀ q : Fin (k' + 1),
                    (∑ a : Fin d,
                      (if a = j q then (1 : ℝ) else 0) *
                        harmT d (k' + 1) x (Fin.cons a (j ∘ q.succAbove))) =
                    harmT d (k' + 1) x j := by
                  intro q
                  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                  exact harmT_cons_succAbove x j q
                have hrew : ∀ (q : Fin (k' + 1)) (a : Fin d),
                    (Fin.cons a (Fin.cons a j) : Fin (k' + 3) → Fin d) ∘ (0 : Fin (k' + 3)).succAbove ∘ q.succ.succAbove =
                      Fin.cons a (j ∘ q.succAbove) := by
                  intro q a; funext t
                  induction t using Fin.cases with
                  | zero => simp [Fin.succAbove_zero, Fin.succ_succAbove_zero]
                  | succ t' => simp [Fin.succAbove_zero, Fin.succ_succAbove_succ, Function.comp_apply]
                simp_rw [hrew]
                simp only [Fin.succAbove_zero, Fin.cons_zero, Fin.cons_succ, hterm]
                simp
            rw [hq0, hqs]; push_cast; ring
          have hp1 :
              (∑ a : Fin d, ∑ q : Fin (k + 1),
                (if (Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) (0 : Fin (k + 1)).succ =
                    (Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) ((0 : Fin (k + 1)).succ.succAbove q) then (1 : ℝ) else 0) *
                  harmT d k x ((Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) ∘ (0 : Fin (k + 1)).succ.succAbove ∘ q.succAbove)) =
              ((d + k : Nat) : ℝ) * harmT d k x j := by
            rw [Finset.sum_comm, Fin.sum_univ_succ]
            have hq0 :
                (∑ a : Fin d,
                  (if (Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) (0 : Fin (k + 1)).succ =
                      (Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) ((0 : Fin (k + 1)).succ.succAbove 0) then (1 : ℝ) else 0) *
                    harmT d k x ((Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) ∘ (0 : Fin (k + 1)).succ.succAbove ∘ (0 : Fin (k + 1)).succAbove)) =
                (d : ℝ) * harmT d k x j := by
              have hc : ∀ a : Fin d,
                  (Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) ∘ (0 : Fin (k + 1)).succ.succAbove ∘ (0 : Fin (k + 1)).succAbove = j := by
                intro a; funext t; simp [Fin.succAbove_zero, Fin.succ_succAbove_succ]
              simp_rw [hc]; simp [Fin.succ_succAbove_zero]
            have hqs :
                (∑ q : Fin k, ∑ a : Fin d,
                  (if (Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) (0 : Fin (k + 1)).succ =
                      (Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) ((0 : Fin (k + 1)).succ.succAbove q.succ) then (1 : ℝ) else 0) *
                    harmT d k x ((Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) ∘ (0 : Fin (k + 1)).succ.succAbove ∘ q.succ.succAbove)) =
                (k : ℝ) * harmT d k x j := by
              cases k with
              | zero => simp
              | succ k' =>
                have hterm : ∀ q : Fin (k' + 1),
                    (∑ a : Fin d,
                      (if a = j q then (1 : ℝ) else 0) *
                        harmT d (k' + 1) x (Fin.cons a (j ∘ q.succAbove))) =
                    harmT d (k' + 1) x j := by
                  intro q
                  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                  exact harmT_cons_succAbove x j q
                have hrew : ∀ (q : Fin (k' + 1)) (a : Fin d),
                    (Fin.cons a (Fin.cons a j) : Fin (k' + 3) → Fin d) ∘ (0 : Fin (k' + 2)).succ.succAbove ∘ q.succ.succAbove =
                      Fin.cons a (j ∘ q.succAbove) := by
                  intro q a; funext t
                  induction t using Fin.cases with
                  | zero => simp [Fin.succ_succAbove_zero]
                  | succ t' => simp [Fin.succ_succAbove_succ, Fin.succAbove_zero, Function.comp_apply]
                have hval : ∀ (q : Fin (k' + 1)) (a : Fin d),
                    (Fin.cons a (Fin.cons a j) : Fin (k' + 3) → Fin d) ((0 : Fin (k' + 2)).succ.succAbove q.succ) = j q := by
                  intro q a; simp [Fin.succ_succAbove_succ, Fin.succAbove_zero]
                simp only [Fin.cons_succ, Fin.cons_zero, hval, hrew, hterm]
                simp
            rw [hq0, hqs]; push_cast; ring
          have hpr :
              (∑ r : Fin k, ∑ a : Fin d, ∑ q : Fin (k + 1),
                (if (Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) r.succ.succ =
                    (Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) (r.succ.succ.succAbove q) then (1 : ℝ) else 0) *
                  harmT d k x ((Fin.cons a (Fin.cons a j) : Fin (k + 2) → Fin d) ∘ r.succ.succ.succAbove ∘ q.succAbove)) =
              ((2 * k : Nat) : ℝ) * harmT d k x j := by
            cases k with
            | zero => simp
            | succ k' =>
              have hEach : ∀ r : Fin (k' + 1),
                  (∑ a : Fin d, ∑ q : Fin (k' + 2),
                    (if (Fin.cons a (Fin.cons a j) : Fin (k' + 3) → Fin d) r.succ.succ =
                        (Fin.cons a (Fin.cons a j) : Fin (k' + 3) → Fin d) (r.succ.succ.succAbove q) then (1 : ℝ) else 0) *
                      harmT d (k' + 1) x ((Fin.cons a (Fin.cons a j) : Fin (k' + 3) → Fin d) ∘ r.succ.succ.succAbove ∘ q.succAbove)) =
                  2 * harmT d (k' + 1) x j := by
                intro r
                rw [Finset.sum_comm, Fin.sum_univ_succ, Fin.sum_univ_succ]
                have hq0 :
                    (∑ a : Fin d,
                      (if (Fin.cons a (Fin.cons a j) : Fin (k' + 3) → Fin d) r.succ.succ =
                          (Fin.cons a (Fin.cons a j) : Fin (k' + 3) → Fin d) (r.succ.succ.succAbove 0) then (1 : ℝ) else 0) *
                        harmT d (k' + 1) x ((Fin.cons a (Fin.cons a j) : Fin (k' + 3) → Fin d) ∘ r.succ.succ.succAbove ∘ (0 : Fin (k' + 2)).succAbove)) =
                    harmT d (k' + 1) x j := by
                  have hval : ∀ a : Fin d, (Fin.cons a (Fin.cons a j) : Fin (k' + 3) → Fin d) (r.succ.succ.succAbove 0) = a := by
                    intro a; simp [Fin.succ_succAbove_zero]
                  have hrew : ∀ a : Fin d,
                      (Fin.cons a (Fin.cons a j) : Fin (k' + 3) → Fin d) ∘ r.succ.succ.succAbove ∘ (0 : Fin (k' + 2)).succAbove =
                        Fin.cons a (j ∘ r.succAbove) := by
                    intro a; funext t
                    induction t using Fin.cases with
                    | zero => simp [Fin.succAbove_zero, Fin.succ_succAbove_succ, Fin.succ_succAbove_zero]
                    | succ t' => simp [Fin.succAbove_zero, Fin.succ_succAbove_succ, Function.comp_apply]
                  simp only [Fin.cons_succ, hval, hrew, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
                    Finset.mem_univ, ↓reduceIte]
                  exact harmT_cons_succAbove x j r
                have hq1 :
                    (∑ a : Fin d,
                      (if (Fin.cons a (Fin.cons a j) : Fin (k' + 3) → Fin d) r.succ.succ =
                          (Fin.cons a (Fin.cons a j) : Fin (k' + 3) → Fin d) (r.succ.succ.succAbove (0 : Fin (k' + 1)).succ) then (1 : ℝ) else 0) *
                        harmT d (k' + 1) x ((Fin.cons a (Fin.cons a j) : Fin (k' + 3) → Fin d) ∘ r.succ.succ.succAbove ∘ (0 : Fin (k' + 1)).succ.succAbove)) =
                    harmT d (k' + 1) x j := by
                  have hval : ∀ a : Fin d,
                      (Fin.cons a (Fin.cons a j) : Fin (k' + 3) → Fin d) (r.succ.succ.succAbove (0 : Fin (k' + 1)).succ) = a := by
                    intro a; simp [Fin.succ_succAbove_succ, Fin.succ_succAbove_zero]
                  have hrew : ∀ a : Fin d,
                      (Fin.cons a (Fin.cons a j) : Fin (k' + 3) → Fin d) ∘ r.succ.succ.succAbove ∘ (0 : Fin (k' + 1)).succ.succAbove =
                        Fin.cons a (j ∘ r.succAbove) := by
                    intro a; funext t
                    induction t using Fin.cases with
                    | zero => simp [Fin.succ_succAbove_zero]
                    | succ t' => simp [Fin.succ_succAbove_succ, Fin.succAbove_zero, Function.comp_apply]
                  simp only [Fin.cons_succ, hval, hrew, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
                    Finset.mem_univ, ↓reduceIte]
                  exact harmT_cons_succAbove x j r
                have hq2 :
                    (∑ q : Fin k', ∑ a : Fin d,
                      (if (Fin.cons a (Fin.cons a j) : Fin (k' + 3) → Fin d) r.succ.succ =
                          (Fin.cons a (Fin.cons a j) : Fin (k' + 3) → Fin d) (r.succ.succ.succAbove q.succ.succ) then (1 : ℝ) else 0) *
                        harmT d (k' + 1) x ((Fin.cons a (Fin.cons a j) : Fin (k' + 3) → Fin d) ∘ r.succ.succ.succAbove ∘ q.succ.succ.succAbove)) = 0 := by
                  cases k' with
                  | zero => simp
                  | succ k'' =>
                    refine Finset.sum_eq_zero fun q _ => ?_
                    have hval : ∀ a : Fin d,
                        (Fin.cons a (Fin.cons a j) : Fin (k'' + 4) → Fin d) (r.succ.succ.succAbove q.succ.succ) = j (r.succAbove q) := by
                      intro a; simp [Fin.succ_succAbove_succ]
                    have hrew : ∀ a : Fin d,
                        (Fin.cons a (Fin.cons a j) : Fin (k'' + 4) → Fin d) ∘ r.succ.succ.succAbove ∘ q.succ.succ.succAbove =
                          Fin.cons a (Fin.cons a (j ∘ r.succAbove ∘ q.succAbove)) := by
                      intro a; funext t
                      induction t using Fin.cases with
                      | zero => simp [Fin.succ_succAbove_zero]
                      | succ t₁ =>
                        induction t₁ using Fin.cases with
                        | zero => simp [Fin.succ_succAbove_succ, Fin.succ_succAbove_zero]
                        | succ t₂ => simp [Fin.succ_succAbove_succ, Function.comp_apply]
                    simp only [Fin.cons_succ, hval, hrew, ← Finset.mul_sum]
                    rw [ih_tr_all k'' (by omega) (j ∘ r.succAbove ∘ q.succAbove), mul_zero]
                rw [hq0, hq1, hq2]; ring
              simp_rw [hEach]
              simp; push_cast; ring
          rw [hp0, hp1, hpr]; push_cast; ring
        rw [hS1, hS2]
        unfold betaCoeff
        have hden1 : ((k + 2 : Nat) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
        have hden2 : ((d + 2 * k : Nat) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d + 2 * k ≠ 0)
        have h2dk : ((2 * d + 4 * k : Nat) : ℝ) = 2 * ((d + 2 * k : Nat) : ℝ) := by push_cast; ring
        rw [h2dk]
        field_simp [hden1, hden2]
        ring
      -- Part B: Contraction with `x` at level `k + 2`
      refine ⟨?_, fun m hm j => by have hmk : m = k := (by omega); subst hmk; exact htr_succ j⟩
      intro j
      set u := ∑ a : Fin d, (x a) ^ 2
      have hLHS :
          (∑ a : Fin d, x a * harmT d (k + 2) x (Fin.cons a j)) =
            (1 / ((k + 2 : Nat) : ℝ)) *
              (∑ a : Fin d, ∑ p : Fin (k + 2),
                x a * (x ((Fin.cons a j : Fin (k + 2) → Fin d) p) * harmT d (k + 1) x ((Fin.cons a j : Fin (k + 2) → Fin d) ∘ p.succAbove))) -
            betaCoeff d k * u *
              (∑ a : Fin d, ∑ p : Fin (k + 2), ∑ q : Fin (k + 1),
                x a * ((if (Fin.cons a j : Fin (k + 2) → Fin d) p = (Fin.cons a j : Fin (k + 2) → Fin d) (p.succAbove q) then (1 : ℝ) else 0) *
                  harmT d k x ((Fin.cons a j : Fin (k + 2) → Fin d) ∘ p.succAbove ∘ q.succAbove))) := by
        simp only [harmT, mul_sub, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← mul_assoc, mul_comm (x a), mul_assoc, Finset.mul_sum]
        · calc
            (∑ a : Fin d, x a * (betaCoeff d k * u *
              ∑ p : Fin (k + 2), ∑ q : Fin (k + 1),
                (if (Fin.cons a j : Fin (k + 2) → Fin d) p = (Fin.cons a j : Fin (k + 2) → Fin d) (p.succAbove q) then (1 : ℝ) else 0) *
                  harmT d k x ((Fin.cons a j : Fin (k + 2) → Fin d) ∘ p.succAbove ∘ q.succAbove)))
            = ∑ a : Fin d, (betaCoeff d k * u) *
                (∑ p : Fin (k + 2), ∑ q : Fin (k + 1),
                  x a * ((if (Fin.cons a j : Fin (k + 2) → Fin d) p = (Fin.cons a j : Fin (k + 2) → Fin d) (p.succAbove q) then (1 : ℝ) else 0) *
                    harmT d k x ((Fin.cons a j : Fin (k + 2) → Fin d) ∘ p.succAbove ∘ q.succAbove))) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← mul_assoc, mul_comm (x a), mul_assoc]
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
            _ = (betaCoeff d k * u) * _ := (Finset.mul_sum _ _ _).symm
      rw [hLHS]
      -- First sum: split `p = 0` vs `p = r.succ`
      have hC1 :
          (∑ a : Fin d, ∑ p : Fin (k + 2),
            x a * (x ((Fin.cons a j : Fin (k + 2) → Fin d) p) * harmT d (k + 1) x ((Fin.cons a j : Fin (k + 2) → Fin d) ∘ p.succAbove))) =
          u * harmT d (k + 1) x j +
          cCoeff d (k + 1) * u * (∑ r : Fin (k + 1), x (j r) * harmT d k x (j ∘ r.succAbove)) := by
        rw [Finset.sum_comm, Fin.sum_univ_succ]
        congr 1
        · have h0 : ∀ a : Fin d, (Fin.cons a j : Fin (k + 2) → Fin d) ∘ (0 : Fin (k + 2)).succAbove = j := by
            intro a; funext t; simp [Fin.succAbove_zero]
          simp only [Fin.cons_zero, h0]
          calc (∑ a : Fin d, x a * (x a * harmT d (k + 1) x j))
              = ∑ a : Fin d, (x a) ^ 2 * harmT d (k + 1) x j := Finset.sum_congr rfl fun a _ => by ring
            _ = u * harmT d (k + 1) x j := (Finset.sum_mul _ _ _).symm
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hr : ∀ a : Fin d, (Fin.cons a j : Fin (k + 2) → Fin d) ∘ r.succ.succAbove = Fin.cons a (j ∘ r.succAbove) := by
            intro a; funext t; induction t using Fin.cases with
            | zero => simp [Fin.succ_succAbove_zero]
            | succ t' => simp [Fin.succ_succAbove_succ, Function.comp_apply]
          have hpull :
              (∑ a : Fin d, x a * (x (j r) * harmT d (k + 1) x (Fin.cons a (j ∘ r.succAbove)))) =
              x (j r) * (∑ a : Fin d, x a * harmT d (k + 1) x (Fin.cons a (j ∘ r.succAbove))) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
          simp only [Fin.cons_succ, hr]
          rw [hpull, ih_con_k (j ∘ r.succAbove)]
          dsimp only [u]; ring
      -- Second sum: split `p = 0`, `(p = r.succ, q = 0)`, `(p = r.succ, q = s.succ)`
      let tailC2 : (m : Nat) → (Fin (m + 1) → Fin d) → ℝ := fun m j0 =>
        match m with
        | 0 => 0
        | k' + 1 =>
          cCoeff d (k' + 1) * u *
            ∑ r : Fin (k' + 2), ∑ s : Fin (k' + 1),
              (if j0 r = j0 (r.succAbove s) then (1 : ℝ) else 0) *
                harmT d k' x (j0 ∘ r.succAbove ∘ s.succAbove)
      have hC2 :
          (∑ a : Fin d, ∑ p : Fin (k + 2), ∑ q : Fin (k + 1),
            x a * ((if (Fin.cons a j : Fin (k + 2) → Fin d) p = (Fin.cons a j : Fin (k + 2) → Fin d) (p.succAbove q) then (1 : ℝ) else 0) *
              harmT d k x ((Fin.cons a j : Fin (k + 2) → Fin d) ∘ p.succAbove ∘ q.succAbove))) =
          2 * (∑ r : Fin (k + 1), x (j r) * harmT d k x (j ∘ r.succAbove)) + tailC2 k j := by
        rw [Finset.sum_comm, Fin.sum_univ_succ]
        have hp0 :
            (∑ a : Fin d, ∑ q : Fin (k + 1),
              x a * ((if (Fin.cons a j : Fin (k + 2) → Fin d) 0 = (Fin.cons a j : Fin (k + 2) → Fin d) ((0 : Fin (k + 2)).succAbove q) then (1 : ℝ) else 0) *
                harmT d k x ((Fin.cons a j : Fin (k + 2) → Fin d) ∘ (0 : Fin (k + 2)).succAbove ∘ q.succAbove))) =
            ∑ r : Fin (k + 1), x (j r) * harmT d k x (j ∘ r.succAbove) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hrew : ∀ a : Fin d,
              (Fin.cons a j : Fin (k + 2) → Fin d) ∘ (0 : Fin (k + 2)).succAbove ∘ r.succAbove = j ∘ r.succAbove := by
            intro a; funext t; simp [Fin.succAbove_zero]
          simp_rw [hrew]
          simp only [Fin.cons_zero, Fin.succAbove_zero, Fin.cons_succ,
            ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hpr :
            (∑ r : Fin (k + 1), ∑ a : Fin d, ∑ q : Fin (k + 1),
              x a * ((if (Fin.cons a j : Fin (k + 2) → Fin d) r.succ = (Fin.cons a j : Fin (k + 2) → Fin d) (r.succ.succAbove q) then (1 : ℝ) else 0) *
                harmT d k x ((Fin.cons a j : Fin (k + 2) → Fin d) ∘ r.succ.succAbove ∘ q.succAbove))) =
            (∑ r : Fin (k + 1), x (j r) * harmT d k x (j ∘ r.succAbove)) + tailC2 k j := by
          have hsplit : ∀ r : Fin (k + 1),
              (∑ a : Fin d, ∑ q : Fin (k + 1),
                x a * ((if (Fin.cons a j : Fin (k + 2) → Fin d) r.succ = (Fin.cons a j : Fin (k + 2) → Fin d) (r.succ.succAbove q) then (1 : ℝ) else 0) *
                  harmT d k x ((Fin.cons a j : Fin (k + 2) → Fin d) ∘ r.succ.succAbove ∘ q.succAbove))) =
              x (j r) * harmT d k x (j ∘ r.succAbove) +
              ∑ s : Fin k, ∑ a : Fin d,
                x a * ((if j r = j (r.succAbove s) then (1 : ℝ) else 0) *
                  harmT d k x ((Fin.cons a j : Fin (k + 2) → Fin d) ∘ r.succ.succAbove ∘ s.succ.succAbove)) := by
            intro r
            rw [Finset.sum_comm, Fin.sum_univ_succ]
            congr 1
            · have hval : ∀ a : Fin d, (Fin.cons a j : Fin (k + 2) → Fin d) (r.succ.succAbove 0) = a := by
                intro a; simp [Fin.succ_succAbove_zero]
              have hrew : ∀ a : Fin d,
                  (Fin.cons a j : Fin (k + 2) → Fin d) ∘ r.succ.succAbove ∘ (0 : Fin (k + 1)).succAbove = j ∘ r.succAbove := by
                intro a; funext t; simp [Fin.succAbove_zero, Fin.succ_succAbove_succ]
              simp_rw [hrew]
              simp only [Fin.cons_succ, hval, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
                Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            · refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
              have hval : (Fin.cons a j : Fin (k + 2) → Fin d) (r.succ.succAbove s.succ) = j (r.succAbove s) := by
                simp [Fin.succ_succAbove_succ]
              simp only [Fin.cons_succ, hval]
          simp_rw [hsplit, Finset.sum_add_distrib]
          congr 1
          cases k with
          | zero => simp [tailC2]
          | succ k' =>
            dsimp only [tailC2]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            have hrew : ∀ a : Fin d,
                (Fin.cons a j : Fin (k' + 3) → Fin d) ∘ r.succ.succAbove ∘ s.succ.succAbove =
                  Fin.cons a (j ∘ r.succAbove ∘ s.succAbove) := by
              intro a; funext t; induction t using Fin.cases with
              | zero => simp [Fin.succ_succAbove_zero]
              | succ t' => simp [Fin.succ_succAbove_succ, Function.comp_apply]
            have hpull :
                (∑ a : Fin d, x a * ((if j r = j (r.succAbove s) then (1 : ℝ) else 0) *
                  harmT d (k' + 1) x (Fin.cons a (j ∘ r.succAbove ∘ s.succAbove)))) =
                (if j r = j (r.succAbove s) then (1 : ℝ) else 0) *
                  (∑ a : Fin d, x a * harmT d (k' + 1) x (Fin.cons a (j ∘ r.succAbove ∘ s.succAbove))) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
            simp_rw [hrew]
            rw [hpull, (ih k' (by omega)).1 (j ∘ r.succAbove ∘ s.succAbove)]
            dsimp only [u]; ring
        rw [hp0, hpr]; ring
      rw [hC1, hC2]
      -- Now substitute the definition of `harmT d (k + 1) x j` and simplify!
      cases k with
      | zero =>
        -- `k = 0`: `harmT d 1 x j = x (j 0)`, `∑ r : Fin 1, x (j r) * harmT d 0 x ... = x (j 0) = harmT d 1 x j`!
        have hsum1 : (∑ r : Fin 1, x (j r) * harmT d 0 x (j ∘ r.succAbove)) = harmT d 1 x j := by
          simp [harmT]
        dsimp only [tailC2]
        rw [hsum1, add_zero]
        unfold betaCoeff cCoeff
        have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        have hd2 : ((d - 2 : Nat) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d - 2 ≠ 0)
        have h1 : d + 1 - 3 = d - 2 := by omega
        have h2 : d + 2 * 1 - 4 = d - 2 := by omega
        have h3 : d + 2 - 3 = d - 1 := by omega
        have h4 : d + 2 * 2 - 4 = d := by omega
        have hdm1 : ((d - 1 : Nat) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
        simp only [Nat.add_zero, Nat.mul_zero, h1, h2, h3, h4, hdm1]
        field_simp [hd0, hd2]
        ring
      | succ k' =>
        -- Substitute `∑ r, x (j r) * harmT d (k'+1) x (j ∘ r.succAbove)` from `harmT d (k'+2) x j`!
        let Slin := ∑ r : Fin (k' + 2), x (j r) * harmT d (k' + 1) x (j ∘ r.succAbove)
        let Sdel := ∑ r : Fin (k' + 2), ∑ s : Fin (k' + 1),
          (if j r = j (r.succAbove s) then (1 : ℝ) else 0) *
            harmT d k' x (j ∘ r.succAbove ∘ s.succAbove)
        have hdef_k : harmT d (k' + 2) x j =
            (1 / ((k' + 2 : Nat) : ℝ)) * Slin - betaCoeff d k' * u * Sdel := rfl
        have hk2_ne : ((k' + 2 : Nat) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k' + 2 ≠ 0)
        have hSlin_eq : Slin = ((k' + 2 : Nat) : ℝ) * harmT d (k' + 2) x j +
            ((k' + 2 : Nat) : ℝ) * betaCoeff d k' * u * Sdel := by
          have := congrArg (fun z => ((k' + 2 : Nat) : ℝ) * z) hdef_k
          field_simp [hk2_ne] at this
          linarith
        change (1 / ((k' + 3 : Nat) : ℝ)) * (u * harmT d (k' + 2) x j + cCoeff d (k' + 2) * u * Slin) -
            betaCoeff d (k' + 1) * u * (2 * Slin + cCoeff d (k' + 1) * u * Sdel) =
          cCoeff d (k' + 3) * u * harmT d (k' + 2) x j
        rw [hSlin_eq]
        unfold betaCoeff cCoeff
        have hd_a : ((d + 2 * (k' + 1) - 4 : Nat) : ℝ) = (d : ℝ) + 2 * (k' : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hd_b : ((d + 2 * (k' + 2) - 4 : Nat) : ℝ) = (d : ℝ) + 2 * (k' : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hd_c : ((d + 2 * (k' + 3) - 4 : Nat) : ℝ) = (d : ℝ) + 2 * (k' : ℝ) + 2 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hn_a : ((d + (k' + 1) - 3 : Nat) : ℝ) = (d : ℝ) + (k' : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hn_b : ((d + (k' + 2) - 3 : Nat) : ℝ) = (d : ℝ) + (k' : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hn_c : ((d + (k' + 3) - 3 : Nat) : ℝ) = (d : ℝ) + (k' : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hp_0 : ((d + 2 * k' : Nat) : ℝ) = (d : ℝ) + 2 * (k' : ℝ) := by push_cast; ring
        have hp_1 : ((d + 2 * (k' + 1) : Nat) : ℝ) = (d : ℝ) + 2 * (k' : ℝ) + 2 := by push_cast; ring
        have hk2_r : ((k' + 2 : Nat) : ℝ) = (k' : ℝ) + 2 := by push_cast; ring
        have hk3_r : ((k' + 3 : Nat) : ℝ) = (k' : ℝ) + 3 := by push_cast; ring
        have hda_ne : (d : ℝ) + 2 * (k' : ℝ) - 2 ≠ 0 := by
          have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg k'
          linarith
        have hdb_ne : (d : ℝ) + 2 * (k' : ℝ) ≠ 0 := by positivity
        have hdc_ne : (d : ℝ) + 2 * (k' : ℝ) + 2 ≠ 0 := by positivity
        have hk2r_ne : (k' : ℝ) + 2 ≠ 0 := by positivity
        have hk3r_ne : (k' : ℝ) + 3 ≠ 0 := by positivity
        rw [hd_a, hd_b, hd_c, hn_a, hn_b, hn_c, hp_0, hp_1, hk2_r, hk3_r]
        field_simp [hda_ne, hdb_ne, hdc_ne, hk2r_ne, hk3r_ne]
        ring

/-- Full tracelessness of `harmT d ℓ x` on any distinct index pair `(p, p.succAbove q)`. -/
private theorem harmT_traceless_pair {d : Nat} (hd : 3 ≤ d) (x : Fin d → ℝ) :
    ∀ (m : Nat) (p : Fin (m + 2)) (q : Fin (m + 1)) (j : Fin m → Fin d),
      ∑ a : Fin d, harmT d (m + 2) x
        (Fin.insertNth (α := fun _ => Fin d) p a (Fin.insertNth (α := fun _ => Fin d) q a j)) = 0 := by
  intro m p q j
  let f : Fin (m + 2) → Fin (m + 2) :=
    Fin.cons (α := fun _ => Fin (m + 2)) p
      (Fin.cons (α := fun _ => Fin (m + 2)) (p.succAbove q) (fun k : Fin m => p.succAbove (q.succAbove k)))
  have hf0 : f 0 = p := by simp [f]
  have hf1 : f (0 : Fin (m + 1)).succ = p.succAbove q := by simp [f]
  have hf2 : ∀ k : Fin m, f k.succ.succ = p.succAbove (q.succAbove k) := fun k => by simp [f]
  have hfinj : Function.Injective f := by
    intro a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => rfl
      | succ b₁ =>
        exfalso
        induction b₁ using Fin.cases with
        | zero => rw [hf0, hf1] at hab; exact Fin.succAbove_ne p q hab.symm
        | succ b₂ => rw [hf0, hf2] at hab; exact Fin.succAbove_ne p (q.succAbove b₂) hab.symm
    | succ a₁ =>
      induction b using Fin.cases with
      | zero =>
        exfalso
        induction a₁ using Fin.cases with
        | zero => rw [hf1, hf0] at hab; exact Fin.succAbove_ne p q hab
        | succ a₂ => rw [hf2, hf0] at hab; exact Fin.succAbove_ne p (q.succAbove a₂) hab
      | succ b₁ =>
        congr 1
        induction a₁ using Fin.cases with
        | zero =>
          induction b₁ using Fin.cases with
          | zero => rfl
          | succ b₂ =>
            exfalso; rw [hf1, hf2] at hab
            exact Fin.succAbove_ne q b₂ (Fin.succAbove_right_injective hab).symm
        | succ a₂ =>
          induction b₁ using Fin.cases with
          | zero =>
            exfalso; rw [hf2, hf1] at hab
            exact Fin.succAbove_ne q a₂ (Fin.succAbove_right_injective hab)
          | succ b₂ =>
            congr 1
            rw [hf2, hf2] at hab
            exact Fin.succAbove_right_injective (Fin.succAbove_right_injective hab)
  let σ : Equiv.Perm (Fin (m + 2)) := Equiv.ofBijective f ⟨hfinj, Finite.injective_iff_surjective.mp hfinj⟩
  have hcomp : ∀ a : Fin d,
      (Fin.insertNth (α := fun _ => Fin d) p a (Fin.insertNth (α := fun _ => Fin d) q a j)) ∘ σ =
        Fin.cons a (Fin.cons a j) := by
    intro a; funext t
    have hσ : σ t = f t := rfl
    simp only [Function.comp_apply, hσ]
    induction t using Fin.cases with
    | zero =>
      rw [hf0, Fin.insertNth_apply_same, Fin.cons_zero]
    | succ t₁ =>
      induction t₁ using Fin.cases with
      | zero =>
        rw [hf1, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, Fin.cons_succ, Fin.cons_zero]
      | succ t₂ =>
        rw [hf2, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, Fin.cons_succ, Fin.cons_succ]
  have hstep : ∀ a : Fin d,
      harmT d (m + 2) x (Fin.insertNth (α := fun _ => Fin d) p a (Fin.insertNth (α := fun _ => Fin d) q a j)) =
        harmT d (m + 2) x (Fin.cons a (Fin.cons a j)) := by
    intro a
    rw [← harmT_symm d x (m + 2) _ σ, hcomp a]
  simp_rw [hstep]
  exact (harmT_contract_and_traceless hd x (m + 1)).2 m rfl j

/-- Any tensor `T : (Fin ℓ → Fin d) → ℝ` that is traceless on every distinct pair `(p, p.succAbove q)`
satisfies `⟨T, harmT d ℓ y⟩ = ⟨T, y^{⊗ ℓ}⟩`! -/
private theorem inner_harmT_eq_tensor_of_traceless {d : Nat} (y : Fin d → ℝ) :
    ∀ (ℓ : Nat) (T : (Fin ℓ → Fin d) → ℝ),
      (∀ (m : Nat) (hm : ℓ = m + 2) (p : Fin (m + 2)) (q : Fin (m + 1)) (j : Fin m → Fin d),
        ∑ a : Fin d, T ((Fin.insertNth (α := fun _ => Fin d) p a (Fin.insertNth (α := fun _ => Fin d) q a j)) ∘ Fin.cast hm) = 0) →
      (∑ i : Fin ℓ → Fin d, T i * harmT d ℓ y i) =
        ∑ i : Fin ℓ → Fin d, T i * (∏ k : Fin ℓ, y (i k)) := by
  intro ℓ
  induction ℓ using Nat.strongRecOn with
  | ind ℓ ih =>
    match ℓ with
    | 0 => intro T _; simp [harmT]
    | 1 => intro T _; simp [harmT]
    | m + 2 =>
      intro T hT
      simp only [harmT, mul_sub, Finset.sum_sub_distrib]
      have hzero :
          (∑ i : Fin (m + 2) → Fin d,
            T i * ∑ p : Fin (m + 2), ∑ q : Fin (m + 1),
              (if i p = i (p.succAbove q) then (1 : ℝ) else 0) *
                harmT d m y (i ∘ p.succAbove ∘ q.succAbove)) = 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun q _ => ?_
        let e1 := piInsertEquiv (d := d) p
        let e2 := piInsertEquiv (d := d) q
        rw [← Equiv.sum_comp e1, Fintype.sum_prod_type]
        have hinner : ∀ a : Fin d,
            (∑ i1 : Fin (m + 1) → Fin d,
              T (e1 (a, i1)) * ((if e1 (a, i1) p = e1 (a, i1) (p.succAbove q) then (1 : ℝ) else 0) *
                harmT d m y (e1 (a, i1) ∘ p.succAbove ∘ q.succAbove))) =
            ∑ j : Fin m → Fin d, T (Fin.insertNth (α := fun _ => Fin d) p a (Fin.insertNth (α := fun _ => Fin d) q a j)) * harmT d m y j := by
          intro a
          rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
          have hrew : ∀ (b : Fin d) (j : Fin m → Fin d),
              e1 (a, e2 (b, j)) = Fin.insertNth (α := fun _ => Fin d) p a (Fin.insertNth (α := fun _ => Fin d) q b j) :=
            fun _ _ => rfl
          have hcomp : ∀ (b : Fin d) (j : Fin m → Fin d),
              Fin.insertNth (α := fun _ => Fin d) p a (Fin.insertNth (α := fun _ => Fin d) q b j) ∘ p.succAbove ∘ q.succAbove = j := by
            intro b j; ext k; simp [Function.comp_apply, Fin.insertNth_apply_succAbove]
          simp only [hrew, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hcomp]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Finset.sum_mul]
        have hT0 := hT m rfl p q j
        simp only [Fin.cast_refl, Function.comp_id] at hT0
        rw [hT0, zero_mul]
      have hpull1 :
          (∑ x : Fin (m + 2) → Fin d, T x * (1 / ((m + 2 : Nat) : ℝ) * ∑ p : Fin (m + 2), y (x p) * harmT d (m + 1) y (x ∘ p.succAbove))) =
          (1 / ((m + 2 : Nat) : ℝ)) *
            ∑ x : Fin (m + 2) → Fin d, T x * ∑ p : Fin (m + 2), y (x p) * harmT d (m + 1) y (x ∘ p.succAbove) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      have hpull2 :
          (∑ x : Fin (m + 2) → Fin d, T x * ((betaCoeff d m * ∑ a : Fin d, (y a) ^ 2) *
            ∑ p : Fin (m + 2), ∑ q : Fin (m + 1),
              (if x p = x (p.succAbove q) then (1 : ℝ) else 0) * harmT d m y (x ∘ p.succAbove ∘ q.succAbove))) =
          (betaCoeff d m * ∑ a : Fin d, (y a) ^ 2) *
            ∑ x : Fin (m + 2) → Fin d, T x * ∑ p : Fin (m + 2), ∑ q : Fin (m + 1),
              (if x p = x (p.succAbove q) then (1 : ℝ) else 0) * harmT d m y (x ∘ p.succAbove ∘ q.succAbove) := by
        calc _ = ∑ x : Fin (m + 2) → Fin d, (betaCoeff d m * ∑ a : Fin d, (y a) ^ 2) *
              (T x * ∑ p : Fin (m + 2), ∑ q : Fin (m + 1),
                (if x p = x (p.succAbove q) then (1 : ℝ) else 0) * harmT d m y (x ∘ p.succAbove ∘ q.succAbove)) :=
              Finset.sum_congr rfl fun x _ => by ring
          _ = _ := (Finset.mul_sum _ _ _).symm
      rw [hpull1, hpull2, hzero, mul_zero, sub_zero]
      have hswap :
          (∑ x : Fin (m + 2) → Fin d, T x * ∑ p : Fin (m + 2), y (x p) * harmT d (m + 1) y (x ∘ p.succAbove)) =
          ∑ p : Fin (m + 2), ∑ i : Fin (m + 2) → Fin d, T i * (y (i p) * harmT d (m + 1) y (i ∘ p.succAbove)) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      rw [hswap]
      have hterm : ∀ p : Fin (m + 2),
          (∑ i : Fin (m + 2) → Fin d,
            T i * (y (i p) * harmT d (m + 1) y (i ∘ p.succAbove))) =
          ∑ i : Fin (m + 2) → Fin d, T i * (∏ k : Fin (m + 2), y (i k)) := by
        intro p
        let e1 := piInsertEquiv (d := d) p
        rw [← Equiv.sum_comp e1, ← Equiv.sum_comp e1, Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hcomp : ∀ j : Fin (m + 1) → Fin d, e1 (a, j) ∘ p.succAbove = j := by
          intro j; ext k; simp [e1, piInsertEquiv, Fin.insertNth_apply_succAbove]
        have hval : ∀ j : Fin (m + 1) → Fin d, e1 (a, j) p = a := by
          intro j; simp [e1, piInsertEquiv, Fin.insertNth_apply_same]
        have hprod : ∀ j : Fin (m + 1) → Fin d,
            ∏ k : Fin (m + 2), y (e1 (a, j) k) = y a * ∏ k : Fin (m + 1), y (j k) := by
          intro j
          rw [Fin.prod_univ_succAbove (fun k => y (e1 (a, j) k)) p, hval j]
          congr 1; refine Finset.prod_congr rfl fun k _ => by
            change y ((e1 (a, j) ∘ p.succAbove) k) = y (j k); rw [hcomp j]
        simp only [hval, hcomp, hprod]
        have hpullL :
            (∑ j : Fin (m + 1) → Fin d, T (e1 (a, j)) * (y a * harmT d (m + 1) y j)) =
            y a * ∑ j : Fin (m + 1) → Fin d, T (e1 (a, j)) * harmT d (m + 1) y j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        have hpullR :
            (∑ j : Fin (m + 1) → Fin d, T (e1 (a, j)) * (y a * ∏ k : Fin (m + 1), y (j k))) =
            y a * ∑ j : Fin (m + 1) → Fin d, T (e1 (a, j)) * (∏ k : Fin (m + 1), y (j k)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hpullL, hpullR]
        congr 1
        refine ih (m + 1) (by omega) (fun j => T (e1 (a, j))) ?_
        intro m' hm' p' q' j'
        cases m with
        | zero => omega
        | succ m0 =>
          have hm0 : m' = m0 := by omega
          subst hm0
          have hpair : ∃ (p1 : Fin (m' + 3)) (q1 : Fin (m' + 2)) (j1 : Fin (m' + 1) → Fin d),
              ∀ b : Fin d,
                e1 (a, Fin.insertNth (α := fun _ => Fin d) p' b (Fin.insertNth (α := fun _ => Fin d) q' b j')) =
                  Fin.insertNth (α := fun _ => Fin d) p1 b (Fin.insertNth (α := fun _ => Fin d) q1 b j1) := by
            let p1 : Fin (m' + 3) := p.succAbove p'
            let p2 : Fin (m' + 3) := p.succAbove (p'.succAbove q')
            have hne12 : p2 ≠ p1 := fun h =>
              Fin.succAbove_ne p' q' (Fin.succAbove_right_injective h)
            obtain ⟨q1, hq1⟩ := Fin.exists_succAbove_eq hne12
            let j1 : Fin (m' + 1) → Fin d := fun k =>
              e1 (a, Fin.insertNth (α := fun _ => Fin d) p' a (Fin.insertNth (α := fun _ => Fin d) q' a j'))
                (p1.succAbove (q1.succAbove k))
            refine ⟨p1, q1, j1, fun b => ?_⟩
            funext t
            by_cases ht1 : t = p1
            · subst ht1
              simp [p1, e1, piInsertEquiv, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
            · obtain ⟨t1, rfl⟩ := Fin.exists_succAbove_eq ht1
              by_cases ht2 : t1 = q1
              · subst ht2
                rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, hq1]
                simp [p2, e1, piInsertEquiv, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
              · obtain ⟨t2, rfl⟩ := Fin.exists_succAbove_eq ht2
                rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
                have he1_app : ∀ (v : Fin (m' + 2) → Fin d) (k : Fin (m' + 3)),
                    e1 (a, v) k = Fin.insertNth (α := fun _ => Fin d) p a v k := fun _ _ => rfl
                dsimp only [j1]
                rw [he1_app, he1_app]
                by_cases htp : p1.succAbove (q1.succAbove t2) = p
                · rw [htp, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
                · obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq htp
                  rw [← hu, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
                  have hup' : u ≠ p' := fun h => by
                    apply Fin.succAbove_ne p1 (q1.succAbove t2)
                    rw [← hu, h]
                  obtain ⟨u1, rfl⟩ := Fin.exists_succAbove_eq hup'
                  rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
                  have huq' : u1 ≠ q' := fun h => by
                    apply Fin.succAbove_ne q1 t2
                    apply Fin.succAbove_right_injective (p := p1)
                    rw [hq1, ← hu, h]
                  obtain ⟨u2, rfl⟩ := Fin.exists_succAbove_eq huq'
                  rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
          rcases hpair with ⟨p1, q1, j1, hpair_eq⟩
          have hcast_id : Fin.cast hm' = id := funext fun x => rfl
          simp only [hcast_id, Function.comp_id]
          simp_rw [hpair_eq]
          simpa using hT (m' + 1) rfl p1 q1 j1
      simp_rw [hterm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm2_ne : ((m + 2 : Nat) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
      field_simp [hm2_ne]

/-- Exact evaluation `⟨harmT d ℓ x, y^{⊗ ℓ}⟩ = gammaCoeff d ℓ * gegenbauerHomog d ℓ |x|² |y|² ⟨x,y⟩`. -/
private theorem harmT_inner_tensor {d : Nat} (hd : 3 ≤ d) (x y : Fin d → ℝ) :
    ∀ ℓ : Nat,
      (∑ i : Fin ℓ → Fin d, harmT d ℓ x i * (∏ k : Fin ℓ, y (i k))) =
        gammaCoeff d ℓ *
          gegenbauerHomog d ℓ (∑ a : Fin d, (x a) ^ 2) (∑ a : Fin d, (y a) ^ 2)
            (∑ a : Fin d, x a * y a) := by
  intro ℓ
  induction ℓ using Nat.strongRecOn with
  | ind ℓ ih =>
    match ℓ with
    | 0 => simp [harmT, gammaCoeff, gegenbauerHomog]
    | 1 =>
      simp only [harmT, gammaCoeff, gegenbauerHomog, one_mul, Fin.prod_univ_one]
      let e : Fin d ≃ (Fin 1 → Fin d) := Equiv.funUnique (Fin 1) (Fin d) |>.symm
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun a _ => rfl
    | m + 2 =>
      simp only [harmT, sub_mul, Finset.sum_sub_distrib]
      set u := ∑ a : Fin d, (x a) ^ 2
      set v := ∑ a : Fin d, (y a) ^ 2
      set t := ∑ a : Fin d, x a * y a
      -- First sum: each `p` contributes `t * ⟨harmT (m+1) x, y^{⊗ (m+1)}⟩`
      have h1 :
          (∑ i : Fin (m + 2) → Fin d,
            (∑ p : Fin (m + 2), x (i p) * harmT d (m + 1) x (i ∘ p.succAbove)) *
              (∏ k : Fin (m + 2), y (i k))) =
          ((m + 2 : Nat) : ℝ) * t *
            (gammaCoeff d (m + 1) * gegenbauerHomog d (m + 1) u v t) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        have hEach : ∀ p : Fin (m + 2),
            (∑ i : Fin (m + 2) → Fin d,
              x (i p) * harmT d (m + 1) x (i ∘ p.succAbove) * (∏ k : Fin (m + 2), y (i k))) =
            t * (gammaCoeff d (m + 1) * gegenbauerHomog d (m + 1) u v t) := by
          intro p
          let e1 := piInsertEquiv (d := d) p
          rw [← Equiv.sum_comp e1, Fintype.sum_prod_type]
          have hstep : ∀ (a : Fin d) (j : Fin (m + 1) → Fin d),
              x (e1 (a, j) p) * harmT d (m + 1) x (e1 (a, j) ∘ p.succAbove) *
                (∏ k : Fin (m + 2), y (e1 (a, j) k)) =
              (x a * y a) * (harmT d (m + 1) x j * (∏ k : Fin (m + 1), y (j k))) := by
            intro a j
            have hcomp : e1 (a, j) ∘ p.succAbove = j := by
              ext k; simp [e1, piInsertEquiv, Fin.insertNth_apply_succAbove]
            have hval : e1 (a, j) p = a := by
              simp [e1, piInsertEquiv, Fin.insertNth_apply_same]
            have hprod : ∏ k : Fin (m + 2), y (e1 (a, j) k) = y a * ∏ k : Fin (m + 1), y (j k) := by
              rw [Fin.prod_univ_succAbove (fun k => y (e1 (a, j) k)) p, hval]
              congr 1; refine Finset.prod_congr rfl fun k _ => by
                change y ((e1 (a, j) ∘ p.succAbove) k) = y (j k); rw [hcomp]
            rw [hval, hcomp, hprod]; ring
          simp_rw [hstep, ← Finset.mul_sum, ← Finset.sum_mul, ih (m + 1) (by omega)]
          rfl
        simp_rw [hEach]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      -- Second sum: each `(p, q)` contributes `v * ⟨harmT m x, y^{⊗ m}⟩`
      have h2 :
          (∑ i : Fin (m + 2) → Fin d,
            (∑ p : Fin (m + 2), ∑ q : Fin (m + 1),
              (if i p = i (p.succAbove q) then (1 : ℝ) else 0) *
                harmT d m x (i ∘ p.succAbove ∘ q.succAbove)) *
              (∏ k : Fin (m + 2), y (i k))) =
          ((m + 2 : Nat) : ℝ) * ((m + 1 : Nat) : ℝ) * v *
            (gammaCoeff d m * gegenbauerHomog d m u v t) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        have hEachP : ∀ p : Fin (m + 2),
            (∑ i : Fin (m + 2) → Fin d, ∑ q : Fin (m + 1),
              (if i p = i (p.succAbove q) then (1 : ℝ) else 0) *
                harmT d m x (i ∘ p.succAbove ∘ q.succAbove) *
                (∏ k : Fin (m + 2), y (i k))) =
            ((m + 1 : Nat) : ℝ) * v * (gammaCoeff d m * gegenbauerHomog d m u v t) := by
          intro p
          rw [Finset.sum_comm]
          have hEachQ : ∀ q : Fin (m + 1),
              (∑ i : Fin (m + 2) → Fin d,
                (if i p = i (p.succAbove q) then (1 : ℝ) else 0) *
                  harmT d m x (i ∘ p.succAbove ∘ q.succAbove) *
                  (∏ k : Fin (m + 2), y (i k))) =
              v * (gammaCoeff d m * gegenbauerHomog d m u v t) := by
            intro q
            let e1 := piInsertEquiv (d := d) p
            let e2 := piInsertEquiv (d := d) q
            rw [← Equiv.sum_comp e1, Fintype.sum_prod_type]
            have hstep : ∀ a : Fin d,
                (∑ i1 : Fin (m + 1) → Fin d,
                  (if e1 (a, i1) p = e1 (a, i1) (p.succAbove q) then (1 : ℝ) else 0) *
                    harmT d m x (e1 (a, i1) ∘ p.succAbove ∘ q.succAbove) *
                    (∏ k : Fin (m + 2), y (e1 (a, i1) k))) =
                (y a) ^ 2 * (gammaCoeff d m * gegenbauerHomog d m u v t) := by
              intro a
              rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
              have hprod2 : ∀ (b : Fin d) (j : Fin m → Fin d),
                  ∏ k : Fin (m + 2), y (e1 (a, e2 (b, j)) k) =
                    y a * y b * ∏ k : Fin m, y (j k) := by
                intro b j
                rw [Fin.prod_univ_succAbove (fun k => y (e1 (a, e2 (b, j)) k)) p]
                have hvp : e1 (a, e2 (b, j)) p = a := by
                  simp [e1, piInsertEquiv, Fin.insertNth_apply_same]
                rw [hvp]
                have hps : (∏ k : Fin (m + 1), y (e1 (a, e2 (b, j)) (p.succAbove k))) =
                    ∏ k : Fin (m + 1), y (e2 (b, j) k) := by
                  refine Finset.prod_congr rfl fun k _ => by
                    simp [e1, piInsertEquiv, Fin.insertNth_apply_succAbove]
                rw [hps, Fin.prod_univ_succAbove (fun k => y (e2 (b, j) k)) q]
                have hvq : e2 (b, j) q = b := by
                  simp [e2, piInsertEquiv, Fin.insertNth_apply_same]
                rw [hvq]
                have hqs : (∏ k : Fin m, y (e2 (b, j) (q.succAbove k))) = ∏ k : Fin m, y (j k) := by
                  refine Finset.prod_congr rfl fun k _ => by
                    simp [e2, piInsertEquiv, Fin.insertNth_apply_succAbove]
                rw [hqs]; ring
              have hcomp2 : ∀ (b : Fin d) (j : Fin m → Fin d),
                  e1 (a, e2 (b, j)) ∘ p.succAbove ∘ q.succAbove = j := by
                intro b j; ext k
                simp [e1, e2, piInsertEquiv, Function.comp_apply, Fin.insertNth_apply_succAbove]
              have hvpq : ∀ (b : Fin d) (j : Fin m → Fin d),
                  e1 (a, e2 (b, j)) p = a ∧ e1 (a, e2 (b, j)) (p.succAbove q) = b := by
                intro b j
                simp [e1, e2, piInsertEquiv, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
              have hsum_b :
                  (∑ b : Fin d, ∑ j : Fin m → Fin d,
                    (if e1 (a, e2 (b, j)) p = e1 (a, e2 (b, j)) (p.succAbove q) then (1 : ℝ) else 0) *
                      harmT d m x (e1 (a, e2 (b, j)) ∘ p.succAbove ∘ q.succAbove) *
                      (∏ k : Fin (m + 2), y (e1 (a, e2 (b, j)) k))) =
                  (y a) ^ 2 * ∑ j : Fin m → Fin d, harmT d m x j * (∏ k : Fin m, y (j k)) := by
                rw [Finset.sum_comm, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                have hrew : ∀ b : Fin d,
                    (if e1 (a, e2 (b, j)) p = e1 (a, e2 (b, j)) (p.succAbove q) then (1 : ℝ) else 0) *
                      harmT d m x (e1 (a, e2 (b, j)) ∘ p.succAbove ∘ q.succAbove) *
                      (∏ k : Fin (m + 2), y (e1 (a, e2 (b, j)) k)) =
                    if a = b then (y a) ^ 2 * (harmT d m x j * (∏ k : Fin m, y (j k))) else 0 := by
                  intro b
                  rw [(hvpq b j).1, (hvpq b j).2, hcomp2 b j, hprod2 b j]
                  split_ifs with hab
                  · subst hab; ring
                  · ring
                simp only [hrew, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
              rw [hsum_b, ih m (by omega)]
            simp_rw [hstep, ← Finset.sum_mul]
            rfl
          simp_rw [hEachQ]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        simp_rw [hEachP]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have hpull1 :
          (∑ i : Fin (m + 2) → Fin d,
            (1 / ((m + 2 : Nat) : ℝ) * ∑ p : Fin (m + 2), x (i p) * harmT d (m + 1) x (i ∘ p.succAbove)) *
              (∏ k : Fin (m + 2), y (i k))) =
          (1 / ((m + 2 : Nat) : ℝ)) *
            ∑ i : Fin (m + 2) → Fin d,
              (∑ p : Fin (m + 2), x (i p) * harmT d (m + 1) x (i ∘ p.succAbove)) *
                (∏ k : Fin (m + 2), y (i k)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      have hpull2 :
          (∑ i : Fin (m + 2) → Fin d,
            (betaCoeff d m * u *
              ∑ p : Fin (m + 2), ∑ q : Fin (m + 1),
                (if i p = i (p.succAbove q) then (1 : ℝ) else 0) * harmT d m x (i ∘ p.succAbove ∘ q.succAbove)) *
              (∏ k : Fin (m + 2), y (i k))) =
          (betaCoeff d m * u) *
            ∑ i : Fin (m + 2) → Fin d,
              (∑ p : Fin (m + 2), ∑ q : Fin (m + 1),
                (if i p = i (p.succAbove q) then (1 : ℝ) else 0) * harmT d m x (i ∘ p.succAbove ∘ q.succAbove)) *
                (∏ k : Fin (m + 2), y (i k)) := by
        calc _ = ∑ i : Fin (m + 2) → Fin d, (betaCoeff d m * u) *
              ((∑ p : Fin (m + 2), ∑ q : Fin (m + 1),
                (if i p = i (p.succAbove q) then (1 : ℝ) else 0) * harmT d m x (i ∘ p.succAbove ∘ q.succAbove)) *
                (∏ k : Fin (m + 2), y (i k))) := Finset.sum_congr rfl fun i _ => by ring
          _ = _ := (Finset.mul_sum _ _ _).symm
      rw [hpull1, hpull2, h1, h2]
      rw [gammaCoeff, gegenbauerHomog]
      -- Match algebraically using `gammaCoeff d (m + 1) = cCoeff d (m + 1) * gammaCoeff d m`!
      have hg_step : gammaCoeff d (m + 1) = cCoeff d (m + 1) * gammaCoeff d m := by
        cases m with
        | zero =>
          rw [gammaCoeff, gammaCoeff, cCoeff]
          have h1 : d + 1 - 3 = d - 2 := by omega
          have h2 : d + 2 * 1 - 4 = d - 2 := by omega
          rw [h1, h2, div_self (by exact_mod_cast (by omega : d - 2 ≠ 0)), one_mul]
        | succ m' =>
          rw [gammaCoeff, cCoeff]
          have h1 : d + (m' + 1 + 1) - 3 = d + m' - 1 := by omega
          have h2 : d + 2 * (m' + 1 + 1) - 4 = d + 2 * m' := by omega
          rw [h1, h2]; ring
      rw [hg_step]
      unfold betaCoeff
      have hm2_ne : ((m + 2 : Nat) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
      have hd2m_ne : ((d + 2 * m : Nat) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d + 2 * m ≠ 0)
      have hmd1_ne : ((m + d - 1 : Nat) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m + d - 1 ≠ 0)
      have hcomm1 : ((d + m - 1 : Nat) : ℝ) = ((m + d - 1 : Nat) : ℝ) := by
        congr 1; omega
      have hcomm2 : ((2 * m + d : Nat) : ℝ) = ((d + 2 * m : Nat) : ℝ) := by
        congr 1; omega
      rw [hcomm1, hcomm2]
      field_simp [hm2_ne, hd2m_ne, hmd1_ne]

/-- **Schoenberg / Zonal Harmonic Positive-Definiteness Theorem (Pure Algebra, Zero Integrals)**:
For every dimension `d ≥ 3`, degree `ℓ : Nat`, finite point set `S : Finset (Fin d → ℝ)`,
and real weights `w : (Fin d → ℝ) → ℝ`:
`0 ≤ ∑ x ∈ S, ∑ y ∈ S, w x * w y * gegenbauerHomogInt d ℓ |x|² |y|² ⟨x, y⟩`. -/
theorem gegenbauerHomogInt_psd {d : Nat} (hd : 3 ≤ d) (ℓ : Nat)
    (S : Finset (Fin d → ℝ)) (w : (Fin d → ℝ) → ℝ) :
    0 ≤ ∑ x ∈ S, ∑ y ∈ S,
      w x * w y *
        gegenbauerHomogInt d ℓ (∑ a : Fin d, (x a) ^ 2) (∑ a : Fin d, (y a) ^ 2)
          (∑ a : Fin d, x a * y a) := by
  have hgam_pos : 0 < gammaCoeff d ℓ := gammaCoeff_pos hd ℓ
  have hD2_pos : (0 : ℝ) < (gegenbauerD2 d ℓ : ℝ) := by exact_mod_cast gegenbauerD2_pos hd ℓ
  have hinner_eq : ∀ x y : Fin d → ℝ,
      (∑ i : Fin ℓ → Fin d, harmT d ℓ x i * harmT d ℓ y i) =
        gammaCoeff d ℓ *
          gegenbauerHomog d ℓ (∑ a : Fin d, (x a) ^ 2) (∑ a : Fin d, (y a) ^ 2)
            (∑ a : Fin d, x a * y a) := by
    intro x y
    rw [inner_harmT_eq_tensor_of_traceless y ℓ (harmT d ℓ x)
      (fun m hm p q j => by
        subst hm
        simp only [Fin.cast_refl, Function.comp_id]
        exact harmT_traceless_pair hd x m p q j)]
    exact harmT_inner_tensor hd x y ℓ
  have hH_psd :
      0 ≤ gammaCoeff d ℓ *
        (∑ x ∈ S, ∑ y ∈ S,
          w x * w y *
            gegenbauerHomog d ℓ (∑ a : Fin d, (x a) ^ 2) (∑ a : Fin d, (y a) ^ 2)
              (∑ a : Fin d, x a * y a)) := by
    have hrew :
        gammaCoeff d ℓ *
          (∑ x ∈ S, ∑ y ∈ S,
            w x * w y *
              gegenbauerHomog d ℓ (∑ a : Fin d, (x a) ^ 2) (∑ a : Fin d, (y a) ^ 2)
                (∑ a : Fin d, x a * y a)) =
        ∑ i : Fin ℓ → Fin d, (∑ x ∈ S, w x * harmT d ℓ x i) ^ 2 := by
      rw [Finset.mul_sum]
      have h1 : ∀ x ∈ S,
          gammaCoeff d ℓ * (∑ y ∈ S, w x * w y *
            gegenbauerHomog d ℓ (∑ a : Fin d, (x a) ^ 2) (∑ a : Fin d, (y a) ^ 2)
              (∑ a : Fin d, x a * y a)) =
          ∑ y ∈ S, ∑ i : Fin ℓ → Fin d, (w x * harmT d ℓ x i) * (w y * harmT d ℓ y i) := by
        intro x _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hstep :
            gammaCoeff d ℓ * (w x * w y *
              gegenbauerHomog d ℓ (∑ a : Fin d, (x a) ^ 2) (∑ a : Fin d, (y a) ^ 2)
                (∑ a : Fin d, x a * y a)) =
            (w x * w y) * (∑ i : Fin ℓ → Fin d, harmT d ℓ x i * harmT d ℓ y i) := by
          rw [hinner_eq x y]; ring
        rw [hstep, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [Finset.sum_congr rfl h1]
      trans ∑ i : Fin ℓ → Fin d, ∑ x ∈ S, ∑ y ∈ S,
          (w x * harmT d ℓ x i) * (w y * harmT d ℓ y i)
      · rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext y
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    rw [hrew]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hH_nn :
      0 ≤ ∑ x ∈ S, ∑ y ∈ S,
        w x * w y *
          gegenbauerHomog d ℓ (∑ a : Fin d, (x a) ^ 2) (∑ a : Fin d, (y a) ^ 2)
            (∑ a : Fin d, x a * y a) :=
    nonneg_of_mul_nonneg_right hH_psd hgam_pos
  have hscale :
      (∑ x ∈ S, ∑ y ∈ S,
        w x * w y *
          gegenbauerHomogInt d ℓ (∑ a : Fin d, (x a) ^ 2) (∑ a : Fin d, (y a) ^ 2)
            (∑ a : Fin d, x a * y a)) =
      (gegenbauerD2 d ℓ : ℝ) *
        (∑ x ∈ S, ∑ y ∈ S,
          w x * w y *
            gegenbauerHomog d ℓ (∑ a : Fin d, (x a) ^ 2) (∑ a : Fin d, (y a) ^ 2)
              (∑ a : Fin d, x a * y a)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [gegenbauerHomogInt_eq hd]; ring
  rw [hscale]
  exact mul_nonneg hD2_pos.le hH_nn

/-! ## Section 3: Master Theorem (`hybridTrunc3Pt_upperTriangular`) -/

/-- Evaluates the 3-point polynomial kernel `p₃(u, v, t)` built from finite rank-1 radial factors
`aFuncs : List (List (ℝ → ℝ))` weighted by `gegenbauerHomogInt d ℓ`. -/
noncomputable def evalHybridP3 (d : Nat) (aFuncs : List (List (ℝ → ℝ))) (u v t : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.range aFuncs.length,
    ((aFuncs.getD ℓ []).map fun f => f u * f v).sum * gegenbauerHomogInt d ℓ u v t

theorem evalHybridP3_symm (d : Nat) (aFuncs : List (List (ℝ → ℝ))) (u v t : ℝ) :
    evalHybridP3 d aFuncs u v t = evalHybridP3 d aFuncs v u t := by
  unfold evalHybridP3
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [gegenbauerHomogInt_symm d u v t ℓ]
  congr 1
  induction (aFuncs.getD ℓ []) with
  | nil => rfl
  | cons f rest ih => simp only [List.map_cons, List.sum_cons, ih, mul_comm (f u) (f v)]

theorem evalHybridP3_psd {d : Nat} (hd : 3 ≤ d) (aFuncs : List (List (ℝ → ℝ)))
    (S : Finset (Fin d → ℝ)) (w : (Fin d → ℝ) → ℝ) :
    0 ≤ ∑ x ∈ S, ∑ y ∈ S,
      w x * w y *
        evalHybridP3 d aFuncs (∑ a : Fin d, (x a) ^ 2) (∑ a : Fin d, (y a) ^ 2)
          (∑ a : Fin d, x a * y a) := by
  unfold evalHybridP3
  have h1 :
      (∑ x ∈ S, ∑ y ∈ S,
        w x * w y *
          ∑ ℓ ∈ Finset.range aFuncs.length,
            ((aFuncs.getD ℓ []).map fun f =>
              f (∑ a : Fin d, (x a) ^ 2) * f (∑ a : Fin d, (y a) ^ 2)).sum *
              gegenbauerHomogInt d ℓ (∑ a : Fin d, (x a) ^ 2) (∑ a : Fin d, (y a) ^ 2)
                (∑ a : Fin d, x a * y a)) =
      ∑ ℓ ∈ Finset.range aFuncs.length,
        ∑ x ∈ S, ∑ y ∈ S,
          w x * w y *
            ((aFuncs.getD ℓ []).map fun f =>
              f (∑ a : Fin d, (x a) ^ 2) * f (∑ a : Fin d, (y a) ^ 2)).sum *
              gegenbauerHomogInt d ℓ (∑ a : Fin d, (x a) ^ 2) (∑ a : Fin d, (y a) ^ 2)
                (∑ a : Fin d, x a * y a) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext y
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [h1]
  refine Finset.sum_nonneg fun ℓ _ => ?_
  have hlist : ∀ (fs : List (ℝ → ℝ)),
      0 ≤ ∑ x ∈ S, ∑ y ∈ S,
        w x * w y *
          (fs.map fun f => f (∑ a : Fin d, (x a) ^ 2) * f (∑ a : Fin d, (y a) ^ 2)).sum *
            gegenbauerHomogInt d ℓ (∑ a : Fin d, (x a) ^ 2) (∑ a : Fin d, (y a) ^ 2)
              (∑ a : Fin d, x a * y a) := by
    intro fs
    induction fs with
    | nil => simp
    | cons f rest ih =>
      have hsplit :
          (∑ x ∈ S, ∑ y ∈ S,
            w x * w y *
              ((f :: rest).map fun g => g (∑ a : Fin d, (x a) ^ 2) * g (∑ a : Fin d, (y a) ^ 2)).sum *
                gegenbauerHomogInt d ℓ (∑ a : Fin d, (x a) ^ 2) (∑ a : Fin d, (y a) ^ 2)
                  (∑ a : Fin d, x a * y a)) =
          (∑ x ∈ S, ∑ y ∈ S,
            (w x * f (∑ a : Fin d, (x a) ^ 2)) * (w y * f (∑ a : Fin d, (y a) ^ 2)) *
              gegenbauerHomogInt d ℓ (∑ a : Fin d, (x a) ^ 2) (∑ a : Fin d, (y a) ^ 2)
                (∑ a : Fin d, x a * y a)) +
          (∑ x ∈ S, ∑ y ∈ S,
            w x * w y *
              (rest.map fun g => g (∑ a : Fin d, (x a) ^ 2) * g (∑ a : Fin d, (y a) ^ 2)).sum *
                gegenbauerHomogInt d ℓ (∑ a : Fin d, (x a) ^ 2) (∑ a : Fin d, (y a) ^ 2)
                  (∑ a : Fin d, x a * y a)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by
          simp only [List.map_cons, List.sum_cons]; ring
      rw [hsplit]
      exact add_nonneg
        (gegenbauerHomogInt_psd hd ℓ S (fun x => w x * f (∑ a : Fin d, (x a) ^ 2))) ih
  exact hlist (aFuncs.getD ℓ [])

theorem evalHybridP3_diag_nonneg {d : Nat} (hd : 3 ≤ d) (aFuncs : List (List (ℝ → ℝ)))
    {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ evalHybridP3 d aFuncs s s s := by
  unfold evalHybridP3
  refine Finset.sum_nonneg fun ℓ _ => ?_
  rw [gegenbauerHomogInt_diag hd s ℓ]
  refine mul_nonneg ?_ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs ℓ))
  induction (aFuncs.getD ℓ []) with
  | nil => simp
  | cons f rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (mul_self_nonneg _) ih

theorem evalHybridP3_zero_nonneg {d : Nat} (hd : 3 ≤ d) (aFuncs : List (List (ℝ → ℝ))) :
    0 ≤ evalHybridP3 d aFuncs 0 0 0 :=
  evalHybridP3_diag_nonneg hd aFuncs le_rfl

private theorem dualCoord_zero_h : ∀ (m : Nat) (M : Fin m → Fin m → ℝ), dualCoord m M 0 0 = 0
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
      rw [hξ', dualCoord_zero_h m (tailMat M)]
      rfl

/-- **Master Theorem (`HybridTrunc3Pt`: Zubrilina `2Λ` + Compactly Truncated Lattice 3-Point SDP)**:
Combines a 1D Laguerre-Gaussian radial function `f₂` (`P, Q`) with a compactly truncated
lattice-packing 3-point PD kernel `f₃(x, y) = p3Scale * evalHybridP3 d aFuncs |x|² |y|² ⟨x,y⟩ * exp(-τ₀(|x|²+|y|²)/2)`
on `{v ∈ ℤ^d : |y(v)|² < E r}` (zero 2D Fourier transform!). -/
theorem hybridTrunc3Pt_upperTriangular {d : Nat} (hd : 3 ≤ d)
    (R : Fin d → Fin d → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    {deg : Nat} (c : Fin deg → ℝ) {τ0 : ℝ} (hτ0 : 0 < τ0)
    (aFuncs : List (List (ℝ → ℝ))) {p3Scale : ℝ} (hp3Scale : 0 ≤ p3Scale)
    {M r J : Nat} (hr_pos : 0 < r) (hrM : r ≤ M) (hJ_pos : 0 < J) (hJM : J < M)
    (E : Fin (M + 1) → ℝ)
    (hE0 : E ⟨0, Nat.zero_lt_succ M⟩ = 1)
    (hE_mono : StrictMono E)
    (hEJ : E ⟨J, by omega⟩ = 2)
    (hEM_lt : E ⟨M, Nat.lt_succ_self M⟩ < 4)
    (hEM_welch : (d : ℝ) * (zubC (E ⟨M, Nat.lt_succ_self M⟩)) ^ 2 < 1)
    (g : Fin M → ℝ)
    (hg_nn : ∀ b : Fin M, 0 ≤ g b)
    (hg_anti : ∀ b₁ b₂ : Fin M, J ≤ b₁.val → b₁ ≤ b₂ → g b₂ ≤ g b₁)
    {κ : ℝ} (hκ_nn : 0 ≤ κ)
    (hκ_empty : zubKappaEmpty d J E g ≤ κ)
    (hκ_short : ∀ j : Fin M, j.val < J → zubKappaShort d J E g j ≤ κ)
    (hP0 : 0 < ∑ k : Fin deg, c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val 0)
    (hQ0 : 0 < ∑ k : Fin deg, (-1 : ℝ) ^ k.val * c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val 0)
    (hQ_ge : ∀ u : ℝ, 0 ≤ u →
      0 ≤ ∑ k : Fin deg, (-1 : ℝ) ^ k.val * c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val u)
    (h3_off : ∀ u v t : ℝ,
      1 ≤ u → u ≤ E ⟨r, by omega⟩ →
      1 ≤ v → v ≤ E ⟨r, by omega⟩ →
      t ^ 2 ≤ u * v → 1 ≤ u + v - 2 * t → 1 ≤ u + v + 2 * t →
      evalHybridP3 d aFuncs u v t ≤ 0)
    (h3_xmx : ∀ s : ℝ, 1 ≤ s → s ≤ E ⟨r, by omega⟩ →
      evalHybridP3 d aFuncs s s (-s) ≤ 0)
    (hH_in : ∀ (b : Fin M), b.val < r → ∀ s : ℝ, E b.castSucc ≤ s → s ≤ E b.succ →
      (∑ k : Fin deg, c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val (τ0 * s)) * Real.exp (-(τ0 * s) / 2) +
        2 * p3Scale * evalHybridP3 d aFuncs s 0 0 * Real.exp (-(τ0 * s) / 2) +
        p3Scale * evalHybridP3 d aFuncs s s s * Real.exp (-(τ0 * s)) ≤ g b)
    (hH_out : ∀ (b : Fin M), r ≤ b.val → ∀ s : ℝ, E b.castSucc ≤ s → s ≤ E b.succ →
      (∑ k : Fin deg, c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val (τ0 * s)) * Real.exp (-(τ0 * s) / 2) ≤ g b)
    (hP_tail : ∀ u : ℝ, τ0 * E ⟨M, Nat.lt_succ_self M⟩ ≤ u →
      ∑ k : Fin deg, c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val u ≤ 0) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧
      primalSq R v 0 ≤
        (τ0 / (2 * Real.pi)) *
          (((∑ k : Fin deg, c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val 0) +
            p3Scale * evalHybridP3 d aFuncs 0 0 0 +
            2 * ((2 ^ d - 1 : Nat) : ℝ) * κ) /
           (∑ k : Fin deg, (-1 : ℝ) ^ k.val * c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val 0)) ^ ((2 : ℝ) / (d : ℝ)) *
          (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  classical
  have hd_pos : 0 < d := by omega
  have hd2 : 2 ≤ d := by omega
  let P : ℝ → ℝ := fun u => ∑ k : Fin deg, c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val u
  let Q : ℝ → ℝ := fun u => ∑ k : Fin deg, (-1 : ℝ) ^ k.val * c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val u
  let p30 : ℝ := p3Scale * evalHybridP3 d aFuncs 0 0 0
  have hp30_nn : 0 ≤ p30 := mul_nonneg hp3Scale (evalHybridP3_zero_nonneg hd aFuncs)
  let Peff : ℝ := P 0 + p30 + 2 * ((2 ^ d - 1 : Nat) : ℝ) * κ
  have hPeff_pos : 0 < Peff := by
    dsimp only [Peff]
    have hnonneg : 0 ≤ 2 * ((2 ^ d - 1 : Nat) : ℝ) * κ := by positivity
    linarith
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
    have hpos : 0 < Real.exp (-Real.pi * C) := Real.exp_pos _
    have hev := hlt.eventually (Metric.ball_mem_nhds 0 hpos)
    refine (Filter.mem_cofinite.mp hev).subset fun v hv => ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Real.dist_eq, sub_zero,
      abs_of_pos (Real.exp_pos _), not_lt] at hv ⊢
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hfin0 := hfin_bound M0
  let S0 : Finset (Fin d → ℤ) := hfin0.toFinset.erase 0
  have hS0_ne : S0.Nonempty :=
    ⟨e0, Finset.mem_erase.mpr ⟨he0_ne, hfin0.mem_toFinset.mpr (le_rfl : primalSq R e0 0 ≤ M0)⟩⟩
  obtain ⟨v0, hv0S, hv0_min⟩ := S0.exists_min_image (fun v => primalSq R v 0) hS0_ne
  have hv0_ne : v0 ≠ 0 := (Finset.mem_erase.mp hv0S).1
  have hv0_all : ∀ v : Fin d → ℤ, v ≠ 0 → primalSq R v0 0 ≤ primalSq R v 0 := by
    intro v hv
    by_cases hle : primalSq R v 0 ≤ M0
    · exact hv0_min v (Finset.mem_erase.mpr ⟨hv, hfin0.mem_toFinset.mpr hle⟩)
    · push Not at hle
      have hv0_le : primalSq R v0 0 ≤ M0 := hfin0.mem_toFinset.mp (Finset.mem_erase.mp hv0S).2
      exact hv0_le.trans hle.le
  have hdet_pos : 0 < ∏ i : Fin d, R i i := Finset.prod_pos fun i _ => hR_pos i
  have hBnd_pos : 0 < Bnd := by
    dsimp only [Bnd]
    have hdet2 : 0 < ∏ i : Fin d, R i i ^ 2 := Finset.prod_pos fun i _ => sq_pos_of_pos (hR_pos i)
    positivity
  have hv0_gt : Bnd < primalSq R v0 0 := hnone v0 hv0_ne
  have hv0_pos : 0 < primalSq R v0 0 := hBnd_pos.trans hv0_gt
  -- Step 2: Normalized lattice coordinates `y v` with minimum squared norm `1`
  let l0 : ℝ := Real.sqrt (primalSq R v0 0)
  have hl0_pos : 0 < l0 := Real.sqrt_pos.mpr hv0_pos
  have hl0_sq : l0 ^ 2 = primalSq R v0 0 := Real.sq_sqrt hv0_pos.le
  let y : (Fin d → ℤ) → (Fin d → ℝ) := fun v i => (∑ j : Fin d, R i j * (v j : ℝ)) / l0
  let ysq : (Fin d → ℤ) → ℝ := fun v => ∑ i : Fin d, (y v i) ^ 2
  have hysq_eq : ∀ v : Fin d → ℤ, ysq v = primalSq R v 0 / primalSq R v0 0 := by
    intro v
    dsimp only [ysq, y]
    simp only [div_pow, hl0_sq]
    rw [← Finset.sum_div]
    congr 1; simp [primalSq]
  have hysq_ge_one : ∀ v : Fin d → ℤ, v ≠ 0 → 1 ≤ ysq v := by
    intro v hv
    rw [hysq_eq, one_le_div hv0_pos]
    exact hv0_all v hv
  have hy_zero : y 0 = 0 := by ext i; simp [y]
  have hysq_zero : ysq 0 = 0 := by simp [ysq, hy_zero]
  have hy_add : ∀ v w : Fin d → ℤ, ∀ i : Fin d, y (v + w) i = y v i + y w i := by
    intro v w i; dsimp only [y]
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply, Int.cast_add]; ring
  have hy_sub : ∀ v w : Fin d → ℤ, ∀ i : Fin d, y (v - w) i = y v i - y w i := by
    intro v w i; dsimp only [y]
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply, Int.cast_sub]; ring
  have hy_neg : ∀ v : Fin d → ℤ, ∀ i : Fin d, y (-v) i = -y v i := by
    intro v i; dsimp only [y]
    rw [← neg_div, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => by simp only [Pi.neg_apply, Int.cast_neg]; ring
  have hysq_neg : ∀ v : Fin d → ℤ, ysq (-v) = ysq v := by
    intro v; dsimp only [ysq]; refine Finset.sum_congr rfl fun i _ => by rw [hy_neg, neg_sq]
  have hy_two_mul : ∀ v : Fin d → ℤ, ∀ i : Fin d, y (fun j => 2 * v j) i = 2 * y v i := by
    intro v i; dsimp only [y]
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ => by push_cast; ring
  have hy_inj : Function.Injective y := by
    intro v w hvw
    by_contra hne
    have hsub : v - w ≠ 0 := sub_ne_zero.mpr hne
    have h1 := hysq_ge_one (v - w) hsub
    have h0 : ysq (v - w) = 0 := by
      dsimp only [ysq]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hy_sub, congrFun hvw i, sub_self, sq, mul_zero]
    linarith
  -- Step 3: 1D Laguerre Poisson summation for `f₂`
  let s : ℝ := Real.sqrt (τ0 / (2 * Real.pi * primalSq R v0 0))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hτ0 (by positivity))
  have hs_sq : s ^ 2 = τ0 / (2 * Real.pi * primalSq R v0 0) :=
    Real.sq_sqrt (div_nonneg hτ0.le (by positivity))
  let Rs : Fin d → Fin d → ℝ := fun i j => s * R i j
  have hRs_upper : ∀ i j, j < i → Rs i j = 0 := fun i j hij => by simp [Rs, hR_upper i j hij]
  have hRs_pos : ∀ i, 0 < Rs i i := fun i => mul_pos hs_pos (hR_pos i)
  have hRs_primal : ∀ v, primalSq Rs v 0 = s ^ 2 * primalSq R v 0 := by
    intro v; unfold primalSq Rs
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.zero_apply, add_zero, mul_assoc, ← Finset.mul_sum, mul_pow]
  have hRs_arg : ∀ v : Fin d → ℤ, 2 * Real.pi * primalSq Rs v 0 = τ0 * ysq v := by
    intro v; rw [hRs_primal, hs_sq, hysq_eq]; field_simp [Real.pi_pos.ne', hv0_pos.ne']
  have hRs_exp : ∀ v : Fin d → ℤ, -Real.pi * primalSq Rs v 0 = -(τ0 * ysq v) / 2 := by
    intro v; have := hRs_arg v; linarith
  let f2 : (Fin d → ℤ) → ℝ := fun v =>
    P (2 * Real.pi * primalSq Rs v 0) * Real.exp (-Real.pi * primalSq Rs v 0)
  have hf2_eq : ∀ v : Fin d → ℤ, f2 v = P (τ0 * ysq v) * Real.exp (-(τ0 * ysq v) / 2) := by
    intro v; dsimp only [f2]; rw [hRs_arg, hRs_exp]
  have hpois := fun k : Fin deg => laguerre_poisson_upperTriangular hd_pos Rs hRs_upper hRs_pos k.val
  have hsumP : Summable f2 := by
    have : f2 = fun v => ∑ k : Fin deg, c k *
        (laguerrePoly ((d : ℝ) / 2 - 1) k.val (2 * Real.pi * primalSq Rs v 0) *
          Real.exp (-Real.pi * primalSq Rs v 0)) := by
      ext v; dsimp only [f2, P]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [this]; exact summable_sum fun k _ => (hpois k).1.mul_left (c k)
  have hsumQ : Summable (fun w : Fin d → ℤ =>
      Q (2 * Real.pi * dualSq Rs w 0) * Real.exp (-Real.pi * dualSq Rs w 0)) := by
    have : (fun w : Fin d → ℤ => Q (2 * Real.pi * dualSq Rs w 0) * Real.exp (-Real.pi * dualSq Rs w 0)) =
        fun w => ∑ k : Fin deg, ((-1 : ℝ) ^ k.val * c k) *
          (laguerrePoly ((d : ℝ) / 2 - 1) k.val (2 * Real.pi * dualSq Rs w 0) *
            Real.exp (-Real.pi * dualSq Rs w 0)) := by
      ext w; dsimp only [Q]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [this]; exact summable_sum fun k _ => (hpois k).2.1.mul_left _
  have hPQ_eq : (∑' v : Fin d → ℤ, f2 v) =
      (1 / (∏ i : Fin d, Rs i i)) *
        (∑' w : Fin d → ℤ, Q (2 * Real.pi * dualSq Rs w 0) * Real.exp (-Real.pi * dualSq Rs w 0)) := by
    have hL : (∑' v : Fin d → ℤ, f2 v) =
        ∑ k : Fin deg, c k * ∑' v : Fin d → ℤ,
          laguerrePoly ((d : ℝ) / 2 - 1) k.val (2 * Real.pi * primalSq Rs v 0) *
            Real.exp (-Real.pi * primalSq Rs v 0) := by
      have : f2 = fun v => ∑ k : Fin deg, c k *
          (laguerrePoly ((d : ℝ) / 2 - 1) k.val (2 * Real.pi * primalSq Rs v 0) *
            Real.exp (-Real.pi * primalSq Rs v 0)) := by
        ext v; dsimp only [f2, P]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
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
  -- Step 4: Finite sets `Fset` (`0 < ysq < E M`) and `S_nz` (`0 < ysq < E r`)
  let EM : ℝ := E ⟨M, Nat.lt_succ_self M⟩
  let Er : ℝ := E ⟨r, by omega⟩
  have hEr_gt1 : 1 < Er := by
    rw [← hE0]; exact hE_mono (show (⟨0, Nat.zero_lt_succ M⟩ : Fin (M + 1)) < ⟨r, by omega⟩ by
      change 0 < r; exact hr_pos)
  have hEr_le_EM : Er ≤ EM :=
    hE_mono.monotone (show (⟨r, by omega⟩ : Fin (M + 1)) ≤ ⟨M, Nat.lt_succ_self M⟩ by
      change r ≤ M; exact hrM)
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
  have hsum_f2_le : (∑' v : Fin d → ℤ, f2 v) ≤ P 0 + ∑ v ∈ Fset, f2 v := by
    let hmaj : (Fin d → ℤ) → ℝ := fun v => if v = 0 then P 0 else if v ∈ Fset then f2 v else 0
    have h0_eq : f2 0 = P 0 := by dsimp only [f2]; simp [primalSq]
    have hle_ind : ∀ v : Fin d → ℤ, f2 v ≤ hmaj v := by
      intro v; dsimp only [hmaj]
      split_ifs with hv0 hvF
      · subst hv0; exact h0_eq.le
      · exact le_rfl
      · rw [hf2_eq]
        have hge : EM ≤ ysq v := by
          by_contra hlt; push Not at hlt
          exact hvF ((hmem_Fset v).mpr ⟨hv0, hlt⟩)
        exact mul_nonpos_of_nonpos_of_nonneg
          (hP_tail (τ0 * ysq v) (mul_le_mul_of_nonneg_left hge hτ0.le)) (Real.exp_pos _).le
    have hsum_maj : Summable hmaj := by
      refine summable_of_ne_finset_zero (s := insert 0 Fset) fun v hv => ?_
      simp only [Finset.mem_insert, not_or] at hv; simp [hmaj, hv.1, hv.2]
    have htsum_maj : (∑' v : Fin d → ℤ, hmaj v) = P 0 + ∑ v ∈ Fset, f2 v := by
      rw [tsum_eq_sum (s := insert 0 Fset) fun v hv => by
        simp only [Finset.mem_insert, not_or] at hv; simp [hmaj, hv.1, hv.2]]
      have h0notF : (0 : Fin d → ℤ) ∉ Fset := fun h => ((hmem_Fset 0).mp h).1 rfl
      rw [Finset.sum_insert h0notF]
      congr 1
      · simp [hmaj]
      · refine Finset.sum_congr rfl fun v hv => by
          have hne : v ≠ 0 := ((hmem_Fset v).mp hv).1; simp [hmaj, hne, hv]
    exact (hsumP.tsum_le_tsum hle_ind hsum_maj).trans_eq htsum_maj
  -- Step 5: Compactly truncated 3-point PSD inequality on `S_ball = insert 0 S_nz`
  let S_nz : Finset (Fin d → ℤ) := Fset.filter (fun v => ysq v < Er)
  let S_ball : Finset (Fin d → ℤ) := insert 0 S_nz
  have h0_not_Snz : (0 : Fin d → ℤ) ∉ S_nz := fun h =>
    ((hmem_Fset 0).mp (Finset.mem_filter.mp h).1).1 rfl
  let f3 : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun v w =>
    p3Scale * evalHybridP3 d aFuncs (ysq v) (ysq w) (∑ a : Fin d, y v a * y w a) *
      Real.exp (-(τ0 * ysq v) / 2) * Real.exp (-(τ0 * ysq w) / 2)
  have hf3_psd : 0 ≤ ∑ v ∈ S_ball, ∑ w ∈ S_ball, f3 v w := by
    let Y_ball : Finset (Fin d → ℝ) := S_ball.image y
    have hpsd := evalHybridP3_psd hd aFuncs Y_ball
      (fun x => Real.exp (-(τ0 * (∑ a : Fin d, (x a) ^ 2)) / 2))
    have hmul := mul_nonneg hp3Scale hpsd
    refine hmul.trans_eq ?_
    rw [Finset.sum_image (fun a _ b _ h => hy_inj h)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_image (fun a _ b _ h => hy_inj h)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only [f3, ysq]; ring
  -- Decompose `∑ v ∈ S_ball, ∑ w ∈ S_ball, f3 v w` and drop nonpositive antipodal & off-diagonal pairs!
  have hf3_upper :
      (∑ v ∈ S_ball, ∑ w ∈ S_ball, f3 v w) ≤
        p30 + ∑ v ∈ S_nz,
          (2 * p3Scale * evalHybridP3 d aFuncs (ysq v) 0 0 * Real.exp (-(τ0 * ysq v) / 2) +
            p3Scale * evalHybridP3 d aFuncs (ysq v) (ysq v) (ysq v) * Real.exp (-(τ0 * ysq v))) := by
    have hsplit :
        (∑ v ∈ S_ball, ∑ w ∈ S_ball, f3 v w) =
          f3 0 0 +
          (∑ v ∈ S_nz, (f3 v 0 + f3 0 v)) +
          ∑ v ∈ S_nz, ∑ w ∈ S_nz, f3 v w := by
      dsimp only [S_ball]
      rw [Finset.sum_insert h0_not_Snz, Finset.sum_insert h0_not_Snz]
      simp_rw [Finset.sum_insert h0_not_Snz, Finset.sum_add_distrib]
      ring
    rw [hsplit]
    have hf3_00 : f3 0 0 = p30 := by
      dsimp only [f3, p30]
      simp [hysq_zero, hy_zero]
    have hf3_axes : ∀ v ∈ S_nz,
        f3 v 0 + f3 0 v =
          2 * p3Scale * evalHybridP3 d aFuncs (ysq v) 0 0 * Real.exp (-(τ0 * ysq v) / 2) := by
      intro v _
      have hdot1 : (∑ a : Fin d, y v a * y 0 a) = 0 := by simp [hy_zero]
      have hdot2 : (∑ a : Fin d, y 0 a * y v a) = 0 := by simp [hy_zero]
      have hsym : evalHybridP3 d aFuncs 0 (ysq v) 0 = evalHybridP3 d aFuncs (ysq v) 0 0 :=
        evalHybridP3_symm d aFuncs 0 (ysq v) 0
      dsimp only [f3]
      rw [hysq_zero, hdot1, hdot2, hsym]
      simp only [mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
      ring
    have hf3_diag_le : ∀ v ∈ S_nz,
        (∑ w ∈ S_nz, f3 v w) ≤
          p3Scale * evalHybridP3 d aFuncs (ysq v) (ysq v) (ysq v) * Real.exp (-(τ0 * ysq v)) := by
      intro v hv
      have hvf := Finset.mem_filter.mp hv
      have hv0 : v ≠ 0 := ((hmem_Fset v).mp hvf.1).1
      have hv_ge1 : 1 ≤ ysq v := hysq_ge_one v hv0
      have hv_ltEr : ysq v < Er := hvf.2
      have hbound_w : ∀ w ∈ S_nz, f3 v w ≤ if w = v then f3 v v else 0 := by
        intro w hw
        split_ifs with hwv
        · subst hwv; exact le_rfl
        · have hwf := Finset.mem_filter.mp hw
          have hw0 : w ≠ 0 := ((hmem_Fset w).mp hwf.1).1
          have hw_ge1 : 1 ≤ ysq w := hysq_ge_one w hw0
          have hw_ltEr : ysq w < Er := hwf.2
          dsimp only [f3]
          refine mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos hp3Scale ?_)
              (Real.exp_pos _).le)
            (Real.exp_pos _).le
          by_cases hanti : w = -v
          · subst hanti
            have hdot : (∑ a : Fin d, y v a * y (-v) a) = -ysq v := by
              dsimp only [ysq]; rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun a _ => by rw [hy_neg]; ring
            rw [hysq_neg, hdot]
            exact h3_xmx (ysq v) hv_ge1 hv_ltEr.le
          · have hsub_ne : v - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hwv)
            have hadd_ne : v + w ≠ 0 := by
              intro h0; apply hanti; ext i
              have := congrFun h0 i; simp only [Pi.add_apply, Pi.zero_apply] at this
              simp only [Pi.neg_apply]; omega
            have h1_sub : 1 ≤ ysq (v - w) := hysq_ge_one (v - w) hsub_ne
            have h1_add : 1 ≤ ysq (v + w) := hysq_ge_one (v + w) hadd_ne
            have hexp_sub : ysq (v - w) = ysq v + ysq w - 2 * ∑ a : Fin d, y v a * y w a := by
              dsimp only [ysq]
              rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun a _ => by rw [hy_sub]; ring
            have hexp_add : ysq (v + w) = ysq v + ysq w + 2 * ∑ a : Fin d, y v a * y w a := by
              dsimp only [ysq]
              rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ => by rw [hy_add]; ring
            have hcs : (∑ a : Fin d, y v a * y w a) ^ 2 ≤ ysq v * ysq w :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (y v) (y w)
            rw [hexp_sub] at h1_sub
            rw [hexp_add] at h1_add
            exact h3_off (ysq v) (ysq w) (∑ a : Fin d, y v a * y w a)
              hv_ge1 hv_ltEr.le hw_ge1 hw_ltEr.le hcs h1_sub h1_add
      refine (Finset.sum_le_sum hbound_w).trans_eq ?_
      rw [Finset.sum_ite_eq' S_nz v (fun _ => f3 v v), ite_eq_left hv]
      dsimp only [f3]
      have hdot_self : (∑ a : Fin d, y v a * y v a) = ysq v := by
        dsimp only [ysq]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hdot_self, mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hf3_00]
    have hsum_ax : (∑ v ∈ S_nz, (f3 v 0 + f3 0 v)) =
        ∑ v ∈ S_nz, (2 * p3Scale * evalHybridP3 d aFuncs (ysq v) 0 0 * Real.exp (-(τ0 * ysq v) / 2)) :=
      Finset.sum_congr rfl hf3_axes
    rw [hsum_ax, add_assoc]
    have hdiag_tot := Finset.sum_le_sum hf3_diag_le
    rw [Finset.sum_add_distrib]
    linarith
  -- Step 6: Combine `f₂ + f₃` and apply `Zubrilina.zubrilina_fset_sum_le` to `h_tot`!
  let h_tot : (Fin d → ℤ) → ℝ := fun v =>
    f2 v + if ysq v < Er then
      2 * p3Scale * evalHybridP3 d aFuncs (ysq v) 0 0 * Real.exp (-(τ0 * ysq v) / 2) +
        p3Scale * evalHybridP3 d aFuncs (ysq v) (ysq v) (ysq v) * Real.exp (-(τ0 * ysq v))
    else 0
  have hhtot_even : ∀ v : Fin d → ℤ, h_tot (-v) = h_tot v := by
    intro v; dsimp only [h_tot]; rw [hf2_eq, hf2_eq, hysq_neg]
  have hhtot_bin : ∀ (b : Fin M) (v : Fin d → ℤ),
      E b.castSucc ≤ ysq v → ysq v < E b.succ → h_tot v ≤ g b := by
    intro b v hlo hhi
    dsimp only [h_tot]; rw [hf2_eq]
    by_cases hbr : b.val < r
    · have hEr_ge : E b.succ ≤ Er :=
        hE_mono.monotone (show b.succ ≤ ⟨r, by omega⟩ by change b.val + 1 ≤ r; omega)
      have hlt : ysq v < Er := lt_of_lt_of_le hhi hEr_ge
      rw [ite_eq_left hlt]
      have := hH_in b hbr (ysq v) hlo hhi.le
      linarith
    · have hEr_le : Er ≤ E b.castSucc :=
        hE_mono.monotone (show (⟨r, by omega⟩ : Fin (M + 1)) ≤ b.castSucc by change r ≤ b.val; omega)
      have hnot : ¬ ysq v < Er := not_lt.mpr (hEr_le.trans hlo)
      rw [ite_eq_right hnot, add_zero]
      exact hH_out b (by omega) (ysq v) hlo hhi.le
  have hFset_htot : (∑ v ∈ Fset, h_tot v) ≤ 2 * ((2 ^ d - 1 : Nat) : ℝ) * κ :=
    zubrilina_fset_sum_le hd2 y hy_add hy_sub hy_neg hy_two_mul hysq_ge_one
      hJ_pos hJM E hE0 hE_mono hEJ hEM_lt hEM_welch g hg_nn hg_anti hκ_empty hκ_short
      Fset hmem_Fset h_tot hhtot_even hhtot_bin
  have hcomb_eq : (∑ v ∈ Fset, h_tot v) =
      (∑ v ∈ Fset, f2 v) +
      ∑ v ∈ S_nz,
        (2 * p3Scale * evalHybridP3 d aFuncs (ysq v) 0 0 * Real.exp (-(τ0 * ysq v) / 2) +
          p3Scale * evalHybridP3 d aFuncs (ysq v) (ysq v) (ysq v) * Real.exp (-(τ0 * ysq v))) := by
    dsimp only [h_tot, S_nz]
    rw [Finset.sum_add_distrib]
    congr 1
    exact (Finset.sum_filter (fun v => ysq v < Er) _).symm
  have hLHS_le : (∑' v : Fin d → ℤ, f2 v) ≤ Peff := by
    have h0_le := hf3_psd.trans hf3_upper
    dsimp only [Peff]
    linarith
  -- Step 7: Lower-bound dual Poisson sum by `(1 / det Rs) * Q 0` and conclude!
  have hRHS_ge : (1 / (∏ i : Fin d, Rs i i)) * Q 0 ≤
      (1 / (∏ i : Fin d, Rs i i)) *
        (∑' w : Fin d → ℤ, Q (2 * Real.pi * dualSq Rs w 0) * Real.exp (-Real.pi * dualSq Rs w 0)) := by
    have hdetRs : 0 < ∏ i : Fin d, Rs i i := Finset.prod_pos fun i _ => hRs_pos i
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hdual0 : dualSq Rs 0 0 = 0 := by simp [dualSq, dualCoord_zero_h]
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
      summable_of_ne_finset_zero (s := {0}) fun w hw => ite_eq_right (Finset.notMem_singleton.mp hw)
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
    · have hprod2 : (∏ i : Fin d, R i i ^ 2) = (∏ i : Fin d, R i i) ^ 2 := by
        rw [Finset.prod_pow]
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

#print axioms hybridTrunc3Pt_upperTriangular

end HermiteSVP.Bkz.HybridTrunc3Pt
