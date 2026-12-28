import Submission.BkzMath.CohnElkies

/-!
# Zubrilina (2026) Modified Cohn–Elkies Linear Programming Bound on Hermite's Constant

This module gives a clean-room Lean 4 formalization of Nina Zubrilina's Theorem 1
(`arXiv:2610.35830`, *Improved lattice-packing bounds in small dimensions*) for upper-triangular
lattice bases directly on top of `CohnElkies.laguerre_poisson_upperTriangular`.

Key ingredients (pure finite-sum algebra — zero eigenvalues, zero orthonormal bases):
1. Parity cosets in `(Fin d → ℤ) / 2(Fin d → ℤ)` (`2^d - 1` nonzero classes, even vectors have
   normalized squared length `≥ 4`, distinct non-opposite vectors in the same class satisfy
   `2 |⟨y(v), y(w)⟩| ≤ |y(v)|² + |y(w)|² - 4`).
2. Equiangular / Welch bound `B(s)` via Cauchy–Schwarz on the diagonal of `S = ∑ u_i u_iᵀ`.
3. Orthogonal-complement Welch bound `A(a, s)` via the Frobenius-norm nonnegativity of
   `∑ z_i z_iᵀ - (m / (d - 1)) (I - u uᵀ)`.
4. Summation by parts over the annulus partition `1 = E₀ < ⋯ < E_J = 2 < ⋯ < E_M < 4`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace HermiteSVP.Bkz.Zubrilina

open scoped BigOperators Nat
open HermiteSVP.Bkz.CohnElkies

/-! ## Section 1: Zubrilina Class-Counting Functions & Budget -/

/-- Squared-radius equiangular cosine bound `c(√S) = 1 - 2 / S`. -/
noncomputable def zubC (S : ℝ) : ℝ :=
  1 - 2 / S

/-- Unconditional opposite-pair count bound `B(√S)` for a nonzero parity coset. -/
noncomputable def zubB (d : Nat) (S : ℝ) : Nat :=
  Nat.floor ((d : ℝ) * (1 - (zubC S) ^ 2) / (1 - (d : ℝ) * (zubC S) ^ 2))

/-- Squared angle bound `c_a² = (A + S - 4)² / (4 A S)` between a short pair (`< √A`) and
another pair (`< √S`) in the same parity coset. -/
noncomputable def zubCaSq (A S : ℝ) : ℝ :=
  (A + S - 4) ^ 2 / (4 * A * S)

/-- Projected orthogonal-complement cosine bound `c'_a = (c(√S) + c_a²) / (1 - c_a²)`. -/
noncomputable def zubCp (A S : ℝ) : ℝ :=
  (zubC S + zubCaSq A S) / (1 - zubCaSq A S)

/-- Conditional remaining-pair count bound `A(√A, √S)` when a coset contains a short pair `< √A`. -/
noncomputable def zubA (d : Nat) (A S : ℝ) : Nat :=
  if A + S ≤ 4 then 0
  else if ((d : ℝ) - 1) * (zubCp A S) ^ 2 < 1 then
    min (zubB d S - 1)
      (Nat.floor (((d : ℝ) - 1) * (1 - (zubCp A S) ^ 2) / (1 - ((d : ℝ) - 1) * (zubCp A S) ^ 2)))
  else
    zubB d S - 1

/-- Zero-extended step heights `g_k` (`g_k = 0` for `k ≥ M`). -/
def gExt {M : Nat} (g : Fin M → ℝ) (k : Nat) : ℝ :=
  if hk : k < M then g ⟨k, hk⟩ else 0

/-- Coset budget `κ_∅` when a nonzero parity coset has no short pair (`< √2`). -/
noncomputable def zubKappaEmpty {M : Nat} (d J : Nat) (E : Fin (M + 1) → ℝ) (g : Fin M → ℝ) : ℝ :=
  ∑ b : Fin M,
    if J ≤ b.val then (g b - gExt g (b.val + 1)) * (zubB d (E b.succ) : ℝ) else 0

/-- Coset budget `κ_j` when a nonzero parity coset has its unique short pair in bin `j < J`. -/
noncomputable def zubKappaShort {M : Nat} (d J : Nat) (E : Fin (M + 1) → ℝ) (g : Fin M → ℝ)
    (j : Fin M) : ℝ :=
  g j + ∑ b : Fin M,
    if J ≤ b.val then (g b - gExt g (b.val + 1)) * (zubA d (E j.succ) (E b.succ) : ℝ) else 0

/-! ## Section 2: Elementary Welch & Orthogonal-Complement Bounds (Zero Eigenvalues) -/

private theorem sum_gram_sq_eq {d N : Nat} (u : Fin N → Fin d → ℝ) :
    (∑ a : Fin d, ∑ b : Fin d, (∑ i : Fin N, u i a * u i b) ^ 2) =
      ∑ i : Fin N, ∑ j : Fin N, (∑ a : Fin d, u i a * u j a) ^ 2 := by
  have hL :
      (∑ a : Fin d, ∑ b : Fin d, (∑ i : Fin N, u i a * u i b) ^ 2) =
        ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin N, ∑ j : Fin N,
          (u i a * u j a) * (u i b * u j b) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hR :
      (∑ i : Fin N, ∑ j : Fin N, (∑ a : Fin d, u i a * u j a) ^ 2) =
        ∑ i : Fin N, ∑ j : Fin N, ∑ a : Fin d, ∑ b : Fin d,
          (u i a * u j a) * (u i b * u j b) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  rw [hL, hR]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext b
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext b
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private theorem sum_gram_sq_le {d N : Nat} (u : Fin N → Fin d → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hnorm : ∀ i : Fin N, ∑ a : Fin d, (u i a) ^ 2 = 1)
    (hip : ∀ i j : Fin N, i ≠ j → |∑ a : Fin d, u i a * u j a| ≤ c) :
    (∑ i : Fin N, ∑ j : Fin N, (∑ a : Fin d, u i a * u j a) ^ 2) ≤
      (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * c ^ 2 := by
  have hstep :
      (∑ i : Fin N, ∑ j : Fin N, (∑ a : Fin d, u i a * u j a) ^ 2) ≤
        ∑ i : Fin N, ∑ j : Fin N, (if i = j then (1 : ℝ) else c ^ 2) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs with hij
    · subst hij
      have hsq : ∑ a : Fin d, u i a * u i a = 1 := by
        simpa [sq] using hnorm i
      rw [hsq]; norm_num
    · have habs := hip i j hij
      have hsq : (∑ a : Fin d, u i a * u j a) ^ 2 = |∑ a : Fin d, u i a * u j a| ^ 2 :=
        (sq_abs _).symm
      rw [hsq]
      nlinarith [abs_nonneg (∑ a : Fin d, u i a * u j a)]
  refine hstep.trans_eq ?_
  have hinner : ∀ i : Fin N,
      (∑ j : Fin N, (if i = j then (1 : ℝ) else c ^ 2)) = 1 + ((N : ℝ) - 1) * c ^ 2 := by
    intro i
    have hsplit :
        (∑ j : Fin N, (if i = j then (1 : ℝ) else c ^ 2)) =
          (∑ j : Fin N, (if i = j then (1 - c ^ 2 : ℝ) else 0)) + ∑ _j : Fin N, c ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hsplit]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  calc
    (∑ i : Fin N, ∑ j : Fin N, (if i = j then (1 : ℝ) else c ^ 2))
        = ∑ _i : Fin N, (1 + ((N : ℝ) - 1) * c ^ 2) := Finset.sum_congr rfl fun i _ => hinner i
    _ = (N : ℝ) * (1 + ((N : ℝ) - 1) * c ^ 2) := by simp; ring
    _ = (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * c ^ 2 := by ring

/-- Welch / equiangular-lines bound via Cauchy–Schwarz on `S = ∑ u_i u_iᵀ` (zero eigenvalues). -/
theorem welch_card_le {d N : Nat} (hd : 1 ≤ d) (u : Fin N → Fin d → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hdc : (d : ℝ) * c ^ 2 < 1)
    (hnorm : ∀ i : Fin N, ∑ a : Fin d, (u i a) ^ 2 = 1)
    (hip : ∀ i j : Fin N, i ≠ j → |∑ a : Fin d, u i a * u j a| ≤ c) :
    (N : ℝ) ≤ (d : ℝ) * (1 - c ^ 2) / (1 - (d : ℝ) * c ^ 2) := by
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1dc : 0 < 1 - (d : ℝ) * c ^ 2 := by linarith
  have hc2 : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  by_cases hN0 : N = 0
  · subst hN0
    simp only [Nat.cast_zero]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) h1dc.le
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have htr : (∑ a : Fin d, ∑ i : Fin N, (u i a) ^ 2) = (N : ℝ) := by
    rw [Finset.sum_comm]
    simp [hnorm]
  have hcs : ((N : ℝ)) ^ 2 ≤ (d : ℝ) * ∑ a : Fin d, (∑ i : Fin N, (u i a) ^ 2) ^ 2 := by
    rw [← htr]
    let f : Fin d → ℝ := fun a => ∑ i : Fin N, (u i a) ^ 2
    have hnn : 0 ≤ ∑ a : Fin d, ∑ b : Fin d, (f a - f b) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp :
        (∑ a : Fin d, ∑ b : Fin d, (f a - f b) ^ 2) =
          2 * (d : ℝ) * (∑ a : Fin d, (f a) ^ 2) - 2 * (∑ a : Fin d, f a) ^ 2 := by
      have h1 : ∀ a : Fin d,
          (∑ b : Fin d, (f a - f b) ^ 2) =
            (d : ℝ) * (f a) ^ 2 - 2 * f a * (∑ b : Fin d, f b) + ∑ b : Fin d, (f b) ^ 2 := by
        intro a
        have hstep : ∀ b : Fin d, (f a - f b) ^ 2 = (f a) ^ 2 - (2 * f a) * f b + (f b) ^ 2 :=
          fun b => by ring
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      have h2f : (∑ x : Fin d, 2 * f x) = 2 * ∑ x : Fin d, f x := (Finset.mul_sum _ _ _).symm
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h2f]
      ring
    linarith
  have hdiag_le :
      (∑ a : Fin d, (∑ i : Fin N, (u i a) ^ 2) ^ 2) ≤
        ∑ a : Fin d, ∑ b : Fin d, (∑ i : Fin N, u i a * u i b) ^ 2 := by
    refine Finset.sum_le_sum fun a _ => ?_
    have hmem : a ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ a
    have hle := Finset.single_le_sum (f := fun b : Fin d => (∑ i : Fin N, u i a * u i b) ^ 2)
      (fun _ _ => sq_nonneg _) hmem
    simpa [sq] using hle
  have hgram : (∑ a : Fin d, ∑ b : Fin d, (∑ i : Fin N, u i a * u i b) ^ 2) ≤
      (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * c ^ 2 := by
    rw [sum_gram_sq_eq]
    exact sum_gram_sq_le u hc hnorm hip
  have hmain : (N : ℝ) ^ 2 ≤ (d : ℝ) * ((N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * c ^ 2) :=
    hcs.trans (mul_le_mul_of_nonneg_left (hdiag_le.trans hgram) (by linarith))
  have hlin : (N : ℝ) * (1 - (d : ℝ) * c ^ 2) ≤ (d : ℝ) * (1 - c ^ 2) := by
    have hmul : (N : ℝ) * ((N : ℝ) * (1 - (d : ℝ) * c ^ 2)) ≤ (N : ℝ) * ((d : ℝ) * (1 - c ^ 2)) := by
      nlinarith
    exact le_of_mul_le_mul_left hmul hNpos
  exact (le_div_iff₀ h1dc).mpr hlin

/-- Orthogonal-complement Welch bound in `u^⊥` via `‖∑ z_i z_iᵀ - (m/(d-1)) (I - u uᵀ)‖_F² ≥ 0`
(zero orthonormal bases, zero eigenvalues). -/
theorem ortho_welch_card_le {d m : Nat} (hd : 2 ≤ d) (u : Fin d → ℝ) (z : Fin m → Fin d → ℝ)
    {c' : ℝ} (hc' : 0 ≤ c') (hdc' : ((d : ℝ) - 1) * c' ^ 2 < 1)
    (hu : ∑ a : Fin d, (u a) ^ 2 = 1)
    (hnorm : ∀ i : Fin m, ∑ a : Fin d, (z i a) ^ 2 = 1)
    (hortho : ∀ i : Fin m, ∑ a : Fin d, z i a * u a = 0)
    (hip : ∀ i j : Fin m, i ≠ j → |∑ a : Fin d, z i a * z j a| ≤ c') :
    (m : ℝ) ≤ ((d : ℝ) - 1) * (1 - c' ^ 2) / (1 - ((d : ℝ) - 1) * c' ^ 2) := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h1dc' : 0 < 1 - ((d : ℝ) - 1) * c' ^ 2 := by linarith
  have hc'2 : c' ^ 2 ≤ 1 := by nlinarith [sq_nonneg c']
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Nat.cast_zero]
    exact div_nonneg (mul_nonneg hd1.le (by linarith)) h1dc'.le
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
  let lam : ℝ := (m : ℝ) / ((d : ℝ) - 1)
  let P : Fin d → Fin d → ℝ := fun a b => (if a = b then (1 : ℝ) else 0) - u a * u b
  have hfrob : 0 ≤ ∑ a : Fin d, ∑ b : Fin d, ((∑ i : Fin m, z i a * z i b) - lam * P a b) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcross :
      (∑ a : Fin d, ∑ b : Fin d, (∑ i : Fin m, z i a * z i b) * P a b) = (m : ℝ) := by
    have h1 :
        (∑ a : Fin d, ∑ b : Fin d, (∑ i : Fin m, z i a * z i b) * P a b) =
          ∑ i : Fin m, ∑ a : Fin d, ∑ b : Fin d, (z i a * z i b) * P a b := by
      conv_lhs =>
        arg 2; ext a; arg 2; ext b
        rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext b
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    rw [h1]
    have hterm : ∀ i : Fin m, (∑ a : Fin d, ∑ b : Fin d, (z i a * z i b) * P a b) = 1 := by
      intro i
      have hsplit :
          (∑ a : Fin d, ∑ b : Fin d, (z i a * z i b) * P a b) =
            (∑ a : Fin d, ∑ b : Fin d, if a = b then (z i a * z i b) else 0) -
              ∑ a : Fin d, ∑ b : Fin d, (z i a * u a) * (z i b * u b) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => by dsimp only [P]; split_ifs <;> ring
      rw [hsplit]
      have hdiag : (∑ a : Fin d, ∑ b : Fin d, if a = b then z i a * z i b else 0) = 1 := by
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        simpa [sq] using hnorm i
      have hor : (∑ a : Fin d, ∑ b : Fin d, (z i a * u a) * (z i b * u b)) = 0 := by
        have : (∑ a : Fin d, ∑ b : Fin d, (z i a * u a) * (z i b * u b)) =
            (∑ a : Fin d, z i a * u a) * (∑ b : Fin d, z i b * u b) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
        rw [this, hortho i, mul_zero]
      rw [hdiag, hor, sub_zero]
    simp [hterm]
  have hPsq : (∑ a : Fin d, ∑ b : Fin d, (P a b) ^ 2) = (d : ℝ) - 1 := by
    have hsplit :
        (∑ a : Fin d, ∑ b : Fin d, (P a b) ^ 2) =
          (∑ a : Fin d, ∑ b : Fin d, (if a = b then (1 : ℝ) else 0)) -
            2 * (∑ a : Fin d, ∑ b : Fin d, if a = b then (u a * u b) else 0) +
              ∑ a : Fin d, ∑ b : Fin d, (u a) ^ 2 * (u b) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by dsimp only [P]; split_ifs <;> ring
    rw [hsplit]
    have h1 : (∑ a : Fin d, ∑ b : Fin d, (if a = b then (1 : ℝ) else 0)) = (d : ℝ) := by
      simp
    have h2 : (∑ a : Fin d, ∑ b : Fin d, if a = b then u a * u b else 0) = 1 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      simpa [sq] using hu
    have h3 : (∑ a : Fin d, ∑ b : Fin d, (u a) ^ 2 * (u b) ^ 2) = 1 := by
      have : (∑ a : Fin d, ∑ b : Fin d, (u a) ^ 2 * (u b) ^ 2) =
          (∑ a : Fin d, (u a) ^ 2) * (∑ b : Fin d, (u b) ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      rw [this, hu, mul_one]
    rw [h1, h2, h3]; ring
  have hexpand :
      (∑ a : Fin d, ∑ b : Fin d, ((∑ i : Fin m, z i a * z i b) - lam * P a b) ^ 2) =
        (∑ a : Fin d, ∑ b : Fin d, (∑ i : Fin m, z i a * z i b) ^ 2) -
          2 * lam * (∑ a : Fin d, ∑ b : Fin d, (∑ i : Fin m, z i a * z i b) * P a b) +
            lam ^ 2 * (∑ a : Fin d, ∑ b : Fin d, (P a b) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hexpand, sum_gram_sq_eq, hcross, hPsq] at hfrob
  have hlam_simp :
      -2 * lam * (m : ℝ) + lam ^ 2 * ((d : ℝ) - 1) = -((m : ℝ) ^ 2 / ((d : ℝ) - 1)) := by
    dsimp only [lam]
    field_simp [hd1.ne']
    ring
  have hgram := sum_gram_sq_le z hc' hnorm hip
  have hsq_le : (m : ℝ) ^ 2 / ((d : ℝ) - 1) ≤ (m : ℝ) + (m : ℝ) * ((m : ℝ) - 1) * c' ^ 2 := by
    linarith
  have hmain : (m : ℝ) ^ 2 ≤ ((d : ℝ) - 1) * ((m : ℝ) + (m : ℝ) * ((m : ℝ) - 1) * c' ^ 2) := by
    have := (div_le_iff₀ hd1).mp hsq_le
    linarith
  have hlin : (m : ℝ) * (1 - ((d : ℝ) - 1) * c' ^ 2) ≤ ((d : ℝ) - 1) * (1 - c' ^ 2) := by
    have hmul : (m : ℝ) * ((m : ℝ) * (1 - ((d : ℝ) - 1) * c' ^ 2)) ≤
        (m : ℝ) * (((d : ℝ) - 1) * (1 - c' ^ 2)) := by
      nlinarith
    exact le_of_mul_le_mul_left hmul hmpos
  exact (le_div_iff₀ h1dc').mpr hlin

/-! ## Section 3: Parity Cosets, Pair Representatives, and Cosine Monotonicity -/

/-- Parity coset in `(Fin d → ℤ) / 2(Fin d → ℤ)`. -/
def parity {d : Nat} (v : Fin d → ℤ) : Fin d → Bool :=
  fun i => decide (v i % 2 ≠ 0)

private theorem parity_neg {d : Nat} (v : Fin d → ℤ) : parity (-v) = parity v := by
  ext i
  simp only [parity, Pi.neg_apply, decide_eq_decide]
  omega

private theorem parity_zero_iff {d : Nat} (v : Fin d → ℤ) :
    parity v = (fun _ => false) ↔ ∀ i : Fin d, v i % 2 = 0 := by
  constructor
  · intro h i
    have hi := congrFun h i
    simp only [parity, decide_eq_false_iff_not, not_not] at hi
    exact hi
  · intro h
    ext i
    simp [parity, h i]

private theorem parity_eq_iff_add_even {d : Nat} (v w : Fin d → ℤ) :
    parity v = parity w → (∀ i : Fin d, (v i + w i) % 2 = 0 ∧ (v i - w i) % 2 = 0) := by
  intro h i
  have hi := congrFun h i
  simp only [parity, decide_eq_decide] at hi
  omega

/-- Canonical positive representative of `{±v}` for `v ≠ 0`: first nonzero entry is positive. -/
private def isPosRep {d : Nat} (v : Fin d → ℤ) : Prop :=
  ∃ k : Fin d, 0 < v k ∧ ∀ j : Fin d, j < k → v j = 0

private theorem isPosRep_ne_zero {d : Nat} {v : Fin d → ℤ} (hv : isPosRep v) : v ≠ 0 := by
  rcases hv with ⟨k, hk, _⟩
  intro h0
  rw [h0] at hk
  simp at hk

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
    apply hv
    ext k
    have hk : k ∉ S := by rw [h]; exact Finset.notMem_empty k
    simpa [S] using hk
  let k := S.min' hSne
  have hk_mem : k ∈ S := Finset.min'_mem S hSne
  have hk_ne : v k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
  have hlt : ∀ j : Fin d, j < k → v j = 0 := by
    intro j hj
    by_contra hjne
    have hjm : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩
    exact not_le_of_gt hj (Finset.min'_le S j hjm)
  rcases lt_or_gt_of_ne hk_ne with hneg | hpos
  · right
    refine ⟨k, by simp; omega, fun j hj => by simp [hlt j hj]⟩
  · left
    exact ⟨k, hpos, hlt⟩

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

/-- Monotonicity of `F(x, y) = (x² + y² - 4) / (2xy)` on `0 < x ≤ X`, `0 < y ≤ Y`, `X² ≤ 4`, `Y² ≤ 4`. -/
private theorem cosBound_mono {x y X Y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hX : x ≤ X) (hY : y ≤ Y) (hX4 : X ^ 2 ≤ 4) (hY4 : Y ^ 2 ≤ 4) :
    (x ^ 2 + y ^ 2 - 4) / (2 * x * y) ≤ (X ^ 2 + Y ^ 2 - 4) / (2 * X * Y) := by
  have hXpos : 0 < X := lt_of_lt_of_le hx hX
  have hYpos : 0 < Y := lt_of_lt_of_le hy hY
  have hy4 : y ^ 2 ≤ 4 := by nlinarith
  have hstep1 : (x ^ 2 + y ^ 2 - 4) / (2 * x * y) ≤ (X ^ 2 + y ^ 2 - 4) / (2 * X * y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (X ^ 2 + y ^ 2 - 4) * (2 * x * y) - (x ^ 2 + y ^ 2 - 4) * (2 * X * y) =
        2 * y * (X - x) * (x * X + (4 - y ^ 2)) := by ring
    nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * y) (by linarith : 0 ≤ X - x))
      (by nlinarith : 0 ≤ x * X + (4 - y ^ 2))]
  have hstep2 : (X ^ 2 + y ^ 2 - 4) / (2 * X * y) ≤ (X ^ 2 + Y ^ 2 - 4) / (2 * X * Y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (X ^ 2 + Y ^ 2 - 4) * (2 * X * y) - (X ^ 2 + y ^ 2 - 4) * (2 * X * Y) =
        2 * X * (Y - y) * (y * Y + (4 - X ^ 2)) := by ring
    nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * X) (by linarith : 0 ≤ Y - y))
      (by nlinarith : 0 ≤ y * Y + (4 - X ^ 2))]
  exact hstep1.trans hstep2

/-! ## Section 4: Summation by Parts for Monotone Annulus Weights -/

private theorem sum_Ico_sub_succ (f : Nat → ℝ) :
    ∀ {a b : Nat}, a ≤ b → ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring

private theorem sum_by_parts_tail {M J : Nat} (_hJM : J ≤ M)
    (g : Fin M → ℝ) (m : Fin M → ℝ) :
    (∑ l : Fin M, if J ≤ l.val then g l * m l else 0) =
      ∑ b : Fin M,
        if J ≤ b.val then
          (g b - gExt g (b.val + 1)) *
            (∑ l : Fin M, if J ≤ l.val ∧ l.val ≤ b.val then m l else 0)
        else 0 := by
  have htele : ∀ l : Fin M, J ≤ l.val →
      (∑ b : Fin M, if l.val ≤ b.val then (g b - gExt g (b.val + 1)) else 0) = g l := by
    intro l _hl
    have hfilter :
        (∑ b : Fin M, if l.val ≤ b.val then (g b - gExt g (b.val + 1)) else 0) =
          ∑ b ∈ Finset.univ.filter (fun b : Fin M => l.val ≤ b.val),
            (g b - gExt g (b.val + 1)) := by
      rw [Finset.sum_filter]
    rw [hfilter]
    have hbij :
        (∑ b ∈ Finset.univ.filter (fun b : Fin M => l.val ≤ b.val),
            (g b - gExt g (b.val + 1))) =
          ∑ k ∈ Finset.Ico l.val M, (gExt g k - gExt g (k + 1)) := by
      refine Finset.sum_bij'
        (fun (b : Fin M) _ => b.val)
        (fun k hk => ⟨k, (Finset.mem_Ico.mp hk).2⟩)
        (fun b hb => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hb).2, b.isLt⟩)
        (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩)
        (fun _ _ => rfl) (fun _ _ => rfl) ?_
      intro b _
      simp [gExt, b.isLt]
    rw [hbij, sum_Ico_sub_succ (fun k => gExt g k) (Nat.le_of_lt l.isLt)]
    simp [gExt, l.isLt]
  calc
    (∑ l : Fin M, if J ≤ l.val then g l * m l else 0)
        = ∑ l : Fin M, if J ≤ l.val then
            (∑ b : Fin M, if l.val ≤ b.val then (g b - gExt g (b.val + 1)) else 0) * m l
          else 0 := by
            refine Finset.sum_congr rfl fun l _ => ?_
            split_ifs with hl
            · rw [htele l hl]
            · rfl
    _ = ∑ l : Fin M, ∑ b : Fin M,
          if J ≤ l.val ∧ l.val ≤ b.val then (g b - gExt g (b.val + 1)) * m l else 0 := by
            refine Finset.sum_congr rfl fun l _ => ?_
            by_cases hl : J ≤ l.val
            · simp only [hl, ↓reduceIte, true_and, Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
            · simp [hl]
    _ = ∑ b : Fin M, ∑ l : Fin M,
          if J ≤ l.val ∧ l.val ≤ b.val then (g b - gExt g (b.val + 1)) * m l else 0 :=
            Finset.sum_comm
    _ = ∑ b : Fin M,
          if J ≤ b.val then
            (g b - gExt g (b.val + 1)) *
              (∑ l : Fin M, if J ≤ l.val ∧ l.val ≤ b.val then m l else 0)
          else 0 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hb : J ≤ b.val
            · simp only [hb, ↓reduceIte, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
            · simp only [hb, ↓reduceIte]
              refine Finset.sum_eq_zero fun l _ => ?_
              have hnot : ¬ (J ≤ l.val ∧ l.val ≤ b.val) := by omega
              simp only [hnot, ↓reduceIte]

/-! ## Section 5: Master Theorem (`zubrilina_upperTriangular`) -/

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

private theorem exists_bin_of_Ico {M : Nat} (E : Fin (M + 1) → ℝ) (_hE_mono : StrictMono E)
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
  refine ⟨⟨k.val, hk_ltM⟩, ?_, ?_⟩
  · simpa [Fin.castSucc] using hk_le
  · by_contra hge
    push Not at hge
    have hmem : (⟨k.val + 1, by omega⟩ : Fin (M + 1)) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
    have hle := Finset.le_max' S ⟨k.val + 1, by omega⟩ hmem
    have hlt : k < ⟨k.val + 1, by omega⟩ := by change k.val < k.val + 1; omega
    exact not_le_of_gt hlt hle

/-- **Zubrilina (2026) Parity-Coset Finite-Sum Bound**:
For any normalized lattice coordinates `y : (Fin d → ℤ) → (Fin d → ℝ)` (with minimum nonzero
squared length `≥ 1`) and any even function `hfun : (Fin d → ℤ) → ℝ` bounded above by `g b` on
each bin `E b ≤ |y v|² < E (b+1)`, the sum of `hfun` over all nonzero `v` with `|y v|² < E M`
is bounded above by `2 * (2^d - 1) * κ`. -/
theorem zubrilina_fset_sum_le {d : Nat} (hd : 2 ≤ d)
    (y : (Fin d → ℤ) → (Fin d → ℝ))
    (hy_add : ∀ v w : Fin d → ℤ, ∀ i : Fin d, y (v + w) i = y v i + y w i)
    (hy_sub : ∀ v w : Fin d → ℤ, ∀ i : Fin d, y (v - w) i = y v i - y w i)
    (hy_neg : ∀ v : Fin d → ℤ, ∀ i : Fin d, y (-v) i = -y v i)
    (hy_two_mul : ∀ v : Fin d → ℤ, ∀ i : Fin d, y (fun j => 2 * v j) i = 2 * y v i)
    (hysq_ge_one : ∀ v : Fin d → ℤ, v ≠ 0 → 1 ≤ ∑ i : Fin d, (y v i) ^ 2)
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
    {κ : ℝ}
    (hκ_empty : zubKappaEmpty d J E g ≤ κ)
    (hκ_short : ∀ j : Fin M, j.val < J → zubKappaShort d J E g j ≤ κ)
    (Fset : Finset (Fin d → ℤ))
    (hmem_Fset : ∀ v : Fin d → ℤ, v ∈ Fset ↔ v ≠ 0 ∧ (∑ i : Fin d, (y v i) ^ 2) < E ⟨M, Nat.lt_succ_self M⟩)
    (hfun : (Fin d → ℤ) → ℝ)
    (hhfun_even : ∀ v : Fin d → ℤ, hfun (-v) = hfun v)
    (hfun_bin : ∀ (b : Fin M) (v : Fin d → ℤ),
      E b.castSucc ≤ (∑ i : Fin d, (y v i) ^ 2) → (∑ i : Fin d, (y v i) ^ 2) < E b.succ →
      hfun v ≤ g b) :
    (∑ v ∈ Fset, hfun v) ≤ 2 * ((2 ^ d - 1 : Nat) : ℝ) * κ := by
  classical
  have hd_ge1 : 1 ≤ d := by omega
  let ysq : (Fin d → ℤ) → ℝ := fun v => ∑ i : Fin d, (y v i) ^ 2
  have hysq_neg : ∀ v : Fin d → ℤ, ysq (-v) = ysq v := by
    intro v; dsimp only [ysq]; refine Finset.sum_congr rfl fun i _ => by rw [hy_neg, neg_sq]
  have hysq_even_ge_four : ∀ v : Fin d → ℤ, v ≠ 0 → parity v = (fun _ => false) → 4 ≤ ysq v := by
    intro v hv hp
    have hev := (parity_zero_iff v).mp hp
    let v' : Fin d → ℤ := fun j => v j / 2
    have hv_eq : v = fun j => 2 * v' j := by ext j; dsimp [v']; have := hev j; omega
    have hv'_ne : v' ≠ 0 := by
      intro h0; apply hv; rw [hv_eq]; ext j; simp [h0]
    have hysq4 : ysq v = 4 * ysq v' := by
      conv_lhs => rw [hv_eq]
      dsimp only [ysq]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [hy_two_mul]; ring
    rw [hysq4]
    linarith [hysq_ge_one v' hv'_ne]
  have hcoset_ip : ∀ v w : Fin d → ℤ, parity v = parity w → v ≠ w → v ≠ -w →
      2 * |∑ i : Fin d, y v i * y w i| ≤ ysq v + ysq w - 4 := by
    intro v w hp hne hneneg
    have hev := parity_eq_iff_add_even v w hp
    have hvp_ne : v + w ≠ 0 := by
      intro h0; apply hneneg; ext j
      have := congrFun h0 j; simp only [Pi.add_apply, Pi.zero_apply] at this
      simp only [Pi.neg_apply]; omega
    have hvm_ne : v - w ≠ 0 := sub_ne_zero.mpr hne
    have hvp_par : parity (v + w) = (fun _ => false) :=
      (parity_zero_iff _).mpr fun j => (hev j).1
    have hvm_par : parity (v - w) = (fun _ => false) :=
      (parity_zero_iff _).mpr fun j => (hev j).2
    have h4p : 4 ≤ ysq (v + w) := hysq_even_ge_four (v + w) hvp_ne hvp_par
    have h4m : 4 ≤ ysq (v - w) := hysq_even_ge_four (v - w) hvm_ne hvm_par
    have hexp_p : ysq (v + w) = ysq v + ysq w + 2 * ∑ i : Fin d, y v i * y w i := by
      dsimp only [ysq]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [hy_add]; ring
    have hexp_m : ysq (v - w) = ysq v + ysq w - 2 * ∑ i : Fin d, y v i * y w i := by
      dsimp only [ysq]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [hy_sub]; ring
    rw [hexp_p] at h4p
    rw [hexp_m] at h4m
    have habs_le : |∑ i : Fin d, y v i * y w i| ≤ (ysq v + ysq w - 4) / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  let EM : ℝ := E ⟨M, Nat.lt_succ_self M⟩
  have hcoset_bound : ∀ p : Fin d → Bool, p ≠ (fun _ => false) →
      (∑ v ∈ Fset.filter (fun v => parity v = p), hfun v) ≤ 2 * κ := by
    intro p hp_ne
    let C : Finset (Fin d → ℤ) := Fset.filter (fun v => parity v = p)
    have h0C : (0 : Fin d → ℤ) ∉ C := by
      intro h; exact ((hmem_Fset 0).mp (Finset.mem_filter.mp h).1).1 rfl
    have hnegC : ∀ v, v ∈ C → -v ∈ C := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvF, hvP⟩
      rcases (hmem_Fset v).mp hvF with ⟨hv0, hvlt⟩
      refine Finset.mem_filter.mpr ⟨(hmem_Fset (-v)).mpr ⟨neg_ne_zero.mpr hv0, ?_⟩, ?_⟩
      · change ysq (-v) < EM; rwa [hysq_neg]
      · rwa [parity_neg]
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
        exact hE_mono (show (⟨J, by omega⟩ : Fin (M + 1)) < b.succ by
          change J < b.val + 1; omega)
      have hS_leM : Sval ≤ EM :=
        hE_mono.monotone (show b.succ ≤ ⟨M, Nat.lt_succ_self M⟩ by
          change b.val + 1 ≤ M; omega)
      have hS_lt4 : Sval < 4 := lt_of_le_of_lt hS_leM hEM_lt
      have hS_pos : 0 < Sval := by linarith
      have hcS_nn : 0 ≤ zubC Sval := by
        dsimp only [zubC]
        have : 2 / Sval ≤ 1 := (div_le_one hS_pos).mpr (by linarith)
        linarith
      have hcS_leM : zubC Sval ≤ zubC EM := by
        dsimp only [zubC]
        have : 2 / EM ≤ 2 / Sval := div_le_div_of_nonneg_left (by norm_num) hS_pos hS_leM
        linarith
      have hdcS : (d : ℝ) * (zubC Sval) ^ 2 < 1 := by
        have hsq : (zubC Sval) ^ 2 ≤ (zubC EM) ^ 2 := by nlinarith
        nlinarith [show (0 : ℝ) ≤ (d : ℝ) by positivity]
      let u : Fin Sub.card → Fin d → ℝ := fun i a =>
        y (eSub i).val a / Real.sqrt (ysq (eSub i).val)
      have hu_norm : ∀ i : Fin Sub.card, ∑ a : Fin d, (u i a) ^ 2 = 1 := by
        intro i
        have hi := hRC_mem (eSub i).val (Finset.mem_filter.mp (eSub i).property).1
        have hpos : 0 < ysq (eSub i).val := by linarith [hi.2.1]
        dsimp only [u]
        simp only [div_pow, Real.sq_sqrt hpos.le, ← Finset.sum_div]
        exact div_self hpos.ne'
      have hu_ip : ∀ i j : Fin Sub.card, i ≠ j → |∑ a : Fin d, u i a * u j a| ≤ zubC Sval := by
        intro i j hij
        let vi := (eSub i).val
        let vj := (eSub j).val
        have hvi_f := Finset.mem_filter.mp (eSub i).property
        have hvj_f := Finset.mem_filter.mp (eSub j).property
        have hvi := hRC_mem vi hvi_f.1
        have hvj := hRC_mem vj hvj_f.1
        have hne : vi ≠ vj := fun h => hij (eSub.injective (Subtype.ext h))
        have hneneg : vi ≠ -vj := fun h => isPosRep_not_neg hvj.2.2.2.2 (h ▸ hvi.2.2.2.2)
        have hpar : parity vi = parity vj := hvi.2.2.2.1.trans hvj.2.2.2.1.symm
        have hip := hcoset_ip vi vj hpar hne hneneg
        have hri_pos : 0 < Real.sqrt (ysq vi) := Real.sqrt_pos.mpr (by linarith [hvi.2.1])
        have hrj_pos : 0 < Real.sqrt (ysq vj) := Real.sqrt_pos.mpr (by linarith [hvj.2.1])
        have hsum_eq : (∑ a : Fin d, u i a * u j a) =
            (∑ a : Fin d, y vi a * y vj a) / (Real.sqrt (ysq vi) * Real.sqrt (ysq vj)) := by
          dsimp only [u, vi, vj]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun a _ => by ring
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
          rw [hmul]
          dsimp only [zubC]
          field_simp [hS_pos.ne']
          ring
        exact (hstep1.trans hstep2).trans_eq hF_eq
      have hwelch := welch_card_le hd_ge1 u hcS_nn hdcS hu_norm hu_ip
      exact Nat.le_floor hwelch
    let RCb : Fin M → Finset (Fin d → ℤ) := fun b =>
      RC.filter (fun v => E b.castSucc ≤ ysq v ∧ ysq v < E b.succ)
    have hRC_sum_le : (∑ v ∈ RC, hfun v) ≤ ∑ b : Fin M, g b * ((RCb b).card : ℝ) := by
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin M))) RCb := by
        intro b₁ _ b₂ _ hne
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
      have hcover : RC = Finset.univ.biUnion RCb := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, RCb, Finset.mem_filter]
        constructor
        · intro hv
          have hm := hRC_mem v hv
          obtain ⟨b, hlo, hhi⟩ := exists_bin_of_Ico E hE_mono (by rw [hE0]; exact hm.2.1) hm.2.2.1
          exact ⟨b, hv, hlo, hhi⟩
        · rintro ⟨_, hv, _⟩; exact hv
      conv_lhs => rw [hcover]
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_le_sum fun b _ => ?_
      calc
        (∑ v ∈ RCb b, hfun v) ≤ ∑ _v ∈ RCb b, g b := by
          refine Finset.sum_le_sum fun v hv => ?_
          rcases (Finset.mem_filter.mp hv).2 with ⟨hlo, hhi⟩
          exact hfun_bin b v hlo hhi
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
      have hdisj : Set.PairwiseDisjoint (↑idxSet) RCb := by
        intro b₁ _ b₂ _ hne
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
      have hset_eq : RC.filter (fun v => 2 ≤ ysq v ∧ ysq v < E b.succ) = idxSet.biUnion RCb := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_biUnion, idxSet, Finset.mem_univ, true_and, RCb]
        constructor
        · rintro ⟨hv, h2, hhi⟩
          have hm := hRC_mem v hv
          obtain ⟨l, hlo_l, hhi_l⟩ := exists_bin_of_Ico E hE_mono (by rw [hE0]; exact hm.2.1) hm.2.2.1
          have hlJ : J ≤ l.val := by
            by_contra hlt
            have : E l.succ ≤ E ⟨J, by omega⟩ :=
              hE_mono.monotone (show l.succ ≤ ⟨J, by omega⟩ by change l.val + 1 ≤ J; omega)
            rw [hEJ] at this
            linarith
          have hlb : l.val ≤ b.val := by
            by_contra hgt
            have : E b.succ ≤ E l.castSucc :=
              hE_mono.monotone (show b.succ ≤ l.castSucc by change b.val + 1 ≤ l.val; omega)
            linarith
          exact ⟨l, ⟨hlJ, hlb⟩, hv, hlo_l, hhi_l⟩
        · rintro ⟨l, ⟨hlJ, hlb⟩, hv, hlo_l, hhi_l⟩
          refine ⟨hv, ?_, ?_⟩
          · have : E ⟨J, by omega⟩ ≤ E l.castSucc :=
              hE_mono.monotone (show (⟨J, by omega⟩ : Fin (M + 1)) ≤ l.castSucc by
                change J ≤ l.val; omega)
            rw [hEJ] at this
            linarith
          · have : E l.succ ≤ E b.succ :=
              hE_mono.monotone (show l.succ ≤ b.succ by change l.val + 1 ≤ b.val + 1; omega)
            linarith
      rw [hset_eq, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.sum_filter]
    have hg_diff_nn : ∀ b : Fin M, J ≤ b.val → 0 ≤ g b - gExt g (b.val + 1) := by
      intro b hbJ
      dsimp only [gExt]
      split_ifs with hlt
      · have := hg_anti b ⟨b.val + 1, hlt⟩ hbJ (show b ≤ ⟨b.val + 1, hlt⟩ by simp [Fin.le_def])
        linarith
      · linarith [hg_nn b]
    let ShortSet : Finset (Fin d → ℤ) := RC.filter (fun v => ysq v < 2)
    have hShort_subsing : ∀ v₁ ∈ ShortSet, ∀ v₂ ∈ ShortSet, v₁ = v₂ := by
      intro v₁ hv₁ v₂ hv₂
      by_contra hne
      rcases Finset.mem_filter.mp hv₁ with ⟨h1RC, h1lt⟩
      rcases Finset.mem_filter.mp hv₂ with ⟨h2RC, h2lt⟩
      have hm1 := hRC_mem v₁ h1RC
      have hm2 := hRC_mem v₂ h2RC
      have hneneg : v₁ ≠ -v₂ := fun h => isPosRep_not_neg hm2.2.2.2.2 (h ▸ hm1.2.2.2.2)
      have hip := hcoset_ip v₁ v₂ (hm1.2.2.2.1.trans hm2.2.2.2.1.symm) hne hneneg
      have habs := abs_nonneg (∑ i : Fin d, y v₁ i * y v₂ i)
      linarith
    by_cases hShort_empty : ShortSet = ∅
    · have hshort_zero : (∑ b : Fin M, if b.val < J then g b * ((RCb b).card : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        split_ifs with hb
        · have hemp : RCb b = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro v hv
            rcases Finset.mem_filter.mp hv with ⟨hvRC, _, hhi⟩
            have hle2 : E b.succ ≤ 2 := by
              rw [← hEJ]
              exact hE_mono.monotone (show b.succ ≤ ⟨J, by omega⟩ by simp [Fin.le_def]; omega)
            have hmemS : v ∈ ShortSet := Finset.mem_filter.mpr ⟨hvRC, lt_of_lt_of_le hhi hle2⟩
            rw [hShort_empty] at hmemS
            exact Finset.notMem_empty v hmemS
          simp [hemp]
        · rfl
      refine hRC_sum_le.trans ?_
      rw [hsplit_short_long, hshort_zero, zero_add, sum_by_parts_tail hJM.le]
      refine (Finset.sum_le_sum fun b _ => ?_).trans hκ_empty
      split_ifs with hbJ
      · rw [hN_card b hbJ]
        refine mul_le_mul_of_nonneg_left ?_ (hg_diff_nn b hbJ)
        have hsub : RC.filter (fun v => 2 ≤ ysq v ∧ ysq v < E b.succ) ⊆
            RC.filter (fun v => ysq v < E b.succ) := fun v hv =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2.2⟩
        exact_mod_cast (Finset.card_le_card hsub).trans (hcard_B b hbJ)
      · exact le_rfl
    · obtain ⟨vs, hvs_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hShort_empty
      rcases Finset.mem_filter.mp hvs_mem with ⟨hvs_RC, hvs_lt2⟩
      have hvs_info := hRC_mem vs hvs_RC
      obtain ⟨j, hj_lo, hj_hi⟩ :=
        exists_bin_of_Ico E hE_mono (by rw [hE0]; exact hvs_info.2.1) hvs_info.2.2.1
      have hj_ltJ : j.val < J := by
        by_contra hge
        have : E ⟨J, by omega⟩ ≤ E j.castSucc :=
          hE_mono.monotone (show (⟨J, by omega⟩ : Fin (M + 1)) ≤ j.castSucc by
            simp [Fin.le_def]; omega)
        rw [hEJ] at this
        linarith
      have hshort_eq : (∑ b : Fin M, if b.val < J then g b * ((RCb b).card : ℝ) else 0) = g j := by
        have hterm : ∀ b : Fin M,
            (if b.val < J then g b * ((RCb b).card : ℝ) else 0) =
              if b = j then g j else 0 := by
          intro b
          by_cases hbj : b = j
          · subst hbj
            simp only [hj_ltJ, ↓reduceIte]
            have hsing : RCb b = {vs} := by
              ext v
              simp only [RCb, Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨hvRC, _, hhi⟩
                have hle2 : E b.succ ≤ 2 := by
                  rw [← hEJ]
                  exact hE_mono.monotone (show b.succ ≤ ⟨J, by omega⟩ by simp [Fin.le_def]; omega)
                exact hShort_subsing v (Finset.mem_filter.mpr ⟨hvRC, lt_of_lt_of_le hhi hle2⟩)
                  vs hvs_mem
              · rintro rfl; exact ⟨hvs_RC, hj_lo, hj_hi⟩
            simp [hsing]
          · simp only [hbj, ↓reduceIte]
            split_ifs with hbJ
            · have hemp : RCb b = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro v hv
                rcases Finset.mem_filter.mp hv with ⟨hvRC, hlo, hhi⟩
                have hle2 : E b.succ ≤ 2 := by
                  rw [← hEJ]
                  exact hE_mono.monotone (show b.succ ≤ ⟨J, by omega⟩ by simp [Fin.le_def]; omega)
                have hveq := hShort_subsing v (Finset.mem_filter.mpr ⟨hvRC, lt_of_lt_of_le hhi hle2⟩)
                  vs hvs_mem
                subst hveq
                rcases lt_or_gt_of_ne hbj with hlt | hgt
                · have : E b.succ ≤ E j.castSucc :=
                    hE_mono.monotone (show b.succ ≤ j.castSucc by simp [Fin.le_def]; exact hlt)
                  linarith
                · have : E j.succ ≤ E b.castSucc :=
                    hE_mono.monotone (show j.succ ≤ b.castSucc by simp [Fin.le_def]; exact hgt)
                  linarith
              simp [hemp]
            · rfl
        rw [Finset.sum_congr rfl fun b _ => hterm b]
        simp
      have hcard_A : ∀ b : Fin M, J ≤ b.val →
          (RC.filter (fun v => 2 ≤ ysq v ∧ ysq v < E b.succ)).card ≤
            zubA d (E j.succ) (E b.succ) := by
        intro b hbJ
        let LongB : Finset (Fin d → ℤ) := RC.filter (fun v => 2 ≤ ysq v ∧ ysq v < E b.succ)
        let AllB : Finset (Fin d → ℤ) := RC.filter (fun v => ysq v < E b.succ)
        let Aval : ℝ := E j.succ
        let Sval : ℝ := E b.succ
        have hA_gt1 : 1 < Aval := by
          rw [← hE0]
          exact hE_mono (show (⟨0, Nat.zero_lt_succ M⟩ : Fin (M + 1)) < j.succ by
            change 0 < j.val + 1; omega)
        have hA_le2 : Aval ≤ 2 := by
          rw [← hEJ]
          exact hE_mono.monotone (show j.succ ≤ ⟨J, by omega⟩ by change j.val + 1 ≤ J; omega)
        have hS_gt2 : 2 < Sval := by
          rw [← hEJ]
          exact hE_mono (show (⟨J, by omega⟩ : Fin (M + 1)) < b.succ by
            change J < b.val + 1; omega)
        have hS_leM : Sval ≤ EM :=
          hE_mono.monotone (show b.succ ≤ ⟨M, Nat.lt_succ_self M⟩ by change b.val + 1 ≤ M; omega)
        have hS_lt4 : Sval < 4 := lt_of_le_of_lt hS_leM hEM_lt
        have hvs_AllB : vs ∈ AllB :=
          Finset.mem_filter.mpr ⟨hvs_RC, lt_trans hvs_lt2 hS_gt2⟩
        have hLong_eq : LongB = AllB.erase vs := by
          ext v
          simp only [LongB, AllB, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hvRC, h2, hhi⟩
            exact ⟨fun h => by subst h; linarith, hvRC, hhi⟩
          · rintro ⟨hne, hvRC, hhi⟩
            refine ⟨hvRC, ?_, hhi⟩
            by_contra hlt2
            push Not at hlt2
            exact hne (hShort_subsing v (Finset.mem_filter.mpr ⟨hvRC, hlt2⟩) vs hvs_mem)
        have hle_Bm1 : LongB.card ≤ zubB d Sval - 1 := by
          rw [hLong_eq, Finset.card_erase_of_mem hvs_AllB]
          exact Nat.sub_le_sub_right (hcard_B b hbJ) 1
        unfold zubA
        split_ifs with hAS4 hcp_lt
        · have hemp : LongB = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro v hv
            rcases Finset.mem_filter.mp hv with ⟨hvRC, h2, hhi⟩
            have hvi := hRC_mem v hvRC
            have hne : v ≠ vs := fun h => by subst h; linarith
            have hneneg : v ≠ -vs := fun h => isPosRep_not_neg hvs_info.2.2.2.2 (h ▸ hvi.2.2.2.2)
            have hip := hcoset_ip v vs (hvi.2.2.2.1.trans hvs_info.2.2.2.1.symm) hne hneneg
            have habs := abs_nonneg (∑ i : Fin d, y v i * y vs i)
            linarith
          change LongB.card ≤ 0
          rw [hemp]; simp
        · refine le_min hle_Bm1 ?_
          push Not at hAS4
          have hA_pos : 0 < Aval := by linarith
          have hS_pos : 0 < Sval := by linarith
          have hca_pos : 0 < (Aval + Sval - 4) / (2 * Real.sqrt Aval * Real.sqrt Sval) :=
            div_pos (by linarith) (by positivity)
          have hca_lt1 : (Aval + Sval - 4) / (2 * Real.sqrt Aval * Real.sqrt Sval) < 1 := by
            rw [div_lt_one (by positivity)]
            have hrtA_ge1 : 1 ≤ Real.sqrt Aval := by
              rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hA_gt1.le
            have hrtS_lt2 : Real.sqrt Sval < 2 := by
              rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_lt_sqrt hS_pos.le hS_lt4
            have hdiff_lt2 : Real.sqrt Sval - Real.sqrt Aval < 2 := by linarith
            have hdiff_nn : 0 ≤ Real.sqrt Sval - Real.sqrt Aval := by
              have : Aval ≤ Sval := by linarith
              linarith [Real.sqrt_le_sqrt this]
            have hsq : (Real.sqrt Sval - Real.sqrt Aval) ^ 2 < 4 := by nlinarith
            have hexp : (Real.sqrt Sval - Real.sqrt Aval) ^ 2 =
                Sval + Aval - 2 * Real.sqrt Aval * Real.sqrt Sval := by
              have := Real.sq_sqrt hS_pos.le
              have := Real.sq_sqrt hA_pos.le
              nlinarith
            linarith
          let ca : ℝ := (Aval + Sval - 4) / (2 * Real.sqrt Aval * Real.sqrt Sval)
          have hca_sq : ca ^ 2 = zubCaSq Aval Sval := by
            dsimp only [ca, zubCaSq]
            rw [div_pow]
            congr 1
            have : (2 * Real.sqrt Aval * Real.sqrt Sval) ^ 2 =
                4 * (Real.sqrt Aval) ^ 2 * (Real.sqrt Sval) ^ 2 := by ring
            rw [this, Real.sq_sqrt hA_pos.le, Real.sq_sqrt hS_pos.le]
          have h1mca2 : 0 < 1 - ca ^ 2 := by nlinarith
          have hcS_nn : 0 ≤ zubC Sval := by
            dsimp only [zubC]
            have : 2 / Sval ≤ 1 := (div_le_one hS_pos).mpr (by linarith)
            linarith
          have hcp_nn : 0 ≤ zubCp Aval Sval := by
            dsimp only [zubCp]
            rw [← hca_sq]
            exact div_nonneg (add_nonneg hcS_nn (sq_nonneg _)) h1mca2.le
          let eLong : Fin LongB.card ≃ LongB :=
            (Fintype.equivFinOfCardEq (Fintype.card_coe LongB)).symm
          let u : Fin d → ℝ := fun a => y vs a / Real.sqrt (ysq vs)
          have hu_norm : ∑ a : Fin d, (u a) ^ 2 = 1 := by
            have hpos : 0 < ysq vs := by linarith [hvs_info.2.1]
            dsimp only [u]
            simp only [div_pow, Real.sq_sqrt hpos.le, ← Finset.sum_div]
            exact div_self hpos.ne'
          let ui : Fin LongB.card → Fin d → ℝ := fun i a =>
            y (eLong i).val a / Real.sqrt (ysq (eLong i).val)
          have hui_norm : ∀ i : Fin LongB.card, ∑ a : Fin d, (ui i a) ^ 2 = 1 := by
            intro i
            have hi := hRC_mem (eLong i).val (Finset.mem_filter.mp (eLong i).property).1
            have hpos : 0 < ysq (eLong i).val := by linarith [hi.2.1]
            dsimp only [ui]
            simp only [div_pow, Real.sq_sqrt hpos.le, ← Finset.sum_div]
            exact div_self hpos.ne'
          let η : Fin LongB.card → ℝ := fun i => ∑ a : Fin d, ui i a * u a
          have hη_le : ∀ i : Fin LongB.card, |η i| ≤ ca := by
            intro i
            let vi := (eLong i).val
            have hvi_f := Finset.mem_filter.mp (eLong i).property
            have hvi := hRC_mem vi hvi_f.1
            have hne : vi ≠ vs := fun h => by subst h; linarith [hvi_f.2.1]
            have hneneg : vi ≠ -vs := fun h => isPosRep_not_neg hvs_info.2.2.2.2 (h ▸ hvi.2.2.2.2)
            have hip := hcoset_ip vi vs (hvi.2.2.2.1.trans hvs_info.2.2.2.1.symm) hne hneneg
            have hri_pos : 0 < Real.sqrt (ysq vi) := Real.sqrt_pos.mpr (by linarith [hvi.2.1])
            have hrs_pos : 0 < Real.sqrt (ysq vs) := Real.sqrt_pos.mpr (by linarith [hvs_info.2.1])
            have hsum_eq : η i =
                (∑ a : Fin d, y vi a * y vs a) / (Real.sqrt (ysq vi) * Real.sqrt (ysq vs)) := by
              dsimp only [η, ui, u, vi]
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun a _ => by ring
            rw [hsum_eq, abs_div, abs_of_pos (mul_pos hri_pos hrs_pos)]
            have hstep1 : |∑ a : Fin d, y vi a * y vs a| / (Real.sqrt (ysq vi) * Real.sqrt (ysq vs)) ≤
                ((Real.sqrt (ysq vs)) ^ 2 + (Real.sqrt (ysq vi)) ^ 2 - 4) /
                  (2 * Real.sqrt (ysq vs) * Real.sqrt (ysq vi)) := by
              rw [Real.sq_sqrt (by linarith [hvi.2.1]), Real.sq_sqrt (by linarith [hvs_info.2.1])]
              rw [div_le_div_iff₀ (mul_pos hri_pos hrs_pos) (by positivity)]
              nlinarith [mul_pos hri_pos hrs_pos]
            have hstep2 := cosBound_mono hrs_pos hri_pos
              (Real.sqrt_le_sqrt hj_hi.le) (Real.sqrt_le_sqrt hvi_f.2.2.le)
              (by rw [Real.sq_sqrt hA_pos.le]; linarith)
              (by rw [Real.sq_sqrt hS_pos.le]; exact hS_lt4.le)
            have hF_eq : ((Real.sqrt Aval) ^ 2 + (Real.sqrt Sval) ^ 2 - 4) /
                (2 * Real.sqrt Aval * Real.sqrt Sval) = ca := by
              rw [Real.sq_sqrt hA_pos.le, Real.sq_sqrt hS_pos.le]
            exact (hstep1.trans hstep2).trans_eq hF_eq
          have h1mη_pos : ∀ i : Fin LongB.card, 0 < 1 - (η i) ^ 2 := by
            intro i
            have h := hη_le i
            have hsq : (η i) ^ 2 ≤ ca ^ 2 := by
              rw [← sq_abs (η i)]; nlinarith [abs_nonneg (η i)]
            linarith
          let z : Fin LongB.card → Fin d → ℝ := fun i a =>
            (ui i a - η i * u a) / Real.sqrt (1 - (η i) ^ 2)
          have hz_norm : ∀ i : Fin LongB.card, ∑ a : Fin d, (z i a) ^ 2 = 1 := by
            intro i
            dsimp only [z]
            simp only [div_pow, Real.sq_sqrt (h1mη_pos i).le, ← Finset.sum_div]
            have hnum : (∑ a : Fin d, (ui i a - η i * u a) ^ 2) = 1 - (η i) ^ 2 := by
              have hpt : ∀ a : Fin d,
                  (ui i a - η i * u a) ^ 2 =
                    (ui i a) ^ 2 - (2 * η i) * (ui i a * u a) + (η i) ^ 2 * (u a) ^ 2 :=
                fun a => by ring
              have hexp : (∑ a : Fin d, (ui i a - η i * u a) ^ 2) =
                  (∑ a : Fin d, (ui i a) ^ 2) - (2 * η i) * (∑ a : Fin d, ui i a * u a) +
                    (η i) ^ 2 * (∑ a : Fin d, (u a) ^ 2) := by
                simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
              rw [hexp, hui_norm i, hu_norm]
              change 1 - (2 * η i) * η i + (η i) ^ 2 * 1 = 1 - (η i) ^ 2
              ring
            rw [hnum, div_self (h1mη_pos i).ne']
          have hz_ortho : ∀ i : Fin LongB.card, ∑ a : Fin d, z i a * u a = 0 := by
            intro i
            dsimp only [z]
            have h1 : (∑ a : Fin d, (ui i a - η i * u a) / Real.sqrt (1 - (η i) ^ 2) * u a) =
                (∑ a : Fin d, (ui i a * u a - η i * (u a) ^ 2)) / Real.sqrt (1 - (η i) ^ 2) := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun a _ => by ring
            rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hu_norm]
            have : (∑ a : Fin d, ui i a * u a) = η i := rfl
            rw [this]; simp
          have hz_ip : ∀ i l : Fin LongB.card, i ≠ l →
              |∑ a : Fin d, z i a * z l a| ≤ zubCp Aval Sval := by
            intro i l hil
            let vi := (eLong i).val
            let vl := (eLong l).val
            have hvi_f := Finset.mem_filter.mp (eLong i).property
            have hvl_f := Finset.mem_filter.mp (eLong l).property
            have hvi := hRC_mem vi hvi_f.1
            have hvl := hRC_mem vl hvl_f.1
            have hne : vi ≠ vl := fun h => hil (eLong.injective (Subtype.ext h))
            have hneneg : vi ≠ -vl := fun h => isPosRep_not_neg hvl.2.2.2.2 (h ▸ hvi.2.2.2.2)
            have hip := hcoset_ip vi vl (hvi.2.2.2.1.trans hvl.2.2.2.1.symm) hne hneneg
            have hri_pos : 0 < Real.sqrt (ysq vi) := Real.sqrt_pos.mpr (by linarith [hvi.2.1])
            have hrl_pos : 0 < Real.sqrt (ysq vl) := Real.sqrt_pos.mpr (by linarith [hvl.2.1])
            have hui_ip : |∑ a : Fin d, ui i a * ui l a| ≤ zubC Sval := by
              have hsum_eq : (∑ a : Fin d, ui i a * ui l a) =
                  (∑ a : Fin d, y vi a * y vl a) / (Real.sqrt (ysq vi) * Real.sqrt (ysq vl)) := by
                dsimp only [ui, vi, vl]
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun a _ => by ring
              rw [hsum_eq, abs_div, abs_of_pos (mul_pos hri_pos hrl_pos)]
              have hstep1 : |∑ a : Fin d, y vi a * y vl a| / (Real.sqrt (ysq vi) * Real.sqrt (ysq vl)) ≤
                  ((Real.sqrt (ysq vi)) ^ 2 + (Real.sqrt (ysq vl)) ^ 2 - 4) /
                    (2 * Real.sqrt (ysq vi) * Real.sqrt (ysq vl)) := by
                rw [Real.sq_sqrt (by linarith [hvi.2.1]), Real.sq_sqrt (by linarith [hvl.2.1])]
                rw [div_le_div_iff₀ (mul_pos hri_pos hrl_pos) (by positivity)]
                nlinarith [mul_pos hri_pos hrl_pos]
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
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun a _ => by ring
              rw [h1]
              congr 1
              have hpt : ∀ a : Fin d,
                  (ui i a - η i * u a) * (ui l a - η l * u a) =
                    ui i a * ui l a - η i * (ui l a * u a) - η l * (ui i a * u a) +
                      (η i * η l) * (u a) ^ 2 := fun a => by ring
              have h2 : (∑ a : Fin d, (ui i a - η i * u a) * (ui l a - η l * u a)) =
                  (∑ a : Fin d, ui i a * ui l a) -
                    η i * (∑ a : Fin d, ui l a * u a) -
                    η l * (∑ a : Fin d, ui i a * u a) +
                    (η i * η l) * (∑ a : Fin d, (u a) ^ 2) := by
                simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
              rw [h2, hu_norm]
              change (∑ a : Fin d, ui i a * ui l a) - η i * η l - η l * η i + (η i * η l) * 1 =
                (∑ a : Fin d, ui i a * ui l a) - η i * η l
              ring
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
                have := hη_le i; rw [← sq_abs (η i)]; nlinarith [abs_nonneg (η i)]
              have hle_l : 1 - ca ^ 2 ≤ 1 - (η l) ^ 2 := by
                have := hη_le l; rw [← sq_abs (η l)]; nlinarith [abs_nonneg (η l)]
              calc
                1 - ca ^ 2 = Real.sqrt (1 - ca ^ 2) * Real.sqrt (1 - ca ^ 2) :=
                  (Real.mul_self_sqrt h1mca2.le).symm
                _ ≤ Real.sqrt (1 - (η i) ^ 2) * Real.sqrt (1 - (η l) ^ 2) :=
                  mul_le_mul (Real.sqrt_le_sqrt hle_i) (Real.sqrt_le_sqrt hle_l)
                    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            dsimp only [zubCp]
            rw [← hca_sq]
            calc
              |(∑ a : Fin d, ui i a * ui l a) - η i * η l| /
                  (Real.sqrt (1 - (η i) ^ 2) * Real.sqrt (1 - (η l) ^ 2))
                  ≤ (zubC Sval + ca ^ 2) /
                      (Real.sqrt (1 - (η i) ^ 2) * Real.sqrt (1 - (η l) ^ 2)) :=
                    div_le_div_of_nonneg_right hnum_le hden_pos.le
              _ ≤ (zubC Sval + ca ^ 2) / (1 - ca ^ 2) :=
                    div_le_div_of_nonneg_left (add_nonneg hcS_nn (sq_nonneg _)) h1mca2 hden_ge
          have hortho_b := ortho_welch_card_le hd u z hcp_nn hcp_lt hu_norm hz_norm hz_ortho hz_ip
          exact Nat.le_floor hortho_b
        · exact hle_Bm1
      refine hRC_sum_le.trans ?_
      rw [hsplit_short_long, hshort_eq, sum_by_parts_tail hJM.le]
      refine (add_le_add (le_refl (g j)) (Finset.sum_le_sum fun b _ => ?_)).trans (hκ_short j hj_ltJ)
      split_ifs with hbJ
      · rw [hN_card b hbJ]
        refine mul_le_mul_of_nonneg_left ?_ (hg_diff_nn b hbJ)
        exact_mod_cast hcard_A b hbJ
      · exact le_rfl
  let NonzeroPar : Finset (Fin d → Bool) := Finset.univ.erase (fun _ => false)
  have hFset_par : (∑ v ∈ Fset, hfun v) =
      ∑ p ∈ NonzeroPar, ∑ v ∈ Fset.filter (fun v => parity v = p), hfun v := by
    have hmaps : ∀ v ∈ Fset, parity v ∈ NonzeroPar := by
      intro v hv
      rcases (hmem_Fset v).mp hv with ⟨hv0, hvlt⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro hp0
      have h4 := hysq_even_ge_four v hv0 hp0
      linarith
    exact (Finset.sum_fiberwise_of_maps_to hmaps hfun).symm
  have hcard_par : NonzeroPar.card = 2 ^ d - 1 := by
    simp [NonzeroPar, Finset.card_erase_of_mem, Fintype.card_pi]
  rw [hFset_par]
  calc
    (∑ p ∈ NonzeroPar, ∑ v ∈ Fset.filter (fun v => parity v = p), hfun v)
        ≤ ∑ _p ∈ NonzeroPar, (2 * κ) :=
          Finset.sum_le_sum fun p hp => hcoset_bound p (Finset.mem_erase.mp hp).1
    _ = (NonzeroPar.card : ℝ) * (2 * κ) := by simp
    _ = 2 * ((2 ^ d - 1 : Nat) : ℝ) * κ := by rw [hcard_par]; ring

/-- **Zubrilina (2026) Theorem 1 for upper-triangular bases**:
Given Laguerre-Gaussian coefficients `c`, scale `τ₀ > 0`, squared annulus partition
`1 = E₀ < ⋯ < E_J = 2 < ⋯ < E_M < 4` with `d * (1 - 2 / E_M)² < 1`, nonnegative bin heights `g`
(antitone for `b ≥ J`), and uniform coset budget `κ ≥ max(κ_∅, κ_0, …, κ_{J-1})`, any
upper-triangular basis `R` with positive diagonal has a nonzero lattice vector satisfying
the strengthened Cohn–Elkies bound. -/
theorem zubrilina_upperTriangular {d : Nat} (hd : 2 ≤ d)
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
    {κ : ℝ} (hκ_nn : 0 ≤ κ)
    (hκ_empty : zubKappaEmpty d J E g ≤ κ)
    (hκ_short : ∀ j : Fin M, j.val < J → zubKappaShort d J E g j ≤ κ)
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
            2 * ((2 ^ d - 1 : Nat) : ℝ) * κ) /
           (∑ k : Fin deg, (-1 : ℝ) ^ k.val * c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val 0)) ^ ((2 : ℝ) / (d : ℝ)) *
          (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  classical
  have hd_pos : 0 < d := by omega
  have hd_ge1 : 1 ≤ d := by omega
  let P : ℝ → ℝ := fun u => ∑ k : Fin deg, c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val u
  let Q : ℝ → ℝ := fun u => ∑ k : Fin deg, (-1 : ℝ) ^ k.val * c k * laguerrePoly ((d : ℝ) / 2 - 1) k.val u
  let Peff : ℝ := P 0 + 2 * ((2 ^ d - 1 : Nat) : ℝ) * κ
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
    congr 1
    simp [primalSq]
  have hysq_ge_one : ∀ v : Fin d → ℤ, v ≠ 0 → 1 ≤ ysq v := by
    intro v hv
    rw [hysq_eq, one_le_div hv0_pos]
    exact hv0_all v hv
  have hy_add : ∀ v w : Fin d → ℤ, ∀ i : Fin d, y (v + w) i = y v i + y w i := by
    intro v w i
    dsimp only [y]
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply, Int.cast_add]; ring
  have hy_sub : ∀ v w : Fin d → ℤ, ∀ i : Fin d, y (v - w) i = y v i - y w i := by
    intro v w i
    dsimp only [y]
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply, Int.cast_sub]; ring
  have hy_neg : ∀ v : Fin d → ℤ, ∀ i : Fin d, y (-v) i = -y v i := by
    intro v i
    dsimp only [y]
    rw [← neg_div, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => by simp only [Pi.neg_apply, Int.cast_neg]; ring
  have hysq_neg : ∀ v : Fin d → ℤ, ysq (-v) = ysq v := by
    intro v; dsimp only [ysq]; refine Finset.sum_congr rfl fun i _ => by rw [hy_neg, neg_sq]
  have hy_two_mul : ∀ v : Fin d → ℤ, ∀ i : Fin d, y (fun j => 2 * v j) i = 2 * y v i := by
    intro v i
    dsimp only [y]
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ => by push_cast; ring
  have hysq_even_ge_four : ∀ v : Fin d → ℤ, v ≠ 0 → parity v = (fun _ => false) → 4 ≤ ysq v := by
    intro v hv hp
    have hev := (parity_zero_iff v).mp hp
    let v' : Fin d → ℤ := fun j => v j / 2
    have hv_eq : v = fun j => 2 * v' j := by ext j; dsimp [v']; have := hev j; omega
    have hv'_ne : v' ≠ 0 := by
      intro h0; apply hv; rw [hv_eq]; ext j; simp [h0]
    have hysq4 : ysq v = 4 * ysq v' := by
      conv_lhs => rw [hv_eq]
      dsimp only [ysq]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [hy_two_mul]; ring
    rw [hysq4]
    linarith [hysq_ge_one v' hv'_ne]
  have hcoset_ip : ∀ v w : Fin d → ℤ, parity v = parity w → v ≠ w → v ≠ -w →
      2 * |∑ i : Fin d, y v i * y w i| ≤ ysq v + ysq w - 4 := by
    intro v w hp hne hneneg
    have hev := parity_eq_iff_add_even v w hp
    have hvp_ne : v + w ≠ 0 := by
      intro h0; apply hneneg; ext j
      have := congrFun h0 j; simp only [Pi.add_apply, Pi.zero_apply] at this
      simp only [Pi.neg_apply]; omega
    have hvm_ne : v - w ≠ 0 := sub_ne_zero.mpr hne
    have hvp_par : parity (v + w) = (fun _ => false) :=
      (parity_zero_iff _).mpr fun j => (hev j).1
    have hvm_par : parity (v - w) = (fun _ => false) :=
      (parity_zero_iff _).mpr fun j => (hev j).2
    have h4p : 4 ≤ ysq (v + w) := hysq_even_ge_four (v + w) hvp_ne hvp_par
    have h4m : 4 ≤ ysq (v - w) := hysq_even_ge_four (v - w) hvm_ne hvm_par
    have hexp_p : ysq (v + w) = ysq v + ysq w + 2 * ∑ i : Fin d, y v i * y w i := by
      dsimp only [ysq]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [hy_add]; ring
    have hexp_m : ysq (v - w) = ysq v + ysq w - 2 * ∑ i : Fin d, y v i * y w i := by
      dsimp only [ysq]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [hy_sub]; ring
    rw [hexp_p] at h4p
    rw [hexp_m] at h4m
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
    intro v; unfold primalSq Rs
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.zero_apply, add_zero, mul_assoc, ← Finset.mul_sum, mul_pow]
  have hRs_arg : ∀ v : Fin d → ℤ, 2 * Real.pi * primalSq Rs v 0 = τ0 * ysq v := by
    intro v
    rw [hRs_primal, hs_sq, hysq_eq]
    field_simp [Real.pi_pos.ne', hv0_pos.ne']
  have hRs_exp : ∀ v : Fin d → ℤ, -Real.pi * primalSq Rs v 0 = -(τ0 * ysq v) / 2 := by
    intro v
    have := hRs_arg v
    linarith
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
    rw [this]
    exact summable_sum fun k _ => (hpois k).1.mul_left (c k)
  have hsumQ : Summable (fun w : Fin d → ℤ =>
      Q (2 * Real.pi * dualSq Rs w 0) * Real.exp (-Real.pi * dualSq Rs w 0)) := by
    have : (fun w : Fin d → ℤ => Q (2 * Real.pi * dualSq Rs w 0) * Real.exp (-Real.pi * dualSq Rs w 0)) =
        fun w => ∑ k : Fin deg, ((-1 : ℝ) ^ k.val * c k) *
          (laguerrePoly ((d : ℝ) / 2 - 1) k.val (2 * Real.pi * dualSq Rs w 0) *
            Real.exp (-Real.pi * dualSq Rs w 0)) := by
      ext w; dsimp only [Q]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [this]
    exact summable_sum fun k _ => (hpois k).2.1.mul_left _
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
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hpois k).2.2]; ring
  -- Step 4: Bound each nonzero parity coset's contribution by `2 * κ`
  let EM : ℝ := E ⟨M, Nat.lt_succ_self M⟩
  have hfinEM := hfin_bound (EM * primalSq R v0 0)
  let Fset : Finset (Fin d → ℤ) :=
    (hfinEM.toFinset.erase 0).filter (fun v => ysq v < EM)
  have hmem_Fset : ∀ v : Fin d → ℤ, v ∈ Fset ↔ v ≠ 0 ∧ ysq v < EM := by
    intro v
    simp only [Fset, Finset.mem_filter, Finset.mem_erase, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hne, _⟩, hlt⟩; exact ⟨hne, hlt⟩
    · rintro ⟨hne, hlt⟩
      refine ⟨⟨hne, ?_⟩, hlt⟩
      rw [hysq_eq] at hlt
      exact ((div_lt_iff₀ hv0_pos).mp hlt).le
  -- Bound on a single nonzero parity class `p`
  have hcoset_bound : ∀ p : Fin d → Bool, p ≠ (fun _ => false) →
      (∑ v ∈ Fset.filter (fun v => parity v = p), hfun v) ≤ 2 * κ := by
    intro p hp_ne
    let C : Finset (Fin d → ℤ) := Fset.filter (fun v => parity v = p)
    have h0C : (0 : Fin d → ℤ) ∉ C := by
      intro h; exact ((hmem_Fset 0).mp (Finset.mem_filter.mp h).1).1 rfl
    have hnegC : ∀ v, v ∈ C → -v ∈ C := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvF, hvP⟩
      rcases (hmem_Fset v).mp hvF with ⟨hv0, hvlt⟩
      refine Finset.mem_filter.mpr ⟨(hmem_Fset (-v)).mpr ⟨neg_ne_zero.mpr hv0, ?_⟩, ?_⟩
      · rwa [hysq_neg]
      · rwa [parity_neg]
    let RC : Finset (Fin d → ℤ) := C.filter isPosRep
    rw [sum_neg_inv_eq_two_mul_posRep C h0C hnegC hfun hhfun_even]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    -- Helper: properties of elements in `RC`
    have hRC_mem : ∀ v ∈ RC, v ≠ 0 ∧ 1 ≤ ysq v ∧ ysq v < EM ∧ parity v = p ∧ isPosRep v := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvC, hvpos⟩
      rcases Finset.mem_filter.mp hvC with ⟨hvF, hvP⟩
      rcases (hmem_Fset v).mp hvF with ⟨hv0, hvlt⟩
      exact ⟨hv0, hysq_ge_one v hv0, hvlt, hvP, hvpos⟩
    -- Helper: Welch bound `B(E b.succ)` on `RC.filter (ysq · < E b.succ)` for `J ≤ b.val`
    have hcard_B : ∀ (b : Fin M), J ≤ b.val →
        (RC.filter (fun v => ysq v < E b.succ)).card ≤ zubB d (E b.succ) := by
      intro b hbJ
      let Sub : Finset (Fin d → ℤ) := RC.filter (fun v => ysq v < E b.succ)
      let eSub : Fin Sub.card ≃ Sub := (Fintype.equivFinOfCardEq (Fintype.card_coe Sub)).symm
      let Sval : ℝ := E b.succ
      have hS_gt2 : 2 < Sval := by
        rw [← hEJ]
        exact hE_mono (show (⟨J, by omega⟩ : Fin (M + 1)) < b.succ by
          change J < b.val + 1; omega)
      have hS_leM : Sval ≤ EM :=
        hE_mono.monotone (show b.succ ≤ ⟨M, Nat.lt_succ_self M⟩ by
          change b.val + 1 ≤ M; omega)
      have hS_lt4 : Sval < 4 := lt_of_le_of_lt hS_leM hEM_lt
      have hS_pos : 0 < Sval := by linarith
      have hcS_nn : 0 ≤ zubC Sval := by
        dsimp only [zubC]
        have : 2 / Sval ≤ 1 := (div_le_one hS_pos).mpr (by linarith)
        linarith
      have hcS_leM : zubC Sval ≤ zubC EM := by
        dsimp only [zubC]
        have : 2 / EM ≤ 2 / Sval := div_le_div_of_nonneg_left (by norm_num) hS_pos hS_leM
        linarith
      have hdcS : (d : ℝ) * (zubC Sval) ^ 2 < 1 := by
        have hsq : (zubC Sval) ^ 2 ≤ (zubC EM) ^ 2 := by nlinarith
        nlinarith [show (0 : ℝ) ≤ (d : ℝ) by positivity]
      let u : Fin Sub.card → Fin d → ℝ := fun i a =>
        y (eSub i).val a / Real.sqrt (ysq (eSub i).val)
      have hu_norm : ∀ i : Fin Sub.card, ∑ a : Fin d, (u i a) ^ 2 = 1 := by
        intro i
        have hi := hRC_mem (eSub i).val (Finset.mem_filter.mp (eSub i).property).1
        have hpos : 0 < ysq (eSub i).val := by linarith [hi.2.1]
        dsimp only [u]
        simp only [div_pow, Real.sq_sqrt hpos.le, ← Finset.sum_div]
        exact div_self hpos.ne'
      have hu_ip : ∀ i j : Fin Sub.card, i ≠ j → |∑ a : Fin d, u i a * u j a| ≤ zubC Sval := by
        intro i j hij
        let vi := (eSub i).val
        let vj := (eSub j).val
        have hvi_f := Finset.mem_filter.mp (eSub i).property
        have hvj_f := Finset.mem_filter.mp (eSub j).property
        have hvi := hRC_mem vi hvi_f.1
        have hvj := hRC_mem vj hvj_f.1
        have hne : vi ≠ vj := fun h => hij (eSub.injective (Subtype.ext h))
        have hneneg : vi ≠ -vj := fun h => isPosRep_not_neg hvj.2.2.2.2 (h ▸ hvi.2.2.2.2)
        have hpar : parity vi = parity vj := hvi.2.2.2.1.trans hvj.2.2.2.1.symm
        have hip := hcoset_ip vi vj hpar hne hneneg
        have hri_pos : 0 < Real.sqrt (ysq vi) := Real.sqrt_pos.mpr (by linarith [hvi.2.1])
        have hrj_pos : 0 < Real.sqrt (ysq vj) := Real.sqrt_pos.mpr (by linarith [hvj.2.1])
        have hsum_eq : (∑ a : Fin d, u i a * u j a) =
            (∑ a : Fin d, y vi a * y vj a) / (Real.sqrt (ysq vi) * Real.sqrt (ysq vj)) := by
          dsimp only [u, vi, vj]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun a _ => by ring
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
          rw [hmul]
          dsimp only [zubC]
          field_simp [hS_pos.ne']
          ring
        exact (hstep1.trans hstep2).trans_eq hF_eq
      have hwelch := welch_card_le hd_ge1 u hcS_nn hdcS hu_norm hu_ip
      exact Nat.le_floor hwelch
    -- Helper: Partition `RC` into disjoint bins `RC_b`
    let RCb : Fin M → Finset (Fin d → ℤ) := fun b =>
      RC.filter (fun v => E b.castSucc ≤ ysq v ∧ ysq v < E b.succ)
    have hRC_sum_le : (∑ v ∈ RC, hfun v) ≤ ∑ b : Fin M, g b * ((RCb b).card : ℝ) := by
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin M))) RCb := by
        intro b₁ _ b₂ _ hne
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
      have hcover : RC = Finset.univ.biUnion RCb := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, RCb, Finset.mem_filter]
        constructor
        · intro hv
          have hm := hRC_mem v hv
          obtain ⟨b, hlo, hhi⟩ := exists_bin_of_Ico E hE_mono (by rw [hE0]; exact hm.2.1) hm.2.2.1
          exact ⟨b, hv, hlo, hhi⟩
        · rintro ⟨_, hv, _⟩; exact hv
      conv_lhs => rw [hcover]
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_le_sum fun b _ => ?_
      calc
        (∑ v ∈ RCb b, hfun v) ≤ ∑ _v ∈ RCb b, g b := by
          refine Finset.sum_le_sum fun v hv => ?_
          rcases (Finset.mem_filter.mp hv).2 with ⟨hlo, hhi⟩
          rw [hhfun_eq]
          exact hP_bin b (τ0 * ysq v) (mul_le_mul_of_nonneg_left hlo hτ0.le)
            (mul_le_mul_of_nonneg_left hhi.le hτ0.le)
        _ = g b * ((RCb b).card : ℝ) := by simp [mul_comm]
    -- Split sum into short (`b < J`) and long (`b ≥ J`)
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
    -- Identify cumulative tail counts `N_b = ∑_{J ≤ l ≤ b} |RCb l|` with `|RC.filter (2 ≤ ysq < E b.succ)|`
    have hN_card : ∀ b : Fin M, J ≤ b.val →
        (∑ l : Fin M, if J ≤ l.val ∧ l.val ≤ b.val then ((RCb l).card : ℝ) else 0) =
          ((RC.filter (fun v => 2 ≤ ysq v ∧ ysq v < E b.succ)).card : ℝ) := by
      intro b hbJ
      let idxSet : Finset (Fin M) := Finset.univ.filter (fun l : Fin M => J ≤ l.val ∧ l.val ≤ b.val)
      have hdisj : Set.PairwiseDisjoint (↑idxSet) RCb := by
        intro b₁ _ b₂ _ hne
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
      have hset_eq : RC.filter (fun v => 2 ≤ ysq v ∧ ysq v < E b.succ) = idxSet.biUnion RCb := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_biUnion, idxSet, Finset.mem_univ, true_and, RCb]
        constructor
        · rintro ⟨hv, h2, hhi⟩
          have hm := hRC_mem v hv
          obtain ⟨l, hlo_l, hhi_l⟩ := exists_bin_of_Ico E hE_mono (by rw [hE0]; exact hm.2.1) hm.2.2.1
          have hlJ : J ≤ l.val := by
            by_contra hlt
            have : E l.succ ≤ E ⟨J, by omega⟩ :=
              hE_mono.monotone (show l.succ ≤ ⟨J, by omega⟩ by change l.val + 1 ≤ J; omega)
            rw [hEJ] at this
            linarith
          have hlb : l.val ≤ b.val := by
            by_contra hgt
            have : E b.succ ≤ E l.castSucc :=
              hE_mono.monotone (show b.succ ≤ l.castSucc by change b.val + 1 ≤ l.val; omega)
            linarith
          exact ⟨l, ⟨hlJ, hlb⟩, hv, hlo_l, hhi_l⟩
        · rintro ⟨l, ⟨hlJ, hlb⟩, hv, hlo_l, hhi_l⟩
          refine ⟨hv, ?_, ?_⟩
          · have : E ⟨J, by omega⟩ ≤ E l.castSucc :=
              hE_mono.monotone (show (⟨J, by omega⟩ : Fin (M + 1)) ≤ l.castSucc by
                change J ≤ l.val; omega)
            rw [hEJ] at this
            linarith
          · have : E l.succ ≤ E b.succ :=
              hE_mono.monotone (show l.succ ≤ b.succ by change l.val + 1 ≤ b.val + 1; omega)
            linarith
      rw [hset_eq, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.sum_filter]
    -- Helper: nonnegativity of `g b - gExt g (b.val + 1)` for `J ≤ b.val`
    have hg_diff_nn : ∀ b : Fin M, J ≤ b.val → 0 ≤ g b - gExt g (b.val + 1) := by
      intro b hbJ
      dsimp only [gExt]
      split_ifs with hlt
      · have := hg_anti b ⟨b.val + 1, hlt⟩ hbJ (show b ≤ ⟨b.val + 1, hlt⟩ by simp [Fin.le_def])
        linarith
      · linarith [hg_nn b]
    -- Short vectors in `RC` (`ysq v < 2`)
    let ShortSet : Finset (Fin d → ℤ) := RC.filter (fun v => ysq v < 2)
    have hShort_subsing : ∀ v₁ ∈ ShortSet, ∀ v₂ ∈ ShortSet, v₁ = v₂ := by
      intro v₁ hv₁ v₂ hv₂
      by_contra hne
      rcases Finset.mem_filter.mp hv₁ with ⟨h1RC, h1lt⟩
      rcases Finset.mem_filter.mp hv₂ with ⟨h2RC, h2lt⟩
      have hm1 := hRC_mem v₁ h1RC
      have hm2 := hRC_mem v₂ h2RC
      have hneneg : v₁ ≠ -v₂ := fun h => isPosRep_not_neg hm2.2.2.2.2 (h ▸ hm1.2.2.2.2)
      have hip := hcoset_ip v₁ v₂ (hm1.2.2.2.1.trans hm2.2.2.2.1.symm) hne hneneg
      have habs := abs_nonneg (∑ i : Fin d, y v₁ i * y v₂ i)
      linarith
    -- Case split: `ShortSet = ∅` vs `ShortSet` nonempty
    by_cases hShort_empty : ShortSet = ∅
    · -- No short pair: bound by `κ_∅ ≤ κ`
      have hshort_zero : (∑ b : Fin M, if b.val < J then g b * ((RCb b).card : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        split_ifs with hb
        · have hemp : RCb b = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro v hv
            rcases Finset.mem_filter.mp hv with ⟨hvRC, _, hhi⟩
            have hle2 : E b.succ ≤ 2 := by
              rw [← hEJ]
              exact hE_mono.monotone (show b.succ ≤ ⟨J, by omega⟩ by simp [Fin.le_def]; omega)
            have hmemS : v ∈ ShortSet := Finset.mem_filter.mpr ⟨hvRC, lt_of_lt_of_le hhi hle2⟩
            rw [hShort_empty] at hmemS
            exact Finset.notMem_empty v hmemS
          simp [hemp]
        · rfl
      refine hRC_sum_le.trans ?_
      rw [hsplit_short_long, hshort_zero, zero_add, sum_by_parts_tail hJM.le]
      refine (Finset.sum_le_sum fun b _ => ?_).trans hκ_empty
      split_ifs with hbJ
      · rw [hN_card b hbJ]
        refine mul_le_mul_of_nonneg_left ?_ (hg_diff_nn b hbJ)
        have hsub : RC.filter (fun v => 2 ≤ ysq v ∧ ysq v < E b.succ) ⊆
            RC.filter (fun v => ysq v < E b.succ) := fun v hv =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2.2⟩
        exact_mod_cast (Finset.card_le_card hsub).trans (hcard_B b hbJ)
      · exact le_rfl
    · -- Unique short pair `v_short ∈ ShortSet` in some bin `j < J`: bound by `κ_j ≤ κ`
      obtain ⟨vs, hvs_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hShort_empty
      rcases Finset.mem_filter.mp hvs_mem with ⟨hvs_RC, hvs_lt2⟩
      have hvs_info := hRC_mem vs hvs_RC
      obtain ⟨j, hj_lo, hj_hi⟩ :=
        exists_bin_of_Ico E hE_mono (by rw [hE0]; exact hvs_info.2.1) hvs_info.2.2.1
      have hj_ltJ : j.val < J := by
        by_contra hge
        have : E ⟨J, by omega⟩ ≤ E j.castSucc :=
          hE_mono.monotone (show (⟨J, by omega⟩ : Fin (M + 1)) ≤ j.castSucc by
            simp [Fin.le_def]; omega)
        rw [hEJ] at this
        linarith
      have hshort_eq : (∑ b : Fin M, if b.val < J then g b * ((RCb b).card : ℝ) else 0) = g j := by
        have hterm : ∀ b : Fin M,
            (if b.val < J then g b * ((RCb b).card : ℝ) else 0) =
              if b = j then g j else 0 := by
          intro b
          by_cases hbj : b = j
          · subst hbj
            simp only [hj_ltJ, ↓reduceIte]
            have hsing : RCb b = {vs} := by
              ext v
              simp only [RCb, Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨hvRC, _, hhi⟩
                have hle2 : E b.succ ≤ 2 := by
                  rw [← hEJ]
                  exact hE_mono.monotone (show b.succ ≤ ⟨J, by omega⟩ by simp [Fin.le_def]; omega)
                exact hShort_subsing v (Finset.mem_filter.mpr ⟨hvRC, lt_of_lt_of_le hhi hle2⟩)
                  vs hvs_mem
              · rintro rfl; exact ⟨hvs_RC, hj_lo, hj_hi⟩
            simp [hsing]
          · simp only [hbj, ↓reduceIte]
            split_ifs with hbJ
            · have hemp : RCb b = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro v hv
                rcases Finset.mem_filter.mp hv with ⟨hvRC, hlo, hhi⟩
                have hle2 : E b.succ ≤ 2 := by
                  rw [← hEJ]
                  exact hE_mono.monotone (show b.succ ≤ ⟨J, by omega⟩ by simp [Fin.le_def]; omega)
                have hveq := hShort_subsing v (Finset.mem_filter.mpr ⟨hvRC, lt_of_lt_of_le hhi hle2⟩)
                  vs hvs_mem
                subst hveq
                rcases lt_or_gt_of_ne hbj with hlt | hgt
                · have : E b.succ ≤ E j.castSucc :=
                    hE_mono.monotone (show b.succ ≤ j.castSucc by simp [Fin.le_def]; exact hlt)
                  linarith
                · have : E j.succ ≤ E b.castSucc :=
                    hE_mono.monotone (show j.succ ≤ b.castSucc by simp [Fin.le_def]; exact hgt)
                  linarith
              simp [hemp]
            · rfl
        rw [Finset.sum_congr rfl fun b _ => hterm b]
        simp
      -- Conditional count bound `A(E j.succ, E b.succ)` for `J ≤ b.val`
      have hcard_A : ∀ b : Fin M, J ≤ b.val →
          (RC.filter (fun v => 2 ≤ ysq v ∧ ysq v < E b.succ)).card ≤
            zubA d (E j.succ) (E b.succ) := by
        intro b hbJ
        let LongB : Finset (Fin d → ℤ) := RC.filter (fun v => 2 ≤ ysq v ∧ ysq v < E b.succ)
        let AllB : Finset (Fin d → ℤ) := RC.filter (fun v => ysq v < E b.succ)
        let Aval : ℝ := E j.succ
        let Sval : ℝ := E b.succ
        have hA_gt1 : 1 < Aval := by
          rw [← hE0]
          exact hE_mono (show (⟨0, Nat.zero_lt_succ M⟩ : Fin (M + 1)) < j.succ by
            change 0 < j.val + 1; omega)
        have hA_le2 : Aval ≤ 2 := by
          rw [← hEJ]
          exact hE_mono.monotone (show j.succ ≤ ⟨J, by omega⟩ by change j.val + 1 ≤ J; omega)
        have hS_gt2 : 2 < Sval := by
          rw [← hEJ]
          exact hE_mono (show (⟨J, by omega⟩ : Fin (M + 1)) < b.succ by
            change J < b.val + 1; omega)
        have hS_leM : Sval ≤ EM :=
          hE_mono.monotone (show b.succ ≤ ⟨M, Nat.lt_succ_self M⟩ by change b.val + 1 ≤ M; omega)
        have hS_lt4 : Sval < 4 := lt_of_le_of_lt hS_leM hEM_lt
        have hvs_AllB : vs ∈ AllB :=
          Finset.mem_filter.mpr ⟨hvs_RC, lt_trans hvs_lt2 hS_gt2⟩
        have hLong_eq : LongB = AllB.erase vs := by
          ext v
          simp only [LongB, AllB, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hvRC, h2, hhi⟩
            exact ⟨fun h => by subst h; linarith, hvRC, hhi⟩
          · rintro ⟨hne, hvRC, hhi⟩
            refine ⟨hvRC, ?_, hhi⟩
            by_contra hlt2
            push Not at hlt2
            exact hne (hShort_subsing v (Finset.mem_filter.mpr ⟨hvRC, hlt2⟩) vs hvs_mem)
        have hle_Bm1 : LongB.card ≤ zubB d Sval - 1 := by
          rw [hLong_eq, Finset.card_erase_of_mem hvs_AllB]
          exact Nat.sub_le_sub_right (hcard_B b hbJ) 1
        unfold zubA
        split_ifs with hAS4 hcp_lt
        · -- `Aval + Sval ≤ 4` excludes any second vector
          have hemp : LongB = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro v hv
            rcases Finset.mem_filter.mp hv with ⟨hvRC, h2, hhi⟩
            have hvi := hRC_mem v hvRC
            have hne : v ≠ vs := fun h => by subst h; linarith
            have hneneg : v ≠ -vs := fun h => isPosRep_not_neg hvs_info.2.2.2.2 (h ▸ hvi.2.2.2.2)
            have hip := hcoset_ip v vs (hvi.2.2.2.1.trans hvs_info.2.2.2.1.symm) hne hneneg
            have habs := abs_nonneg (∑ i : Fin d, y v i * y vs i)
            linarith
          change LongB.card ≤ 0
          rw [hemp]
          simp
        · -- Orthogonal-complement Welch bound in `u^⊥`
          refine le_min hle_Bm1 ?_
          push Not at hAS4
          have hA_pos : 0 < Aval := by linarith
          have hS_pos : 0 < Sval := by linarith
          have hca_pos : 0 < (Aval + Sval - 4) / (2 * Real.sqrt Aval * Real.sqrt Sval) :=
            div_pos (by linarith) (by positivity)
          have hca_lt1 : (Aval + Sval - 4) / (2 * Real.sqrt Aval * Real.sqrt Sval) < 1 := by
            rw [div_lt_one (by positivity)]
            have hrtA_ge1 : 1 ≤ Real.sqrt Aval := by
              rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hA_gt1.le
            have hrtS_lt2 : Real.sqrt Sval < 2 := by
              rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_lt_sqrt hS_pos.le hS_lt4
            have hdiff_lt2 : Real.sqrt Sval - Real.sqrt Aval < 2 := by linarith
            have hdiff_nn : 0 ≤ Real.sqrt Sval - Real.sqrt Aval := by
              have : Aval ≤ Sval := by linarith
              linarith [Real.sqrt_le_sqrt this]
            have hsq : (Real.sqrt Sval - Real.sqrt Aval) ^ 2 < 4 := by nlinarith
            have hexp : (Real.sqrt Sval - Real.sqrt Aval) ^ 2 =
                Sval + Aval - 2 * Real.sqrt Aval * Real.sqrt Sval := by
              have := Real.sq_sqrt hS_pos.le
              have := Real.sq_sqrt hA_pos.le
              nlinarith
            linarith
          let ca : ℝ := (Aval + Sval - 4) / (2 * Real.sqrt Aval * Real.sqrt Sval)
          have hca_sq : ca ^ 2 = zubCaSq Aval Sval := by
            dsimp only [ca, zubCaSq]
            rw [div_pow]
            congr 1
            have : (2 * Real.sqrt Aval * Real.sqrt Sval) ^ 2 =
                4 * (Real.sqrt Aval) ^ 2 * (Real.sqrt Sval) ^ 2 := by ring
            rw [this, Real.sq_sqrt hA_pos.le, Real.sq_sqrt hS_pos.le]
          have h1mca2 : 0 < 1 - ca ^ 2 := by nlinarith
          have hcS_nn : 0 ≤ zubC Sval := by
            dsimp only [zubC]
            have : 2 / Sval ≤ 1 := (div_le_one hS_pos).mpr (by linarith)
            linarith
          have hcp_nn : 0 ≤ zubCp Aval Sval := by
            dsimp only [zubCp]
            rw [← hca_sq]
            exact div_nonneg (add_nonneg hcS_nn (sq_nonneg _)) h1mca2.le
          let eLong : Fin LongB.card ≃ LongB :=
            (Fintype.equivFinOfCardEq (Fintype.card_coe LongB)).symm
          let u : Fin d → ℝ := fun a => y vs a / Real.sqrt (ysq vs)
          have hu_norm : ∑ a : Fin d, (u a) ^ 2 = 1 := by
            have hpos : 0 < ysq vs := by linarith [hvs_info.2.1]
            dsimp only [u]
            simp only [div_pow, Real.sq_sqrt hpos.le, ← Finset.sum_div]
            exact div_self hpos.ne'
          let ui : Fin LongB.card → Fin d → ℝ := fun i a =>
            y (eLong i).val a / Real.sqrt (ysq (eLong i).val)
          have hui_norm : ∀ i : Fin LongB.card, ∑ a : Fin d, (ui i a) ^ 2 = 1 := by
            intro i
            have hi := hRC_mem (eLong i).val (Finset.mem_filter.mp (eLong i).property).1
            have hpos : 0 < ysq (eLong i).val := by linarith [hi.2.1]
            dsimp only [ui]
            simp only [div_pow, Real.sq_sqrt hpos.le, ← Finset.sum_div]
            exact div_self hpos.ne'
          let η : Fin LongB.card → ℝ := fun i => ∑ a : Fin d, ui i a * u a
          have hη_le : ∀ i : Fin LongB.card, |η i| ≤ ca := by
            intro i
            let vi := (eLong i).val
            have hvi_f := Finset.mem_filter.mp (eLong i).property
            have hvi := hRC_mem vi hvi_f.1
            have hne : vi ≠ vs := fun h => by subst h; linarith [hvi_f.2.1]
            have hneneg : vi ≠ -vs := fun h => isPosRep_not_neg hvs_info.2.2.2.2 (h ▸ hvi.2.2.2.2)
            have hip := hcoset_ip vi vs (hvi.2.2.2.1.trans hvs_info.2.2.2.1.symm) hne hneneg
            have hri_pos : 0 < Real.sqrt (ysq vi) := Real.sqrt_pos.mpr (by linarith [hvi.2.1])
            have hrs_pos : 0 < Real.sqrt (ysq vs) := Real.sqrt_pos.mpr (by linarith [hvs_info.2.1])
            have hsum_eq : η i =
                (∑ a : Fin d, y vi a * y vs a) / (Real.sqrt (ysq vi) * Real.sqrt (ysq vs)) := by
              dsimp only [η, ui, u, vi]
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun a _ => by ring
            rw [hsum_eq, abs_div, abs_of_pos (mul_pos hri_pos hrs_pos)]
            have hstep1 : |∑ a : Fin d, y vi a * y vs a| / (Real.sqrt (ysq vi) * Real.sqrt (ysq vs)) ≤
                ((Real.sqrt (ysq vs)) ^ 2 + (Real.sqrt (ysq vi)) ^ 2 - 4) /
                  (2 * Real.sqrt (ysq vs) * Real.sqrt (ysq vi)) := by
              rw [Real.sq_sqrt (by linarith [hvi.2.1]), Real.sq_sqrt (by linarith [hvs_info.2.1])]
              rw [div_le_div_iff₀ (mul_pos hri_pos hrs_pos) (by positivity)]
              nlinarith [mul_pos hri_pos hrs_pos]
            have hstep2 := cosBound_mono hrs_pos hri_pos
              (Real.sqrt_le_sqrt hj_hi.le) (Real.sqrt_le_sqrt hvi_f.2.2.le)
              (by rw [Real.sq_sqrt hA_pos.le]; linarith)
              (by rw [Real.sq_sqrt hS_pos.le]; exact hS_lt4.le)
            have hF_eq : ((Real.sqrt Aval) ^ 2 + (Real.sqrt Sval) ^ 2 - 4) /
                (2 * Real.sqrt Aval * Real.sqrt Sval) = ca := by
              rw [Real.sq_sqrt hA_pos.le, Real.sq_sqrt hS_pos.le]
            exact (hstep1.trans hstep2).trans_eq hF_eq
          have h1mη_pos : ∀ i : Fin LongB.card, 0 < 1 - (η i) ^ 2 := by
            intro i
            have h := hη_le i
            have hsq : (η i) ^ 2 ≤ ca ^ 2 := by
              rw [← sq_abs (η i)]; nlinarith [abs_nonneg (η i)]
            linarith
          let z : Fin LongB.card → Fin d → ℝ := fun i a =>
            (ui i a - η i * u a) / Real.sqrt (1 - (η i) ^ 2)
          have hz_norm : ∀ i : Fin LongB.card, ∑ a : Fin d, (z i a) ^ 2 = 1 := by
            intro i
            dsimp only [z]
            simp only [div_pow, Real.sq_sqrt (h1mη_pos i).le, ← Finset.sum_div]
            have hnum : (∑ a : Fin d, (ui i a - η i * u a) ^ 2) = 1 - (η i) ^ 2 := by
              have hpt : ∀ a : Fin d,
                  (ui i a - η i * u a) ^ 2 =
                    (ui i a) ^ 2 - (2 * η i) * (ui i a * u a) + (η i) ^ 2 * (u a) ^ 2 :=
                fun a => by ring
              have hexp : (∑ a : Fin d, (ui i a - η i * u a) ^ 2) =
                  (∑ a : Fin d, (ui i a) ^ 2) - (2 * η i) * (∑ a : Fin d, ui i a * u a) +
                    (η i) ^ 2 * (∑ a : Fin d, (u a) ^ 2) := by
                simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
              rw [hexp, hui_norm i, hu_norm]
              change 1 - (2 * η i) * η i + (η i) ^ 2 * 1 = 1 - (η i) ^ 2
              ring
            rw [hnum, div_self (h1mη_pos i).ne']
          have hz_ortho : ∀ i : Fin LongB.card, ∑ a : Fin d, z i a * u a = 0 := by
            intro i
            dsimp only [z]
            have h1 : (∑ a : Fin d, (ui i a - η i * u a) / Real.sqrt (1 - (η i) ^ 2) * u a) =
                (∑ a : Fin d, (ui i a * u a - η i * (u a) ^ 2)) / Real.sqrt (1 - (η i) ^ 2) := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun a _ => by ring
            rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hu_norm]
            have : (∑ a : Fin d, ui i a * u a) = η i := rfl
            rw [this]; simp
          have hz_ip : ∀ i l : Fin LongB.card, i ≠ l →
              |∑ a : Fin d, z i a * z l a| ≤ zubCp Aval Sval := by
            intro i l hil
            let vi := (eLong i).val
            let vl := (eLong l).val
            have hvi_f := Finset.mem_filter.mp (eLong i).property
            have hvl_f := Finset.mem_filter.mp (eLong l).property
            have hvi := hRC_mem vi hvi_f.1
            have hvl := hRC_mem vl hvl_f.1
            have hne : vi ≠ vl := fun h => hil (eLong.injective (Subtype.ext h))
            have hneneg : vi ≠ -vl := fun h => isPosRep_not_neg hvl.2.2.2.2 (h ▸ hvi.2.2.2.2)
            have hip := hcoset_ip vi vl (hvi.2.2.2.1.trans hvl.2.2.2.1.symm) hne hneneg
            have hri_pos : 0 < Real.sqrt (ysq vi) := Real.sqrt_pos.mpr (by linarith [hvi.2.1])
            have hrl_pos : 0 < Real.sqrt (ysq vl) := Real.sqrt_pos.mpr (by linarith [hvl.2.1])
            have hui_ip : |∑ a : Fin d, ui i a * ui l a| ≤ zubC Sval := by
              have hsum_eq : (∑ a : Fin d, ui i a * ui l a) =
                  (∑ a : Fin d, y vi a * y vl a) / (Real.sqrt (ysq vi) * Real.sqrt (ysq vl)) := by
                dsimp only [ui, vi, vl]
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun a _ => by ring
              rw [hsum_eq, abs_div, abs_of_pos (mul_pos hri_pos hrl_pos)]
              have hstep1 : |∑ a : Fin d, y vi a * y vl a| / (Real.sqrt (ysq vi) * Real.sqrt (ysq vl)) ≤
                  ((Real.sqrt (ysq vi)) ^ 2 + (Real.sqrt (ysq vl)) ^ 2 - 4) /
                    (2 * Real.sqrt (ysq vi) * Real.sqrt (ysq vl)) := by
                rw [Real.sq_sqrt (by linarith [hvi.2.1]), Real.sq_sqrt (by linarith [hvl.2.1])]
                rw [div_le_div_iff₀ (mul_pos hri_pos hrl_pos) (by positivity)]
                nlinarith [mul_pos hri_pos hrl_pos]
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
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun a _ => by ring
              rw [h1]
              congr 1
              have hpt : ∀ a : Fin d,
                  (ui i a - η i * u a) * (ui l a - η l * u a) =
                    ui i a * ui l a - η i * (ui l a * u a) - η l * (ui i a * u a) +
                      (η i * η l) * (u a) ^ 2 := fun a => by ring
              have h2 : (∑ a : Fin d, (ui i a - η i * u a) * (ui l a - η l * u a)) =
                  (∑ a : Fin d, ui i a * ui l a) -
                    η i * (∑ a : Fin d, ui l a * u a) -
                    η l * (∑ a : Fin d, ui i a * u a) +
                    (η i * η l) * (∑ a : Fin d, (u a) ^ 2) := by
                simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
              rw [h2, hu_norm]
              change (∑ a : Fin d, ui i a * ui l a) - η i * η l - η l * η i + (η i * η l) * 1 =
                (∑ a : Fin d, ui i a * ui l a) - η i * η l
              ring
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
                have := hη_le i; rw [← sq_abs (η i)]; nlinarith [abs_nonneg (η i)]
              have hle_l : 1 - ca ^ 2 ≤ 1 - (η l) ^ 2 := by
                have := hη_le l; rw [← sq_abs (η l)]; nlinarith [abs_nonneg (η l)]
              calc
                1 - ca ^ 2 = Real.sqrt (1 - ca ^ 2) * Real.sqrt (1 - ca ^ 2) :=
                  (Real.mul_self_sqrt h1mca2.le).symm
                _ ≤ Real.sqrt (1 - (η i) ^ 2) * Real.sqrt (1 - (η l) ^ 2) :=
                  mul_le_mul (Real.sqrt_le_sqrt hle_i) (Real.sqrt_le_sqrt hle_l)
                    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            dsimp only [zubCp]
            rw [← hca_sq]
            calc
              |(∑ a : Fin d, ui i a * ui l a) - η i * η l| /
                  (Real.sqrt (1 - (η i) ^ 2) * Real.sqrt (1 - (η l) ^ 2))
                  ≤ (zubC Sval + ca ^ 2) /
                      (Real.sqrt (1 - (η i) ^ 2) * Real.sqrt (1 - (η l) ^ 2)) :=
                    div_le_div_of_nonneg_right hnum_le hden_pos.le
              _ ≤ (zubC Sval + ca ^ 2) / (1 - ca ^ 2) :=
                    div_le_div_of_nonneg_left (add_nonneg hcS_nn (sq_nonneg _)) h1mca2 hden_ge
          have hortho_b := ortho_welch_card_le hd u z hcp_nn hcp_lt hu_norm hz_norm hz_ortho hz_ip
          exact Nat.le_floor hortho_b
        · exact hle_Bm1
      refine hRC_sum_le.trans ?_
      rw [hsplit_short_long, hshort_eq, sum_by_parts_tail hJM.le]
      refine (add_le_add (le_refl (g j)) (Finset.sum_le_sum fun b _ => ?_)).trans (hκ_short j hj_ltJ)
      split_ifs with hbJ
      · rw [hN_card b hbJ]
        refine mul_le_mul_of_nonneg_left ?_ (hg_diff_nn b hbJ)
        exact_mod_cast hcard_A b hbJ
      · exact le_rfl
  -- Step 5: Upper-bound the full primal Poisson sum by `Peff = P 0 + 2 * (2^d - 1) * κ`
  have hLHS_le : (∑' v : Fin d → ℤ, hfun v) ≤ Peff := by
    let hmaj : (Fin d → ℤ) → ℝ := fun v =>
      if v = 0 then P 0 else if v ∈ Fset then hfun v else 0
    have h0_eq : hfun 0 = P 0 := by
      dsimp only [hfun]; simp [primalSq]
    have hle_ind : ∀ v : Fin d → ℤ, hfun v ≤ hmaj v := by
      intro v
      dsimp only [hmaj]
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
      have h0notF : (0 : Fin d → ℤ) ∉ Fset := fun h => ((hmem_Fset 0).mp h).1 rfl
      rw [Finset.sum_insert h0notF]
      congr 1
      · simp [hmaj]
      · refine Finset.sum_congr rfl fun v hv => ?_
        have hne : v ≠ 0 := ((hmem_Fset v).mp hv).1
        simp [hmaj, hne, hv]
    -- Partition `Fset` across nonzero parity classes
    let NonzeroPar : Finset (Fin d → Bool) := Finset.univ.erase (fun _ => false)
    have hFset_par : (∑ v ∈ Fset, hfun v) =
        ∑ p ∈ NonzeroPar, ∑ v ∈ Fset.filter (fun v => parity v = p), hfun v := by
      have hmaps : ∀ v ∈ Fset, parity v ∈ NonzeroPar := by
        intro v hv
        rcases (hmem_Fset v).mp hv with ⟨hv0, hvlt⟩
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro hp0
        have h4 := hysq_even_ge_four v hv0 hp0
        linarith
      exact (Finset.sum_fiberwise_of_maps_to hmaps hfun).symm
    have hcard_par : NonzeroPar.card = 2 ^ d - 1 := by
      simp [NonzeroPar, Finset.card_erase_of_mem, Fintype.card_pi]
    have hFset_le : (∑ v ∈ Fset, hfun v) ≤ 2 * ((2 ^ d - 1 : Nat) : ℝ) * κ := by
      rw [hFset_par]
      calc
        (∑ p ∈ NonzeroPar, ∑ v ∈ Fset.filter (fun v => parity v = p), hfun v)
            ≤ ∑ _p ∈ NonzeroPar, (2 * κ) :=
              Finset.sum_le_sum fun p hp => hcoset_bound p (Finset.mem_erase.mp hp).1
        _ = (NonzeroPar.card : ℝ) * (2 * κ) := by simp
        _ = 2 * ((2 ^ d - 1 : Nat) : ℝ) * κ := by rw [hcard_par]; ring
    calc
      (∑' v : Fin d → ℤ, hfun v) ≤ ∑' v : Fin d → ℤ, hmaj v :=
        hsumP.tsum_le_tsum hle_ind hsum_maj
      _ = P 0 + ∑ v ∈ Fset, hfun v := htsum_maj
      _ ≤ Peff := by dsimp only [Peff]; linarith
  -- Step 6: Lower-bound dual Poisson sum by `(1 / det Rs) * Q 0` and conclude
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

#print axioms zubrilina_upperTriangular

end HermiteSVP.Bkz.Zubrilina
