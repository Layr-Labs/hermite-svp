/-
Copyright (c) 2026 Anthropic, PBC. Adapted for `HermiteSVP` (`theorem/Challenge.lean`, Lean v4.36.0).
SPDX-License-Identifier: Apache-2.0

Block-unimodular invariance bridge: proves that any unimodular column transform `U`
fixing columns `< a` and `≥ a + k` while keeping columns `[a, a + k)` inside the span of `[0, a + k)`
(including arbitrary size-reduction against `[0, a)` plus any `GL_k(ℤ)` block update on `[a, a + k)`)
preserves all leading Gram volumes `vol (C * U) j = vol C j` for `j ≤ a` and `a + k ≤ j`.

Immediate corollaries:
1. `IsBlockUnimodular.blockStep`: discharges `DualBKZ.BlockStep.same` and `DualBKZ.BlockStep.outside`.
2. `vol_colUpdate_eq` / `pot_colUpdate_eq`: size-reduction `C_i ← C_i - q * C_j` (`j < i`) preserves every `vol` and `pot`.
3. `vol_colSwap_adj_ne`: adjacent LLL swap `C_{k-1} ↔ C_k` preserves `vol` at all `t ≠ k` (for `LLLCore.pot_swap_le`).
-/
import Submission.Step0Base.AnthropicLattice.DualBKZ
import Submission.Step0Base.AnthropicLattice.LLLCore

namespace HermiteSVP.AnthropicLattice

open Matrix Finset Real HermiteSVP.AnthropicLattice.DualBKZ

/-- A unimodular column transform `U ∈ GL_n(ℤ)` acting on columns `[a, a + k)` (optionally
size-reducing them against columns `< a`) and acting as the identity outside `[a, a + k)`. -/
structure IsBlockUnimodular {n : ℕ} (a k : ℕ) (U : Matrix (Fin n) (Fin n) ℤ) : Prop where
  unimodular : IsUnit U.det
  fixLeft : ∀ r c : Fin n, c.val < a → U r c = if r = c then 1 else 0
  upperBlock : ∀ r c : Fin n, c.val < a + k → a + k ≤ r.val → U r c = 0
  fixRight : ∀ r c : Fin n, a + k ≤ c.val → U r c = if r = c then 1 else 0

theorem IsBlockUnimodular.vol_eq_of_le {n a k j : ℕ} {U : Matrix (Fin n) (Fin n) ℤ}
    (hU : IsBlockUnimodular a k U) (C : Basis n) (hja : j ≤ a) :
    vol (C * U) j = vol C j := by
  unfold vol intVol
  by_cases hj : j ≤ n
  · simp only [hj, ↓reduceDIte]
    congr 1
    have hlead : lead (colGram (C * U)) hj = lead (colGram C) hj := by
      have hcol : ∀ (x : Fin n) (c : Fin j),
          (C * U) x (Fin.castLE hj c) = C x (Fin.castLE hj c) := by
        intro x c
        have hc : (Fin.castLE hj c).val < a := lt_of_lt_of_le c.isLt hja
        rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hj c)]
        · simp [hU.fixLeft _ _ hc]
        · intro y _ hy
          rw [hU.fixLeft y _ hc]
          simp [hy]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      ext p q
      change ∑ x : Fin n, (C * U) x (Fin.castLE hj p) * (C * U) x (Fin.castLE hj q) =
        ∑ x : Fin n, C x (Fin.castLE hj p) * C x (Fin.castLE hj q)
      simp only [hcol]
    rw [hlead]
  · simp [hj]

theorem IsBlockUnimodular.vol_eq_of_ge {n a k j : ℕ} {U : Matrix (Fin n) (Fin n) ℤ}
    (hU : IsBlockUnimodular a k U) (C : Basis n) (haj : a + k ≤ j) :
    vol (C * U) j = vol C j := by
  unfold vol intVol
  by_cases hj : j ≤ n
  · simp only [hj, ↓reduceDIte]
    have hzero : ∀ r c : Fin n, c.val < j → j ≤ r.val → U r c = 0 := by
      intro r c hc hr
      by_cases hck : c.val < a + k
      · exact hU.upperBlock r c hck (le_trans haj hr)
      · rw [hU.fixRight r c (Nat.le_of_not_lt hck)]
        have hne : r ≠ c := fun h => by subst h; omega
        simp [hne]
    have hfix : ∀ r c : Fin n, j ≤ c.val → U r c = if r = c then 1 else 0 :=
      fun r c hc => hU.fixRight r c (le_trans haj hc)
    let Uj : Matrix (Fin j) (Fin j) ℤ := lead U hj
    have hmul_col : ∀ (x : Fin n) (c : Fin j),
        (C * U) x (Fin.castLE hj c) = ∑ y : Fin j, C x (Fin.castLE hj y) * Uj y c := by
      intro x c
      rw [Matrix.mul_apply]
      have himg : ∑ y : Fin j, C x (Fin.castLE hj y) * Uj y c =
          ∑ y ∈ Finset.univ.image (Fin.castLE hj), C x y * U y (Fin.castLE hj c) := by
        rw [Finset.sum_image (fun _ _ _ _ h => Fin.castLE_injective hj h)]
        rfl
      rw [himg]
      refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_).symm
      have hy_ge : j ≤ y.val := by
        by_contra hlt
        push Not at hlt
        exact hy (Finset.mem_image.mpr ⟨⟨y.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      rw [hzero y (Fin.castLE hj c) c.isLt hy_ge, mul_zero]
    have hlead : lead (colGram (C * U)) hj = Ujᵀ * lead (colGram C) hj * Uj := by
      ext p q
      simp only [lead, colGram, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
      calc ∑ x : Fin n, (C * U) x (Fin.castLE hj p) * (C * U) x (Fin.castLE hj q)
          = ∑ x : Fin n,
              (∑ y : Fin j, C x (Fin.castLE hj y) * Uj y p) *
              (∑ z : Fin j, C x (Fin.castLE hj z) * Uj z q) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [hmul_col x p, hmul_col x q]
        _ = ∑ x : Fin n, ∑ y : Fin j, ∑ z : Fin j,
              (Uj y p * (C x (Fin.castLE hj y) * C x (Fin.castLE hj z))) * Uj z q := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun z _ => by ring
        _ = ∑ y : Fin j, ∑ x : Fin n, ∑ z : Fin j,
              (Uj y p * (C x (Fin.castLE hj y) * C x (Fin.castLE hj z))) * Uj z q :=
              Finset.sum_comm
        _ = ∑ y : Fin j, ∑ z : Fin j, ∑ x : Fin n,
              (Uj y p * (C x (Fin.castLE hj y) * C x (Fin.castLE hj z))) * Uj z q := by
              refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
        _ = ∑ z : Fin j, ∑ y : Fin j, ∑ x : Fin n,
              (Uj y p * (C x (Fin.castLE hj y) * C x (Fin.castLE hj z))) * Uj z q :=
              Finset.sum_comm
        _ = ∑ z : Fin j, (∑ y : Fin j, Uj y p *
              ∑ x : Fin n, C x (Fin.castLE hj y) * C x (Fin.castLE hj z)) * Uj z q := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
    have hUj_det : Uj.det = U.det := by
      let e : Fin j ⊕ Fin (n - j) ≃ Fin n :=
        finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hj))
      let Ublk : Matrix (Fin j ⊕ Fin (n - j)) (Fin j ⊕ Fin (n - j)) ℤ := U.submatrix e e
      have hdet_eq : U.det = Ublk.det := (Matrix.det_submatrix_equiv_self e U).symm
      have h11 : Ublk.toBlocks₁₁ = Uj := by
        ext r c
        change U (e (Sum.inl r)) (e (Sum.inl c)) = U (Fin.castLE hj r) (Fin.castLE hj c)
        congr 1
      have h21 : Ublk.toBlocks₂₁ = 0 := by
        ext r c
        change U (e (Sum.inr r)) (e (Sum.inl c)) = 0
        have hr : j ≤ (e (Sum.inr r)).val := by simp [e]
        have hc : (e (Sum.inl c)).val < j := by simp [e]
        exact hzero _ _ hc hr
      have h22 : Ublk.toBlocks₂₂ = 1 := by
        ext r c
        change U (e (Sum.inr r)) (e (Sum.inr c)) = if r = c then 1 else 0
        have hc : j ≤ (e (Sum.inr c)).val := by simp [e]
        rw [hfix _ _ hc]
        have hiff : e (Sum.inr r) = e (Sum.inr c) ↔ r = c := by
          constructor
          · intro h; exact Sum.inr.inj (e.injective h)
          · intro h; rw [h]
        simp [hiff]
      have hblk : Ublk = Matrix.fromBlocks Uj Ublk.toBlocks₁₂ 0 1 := by
        rw [← h11, ← h21, ← h22]
        exact (Matrix.fromBlocks_toBlocks Ublk).symm
      rw [hdet_eq, hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    have hUj_sq : Uj.det ^ 2 = 1 := by
      rw [hUj_det]
      rcases Int.isUnit_iff.mp hU.unimodular with h1 | h1 <;> rw [h1] <;> ring
    have hdet_lead : (lead (colGram (C * U)) hj).det = (lead (colGram C) hj).det := by
      rw [hlead, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      calc Uj.det * (lead (colGram C) hj).det * Uj.det
          = Uj.det ^ 2 * (lead (colGram C) hj).det := by ring
        _ = (lead (colGram C) hj).det := by rw [hUj_sq, one_mul]
    rw [hdet_lead]
  · simp [hj]

theorem IsBlockUnimodular.vol_eq_outside {n a k j : ℕ} {U : Matrix (Fin n) (Fin n) ℤ}
    (hU : IsBlockUnimodular a k U) (C : Basis n) (hout : j ≤ a ∨ a + k ≤ j) :
    vol (C * U) j = vol C j := by
  rcases hout with hle | hge
  · exact hU.vol_eq_of_le C hle
  · exact hU.vol_eq_of_ge C hge

/-- Build a `DualBKZ.BlockStep` directly from a block-unimodular matrix `U` on `[a, a + κ + 1)`
and the local block HSVP gain inequality. -/
theorem IsBlockUnimodular.blockStep {n κ a s t u : ℕ} {h : ℝ}
    {C : Basis n} {U : Matrix (Fin n) (Fin n) ℤ}
    (hU : IsBlockUnimodular a (κ + 1) U)
    (hgain : logVol (C * U) s ≤
      logVol C t + (2 * Real.log h + (logVol C u - logVol C t) / ((κ : ℝ) + 1))) :
    BlockStep h κ a s t u C (C * U) where
  same := ⟨U, hU.unimodular, rfl⟩
  outside := fun j _ hout => by
    unfold logVol
    have hout' : j ≤ a ∨ a + (κ + 1) ≤ j := by
      rcases hout with h1 | h2
      · exact .inl h1
      · exact .inr (by omega)
    exact le_of_eq (by rw [hU.vol_eq_outside C hout'])
  gain := hgain

/-- Elementary size-reduction `C_i ← C_i - q * C_j` (`j < i`) preserves every leading volume `vol`. -/
theorem vol_colUpdate_eq {n : ℕ} (C : Basis n) {i j : Fin n} (hji : j < i) (q : ℤ) (t : ℕ) :
    vol (colUpdate C i j q) t = vol C t := by
  let U : Matrix (Fin n) (Fin n) ℤ := Matrix.transvection j i (-q)
  have hne : j ≠ i := ne_of_lt hji
  have hCU : colUpdate C i j q = C * U := by
    ext r c
    by_cases hc : c = i
    · subst hc
      simp [colUpdate, U, Matrix.mul_transvection_apply_same, sub_eq_add_neg, mul_comm]
    · simp [colUpdate, U, Matrix.mul_transvection_apply_of_ne, hc]
  have hU : IsBlockUnimodular i.val 1 U := by
    refine ⟨by simp [U, Matrix.det_transvection_of_ne j i hne], ?_, ?_, ?_⟩
    · intro r c hc
      have hci : i ≠ c := fun h => by have := congrArg Fin.val h; omega
      simp [U, Matrix.transvection, Matrix.one_apply, hci]
    · intro r c hc hr
      have hrj : j ≠ r := fun h => by
        have hval := congrArg Fin.val h
        have hlt : j.val < i.val := hji
        omega
      have hrc : r ≠ c := fun h => by have := congrArg Fin.val h; omega
      simp [U, Matrix.transvection, hrc, hrj]
    · intro r c hc
      have hci : i ≠ c := fun h => by have := congrArg Fin.val h; omega
      simp [U, Matrix.transvection, Matrix.one_apply, hci]
  rw [hCU]
  exact hU.vol_eq_outside C (by omega)

/-- Elementary size-reduction `C_i ← C_i - q * C_j` (`j < i`) preserves the Lovász potential `pot`. -/
theorem pot_colUpdate_eq {n : ℕ} (C : Basis n) {i j : Fin n} (hji : j < i) (q : ℤ) :
    pot (colUpdate C i j q) = pot C := by
  unfold pot
  exact Finset.prod_congr rfl fun t _ => vol_colUpdate_eq C hji q t

/-- Adjacent column swap `C_{k-1} ↔ C_k` (`1 ≤ k < n`) preserves `vol` at every index `t ≠ k`,
directly discharging `LLLCore.pot_swap_le`'s `hrest`. -/
theorem vol_colSwap_adj_ne {n k t : ℕ} (C : Basis n) (hk1 : 1 ≤ k) (hkn : k < n) (htk : t ≠ k) :
    vol (colSwap C ⟨k - 1, by omega⟩ ⟨k, hkn⟩) t = vol C t := by
  let i : Fin n := ⟨k - 1, by omega⟩
  let j : Fin n := ⟨k, hkn⟩
  let U : Matrix (Fin n) (Fin n) ℤ := (1 : Matrix (Fin n) (Fin n) ℤ).submatrix id (Equiv.swap i j)
  have hUU : U * U = 1 := by
    ext a c
    simp [U, Matrix.mul_apply, Matrix.one_apply]
  have hunit : IsUnit U.det :=
    isUnit_iff_exists_inv.mpr ⟨U.det, by rw [← Matrix.det_mul, hUU, Matrix.det_one]⟩
  have hCU : colSwap C i j = C * U := by
    ext r c
    simp [colSwap, U, Matrix.mul_apply, Matrix.one_apply]
  have hU : IsBlockUnimodular (k - 1) 2 U := by
    refine ⟨hunit, ?_, ?_, ?_⟩
    · intro r c hc
      have hci : c ≠ i := fun h => by have := congrArg Fin.val h; simp [i] at this; omega
      have hcj : c ≠ j := fun h => by have := congrArg Fin.val h; simp [j] at this; omega
      simp [U, Matrix.one_apply, Equiv.swap_apply_of_ne_of_ne hci hcj]
    · intro r c hc hr
      have hri : r ≠ i := fun h => by have := congrArg Fin.val h; simp [i] at this; omega
      have hrj : r ≠ j := fun h => by have := congrArg Fin.val h; simp [j] at this; omega
      have hrc : r ≠ c := fun h => by have := congrArg Fin.val h; omega
      have hswap_ne : r ≠ Equiv.swap i j c := by
        intro heq
        by_cases hci : c = i
        · subst hci; simp [Equiv.swap_apply_left] at heq; exact hrj heq
        · by_cases hcj : c = j
          · subst hcj; simp [Equiv.swap_apply_right] at heq; exact hri heq
          · rw [Equiv.swap_apply_of_ne_of_ne hci hcj] at heq; exact hrc heq
      simp [U, hswap_ne]
    · intro r c hc
      have hci : c ≠ i := fun h => by have := congrArg Fin.val h; simp [i] at this; omega
      have hcj : c ≠ j := fun h => by have := congrArg Fin.val h; simp [j] at this; omega
      simp [U, Matrix.one_apply, Equiv.swap_apply_of_ne_of_ne hci hcj]
  rw [hCU]
  exact hU.vol_eq_outside C (by omega)

end HermiteSVP.AnthropicLattice
