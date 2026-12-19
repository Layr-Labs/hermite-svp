import Submission.Dim4Bareiss

/-! Complete RV64IM execution proofs for transpose, `k = 1` fast path, and LLL (`idx = 0..280`):
- `run_transpose` (`idx = 0..24`, ≤ 150 steps/cycles)
- `run_k1_fast` (`idx = 25..29`, ≤ 6 steps/cycles)
- `run_sr_loop` (`idx = 36..164`, ≤ 42,500 steps/cycles)
- `run_sr_done` (`idx = 165..280`, ≤ 1,000 steps/cycles)
- `run_lll_outer` (`idx = 30..280`, ≤ 880,500,000 steps/cycles)
-/

namespace HermiteSVP.Dim4

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Total LLL potential `∏_{m=1}^{k-1} bD G m` (for `k ≤ 4`, `< 2^216`). -/
def lllPot {k : Nat} (B : Fin k → Fin k → Int) : Nat :=
  (Finset.univ.filter (fun m : Fin k => 1 ≤ m.val)).prod (fun m => (bD (gramMat B) m.val).toNat)

theorem lllPot_pos {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk : 1 ≤ k ∧ k ≤ 4) : 1 ≤ lllPot B := by
  unfold lllPot
  refine Nat.succ_le_of_lt (Finset.prod_pos fun m _ => ?_)
  have := bD_pos B hdet hk (by omega : m.val ≤ k)
  omega

/-- Tighter `lllPot_lt_2p216` using strict `G i i < 2^36`. -/
theorem lllPot_lt_2p216_strict {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk : 2 ≤ k ∧ k ≤ 4) (hdiag : ∀ i : Fin k, gramMat B i i < 2 ^ 36) :
    lllPot B < 2 ^ 216 := by
  have hS : ∀ a b, gramMat B a b = gramMat B b a := fun a b => by simp [gramMat, vdot, mul_comm]
  have hpos : ∀ m ≤ k, 0 < bD (gramMat B) m := fun m hm => bD_pos B hdet ⟨by omega, hk.2⟩ hm
  have hgs : ∀ l < k, gsNorm (gramMat B) l ≤ (2 ^ 36 : ℚ) := fun l hl =>
    (gsNorm_le_diag (gramMat B) hS (fun j hj => hpos (j + 1) (by omega)) ⟨by omega, hk.2⟩ ⟨l, hl⟩).trans
      (by exact_mod_cast (hdiag ⟨l, hl⟩).le)
  have hbd : ∀ m ≤ k, (bD (gramMat B) m).toNat ≤ 2 ^ (36 * m) := fun m hm => by
    have h1 := bD_le_pow (gramMat B) hpos hgs hm
    have h2 := hpos m hm
    have h1' : bD (gramMat B) m ≤ ((2 ^ (36 * m) : Nat) : Int) := by simpa [Nat.cast_pow] using h1
    omega
  have h1_lt : (bD (gramMat B) 1).toNat < 2 ^ 36 := by
    have h0 := hdiag ⟨0, by omega⟩
    have heq : bD (gramMat B) 1 = gramMat B ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      simp [bD, bminor, show (0 : Nat) < k by omega]
    have hp := hpos 1 (by omega); omega
  unfold lllPot
  obtain ⟨hlo, hhi⟩ := hk
  interval_cases k
  · have hf : Finset.univ.filter (fun m : Fin 2 => 1 ≤ m.val) = {1} := by decide
    rw [hf, Finset.prod_singleton]; exact h1_lt.trans (by norm_num)
  · have hf : Finset.univ.filter (fun m : Fin 3 => 1 ≤ m.val) = {1, 2} := by decide
    rw [hf, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
    have h2 := hbd 2 (by decide)
    calc (bD (gramMat B) 1).toNat * (bD (gramMat B) 2).toNat
        ≤ 2 ^ 36 * 2 ^ 72 := Nat.mul_le_mul h1_lt.le h2
      _ < 2 ^ 216 := by norm_num
  · have hf : Finset.univ.filter (fun m : Fin 4 => 1 ≤ m.val) = {1, 2, 3} := by decide
    rw [hf, Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)]
    have h2 := hbd 2 (by decide); have h3 := hbd 3 (by decide)
    have h23_pos : 0 < (bD (gramMat B) 2).toNat * (bD (gramMat B) 3).toNat :=
      Nat.mul_pos (by have := hpos 2 (by decide); omega) (by have := hpos 3 (by decide); omega)
    calc (bD (gramMat B) 1).toNat * ((bD (gramMat B) 2).toNat * (bD (gramMat B) 3).toNat)
        < 2 ^ 36 * ((bD (gramMat B) 2).toNat * (bD (gramMat B) 3).toNat) :=
          Nat.mul_lt_mul_of_pos_right h1_lt h23_pos
      _ ≤ 2 ^ 36 * (2 ^ 72 * 2 ^ 108) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h3)
      _ = 2 ^ 216 := by norm_num

/-- `rowUpdate` preserves `lllPot`, `det`, and `gsNorm`. -/
theorem lllPot_rowUpdate {k : Nat} (B : Fin k → Fin k → Int) (i j : Fin k) (hj : j.val < i.val) (q : Int)
    (hk : k ≤ 4) : lllPot (rowUpdate B i j q) = lllPot B := by
  unfold lllPot; refine Finset.prod_congr rfl fun m _ => ?_
  rw [rowUpdate_bD B i j hj q (by omega) hk]

theorem det_rowUpdate {k : Nat} (B : Fin k → Fin k → Int) (i j : Fin k) (hj : j.val < i.val) (q : Int)
    (hk : 1 ≤ k ∧ k ≤ 4) : (Matrix.of (rowUpdate B i j q)).det ^ 2 = (Matrix.of B).det ^ 2 := by
  have h1 := bD_eq_det_sq B hk
  have h2 := bD_eq_det_sq (rowUpdate B i j q) hk
  rw [← h1, ← h2]; exact rowUpdate_bD B i j hj q le_rfl hk.2

theorem det_rowSwap {k : Nat} (B : Fin k → Fin k → Int) (i j : Fin k) (hne : i ≠ j) :
    (Matrix.of (rowSwap B i j)).det = -(Matrix.of B).det := by
  have hmat : Matrix.of (rowSwap B i j) = (Matrix.of B).submatrix (Equiv.swap i j) id := by
    ext a b
    by_cases h1 : a = i
    · subst h1; simp [rowSwap]
    · by_cases h2 : a = j
      · subst h2; simp [rowSwap, h1]
      · simp [rowSwap, h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [hmat, Matrix.det_permute, Equiv.Perm.sign_swap hne]; norm_num

/-- `rowSwap` decreases `lllPot` by factor `< 3/4` when the Lovász condition fails at `s`. -/
theorem lllPot_rowSwap_drop {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk : 2 ≤ k ∧ k ≤ 4) {s : Nat} (hs1 : 1 ≤ s) (hsk : s < k)
    (hfail : 4 * (bD (gramMat B) (s + 1) * bD (gramMat B) (s - 1) + bLam (gramMat B) s (s - 1) ^ 2) <
      3 * bD (gramMat B) s ^ 2) :
    4 * lllPot (rowSwap B ⟨s - 1, by omega⟩ ⟨s, hsk⟩) ≤ 3 * lllPot B := by
  let B' := rowSwap B ⟨s - 1, by omega⟩ ⟨s, hsk⟩
  have hds_pos : 0 < bD (gramMat B) s := bD_pos B hdet ⟨by omega, hk.2⟩ (by omega)
  have hdrop_s : 4 * bD (gramMat B') s < 3 * bD (gramMat B) s := by
    have heq : bD (gramMat B') s * bD (gramMat B) s =
        bD (gramMat B) (s + 1) * bD (gramMat B) (s - 1) + bLam (gramMat B) s (s - 1) ^ 2 := by
      have hs3 : s ≤ 3 := by omega
      interval_cases s
      · exact bareiss_swap_d_1 B hsk
      · exact bareiss_swap_d_2 B hsk
      · exact bareiss_swap_d_3 B hsk
    nlinarith
  have hother : ∀ m : Fin k, m.val ≠ s → bD (gramMat B') m.val = bD (gramMat B) m.val := fun m hm =>
    bareiss_swap_d_other B hs1 hsk hk.2 (by omega) hm
  have hmem : (⟨s, hsk⟩ : Fin k) ∈ Finset.univ.filter (fun m : Fin k => 1 ≤ m.val) := by
    simp [hs1]
  unfold lllPot
  rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem]
  have hprod_eq :
      ((Finset.univ.filter (fun m : Fin k => 1 ≤ m.val)).erase ⟨s, hsk⟩).prod
        (fun m => (bD (gramMat B') m.val).toNat) =
      ((Finset.univ.filter (fun m : Fin k => 1 ≤ m.val)).erase ⟨s, hsk⟩).prod
        (fun m => (bD (gramMat B) m.val).toNat) :=
    Finset.prod_congr rfl fun m hm => by
      have hne : m.val ≠ s := fun h => (Finset.mem_erase.mp hm).1 (Fin.ext h)
      rw [hother m hne]
  rw [hprod_eq]
  have hds' : 0 ≤ bD (gramMat B') s := (bD_pos B' (by
    have := det_rowSwap B ⟨s - 1, by omega⟩ ⟨s, hsk⟩ (by intro h; simp [Fin.ext_iff] at h; omega)
    rw [this]; exact neg_ne_zero.mpr hdet) ⟨by omega, hk.2⟩ (by omega)).le
  have hle_n : 4 * (bD (gramMat B') s).toNat ≤ 3 * (bD (gramMat B) s).toNat := by omega
  set P := ((Finset.univ.filter (fun m : Fin k => 1 ≤ m.val)).erase ⟨s, hsk⟩).prod
    (fun m => (bD (gramMat B) m.val).toNat)
  calc 4 * ((bD (gramMat B') s).toNat * P)
      = (4 * (bD (gramMat B') s).toNat) * P := by ring
    _ ≤ (3 * (bD (gramMat B) s).toNat) * P := Nat.mul_le_mul_right P hle_n
    _ = 3 * ((bD (gramMat B) s).toNat * P) := by ring

/-- Transient `sr_loop` bound: for `j < s < k ≤ 4` with rows `< s` LLL-reduced,
`G j j ≤ 3 * gsNorm G j`. -/
theorem diag_le_3_gsNorm_of_lll {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk : 2 ≤ k ∧ k ≤ 4) {s : Nat} (hs : s < k)
    (hred : ∀ i j : Nat, j < i → i < s → |2 * bLam (gramMat B) i j| ≤ bD (gramMat B) (j + 1))
    (hlov : ∀ u : Nat, 1 ≤ u → u < s →
      3 * bD (gramMat B) u ^ 2 ≤ 4 * (bD (gramMat B) (u + 1) * bD (gramMat B) (u - 1) + bLam (gramMat B) u (u - 1) ^ 2))
    {j : Nat} (hj : j < s) :
    (gramMat B ⟨j, by omega⟩ ⟨j, by omega⟩ : ℚ) ≤ 3 * gsNorm (gramMat B) j := by
  let G := gramMat B
  have hS : ∀ a b, G a b = G b a := fun a b => by simp [G, gramMat, vdot, mul_comm]
  have hpos : ∀ m ≤ k, 0 < bD G m := fun m hm => bD_pos B hdet ⟨by omega, hk.2⟩ hm
  have hns_pos : ∀ l < k, (0 : ℚ) < gsNorm G l := fun l hl =>
    div_pos (by exact_mod_cast hpos (l + 1) (by omega)) (by exact_mod_cast hpos l (by omega))
  have hmu_bd : ∀ a b : Nat, b < a → a < s → |gsMu G a b| ≤ 1 / 2 := by
    intro a b hba has
    have hd : (0 : ℚ) < bD G (b + 1) := by exact_mod_cast hpos (b + 1) (by omega)
    have hQ : 2 * |(bLam G a b : ℚ)| ≤ (bD G (b + 1) : ℚ) := by
      have := hred a b hba has; have : 2 * |bLam G a b| ≤ bD G (b + 1) := by simpa [abs_mul] using this
      exact_mod_cast this
    unfold gsMu; rw [abs_div, abs_of_pos hd, div_le_div_iff₀ hd (by norm_num : (0 : ℚ) < 2)]; linarith
  have hstep : ∀ u : Nat, 1 ≤ u → u < s → gsNorm G (u - 1) ≤ 2 * gsNorm G u := by
    intro u hu1 hus
    have hloQ : 3 * (bD G u : ℚ) ^ 2 ≤ 4 * ((bD G (u + 1) : ℚ) * bD G (u - 1) + (bLam G u (u - 1) : ℚ) ^ 2) := by
      exact_mod_cast hlov u hu1 hus
    have hm1 : |gsMu G u (u - 1)| ≤ 1 / 2 := hmu_bd u (u - 1) (by omega) hus
    have hd_u : (0 : ℚ) < bD G u := by exact_mod_cast hpos u (by omega)
    have hd_um1 : (0 : ℚ) < bD G (u - 1) := by exact_mod_cast hpos (u - 1) (by omega)
    have hsq : (bLam G u (u - 1) : ℚ) ^ 2 ≤ (1 / 4 : ℚ) * (bD G u : ℚ) ^ 2 := by
      have : |(bLam G u (u - 1) : ℚ)| ≤ (1 / 2 : ℚ) * bD G u := by
        unfold gsMu at hm1; rw [show u - 1 + 1 = u by omega, abs_div, abs_of_pos hd_u] at hm1
        exact (div_le_iff₀ hd_u).mp hm1
      nlinarith [sq_abs (bLam G u (u - 1) : ℚ), abs_nonneg (bLam G u (u - 1) : ℚ)]
    have hrat : (bD G u : ℚ) ^ 2 ≤ 2 * (bD G (u + 1) : ℚ) * bD G (u - 1) := by linarith
    unfold gsNorm; rw [show u - 1 + 1 = u by omega, mul_div_assoc', div_le_div_iff₀ hd_um1 hd_u]
    nlinarith
  have hd := diag_gs_eq G hS (fun m hm => hpos (m + 1) (by omega)) ⟨by omega, hk.2⟩ ⟨j, by omega⟩
  rw [hd]
  have hj3 : j ≤ 2 := by omega
  interval_cases j
  · have hf : Finset.univ.filter (fun m : Fin k => m.val < 0) = ∅ := by ext m; simp
    rw [hf, Finset.sum_empty, add_zero]; linarith [hns_pos 0 (by omega)]
  · have h1 := hstep 1 (by omega) hj
    have hμ0 : gsMu G 1 0 ^ 2 ≤ 1 / 4 := by
      have := hmu_bd 1 0 (by decide) hj; nlinarith [sq_abs (gsMu G 1 0), abs_nonneg (gsMu G 1 0)]
    have hf : Finset.univ.filter (fun m : Fin k => m.val < 1) = {⟨0, by omega⟩} := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hf, Finset.sum_singleton]
    nlinarith [hns_pos 0 (by omega), hns_pos 1 (by omega)]
  · have h1 := hstep 1 (by omega) (by omega)
    have h2 := hstep 2 (by omega) hj
    have hμ0 : gsMu G 2 0 ^ 2 ≤ 1 / 4 := by
      have := hmu_bd 2 0 (by decide) hj; nlinarith [sq_abs (gsMu G 2 0), abs_nonneg (gsMu G 2 0)]
    have hμ1 : gsMu G 2 1 ^ 2 ≤ 1 / 4 := by
      have := hmu_bd 2 1 (by decide) hj; nlinarith [sq_abs (gsMu G 2 1), abs_nonneg (gsMu G 2 1)]
    have hf : Finset.univ.filter (fun m : Fin k => m.val < 2) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hf, Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h)]
    nlinarith [hns_pos 0 (by omega), hns_pos 1 (by omega), hns_pos 2 (by omega)]

/-- Transient `sr_loop` arithmetic bounds for one size-reduction step at `(s, j)`. -/
theorem sr_step_bounds {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk : 2 ≤ k ∧ k ≤ 4) {s j : Nat} (hj : j < s) (hs : s < k)
    (hgs : ∀ l < k, gsNorm (gramMat B) l ≤ (2 ^ 36 : ℚ))
    (hred : ∀ i m : Nat, m < i → i < s → |2 * bLam (gramMat B) i m| ≤ bD (gramMat B) (m + 1))
    (hlov : ∀ u : Nat, 1 ≤ u → u < s →
      3 * bD (gramMat B) u ^ 2 ≤ 4 * (bD (gramMat B) (u + 1) * bD (gramMat B) (u - 1) + bLam (gramMat B) u (u - 1) ^ 2))
    (hGs_bd : gramMat B ⟨s, hs⟩ ⟨s, hs⟩ ≤ 2 ^ (37 + 5 * (s - 1 - j))) :
    let G := gramMat B
    let q := roundSym (bLam G s j) (bD G (j + 1))
    let B' := rowUpdate B ⟨s, hs⟩ ⟨j, by omega⟩ q
    |bLam G s j| < 2 ^ 112 ∧
    0 < bD G (j + 1) ∧ bD G (j + 1) ≤ 2 ^ 108 ∧
    |q| < 2 ^ 58 ∧
    (∀ r : Fin k, |B ⟨s, hs⟩ r| < 2 ^ 25) ∧
    (∀ r : Fin k, |B ⟨j, by omega⟩ r| < 2 ^ 19) ∧
    (∀ r : Fin k, |q * B ⟨j, by omega⟩ r| < 2 ^ 28) ∧
    (∀ m < j, |bLam G s m| < 2 ^ 112 ∧ |q * bLam G j m| < 2 ^ 132 ∧ |bLam G s m - q * bLam G j m| < 2 ^ 134) ∧
    |bLam G s j - q * bD G (j + 1)| < 2 ^ 168 ∧
    gramMat B' ⟨s, hs⟩ ⟨s, hs⟩ ≤ 2 ^ (37 + 5 * (s - j)) := by
  intro G q B'
  have hS : ∀ a b, G a b = G b a := fun a b => by simp [G, gramMat, vdot, mul_comm]
  have hpos : ∀ m ≤ k, 0 < bD G m := fun m hm => bD_pos B hdet ⟨by omega, hk.2⟩ hm
  have hDbd : ∀ m ≤ k, bD G m ≤ 2 ^ (36 * m) := fun m hm => bD_le_pow G hpos hgs hm
  have hDj1_pos : 0 < bD G (j + 1) := hpos (j + 1) (by omega)
  have hDj1_le : bD G (j + 1) ≤ 2 ^ 108 := (hDbd (j + 1) (by omega)).trans (by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 36 * (j + 1) ≤ 108))
  have hmu_sq : ∀ m < s, (gsMu G s m) ^ 2 * gsNorm G m ≤ (G ⟨s, hs⟩ ⟨s, hs⟩ : ℚ) := fun m hm => by
    have hd := diag_gs_eq G hS (fun a ha => hpos (a + 1) (by omega)) ⟨by omega, hk.2⟩ ⟨s, hs⟩
    have hns_nn : ∀ l < k, (0 : ℚ) ≤ gsNorm G l := fun l hl =>
      div_nonneg (by exact_mod_cast (hpos (l + 1) (by omega)).le) (by exact_mod_cast (hpos l (by omega)).le)
    have hmem : (⟨m, by omega⟩ : Fin k) ∈ Finset.univ.filter (fun l : Fin k => l.val < s) := by simp [hm]
    have hle := Finset.single_le_sum (f := fun l : Fin k => gsMu G s l.val ^ 2 * gsNorm G l.val)
      (fun l _ => mul_nonneg (sq_nonneg _) (hns_nn l.val l.isLt)) hmem
    linarith [hns_nn s hs]
  have hlam_sq : ∀ m < s, (bLam G s m : ℚ) ^ 2 ≤ (G ⟨s, hs⟩ ⟨s, hs⟩ : ℚ) * (bD G m : ℚ) * (bD G (m + 1) : ℚ) := by
    intro m hm
    have hm1 := hmu_sq m hm
    have hdm : (0 : ℚ) < bD G m := by exact_mod_cast hpos m (by omega)
    have hdm1 : (0 : ℚ) < bD G (m + 1) := by exact_mod_cast hpos (m + 1) (by omega)
    unfold gsMu gsNorm at hm1
    have hmul : (bLam G s m : ℚ) ^ 2 / (bD G (m + 1) : ℚ) / (bD G m : ℚ) ≤ (G ⟨s, hs⟩ ⟨s, hs⟩ : ℚ) := by
      have : ((bLam G s m : ℚ) / bD G (m + 1)) ^ 2 * ((bD G (m + 1) : ℚ) / bD G m) =
          (bLam G s m : ℚ) ^ 2 / bD G (m + 1) / bD G m := by field_simp
      linarith
    rw [div_le_iff₀ hdm, div_le_iff₀ hdm1] at hmul; linarith
  have hexp_s : 37 + 5 * (s - 1 - j) ≤ 47 := by omega
  have hlam_bd : ∀ m ≤ j, |bLam G s m| < 2 ^ 112 := by
    intro m hm
    have hsqQ := hlam_sq m (by omega)
    have hG_m : G ⟨s, hs⟩ ⟨s, hs⟩ ≤ 2 ^ (37 + 5 * (s - 1 - j)) := hGs_bd
    have hdm_le : bD G m ≤ 2 ^ (36 * m) := hDbd m (by omega)
    have hdm1_le : bD G (m + 1) ≤ 2 ^ (36 * (m + 1)) := hDbd (m + 1) (by omega)
    have hsum_exp : (37 + 5 * (s - 1 - j)) + 36 * m + 36 * (m + 1) ≤ 217 := by omega
    have hprod_Z : G ⟨s, hs⟩ ⟨s, hs⟩ * bD G m * bD G (m + 1) ≤
        2 ^ ((37 + 5 * (s - 1 - j)) + 36 * m + 36 * (m + 1)) := by
      have h1 : G ⟨s, hs⟩ ⟨s, hs⟩ * bD G m ≤ 2 ^ (37 + 5 * (s - 1 - j)) * 2 ^ (36 * m) :=
        mul_le_mul hG_m hdm_le (hpos m (by omega)).le (by positivity)
      have h2 := mul_le_mul h1 hdm1_le (hpos (m + 1) (by omega)).le (by positivity)
      simpa [pow_add] using h2
    have hprod_lt : G ⟨s, hs⟩ ⟨s, hs⟩ * bD G m * bD G (m + 1) < (2 ^ 112 : Int) ^ 2 := by
      have h217 : (2 : Int) ^ ((37 + 5 * (s - 1 - j)) + 36 * m + 36 * (m + 1)) ≤ 2 ^ 217 := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hsum_exp
      have hcmp : (2 ^ 217 : Int) < (2 ^ 112 : Int) ^ 2 := by norm_num
      linarith
    have hprodQ : (G ⟨s, hs⟩ ⟨s, hs⟩ : ℚ) * (bD G m : ℚ) * (bD G (m + 1) : ℚ) < (((2 ^ 112 : Int) ^ 2 : Int) : ℚ) := by
      exact_mod_cast hprod_lt
    have hpowQ : (bLam G s m : ℚ) ^ 2 < (((2 ^ 112 : Int) ^ 2 : Int) : ℚ) := hsqQ.trans_lt hprodQ
    have hpowZ : bLam G s m ^ 2 < (2 ^ 112 : Int) ^ 2 := by exact_mod_cast hpowQ
    nlinarith [sq_abs (bLam G s m), abs_nonneg (bLam G s m)]
  -- `|q| < 2^58`: check `j = 0, 1, 2` separately for tight exponent `47+0`, `42+36`, `37+72` ≤ 110 < 114!
  have hq_bd : |q| < 2 ^ 58 := by
    have hsqQ : (bLam G s j : ℚ) ^ 2 / (bD G (j + 1) : ℚ) ^ 2 ≤ (G ⟨s, hs⟩ ⟨s, hs⟩ : ℚ) * (bD G j : ℚ) := by
      have h1 := hlam_sq j hj
      have hd1 : (0 : ℚ) < bD G (j + 1) := by exact_mod_cast hDj1_pos
      have hd1_ge1 : (1 : ℚ) ≤ bD G (j + 1) := by exact_mod_cast hDj1_pos
      have hGs_nn : (0 : ℚ) ≤ G ⟨s, hs⟩ ⟨s, hs⟩ := by
        exact_mod_cast (Finset.sum_nonneg (s := Finset.univ) fun r _ => mul_self_nonneg (B ⟨s, hs⟩ r))
      have hprod_nn : (0 : ℚ) ≤ (G ⟨s, hs⟩ ⟨s, hs⟩ : ℚ) * (bD G j : ℚ) :=
        mul_nonneg hGs_nn (by exact_mod_cast (hpos j (by omega)).le)
      rw [div_le_iff₀ (pow_pos hd1 2)]
      nlinarith [hprod_nn]
    have hprod_lt : (G ⟨s, hs⟩ ⟨s, hs⟩ : ℚ) * (bD G j : ℚ) ≤ (2 ^ 110 : ℚ) := by
      have hG1 : G ⟨s, hs⟩ ⟨s, hs⟩ ≤ 2 ^ (37 + 5 * (s - 1 - j)) := hGs_bd
      have hD1 : bD G j ≤ 2 ^ (36 * j) := hDbd j (by omega)
      have hsum_exp : (37 + 5 * (s - 1 - j)) + 36 * j ≤ 110 := by omega
      have hZ : G ⟨s, hs⟩ ⟨s, hs⟩ * bD G j ≤ 2 ^ ((37 + 5 * (s - 1 - j)) + 36 * j) := by
        rw [pow_add]; exact mul_le_mul hG1 hD1 (hpos j (by omega)).le (by positivity)
      exact_mod_cast hZ.trans (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hsum_exp)
    have hmu_lt : |gsMu G s j| ≤ (2 ^ 55 : ℚ) := by
      have : gsMu G s j ^ 2 ≤ ((2 ^ 55 : ℚ)) ^ 2 := by
        unfold gsMu; rw [div_pow]; linarith
      nlinarith [sq_abs (gsMu G s j), abs_nonneg (gsMu G s j)]
    have hspQ : |(q : ℚ) - gsMu G s j| ≤ 1 / 2 := by
      have := roundSym_rat_err (bLam G s j) (bD G (j + 1)) hDj1_pos
      rw [abs_sub_comm] at this
      simpa [q, gsMu] using this
    have hqQ : |(q : ℚ)| ≤ 2 ^ 55 + 1 := by
      have := abs_le.mp hspQ; have := abs_le.mp hmu_lt; rw [abs_le]; constructor <;> linarith
    have hqZ : |q| ≤ 2 ^ 55 + 1 := by exact_mod_cast hqQ
    omega
  -- Row bounds for `B[s]` and `B[j]`
  have hBs_bd : ∀ r : Fin k, |B ⟨s, hs⟩ r| < 2 ^ 25 := fun r => by
    have hle : B ⟨s, hs⟩ r ^ 2 ≤ G ⟨s, hs⟩ ⟨s, hs⟩ := by
      have := Finset.single_le_sum (f := fun c : Fin k => B ⟨s, hs⟩ c * B ⟨s, hs⟩ c)
        (fun c _ => mul_self_nonneg _) (Finset.mem_univ r)
      simpa [G, gramMat, vdot, sq] using this
    have h2 : G ⟨s, hs⟩ ⟨s, hs⟩ ≤ 2 ^ 47 :=
      hGs_bd.trans (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hexp_s)
    nlinarith [sq_abs (B ⟨s, hs⟩ r), abs_nonneg (B ⟨s, hs⟩ r)]
  have hGj_3 : (G ⟨j, by omega⟩ ⟨j, by omega⟩ : ℚ) ≤ 3 * gsNorm G j :=
    diag_le_3_gsNorm_of_lll B hdet hk hs hred hlov hj
  have hGj_le : G ⟨j, by omega⟩ ⟨j, by omega⟩ ≤ 3 * 2 ^ 36 := by
    have : (G ⟨j, by omega⟩ ⟨j, by omega⟩ : ℚ) ≤ 3 * (2 ^ 36 : ℚ) := by linarith [hgs j (by omega)]
    exact_mod_cast this
  have hBj_bd : ∀ r : Fin k, |B ⟨j, by omega⟩ r| < 2 ^ 19 := fun r => by
    have hle : B ⟨j, by omega⟩ r ^ 2 ≤ G ⟨j, by omega⟩ ⟨j, by omega⟩ := by
      have := Finset.single_le_sum (f := fun c : Fin k => B ⟨j, by omega⟩ c * B ⟨j, by omega⟩ c)
        (fun c _ => mul_self_nonneg _) (Finset.mem_univ r)
      simpa [G, gramMat, vdot, sq] using this
    nlinarith [sq_abs (B ⟨j, by omega⟩ r), abs_nonneg (B ⟨j, by omega⟩ r)]
  have hqGj : (q : ℚ) ^ 2 * (G ⟨j, by omega⟩ ⟨j, by omega⟩ : ℚ) ≤
      6 * (G ⟨s, hs⟩ ⟨s, hs⟩ : ℚ) + 2 * 2 ^ 36 := by
    have hspQ : |(q : ℚ) - gsMu G s j| ≤ 1 / 2 := by
      have := roundSym_rat_err (bLam G s j) (bD G (j + 1)) hDj1_pos
      rw [abs_sub_comm] at this
      simpa [q, gsMu] using this
    have hq2 : (q : ℚ) ^ 2 ≤ 2 * gsMu G s j ^ 2 + 1 / 2 := by
      have := abs_le.mp hspQ
      nlinarith [sq_nonneg ((q : ℚ) - gsMu G s j), sq_nonneg (gsMu G s j), sq_nonneg ((q : ℚ) - 2 * gsMu G s j)]
    have hms := hmu_sq j hj
    have hns_j : gsNorm G j ≤ 2 ^ 36 := hgs j (by omega)
    have hGj_nn : (0 : ℚ) ≤ G ⟨j, by omega⟩ ⟨j, by omega⟩ := by
      exact_mod_cast (Finset.sum_nonneg (s := Finset.univ) fun r _ => mul_self_nonneg (B ⟨j, by omega⟩ r))
    nlinarith [sq_nonneg (q : ℚ), hGj_nn]
  have hqBj_bd : ∀ r : Fin k, |q * B ⟨j, by omega⟩ r| < 2 ^ 28 := fun r => by
    have hle : B ⟨j, by omega⟩ r ^ 2 ≤ G ⟨j, by omega⟩ ⟨j, by omega⟩ := by
      have := Finset.single_le_sum (f := fun c : Fin k => B ⟨j, by omega⟩ c * B ⟨j, by omega⟩ c)
        (fun c _ => mul_self_nonneg _) (Finset.mem_univ r)
      simpa [G, gramMat, vdot, sq] using this
    have hG47 : (G ⟨s, hs⟩ ⟨s, hs⟩ : ℚ) ≤ 2 ^ 47 := by
      exact_mod_cast hGs_bd.trans (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hexp_s)
    have hsq : ((q * B ⟨j, by omega⟩ r : Int) : ℚ) ^ 2 < ((2 ^ 28 : Int) : ℚ) ^ 2 := by
      have h1 : ((q * B ⟨j, by omega⟩ r : Int) : ℚ) ^ 2 ≤ (q : ℚ) ^ 2 * (G ⟨j, by omega⟩ ⟨j, by omega⟩ : ℚ) := by
        push_cast; rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (sq_nonneg _)
      have hcmp : 6 * (2 ^ 47 : ℚ) + 2 * (2 ^ 36 : ℚ) < ((2 ^ 28 : Int) : ℚ) ^ 2 := by norm_num
      linarith
    have hsqZ : (q * B ⟨j, by omega⟩ r) ^ 2 < (2 ^ 28 : Int) ^ 2 := by exact_mod_cast hsq
    nlinarith [sq_abs (q * B ⟨j, by omega⟩ r), abs_nonneg (q * B ⟨j, by omega⟩ r)]
  have hG'_le : gramMat B' ⟨s, hs⟩ ⟨s, hs⟩ ≤ 2 ^ (37 + 5 * (s - j)) := by
    have hsum : (gramMat B' ⟨s, hs⟩ ⟨s, hs⟩ : ℚ) ≤
        2 * (G ⟨s, hs⟩ ⟨s, hs⟩ : ℚ) + 2 * ((q : ℚ) ^ 2 * (G ⟨j, by omega⟩ ⟨j, by omega⟩ : ℚ)) := by
      have hrow : ∀ r : Fin k, (B' ⟨s, hs⟩ r : ℚ) ^ 2 ≤ 2 * (B ⟨s, hs⟩ r : ℚ) ^ 2 + 2 * ((q : ℚ) * (B ⟨j, by omega⟩ r : ℚ)) ^ 2 := by
        intro r; simp only [B', rowUpdate, ite_true]; push_cast; nlinarith [sq_nonneg ((B ⟨s, hs⟩ r : ℚ) + q * B ⟨j, by omega⟩ r)]
      calc (gramMat B' ⟨s, hs⟩ ⟨s, hs⟩ : ℚ)
          = ∑ r : Fin k, (B' ⟨s, hs⟩ r : ℚ) ^ 2 := by simp [gramMat, vdot, sq]
        _ ≤ ∑ r : Fin k, (2 * (B ⟨s, hs⟩ r : ℚ) ^ 2 + 2 * ((q : ℚ) * (B ⟨j, by omega⟩ r : ℚ)) ^ 2) :=
            Finset.sum_le_sum fun r _ => hrow r
        _ = 2 * (G ⟨s, hs⟩ ⟨s, hs⟩ : ℚ) + 2 * ((q : ℚ) ^ 2 * (G ⟨j, by omega⟩ ⟨j, by omega⟩ : ℚ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            have h1 : (∑ x : Fin k, (B ⟨s, hs⟩ x : ℚ) ^ 2) = (G ⟨s, hs⟩ ⟨s, hs⟩ : ℚ) := by
              simp [G, gramMat, vdot, sq]
            have h2 : (∑ x : Fin k, ((q : ℚ) * (B ⟨j, by omega⟩ x : ℚ)) ^ 2) =
                (q : ℚ) ^ 2 * (G ⟨j, by omega⟩ ⟨j, by omega⟩ : ℚ) := by
              rw [show (G ⟨j, by omega⟩ ⟨j, by omega⟩ : ℚ) = ∑ x : Fin k, (B ⟨j, by omega⟩ x : ℚ) ^ 2 by
                simp [G, gramMat, vdot, sq], Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ => by ring
            rw [h1, h2]
    have hG_ge : (2 ^ 37 : ℚ) ≤ (2 ^ (37 + 5 * (s - 1 - j)) : ℚ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hG_q : (G ⟨s, hs⟩ ⟨s, hs⟩ : ℚ) ≤ (2 ^ (37 + 5 * (s - 1 - j)) : ℚ) := by exact_mod_cast hGs_bd
    have hpow_step : 2 ^ (37 + 5 * (s - 1 - j)) * 16 ≤ 2 ^ (37 + 5 * (s - j)) := by
      have : (16 : Nat) = 2 ^ 4 := rfl
      rw [this, ← pow_add]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hQ : (gramMat B' ⟨s, hs⟩ ⟨s, hs⟩ : ℚ) ≤ ((2 ^ (37 + 5 * (s - j)) : Int) : ℚ) := by
      have hpsQ : ((2 ^ (37 + 5 * (s - 1 - j)) : ℚ) * 16) ≤ (2 ^ (37 + 5 * (s - j)) : ℚ) := by
        exact_mod_cast hpow_step
      have h36 : (2 ^ 37 : ℚ) = 2 * (2 ^ 36 : ℚ) := by norm_num
      push_cast
      linarith
    exact_mod_cast hQ
  refine ⟨hlam_bd j le_rfl, hDj1_pos, hDj1_le, hq_bd, hBs_bd, hBj_bd, hqBj_bd, ?_, ?_, hG'_le⟩
  · intro m hm
    have h1 := hlam_bd m hm.le
    have hjm : |bLam G j m| ≤ 2 ^ 71 := by
      have hr := hred j m hm hj
      have hd := hDbd (m + 1) (by omega)
      have hle : 2 * |bLam G j m| ≤ 2 ^ 72 := by
        calc 2 * |bLam G j m| = |2 * bLam G j m| := by rw [abs_mul]; norm_num
          _ ≤ bD G (m + 1) := hr
          _ ≤ 2 ^ (36 * (m + 1)) := hd
          _ ≤ 2 ^ 72 := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    have h2 : |q * bLam G j m| < 2 ^ 132 := by
      rw [abs_mul]; nlinarith [abs_nonneg q, abs_nonneg (bLam G j m)]
    have h3 : |bLam G s m - q * bLam G j m| < 2 ^ 134 := by
      have := abs_sub (bLam G s m) (q * bLam G j m); omega
    exact ⟨h1, h2, h3⟩
  · have hqD : |q * bD G (j + 1)| < 2 ^ 166 := by
      rw [abs_mul, abs_of_pos hDj1_pos]; nlinarith [abs_nonneg q]
    have := abs_sub (bLam G s j) (q * bD G (j + 1)); have := hlam_bd j le_rfl; omega

/-- After `sr_loop` finishes row `s`, `G s s ≤ (7/4) * 2^36 ≤ 2^37` is restored! -/
theorem sr_done_diag_le_2p37 {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk : 2 ≤ k ∧ k ≤ 4) {s : Nat} (hs : s < k)
    (hgs : ∀ l < k, gsNorm (gramMat B) l ≤ (2 ^ 36 : ℚ))
    (hred : ∀ m < s, |2 * bLam (gramMat B) s m| ≤ bD (gramMat B) (m + 1)) :
    gramMat B ⟨s, hs⟩ ⟨s, hs⟩ ≤ 2 ^ 37 := by
  let G := gramMat B
  have hS : ∀ a b, G a b = G b a := fun a b => by simp [G, gramMat, vdot, mul_comm]
  have hpos : ∀ m ≤ k, 0 < bD G m := fun m hm => bD_pos B hdet ⟨by omega, hk.2⟩ hm
  have hns_nn : ∀ l < k, (0 : ℚ) ≤ gsNorm G l := fun l hl =>
    div_nonneg (by exact_mod_cast (hpos (l + 1) (by omega)).le) (by exact_mod_cast (hpos l (by omega)).le)
  have hd := diag_gs_eq G hS (fun m hm => hpos (m + 1) (by omega)) ⟨by omega, hk.2⟩ ⟨s, hs⟩
  have hsum : (∑ m ∈ Finset.univ.filter (fun m : Fin k => m.val < s), gsMu G s m.val ^ 2 * gsNorm G m.val) ≤
      (3 / 4 : ℚ) * 2 ^ 36 := by
    calc _ ≤ ∑ _m ∈ Finset.univ.filter (fun m : Fin k => m.val < s), ((1 / 4 : ℚ) * 2 ^ 36) :=
        Finset.sum_le_sum fun m hm => by
          have hms : m.val < s := (Finset.mem_filter.mp hm).2
          have hd1 : (0 : ℚ) < bD G (m.val + 1) := by exact_mod_cast hpos (m.val + 1) (by omega)
          have hQ : 2 * |(bLam G s m.val : ℚ)| ≤ bD G (m.val + 1) := by
            exact_mod_cast (show 2 * |bLam G s m.val| ≤ bD G (m.val + 1) by simpa [abs_mul] using hred m.val hms)
          have hmu : |gsMu G s m.val| ≤ 1 / 2 := by
            unfold gsMu; rw [abs_div, abs_of_pos hd1, div_le_div_iff₀ hd1 (by norm_num : (0 : ℚ) < 2)]; linarith
          have hmu2 : gsMu G s m.val ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs (gsMu G s m.val), abs_nonneg (gsMu G s m.val)]
          nlinarith [hgs m.val m.isLt, hns_nn m.val m.isLt]
      _ = ((Finset.univ.filter (fun m : Fin k => m.val < s)).card : ℚ) * ((1 / 4 : ℚ) * 2 ^ 36) := by simp
      _ ≤ (3 : ℚ) * ((1 / 4 : ℚ) * 2 ^ 36) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hc : (Finset.univ.filter (fun m : Fin k => m.val < s)).card ≤ 3 := by
            calc _ ≤ (Finset.range s).card := Finset.card_le_card_of_injOn Fin.val
                  (fun m hm => Finset.mem_range.mpr (Finset.mem_filter.mp hm).2) (fun _ _ _ _ h => Fin.ext h)
              _ = s := Finset.card_range s
              _ ≤ 3 := by omega
          exact_mod_cast hc
      _ = (3 / 4 : ℚ) * 2 ^ 36 := by ring
  have hQ : (G ⟨s, hs⟩ ⟨s, hs⟩ : ℚ) ≤ (2 ^ 37 : ℚ) := by linarith [hgs s hs]
  exact_mod_cast hQ

-- Local one-line `execInstrBr` projections (avoid `whnf` / `rfl` across deep `let` chains).
private theorem gr_addi_eq {s : State} {rd rs : Reg} {imm : BitVec 12} (h : rd ≠ .x0) :
    (execInstrBr s (.ADDI rd rs imm)).getReg rd = s.getReg rs + signExtend12 imm := gr_pc_eq h
private theorem gr_addi_ne {s : State} {rd rs r : Reg} {imm : BitVec 12} (h : rd ≠ r) :
    (execInstrBr s (.ADDI rd rs imm)).getReg r = s.getReg r := gr_pc_ne h
private theorem gr_slli_eq {s : State} {rd rs : Reg} {sh : BitVec 6} (h : rd ≠ .x0) :
    (execInstrBr s (.SLLI rd rs sh)).getReg rd = s.getReg rs <<< sh.toNat := gr_pc_eq h
private theorem gr_slli_ne {s : State} {rd rs r : Reg} {sh : BitVec 6} (h : rd ≠ r) :
    (execInstrBr s (.SLLI rd rs sh)).getReg r = s.getReg r := gr_pc_ne h
private theorem gr_mul_eq {s : State} {rd rs1 rs2 : Reg} (h : rd ≠ .x0) :
    (execInstrBr s (.MUL rd rs1 rs2)).getReg rd = s.getReg rs1 * s.getReg rs2 := gr_pc_eq h
private theorem gr_mul_ne {s : State} {rd rs1 rs2 r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.MUL rd rs1 rs2)).getReg r = s.getReg r := gr_pc_ne h
private theorem gr_add_eq {s : State} {rd rs1 rs2 : Reg} (h : rd ≠ .x0) :
    (execInstrBr s (.ADD rd rs1 rs2)).getReg rd = s.getReg rs1 + s.getReg rs2 := gr_pc_eq h
private theorem gr_add_ne {s : State} {rd rs1 rs2 r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.ADD rd rs1 rs2)).getReg r = s.getReg r := gr_pc_ne h
private theorem gr_ld_ne {s : State} {rd rs1 r : Reg} {off : BitVec 12} (h : rd ≠ r) :
    (execInstrBr s (.LD rd rs1 off)).getReg r = s.getReg r := gr_pc_ne h
private theorem gr_sd {s : State} {rs1 rs2 r : Reg} {off : BitVec 12} :
    (execInstrBr s (.SD rs1 rs2 off)).getReg r = s.getReg r := rfl
private theorem gr_jal_ne {s : State} {rd r : Reg} {imm : BitVec 21} (h : rd ≠ r) :
    (execInstrBr s (.JAL rd imm)).getReg r = s.getReg r := gr_pc_ne h
private theorem gr_bge {s : State} {rs1 rs2 r : Reg} {imm : BitVec 13} :
    (execInstrBr s (.BGE rs1 rs2 imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; split_ifs <;> rfl
private theorem gr_bne {s : State} {rs1 rs2 r : Reg} {imm : BitVec 13} :
    (execInstrBr s (.BNE rs1 rs2 imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; split_ifs <;> rfl
private theorem mem_addi {s : State} {rd rs : Reg} {imm : BitVec 12} :
    (execInstrBr s (.ADDI rd rs imm)).mem = s.mem := by cases rd <;> rfl
private theorem mem_slli {s : State} {rd rs : Reg} {sh : BitVec 6} :
    (execInstrBr s (.SLLI rd rs sh)).mem = s.mem := by cases rd <;> rfl
private theorem mem_mul {s : State} {rd rs1 rs2 : Reg} :
    (execInstrBr s (.MUL rd rs1 rs2)).mem = s.mem := by cases rd <;> rfl
private theorem mem_add {s : State} {rd rs1 rs2 : Reg} :
    (execInstrBr s (.ADD rd rs1 rs2)).mem = s.mem := by cases rd <;> rfl
private theorem mem_ld {s : State} {rd rs1 : Reg} {off : BitVec 12} :
    (execInstrBr s (.LD rd rs1 off)).mem = s.mem := by cases rd <;> rfl
private theorem mem_jal {s : State} {rd : Reg} {imm : BitVec 21} :
    (execInstrBr s (.JAL rd imm)).mem = s.mem := by cases rd <;> rfl
private theorem pc_jal {s : State} {rd : Reg} {imm : BitVec 21} :
    (execInstrBr s (.JAL rd imm)).pc = s.pc + signExtend21 imm := by
  dsimp only [execInstrBr]; cases rd <;> rfl
private theorem mem_bge {s : State} {rs1 rs2 : Reg} {imm : BitVec 13} :
    (execInstrBr s (.BGE rs1 rs2 imm)).mem = s.mem := by
  dsimp only [execInstrBr]; split_ifs <;> rfl
private theorem mem_bne {s : State} {rs1 rs2 : Reg} {imm : BitVec 13} :
    (execInstrBr s (.BNE rs1 rs2 imm)).mem = s.mem := by
  dsimp only [execInstrBr]; split_ifs <;> rfl
private theorem rdW_mem_eq {s s' : State} (h : s'.mem = s.mem) (a : Nat) : rdW s' a = rdW s a := by
  simp [rdW, MachineState.getMem, h]

/-- Prologue and in-place transpose (`idx = 0..24`, ≤ 150 steps/cycles). -/
theorem run_transpose {regions : MemoryRegions} {p k sb : Nat} {basis : Basis k}
    (s : State) (hk : 1 ≤ k ∧ k ≤ 4) (hkp : k ≤ p) (hp : p ≤ 4)
    (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (hpc : s.pc = BitVec.ofNat 64 4096)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 DIMENSION_INPUT_BASE)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (outBase p k))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 k)
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 sb)
    (hB0 : HasB s k (fun i j => basis i j)) :
    ∃ s', GuardedRunsLe regions image s s' 150 150 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * 25) ∧
      s'.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧
      s'.getReg .x24 = BitVec.ofNat 64 BBase ∧
      s'.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧
      s'.getReg .x26 = BitVec.ofNat 64 k ∧
      s'.getReg .x27 = BitVec.ofNat 64 sb ∧
      HasB s' k (fun i j => basis j i) := by
  have hsbl := hsb.hi
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have hB_hi : BBase + 8 * (k * k) ≤ outBase p k := by
    unfold BBase outBase riscvDimensionOutputBase inputBytes
    rw [iw]; omega
  have hB_mem : BBase + 8 * (k * k) ≤ MEMORY_BYTES := by
    have hk_sq : k * k ≤ 16 := Nat.mul_le_mul hk.2 hk.2
    unfold BBase DIMENSION_INPUT_BASE MEMORY_BYTES; omega
  have hB_mod : BBase % 8 = 0 := by unfold BBase DIMENSION_INPUT_BASE; decide
  let s1 := execInstrBr s (.ADDI .x24 .x10 8)
  let s2 := execInstrBr s1 (.ADDI .x25 .x11 0)
  let s3 := execInstrBr s2 (.ADDI .x26 .x12 0)
  let s4 := execInstrBr s3 (.ADDI .x27 .x15 0)
  let s5 := execInstrBr s4 (.SLLI .x23 .x26 3)
  let s6 := execInstrBr s5 (.ADDI .x5 .x0 0)
  have p0 : s.pc = BitVec.ofNat 64 (4096 + 4 * 0) := hpc
  have p1 := b_pc_adv s 0 p0; have p2 := b_pc_adv s1 1 p1; have p3 := b_pc_adv s2 2 p2
  have p4 := b_pc_adv s3 3 p3; have p5 := b_pc_adv s4 4 p4; have p6 := b_pc_adv s5 5 p5
  have r_pre := (((((b_pure (regions := regions) s 0 _ (by decide) p0 dec_0).thenDo
    (b_pure (regions := regions) s1 1 _ (by decide) p1 dec_1)).thenDo
    (b_pure (regions := regions) s2 2 _ (by decide) p2 dec_2)).thenDo
    (b_pure (regions := regions) s3 3 _ (by decide) p3 dec_3)).thenDo
    (b_pure (regions := regions) s4 4 _ (by decide) p4 dec_4)).thenDo
    (b_pure (regions := regions) s5 5 _ (by decide) p5 dec_5)
  have hs1_24 : s1.getReg .x24 = BitVec.ofNat 64 BBase := by
    rw [gr_addi_eq (by decide), ha0, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl,
      bv64_add_off DIMENSION_INPUT_BASE 8 (by unfold DIMENSION_INPUT_BASE; omega) (by decide)]; rfl
  have hs2_25 : s2.getReg .x25 = BitVec.ofNat 64 (outBase p k) := by
    rw [gr_addi_eq (by decide), gr_addi_ne (by decide), ha1,
      show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp
  have hs3_26 : s3.getReg .x26 = BitVec.ofNat 64 k := by
    rw [gr_addi_eq (by decide), gr_addi_ne (by decide), gr_addi_ne (by decide), ha2,
      show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp
  have hs4_27 : s4.getReg .x27 = BitVec.ofNat 64 sb := by
    rw [gr_addi_eq (by decide), gr_addi_ne (by decide), gr_addi_ne (by decide), gr_addi_ne (by decide), ha5,
      show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp
  have hs4_26 : s4.getReg .x26 = BitVec.ofNat 64 k := by rw [gr_addi_ne (by decide), hs3_26]
  have hs5_23 : s5.getReg .x23 = BitVec.ofNat 64 (8 * k) := by
    rw [gr_slli_eq (by decide), hs4_26, show (3 : BitVec 6).toNat = 3 by decide, bv64_slli k 3 (by decide)]
    congr 1; omega
  have hs6_24 : s6.getReg .x24 = BitVec.ofNat 64 BBase := by
    rw [gr_addi_ne (by decide), gr_slli_ne (by decide), gr_addi_ne (by decide),
      gr_addi_ne (by decide), gr_addi_ne (by decide), hs1_24]
  have hs6_25 : s6.getReg .x25 = BitVec.ofNat 64 (outBase p k) := by
    rw [gr_addi_ne (by decide), gr_slli_ne (by decide), gr_addi_ne (by decide),
      gr_addi_ne (by decide), hs2_25]
  have hs6_26 : s6.getReg .x26 = BitVec.ofNat 64 k := by
    rw [gr_addi_ne (by decide), gr_slli_ne (by decide), hs4_26]
  have hs6_27 : s6.getReg .x27 = BitVec.ofNat 64 sb := by
    rw [gr_addi_ne (by decide), gr_slli_ne (by decide), hs4_27]
  have hs6_23 : s6.getReg .x23 = BitVec.ofNat 64 (8 * k) := by
    rw [gr_addi_ne (by decide), hs5_23]
  have hs6_5 : s6.getReg .x5 = BitVec.ofNat 64 0 := by
    rw [gr_addi_eq (by decide), show s5.getReg .x0 = 0#64 by simp [MachineState.getReg],
      show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp
  let trPred (i j : Nat) (st : State) : Prop :=
    ∀ a b : Fin k, (rdW st (bAddr k a.val b.val)).toInt =
      if min a.val b.val < i ∨ (min a.val b.val = i ∧ max a.val b.val < j) then basis b a else basis a b
  have hinner : ∀ (rem j i : Nat) (st : State),
      k - j = rem → i < k → i + 1 ≤ j → j ≤ k →
      st.pc = BitVec.ofNat 64 (4096 + 4 * 8) →
      st.getReg .x5 = BitVec.ofNat 64 i → st.getReg .x6 = BitVec.ofNat 64 j →
      st.getReg .x23 = BitVec.ofNat 64 (8 * k) → st.getReg .x24 = BitVec.ofNat 64 BBase →
      st.getReg .x25 = BitVec.ofNat 64 (outBase p k) → st.getReg .x26 = BitVec.ofNat 64 k →
      st.getReg .x27 = BitVec.ofNat 64 sb →
      trPred i j st →
      ∃ st', GuardedRunsLe regions image st st' (rem * 15 + 1) (rem * 17 + 1) ∧
        st'.pc = BitVec.ofNat 64 (4096 + 4 * 23) ∧
        st'.getReg .x5 = BitVec.ofNat 64 i ∧
        st'.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧ st'.getReg .x24 = BitVec.ofNat 64 BBase ∧
        st'.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧ st'.getReg .x26 = BitVec.ofNat 64 k ∧
        st'.getReg .x27 = BitVec.ofNat 64 sb ∧
        trPred (i + 1) (i + 2) st' := by
    intro rem
    induction rem with
    | zero =>
      intro j i st hrem hik hij hjk hpc' h5 h6 h23 h24 h25 h26 h27 hp
      have hj_eq : j = k := by omega
      subst hj_eq
      let st1 := execInstrBr st (.BGE .x6 .x26 60)
      have hge : ¬((st.getReg .x6).toInt < (st.getReg .x26).toInt) := by
        rw [h6, h26]; simp [BitVec.toInt_ofNat]
      have hp1 : st1.pc = BitVec.ofNat 64 (4096 + 4 * 23) := by
        dsimp [st1, execInstrBr]
        rw [if_pos (by simp only [BitVec.slt, decide_eq_true_eq]; exact hge), hpc',
          show signExtend13 (60#13) = BitVec.ofNat 64 60 by decide, ← BitVec.ofNat_add]; rfl
      refine ⟨st1, (GuardedRunsLe.of_exact (b_pure (regions := regions) st 8 _ (by decide) hpc' dec_8)).mono
        (by omega) (by simp [instructionCycles]), hp1,
        (gr_bge.trans h5), (gr_bge.trans h23), (gr_bge.trans h24), (gr_bge.trans h25),
        (gr_bge.trans h26), (gr_bge.trans h27), fun a b => ?_⟩
      rw [rdW_mem_eq mem_bge, hp a b]
      by_cases hab : a = b
      · subst hab; simp
      · have hiff : (min a.val b.val < i ∨ min a.val b.val = i ∧ max a.val b.val < j) ↔
            (min a.val b.val < i + 1 ∨ min a.val b.val = i + 1 ∧ max a.val b.val < i + 2) := by
          have ha := a.isLt; have hb := b.isLt; have hne : a.val ≠ b.val := fun e => hab (Fin.ext e); omega
        by_cases hcond : min a.val b.val < i ∨ min a.val b.val = i ∧ max a.val b.val < j
        · rw [if_pos hcond, if_pos (hiff.mp hcond)]
        · rw [if_neg hcond, if_neg (fun h => hcond (hiff.mpr h))]
    | succ m ih =>
      intro j i st hrem hik hij hjk hpc' h5 h6 h23 h24 h25 h26 h27 hp
      have hjlt : j < k := by omega
      let a1 := execInstrBr st (.BGE .x6 .x26 60)
      have hslt : (st.getReg .x6).slt (st.getReg .x26) = true := by
        rw [h6, h26]; simp only [BitVec.slt, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
        have hk4 : k ≤ 4 := hk.2; omega
      have pa1 : a1.pc = BitVec.ofNat 64 (4096 + 4 * 9) := by
        dsimp [a1, execInstrBr]; rw [hslt]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact b_pc_adv st 8 hpc'
      let a2 := execInstrBr a1 (.MUL .x7 .x5 .x23)
      let a3 := execInstrBr a2 (.SLLI .x28 .x6 3)
      let a4 := execInstrBr a3 (.ADD .x7 .x7 .x28)
      let a5 := execInstrBr a4 (.ADD .x7 .x24 .x7)
      let a6 := execInstrBr a5 (.MUL .x28 .x6 .x23)
      let a7 := execInstrBr a6 (.SLLI .x29 .x5 3)
      let a8 := execInstrBr a7 (.ADD .x28 .x28 .x29)
      let a9 := execInstrBr a8 (.ADD .x28 .x24 .x28)
      let a10 := execInstrBr a9 (.LD .x29 .x7 0)
      let a11 := execInstrBr a10 (.LD .x30 .x28 0)
      let a12 := execInstrBr a11 (.SD .x7 .x30 0)
      let a13 := execInstrBr a12 (.SD .x28 .x29 0)
      let a14 := execInstrBr a13 (.ADDI .x6 .x6 1)
      let a15 := execInstrBr a14 (.JAL .x0 2097096)
      have pa2 := b_pc_adv a1 9 pa1; have pa3 := b_pc_adv a2 10 pa2; have pa4 := b_pc_adv a3 11 pa3
      have pa5 := b_pc_adv a4 12 pa4; have pa6 := b_pc_adv a5 13 pa5; have pa7 := b_pc_adv a6 14 pa6
      have pa8 := b_pc_adv a7 15 pa7; have pa9 := b_pc_adv a8 16 pa8; have pa10 := b_pc_adv a9 17 pa9
      have pa11 := b_pc_adv a10 18 pa10; have pa12 := b_pc_adv a11 19 pa11; have pa13 := b_pc_adv a12 20 pa12
      have pa14 := b_pc_adv a13 21 pa13
      have ha1_5 : a1.getReg .x5 = BitVec.ofNat 64 i := gr_bge.trans h5
      have ha1_6 : a1.getReg .x6 = BitVec.ofNat 64 j := gr_bge.trans h6
      have ha1_23 : a1.getReg .x23 = BitVec.ofNat 64 (8 * k) := gr_bge.trans h23
      have ha1_24 : a1.getReg .x24 = BitVec.ofNat 64 BBase := gr_bge.trans h24
      have ha2_7 : a2.getReg .x7 = BitVec.ofNat 64 (i * (8 * k)) := by
        rw [gr_mul_eq (by decide), ha1_5, ha1_23, bv64_mul_nat]
      have ha3_28 : a3.getReg .x28 = BitVec.ofNat 64 (j * 8) := by
        rw [gr_slli_eq (by decide), gr_mul_ne (by decide), ha1_6,
          show (3 : BitVec 6).toNat = 3 by decide, bv64_slli j 3 (by decide)]; rfl
      have ha4_7 : a4.getReg .x7 = BitVec.ofNat 64 (i * (8 * k) + j * 8) := by
        rw [gr_add_eq (by decide), gr_slli_ne (by decide), ha2_7, ha3_28, bv64_add_nat]
      have ha4_24 : a4.getReg .x24 = BitVec.ofNat 64 BBase :=
        (gr_add_ne (by decide)).trans ((gr_slli_ne (by decide)).trans ((gr_mul_ne (by decide)).trans ha1_24))
      have ha5_7 : a5.getReg .x7 = BitVec.ofNat 64 (bAddr k i j) := by
        rw [gr_add_eq (by decide), ha4_24, ha4_7, bv64_add_nat]; unfold bAddr; congr 1; ring
      have ha5_6 : a5.getReg .x6 = BitVec.ofNat 64 j :=
        (gr_add_ne (by decide)).trans ((gr_add_ne (by decide)).trans ((gr_slli_ne (by decide)).trans ((gr_mul_ne (by decide)).trans ha1_6)))
      have ha5_23 : a5.getReg .x23 = BitVec.ofNat 64 (8 * k) :=
        (gr_add_ne (by decide)).trans ((gr_add_ne (by decide)).trans ((gr_slli_ne (by decide)).trans ((gr_mul_ne (by decide)).trans ha1_23)))
      have ha5_5 : a5.getReg .x5 = BitVec.ofNat 64 i :=
        (gr_add_ne (by decide)).trans ((gr_add_ne (by decide)).trans ((gr_slli_ne (by decide)).trans ((gr_mul_ne (by decide)).trans ha1_5)))
      have ha5_24 : a5.getReg .x24 = BitVec.ofNat 64 BBase := (gr_add_ne (by decide)).trans ha4_24
      have ha6_28 : a6.getReg .x28 = BitVec.ofNat 64 (j * (8 * k)) := by
        rw [gr_mul_eq (by decide), ha5_6, ha5_23, bv64_mul_nat]
      have ha7_29 : a7.getReg .x29 = BitVec.ofNat 64 (i * 8) := by
        rw [gr_slli_eq (by decide), gr_mul_ne (by decide), ha5_5,
          show (3 : BitVec 6).toNat = 3 by decide, bv64_slli i 3 (by decide)]; rfl
      have ha8_28 : a8.getReg .x28 = BitVec.ofNat 64 (j * (8 * k) + i * 8) := by
        rw [gr_add_eq (by decide), gr_slli_ne (by decide), ha6_28, ha7_29, bv64_add_nat]
      have ha8_24 : a8.getReg .x24 = BitVec.ofNat 64 BBase :=
        (gr_add_ne (by decide)).trans ((gr_slli_ne (by decide)).trans ((gr_mul_ne (by decide)).trans ha5_24))
      have ha9_28 : a9.getReg .x28 = BitVec.ofNat 64 (bAddr k j i) := by
        rw [gr_add_eq (by decide), ha8_24, ha8_28, bv64_add_nat]; unfold bAddr; congr 1; ring
      have ha9_7 : a9.getReg .x7 = BitVec.ofNat 64 (bAddr k i j) :=
        (gr_add_ne (by decide)).trans ((gr_add_ne (by decide)).trans ((gr_slli_ne (by decide)).trans ((gr_mul_ne (by decide)).trans ha5_7)))
      have hij_idx : k * i + j < k * k := by nlinarith
      have hji_idx : k * j + i < k * k := by nlinarith
      have ha12_addr : a9.getReg .x7 + signExtend12 0 = BitVec.ofNat 64 (bAddr k i j) := by
        rw [ha9_7, show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp
      have ha10_28 : a10.getReg .x28 = BitVec.ofNat 64 (bAddr k j i) := (gr_ld_ne (by decide)).trans ha9_28
      have ha13_addr : a10.getReg .x28 + signExtend12 0 = BitVec.ofNat 64 (bAddr k j i) := by
        rw [ha10_28, show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp
      have ha11_7 : a11.getReg .x7 = BitVec.ofNat 64 (bAddr k i j) :=
        (gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans ha9_7)
      have ha11_addr : a11.getReg .x7 + signExtend12 0 = BitVec.ofNat 64 (bAddr k i j) := by
        rw [ha11_7, show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp
      have ha12_28 : a12.getReg .x28 = BitVec.ofNat 64 (bAddr k j i) :=
        gr_sd.trans ((gr_ld_ne (by decide)).trans ha10_28)
      have ha12_addr' : a12.getReg .x28 + signExtend12 0 = BitVec.ofNat 64 (bAddr k j i) := by
        rw [ha12_28, show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp
      have r_it := ((((((((((((((b_pure (regions := regions) st 8 _ (by decide) hpc' dec_8).thenDo
        (b_pure (regions := regions) a1 9 _ (by decide) pa1 dec_9)).thenDo
        (b_pure (regions := regions) a2 10 _ (by decide) pa2 dec_10)).thenDo
        (b_pure (regions := regions) a3 11 _ (by decide) pa3 dec_11)).thenDo
        (b_pure (regions := regions) a4 12 _ (by decide) pa4 dec_12)).thenDo
        (b_pure (regions := regions) a5 13 _ (by decide) pa5 dec_13)).thenDo
        (b_pure (regions := regions) a6 14 _ (by decide) pa6 dec_14)).thenDo
        (b_pure (regions := regions) a7 15 _ (by decide) pa7 dec_15)).thenDo
        (b_pure (regions := regions) a8 16 _ (by decide) pa8 dec_16)).thenDo
        (GuardedRuns.step_ld (regions := regions) (by decide) pa9 dec_17 ha12_addr
          (by unfold bAddr; omega) (by unfold bAddr; omega) (hperm.b_r i hik j hjlt))).thenDo
        (GuardedRuns.step_ld (regions := regions) (by decide) pa10 dec_18 ha13_addr
          (by unfold bAddr; omega) (by unfold bAddr; omega) (hperm.b_r j hjlt i hik))).thenDo
        (GuardedRuns.step_sd (regions := regions) (by decide) pa11 dec_19 ha11_addr
          (by unfold bAddr; omega) (by unfold bAddr; omega) (hperm.b_w i hik j hjlt))).thenDo
        (GuardedRuns.step_sd (regions := regions) (by decide) pa12 dec_20 ha12_addr'
          (by unfold bAddr; omega) (by unfold bAddr; omega) (hperm.b_w j hjlt i hik))).thenDo
        (b_pure (regions := regions) a13 21 _ (by decide) pa13 dec_21)).thenDo
        (b_pure (regions := regions) a14 22 _ (by decide) pa14 dec_22)
      have pa15 : a15.pc = BitVec.ofNat 64 (4096 + 4 * 8) := by
        have h14pc : a14.pc = BitVec.ofNat 64 (4096 + 4 * 22) := pa14
        rw [pc_jal, h14pc, show signExtend21 (2097096 : BitVec 21) = BitVec.ofInt 64 (-56) by decide]
        decide
      have hne_addr : bAddr k i j ≠ bAddr k j i := by
        unfold bAddr; intro h; have : k * i + j = k * j + i := by omega
        nlinarith
      have hmem9 : a9.mem = st.mem :=
        mem_add.trans (mem_add.trans (mem_slli.trans (mem_mul.trans
          (mem_add.trans (mem_add.trans (mem_slli.trans (mem_mul.trans mem_bge)))))))
      have hmem11 : a11.mem = st.mem := mem_ld.trans (mem_ld.trans hmem9)
      have hmem15 : a15.mem = a13.mem := mem_jal.trans mem_addi
      have htp : trPred i (j + 1) a15 := by
        intro a b
        have hidx_ab : k * a.val + b.val < k * k := by nlinarith [a.isLt, b.isLt]
        have hv29 : a10.getReg .x29 = rdW st (bAddr k i j) := by
          rw [b_ld_val a9 .x29 .x7 0 (bAddr k i j) ha12_addr (by decide), rdW_mem_eq hmem9]
        have hv30 : a11.getReg .x30 = rdW st (bAddr k j i) := by
          rw [b_ld_val a10 .x30 .x28 0 (bAddr k j i) ha13_addr (by decide), rdW_mem_eq (mem_ld.trans hmem9)]
        have ha12_29 : a12.getReg .x29 = rdW st (bAddr k i j) :=
          gr_sd.trans ((gr_ld_ne (by decide)).trans hv29)
        have hmem_lt : MEMORY_BYTES = 2 ^ 64 := rfl
        rw [rdW_mem_eq hmem15,
          rdW_exec_sd a12 .x28 .x29 0 (bAddr k j i) _ ha12_addr' (by unfold bAddr; omega) (by unfold bAddr; omega),
          rdW_exec_sd a11 .x7 .x30 0 (bAddr k i j) _ ha11_addr (by unfold bAddr; omega) (by unfold bAddr; omega)]
        rw [ha12_29, hv30]
        by_cases hji : a.val = j ∧ b.val = i
        · have heq : bAddr k a.val b.val = bAddr k j i := by rw [hji.1, hji.2]
          rw [if_pos heq, hp ⟨i, hik⟩ ⟨j, hjlt⟩, if_neg (by dsimp; omega)]
          rw [if_pos (by omega)]
          have ha' : a = ⟨j, hjlt⟩ := Fin.ext hji.1; have hb' : b = ⟨i, hik⟩ := Fin.ext hji.2
          rw [ha', hb']
        · by_cases hij' : a.val = i ∧ b.val = j
          · have heq : bAddr k a.val b.val = bAddr k i j := by rw [hij'.1, hij'.2]
            rw [if_neg (by rw [heq]; exact hne_addr), if_pos heq, hp ⟨j, hjlt⟩ ⟨i, hik⟩, if_neg (by dsimp; omega)]
            rw [if_pos (by omega)]
            have ha' : a = ⟨i, hik⟩ := Fin.ext hij'.1; have hb' : b = ⟨j, hjlt⟩ := Fin.ext hij'.2
            rw [ha', hb']
          · have hne1 : bAddr k a.val b.val ≠ bAddr k j i := by
              unfold bAddr; intro h; have : k * a.val + b.val = k * j + i := by omega
              have hlt1 : k * a.val + b.val < k * k := hidx_ab
              have hb1 := a.isLt; have hb2 := b.isLt
              by_cases hc : a.val = j
              · subst hc; omega
              · rcases Nat.lt_or_gt_of_ne hc with hlt | hgt
                · have : k * (a.val + 1) ≤ k * j := Nat.mul_le_mul_left k hlt; rw [Nat.mul_succ] at this; omega
                · have : k * (j + 1) ≤ k * a.val := Nat.mul_le_mul_left k hgt; rw [Nat.mul_succ] at this; omega
            have hne2 : bAddr k a.val b.val ≠ bAddr k i j := by
              unfold bAddr; intro h; have : k * a.val + b.val = k * i + j := by omega
              have hb1 := a.isLt; have hb2 := b.isLt
              by_cases hc : a.val = i
              · subst hc; omega
              · rcases Nat.lt_or_gt_of_ne hc with hlt | hgt
                · have : k * (a.val + 1) ≤ k * i := Nat.mul_le_mul_left k hlt; rw [Nat.mul_succ] at this; omega
                · have : k * (i + 1) ≤ k * a.val := Nat.mul_le_mul_left k hgt; rw [Nat.mul_succ] at this; omega
            rw [if_neg hne1, if_neg hne2, rdW_mem_eq hmem11, hp a b]
            have hiff : (min a.val b.val < i ∨ min a.val b.val = i ∧ max a.val b.val < j) ↔
                (min a.val b.val < i ∨ min a.val b.val = i ∧ max a.val b.val < j + 1) := by
              have : ¬(min a.val b.val = i ∧ max a.val b.val = j) := by
                rintro ⟨hm, hM⟩
                by_cases hab : a.val ≤ b.val
                · exact hij' ⟨by omega, by omega⟩
                · exact hji ⟨by omega, by omega⟩
              omega
            by_cases hcond : min a.val b.val < i ∨ min a.val b.val = i ∧ max a.val b.val < j
            · rw [if_pos hcond, if_pos (hiff.mp hcond)]
            · rw [if_neg hcond, if_neg (fun h => hcond (hiff.mpr h))]
      have ha13_6 : a13.getReg .x6 = BitVec.ofNat 64 j :=
        gr_sd.trans (gr_sd.trans ((gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans
          ((gr_add_ne (by decide)).trans ((gr_add_ne (by decide)).trans ((gr_slli_ne (by decide)).trans ((gr_mul_ne (by decide)).trans ha5_6)))))))
      have ha15_6 : a15.getReg .x6 = BitVec.ofNat 64 (j + 1) := by
        rw [gr_jal_ne (by decide), gr_addi_eq (by decide), ha13_6,
          show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 by decide]; exact (BitVec.ofNat_add j 1).symm
      have ha15_5 : a15.getReg .x5 = BitVec.ofNat 64 i :=
        (gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans (gr_sd.trans (gr_sd.trans
          ((gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans ((gr_add_ne (by decide)).trans
            ((gr_add_ne (by decide)).trans ((gr_slli_ne (by decide)).trans ((gr_mul_ne (by decide)).trans ha5_5)))))))))
      have hpres : ∀ r : Reg, r ≠ .x0 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 →
          a15.getReg r = st.getReg r := fun r hr0 h6' h7' h28' h29' h30' =>
        (gr_jal_ne (Ne.symm hr0)).trans ((gr_addi_ne (Ne.symm h6')).trans (gr_sd.trans (gr_sd.trans
          ((gr_ld_ne (Ne.symm h30')).trans ((gr_ld_ne (Ne.symm h29')).trans ((gr_add_ne (Ne.symm h28')).trans
            ((gr_add_ne (Ne.symm h28')).trans ((gr_slli_ne (Ne.symm h29')).trans ((gr_mul_ne (Ne.symm h28')).trans
              ((gr_add_ne (Ne.symm h7')).trans ((gr_add_ne (Ne.symm h7')).trans ((gr_slli_ne (Ne.symm h28')).trans
                ((gr_mul_ne (Ne.symm h7')).trans gr_bge)))))))))))))
      obtain ⟨st', r_rest, pst', h5', h23', h24', h25', h26', h27', hpf⟩ :=
        ih (j + 1) i a15 (by omega) hik (by omega) (by omega) pa15 ha15_5 ha15_6
          ((hpres .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h23)
          ((hpres .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h24)
          ((hpres .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h25)
          ((hpres .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h26)
          ((hpres .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h27)
          htp
      exact ⟨st', ((GuardedRunsLe.of_exact r_it).thenDo r_rest).mono (by omega) (by simp only [instructionCycles]; omega),
        pst', h5', h23', h24', h25', h26', h27', hpf⟩
  have houter : ∀ (rem i : Nat) (st : State),
      k - i = rem → i ≤ k →
      st.pc = BitVec.ofNat 64 (4096 + 4 * 6) →
      st.getReg .x5 = BitVec.ofNat 64 i →
      st.getReg .x23 = BitVec.ofNat 64 (8 * k) → st.getReg .x24 = BitVec.ofNat 64 BBase →
      st.getReg .x25 = BitVec.ofNat 64 (outBase p k) → st.getReg .x26 = BitVec.ofNat 64 k →
      st.getReg .x27 = BitVec.ofNat 64 sb →
      trPred i (i + 1) st →
      ∃ st', GuardedRunsLe regions image st st' (rem * (rem - 1) / 2 * 15 + rem * 5 + 1) (rem * (rem - 1) / 2 * 17 + rem * 5 + 1) ∧
        st'.pc = BitVec.ofNat 64 (4096 + 4 * 25) ∧
        st'.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧ st'.getReg .x24 = BitVec.ofNat 64 BBase ∧
        st'.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧ st'.getReg .x26 = BitVec.ofNat 64 k ∧
        st'.getReg .x27 = BitVec.ofNat 64 sb ∧
        HasB st' k (fun a b => basis b a) := by
    intro rem
    induction rem with
    | zero =>
      intro i st hrem hik hpc' h5 h23 h24 h25 h26 h27 hp
      have hi_eq : i = k := by omega
      subst hi_eq
      let st1 := execInstrBr st (.BGE .x5 .x26 76)
      have hge : ¬((st.getReg .x5).toInt < (st.getReg .x26).toInt) := by
        rw [h5, h26]; simp [BitVec.toInt_ofNat]
      have hp1 : st1.pc = BitVec.ofNat 64 (4096 + 4 * 25) := by
        dsimp [st1, execInstrBr]
        rw [if_pos (by simp only [BitVec.slt, decide_eq_true_eq]; exact hge), hpc',
          show signExtend13 (76#13) = BitVec.ofNat 64 76 by decide, ← BitVec.ofNat_add]; rfl
      refine ⟨st1, (GuardedRunsLe.of_exact (b_pure (regions := regions) st 6 _ (by decide) hpc' dec_6)).mono
        (by omega) (by simp [instructionCycles]), hp1,
        (gr_bge.trans h23), (gr_bge.trans h24), (gr_bge.trans h25), (gr_bge.trans h26), (gr_bge.trans h27),
        fun a b => ?_⟩
      rw [rdW_mem_eq mem_bge, hp a b, if_pos (Or.inl (by omega))]
    | succ m ih =>
      intro i st hrem hik hpc' h5 h23 h24 h25 h26 h27 hp
      have hilt : i < k := by omega
      let a1 := execInstrBr st (.BGE .x5 .x26 76)
      have hslt : (st.getReg .x5).slt (st.getReg .x26) = true := by
        rw [h5, h26]; simp only [BitVec.slt, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
        have hk4 : k ≤ 4 := hk.2; omega
      have pa1 : a1.pc = BitVec.ofNat 64 (4096 + 4 * 7) := by
        dsimp [a1, execInstrBr]; rw [hslt]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact b_pc_adv st 6 hpc'
      let a2 := execInstrBr a1 (.ADDI .x6 .x5 1)
      have pa2 := b_pc_adv a1 7 pa1
      have r_hd := (b_pure (regions := regions) st 6 _ (by decide) hpc' dec_6).thenDo
        (b_pure (regions := regions) a1 7 _ (by decide) pa1 dec_7)
      have ha2_6 : a2.getReg .x6 = BitVec.ofNat 64 (i + 1) := by
        rw [gr_addi_eq (by decide), gr_bge, h5,
          show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 by decide]; exact (BitVec.ofNat_add i 1).symm
      have ha2_mem : a2.mem = st.mem := mem_addi.trans mem_bge
      obtain ⟨b0, r_in, pb0, hb0_5, hb0_23, hb0_24, hb0_25, hb0_26, hb0_27, hpb0⟩ :=
        hinner (k - (i + 1)) (i + 1) i a2 rfl hilt le_rfl (by omega) pa2
          ((gr_addi_ne (by decide)).trans (gr_bge.trans h5)) ha2_6
          ((gr_addi_ne (by decide)).trans (gr_bge.trans h23))
          ((gr_addi_ne (by decide)).trans (gr_bge.trans h24))
          ((gr_addi_ne (by decide)).trans (gr_bge.trans h25))
          ((gr_addi_ne (by decide)).trans (gr_bge.trans h26))
          ((gr_addi_ne (by decide)).trans (gr_bge.trans h27))
          (fun a b => by rw [rdW_mem_eq ha2_mem]; exact hp a b)
      let b1 := execInstrBr b0 (.ADDI .x5 .x5 1)
      let b2 := execInstrBr b1 (.JAL .x0 2097080)
      have pb1 := b_pc_adv b0 23 pb0
      have r_tl := (b_pure (regions := regions) b0 23 _ (by decide) pb0 dec_23).thenDo
        (b_pure (regions := regions) b1 24 _ (by decide) pb1 dec_24)
      have pb2 : b2.pc = BitVec.ofNat 64 (4096 + 4 * 6) := by
        have hb1pc : b1.pc = BitVec.ofNat 64 (4096 + 4 * 24) := pb1
        rw [pc_jal, hb1pc, show signExtend21 (2097080 : BitVec 21) = BitVec.ofInt 64 (-72) by decide]
        decide
      have hb2_5 : b2.getReg .x5 = BitVec.ofNat 64 (i + 1) := by
        rw [gr_jal_ne (by decide), gr_addi_eq (by decide), hb0_5,
          show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 by decide]; exact (BitVec.ofNat_add i 1).symm
      have hb2_mem : b2.mem = b0.mem := mem_jal.trans mem_addi
      obtain ⟨st', r_rest, pst', h23', h24', h25', h26', h27', hBf⟩ :=
        ih (i + 1) b2 (by omega) (by omega) pb2 hb2_5
          ((gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans hb0_23))
          ((gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans hb0_24))
          ((gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans hb0_25))
          ((gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans hb0_26))
          ((gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans hb0_27))
          (fun a b => by rw [rdW_mem_eq hb2_mem]; exact hpb0 a b)
      have htri : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
        cases m with
        | zero => simp
        | succ n =>
          have : (n + 1 + 1) * (n + 1) = (n + 1) * n + (n + 1) * 2 := by ring
          simp only [Nat.add_sub_cancel]; rw [this, Nat.add_mul_div_right _ _ (by decide)]
      exact ⟨st', ((((GuardedRunsLe.of_exact r_hd).thenDo r_in).thenDo (GuardedRunsLe.of_exact r_tl)).thenDo r_rest).mono
        (by rw [Nat.add_sub_cancel, htri]; omega) (by simp only [instructionCycles]; rw [Nat.add_sub_cancel, htri]; omega),
        pst', h23', h24', h25', h26', h27', hBf⟩
  have hs6_mem : s6.mem = s.mem := rfl
  obtain ⟨s', r_tr, ps', h23', h24', h25', h26', h27', hBf⟩ :=
    houter k 0 s6 (by omega) (by omega) p6 hs6_5 hs6_23 hs6_24 hs6_25 hs6_26 hs6_27
      (fun a b => by
        rw [rdW_mem_eq hs6_mem]
        by_cases hab : a = b
        · subst hab; simp [hB0 a a]
        · have hne : a.val ≠ b.val := fun e => hab (Fin.ext e)
          rw [if_neg (by omega)]; exact hB0 a b)
  have hk_tri : k * (k - 1) / 2 ≤ 6 := by
    have : ∀ n, n ≤ 4 → n * (n - 1) / 2 ≤ 6 := by decide
    exact this k hk.2
  exact ⟨s', ((GuardedRunsLe.of_exact r_pre).thenDo r_tr).mono (by omega) (by simp only [instructionCycles]; omega),
    ps', h23', h24', h25', h26', h27', hBf⟩

/-- `k = 1` fast path (`idx = 25..29` + `halt_ok` `idx = 370..372`). -/
theorem run_k1_fast {regions : MemoryRegions} {p sb : Nat} {B : Fin 1 → Fin 1 → Int}
    (s : State) (hp : 1 ≤ p ∧ p ≤ 4) (hsb : SbOk p 1 sb) (hperm : DimPerms p 1 regions)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 25))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 BBase)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (outBase p 1))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 1)
    (hB : HasB s 1 B) :
    ∃ s', GuardedRunsLe regions image s s' 8 8 ∧
      fetch image s' = some (.base .ECALL) ∧
      s'.getReg .x5 = 1#64 ∧ s'.getReg .x10 = 0#64 ∧
      (rdW s' (outAddr p 1 0)).toInt = B 0 0 := by
  have hsbl := hsb.hi
  have iw : inputLimbs p = 1 := by have hp4 : p ≤ 4 := hp.2; interval_cases p <;> decide
  have hout_lo : BBase + 8 ≤ outBase p 1 := by
    unfold BBase outBase riscvDimensionOutputBase inputBytes
    rw [iw]
  let s1 := execInstrBr s (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.BNE .x26 .x5 16)
  let s3 := execInstrBr s2 (.LD .x6 .x24 0)
  let s4 := execInstrBr s3 (.SD .x25 .x6 0)
  let s5 := execInstrBr s4 (.JAL .x0 1364)
  let s6 := execInstrBr s5 (.ADDI .x5 .x0 1)
  let s7 := execInstrBr s6 (.ADDI .x10 .x0 0)
  have p1 := b_pc_adv s 25 hpc
  have hs1_5 : s1.getReg .x5 = 1#64 := by
    rw [gr_addi_eq (by decide), show s.getReg .x0 = 0#64 by simp [MachineState.getReg],
      show signExtend12 (1 : BitVec 12) = 1#64 by decide]; decide
  have hs1_26 : s1.getReg .x26 = 1#64 := (gr_addi_ne (by decide)).trans hs10
  have heq : s1.getReg .x26 = s1.getReg .x5 := hs1_26.trans hs1_5.symm
  have p2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 27) := by
    dsimp [s2, execInstrBr]; rw [if_neg (by simp [heq])]; exact b_pc_adv s1 26 p1
  have p3 := b_pc_adv s2 27 p2; have p4 := b_pc_adv s3 28 p3
  have hs2_24 : s2.getReg .x24 = BitVec.ofNat 64 BBase := gr_bne.trans ((gr_addi_ne (by decide)).trans hs8)
  have hs3_25 : s3.getReg .x25 = BitVec.ofNat 64 (outBase p 1) :=
    (gr_ld_ne (by decide)).trans (gr_bne.trans ((gr_addi_ne (by decide)).trans hs9))
  have ha27 : s2.getReg .x24 + signExtend12 0 = BitVec.ofNat 64 (bAddr 1 0 0) := by
    rw [hs2_24, show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp [bAddr]
  have ha28 : s3.getReg .x25 + signExtend12 0 = BitVec.ofNat 64 (outAddr p 1 0) := by
    rw [hs3_25, show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp [outAddr]
  have p5 : s5.pc = BitVec.ofNat 64 (4096 + 4 * 370) := by
    have hs4pc : s4.pc = BitVec.ofNat 64 (4096 + 4 * 29) := p4
    rw [pc_jal, hs4pc, show signExtend21 (1364 : BitVec 21) = BitVec.ofNat 64 1364 by decide, ← BitVec.ofNat_add]
  have p6 := b_pc_adv s5 370 p5; have p7 := b_pc_adv s6 371 p6
  have hout_hi : outAddr p 1 0 + 8 ≤ MEMORY_BYTES := by
    unfold outAddr outBase riscvDimensionOutputBase inputBytes DIMENSION_INPUT_BASE MEMORY_BYTES; rw [iw]; omega
  have hout_mod : outAddr p 1 0 % 8 = 0 := by
    unfold outAddr outBase riscvDimensionOutputBase inputBytes DIMENSION_INPUT_BASE; rw [iw]
  have hb_hi : bAddr 1 0 0 + 8 ≤ MEMORY_BYTES := by
    unfold bAddr BBase DIMENSION_INPUT_BASE MEMORY_BYTES; omega
  have hb_mod : bAddr 1 0 0 % 8 = 0 := by unfold bAddr BBase DIMENSION_INPUT_BASE; decide
  have r := ((((((b_pure (regions := regions) s 25 _ (by decide) hpc dec_25).thenDo
    (b_pure (regions := regions) s1 26 _ (by decide) p1 dec_26)).thenDo
    (GuardedRuns.step_ld (regions := regions) (by decide) p2 dec_27 ha27 hb_hi hb_mod
      (hperm.b_r 0 (by decide) 0 (by decide)))).thenDo
    (GuardedRuns.step_sd (regions := regions) (by decide) p3 dec_28 ha28 hout_hi hout_mod
      (hperm.out_w 0 (by decide)))).thenDo
    (b_pure (regions := regions) s4 29 _ (by decide) p4 dec_29)).thenDo
    (b_pure (regions := regions) s5 370 _ (by decide) p5 dec_370)).thenDo
    (b_pure (regions := regions) s6 371 _ (by decide) p6 dec_371)
  have hs7_5 : s7.getReg .x5 = 1#64 := by
    rw [gr_addi_ne (by decide), gr_addi_eq (by decide), show s5.getReg .x0 = 0#64 by simp [MachineState.getReg],
      show signExtend12 (1 : BitVec 12) = 1#64 by decide]; decide
  have hs7_10 : s7.getReg .x10 = 0#64 := by
    rw [gr_addi_eq (by decide), show s6.getReg .x0 = 0#64 by simp [MachineState.getReg],
      show signExtend12 (0 : BitVec 12) = 0#64 by decide]; decide
  have hmem7 : s7.mem = s4.mem := mem_addi.trans (mem_addi.trans mem_jal)
  have hmem2 : s2.mem = s.mem := mem_bne.trans mem_addi
  refine ⟨s7, (GuardedRunsLe.of_exact r).mono (by omega) (by simp only [instructionCycles]; omega),
    fetch_of_code image s7 372 (.base .ECALL) (by decide) p7 dec_372,
    hs7_5, hs7_10, ?_⟩
  have hmem_eq : MEMORY_BYTES = 2 ^ 64 := rfl
  rw [rdW_mem_eq hmem7,
    rdW_exec_sd s3 .x25 .x6 0 (outAddr p 1 0) _ ha28 (by omega) (by omega),
    if_pos rfl, b_ld_val s2 .x6 .x24 0 (bAddr 1 0 0) ha27 (by decide), rdW_mem_eq hmem2]
  exact hB 0 0

end HermiteSVP.Dim4
