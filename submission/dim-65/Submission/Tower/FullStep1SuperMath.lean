import Submission.Tower.FullImage
import Submission.Tower.FullBridgeCommon
import Submission.Math.SuperlatticeStep1

/-!
# Step 1 Superlattice Matrix & GSO Algebra (`FullStep1SuperMath`)

Pure linear-algebra foundation for `FullStep1Math.lean` & `FullStep1Bridge.lean`:
1. **`steinitz_extend_super_rows`**: extends the `m` superlattice rows (`p * B_act[r]` for
   `r < m - 1`, `B_act[m-1] + ∑_{j<m-1} psi_j * B_act[j]` for `r = m - 1`) with `k - m` unit vectors.
2. **`prod_gsSqR_prefix_eq_of_psiInv`**: unimodular prefix determinant invariance under `PsiInv`.
3. **`bD_scale_prefix`**, **`gsSqQ_scale_prefix`**, **`bD_super_prefix`**, **`gsSqQ_super_last`**,
   and **`prod_gsSqR_super_prefix`** (`∏_{i<m} gsSqR B_sup i = p^{2(m-1)} ∏ gsSqR B_act i`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Submission.Tower

open scoped BigOperators
open Real
open HermiteSVP HermiteSVP.Gen HermiteSVP.FP
open Submission.Common Submission.Step0

-- =====================================================================
-- Section 3: Steinitz Unit-Row Extension & Prefix GSO Invariance
-- =====================================================================

private theorem linIndep_prefix_rows {k m : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hm : m ≤ k) :
    LinearIndependent ℚ (fun (r : Fin m) (c : Fin k) => (B ⟨r.val, by omega⟩ c : ℚ)) := by
  let BQ : Matrix (Fin k) (Fin k) ℚ := (Matrix.of B).map (Int.castRingHom ℚ)
  have hQ_det : BQ.det ≠ 0 := by
    rw [show BQ.det = (Int.castRingHom ℚ) (Matrix.of B).det from (RingHom.map_det _ _).symm]
    exact Int.cast_ne_zero.mpr hdet
  have hfull : LinearIndependent ℚ (fun (r : Fin k) => BQ r) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hQ_det
  exact hfull.comp (fun r : Fin m => ⟨r.val, by omega⟩) (fun _ _ h => Fin.ext (by
    have := congrArg (fun x : Fin k => x.val) h; exact this))

private theorem exists_unit_not_in_span {k : Nat} (v : Fin k → Fin k → ℚ) (r : Nat) (hr : r < k) :
    ∃ c : Fin k, (Pi.single c (1 : ℚ) : Fin k → ℚ) ∉
      Submodule.span ℚ (Set.range fun j : Fin r => v ⟨j.val, by omega⟩) := by
  by_contra hall
  push Not at hall
  set s : Set (Fin k → ℚ) := Set.range fun j : Fin r => v ⟨j.val, by omega⟩
  set W := Submodule.span ℚ s
  have htop : W = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x = ∑ c : Fin k, x c • (Pi.single c (1 : ℚ) : Fin k → ℚ) := by
      ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hx]
    exact Submodule.sum_mem W fun c _ => Submodule.smul_mem W (x c) (hall c)
  have hfin : W = Submodule.span ℚ ((Finset.univ.image fun j : Fin r => v ⟨j.val, by omega⟩) : Set (Fin k → ℚ)) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hle : Module.finrank ℚ W ≤ r := by
    rw [hfin]
    exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans (by rw [Finset.card_fin]))
  rw [htop, finrank_top, Module.finrank_fin_fun] at hle
  omega

/-- Extends the first `m` rows of the superlattice basis `B_sup` (`p * B_act[r]` for `r < m - 1`,
`B_act[m-1] + ∑_{j < m-1} psi(j) * B_act[j]` for `r = m - 1`) with `k - m` standard basis vectors
`e_c` to a full-rank `k × k` integer matrix `B_sup` (whose trailing GSO norms squared are `≤ 1`). -/
theorem steinitz_extend_super_rows {k m p : Nat} {B_act : Fin k → Fin k → Int}
    (hdet : (Matrix.of B_act).det ≠ 0) (hm1 : 1 ≤ m) (hm : m ≤ k) (hp : 0 < p) (psi : Nat → Nat) :
    ∃ B_sup : Fin k → Fin k → Int,
      (Matrix.of B_sup).det ≠ 0 ∧
      (∀ r (hr : r < m - 1) c, B_sup ⟨r, by omega⟩ c = (p : Int) * B_act ⟨r, by omega⟩ c) ∧
      (∀ c, B_sup ⟨m - 1, by omega⟩ c =
        B_act ⟨m - 1, by omega⟩ c +
        ∑ j : Fin (m - 1), (psi j.val : Int) * B_act ⟨j.val, by omega⟩ c) ∧
      (∀ r (hr : r < k), m ≤ r → ∃ c0 : Fin k, B_sup ⟨r, hr⟩ = Pi.single c0 1) := by
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  let prefRow : Fin m → Fin k → Int := fun r c =>
    if r.val < m - 1 then (p : Int) * B_act ⟨r.val, by omega⟩ c
    else B_act ⟨m - 1, by omega⟩ c + ∑ j : Fin (m - 1), (psi j.val : Int) * B_act ⟨j.val, by omega⟩ c
  have hStep : ∀ d, m + d ≤ k →
      ∃ rows : Fin (m + d) → Fin k → Int,
        LinearIndependent ℚ (fun r c => (rows r c : ℚ)) ∧
        (∀ r (hr : r < m) c, rows ⟨r, by omega⟩ c = prefRow ⟨r, hr⟩ c) ∧
        (∀ r (hr : r < m + d), m ≤ r → ∃ c0 : Fin k, rows ⟨r, hr⟩ = Pi.single c0 1) := by
    intro d; induction d with
    | zero =>
      intro hmk
      refine ⟨fun r c => prefRow ⟨r.val, by omega⟩ c, ?_, fun _ _ _ => rfl, fun _ h1 h2 => by omega⟩
      have hli := linIndep_prefix_rows hdet (by omega : m ≤ k)
      rw [Fintype.linearIndependent_iff] at hli ⊢
      intro g hg
      let g' : Fin m → ℚ := fun r =>
        if r.val < m - 1 then g ⟨r.val, by omega⟩ * (p : ℚ) + g ⟨m - 1, by omega⟩ * (psi r.val : ℚ)
        else g ⟨m - 1, by omega⟩
      have hg' : ∑ r : Fin m, g' r • (fun c : Fin k => (B_act ⟨r.val, by omega⟩ c : ℚ)) = 0 := by
        ext c
        have hgc := congrFun hg c
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgc ⊢
        rw [← hgc]
        have hsplit : ∀ f : Fin m → ℚ,
            ∑ r : Fin m, f r = (∑ j : Fin (m - 1), f ⟨j.val, by omega⟩) + f ⟨m - 1, by omega⟩ := fun f => by
          have h1 : ∑ r : Fin m, f r = ∑ j ∈ Finset.range m, if hj : j < m then f ⟨j, hj⟩ else 0 := by
            rw [← Fin.sum_univ_eq_sum_range]
            exact Finset.sum_congr rfl fun r _ => by simp only [r.isLt, dite_true, Fin.eta]
          rw [h1, show Finset.range m = Finset.range ((m - 1) + 1) by congr 1; omega, Finset.sum_range_succ, dif_pos (by omega : m - 1 < m)]
          congr 1
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun j _ => by simp only [show j.val < m by omega, dite_true]
        rw [hsplit (fun r => g' r * (B_act ⟨r.val, by omega⟩ c : ℚ))]
        have hR : ∑ r : Fin (m + 0), g r * (prefRow ⟨r.val, by omega⟩ c : ℚ) =
            (∑ j : Fin (m - 1), g ⟨j.val, by omega⟩ * ((p : ℚ) * (B_act ⟨j.val, by omega⟩ c : ℚ))) +
            g ⟨m - 1, by omega⟩ * ((B_act ⟨m - 1, by omega⟩ c : ℚ) +
              ∑ j : Fin (m - 1), (psi j.val : ℚ) * (B_act ⟨j.val, by omega⟩ c : ℚ)) := by
          have hcast : ∑ r : Fin (m + 0), g r * (prefRow ⟨r.val, by omega⟩ c : ℚ) =
              ∑ r : Fin m, g ⟨r.val, by omega⟩ * (prefRow r c : ℚ) := by
            refine Finset.sum_bij (fun r _ => ⟨r.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (congrArg Fin.val h))
              (fun r _ => ⟨⟨r.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
          rw [hcast, hsplit]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => ?_
            simp only [prefRow, j.isLt, ↓reduceIte, Int.cast_mul, Int.cast_natCast]
          · simp only [prefRow, lt_irrefl, ↓reduceIte, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
        rw [hR, mul_add, Finset.mul_sum]
        have h1 : (∑ j : Fin (m - 1), g' ⟨j.val, by omega⟩ * (B_act ⟨j.val, by omega⟩ c : ℚ)) =
            (∑ j : Fin (m - 1), g ⟨j.val, by omega⟩ * ((p : ℚ) * (B_act ⟨j.val, by omega⟩ c : ℚ))) +
            ∑ j : Fin (m - 1), g ⟨m - 1, by omega⟩ * ((psi j.val : ℚ) * (B_act ⟨j.val, by omega⟩ c : ℚ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [g', j.isLt, ↓reduceIte]; ring
        have h2 : g' ⟨m - 1, by omega⟩ = g ⟨m - 1, by omega⟩ := by simp only [g', lt_irrefl, ↓reduceIte]
        rw [h1, h2]; ring
      have h0 := hli g' hg'
      have hlast0 : g ⟨m - 1, by omega⟩ = 0 := by
        have h := h0 ⟨m - 1, by omega⟩
        simpa only [g', lt_irrefl, ↓reduceIte] using h
      intro i
      by_cases hi : i.val < m - 1
      · have h := h0 ⟨i.val, by omega⟩
        simp only [g', hi, ↓reduceIte, hlast0, zero_mul, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_right hpQ
      · have hiLt : i.val < m := by simpa only [Nat.add_zero] using i.isLt
        have heq : i = ⟨m - 1, by omega⟩ := Fin.ext (show i.val = m - 1 by omega)
        rw [heq]; exact hlast0
    | succ d ih =>
      intro hmk
      obtain ⟨rows, hli, hpref, htail⟩ := ih (by omega)
      let pad : Fin k → Fin k → ℚ := fun r => if hr : r.val < m + d then fun c => (rows ⟨r.val, hr⟩ c : ℚ) else 0
      obtain ⟨c0, hc0⟩ := exists_unit_not_in_span pad (m + d) (by omega)
      have hc0' : (Pi.single c0 (1 : ℚ) : Fin k → ℚ) ∉
          Submodule.span ℚ (Set.range fun j : Fin (m + d) => fun c => (rows j c : ℚ)) := by
        have hrange : (Set.range fun j : Fin (m + d) => pad ⟨j.val, by omega⟩) =
            (Set.range fun j : Fin (m + d) => fun c => (rows j c : ℚ)) := by
          ext x; constructor
          · rintro ⟨j, rfl⟩; exact ⟨j, by dsimp only [pad]; simp only [j.isLt, dite_true, Fin.eta]⟩
          · rintro ⟨j, rfl⟩; exact ⟨j, by dsimp only [pad]; simp only [j.isLt, dite_true, Fin.eta]⟩
        rwa [hrange] at hc0
      let rows' : Fin (m + d + 1) → Fin k → Int := Fin.snoc rows (Pi.single c0 (1 : Int))
      refine ⟨rows', ?_, ?_, ?_⟩
      · have hsnoc : (fun (r : Fin (m + d + 1)) (c : Fin k) => (rows' r c : ℚ)) =
            Fin.snoc (fun r c => (rows r c : ℚ)) (Pi.single c0 (1 : ℚ)) := by
          ext r c; refine Fin.lastCases ?_ ?_ r
          · dsimp only [rows']; rw [Fin.snoc_last, Fin.snoc_last]; simp only [Pi.single_apply]; split_ifs <;> norm_num
          · intro j; dsimp only [rows']; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        refine hsnoc ▸ Fintype.linearIndependent_iff.mpr fun g hg => ?_
        have hsum : (∑ j : Fin (m + d), g j.castSucc • (fun c => (rows j c : ℚ))) +
            g (Fin.last (m + d)) • (Pi.single c0 (1 : ℚ) : Fin k → ℚ) = 0 := by
          have h := Fin.sum_univ_castSucc (n := m + d)
            (f := fun i => g i • Fin.snoc (α := fun _ => Fin k → ℚ) (fun r c => (rows r c : ℚ)) (Pi.single c0 (1 : ℚ) : Fin k → ℚ) i)
          rw [← hg]
          convert h.symm using 1
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hlast_eq : ∀ i, (∑ j : Fin (m + d), g j.castSucc • (fun c => (rows j c : ℚ))) i +
            g (Fin.last (m + d)) * (Pi.single c0 (1 : ℚ) : Fin k → ℚ) i = 0 := fun i => by
          have := congrFun hsum i
          simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this
        have hglast : g (Fin.last (m + d)) = 0 := by
          by_contra hne
          apply hc0'
          have heq_e : (Pi.single c0 (1 : ℚ) : Fin k → ℚ) =
              ∑ j : Fin (m + d), (-(g j.castSucc / g (Fin.last (m + d)))) • (fun c => (rows j c : ℚ)) := by
            ext i; have hi := hlast_eq i
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
            have hterm : ∀ j : Fin (m + d), -(g j.castSucc / g (Fin.last (m + d))) * (rows j i : ℚ) =
                (g j.castSucc * (rows j i : ℚ)) * (-(1 / g (Fin.last (m + d)))) := fun j => by ring
            simp_rw [hterm, ← Finset.sum_mul]
            field_simp [hne]; linarith only [hi]
          rw [heq_e]
          exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        have hinit_sum : ∑ j : Fin (m + d), g j.castSucc • (fun c => (rows j c : ℚ)) = 0 := by
          ext i; have hi := hlast_eq i; rw [hglast, zero_mul, add_zero] at hi; exact hi
        have hinit0 := Fintype.linearIndependent_iff.mp hli (fun j => g j.castSucc) hinit_sum
        intro i; refine Fin.lastCases hglast hinit0 i
      · intro r hr c
        dsimp only [rows']; rw [show (⟨r, by omega⟩ : Fin (m + d + 1)) = Fin.castSucc ⟨r, by omega⟩ from rfl, Fin.snoc_castSucc]
        exact hpref r hr c
      · intro r hr hrm
        by_cases hlast : r = m + d
        · subst hlast
          refine ⟨c0, ?_⟩; dsimp only [rows']
          rw [show (⟨m + d, hr⟩ : Fin (m + d + 1)) = Fin.last (m + d) from rfl, Fin.snoc_last]
        · dsimp only [rows']
          rw [show (⟨r, hr⟩ : Fin (m + d + 1)) = Fin.castSucc ⟨r, by omega⟩ from rfl, Fin.snoc_castSucc]
          exact htail r (by omega) hrm
  obtain ⟨rows, hli, hpref, htail⟩ := hStep (k - m) (by omega)
  let e : Fin k ≃ Fin (m + (k - m)) := finCongr (by omega)
  let B_sup : Fin k → Fin k → Int := fun r => rows (e r)
  have hdet_sup : (Matrix.of B_sup).det ≠ 0 := by
    intro h0
    let BQ : Matrix (Fin k) (Fin k) ℚ := (Matrix.of B_sup).map (Int.castRingHom ℚ)
    have hQ0 : BQ.det = 0 := by
      rw [show BQ.det = (Int.castRingHom ℚ) (Matrix.of B_sup).det from (RingHom.map_det _ _).symm, h0, map_zero]
    have hli_sup : LinearIndependent ℚ (fun r => BQ r) := hli.comp e e.injective
    have hu : IsUnit BQ := (Matrix.linearIndependent_row_iff_isUnit (A := BQ)).mp hli_sup
    obtain ⟨Q, hQ⟩ := hu.exists_right_inv
    have hd : BQ.det * Q.det = 1 := by rw [← Matrix.det_mul, hQ, Matrix.det_one]
    rw [hQ0, zero_mul] at hd; exact zero_ne_one hd
  refine ⟨B_sup, hdet_sup, ?_, ?_, fun r hr hrm => htail r (by omega) hrm⟩
  · intro r hr c
    have h1 := hpref r (by omega) c
    simpa only [B_sup, e, finCongr_apply, Fin.cast_mk, prefRow, hr, ↓reduceIte] using h1
  · intro c
    have h1 := hpref (m - 1) (by omega) c
    simpa only [B_sup, e, finCongr_apply, Fin.cast_mk, prefRow, lt_irrefl, ↓reduceIte] using h1

/-- Prefix determinant invariance directly from `PsiInv` (rows `0..m-1` of `B1` are an integer
combination of rows `0..m-1` of `B2`, and `SameRowLat B1 B2` + `B1 r = B2 r` for `r ≥ m` forces
the `m × m` transition matrix `U` to be unimodular `|det U| = 1`). -/
theorem prod_gsSqR_prefix_eq_of_psiInv {k m : Nat} {B1 B2 : Fin k → Fin k → Int}
    {psi1 psi2 : Nat → Nat} {pv : Nat}
    (hdet1 : (Matrix.of B1).det ≠ 0) (hdet2 : (Matrix.of B2).det ≠ 0)
    (hS : SameRowLat B1 B2)
    (hfix : ∀ r (hr : r < k), m ≤ r → B1 ⟨r, hr⟩ = B2 ⟨r, hr⟩)
    (hpsi : PsiInv B1 B2 psi1 psi2 pv m) :
    ∏ i ∈ Finset.range m, gsSqR B1 i = ∏ i ∈ Finset.range m, gsSqR B2 i := by
  obtain ⟨_, hm, Ufn, hUB, _⟩ := hpsi
  let U : Matrix (Fin m) (Fin m) Int := Matrix.of fun r u => Ufn r.val u.val
  have hB1 : ∀ r : Fin m, ∀ c : Fin k,
      B1 ⟨r.val, by omega⟩ c = ∑ u : Fin m, U r u * B2 ⟨u.val, by omega⟩ c := fun r c => by
    rw [hUB r.val r.isLt c, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun u _ => by dsimp only [U, Matrix.of_apply]; simp only [u.isLt, dite_true]
  let W : Matrix (Fin k) (Fin k) Int := Matrix.of fun r u =>
    if r.val < m then (if u.val < m then Ufn r.val u.val else 0)
    else (if r = u then 1 else 0)
  have hW_eq : Matrix.of B1 = W * Matrix.of B2 := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.of_apply, W]
    by_cases hr : r.val < m
    · simp only [hr, ↓reduceIte]
      rw [hUB r.val hr c, ← Fin.sum_univ_eq_sum_range]
      let g : Fin m → Fin k := fun u => ⟨u.val, by omega⟩
      have hinj : Function.Injective g := fun _ _ h => Fin.ext (congrArg (fun x : Fin k => x.val) h)
      have h2 : ∑ u : Fin m, (if hu : u.val < m then Ufn r.val u.val * B2 ⟨u.val, by omega⟩ c else 0) =
          ∑ u : Fin m, (if (g u).val < m then Ufn r.val (g u).val else 0) * B2 (g u) c :=
        Finset.sum_congr rfl fun u _ => by dsimp only [g]; simp only [u.isLt, dite_true, ↓reduceIte]
      rw [h2]
      let f : Fin k → Int := fun x => (if x.val < m then Ufn r.val x.val else 0) * B2 x c
      change ∑ u : Fin m, f (g u) = ∑ x : Fin k, f x
      rw [← Finset.sum_image (s := Finset.univ) (f := f) (fun a _ b _ h => hinj h)]
      exact Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hu
        have hnm : ¬u.val < m := fun hlt => hu ⟨u.val, hlt⟩ (Fin.ext rfl)
        dsimp only [f]; simp only [hnm, ↓reduceIte, zero_mul]
    · simp only [hr, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
      exact congrFun (hfix r.val r.isLt (by omega)) c
  have hdetW_eq : W.det = U.det := by
    have hblk : ∀ (n : Nat) (hmn : m ≤ n) (A : Matrix (Fin n) (Fin n) Int),
        (∀ r u : Fin n, m ≤ r.val → A r u = if r = u then 1 else 0) →
        A.det = (Matrix.of fun (r u : Fin m) => A ⟨r.val, by omega⟩ ⟨u.val, by omega⟩).det := by
      intro n; induction n with
      | zero =>
        intro hmn A _; have hm0 : m = 0 := by omega
        subst hm0; simp only [Matrix.det_fin_zero]
      | succ n ih =>
        intro hmn A hbot
        by_cases hmeq : m = n + 1
        · subst hmeq; rfl
        · have hle : m ≤ n := by omega
          rw [Matrix.det_succ_row A (Fin.last n), Finset.sum_eq_single (Fin.last n)]
          · have hdiag : A (Fin.last n) (Fin.last n) = 1 := by
              rw [hbot (Fin.last n) (Fin.last n) (by simp only [Fin.val_last]; omega), ite_eq_left rfl]
            have hsign : (-1 : Int) ^ ((Fin.last n : Nat) + (Fin.last n : Nat)) = 1 := by
              rw [← two_mul, pow_mul, show (-1 : Int) ^ 2 = 1 by norm_num, one_pow]
            rw [hsign, hdiag, one_mul, one_mul]
            let A' : Matrix (Fin n) (Fin n) Int := A.submatrix (Fin.last n).succAbove (Fin.last n).succAbove
            refine (ih hle A' fun r u hr => ?_).trans (congrArg Matrix.det (by
              ext r u; simp only [A', Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last]; rfl))
            have h := hbot ((Fin.last n).succAbove r) ((Fin.last n).succAbove u)
              (by simpa only [Fin.succAbove_last, Fin.val_castSucc] using hr)
            simpa only [A', Matrix.submatrix_apply, Fin.succAbove_last, Fin.castSucc_inj] using h
          · intro u _ hne
            have h0 : A (Fin.last n) u = 0 := by
              rw [hbot (Fin.last n) u (by simp only [Fin.val_last]; omega), ite_eq_right (Ne.symm hne)]
            rw [h0, mul_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
    refine (hblk k hm W fun r u hr => ?_).trans (by
      congr 1; ext r u; dsimp only [W, U, Matrix.of_apply]; simp only [r.isLt, u.isLt, ↓reduceIte])
    dsimp only [W, Matrix.of_apply]; simp only [show ¬r.val < m by omega, ↓reduceIte]
  have hdet_eq : |(Matrix.of B1).det| = |(Matrix.of B2).det| := by
    have hmul : ∀ A B : Fin k → Fin k → Int, (∀ r : Fin k, InRowLat B (A r)) →
        ∃ Q : Matrix (Fin k) (Fin k) Int, Matrix.of A = Q * Matrix.of B := fun A B hAB => by
      choose c hc using hAB
      exact ⟨Matrix.of c, by ext r i; simp only [Matrix.mul_apply, Matrix.of_apply]; exact hc r i⟩
    obtain ⟨Q1, hQ1⟩ := hmul B2 B1 hS.1
    obtain ⟨Q2, hQ2⟩ := hmul B1 B2 hS.2
    have d1 : (Matrix.of B1).det ∣ (Matrix.of B2).det := ⟨Q1.det, by rw [hQ1, Matrix.det_mul, mul_comm]⟩
    have d2 : (Matrix.of B2).det ∣ (Matrix.of B1).det := ⟨Q2.det, by rw [hQ2, Matrix.det_mul, mul_comm]⟩
    have habs : (Matrix.of B1).det.natAbs = (Matrix.of B2).det.natAbs :=
      Int.associated_iff_natAbs.mp (associated_of_dvd_dvd d1 d2)
    have h1 : ((Matrix.of B1).det.natAbs : Int) = ((Matrix.of B2).det.natAbs : Int) := by exact_mod_cast habs
    simpa only [Int.natCast_natAbs] using h1
  have hdetU_sq : U.det ^ 2 = 1 := by
    have h1 : |W.det| * |(Matrix.of B2).det| = |(Matrix.of B2).det| := by
      rw [← abs_mul, ← Matrix.det_mul, ← hW_eq, hdet_eq]
    have h2 : |(Matrix.of B2).det| ≠ 0 := abs_ne_zero.mpr hdet2
    have h3 : |W.det| = 1 := mul_right_cancel₀ h2 (by rw [one_mul]; exact h1)
    rw [← hdetW_eq, ← sq_abs, h3, one_pow]
  have hb1 := bD_eq_prod_gsSqQ B1 hdet1 hm
  have hb2 := bD_eq_prod_gsSqQ B2 hdet2 hm
  have hgm_eq :
      (Matrix.of fun (a b : Fin m) => gramMat B1 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) =
      U * (Matrix.of fun (a b : Fin m) => gramMat B2 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) * U.transpose := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, gramMat]
    calc ∑ c : Fin k, B1 ⟨a.val, by omega⟩ c * B1 ⟨b.val, by omega⟩ c
        = ∑ c : Fin k, (∑ u : Fin m, U a u * B2 ⟨u.val, by omega⟩ c) *
            (∑ v : Fin m, U b v * B2 ⟨v.val, by omega⟩ c) :=
          Finset.sum_congr rfl fun c _ => by rw [hB1 a c, hB1 b c]
      _ = ∑ c : Fin k, ∑ v : Fin m, ∑ u : Fin m,
            U a u * (B2 ⟨u.val, by omega⟩ c * B2 ⟨v.val, by omega⟩ c) * U b v :=
          Finset.sum_congr rfl fun c _ => by
            rw [Finset.sum_mul_sum, Finset.sum_comm]
            exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by ring
      _ = ∑ v : Fin m, ∑ u : Fin m, ∑ c : Fin k,
            U a u * (B2 ⟨u.val, by omega⟩ c * B2 ⟨v.val, by omega⟩ c) * U b v := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ v : Fin m, (∑ u : Fin m, U a u * (∑ c : Fin k, B2 ⟨u.val, by omega⟩ c * B2 ⟨v.val, by omega⟩ c)) * U b v :=
          Finset.sum_congr rfl fun v _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum, Finset.sum_mul]
  have hbD_eq : bD (gramMat B1) m = bD (gramMat B2) m := by
    unfold bD; rw [dite_eq_left hm, dite_eq_left hm, hgm_eq,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    calc U.det * (Matrix.of fun (a b : Fin m) => gramMat B2 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).det * U.det
        = U.det ^ 2 * (Matrix.of fun (a b : Fin m) => gramMat B2 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).det := by ring
      _ = _ := by rw [hdetU_sq, one_mul]
  have hQ : (∏ l : Fin m, gsSqQ B1 l.val (by omega) : ℚ) = ∏ l : Fin m, gsSqQ B2 l.val (by omega) := by
    rw [← hb1, ← hb2, hbD_eq]
  have hR : ∀ B : Fin k → Fin k → Int,
      ∏ i ∈ Finset.range m, gsSqR B i = ∏ l : Fin m, (gsSqQ B l.val (by omega) : ℝ) := fun B => by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun l _ => by unfold gsSqR; simp only [show l.val < k by omega, dite_true]
  rw [hR B1, hR B2]
  simpa only [Rat.cast_prod] using congrArg (Rat.cast (K := ℝ)) hQ

-- =====================================================================
-- Section 4: `gsSqQ (p * B_act) = p^2 * gsSqQ B_act` & `bmaxLogBound` Cert
-- =====================================================================

/-- Scaling the first `m` rows of a full-rank matrix by `p > 0` multiplies `bD` by `p^(2*m)`. -/
theorem bD_scale_prefix {k m p : Nat} {B1 B2 : Fin k → Fin k → Int} (hm : m ≤ k)
    (hpref : ∀ r (hr : r < m) c, B1 ⟨r, by omega⟩ c = (p : Int) * B2 ⟨r, by omega⟩ c) :
    bD (gramMat B1) m = (p : Int) ^ (2 * m) * bD (gramMat B2) m := by
  unfold bD; rw [dite_eq_left hm, dite_eq_left hm]
  have hgm : (Matrix.of fun (a b : Fin m) => gramMat B1 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) =
      ((p : Int) ^ 2) • (Matrix.of fun (a b : Fin m) => gramMat B2 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, gramMat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hpref a.val a.isLt c, hpref b.val b.isLt c]; ring
  rw [hgm, Matrix.det_smul, Fintype.card_fin, ← pow_mul]

/-- Scaling the first `m` rows by `p > 0` scales every leading GSO norm squared `l < m` by `p^2`. -/
theorem gsSqQ_scale_prefix {k m p : Nat} {B1 B2 : Fin k → Fin k → Int}
    (hdet1 : (Matrix.of B1).det ≠ 0) (hdet2 : (Matrix.of B2).det ≠ 0)
    (hp : 0 < p) (hm : m ≤ k)
    (hpref : ∀ r (hr : r < m) c, B1 ⟨r, by omega⟩ c = (p : Int) * B2 ⟨r, by omega⟩ c)
    (l : Nat) (hl : l < m) :
    gsSqQ B1 l (by omega) = (p : ℚ) ^ 2 * gsSqQ B2 l (by omega) := by
  rw [gsSqQ_eq_bD_div B1 hdet1 (by omega), gsSqQ_eq_bD_div B2 hdet2 (by omega)]
  have h1 := bD_scale_prefix (m := l + 1) (p := p) (by omega) (fun r hr c => hpref r (by omega) c)
  have h0 := bD_scale_prefix (m := l) (p := p) (by omega) (fun r hr c => hpref r (by omega) c)
  have hb0_pos : (bD (gramMat B2) l : ℚ) ≠ 0 := by
    have := bD_gramMat_ge_one hdet2 (by omega : l ≤ k)
    exact_mod_cast (by omega : bD (gramMat B2) l ≠ 0)
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [h1, h0]; push_cast
  have hpow : (p : ℚ) ^ (2 * (l + 1)) = (p : ℚ) ^ 2 * (p : ℚ) ^ (2 * l) := by
    rw [show 2 * (l + 1) = 2 + 2 * l by omega, pow_add]
  rw [hpow]; field_simp [hb0_pos, hp_ne]

/-- Superlattice determinant identity: replacing row `m - 1` by `B_act[m-1] + ∑_{j<m-1} psi_j B_act[j]`
and scaling rows `< m - 1` by `p` multiplies `bD` by `p^(2*(m - 1))`. -/
theorem bD_super_prefix {k m p : Nat} {B_sup B_act : Fin k → Fin k → Int} {psi : Nat → Nat}
    (hm1 : 1 ≤ m) (hm : m ≤ k)
    (hpref : ∀ r (hr : r < m - 1) c, B_sup ⟨r, by omega⟩ c = (p : Int) * B_act ⟨r, by omega⟩ c)
    (hlast : ∀ c, B_sup ⟨m - 1, by omega⟩ c =
      B_act ⟨m - 1, by omega⟩ c + ∑ j : Fin (m - 1), (psi j.val : Int) * B_act ⟨j.val, by omega⟩ c) :
    bD (gramMat B_sup) m = (p : Int) ^ (2 * (m - 1)) * bD (gramMat B_act) m := by
  let T : Matrix (Fin m) (Fin m) Int := Matrix.of fun r u =>
    if r.val < m - 1 then (if r = u then (p : Int) else 0)
    else (if u.val < m - 1 then (psi u.val : Int) else 1)
  have hBsup : ∀ r : Fin m, ∀ c : Fin k,
      B_sup ⟨r.val, by omega⟩ c = ∑ u : Fin m, T r u * B_act ⟨u.val, by omega⟩ c := fun r c => by
    by_cases hr : r.val < m - 1
    · rw [hpref r.val hr c]
      rw [Finset.sum_eq_single r]
      · simp only [T, Matrix.of_apply, hr, ↓reduceIte]
      · intro u _ hne; simp only [T, Matrix.of_apply, hr, Ne.symm hne, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hreq : r.val = m - 1 := by omega
      have h1 : B_sup ⟨r.val, by omega⟩ c = B_sup ⟨m - 1, by omega⟩ c := by congr 1; exact Fin.ext hreq
      rw [h1, hlast c]
      have hsplit : ∑ u : Fin m, T r u * B_act ⟨u.val, by omega⟩ c =
          (∑ j : Fin (m - 1), T r ⟨j.val, by omega⟩ * B_act ⟨j.val, by omega⟩ c) +
          T r ⟨m - 1, by omega⟩ * B_act ⟨m - 1, by omega⟩ c := by
        have h2 : ∑ u : Fin m, T r u * B_act ⟨u.val, by omega⟩ c =
            ∑ j ∈ Finset.range m, if hj : j < m then T r ⟨j, hj⟩ * B_act ⟨j, by omega⟩ c else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun u _ => by simp only [u.isLt, dite_true, Fin.eta]
        rw [h2, show Finset.range m = Finset.range ((m - 1) + 1) by congr 1; omega, Finset.sum_range_succ, dif_pos (by omega : m - 1 < m)]
        congr 1
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ => by simp only [show j.val < m by omega, dite_true]
      rw [hsplit]
      conv_rhs => rw [add_comm]
      congr 1
      · have hT1 : T r ⟨m - 1, by omega⟩ = 1 := by simp only [T, Matrix.of_apply, hr, lt_irrefl, ↓reduceIte]
        rw [hT1, one_mul]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hTj : T r ⟨j.val, by omega⟩ = (psi j.val : Int) := by
          simp only [T, Matrix.of_apply, hr, j.isLt, ↓reduceIte]
        rw [hTj]
  have hgm : (Matrix.of fun (a b : Fin m) => gramMat B_sup ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) =
      T * (Matrix.of fun (a b : Fin m) => gramMat B_act ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) * T.transpose := by
    ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, gramMat]
    calc ∑ c : Fin k, B_sup ⟨a.val, by omega⟩ c * B_sup ⟨b.val, by omega⟩ c
        = ∑ c : Fin k, (∑ u : Fin m, T a u * B_act ⟨u.val, by omega⟩ c) *
            (∑ v : Fin m, T b v * B_act ⟨v.val, by omega⟩ c) :=
          Finset.sum_congr rfl fun c _ => by rw [hBsup a c, hBsup b c]
      _ = ∑ c : Fin k, ∑ v : Fin m, ∑ u : Fin m,
            T a u * (B_act ⟨u.val, by omega⟩ c * B_act ⟨v.val, by omega⟩ c) * T b v :=
          Finset.sum_congr rfl fun c _ => by
            rw [Finset.sum_mul_sum, Finset.sum_comm]
            exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by ring
      _ = ∑ v : Fin m, ∑ u : Fin m, ∑ c : Fin k,
            T a u * (B_act ⟨u.val, by omega⟩ c * B_act ⟨v.val, by omega⟩ c) * T b v := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ v : Fin m, (∑ u : Fin m, T a u * (∑ c : Fin k, B_act ⟨u.val, by omega⟩ c * B_act ⟨v.val, by omega⟩ c)) * T b v :=
          Finset.sum_congr rfl fun v _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum, Finset.sum_mul]
  have hdetT : T.det = (p : Int) ^ (m - 1) := by
    have htri : T.BlockTriangular (OrderDual.toDual : Fin m → (Fin m)ᵒᵈ) := by
      intro i j hij
      have hlt : i.val < j.val := hij
      have hi : i.val < m - 1 := by omega
      have hne : i ≠ j := fun h => by subst h; omega
      simp only [T, Matrix.of_apply, hi, hne, ↓reduceIte]
    rw [Matrix.det_of_isLowerTriangular T htri]
    have hprod : ∏ i : Fin m, T i i = (∏ j ∈ Finset.range (m - 1), (p : Int)) * 1 := by
      have h1 : ∏ i : Fin m, T i i = ∏ j ∈ Finset.range m, if hj : j < m then T ⟨j, hj⟩ ⟨j, hj⟩ else 1 := by
        rw [← Fin.prod_univ_eq_prod_range]
        exact Finset.prod_congr rfl fun i _ => by simp only [i.isLt, dite_true, Fin.eta]
      rw [h1, show Finset.range m = Finset.range ((m - 1) + 1) by congr 1; omega, Finset.prod_range_succ, dif_pos (by omega : m - 1 < m)]
      congr 1
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hjm : j < m - 1 := Finset.mem_range.mp hj
        simp only [show j < m by omega, dite_true, T, Matrix.of_apply, hjm, ↓reduceIte]
      · simp only [T, Matrix.of_apply, lt_irrefl, ↓reduceIte]
    rw [hprod, Finset.prod_const, Finset.card_range, mul_one]
  unfold bD; rw [dite_eq_left hm, dite_eq_left hm, hgm, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetT]
  rw [show (2 * (m - 1)) = (m - 1) + (m - 1) by omega, pow_add]; ring

/-- Last superlattice GSO norm squared equals `gsSqQ B_act (m - 1)`. -/
theorem gsSqQ_super_last {k m p : Nat} {B_sup B_act : Fin k → Fin k → Int} {psi : Nat → Nat}
    (hdetS : (Matrix.of B_sup).det ≠ 0) (hdetA : (Matrix.of B_act).det ≠ 0)
    (hp : 0 < p) (hm1 : 1 ≤ m) (hm : m ≤ k)
    (hpref : ∀ r (hr : r < m - 1) c, B_sup ⟨r, by omega⟩ c = (p : Int) * B_act ⟨r, by omega⟩ c)
    (hlast : ∀ c, B_sup ⟨m - 1, by omega⟩ c =
      B_act ⟨m - 1, by omega⟩ c + ∑ j : Fin (m - 1), (psi j.val : Int) * B_act ⟨j.val, by omega⟩ c) :
    gsSqQ B_sup (m - 1) (by omega) = gsSqQ B_act (m - 1) (by omega) := by
  rw [gsSqQ_eq_bD_div B_sup hdetS (by omega), gsSqQ_eq_bD_div B_act hdetA (by omega),
      show m - 1 + 1 = m by omega]
  have h1 := bD_super_prefix hm1 hm hpref hlast
  have h0 := bD_scale_prefix (m := m - 1) (p := p) (by omega) hpref
  have hb0_pos : (bD (gramMat B_act) (m - 1) : ℚ) ≠ 0 := by
    have := bD_gramMat_ge_one hdetA (by omega : m - 1 ≤ k)
    exact_mod_cast (by omega : bD (gramMat B_act) (m - 1) ≠ 0)
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [h1, h0]; push_cast; field_simp [hb0_pos, hp_ne]

/-- Product of the first `m` GSO norms squared of `B_sup` equals `p^(2*(m-1)) * ∏ gsSqR B_act`. -/
theorem prod_gsSqR_super_prefix {k m p : Nat} {B_sup B_act : Fin k → Fin k → Int} {psi : Nat → Nat}
    (hdetS : (Matrix.of B_sup).det ≠ 0) (hdetA : (Matrix.of B_act).det ≠ 0)
    (hm1 : 1 ≤ m) (hm : m ≤ k)
    (hpref : ∀ r (hr : r < m - 1) c, B_sup ⟨r, by omega⟩ c = (p : Int) * B_act ⟨r, by omega⟩ c)
    (hlast : ∀ c, B_sup ⟨m - 1, by omega⟩ c =
      B_act ⟨m - 1, by omega⟩ c + ∑ j : Fin (m - 1), (psi j.val : Int) * B_act ⟨j.val, by omega⟩ c) :
    ∏ i ∈ Finset.range m, gsSqR B_sup i = (p : ℝ) ^ (2 * (m - 1)) * ∏ i ∈ Finset.range m, gsSqR B_act i := by
  have hQ : (∏ l : Fin m, gsSqQ B_sup l.val (by omega) : ℚ) =
      (p : ℚ) ^ (2 * (m - 1)) * ∏ l : Fin m, gsSqQ B_act l.val (by omega) := by
    rw [← bD_eq_prod_gsSqQ B_sup hdetS hm, ← bD_eq_prod_gsSqQ B_act hdetA hm, bD_super_prefix hm1 hm hpref hlast]
    push_cast; rfl
  have hR : ∀ B : Fin k → Fin k → Int,
      ∏ i ∈ Finset.range m, gsSqR B i = ∏ l : Fin m, (gsSqQ B l.val (by omega) : ℝ) := fun B => by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun l _ => by unfold gsSqR; simp only [show l.val < k by omega, dite_true]
  rw [hR B_sup, hR B_act]
  simpa only [Rat.cast_prod, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] using congrArg (Rat.cast (K := ℝ)) hQ


end Submission.Tower
