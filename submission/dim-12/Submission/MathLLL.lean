import Submission.BigInt20Core

namespace HermiteSVP.LLL12

open Matrix

-- ============================================================================
-- Pure Mathematical de Weger Exact Integer LLL (`delta = 999 / 1000`, `k ≤ 12`)
-- ============================================================================

def DELTA_NUM : Int := 29
def DELTA_DEN : Int := 30
def M0_INT : Int := 2 ^ 42

def dotZ {k : Nat} (u v : Fin k → Int) : Int := ∑ t : Fin k, u t * v t
def normSqZ {k : Nat} (u : Fin k → Int) : Int := dotZ u u
def dotQ {k : Nat} (u v : Fin k → ℚ) : ℚ := ∑ t : Fin k, u t * v t
def normSqQ {k : Nat} (u : Fin k → ℚ) : ℚ := dotQ u u

theorem normSqZ_eq_squaredNorm {k : Nat} (u : Fin k → Int) :
    normSqZ u = squaredNorm u := by
  unfold normSqZ dotZ squaredNorm
  apply Finset.sum_congr rfl; intro t _; ring

theorem dotQ_cast {k : Nat} (u v : Fin k → Int) :
    dotQ (fun t => (u t : ℚ)) (fun t => (v t : ℚ)) = (dotZ u v : ℚ) := by
  unfold dotQ dotZ; push_cast; rfl

theorem normSqQ_cast {k : Nat} (u : Fin k → Int) :
    normSqQ (fun t => (u t : ℚ)) = (normSqZ u : ℚ) := dotQ_cast u u

theorem dotQ_comm {k : Nat} (u v : Fin k → ℚ) : dotQ u v = dotQ v u := by
  unfold dotQ; apply Finset.sum_congr rfl; intro t _; ring

theorem normSqQ_nonneg {k : Nat} (u : Fin k → ℚ) : 0 ≤ normSqQ u := by
  unfold normSqQ dotQ
  exact Finset.sum_nonneg (fun t _ => mul_self_nonneg (u t))

theorem normSqZ_nonneg {k : Nat} (u : Fin k → Int) : 0 ≤ normSqZ u := by
  unfold normSqZ dotZ
  exact Finset.sum_nonneg (fun t _ => mul_self_nonneg (u t))

theorem coord_sq_le_normSqZ {k : Nat} (u : Fin k → Int) (t : Fin k) :
    u t * u t ≤ normSqZ u := by
  unfold normSqZ dotZ
  exact Finset.single_le_sum (fun i _ => mul_self_nonneg (u i)) (Finset.mem_univ t)

theorem cauchy_schwarz_Q {k : Nat} (u v : Fin k → ℚ) :
    (dotQ u v) ^ 2 ≤ normSqQ u * normSqQ v := by
  have hnn : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, (u i * v j - u j * v i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : (∑ i : Fin k, ∑ j : Fin k, (u i * v j - u j * v i) ^ 2) =
      2 * (normSqQ u * normSqQ v - (dotQ u v) ^ 2) := by
    unfold normSqQ dotQ
    have h1 : ∀ i j : Fin k, (u i * v j - u j * v i) ^ 2 =
        (u i * u i) * (v j * v j) + (u j * u j) * (v i * v i) - 2 * ((u i * v i) * (u j * v j)) := by
      intro i j; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.mul_sum]
    ring
  linarith

theorem half20_gt_pow {e : Nat} (he : e ≤ 1278) : (2 : Int) ^ e < (HALF20 : Int) := by
  have h : (2 : Nat) ^ e < HALF20 := by
    unfold HALF20; exact Nat.pow_lt_pow_right (by decide) (by omega)
  exact_mod_cast h

theorem abs_lt_half20_of_le_pow {x : Int} {e : Nat} (he : e ≤ 1278) (hx : |x| ≤ (2 : Int) ^ e) :
    -(HALF20 : Int) < x ∧ x < (HALF20 : Int) := by
  have hlt := half20_gt_pow he
  have h1 := abs_le.mp hx
  omega

/-- Abstract integer state of de Weger LLL. -/
structure LLLState (k : Nat) where
  B : Fin k → Fin k → Int
  lam : Fin k → Fin k → Int
  d : Nat → Int

/-- Exact Gram-Schmidt witness for an LLL state. -/
structure GSWitness {k : Nat} (basis0 : Basis k) (st : LLLState k)
    (bstar : Fin k → Fin k → ℚ) (mu : Fin k → Fin k → ℚ) : Prop where
  unimod : ∃ U : Matrix (Fin k) (Fin k) Int, (U.det = 1 ∨ U.det = -1) ∧
    ∀ i t : Fin k, st.B i t = ∑ r : Fin k, basis0 t r * U r i
  orth : ∀ i j : Fin k, i ≠ j → dotQ (bstar i) (bstar j) = 0
  norm_pos : ∀ i : Fin k, 0 < normSqQ (bstar i)
  diag_one : ∀ i : Fin k, mu i i = 1
  upper_zero : ∀ i j : Fin k, i < j → mu i j = 0
  decomp : ∀ i t : Fin k, (st.B i t : ℚ) = ∑ j : Fin k, mu i j * bstar j t
  d_zero : st.d 0 = 1
  d_pos : ∀ j ≤ k, 0 < st.d j
  d_bound : ∀ j ≤ k, st.d j ≤ M0_INT ^ j
  bstar_bound : ∀ j : Fin k, normSqQ (bstar j) ≤ (M0_INT : ℚ)
  d_eq : ∀ j : Fin k, (st.d (j.val + 1) : ℚ) = (st.d j.val : ℚ) * normSqQ (bstar j)
  lam_eq : ∀ i j : Fin k, j < i → (st.lam i j : ℚ) = (st.d (j.val + 1) : ℚ) * mu i j

theorem GSWitness.dot_eq {k : Nat} {basis0 : Basis k} {st : LLLState k}
    {bstar mu} (gs : GSWitness basis0 st bstar mu) (i j : Fin k) :
    (dotZ (st.B i) (st.B j) : ℚ) = ∑ r : Fin k, mu i r * mu j r * normSqQ (bstar r) := by
  rw [← dotQ_cast]
  unfold dotQ normSqQ
  simp_rw [gs.decomp]
  calc ∑ t : Fin k, (∑ r : Fin k, mu i r * bstar r t) * (∑ s : Fin k, mu j s * bstar s t)
      = ∑ t : Fin k, ∑ r : Fin k, ∑ s : Fin k, (mu i r * mu j s) * (bstar r t * bstar s t) := by
        apply Finset.sum_congr rfl; intro t _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro r _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro s _; ring
    _ = ∑ r : Fin k, ∑ s : Fin k, (mu i r * mu j s) * dotQ (bstar r) (bstar s) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro r _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s _
        unfold dotQ; rw [Finset.mul_sum]
    _ = ∑ r : Fin k, mu i r * mu j r * dotQ (bstar r) (bstar r) := by
        apply Finset.sum_congr rfl; intro r _
        rw [Finset.sum_eq_single r]
        · intro s _ hne; rw [gs.orth r s hne.symm, mul_zero]
        · intro h; exact absurd (Finset.mem_univ r) h

theorem GSWitness.normSq_eq {k : Nat} {basis0 : Basis k} {st : LLLState k}
    {bstar mu} (gs : GSWitness basis0 st bstar mu) (i : Fin k) :
    (normSqZ (st.B i) : ℚ) = ∑ r : Fin k, (mu i r) ^ 2 * normSqQ (bstar r) := by
  have h := gs.dot_eq i i
  unfold normSqZ; rw [h]
  apply Finset.sum_congr rfl; intro r _; ring

theorem GSWitness.bstar_le_normSq {k : Nat} {basis0 : Basis k} {st : LLLState k}
    {bstar mu} (gs : GSWitness basis0 st bstar mu) (i : Fin k) :
    normSqQ (bstar i) ≤ (normSqZ (st.B i) : ℚ) := by
  rw [gs.normSq_eq i]
  have hle := Finset.single_le_sum (f := fun r : Fin k => (mu i r) ^ 2 * normSqQ (bstar r))
    (fun r _ => mul_nonneg (sq_nonneg _) (normSqQ_nonneg _)) (Finset.mem_univ i)
  rw [gs.diag_one i, one_pow, one_mul] at hle
  exact hle

theorem GSWitness.d_prod {k : Nat} {basis0 : Basis k} {st : LLLState k}
    {bstar mu} (gs : GSWitness basis0 st bstar mu) :
    ∀ j, j ≤ k → (st.d j : ℚ) = ∏ r ∈ Finset.univ.filter (fun r : Fin k => r.val < j), normSqQ (bstar r) := by
  intro j
  induction j with
  | zero => intro _; rw [gs.d_zero]; simp
  | succ j' ih =>
    intro hj
    have hj' : j' < k := by omega
    let jf : Fin k := ⟨j', hj'⟩
    have hfilt : Finset.univ.filter (fun r : Fin k => r.val < j' + 1) =
        insert jf (Finset.univ.filter (fun r : Fin k => r.val < j')) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, jf]
      omega
    have hnotmem : jf ∉ Finset.univ.filter (fun r : Fin k => r.val < j') := by
      simp [jf]
    rw [gs.d_eq jf, ih (by omega), hfilt, Finset.prod_insert hnotmem, mul_comm]

theorem GSWitness.dk_eq_det_sq {k : Nat} {basis0 : Basis k} {st : LLLState k}
    {bstar mu} (gs : GSWitness basis0 st bstar mu) :
    st.d k = basis0.det ^ 2 := by
  obtain ⟨U, hUdet, hUB⟩ := gs.unimod
  let MB : Matrix (Fin k) (Fin k) ℚ := Matrix.of (fun t i => (st.B i t : ℚ))
  let Ms : Matrix (Fin k) (Fin k) ℚ := Matrix.of (fun t j => bstar j t)
  let Mmu : Matrix (Fin k) (Fin k) ℚ := Matrix.of (fun j i => mu i j)
  have hMB_fac : MB = Ms * Mmu := by
    ext t i; simp only [MB, Ms, Mmu, Matrix.mul_apply, Matrix.of_apply]
    rw [gs.decomp i t]; apply Finset.sum_congr rfl; intro j _; ring
  have hMmu_tri : Mmu.BlockTriangular id := by
    intro j i hji; simp only [Mmu, Matrix.of_apply]; exact gs.upper_zero i j hji
  have hMmu_det : Mmu.det = 1 := by
    rw [Matrix.det_of_upperTriangular hMmu_tri]
    apply Finset.prod_eq_one; intro i _; simp [Mmu, gs.diag_one i]
  have hGram : Msᵀ * Ms = Matrix.diagonal (fun j => normSqQ (bstar j)) := by
    ext i j; simp only [Ms, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp [normSqQ, dotQ]
    · simp only [h, ↓reduceIte]; exact gs.orth i j h
  have hdet_sq : (MB.det) ^ 2 = (st.d k : ℚ) := by
    rw [hMB_fac, Matrix.det_mul, hMmu_det, mul_one, sq]
    have h1 : Ms.det * Ms.det = (Msᵀ * Ms).det := by rw [Matrix.det_mul, Matrix.det_transpose]
    rw [h1, hGram, Matrix.det_diagonal, gs.d_prod k le_rfl]
    congr 1; ext r; simp [r.isLt]
  have hMB_basis : MB = (Int.castRingHom ℚ).mapMatrix basis0 * (Int.castRingHom ℚ).mapMatrix U := by
    ext t i; simp only [MB, Matrix.mul_apply, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      eq_intCast]
    rw [hUB i t]; push_cast; rfl
  have hMB_det : (MB.det) ^ 2 = (basis0.det : ℚ) ^ 2 := by
    rw [hMB_basis, Matrix.det_mul, ← RingHom.map_det, ← RingHom.map_det]
    rcases hUdet with h1 | h1
    · rw [h1]; simp
    · rw [h1]; simp
  have hQ : (st.d k : ℚ) = (basis0.det ^ 2 : ℚ) := by rw [← hdet_sq, hMB_det]
  exact_mod_cast hQ

/-- Master Gram-determinant integrality lemma:
for every `l ≤ k` and `l ≤ i, j`, `d_l * ∑_{r ≥ l} mu[i][r] * mu[j][r] * ‖b*_r‖²` is an exact integer! -/
theorem gram_det_int_raw {k : Nat} (B : Fin k → Fin k → Int) (bstar mu : Fin k → Fin k → ℚ)
    (hdiag : ∀ i : Fin k, mu i i = 1)
    (hupper : ∀ i j : Fin k, i < j → mu i j = 0)
    (hdot : ∀ i j : Fin k, (dotZ (B i) (B j) : ℚ) = ∑ r : Fin k, mu i r * mu j r * normSqQ (bstar r))
    (l : Nat) (hl : l < k) (i j : Fin k) :
    ∃ z : Int, (z : ℚ) =
      (∏ r ∈ Finset.univ.filter (fun r : Fin k => r.val < l), normSqQ (bstar r)) *
      ∑ r : Fin k, if l ≤ r.val then mu i r * mu j r * normSqQ (bstar r) else 0 := by
  let vecA : Fin (l + 1) → Fin k → Int := fun a =>
    if h : a.val < l then B ⟨a.val, by omega⟩ else B i
  let vecC : Fin (l + 1) → Fin k → Int := fun b =>
    if h : b.val < l then B ⟨b.val, by omega⟩ else B j
  let G : Matrix (Fin (l + 1)) (Fin (l + 1)) Int := Matrix.of (fun a b => dotZ (vecA a) (vecC b))
  refine ⟨G.det, ?_⟩
  let PA : Matrix (Fin (l + 1)) (Fin (l + 1)) ℚ := Matrix.of (fun s a =>
    if hs : s.val < l then
      if ha : a.val < l then mu ⟨a.val, by omega⟩ ⟨s.val, by omega⟩ else mu i ⟨s.val, by omega⟩
    else if a.val < l then 0 else 1)
  let PC : Matrix (Fin (l + 1)) (Fin (l + 1)) ℚ := Matrix.of (fun s b =>
    if hs : s.val < l then
      if hb : b.val < l then mu ⟨b.val, by omega⟩ ⟨s.val, by omega⟩ else mu j ⟨s.val, by omega⟩
    else if b.val < l then 0 else 1)
  let tailVal : ℚ := ∑ r : Fin k, if l ≤ r.val then mu i r * mu j r * normSqQ (bstar r) else 0
  let diagVec : Fin (l + 1) → ℚ := fun s =>
    if hs : s.val < l then normSqQ (bstar ⟨s.val, by omega⟩) else tailVal
  let Dl : Matrix (Fin (l + 1)) (Fin (l + 1)) ℚ := Matrix.diagonal diagVec
  have hPA_tri : PA.BlockTriangular id := by
    intro s a hsa
    simp only [PA, Matrix.of_apply]
    have hlt : a.val < s.val := hsa
    have ha_lt : a.val < l := by omega
    by_cases hs_lt : s.val < l
    · simp only [hs_lt, ha_lt, ↓reduceDIte]
      exact hupper ⟨a.val, by omega⟩ ⟨s.val, by omega⟩ hlt
    · simp only [hs_lt, ha_lt, ↓reduceDIte, ↓reduceIte]
  have hPC_tri : PC.BlockTriangular id := by
    intro s b hsb
    simp only [PC, Matrix.of_apply]
    have hlt : b.val < s.val := hsb
    have hb_lt : b.val < l := by omega
    by_cases hs_lt : s.val < l
    · simp only [hs_lt, hb_lt, ↓reduceDIte]
      exact hupper ⟨b.val, by omega⟩ ⟨s.val, by omega⟩ hlt
    · simp only [hs_lt, hb_lt, ↓reduceDIte, ↓reduceIte]
  have hPA_det : PA.det = 1 := by
    rw [Matrix.det_of_upperTriangular hPA_tri]
    apply Finset.prod_eq_one; intro s _
    simp only [PA, Matrix.of_apply]
    by_cases hs : s.val < l
    · simp only [hs, ↓reduceDIte]; exact hdiag _
    · simp only [hs, ↓reduceDIte, ↓reduceIte]
  have hPC_det : PC.det = 1 := by
    rw [Matrix.det_of_upperTriangular hPC_tri]
    apply Finset.prod_eq_one; intro s _
    simp only [PC, Matrix.of_apply]
    by_cases hs : s.val < l
    · simp only [hs, ↓reduceDIte]; exact hdiag _
    · simp only [hs, ↓reduceDIte, ↓reduceIte]
  have hG_eq : (Int.castRingHom ℚ).mapMatrix G = PAᵀ * (Dl * PC) := by
    ext a b
    rw [show (Dl * PC) = Matrix.of (fun s b => diagVec s * PC s b) by
      ext s b'; simp [Dl, Matrix.diagonal_mul]]
    simp only [G, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply,
               Matrix.transpose_apply, eq_intCast]
    have hsum_split : ∀ (f : Fin (l + 1) → ℚ),
        ∑ s : Fin (l + 1), f s =
          (∑ s : Fin (l + 1), if s.val < l then f s else 0) + f ⟨l, Nat.lt_succ_self l⟩ := by
      intro f
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ⟨l, Nat.lt_succ_self l⟩)]
      congr 1
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext s; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and, ne_eq, Fin.ext_iff]
      have hs : s.val < l + 1 := s.isLt
      omega
    have hlt_sum : ∀ (u v : Fin k),
        (∑ s : Fin (l + 1), if hs : s.val < l then
            mu u ⟨s.val, Nat.lt_trans hs hl⟩ * (normSqQ (bstar ⟨s.val, Nat.lt_trans hs hl⟩) * mu v ⟨s.val, Nat.lt_trans hs hl⟩) else 0) =
        ∑ r : Fin k, if r.val < l then mu u r * mu v r * normSqQ (bstar r) else 0 := by
      intro u v
      have hL : (∑ s : Fin (l + 1), if hs : s.val < l then
            mu u ⟨s.val, Nat.lt_trans hs hl⟩ * (normSqQ (bstar ⟨s.val, Nat.lt_trans hs hl⟩) * mu v ⟨s.val, Nat.lt_trans hs hl⟩) else 0) =
          ∑ s ∈ Finset.univ.filter (fun s : Fin (l + 1) => s.val < l),
            if hs : s.val < l then
              mu u ⟨s.val, Nat.lt_trans hs hl⟩ * (normSqQ (bstar ⟨s.val, Nat.lt_trans hs hl⟩) * mu v ⟨s.val, Nat.lt_trans hs hl⟩) else 0 := by
        rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro s _
        by_cases hs : s.val < l <;> simp [hs]
      rw [hL, ← Finset.sum_filter]
      refine Finset.sum_bij (fun s hs => ⟨s.val, Nat.lt_trans (Finset.mem_filter.mp hs).2 hl⟩) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact hs
      · intro s1 _ s2 _ h; exact Fin.ext (Fin.mk.inj h)
      · intro r hr
        have hrlt : r.val < l := (Finset.mem_filter.mp hr).2
        refine ⟨⟨r.val, Nat.lt_succ_of_lt hrlt⟩, by simp [hrlt], Fin.ext rfl⟩
      · intro s hs
        have hslt : s.val < l := (Finset.mem_filter.mp hs).2
        simp only [hslt, ↓reduceDIte]; ring
    have hlt_eq_full : ∀ (u v : Fin k), u.val < l ∨ v.val < l →
        (∑ r : Fin k, if r.val < l then mu u r * mu v r * normSqQ (bstar r) else 0) =
        ∑ r : Fin k, mu u r * mu v r * normSqQ (bstar r) := by
      intro u v huv
      apply Finset.sum_congr rfl; intro r _
      by_cases hr : r.val < l
      · simp [hr]
      · simp only [hr, ↓reduceIte]
        rcases huv with hu | hv
        · rw [hupper u r (show u.val < r.val by omega), zero_mul, zero_mul]
        · rw [hupper v r (show v.val < r.val by omega), mul_zero, zero_mul]
    rw [hsum_split]
    by_cases ha : a.val < l <;> by_cases hb : b.val < l
    · simp only [vecA, vecC, ha, hb, ↓reduceDIte, hdot]
      have hlast : PA ⟨l, Nat.lt_succ_self l⟩ a * (diagVec ⟨l, Nat.lt_succ_self l⟩ * PC ⟨l, Nat.lt_succ_self l⟩ b) = 0 := by
        simp [PA, ha]
      rw [hlast, add_zero]
      have h1 : (∑ s : Fin (l + 1), if s.val < l then PA s a * (diagVec s * PC s b) else 0) =
          ∑ s : Fin (l + 1), if hs : s.val < l then
            mu ⟨a.val, Nat.lt_trans ha hl⟩ ⟨s.val, Nat.lt_trans hs hl⟩ *
              (normSqQ (bstar ⟨s.val, Nat.lt_trans hs hl⟩) * mu ⟨b.val, Nat.lt_trans hb hl⟩ ⟨s.val, Nat.lt_trans hs hl⟩) else 0 := by
        apply Finset.sum_congr rfl; intro s _
        by_cases hs : s.val < l <;> simp [PA, PC, diagVec, hs, ha, hb]
      rw [h1, hlt_sum, hlt_eq_full _ _ (Or.inl ha)]
    · simp only [vecA, vecC, ha, hb, ↓reduceDIte, hdot]
      have hlast : PA ⟨l, Nat.lt_succ_self l⟩ a * (diagVec ⟨l, Nat.lt_succ_self l⟩ * PC ⟨l, Nat.lt_succ_self l⟩ b) = 0 := by
        simp [PA, ha]
      rw [hlast, add_zero]
      have h1 : (∑ s : Fin (l + 1), if s.val < l then PA s a * (diagVec s * PC s b) else 0) =
          ∑ s : Fin (l + 1), if hs : s.val < l then
            mu ⟨a.val, Nat.lt_trans ha hl⟩ ⟨s.val, Nat.lt_trans hs hl⟩ *
              (normSqQ (bstar ⟨s.val, Nat.lt_trans hs hl⟩) * mu j ⟨s.val, Nat.lt_trans hs hl⟩) else 0 := by
        apply Finset.sum_congr rfl; intro s _
        by_cases hs : s.val < l <;> simp [PA, PC, diagVec, hs, ha, hb]
      rw [h1, hlt_sum, hlt_eq_full _ _ (Or.inl ha)]
    · simp only [vecA, vecC, ha, hb, ↓reduceDIte, hdot]
      have hlast : PA ⟨l, Nat.lt_succ_self l⟩ a * (diagVec ⟨l, Nat.lt_succ_self l⟩ * PC ⟨l, Nat.lt_succ_self l⟩ b) = 0 := by
        simp [PC, hb]
      rw [hlast, add_zero]
      have h1 : (∑ s : Fin (l + 1), if s.val < l then PA s a * (diagVec s * PC s b) else 0) =
          ∑ s : Fin (l + 1), if hs : s.val < l then
            mu i ⟨s.val, Nat.lt_trans hs hl⟩ *
              (normSqQ (bstar ⟨s.val, Nat.lt_trans hs hl⟩) * mu ⟨b.val, Nat.lt_trans hb hl⟩ ⟨s.val, Nat.lt_trans hs hl⟩) else 0 := by
        apply Finset.sum_congr rfl; intro s _
        by_cases hs : s.val < l <;> simp [PA, PC, diagVec, hs, ha, hb]
      rw [h1, hlt_sum, hlt_eq_full _ _ (Or.inr hb)]
    · simp only [vecA, vecC, ha, hb, ↓reduceDIte, hdot]
      have hlast : PA ⟨l, Nat.lt_succ_self l⟩ a * (diagVec ⟨l, Nat.lt_succ_self l⟩ * PC ⟨l, Nat.lt_succ_self l⟩ b) = tailVal := by
        simp [PA, PC, diagVec, ha, hb]
      rw [hlast]
      have h1 : (∑ s : Fin (l + 1), if s.val < l then PA s a * (diagVec s * PC s b) else 0) =
          ∑ s : Fin (l + 1), if hs : s.val < l then
            mu i ⟨s.val, Nat.lt_trans hs hl⟩ * (normSqQ (bstar ⟨s.val, Nat.lt_trans hs hl⟩) * mu j ⟨s.val, Nat.lt_trans hs hl⟩) else 0 := by
        apply Finset.sum_congr rfl; intro s _
        by_cases hs : s.val < l <;> simp [PA, PC, diagVec, hs, ha, hb]
      rw [h1, hlt_sum]
      dsimp only [tailVal]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r _
      by_cases hr : r.val < l
      · have hnot : ¬(l ≤ r.val) := by omega
        simp [hr, hnot]
      · have hge : l ≤ r.val := by omega
        simp [hr, hge]
  have hdet : (G.det : ℚ) = Dl.det := by
    have hmap := congrArg Matrix.det hG_eq
    rw [← RingHom.map_det (Int.castRingHom ℚ) G] at hmap
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hPA_det, hPC_det, one_mul, mul_one] at hmap
    exact hmap
  rw [hdet, Matrix.det_diagonal]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ ⟨l, Nat.lt_succ_self l⟩)]
  have hdiag_last : diagVec ⟨l, Nat.lt_succ_self l⟩ = tailVal := by simp [diagVec]
  rw [hdiag_last]
  congr 1
  refine Finset.prod_bij (fun s hs => ⟨s.val, by
      have hne : s ≠ ⟨l, Nat.lt_succ_self l⟩ := (Finset.mem_erase.mp hs).1
      have : s.val ≠ l := fun h => hne (Fin.ext h)
      omega⟩) ?_ ?_ ?_ ?_
  · intro s hs
    have hne : s ≠ ⟨l, Nat.lt_succ_self l⟩ := (Finset.mem_erase.mp hs).1
    have : s.val ≠ l := fun h => hne (Fin.ext h)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro s1 _ s2 _ h; exact Fin.ext (Fin.mk.inj h)
  · intro r hr
    have hrlt : r.val < l := (Finset.mem_filter.mp hr).2
    refine ⟨⟨r.val, by omega⟩, by simp [Fin.ext_iff]; omega, Fin.ext rfl⟩
  · intro s hs
    have hne : s ≠ ⟨l, Nat.lt_succ_self l⟩ := (Finset.mem_erase.mp hs).1
    have : s.val ≠ l := fun h => hne (Fin.ext h)
    have hlt : s.val < l := by omega
    simp [diagVec, hlt]

theorem GSWitness.gram_det_int {k : Nat} {basis0 : Basis k} {st : LLLState k}
    {bstar mu} (gs : GSWitness basis0 st bstar mu) (l : Nat) (hl : l < k)
    (i j : Fin k) (_hi : l ≤ i.val) (_hj : l ≤ j.val) :
    ∃ z : Int, (z : ℚ) =
      (st.d l : ℚ) * ∑ r : Fin k, if l ≤ r.val then mu i r * mu j r * normSqQ (bstar r) else 0 := by
  rw [gs.d_prod l (by omega)]
  exact gram_det_int_raw st.B bstar mu gs.diag_one gs.upper_zero gs.dot_eq l hl i j

end HermiteSVP.LLL12
