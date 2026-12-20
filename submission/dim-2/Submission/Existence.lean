import Challenge
import Mathlib.Data.Fintype.Pigeonhole

namespace HermiteSVP.Enum23

/-- 1D Dirichlet pigeonhole: for any `x : Int`, `L ≥ 1`, and `K ≥ 1`, there exist integers
`1 ≤ q ≤ K` and `p` with `|p| ≤ K` (when `|x| ≤ L`) such that `|q * x - p * L| * K < L`. -/
theorem dirichlet_1d {x L K : Int} (hL : 0 < L) (hK : 0 < K) (hx : |x| ≤ L) :
    ∃ q p : Int, 1 ≤ q ∧ q ≤ K ∧ |p| ≤ K ∧ |q * x - p * L| * K < L := by
  -- Map i ∈ Fin (K + 1) to bucket floor(((i * x) % L) * K / L) ∈ Fin K.
  let Kn : Nat := K.toNat
  have hKn : 0 < Kn := by omega
  have hKn_eq : (Kn : Int) = K := Int.toNat_of_nonneg (by omega)
  let r : Fin (Kn + 1) → Int := fun i => ((i.val : Int) * x) % L
  have hr_nonneg : ∀ i, 0 ≤ r i := fun i => Int.emod_nonneg _ (by omega)
  have hr_lt : ∀ i, r i < L := fun i => Int.emod_lt_of_pos _ hL
  let bucket : Fin (Kn + 1) → Fin Kn := fun i =>
    ⟨(r i * K / L).toNat, by
      have h1 : 0 ≤ r i * K / L := Int.ediv_nonneg (mul_nonneg (hr_nonneg i) (by omega)) (by omega)
      have h2 : r i * K < L * K := mul_lt_mul_of_pos_right (hr_lt i) hK
      have h3 : r i * K / L < K := by
        rw [Int.ediv_lt_iff_lt_mul hL]; linarith
      omega⟩
  have hcard : Fintype.card (Fin Kn) < Fintype.card (Fin (Kn + 1)) := by simp
  obtain ⟨i, j, hij, hbij⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  -- WLOG i < j
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm hbij.symm (by omega)
  have hq_pos : 1 ≤ (j.val : Int) - (i.val : Int) := by omega
  have hq_le : (j.val : Int) - (i.val : Int) ≤ K := by omega
  let q : Int := (j.val : Int) - (i.val : Int)
  let p : Int := ((j.val : Int) * x) / L - ((i.val : Int) * x) / L
  have hdiff : q * x - p * L = r j - r i := by
    have hj := Int.emod_add_mul_ediv ((j.val : Int) * x) L
    have hi := Int.emod_add_mul_ediv ((i.val : Int) * x) L
    dsimp only [q, p, r]
    linarith
  have hbe : r i * K / L = r j * K / L := by
    have h1 := congrArg Fin.val hbij
    dsimp only [bucket] at h1
    have hni : 0 ≤ r i * K / L := Int.ediv_nonneg (mul_nonneg (hr_nonneg i) (by omega)) (by omega)
    have hnj : 0 ≤ r j * K / L := Int.ediv_nonneg (mul_nonneg (hr_nonneg j) (by omega)) (by omega)
    omega
  have hrem_bound : |r j - r i| * K < L := by
    have hri := Int.emod_add_mul_ediv (r i * K) L
    have hrj := Int.emod_add_mul_ediv (r j * K) L
    have hmi0 := Int.emod_nonneg (r i * K) (by omega : L ≠ 0)
    have hmi1 := Int.emod_lt_of_pos (r i * K) hL
    have hmj0 := Int.emod_nonneg (r j * K) (by omega : L ≠ 0)
    have hmj1 := Int.emod_lt_of_pos (r j * K) hL
    have hsub : (r j - r i) * K = (r j * K) % L - (r i * K) % L := by
      rw [hbe] at hri; linarith
    have habs : |(r j - r i) * K| < L := by
      rw [hsub, abs_lt]; constructor <;> omega
    rwa [abs_mul, abs_of_pos hK] at habs
  have hp_bound : |p| ≤ K := by
    have hqx : |q * x| ≤ q * L := by
      rw [abs_mul, abs_of_pos (by omega : 0 < q)]
      exact mul_le_mul_of_nonneg_left hx (by omega)
    have hr_abs : |r j - r i| < L := by
      have h1 : |r j - r i| * 1 ≤ |r j - r i| * K :=
        mul_le_mul_of_nonneg_left (by omega) (abs_nonneg _)
      linarith
    have hpL : |p * L| < (q + 1) * L := by
      have h1 : p * L = q * x - (r j - r i) := by linarith
      rw [h1]
      calc |q * x - (r j - r i)| ≤ |q * x| + |r j - r i| := abs_sub _ _
        _ < q * L + L := by linarith
        _ = (q + 1) * L := by ring
    rw [abs_mul, abs_of_pos hL] at hpL
    have hlt_p : |p| < q + 1 := lt_of_mul_lt_mul_right hpL (by omega)
    omega
  refine ⟨q, p, hq_pos, hq_le, hp_bound, ?_⟩
  rw [hdiff]
  exact hrem_bound

/-- Core 2×2 bound when `|c| = L` is the maximum entry magnitude (with `L ≤ 131071`, `D = |a*d - b*c| ≥ 1`).
Produces `c0 ∈ [0, 2047]`, `|c1| ≤ 2047`, `(c0, c1) ≠ (0, 0)` with
`100^2 * ((c0*a + c1*b)^2 + (c0*c + c1*d)^2) ≤ 9057^2 * D`. -/
private theorem exists_short_given_max_col {a b c d : Int}
    (hdet : a * d - b * c ≠ 0)
    (hL : 0 < |c|) (hL_le : |c| ≤ 131071)
    (ha : |a| ≤ |c|) (hb : |b| ≤ |c|) (hd : |d| ≤ |c|) :
    ∃ c0 c1 : Int, 0 ≤ c0 ∧ c0 ≤ 2047 ∧ -2047 ≤ c1 ∧ c1 ≤ 2047 ∧
      (c0 ≠ 0 ∨ c1 ≠ 0) ∧
      100^2 * ((c0 * a + c1 * b)^2 + (c0 * c + c1 * d)^2) ≤ 9057^2 * |a * d - b * c| := by
  set L : Int := |c|
  set D : Int := |a * d - b * c|
  have hD : 1 ≤ D := by
    have : D ≠ 0 := abs_ne_zero.mpr hdet
    have : 0 ≤ D := abs_nonneg _
    omega
  -- Case 1: L^2 ≤ 100 * D -> column 0 `(c0=1, c1=0)` already has norm^2 ≤ 2 * L^2 ≤ 200 * D.
  by_cases hsmall : L^2 ≤ 100 * D
  · refine ⟨1, 0, by omega, by omega, by omega, by omega, Or.inl (by omega), ?_⟩
    have ha2 : a^2 ≤ L^2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hc2 : c^2 = L^2 := (sq_abs c).symm
    have hnorm : (1 * a + 0 * b)^2 + (1 * c + 0 * d)^2 ≤ 2 * L^2 := by nlinarith
    nlinarith
  -- Choose K = min(2047, floor(sqrt(L^2 / D))) ≥ 10
  let s : Nat := Nat.sqrt ((L^2 / D).toNat)
  let K : Int := min 2047 (s : Int)
  have hLD : 100 ≤ L^2 / D := by
    have h1 : 100 * D ≤ L^2 := by omega
    exact (Int.le_ediv_iff_mul_le (by omega)).mpr (by linarith)
  have hs10 : 10 ≤ s := by
    have : 10 * 10 ≤ (L^2 / D).toNat := by omega
    exact Nat.le_sqrt.mpr this
  have hK_pos : 0 < K := by omega
  have hK_le : K ≤ 2047 := min_le_left _ _
  have hK_ge10 : 10 ≤ K := by omega
  have hs_sq_le : (s : Int)^2 ≤ L^2 / D := by
    have h1 := Nat.sqrt_le ((L^2 / D).toNat)
    have h2 : (s : Int) * (s : Int) ≤ ((L^2 / D).toNat : Int) := by exact_mod_cast h1
    have h3 : 0 ≤ L^2 / D := by omega
    nlinarith [Int.toNat_of_nonneg h3]
  have hs_lt_succ : L^2 / D < ((s : Int) + 1)^2 := by
    have h1 := Nat.lt_succ_sqrt ((L^2 / D).toNat)
    have h2 : ((L^2 / D).toNat : Int) < ((s : Int) + 1) * ((s : Int) + 1) := by exact_mod_cast h1
    have h3 : 0 ≤ L^2 / D := by omega
    nlinarith [Int.toNat_of_nonneg h3]
  have hKD_le : K^2 * D ≤ L^2 := by
    have h1 : K^2 ≤ (s : Int)^2 := pow_le_pow_left₀ (by omega) (min_le_right _ _) 2
    have h2 : (L^2 / D) * D ≤ L^2 := by
      have := Int.emod_add_mul_ediv (L^2) D
      have := Int.emod_nonneg (L^2) (by omega : D ≠ 0)
      nlinarith
    nlinarith
  -- Apply 1D Dirichlet to d and c: find 1 ≤ q ≤ K, |p| ≤ K with |q*d - p*c| * K < L
  have hc_sign : c = L ∨ c = -L := by
    rcases le_or_gt 0 c with h | h
    · left; exact (abs_of_nonneg h).symm
    · right; rw [show L = -c from abs_of_neg h]; ring
  obtain ⟨q, p, hq1, hqK, hpK, hdir⟩ := dirichlet_1d hL hK_pos hd
  -- Set (c0, c1) so that w_y = c0*c + c1*d = ±(q*d - p*c), with c0 ≥ 0.
  -- Notice: if c = L: (-p)*c + q*d = q*d - p*L. If -p ≥ 0, use (-p, q); else use (p, -q).
  -- If c = -L: p*c + q*d = q*d - p*L. If p ≥ 0, use (p, q); else use (-p, -q).
  have hpair : ∃ c0 c1 : Int, 0 ≤ c0 ∧ c0 ≤ K ∧ -K ≤ c1 ∧ c1 ≤ K ∧ (c0 ≠ 0 ∨ c1 ≠ 0) ∧
      |c0 * c + c1 * d| * K < L ∧ |c1| = q := by
    rcases hc_sign with hcL | hcL
    · by_cases hp0 : p ≤ 0
      · refine ⟨-p, q, by omega, by rw [abs_le] at hpK; omega, by omega, by omega,
          Or.inr (by omega), ?_, abs_of_pos (by omega)⟩
        rw [hcL, show (-p) * L + q * d = q * d - p * L by ring]; exact hdir
      · refine ⟨p, -q, by omega, by rw [abs_le] at hpK; omega, by omega, by omega,
          Or.inr (by omega), ?_, by rw [abs_neg]; exact abs_of_pos (by omega)⟩
        rw [hcL, show p * L + (-q) * d = -(q * d - p * L) by ring, abs_neg]; exact hdir
    · by_cases hp0 : 0 ≤ p
      · refine ⟨p, q, by omega, by rw [abs_le] at hpK; omega, by omega, by omega,
          Or.inr (by omega), ?_, abs_of_pos (by omega)⟩
        rw [hcL, show p * (-L) + q * d = q * d - p * L by ring]; exact hdir
      · refine ⟨-p, -q, by omega, by rw [abs_le] at hpK; omega, by omega, by omega,
          Or.inr (by omega), ?_, by rw [abs_neg]; exact abs_of_pos (by omega)⟩
        rw [hcL, show (-p) * (-L) + (-q) * d = -(q * d - p * L) by ring, abs_neg]; exact hdir
  obtain ⟨c0, c1, hc0_0, hc0_K, hc1_lo, hc1_hi, hne, hwy_dir, hc1_abs⟩ := hpair
  set wx : Int := c0 * a + c1 * b
  set wy : Int := c0 * c + c1 * d
  -- Exact identity: c * wx = a * wy - c1 * (a * d - b * c)
  have hid : c * wx = a * wy - c1 * (a * d - b * c) := by
    dsimp only [wx, wy]; ring
  have hwx_bound : L * |wx| ≤ L * |wy| + K * D := by
    have h1 : L * |wx| = |c * wx| := by rw [abs_mul]
    rw [h1, hid]
    calc |a * wy - c1 * (a * d - b * c)|
        ≤ |a * wy| + |c1 * (a * d - b * c)| := abs_sub _ _
      _ = |a| * |wy| + |c1| * D := by rw [abs_mul, abs_mul]
      _ ≤ L * |wy| + K * D := by
          have h1 := mul_le_mul_of_nonneg_right ha (abs_nonneg wy)
          have h2 : |c1| * D ≤ K * D := mul_le_mul_of_nonneg_right (by omega) (by omega)
          linarith
  have hwy_le : |wy| * K ≤ L - 1 := by omega
  -- Multiply (wx^2 + wy^2) by L^2 * K^2
  have hwx2 : L^2 * wx^2 ≤ (L * |wy| + K * D)^2 := by
    have h1 : L^2 * wx^2 = (L * |wx|)^2 := by rw [mul_pow, sq_abs wx]
    rw [h1]
    exact pow_le_pow_left₀ (mul_nonneg (by omega) (abs_nonneg _)) hwx_bound 2
  have hsum : L^2 * K^2 * (wx^2 + wy^2) ≤ 2 * L^2 * (L - 1)^2 + 2 * L^2 * K^2 * D + K^4 * D^2 := by
    have hwy_sq : K^2 * wy^2 ≤ (L - 1)^2 := by
      have h1 : K^2 * wy^2 = (|wy| * K)^2 := by rw [mul_pow, sq_abs]; ring
      rw [h1]
      exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (by omega)) hwy_le 2
    have hcross : 2 * L * |wy| * (K * D) ≤ 2 * L^2 * D := by
      have : |wy| * K ≤ L := by omega
      have hLD0 : 0 ≤ 2 * L * D := by positivity
      calc 2 * L * |wy| * (K * D) = (2 * L * D) * (|wy| * K) := by ring
        _ ≤ (2 * L * D) * L := mul_le_mul_of_nonneg_left this hLD0
        _ = 2 * L^2 * D := by ring
    have hL2 : 0 ≤ L^2 := sq_nonneg L
    have hK2 : 0 ≤ K^2 := sq_nonneg K
    have h1 : L^2 * K^2 * wx^2 ≤ K^2 * (L * |wy| + K * D)^2 := by
      calc L^2 * K^2 * wx^2 = K^2 * (L^2 * wx^2) := by ring
        _ ≤ K^2 * (L * |wy| + K * D)^2 := mul_le_mul_of_nonneg_left hwx2 hK2
    have h2 : K^2 * (L * |wy| + K * D)^2 = L^2 * (K^2 * wy^2) + K^2 * (2 * L * |wy| * (K * D)) + K^4 * D^2 := by
      rw [← sq_abs wy]; ring
    have h3 : L^2 * (K^2 * wy^2) ≤ L^2 * (L - 1)^2 := mul_le_mul_of_nonneg_left hwy_sq hL2
    have h4 : K^2 * (2 * L * |wy| * (K * D)) ≤ K^2 * (2 * L^2 * D) := mul_le_mul_of_nonneg_left hcross hK2
    have h5 : L^2 * K^2 * wy^2 ≤ L^2 * (L - 1)^2 := by
      calc L^2 * K^2 * wy^2 = L^2 * (K^2 * wy^2) := by ring
        _ ≤ L^2 * (L - 1)^2 := h3
    linarith
  -- Now compare against 9057^2 / 100^2 * D!
  have hgoal : 100^2 * (wx^2 + wy^2) ≤ 9057^2 * D := by
    suffices hsuff : L^2 * K^2 * (100^2 * (wx^2 + wy^2)) ≤ L^2 * K^2 * (9057^2 * D) by
      have hpos : 0 < L^2 * K^2 := by positivity
      nlinarith
    by_cases hcap : (s : Int) ≤ 2047
    · have hKs : K = (s : Int) := min_eq_right hcap
      have hL2_lt : L^2 < (K + 1)^2 * D := by
        rw [hKs]
        have := (Int.ediv_lt_iff_lt_mul (by omega : 0 < D)).mp hs_lt_succ
        linarith
      have hK4 : K^4 * D^2 ≤ L^2 * K^2 * D := by
        have h0 : 0 ≤ K^2 * D := by positivity
        calc K^4 * D^2 = (K^2 * D) * (K^2 * D) := by ring
          _ ≤ (K^2 * D) * L^2 := mul_le_mul_of_nonneg_left hKD_le h0
          _ = L^2 * K^2 * D := by ring
      have hLm1 : (L - 1)^2 ≤ L^2 := by
        have : 0 ≤ 2 * L - 1 := by omega
        linarith [show L^2 - (L - 1)^2 = 2 * L - 1 by ring]
      have hK1 : (K + 1)^2 ≤ 2 * K^2 := by
        have : 0 ≤ (K - 1)^2 - 2 := by
          have : 9 ≤ K - 1 := by omega
          have : 9 * 9 ≤ (K - 1) * (K - 1) := mul_le_mul this this (by omega) (by omega)
          linarith [show (K - 1)^2 = (K - 1) * (K - 1) by ring]
        linarith [show 2 * K^2 - (K + 1)^2 = (K - 1)^2 - 2 by ring]
      have hA : (L - 1)^2 ≤ 2 * K^2 * D := by
        have : (K + 1)^2 * D ≤ (2 * K^2) * D := mul_le_mul_of_nonneg_right hK1 (by omega)
        linarith
      have hB : 2 * L^2 * (L - 1)^2 ≤ 4 * L^2 * K^2 * D := by
        calc 2 * L^2 * (L - 1)^2 ≤ 2 * L^2 * (2 * K^2 * D) :=
              mul_le_mul_of_nonneg_left hA (by positivity)
          _ = 4 * L^2 * K^2 * D := by ring
      have hC : L^2 * K^2 * (wx^2 + wy^2) ≤ 7 * L^2 * K^2 * D := by linarith
      have hLK2D : 0 ≤ L^2 * K^2 * D := by positivity
      calc L^2 * K^2 * (100^2 * (wx^2 + wy^2))
          = 100^2 * (L^2 * K^2 * (wx^2 + wy^2)) := by ring
        _ ≤ 100^2 * (7 * L^2 * K^2 * D) := mul_le_mul_of_nonneg_left hC (by norm_num)
        _ = (100^2 * 7) * (L^2 * K^2 * D) := by ring
        _ ≤ 9057^2 * (L^2 * K^2 * D) := mul_le_mul_of_nonneg_right (by norm_num) hLK2D
        _ = L^2 * K^2 * (9057^2 * D) := by ring
    · have hKval : K = 2047 := min_eq_left (by omega)
      have hK4 : K^4 * D^2 ≤ L^2 * K^2 * D := by
        have h0 : 0 ≤ K^2 * D := by positivity
        calc K^4 * D^2 = (K^2 * D) * (K^2 * D) := by ring
          _ ≤ (K^2 * D) * L^2 := mul_le_mul_of_nonneg_left hKD_le h0
          _ = L^2 * K^2 * D := by ring
      have hLm1 : (L - 1)^2 ≤ 131070^2 :=
        pow_le_pow_left₀ (by omega) (by omega) 2
      rw [hKval] at hsum hK4 ⊢
      have hLm1D : (L - 1)^2 ≤ 131070^2 * D := by
        calc (L - 1)^2 ≤ 131070^2 * 1 := by linarith
          _ ≤ 131070^2 * D := mul_le_mul_of_nonneg_left hD (by norm_num)
      have hcomb : L^2 * 2047^2 * (wx^2 + wy^2) ≤ L^2 * (2 * 131070^2 + 3 * 2047^2) * D := by
        have h1 : 2 * L^2 * (L - 1)^2 ≤ 2 * L^2 * (131070^2 * D) :=
          mul_le_mul_of_nonneg_left hLm1D (by positivity)
        linarith
      have hnum : (100^2 : Int) * (2 * 131070^2 + 3 * 2047^2) ≤ 9057^2 * 2047^2 := by norm_num
      have hLD0 : 0 ≤ L^2 * D := by positivity
      calc L^2 * 2047^2 * (100^2 * (wx^2 + wy^2))
          = 100^2 * (L^2 * 2047^2 * (wx^2 + wy^2)) := by ring
        _ ≤ 100^2 * (L^2 * (2 * 131070^2 + 3 * 2047^2) * D) :=
            mul_le_mul_of_nonneg_left hcomb (by norm_num)
        _ = (100^2 * (2 * 131070^2 + 3 * 2047^2)) * (L^2 * D) := by ring
        _ ≤ (9057^2 * 2047^2) * (L^2 * D) := mul_le_mul_of_nonneg_right hnum hLD0
        _ = L^2 * 2047^2 * (9057^2 * D) := by ring
  exact ⟨c0, c1, hc0_0, by omega, by omega, by omega, hne, hgoal⟩

/-- Full symmetric Dirichlet existence theorem for any eligible 2×2 basis (`|B_{i,j}| ≤ 131071`). -/
theorem exists_dirichlet_short (basis : Basis 2) (input : RiscvDimensionInput 2 basis) :
    ∃ c0 c1 : Int, 0 ≤ c0 ∧ c0 ≤ 2047 ∧ -2047 ≤ c1 ∧ c1 ≤ 2047 ∧
      (c0 ≠ 0 ∨ c1 ≠ 0) ∧
      let wx := c0 * basis 0 0 + c1 * basis 0 1
      let wy := c0 * basis 1 0 + c1 * basis 1 1
      100^2 * (wx^2 + wy^2) ≤ 9057^2 * |basis.det| := by
  obtain ⟨hdet0, hfit⟩ := input
  have hbits : riscvDimensionEntryBits 2 = 17 := by decide
  rw [hbits] at hfit
  have hle : ∀ i j, |basis i j| ≤ 131071 := fun i j => by
    have h := hfit i j
    rw [← Int.natCast_natAbs]; omega
  set a := basis 0 0
  set b := basis 0 1
  set c := basis 1 0
  set d := basis 1 1
  have hdet_eq : basis.det = a * d - b * c := by
    simp [Matrix.det_fin_two, a, b, c, d]
  have hdet_ne : a * d - b * c ≠ 0 := by rwa [← hdet_eq]
  have hnz : 0 < |a| ∨ 0 < |b| ∨ 0 < |c| ∨ 0 < |d| := by
    by_contra h
    push_neg at h
    have ha0 : a = 0 := abs_nonpos_iff.mp h.1
    have hc0 : c = 0 := abs_nonpos_iff.mp h.2.2.1
    exact hdet_ne (by rw [ha0, hc0]; ring)
  rw [hdet_eq]
  -- Case split on which of |a|, |b|, |c|, |d| is maximum.
  by_cases h1 : |c| ≥ |a| ∧ |c| ≥ |b| ∧ |c| ≥ |d|
  · exact exists_short_given_max_col hdet_ne (by omega) (hle 1 0) h1.1 h1.2.1 h1.2.2
  · by_cases h2 : |a| ≥ |b| ∧ |a| ≥ |c| ∧ |a| ≥ |d|
    · -- Swap rows: (a, b, c, d) -> (c, d, a, b)
      have hdet' : c * b - d * a ≠ 0 := by intro h; exact hdet_ne (by linarith)
      obtain ⟨c0, c1, h0, h1', h2', h3', hne, hbd⟩ :=
        exists_short_given_max_col hdet' (by omega) (hle 0 0) h2.2.1 h2.2.2 h2.1
      refine ⟨c0, c1, h0, h1', h2', h3', hne, ?_⟩
      have hda : |c * b - d * a| = |a * d - b * c| := by
        rw [show c * b - d * a = -(a * d - b * c) by ring, abs_neg]
      rw [hda] at hbd
      linarith
    · by_cases h3 : |d| ≥ |a| ∧ |d| ≥ |b| ∧ |d| ≥ |c|
      · -- Swap columns: (a, b, c, d) -> (b, a, d, c), then map (c0, c1) -> (|c1|, sign*c0)
        have hdet' : b * c - a * d ≠ 0 := by intro h; exact hdet_ne (by linarith)
        obtain ⟨u0, u1, hu0, hu1, hu2, hu3, hne, hbd⟩ :=
          exists_short_given_max_col hdet' (by omega) (hle 1 1) h3.2.1 h3.1 h3.2.2
        have hda : |b * c - a * d| = |a * d - b * c| := by
          rw [show b * c - a * d = -(a * d - b * c) by ring, abs_neg]
        rw [hda] at hbd
        by_cases hsign : 0 ≤ u1
        · refine ⟨u1, u0, hsign, hu3, by omega, by omega, by omega, ?_⟩
          have h1e : u1 * a + u0 * b = u0 * b + u1 * a := by ring
          have h2e : u1 * c + u0 * d = u0 * d + u1 * c := by ring
          rw [h1e, h2e]; exact hbd
        · refine ⟨-u1, -u0, by omega, by omega, by omega, by omega, by omega, ?_⟩
          dsimp only
          have h1e : ((-u1) * a + (-u0) * b)^2 = (u0 * b + u1 * a)^2 := by ring
          have h2e : ((-u1) * c + (-u0) * d)^2 = (u0 * d + u1 * c)^2 := by ring
          rw [h1e, h2e]; exact hbd
      · -- |b| is maximum: swap both rows and columns: (a, b, c, d) -> (d, c, b, a)
        have hb_max : |b| ≥ |a| ∧ |b| ≥ |c| ∧ |b| ≥ |d| := by omega
        have hdet' : d * a - c * b ≠ 0 := by intro h; exact hdet_ne (by linarith)
        obtain ⟨u0, u1, hu0, hu1, hu2, hu3, hne, hbd⟩ :=
          exists_short_given_max_col hdet' (by omega) (hle 0 1) hb_max.2.2 hb_max.2.1 hb_max.1
        have hda : |d * a - c * b| = |a * d - b * c| := by
          rw [show d * a - c * b = a * d - b * c by ring]
        rw [hda] at hbd
        by_cases hsign : 0 ≤ u1
        · refine ⟨u1, u0, hsign, hu3, by omega, by omega, by omega, ?_⟩
          dsimp only
          have h1e : (u1 * a + u0 * b)^2 + (u1 * c + u0 * d)^2 =
              (u0 * d + u1 * c)^2 + (u0 * b + u1 * a)^2 := by ring
          rw [h1e]; exact hbd
        · refine ⟨-u1, -u0, by omega, by omega, by omega, by omega, by omega, ?_⟩
          dsimp only
          have h1e : ((-u1) * a + (-u0) * b)^2 + ((-u1) * c + (-u0) * d)^2 =
              (u0 * d + u1 * c)^2 + (u0 * b + u1 * a)^2 := by ring
          rw [h1e]; exact hbd

/-- Convert the integer squared-norm bound into `HermiteShortVector 9057 100`. -/
theorem shortVector_of_bound (basis : Basis 2) (c0 c1 : Int) (hne : c0 ≠ 0 ∨ c1 ≠ 0)
    (hdet : basis.det ≠ 0)
    (hbd : 100^2 * ((c0 * basis 0 0 + c1 * basis 0 1)^2 + (c0 * basis 1 0 + c1 * basis 1 1)^2) ≤
      9057^2 * |basis.det|) :
    HermiteShortVector 9057 100 basis
      (fun i => match i with | ⟨0, _⟩ => c0 * basis 0 0 + c1 * basis 0 1
                              | ⟨1, _⟩ => c0 * basis 1 0 + c1 * basis 1 1) := by
  let v : Vector 2 := fun i => match i with
    | ⟨0, _⟩ => c0 * basis 0 0 + c1 * basis 0 1
    | ⟨1, _⟩ => c0 * basis 1 0 + c1 * basis 1 1
  have hlat : InLattice basis v := by
    refine ⟨fun j => match j with | ⟨0, _⟩ => c0 | ⟨1, _⟩ => c1, fun i => ?_⟩
    fin_cases i <;> simp [v, Fin.sum_univ_two, mul_comm]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 : c0 * basis 0 0 + c1 * basis 0 1 = 0 := congrFun hv0 0
    have h1 : c0 * basis 1 0 + c1 * basis 1 1 = 0 := congrFun hv0 1
    have hd : basis.det = basis 0 0 * basis 1 1 - basis 0 1 * basis 1 0 := by
      simp [Matrix.det_fin_two]
    have hc0d : c0 * basis.det = 0 := by rw [hd]; linear_combination basis 1 1 * h0 - basis 0 1 * h1
    have hc1d : c1 * basis.det = 0 := by rw [hd]; linear_combination basis 0 0 * h1 - basis 1 0 * h0
    rcases hne with h | h
    · exact hdet ((mul_eq_zero.mp hc0d).resolve_left h)
    · exact hdet ((mul_eq_zero.mp hc1d).resolve_left h)
  have hnorm_eq : squaredNorm v = (c0 * basis 0 0 + c1 * basis 0 1)^2 +
      (c0 * basis 1 0 + c1 * basis 1 1)^2 := by
    simp [squaredNorm, v, Fin.sum_univ_two]
  refine ⟨hv_ne, hlat, ?_⟩
  unfold HermiteLengthBound
  rw [hnorm_eq]
  have hdet_pos : (0 : ℝ) ≤ (|basis.det| : ℝ) := by positivity
  have hsqrt_det : (|basis.det| : ℝ) ^ ((2 : ℝ)⁻¹) = Real.sqrt (|basis.det| : ℝ) := by
    rw [Real.sqrt_eq_rpow, one_div]
  rw [show ((2 : Nat) : ℝ) = (2 : ℝ) by norm_num, hsqrt_det]
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · norm_num only [Nat.cast_ofNat]
    rw [mul_pow, Real.sq_sqrt hdet_pos, div_pow, div_mul_eq_mul_div,
      le_div_iff₀ (by norm_num : (0 : ℝ) < (100 : ℝ)^2)]
    have hbd_r : ((100 : ℝ)^2) * (((c0 * basis 0 0 + c1 * basis 0 1)^2 +
        (c0 * basis 1 0 + c1 * basis 1 1)^2 : Int) : ℝ) ≤ (9057 : ℝ)^2 * (|basis.det| : ℝ) := by
      exact_mod_cast hbd
    linarith

end HermiteSVP.Enum23
