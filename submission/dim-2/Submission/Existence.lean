import Challenge
import Mathlib.Tactic

namespace HermiteSVP.Enum23

structure Vec2 where
  x : Int
  y : Int
  deriving DecidableEq

def Vec2.norm (v : Vec2) : Int := v.x * v.x + v.y * v.y
def Vec2.toVector (v : Vec2) : Vector 2 := fun i => if i.val = 0 then v.x else v.y

def linComb (basis : Basis 2) (c0 c1 : Int) : Vec2 :=
  ⟨c0 * basis 0 0 + c1 * basis 0 1, c0 * basis 1 0 + c1 * basis 1 1⟩

theorem inLattice_linComb (basis : Basis 2) (c0 c1 : Int) :
    InLattice basis (linComb basis c0 c1).toVector := by
  refine ⟨fun j => if j.val = 0 then c0 else c1, fun i => ?_⟩
  fin_cases i <;> simp [linComb, Vec2.toVector, Fin.sum_univ_two] <;> ring

theorem squaredNorm_toVector (v : Vec2) : squaredNorm v.toVector = v.norm := by
  simp [squaredNorm, Vec2.toVector, Vec2.norm, Fin.sum_univ_two]
  ring

/-- 1D Dirichlet pigeonhole: given integers `a, c` with `|a| ≤ |c|` and `|c| ≥ 1`, and `K ≥ 1`,
there exist integers `q, p` with `1 ≤ q ≤ K`, `|p| ≤ K`, and `|q * a - p * c| * K < |c|`. -/
private theorem dirichlet_1d (a c : Int) (hc : 1 ≤ |c|) (ha : |a| ≤ |c|) (K : Nat) (hK : 1 ≤ K) :
    ∃ q p : Int, 1 ≤ q ∧ q ≤ K ∧ |p| ≤ K ∧ |q * a - p * c| * (K : Int) < |c| := by
  set C : Nat := c.natAbs
  have hC_pos : 0 < C := by
    have : (C : Int) = |c| := (Int.abs_eq_natAbs c).symm
    omega
  have hC_eq : (C : Int) = |c| := (Int.abs_eq_natAbs c).symm
  -- Map j ∈ Fin (K + 1) to bucket (((j * a) % C).toNat * K) / C ∈ Fin K
  let bucket : Fin (K + 1) → Fin K := fun j =>
    let r : Nat := (((j.val : Int) * a) % (C : Int)).toNat
    have hr : r < C := by
      have h1 := Int.emod_nonneg ((j.val : Int) * a) (by omega : (C : Int) ≠ 0)
      have h2 := Int.emod_lt_of_pos ((j.val : Int) * a) (by omega : (0 : Int) < (C : Int))
      omega
    ⟨(r * K) / C, Nat.div_lt_of_lt_mul (by nlinarith)⟩
  have hcard : Fintype.card (Fin K) < Fintype.card (Fin (K + 1)) := by
    simp
  obtain ⟨j1, j2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  -- Order so i1 < i2
  have hpair : ∃ i1 i2 : Fin (K + 1), i1.val < i2.val ∧ bucket i1 = bucket i2 := by
    by_cases hlt : j1.val < j2.val
    · exact ⟨j1, j2, hlt, heq⟩
    · have hgt : j2.val < j1.val := by
        have : j1.val ≠ j2.val := fun h => hne (Fin.ext h)
        omega
      exact ⟨j2, j1, hgt, heq.symm⟩
  obtain ⟨i1, i2, hilt, hbeq⟩ := hpair
  set r1 : Int := ((i1.val : Int) * a) % (C : Int)
  set r2 : Int := ((i2.val : Int) * a) % (C : Int)
  have hr1_nn : 0 ≤ r1 := Int.emod_nonneg _ (by omega)
  have hr1_lt : r1 < (C : Int) := Int.emod_lt_of_pos _ (by omega)
  have hr2_nn : 0 ≤ r2 := Int.emod_nonneg _ (by omega)
  have hr2_lt : r2 < (C : Int) := Int.emod_lt_of_pos _ (by omega)
  have hdiv_eq : (r1.toNat * K) / C = (r2.toNat * K) / C := by
    have := congrArg Fin.val hbeq
    simpa [bucket, r1, r2] using this
  have hdiff_lt : |r2 - r1| * (K : Int) < (C : Int) := by
    have h1 := Nat.div_add_mod (r1.toNat * K) C
    have h2 := Nat.div_add_mod (r2.toNat * K) C
    have hm1 := Nat.mod_lt (r1.toNat * K) hC_pos
    have hm2 := Nat.mod_lt (r2.toNat * K) hC_pos
    have h1' : (r1.toNat : Int) * (K : Int) = (C : Int) * ((r1.toNat * K) / C : Nat) + ((r1.toNat * K) % C : Nat) := by
      exact_mod_cast h1.symm
    have h2' : (r2.toNat : Int) * (K : Int) = (C : Int) * ((r2.toNat * K) / C : Nat) + ((r2.toNat * K) % C : Nat) := by
      exact_mod_cast h2.symm
    have hr1_eq : (r1.toNat : Int) = r1 := Int.toNat_of_nonneg hr1_nn
    have hr2_eq : (r2.toNat : Int) = r2 := Int.toNat_of_nonneg hr2_nn
    rw [hr1_eq] at h1'
    rw [hr2_eq] at h2'
    rw [hdiv_eq] at h1'
    have hsub : (r2 - r1) * (K : Int) = ((r2.toNat * K) % C : Nat) - ((r1.toNat * K) % C : Nat) := by
      linarith
    have habs_lt : |(r2 - r1) * (K : Int)| < (C : Int) := by
      rw [hsub, abs_lt]
      constructor <;> omega
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg K)] at habs_lt
    exact habs_lt
  set q : Int := (i2.val : Int) - (i1.val : Int)
  have hq1 : 1 ≤ q := by omega
  have hqK : q ≤ (K : Int) := by
    have hi2 := i2.isLt
    omega
  set m : Int := ((i2.val : Int) * a) / (C : Int) - ((i1.val : Int) * a) / (C : Int)
  have hqa_sub : q * a - m * (C : Int) = r2 - r1 := by
    have hd1 := Int.emod_add_mul_ediv ((i1.val : Int) * a) (C : Int)
    have hd2 := Int.emod_add_mul_ediv ((i2.val : Int) * a) (C : Int)
    dsimp only [q, m, r1, r2]
    linarith
  set p : Int := if 0 ≤ c then m else -m
  have hpc : p * c = m * (C : Int) := by
    dsimp only [p]
    split
    · next h =>
      have : (C : Int) = c := by rw [hC_eq, abs_of_nonneg h]
      rw [this]
    · next h =>
      have : (C : Int) = -c := by rw [hC_eq, abs_of_neg (by omega)]
      rw [this]; ring
  have hwx : q * a - p * c = r2 - r1 := by rw [hpc]; exact hqa_sub
  have hwx_bound : |q * a - p * c| * (K : Int) < |c| := by
    rw [hwx, ← hC_eq]; exact hdiff_lt
  have hwx_lt_c : |q * a - p * c| < |c| := by
    have hnn : 0 ≤ |q * a - p * c| := abs_nonneg _
    have hK1 : (1 : Int) ≤ (K : Int) := by omega
    nlinarith
  have hp_bound : |p| ≤ (K : Int) := by
    have hmul : |p| * |c| < ((K : Int) + 1) * |c| := by
      have htri : |p * c| ≤ |q * a| + |q * a - p * c| := by
        have hpc' : p * c = q * a - (q * a - p * c) := by ring
        calc |p * c| = |q * a - (q * a - p * c)| := congrArg abs hpc'
          _ ≤ |q * a| + |q * a - p * c| := abs_sub (q * a) (q * a - p * c)
      rw [abs_mul, abs_mul, abs_of_nonneg (by omega : 0 ≤ q)] at htri
      have hqa_le : q * |a| ≤ (K : Int) * |c| := by
        calc q * |a| ≤ q * |c| := mul_le_mul_of_nonneg_left ha (by omega)
          _ ≤ (K : Int) * |c| := mul_le_mul_of_nonneg_right hqK (by omega)
      linarith
    have hp_lt : |p| < (K : Int) + 1 := by nlinarith
    omega
  exact ⟨q, p, hq1, hqK, hp_bound, hwx_bound⟩

/-- Given four integers `(a, b, c, d)` with `|c| = L = max(|a|,|b|,|c|,|d|) ≤ 131071` and
`D = a*d - b*c ≠ 0`, there exist `(q, p)` with `|q| ≤ 1023`, `|p| ≤ 1023`, `(q, p) ≠ (0, 0)`,
and `2000^2 * ((q*a + p*c)^2 + (q*b + p*d)^2) ≤ 362401^2 * |D|`. -/
private theorem dirichlet_2d_core (a b c d : Int)
    (hD_ne : a * d - b * c ≠ 0)
    (hL_hi : |c| ≤ 131071)
    (ha : |a| ≤ |c|) (hb : |b| ≤ |c|) (hd : |d| ≤ |c|) :
    ∃ q p : Int, |q| ≤ 1023 ∧ |p| ≤ 1023 ∧ (q ≠ 0 ∨ p ≠ 0) ∧
      (250 : Int) ^ 2 * ((q * a + p * c) ^ 2 + (q * b + p * d) ^ 2) ≤
        (45301 : Int) ^ 2 * |a * d - b * c| := by
  set L : Int := |c|
  set D : Int := |a * d - b * c|
  have hD_pos : 1 ≤ D := by
    have : 0 < |a * d - b * c| := abs_pos.mpr hD_ne
    omega
  have hL_pos : 1 ≤ L := by
    by_contra hle
    have hL0 : L = 0 := by have := abs_nonneg c; omega
    have hc0 : c = 0 := abs_eq_zero.mp hL0
    have ha0 : a = 0 := abs_eq_zero.mp (by have := abs_nonneg a; omega)
    rw [hc0, ha0] at hD_ne
    simp at hD_ne
  by_cases hsmall : L ^ 2 ≤ 1023 ^ 2 * D
  · -- Subcase A: L^2 ≤ 1023^2 * D
    by_cases htiny : L ^ 2 ≤ 100 * D
    · -- Just pick (q, p) = (0, 1) -> vector (c, d) has norm^2 ≤ 2*L^2 ≤ 200*D
      refine ⟨0, 1, by decide, by decide, Or.inr (by decide), ?_⟩
      have hc2 : c ^ 2 ≤ L ^ 2 := by rw [sq_abs]
      have hd2 : d ^ 2 ≤ L ^ 2 := by rw [← sq_abs d]; exact pow_le_pow_left₀ (abs_nonneg d) hd 2
      have hsum : (0 * a + 1 * c) ^ 2 + (0 * b + 1 * d) ^ 2 ≤ 2 * L ^ 2 := by nlinarith
      nlinarith
    · -- Pick K = Nat.sqrt ((L^2 / D).toNat): 10 ≤ K ≤ 1023 and K^2 * D ≤ L^2 < (K+1)^2 * D
      set Q : Nat := (L ^ 2 / D).toNat
      set K : Nat := Nat.sqrt Q
      have hQ_eq : (Q : Int) = L ^ 2 / D := by
        apply Int.toNat_of_nonneg
        exact Int.ediv_nonneg (sq_nonneg _) (by omega)
      have hK_sq_le : K ^ 2 ≤ Q := by rw [sq]; exact Nat.sqrt_le Q
      have hQ_lt_K1 : Q < (K + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt Q
      have hK_ge10 : 10 ≤ K := by
        have hQ_ge : 100 ≤ Q := by
          have : 100 * D ≤ L ^ 2 := by omega
          have hdiv : 100 ≤ L ^ 2 / D := (Int.le_ediv_iff_mul_le (by omega)).mpr (by linarith)
          omega
        have : 10 ≤ Nat.sqrt 100 := Nat.le_sqrt.mpr (by decide)
        exact le_trans this (Nat.sqrt_le_sqrt hQ_ge)
      have hK_le : K ≤ 1023 := by
        have hQ_le : Q ≤ 1023 ^ 2 := by
          have hdiv : L ^ 2 / D ≤ 1023 ^ 2 := by
            have hrem := Int.emod_add_mul_ediv (L ^ 2) D
            have hmn : 0 ≤ L ^ 2 % D := Int.emod_nonneg (L ^ 2) (by omega : D ≠ 0)
            nlinarith
          omega
        have h1 : K ^ 2 ≤ 1023 ^ 2 := le_trans hK_sq_le hQ_le
        by_contra hgt
        have : 1024 ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      have hKD_le : ((K : Int) ^ 2) * D ≤ L ^ 2 := by
        have h1 : (K : Int) ^ 2 ≤ L ^ 2 / D := by rw [← hQ_eq]; exact_mod_cast hK_sq_le
        exact (Int.le_ediv_iff_mul_le (by omega)).mp h1
      have hL_lt_K1D : L ^ 2 < ((K : Int) + 1) ^ 2 * D := by
        have h1 : L ^ 2 / D < ((K : Int) + 1) ^ 2 := by rw [← hQ_eq]; exact_mod_cast hQ_lt_K1
        have h2 : L ^ 2 / D + 1 ≤ ((K : Int) + 1) ^ 2 := by omega
        have hrem := Int.emod_add_mul_ediv (L ^ 2) D
        have hlt : L ^ 2 % D < D := Int.emod_lt_of_pos (L ^ 2) (by omega : 0 < D)
        nlinarith
      obtain ⟨q, p, hq1, hqK, hpK, hwx_lt⟩ := dirichlet_1d a c hL_pos ha K (by omega)
      refine ⟨q, -p, by rw [abs_of_nonneg (by omega)]; omega, by rw [abs_neg]; omega, Or.inl (by omega), ?_⟩
      set wx : Int := q * a + (-p) * c
      set wy : Int := q * b + (-p) * d
      have hwx_eq : wx = q * a - p * c := by dsimp only [wx]; ring
      have hwx_K : |wx| * (K : Int) < L := by rw [hwx_eq]; exact hwx_lt
      -- Identity: c * wy = d * wx - q * (a*d - b*c)
      have hid : c * wy = d * wx - q * (a * d - b * c) := by dsimp only [wx, wy]; ring
      have hwy_L : L * |wy| ≤ L * |wx| + (K : Int) * D := by
        have h1 : |c * wy| ≤ |d * wx| + |q * (a * d - b * c)| := by
          rw [hid]; exact abs_sub _ _
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by omega : 0 ≤ q)] at h1
        have h2 : |d| * |wx| ≤ L * |wx| := mul_le_mul_of_nonneg_right hd (abs_nonneg _)
        have h3 : q * D ≤ (K : Int) * D := mul_le_mul_of_nonneg_right hqK (by omega)
        dsimp only [L, D] at *; linarith
      -- Since K ≥ 10: (K+1)^2 ≤ 2 * K^2, so wx^2 * K^2 < L^2 < 2 * K^2 * D => wx^2 ≤ 2 * D
      have hwx2 : wx ^ 2 ≤ 2 * D := by
        have hsq : (|wx| * (K : Int)) ^ 2 < L ^ 2 := by
          have hnn : 0 ≤ |wx| * (K : Int) := by positivity
          nlinarith
        have hK12 : ((K : Int) + 1) ^ 2 ≤ 2 * (K : Int) ^ 2 := by nlinarith
        have hmul : wx ^ 2 * (K : Int) ^ 2 < 2 * D * (K : Int) ^ 2 := by
          have : (|wx| * (K : Int)) ^ 2 = wx ^ 2 * (K : Int) ^ 2 := by rw [mul_pow, sq_abs]
          nlinarith
        have hK2p : 0 < (K : Int) ^ 2 := by positivity
        nlinarith
      -- Also L^2 * wy^2 ≤ (L*|wx| + K*D)^2 ≤ 2*L^2*wx^2 + 2*K^2*D^2 ≤ 4*L^2*D + 2*L^2*D = 6*L^2*D
      have hwy2 : wy ^ 2 ≤ 6 * D := by
        have hsq : (L * |wy|) ^ 2 ≤ (L * |wx| + (K : Int) * D) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hwy_L 2
        have hcs : (L * |wx| + (K : Int) * D) ^ 2 ≤ 2 * (L * |wx|) ^ 2 + 2 * ((K : Int) * D) ^ 2 := by
          have : 0 ≤ (L * |wx| - (K : Int) * D) ^ 2 := sq_nonneg _
          linarith
        have h1 : (L * |wy|) ^ 2 = L ^ 2 * wy ^ 2 := by rw [mul_pow, sq_abs wy]
        have h2 : (L * |wx|) ^ 2 = L ^ 2 * wx ^ 2 := by rw [mul_pow, sq_abs wx]
        have h3 : ((K : Int) * D) ^ 2 = ((K : Int) ^ 2 * D) * D := by ring
        have h4 : ((K : Int) ^ 2 * D) * D ≤ L ^ 2 * D := mul_le_mul_of_nonneg_right hKD_le (by omega)
        have h5 : L ^ 2 * wx ^ 2 ≤ L ^ 2 * (2 * D) := mul_le_mul_of_nonneg_left hwx2 (sq_nonneg _)
        have h6 : L ^ 2 * wy ^ 2 ≤ L ^ 2 * (6 * D) := by linarith
        have hL2p : 0 < L ^ 2 := by positivity
        exact le_of_mul_le_mul_left h6 hL2p
      nlinarith
  · -- Subcase B: 1023^2 * D < L^2 — pick K = 1023
    have hbig : 1023 ^ 2 * D < L ^ 2 := by omega
    obtain ⟨q, p, hq1, hqK, hpK, hwx_lt⟩ := dirichlet_1d a c hL_pos ha 1023 (by decide)
    refine ⟨q, -p, by rw [abs_of_nonneg (by omega)]; exact hqK, by rw [abs_neg]; exact hpK, Or.inl (by omega), ?_⟩
    set wx : Int := q * a + (-p) * c
    set wy : Int := q * b + (-p) * d
    have hwx_eq : wx = q * a - p * c := by dsimp only [wx]; ring
    have hwx_K : |wx| * 1023 < L := by rw [hwx_eq]; simpa using hwx_lt
    have hid : c * wy = d * wx - q * (a * d - b * c) := by dsimp only [wx, wy]; ring
    have hwy_L : L * |wy| ≤ L * |wx| + 1023 * D := by
      have h1 : |c * wy| ≤ |d * wx| + |q * (a * d - b * c)| := by
        rw [hid]; exact abs_sub _ _
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by omega : 0 ≤ q)] at h1
      have h2 : |d| * |wx| ≤ L * |wx| := mul_le_mul_of_nonneg_right hd (abs_nonneg _)
      have h3 : q * D ≤ 1023 * D := mul_le_mul_of_nonneg_right hqK (by omega)
      dsimp only [L, D] at *; linarith
    -- Multiply by 1023^2 * L^2 > 0
    have hscale_pos : (0 : Int) < 1023 ^ 2 * L ^ 2 := by positivity
    have hwx_scaled : 1023 ^ 2 * L ^ 2 * wx ^ 2 ≤ L ^ 4 := by
      have h1 : (|wx| * 1023) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) (le_of_lt hwx_K) 2
      have h2 : (|wx| * 1023) ^ 2 = 1023 ^ 2 * wx ^ 2 := by rw [mul_pow, sq_abs]; ring
      rw [h2] at h1
      calc 1023 ^ 2 * L ^ 2 * wx ^ 2 = L ^ 2 * (1023 ^ 2 * wx ^ 2) := by ring
        _ ≤ L ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = L ^ 4 := by ring
    have hwy_scaled : 1023 ^ 2 * L ^ 2 * wy ^ 2 ≤ (L ^ 2 + 1023 ^ 2 * D) ^ 2 := by
      have h1 : 1023 * (L * |wy|) ≤ 1023 * (L * |wx| + 1023 * D) := by linarith
      have h2 : 1023 * (L * |wx| + 1023 * D) ≤ L ^ 2 + 1023 ^ 2 * D := by nlinarith
      have h3 : 1023 * (L * |wy|) ≤ L ^ 2 + 1023 ^ 2 * D := le_trans h1 h2
      have h4 : (1023 * (L * |wy|)) ^ 2 ≤ (L ^ 2 + 1023 ^ 2 * D) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h3 2
      have h5 : (1023 * (L * |wy|)) ^ 2 = 1023 ^ 2 * L ^ 2 * wy ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs wy]; ring
      linarith
    have hL2_le : L ^ 2 ≤ 131071 ^ 2 * D := by
      have h1 : L ^ 2 ≤ 131071 ^ 2 := pow_le_pow_left₀ (by omega) hL_hi 2
      calc L ^ 2 ≤ 131071 ^ 2 := h1
        _ = 131071 ^ 2 * 1 := by ring
        _ ≤ 131071 ^ 2 * D := mul_le_mul_of_nonneg_left hD_pos (by norm_num)
    have hsum_scaled : 1023 ^ 2 * L ^ 2 * (wx ^ 2 + wy ^ 2) ≤ (2 * 131071 ^ 2 + 3 * 1023 ^ 2) * L ^ 2 * D := by
      have hL4 : L ^ 4 ≤ 131071 ^ 2 * L ^ 2 * D := by
        calc L ^ 4 = L ^ 2 * L ^ 2 := by ring
          _ ≤ L ^ 2 * (131071 ^ 2 * D) := mul_le_mul_of_nonneg_left hL2_le (sq_nonneg _)
          _ = 131071 ^ 2 * L ^ 2 * D := by ring
      have hD2 : (1023 ^ 2 * D) ^ 2 ≤ 1023 ^ 2 * L ^ 2 * D := by
        calc (1023 ^ 2 * D) ^ 2 = (1023 ^ 2 * D) * (1023 ^ 2 * D) := by ring
          _ ≤ L ^ 2 * (1023 ^ 2 * D) := mul_le_mul_of_nonneg_right (le_of_lt hbig) (by positivity)
          _ = 1023 ^ 2 * L ^ 2 * D := by ring
      have hexp : L ^ 4 + (L ^ 2 + 1023 ^ 2 * D) ^ 2 =
          2 * L ^ 4 + 2 * 1023 ^ 2 * L ^ 2 * D + (1023 ^ 2 * D) ^ 2 := by ring
      linarith
    have hconst : (250 : Int) ^ 2 * (2 * 131071 ^ 2 + 3 * 1023 ^ 2) ≤ (45301 : Int) ^ 2 * 1023 ^ 2 := by norm_num
    have h250_nn : (0 : Int) ≤ (250 : Int) ^ 2 := by norm_num
    have hL2D_nn : 0 ≤ L ^ 2 * D := by positivity
    have hfinal_scaled : (1023 ^ 2 * L ^ 2) * ((250 : Int) ^ 2 * (wx ^ 2 + wy ^ 2)) ≤
        (1023 ^ 2 * L ^ 2) * ((45301 : Int) ^ 2 * D) := by
      calc (1023 ^ 2 * L ^ 2) * ((250 : Int) ^ 2 * (wx ^ 2 + wy ^ 2))
          = (250 : Int) ^ 2 * (1023 ^ 2 * L ^ 2 * (wx ^ 2 + wy ^ 2)) := by ring
        _ ≤ (250 : Int) ^ 2 * ((2 * 131071 ^ 2 + 3 * 1023 ^ 2) * L ^ 2 * D) :=
            mul_le_mul_of_nonneg_left hsum_scaled h250_nn
        _ = ((250 : Int) ^ 2 * (2 * 131071 ^ 2 + 3 * 1023 ^ 2)) * (L ^ 2 * D) := by ring
        _ ≤ ((45301 : Int) ^ 2 * 1023 ^ 2) * (L ^ 2 * D) :=
            mul_le_mul_of_nonneg_right hconst hL2D_nn
        _ = (1023 ^ 2 * L ^ 2) * ((45301 : Int) ^ 2 * D) := by ring
    exact le_of_mul_le_mul_left hfinal_scaled hscale_pos

/-- Every eligible full-rank 2×2 basis admits a nonzero integer combination `(c0, c1)`
with `0 ≤ c0 ≤ 1023`, `-1023 ≤ c1 ≤ 1023`, and `250^2 * w.norm ≤ 45301^2 * |basis.det|`. -/
theorem exists_dirichlet_short (basis : Basis 2)
    (hdet_ne : basis.det ≠ 0)
    (hbound : ∀ i j : Fin 2, |basis i j| < (2 : Int) ^ 17) :
    ∃ c0 c1 : Int,
      0 ≤ c0 ∧ c0 ≤ 1023 ∧
      -1023 ≤ c1 ∧ c1 ≤ 1023 ∧
      (c0 ≠ 0 ∨ c1 ≠ 0) ∧
      0 < (linComb basis c0 c1).norm ∧
      (250 : Int) ^ 2 * (linComb basis c0 c1).norm ≤ (45301 : Int) ^ 2 * |basis.det| := by
  set a := basis 0 0
  set c := basis 0 1
  set b := basis 1 0
  set d := basis 1 1
  have hdet_eq : basis.det = a * d - b * c := by
    rw [Matrix.det_fin_two]; ring
  have hD_ne : a * d - b * c ≠ 0 := by rw [← hdet_eq]; exact hdet_ne
  have ha_hi : |a| ≤ 131071 := by have h : |a| < (2 : Int) ^ 17 := hbound 0 0; omega
  have hc_hi : |c| ≤ 131071 := by have h : |c| < (2 : Int) ^ 17 := hbound 0 1; omega
  have hb_hi : |b| ≤ 131071 := by have h : |b| < (2 : Int) ^ 17 := hbound 1 0; omega
  have hd_hi : |d| ≤ 131071 := by have h : |d| < (2 : Int) ^ 17 := hbound 1 1; omega
  -- Find signed (q, p) with |q|, |p| ≤ 1023, (q, p) ≠ (0, 0)
  have hexists : ∃ q p : Int, |q| ≤ 1023 ∧ |p| ≤ 1023 ∧ (q ≠ 0 ∨ p ≠ 0) ∧
      (250 : Int) ^ 2 * ((q * a + p * c) ^ 2 + (q * b + p * d) ^ 2) ≤
        (45301 : Int) ^ 2 * |basis.det| := by
    rw [hdet_eq]
    by_cases h1 : |a| ≤ |c| ∧ |b| ≤ |c| ∧ |d| ≤ |c|
    · exact dirichlet_2d_core a b c d hD_ne hc_hi h1.1 h1.2.1 h1.2.2
    · by_cases h2 : |c| ≤ |a| ∧ |d| ≤ |a| ∧ |b| ≤ |a|
      · obtain ⟨p, q, hp, hq, hne, hle⟩ :=
          dirichlet_2d_core c d a b (by intro h; apply hD_ne; linarith) ha_hi h2.1 h2.2.1 h2.2.2
        refine ⟨q, p, hq, hp, hne.symm, ?_⟩
        have hdet_swap : |c * b - d * a| = |a * d - b * c| := by
          rw [show c * b - d * a = -(a * d - b * c) by ring, abs_neg]
        rw [hdet_swap] at hle
        convert hle using 2; ring
      · by_cases h3 : |b| ≤ |d| ∧ |a| ≤ |d| ∧ |c| ≤ |d|
        · obtain ⟨q, p, hq, hp, hne, hle⟩ :=
            dirichlet_2d_core b a d c (by intro h; apply hD_ne; linarith) hd_hi h3.1 h3.2.1 h3.2.2
          refine ⟨q, p, hq, hp, hne, ?_⟩
          have hdet_swap : |b * c - a * d| = |a * d - b * c| := by
            rw [show b * c - a * d = -(a * d - b * c) by ring, abs_neg]
          rw [hdet_swap] at hle
          convert hle using 2; ring
        · -- |b| is the maximum
          have h4 : |d| ≤ |b| ∧ |c| ≤ |b| ∧ |a| ≤ |b| := by omega
          obtain ⟨p, q, hp, hq, hne, hle⟩ :=
            dirichlet_2d_core d c b a (by intro h; apply hD_ne; linarith) hb_hi h4.1 h4.2.1 h4.2.2
          refine ⟨q, p, hq, hp, hne.symm, ?_⟩
          have hdet_swap : |d * a - c * b| = |a * d - b * c| := by
            rw [show d * a - c * b = a * d - b * c by ring]
          rw [hdet_swap] at hle
          convert hle using 2; ring
  obtain ⟨q, p, hq, hp, hne, hle⟩ := hexists
  -- Normalize sign so c0 ≥ 0
  have hnorm_choice : ∃ c0 c1 : Int, 0 ≤ c0 ∧ c0 ≤ 1023 ∧ -1023 ≤ c1 ∧ c1 ≤ 1023 ∧
      (c0 ≠ 0 ∨ c1 ≠ 0) ∧
      (250 : Int) ^ 2 * (linComb basis c0 c1).norm ≤ (45301 : Int) ^ 2 * |basis.det| := by
    by_cases hq0 : 0 ≤ q
    · refine ⟨q, p, hq0, (abs_le.mp hq).2, (abs_le.mp hp).1, (abs_le.mp hp).2, hne, ?_⟩
      simpa [linComb, Vec2.norm, sq, a, b, c, d] using hle
    · refine ⟨-q, -p, by omega, by have := (abs_le.mp hq).1; omega,
        by have := (abs_le.mp hp).2; omega, by have := (abs_le.mp hp).1; omega,
        by omega, ?_⟩
      have hsame : (linComb basis (-q) (-p)).norm = (q * a + p * c) ^ 2 + (q * b + p * d) ^ 2 := by
        simp only [linComb, Vec2.norm, a, b, c, d]; ring
      rw [hsame]; exact hle
  obtain ⟨c0, c1, hc0_lo, hc0_hi, hc1_lo, hc1_hi, hne', hbound_w⟩ := hnorm_choice
  have hw_pos : 0 < (linComb basis c0 c1).norm := by
    by_contra hle0
    have hnn : 0 ≤ (linComb basis c0 c1).norm := by unfold Vec2.norm; nlinarith
    have h0 : (linComb basis c0 c1).norm = 0 := by omega
    unfold linComb Vec2.norm at h0
    have hx0 : c0 * a + c1 * c = 0 := by nlinarith
    have hy0 : c0 * b + c1 * d = 0 := by nlinarith
    have hDc0 : (a * d - b * c) * c0 = 0 := by linear_combination d * hx0 - c * hy0
    have hDc1 : (a * d - b * c) * c1 = 0 := by linear_combination -b * hx0 + a * hy0
    have hc0_0 : c0 = 0 := (mul_eq_zero.mp hDc0).resolve_left hD_ne
    have hc1_0 : c1 = 0 := (mul_eq_zero.mp hDc1).resolve_left hD_ne
    omega
  exact ⟨c0, c1, hc0_lo, hc0_hi, hc1_lo, hc1_hi, hne', hw_pos, hbound_w⟩

/-- Any nonzero 2D lattice vector `w` with `250^2 * w.norm ≤ 45301^2 * |basis.det|` satisfies
`HermiteShortVector 45301 250 basis w.toVector`. -/
theorem short_of_norm_bound {basis : Basis 2} {w : Vec2}
    (hw_pos : 0 < w.norm) (hw_lat : InLattice basis w.toVector)
    (hbound : (250 : Int) ^ 2 * w.norm ≤ (45301 : Int) ^ 2 * |basis.det|) :
    HermiteShortVector 45301 250 basis w.toVector := by
  refine ⟨?_, hw_lat, ?_⟩
  · intro h0
    have hsq : squaredNorm w.toVector = 0 := by rw [h0]; simp [squaredNorm]
    rw [squaredNorm_toVector] at hsq
    omega
  · unfold HermiteLengthBound
    rw [squaredNorm_toVector]
    have hreal : ((250 : ℝ) ^ 2) * (w.norm : ℝ) ≤ ((45301 : ℝ) ^ 2) * |(basis.det : ℝ)| := by
      have h := (Int.cast_le (R := ℝ)).mpr hbound
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_abs, Int.cast_ofNat] at h
      exact h
    have hdiv : (w.norm : ℝ) ≤ ((45301 : ℝ) / (250 : ℝ)) ^ 2 * |(basis.det : ℝ)| := by
      have hpos : (0 : ℝ) < (250 : ℝ) ^ 2 := by positivity
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hpos]
      linarith
    have hrhs_nonneg : 0 ≤ (45301 : ℝ) / (250 : ℝ) * |(basis.det : ℝ)| ^ ((2 : ℝ)⁻¹) := by
      positivity
    rw [Real.sqrt_le_iff]
    refine ⟨hrhs_nonneg, ?_⟩
    change (w.norm : ℝ) ≤ ((45301 : ℝ) / (250 : ℝ) * |(basis.det : ℝ)| ^ ((2 : ℝ)⁻¹)) ^ 2
    rw [mul_pow, ← Real.rpow_natCast (|(basis.det : ℝ)| ^ (2 : ℝ)⁻¹) 2,
        ← Real.rpow_mul (abs_nonneg _)]
    have hhalf : (2 : ℝ)⁻¹ * (2 : Nat) = 1 := by norm_num
    rw [hhalf, Real.rpow_one]
    exact hdiv

end HermiteSVP.Enum23
