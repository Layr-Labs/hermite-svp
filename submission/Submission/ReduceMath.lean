import Challenge

namespace HermiteSVP.PlanarReduction

/-- Integer coordinates of a column of the evolving planar basis. -/
structure Point where
  x : Int
  y : Int
  deriving DecidableEq

def Point.vector (v : Point) : Vector 2 := ![v.x, v.y]

def magnitude (v : Point) : Int := max |v.x| |v.y|

def cross (p q : Point) : Int := p.x * q.y - p.y * q.x

def column (B : Basis 2) (j : Fin 2) : Point := ⟨B 0 j, B 1 j⟩

/-- Nearest integer to `u/s`, rounding ties away from zero. The solver uses
unsigned division after taking the absolute values of the two signed inputs. -/
def nearest (u s : Int) : Int :=
  let k := (|u| + |s| / 2) / |s|
  if (u < 0) ↔ (s < 0) then k else -k

def quotient (p q : Point) : Int :=
  if |q.y| ≤ |q.x| then nearest p.x q.x else nearest p.y q.y

def remainder (p q : Point) : Point :=
  let k := quotient p q
  ⟨p.x - k * q.x, p.y - k * q.y⟩

def Shrinks (p q : Point) : Prop := 8 * magnitude (remainder p q) ≤ 7 * magnitude q

instance (p q : Point) : Decidable (Shrinks p q) := inferInstanceAs (Decidable (_ ≤ _))

/-- Each iteration keeps two genuine lattice vectors with the same absolute
 determinant as the input basis. The coordinate bound controls RV64 arithmetic. -/
structure Valid (B : Basis 2) (p q : Point) : Prop where
  p_mem : InLattice B p.vector
  q_mem : InLattice B q.vector
  determinant : |cross p q| = |B.det|
  fullRank : B.det ≠ 0
  p_bound : magnitude p < 2^32
  q_bound : magnitude q < 2^32

private theorem column_mem (B : Basis 2) (j : Fin 2) : InLattice B (column B j).vector := by
  refine ⟨fun i => if i = j then 1 else 0, fun i => ?_⟩
  fin_cases i <;> simp [column, Point.vector, mul_ite]

private theorem column_bound (B : Basis 2) (h : RiscvDimensionInput B) (j : Fin 2) :
    magnitude (column B j) < 2^32 := by
  have bound (i : Fin 2) : |B i j| < (2 : Int)^32 := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast h.2 i j
  exact max_lt (bound 0) (bound 1)

theorem initial_valid (B : Basis 2) (h : RiscvDimensionInput B) : Valid B (column B 0) (column B 1) := by
  refine ⟨column_mem B 0, column_mem B 1, ?_, h.1, column_bound B h 0, column_bound B h 1⟩
  simp [column, cross, Matrix.det_fin_two, mul_comm]

private theorem remainder_mem {B : Basis 2} {p q : Point} (hp : InLattice B p.vector)
    (hq : InLattice B q.vector) : InLattice B (remainder p q).vector := by
  obtain ⟨v, hv⟩ := hp
  obtain ⟨w, hw⟩ := hq
  refine ⟨fun j => v j - quotient p q * w j, fun i => ?_⟩
  have hi : (remainder p q).vector i = p.vector i - quotient p q * q.vector i := by
    fin_cases i <;> rfl
  rw [hi, hv, hw]
  simp only [Fin.sum_univ_two]
  ring

private theorem magnitude_nonneg (v : Point) : 0 ≤ magnitude v := le_trans (abs_nonneg _) (le_max_left _ _)

theorem magnitude_pos {B : Basis 2} {p q : Point} (h : Valid B p q) : 0 < magnitude q := by
  by_contra! hn
  have hx : q.x = 0 := abs_nonpos_iff.mp ((le_max_left _ _).trans hn)
  have hy : q.y = 0 := abs_nonpos_iff.mp ((le_max_right _ _).trans hn)
  have hd := h.determinant
  simp [cross, hx, hy] at hd
  exact h.fullRank (abs_eq_zero.mp hd.symm)

theorem step_valid {B : Basis 2} {p q : Point} (h : Valid B p q) (hs : Shrinks p q) :
    Valid B q (remainder p q) := by
  refine ⟨h.q_mem, remainder_mem h.p_mem h.q_mem, ?_, h.fullRank, h.q_bound, ?_⟩
  · have he : cross q (remainder p q) = -cross p q := by simp [cross, remainder]; ring
    rw [he, abs_neg, h.determinant]
  · change 8 * magnitude (remainder p q) ≤ 7 * magnitude q at hs
    have := h.q_bound
    omega

/-- Rounding removes the dominant component up to half of its original size. -/
theorem nearest_error (u s : Int) (hs : s ≠ 0) : 2 * |u - nearest u s * s| ≤ |s| := by
  let a := |u|
  let m := |s|
  let k := (a + m / 2) / m
  let e := (a + m / 2) % m
  have hm : 0 < m := abs_pos.mpr hs
  have he0 : 0 ≤ e := Int.emod_nonneg _ (ne_of_gt hm)
  have he1 : e < m := Int.emod_lt_of_pos _ hm
  have eq : a - k * m = e - m / 2 := by
    have := Int.emod_add_ediv_mul (a + m / 2) m
    dsimp [e, k]
    omega
  have half : 2 * |a - k * m| ≤ m := by
    rw [eq, abs_eq_max_neg, max_def]
    split <;> omega
  change 2 * |u - (if (u < 0 ↔ s < 0) then k else -k) * s| ≤ |s|
  by_cases hu : u < 0 <;> by_cases ss : s < 0
  · have eq : a - k * m = -(u - k * s) := by simp [a, m, abs_of_neg hu, abs_of_neg ss]; ring
    rw [eq, abs_neg] at half
    simpa [hu, ss, m] using half
  · have eq : a - k * m = -(u - (-k) * s) := by simp [a, m, abs_of_neg hu, abs_of_nonneg (le_of_not_gt ss)]; ring
    rw [eq, abs_neg] at half
    simpa [hu, ss, m] using half
  · simpa [hu, ss, a, m, abs_of_nonneg (le_of_not_gt hu), abs_of_neg ss, mul_neg,
      neg_mul] using half
  · simpa [hu, ss, a, m, abs_of_nonneg (le_of_not_gt hu), abs_of_nonneg (le_of_not_gt ss)] using half

/-- All products formed by the RV64 round fit in a signed register, even when
 the new column will be discarded because it failed the shrink test. -/
theorem nearest_product_bound (u s t : Int) (hs : s ≠ 0) (ht : |t| ≤ |s|) :
    |nearest u s * t| ≤ |u| + |s| := by
  have half := nearest_error u s hs
  let k := nearest u s
  calc
    |k * t| ≤ |k * s| := by simp only [abs_mul]; gcongr
    _ = |u - (u - k * s)| := by ring_nf
    _ ≤ |u| + |u - k * s| := abs_sub _ _
    _ ≤ |u| + |s| := by dsimp [k]; have := abs_nonneg (u - nearest u s * s); omega

theorem product_bound {B : Basis 2} {p q : Point} (v : Valid B p q) (t : Int)
    (ht : |t| ≤ magnitude q) : |quotient p q * t| < 2^33 := by
  have hm := magnitude_pos v
  have hp := v.p_bound
  have hq := v.q_bound
  unfold quotient
  split
  next dom =>
    have mag : magnitude q = |q.x| := max_eq_left dom
    have nz : q.x ≠ 0 := abs_pos.mp (mag ▸ hm)
    have hb := nearest_product_bound p.x q.x t nz (mag ▸ ht)
    have px : |p.x| ≤ magnitude p := le_max_left _ _
    omega
  next dom =>
    have mag : magnitude q = |q.y| := max_eq_right (le_of_not_ge dom)
    have nz : q.y ≠ 0 := abs_pos.mp (mag ▸ hm)
    have hb := nearest_product_bound p.y q.y t nz (mag ▸ ht)
    have py : |p.y| ≤ magnitude p := le_max_right _ _
    omega

theorem quotient_bound {B : Basis 2} {p q : Point} (h : Valid B p q) : |quotient p q| < 2^33 := by
  have hm := magnitude_pos h
  have ht : |(1 : Int)| ≤ magnitude q := by simp; omega
  simpa using product_bound h 1 ht

theorem remainder_bound {B : Basis 2} {p q : Point} (h : Valid B p q) :
    magnitude (remainder p q) < 3 * 2^32 := by
  have hpx : |p.x| ≤ magnitude p := le_max_left _ _
  have hpy : |p.y| ≤ magnitude p := le_max_right _ _
  have hp := h.p_bound
  have hx := product_bound h q.x (le_max_left _ _)
  have hy := product_bound h q.y (le_max_right _ _)
  have rx := abs_sub p.x (quotient p q * q.x)
  have ry := abs_sub p.y (quotient p q * q.y)
  exact max_lt (by change |p.x - quotient p q * q.x| < _; omega)
    (by change |p.y - quotient p q * q.y| < _; omega)

/-- If the next column does not shrink by a factor of 17/18, its transverse component
 certifies that `4 m² ≤ 9 |det B|`. -/
private theorem stop_area {m s t z w : Int} (hm : 0 < m) (hs : |s| = m) (ht : |t| ≤ m)
    (hz : 2 * |z| ≤ m) (hstop : 7 * m < 8 * max |z| |w|) :
    3 * m ^ 2 ≤ 8 * |s * w - t * z| := by
  have hw : 7 * m < 8 * |w| := by
    rcases le_total |z| |w| with h | h
    · rwa [max_eq_right h] at hstop
    · rw [max_eq_left h] at hstop
      omega
  have htri : m * |w| ≤ |s * w - t * z| + m * |z| := by
    calc
      m * |w| = |s*w| := by rw [abs_mul, hs]
      _ = |(s*w - t*z) + t*z| := by ring_nf
      _ ≤ |s*w - t*z| + |t*z| := abs_add_le _ _
      _ ≤ |s*w - t*z| + m * |z| := by rw [abs_mul]; gcongr
  nlinarith [mul_lt_mul_of_pos_left hw hm, mul_le_mul_of_nonneg_left hz hm.le]

theorem stopped_norm {B : Basis 2} {p q : Point} (h : Valid B p q) (halt : ¬ Shrinks p q) :
    3 * squaredNorm q.vector ≤ 16 * |B.det| := by
  have hm := magnitude_pos h
  have hstop : 7 * magnitude q < 8 * magnitude (remainder p q) := lt_of_not_ge halt
  let r := remainder p q
  have he : cross q r = -(cross p q) := by simp [cross, r, remainder]; ring
  have hdet : |cross q r| = |B.det| := by rw [he, abs_neg, h.determinant]
  have area : 3 * magnitude q ^ 2 ≤ 8 * |B.det| := by
    rw [← hdet]
    by_cases dom : |q.y| ≤ |q.x|
    · have hmag : |q.x| = magnitude q := (max_eq_left dom).symm
      have hn : q.x ≠ 0 := abs_pos.mp (hmag ▸ hm)
      have hz := nearest_error p.x q.x hn
      have hh : 2 * |r.x| ≤ magnitude q := by simpa [r, remainder, quotient, dom, ← hmag] using hz
      exact stop_area hm hmag (le_max_right _ _) hh hstop
    · have hmag : |q.y| = magnitude q := (max_eq_right (le_of_not_ge dom)).symm
      have hn : q.y ≠ 0 := abs_pos.mp (hmag ▸ hm)
      have hz := nearest_error p.y q.y hn
      have hh : 2 * |r.y| ≤ magnitude q := by simpa [r, remainder, quotient, dom, ← hmag] using hz
      have hhstop : 7 * magnitude q < 8 * max |r.y| |r.x| := by simpa [magnitude, r, max_comm] using hstop
      have area := stop_area hm hmag (le_max_left _ _) hh hhstop
      simpa [cross, abs_sub_comm] using area
  have bound (c : Int) (hc : |c| ≤ magnitude q) : c^2 ≤ magnitude q ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc _
  simp [squaredNorm, Point.vector, Fin.sum_univ_two]
  linarith [bound q.x (le_max_left _ _), bound q.y (le_max_right _ _)]

theorem stopped_short {B : Basis 2} {p q : Point} (h : Valid B p q) (halt : ¬ Shrinks p q) :
    ScaledShortVector 5 3 B q.vector := by
  have hm := magnitude_pos h
  refine ⟨?_, h.q_mem, ?_⟩
  · intro hz
    have hx : q.x = 0 := congrFun hz 0
    have hy : q.y = 0 := congrFun hz 1
    simp [magnitude, hx, hy] at hm
  · have norm := stopped_norm h halt
    have nonneg : 0 ≤ squaredNorm q.vector := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hsquare := pow_le_pow_left₀ (show 0 ≤ 3 * squaredNorm q.vector by omega) norm 2
    simp only [mul_pow, sq_abs] at hsquare
    change (3 : Int)^(2*2) * squaredNorm q.vector^2 ≤ 5^(2*2) * 2^2 * B.det^2
    norm_num at hsquare ⊢
    nlinarith [sq_nonneg B.det]

/-- Minimum positive magnitude that could survive `k` consecutive loop repeats.
 Rounding upwards at each step uses the integrality of the basis entries. -/
def minSurviving : Nat → Int
  | 0 => 1
  | k + 1 => (8 * minSurviving k + 6) / 7

def EnoughRounds (q : Point) (k : Nat) : Prop := magnitude q < minSurviving k

set_option maxRecDepth 10000 in
theorem initial_rounds {B : Basis 2} {p q : Point} (h : Valid B p q) : EnoughRounds q 155 := by
  have threshold : minSurviving 155 = 4309041555 := by decide
  change magnitude q < minSurviving 155
  rw [threshold]
  have bound := h.q_bound
  omega

theorem remaining_positive {B : Basis 2} {p q : Point} {k : Nat} (h : Valid B p q)
    (fuel : EnoughRounds q k) : 0 < k := by
  cases k with
  | zero =>
    change magnitude q < 1 at fuel
    have := magnitude_pos h
    omega
  | succ _ => omega

theorem step_rounds {p q : Point} {k : Nat} (hs : Shrinks p q) (hf : EnoughRounds q (k+1)) :
    EnoughRounds (remainder p q) k := by
  change 8 * magnitude (remainder p q) ≤ 7 * magnitude q at hs
  change magnitude q < (8 * minSurviving k + 6) / 7 at hf
  change magnitude (remainder p q) < minSurviving k
  omega

end HermiteSVP.PlanarReduction
