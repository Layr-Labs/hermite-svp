import Challenge

namespace HermiteSVP.Gauss

structure Vec where
  x : Int
  y : Int
  deriving DecidableEq

structure Pair where
  u : Vec
  v : Vec
  deriving DecidableEq

def norm (u : Vec) : Int := u.x ^ 2 + u.y ^ 2
def dot (u v : Vec) : Int := u.x * v.x + u.y * v.y
def det (s : Pair) : Int := s.u.x * s.v.y - s.u.y * s.v.x
def total (s : Pair) : Int := norm s.u + norm s.v
def measure (s : Pair) : Nat := (total s).toNat
def swap (s : Pair) : Pair := ⟨s.v, s.u⟩
def neg (u : Vec) : Vec := ⟨-u.x, -u.y⟩
def flip (s : Pair) : Pair := ⟨s.u, neg s.v⟩
def sorted (s : Pair) : Pair := if norm s.v < norm s.u then swap s else s
def normalize (s : Pair) : Pair :=
  let t := sorted s
  if dot t.u t.v < 0 then flip t else t
def quotient (s : Pair) : Int := (dot s.u s.v + norm s.u / 2) / norm s.u
def reduce (s : Pair) : Pair :=
  ⟨s.u, ⟨s.v.x - quotient s * s.u.x, s.v.y - quotient s * s.u.y⟩⟩
def finished (s : Pair) : Prop := 2 * dot s.u s.v ≤ norm s.u

instance (s : Pair) : Decidable (finished s) := inferInstanceAs (Decidable (_ ≤ _))

theorem norm_nonneg (u : Vec) : 0 ≤ norm u := by
  unfold norm
  positivity

theorem total_nonneg (s : Pair) : 0 ≤ total s := add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem norm_pos (s : Pair) (hd : det s ≠ 0) : 0 < norm s.u := by
  have hx := sq_nonneg s.u.x
  have hy := sq_nonneg s.u.y
  by_contra! h
  have zero : s.u.x = 0 ∧ s.u.y = 0 := by
    unfold norm at h
    constructor <;> nlinarith
  exact hd (by simp [det, zero.1, zero.2])

theorem norm_neg (u : Vec) : norm (neg u) = norm u := by simp [norm, neg]
theorem dot_neg (u v : Vec) : dot u (neg v) = -dot u v := by simp [dot, neg]; ring
theorem det_swap (s : Pair) : det (swap s) = -det s := by simp [det, swap]; ring
theorem det_flip (s : Pair) : det (flip s) = -det s := by simp [det, flip, neg]; ring
theorem total_swap (s : Pair) : total (swap s) = total s := by simp [total, swap]; omega
theorem total_flip (s : Pair) : total (flip s) = total s := by simp [total, flip, norm_neg]

theorem normalize_total (s : Pair) : total (normalize s) = total s := by
  unfold normalize sorted
  split <;> dsimp only <;> split <;> simp_all [total_flip, total_swap]

theorem normalize_measure (s : Pair) : measure (normalize s) = measure s := by
  simp [measure, normalize_total]

theorem normalize_det (s : Pair) : |det (normalize s)| = |det s| := by
  unfold normalize sorted
  split <;> dsimp only <;> split <;> simp_all [det_flip, det_swap]

theorem normalize_det_ne (s : Pair) (hd : det s ≠ 0) : det (normalize s) ≠ 0 := by
  intro h
  have identity := normalize_det s
  rw [h, abs_zero] at identity
  exact hd (abs_eq_zero.mp identity.symm)

theorem normalize_sorted (s : Pair) : norm (normalize s).u ≤ norm (normalize s).v := by
  unfold normalize sorted
  split <;> dsimp only <;> split <;> simp_all [flip, swap, norm_neg] <;> omega

theorem normalize_dot (s : Pair) : 0 ≤ dot (normalize s).u (normalize s).v := by
  unfold normalize
  dsimp only
  split <;> simp_all [flip, dot_neg] <;> omega

theorem reduce_det (s : Pair) : det (reduce s) = det s := by
  simp [det, reduce]
  ring

theorem reduce_norm (s : Pair) :
    norm (reduce s).v = norm s.v + quotient s *
      (quotient s * norm s.u - 2 * dot s.u s.v) := by
  simp [norm, dot, reduce]
  ring

theorem quotient_pos (s : Pair) (hd : det s ≠ 0) (hf : ¬finished s) : 0 < quotient s := by
  have positive := norm_pos s hd
  have enough : norm s.u ≤ dot s.u s.v + norm s.u / 2 := by
    unfold finished at hf
    omega
  have atLeastOne : 1 ≤ quotient s := by
    unfold quotient
    exact (Int.le_ediv_iff_mul_le positive).mpr (by simpa using enough)
  omega

theorem quotient_mul_le (s : Pair) (hd : det s ≠ 0) :
    quotient s * norm s.u ≤ dot s.u s.v + norm s.u / 2 := by
  exact Int.ediv_mul_le _ (ne_of_gt (norm_pos s hd))

/-- Each genuine Gauss reduction strictly decreases the positive integral norm sum. -/
theorem reduce_total_lt (s : Pair) (hd : det s ≠ 0) (hf : ¬finished s) :
    total (reduce s) < total s := by
  have qpos := quotient_pos s hd hf
  have qbound := quotient_mul_le s hd
  have neg : quotient s * norm s.u - 2 * dot s.u s.v < 0 := by
    unfold finished at hf
    omega
  have change := mul_neg_of_pos_of_neg qpos neg
  unfold total
  rw [reduce_norm]
  change norm s.u + (norm s.v + _) < norm s.u + norm s.v
  omega

theorem reduce_measure_lt (s : Pair) (hd : det s ≠ 0) (hf : ¬finished s) :
    measure (reduce s) < measure s := by
  have lower := total_nonneg (reduce s)
  have upper := total_nonneg s
  have decreasing := reduce_total_lt s hd hf
  unfold measure
  omega

theorem determinant_identity (s : Pair) :
    det s ^ 2 = norm s.u * norm s.v - dot s.u s.v ^ 2 := by
  unfold det norm dot
  ring

/-- A Gauss-reduced first vector has squared norm at most twice the determinant.
This is deliberately rounded upward to keep the eventual length certificate simple. -/
theorem reduced_length (s : Pair)
    (order : norm s.u ≤ norm s.v) (angle : 0 ≤ dot s.u s.v) (done : finished s) :
    norm s.u ≤ 2 * |det s| := by
  have a := norm_nonneg s.u
  have d := abs_nonneg (det s)
  have prod : norm s.u * norm s.u ≤ norm s.u * norm s.v :=
    mul_le_mul_of_nonneg_left order a
  have ident := determinant_identity s
  have dsq : |det s| ^ 2 = det s ^ 2 := sq_abs _
  unfold finished at done
  have csq : 4 * dot s.u s.v ^ 2 ≤ norm s.u ^ 2 := by nlinarith
  have square : norm s.u ^ 2 ≤ 4 * |det s| ^ 2 := by nlinarith
  nlinarith

/-- A rational multiplier `87967528/81863009` hits the smallest binary64 float at or above
the sharp two-dimensional Hermite constant `(4/3)^(1/4)`. -/
theorem reduced_length_tight (s : Pair)
    (order : norm s.u ≤ norm s.v) (angle : 0 ≤ dot s.u s.v) (done : finished s) :
    (81863009 : Int) ^ 2 * norm s.u ≤ (87967528 : Int) ^ 2 * |det s| := by
  have a := norm_nonneg s.u
  have d := abs_nonneg (det s)
  have prod : norm s.u * norm s.u ≤ norm s.u * norm s.v :=
    mul_le_mul_of_nonneg_left order a
  have ident := determinant_identity s
  have dsq : |det s| ^ 2 = det s ^ 2 := sq_abs _
  unfold finished at done
  have csq : 4 * dot s.u s.v ^ 2 ≤ norm s.u ^ 2 := by nlinarith
  have hermite : 3 * norm s.u ^ 2 ≤ 4 * |det s| ^ 2 := by nlinarith
  have ratio : (4 : Int) * ((81863009 : Int) ^ 2) ^ 2 ≤ 3 * ((87967528 : Int) ^ 2) ^ 2 := by decide
  have square : ((81863009 : Int) ^ 2 * norm s.u) ^ 2 ≤ ((87967528 : Int) ^ 2 * |det s|) ^ 2 := by
    have h1 : 3 * ((81863009 : Int) ^ 2 * norm s.u) ^ 2 ≤
        4 * ((81863009 : Int) ^ 2) ^ 2 * |det s| ^ 2 := by nlinarith
    have h2 : 4 * ((81863009 : Int) ^ 2) ^ 2 * |det s| ^ 2 ≤
        3 * ((87967528 : Int) ^ 2 * |det s|) ^ 2 := by
      have d2 : 0 ≤ |det s| ^ 2 := sq_nonneg _
      nlinarith
    nlinarith
  nlinarith

def InSpan (s : Pair) (w : Vec) : Prop :=
  ∃ a b : Int, w.x = a * s.u.x + b * s.v.x ∧ w.y = a * s.u.y + b * s.v.y

def Spans (source target : Pair) : Prop := InSpan source target.u ∧ InSpan source target.v

theorem inSpan_u (s : Pair) : InSpan s s.u := ⟨1, 0, by simp, by simp⟩
theorem inSpan_v (s : Pair) : InSpan s s.v := ⟨0, 1, by simp, by simp⟩
theorem spans_refl (s : Pair) : Spans s s := ⟨inSpan_u s, inSpan_v s⟩

theorem inSpan_neg {s : Pair} {w : Vec} (h : InSpan s w) : InSpan s (neg w) := by
  rcases h with ⟨a, b, hx, hy⟩
  refine ⟨-a, -b, ?_, ?_⟩ <;> simp only [neg, hx, hy] <;> ring

theorem inSpan_trans {source middle : Pair} {w : Vec}
    (h : Spans source middle) (hw : InSpan middle w) : InSpan source w := by
  rcases h.1 with ⟨a, b, hux, huy⟩
  rcases h.2 with ⟨c, d, hvx, hvy⟩
  rcases hw with ⟨e, f, hwx, hwy⟩
  refine ⟨e * a + f * c, e * b + f * d, ?_, ?_⟩
  · rw [hwx, hux, hvx]
    ring
  · rw [hwy, huy, hvy]
    ring

theorem spans_trans {a b c : Pair} (hab : Spans a b) (hbc : Spans b c) : Spans a c :=
  ⟨inSpan_trans hab hbc.1, inSpan_trans hab hbc.2⟩

theorem spans_swap (s : Pair) : Spans s (swap s) := ⟨inSpan_v s, inSpan_u s⟩
theorem spans_flip (s : Pair) : Spans s (flip s) := ⟨inSpan_u s, inSpan_neg (inSpan_v s)⟩

theorem normalize_spans (s : Pair) : Spans s (normalize s) := by
  have order : Spans s (sorted s) := by
    unfold sorted
    split
    · exact spans_swap s
    · exact spans_refl s
  unfold normalize
  dsimp only
  split
  · exact spans_trans order (spans_flip (sorted s))
  · exact order

theorem reduce_spans (s : Pair) : Spans s (reduce s) := by
  refine ⟨inSpan_u s, -quotient s, 1, ?_, ?_⟩ <;> simp only [reduce] <;> ring

/-- Fuel is used solely to make the executable function structurally recursive.
The norm-sum descent proves that `measure s` fuel always suffices. -/
def runFuel : Nat → Pair → Pair
  | 0, s => s
  | fuel + 1, s =>
    let t := normalize s
    if finished t then t else runFuel fuel (reduce t)

def rounds : Nat → Pair → Nat
  | 0, _ => 0
  | fuel + 1, s =>
    if finished (normalize s) then 1 else 1 + rounds fuel (reduce (normalize s))

theorem rounds_le_fuel (fuel : Nat) (s : Pair) : rounds fuel s ≤ fuel := by
  induction fuel generalizing s with
  | zero => exact le_rfl
  | succ fuel ih =>
    simp only [rounds]
    split
    · omega
    · have tail := ih (reduce (normalize s))
      omega

structure ReducedFrom (source result : Pair) : Prop where
  determinant : |det result| = |det source|
  lattice : Spans source result
  bounded : total result ≤ total source
  order : norm result.u ≤ norm result.v
  angle : 0 ≤ dot result.u result.v
  stopped : finished result

theorem runFuel_spec (fuel : Nat) (s : Pair) (hd : det s ≠ 0) (enough : measure s ≤ fuel) :
    ReducedFrom s (runFuel fuel s) := by
  induction fuel generalizing s with
  | zero =>
    have positive := norm_pos s hd
    have other := norm_nonneg s.v
    unfold measure total at enough
    omega
  | succ fuel ih =>
    let t := normalize s
    have nonzero : det t ≠ 0 := normalize_det_ne s hd
    by_cases done : finished t
    · change ReducedFrom s (if finished t then t else runFuel fuel (reduce t))
      rw [if_pos done]
      exact ⟨normalize_det s, normalize_spans s, (normalize_total s).le,
        normalize_sorted s, normalize_dot s, done⟩
    · have smaller := reduce_measure_lt t nonzero done
      have normalized : measure t = measure s := normalize_measure s
      have budget : measure (reduce t) ≤ fuel := by omega
      have reducedNonzero : det (reduce t) ≠ 0 := by rwa [reduce_det]
      have tail := ih (reduce t) reducedNonzero budget
      change ReducedFrom s (if finished t then t else runFuel fuel (reduce t))
      rw [if_neg done]
      refine ⟨?_, ?_, ?_, tail.order, tail.angle, tail.stopped⟩
      · exact tail.determinant.trans ((congrArg abs (reduce_det t)).trans (normalize_det s))
      · exact spans_trans (normalize_spans s) (spans_trans (reduce_spans t) tail.lattice)
      · exact tail.bounded.trans ((reduce_total_lt t nonzero done).le.trans (normalize_total s).le)

def solution (s : Pair) : Pair := runFuel (measure s) s

/-- Executable exact two-dimensional Gauss reduction preserves the lattice and
returns a first vector meeting the standard determinant-relative shortness bound. -/
theorem solution_spec (s : Pair) (hd : det s ≠ 0) :
    Spans s (solution s) ∧ norm (solution s).u ≤ 2 * |det s| ∧
      total (solution s) ≤ total s ∧ det (solution s) ≠ 0 := by
  have result := runFuel_spec (measure s) s hd le_rfl
  have short := reduced_length (solution s) result.order result.angle result.stopped
  refine ⟨result.lattice, ?_, result.bounded, ?_⟩
  · exact short.trans_eq (congrArg (fun x => 2 * x) result.determinant)
  · intro zero
    have same := result.determinant
    change |det (solution s)| = |det s| at same
    rw [zero, abs_zero] at same
    exact hd (abs_eq_zero.mp same.symm)

theorem solution_length_tight (s : Pair) (hd : det s ≠ 0) :
    (81863009 : Int) ^ 2 * norm (solution s).u ≤ (87967528 : Int) ^ 2 * |det s| := by
  have result := runFuel_spec (measure s) s hd le_rfl
  have short := reduced_length_tight (solution s) result.order result.angle result.stopped
  exact short.trans_eq (congrArg (fun x => (87967528 : Int) ^ 2 * x) result.determinant)

def Bounded (s : Pair) : Prop := total s < 2 ^ 36

theorem normalize_bounded (s : Pair) (h : Bounded s) : Bounded (normalize s) := by
  simpa only [Bounded, normalize_total] using h

theorem reduce_bounded (s : Pair) (hd : det s ≠ 0) (hf : ¬finished s) (h : Bounded s) :
    Bounded (reduce s) := (reduce_total_lt s hd hf).trans h

theorem norm_bounds (s : Pair) (h : Bounded s) :
    0 ≤ norm s.u ∧ norm s.u < 2 ^ 36 ∧ 0 ≤ norm s.v ∧ norm s.v < 2 ^ 36 := by
  have hu := norm_nonneg s.u
  have hv := norm_nonneg s.v
  unfold Bounded total at h
  omega

theorem dot_bounds (s : Pair) : -total s ≤ 2 * dot s.u s.v ∧ 2 * dot s.u s.v ≤ total s := by
  have uxvx := sq_nonneg (s.u.x - s.v.x)
  have uyvy := sq_nonneg (s.u.y - s.v.y)
  have uxplus := sq_nonneg (s.u.x + s.v.x)
  have uyplus := sq_nonneg (s.u.y + s.v.y)
  unfold total norm dot
  constructor <;> nlinarith

theorem dot_word_bound (s : Pair) (h : Bounded s) :
    -(2 ^ 36) < dot s.u s.v ∧ dot s.u s.v < 2 ^ 36 := by
  have bounds := dot_bounds s
  unfold Bounded at h
  omega

theorem numerator_bound (s : Pair) (h : Bounded s) (angle : 0 ≤ dot s.u s.v) :
    0 ≤ dot s.u s.v + norm s.u / 2 ∧ dot s.u s.v + norm s.u / 2 < 2 ^ 36 := by
  have norms := norm_bounds s h
  have dots := dot_bounds s
  unfold total at dots
  unfold Bounded total at h
  omega

theorem quotient_word_bound (s : Pair) (hd : det s ≠ 0) (hf : ¬finished s)
    (h : Bounded s) (angle : 0 ≤ dot s.u s.v) :
    0 < quotient s ∧ quotient s < 2 ^ 36 := by
  have positive := quotient_pos s hd hf
  have numerator := numerator_bound s h angle
  have upper := Int.ediv_le_self (norm s.u) numerator.1
  change quotient s ≤ _ at upper
  omega

private theorem int_le_square (x : Int) : x ≤ x ^ 2 := by
  by_cases h : x ≤ 0
  · nlinarith [sq_nonneg x]
  · have : 1 ≤ x := by omega
    nlinarith

private theorem abs_le_square (x : Int) : |x| ≤ x ^ 2 := by
  have positive := int_le_square x
  have negative := int_le_square (-x)
  rw [abs_le]
  constructor <;> nlinarith

theorem coordinate_bounds (s : Pair) (h : Bounded s) :
    |s.u.x| < 2 ^ 36 ∧ |s.u.y| < 2 ^ 36 ∧ |s.v.x| < 2 ^ 36 ∧ |s.v.y| < 2 ^ 36 := by
  have ux := abs_le_square s.u.x
  have uy := abs_le_square s.u.y
  have vx := abs_le_square s.v.x
  have vy := abs_le_square s.v.y
  have ux0 := sq_nonneg s.u.x
  have uy0 := sq_nonneg s.u.y
  have vx0 := sq_nonneg s.v.x
  have vy0 := sq_nonneg s.v.y
  unfold Bounded total norm at h
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem signed_word_exact (x : Int) (lo : -(2 ^ 36) < x) (hi : x < 2 ^ 36) :
    (BitVec.ofInt 64 x).toInt = x := by
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

theorem unsigned_word_exact (x : Int) (lo : 0 ≤ x) (hi : x < 2 ^ 36) :
    ((BitVec.ofInt 64 x).toNat : Int) = x := by
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt lo (by omega)]
  exact Int.toNat_of_nonneg lo

end HermiteSVP.Gauss
