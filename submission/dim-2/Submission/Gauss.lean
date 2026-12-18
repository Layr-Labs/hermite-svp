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
def swap (s : Pair) : Pair := ⟨s.v, s.u⟩

/-- Signed nearest-integer quotient matching RV64IM `DIV (d ± (nu >>> 1)) nu`. -/
def squot (u v : Vec) : Int :=
  let nu := norm u
  let d := dot u v
  if 0 ≤ d then (d + nu / 2) / nu else -((-d + nu / 2) / nu)

def reduceSigned (s : Pair) : Pair :=
  ⟨s.u, ⟨s.v.x - squot s.u s.v * s.u.x, s.v.y - squot s.u s.v * s.u.y⟩⟩

/-- Termination measure: `norm s.u`, which strictly decreases on every nonterminal iteration. -/
def measure (s : Pair) : Nat := (norm s.u).toNat

/-- Maximum squared norm of any column of an eligible `dim-2` basis (`|B_{ij}| ≤ 2^17 - 1`). -/
def maxColNorm : Int := 34359214082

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

theorem det_swap (s : Pair) : det (swap s) = -det s := by simp [det, swap]; ring
theorem dot_swap (s : Pair) : dot (swap s).u (swap s).v = dot s.u s.v := by simp [dot, swap]; ring
theorem total_swap (s : Pair) : total (swap s) = total s := by simp [total, swap]; omega

theorem reduceSigned_det (s : Pair) : det (reduceSigned s) = det s := by
  simp [det, reduceSigned]
  ring

theorem reduceSigned_dot (s : Pair) :
    dot (reduceSigned s).u (reduceSigned s).v = dot s.u s.v - squot s.u s.v * norm s.u := by
  simp [reduceSigned, dot, norm]
  ring

theorem reduceSigned_norm (s : Pair) :
    norm (reduceSigned s).v = norm s.v + squot s.u s.v *
      (squot s.u s.v * norm s.u - 2 * dot s.u s.v) := by
  simp [norm, dot, reduceSigned]
  ring

theorem squot_abs (s : Pair) (hd : det s ≠ 0) :
    |squot s.u s.v| = (|dot s.u s.v| + norm s.u / 2) / norm s.u := by
  have pos := norm_pos s hd
  unfold squot
  dsimp only
  split
  · rename_i hge
    have hnonneg : 0 ≤ (dot s.u s.v + norm s.u / 2) / norm s.u :=
      Int.ediv_nonneg (by omega) pos.le
    rw [abs_of_nonneg hnonneg, abs_of_nonneg hge]
  · rename_i hlt
    have hnonneg : 0 ≤ (-dot s.u s.v + norm s.u / 2) / norm s.u :=
      Int.ediv_nonneg (by omega) pos.le
    rw [abs_neg, abs_of_nonneg hnonneg, abs_of_neg (by omega)]

theorem squot_mul_dot (s : Pair) (hd : det s ≠ 0) :
    squot s.u s.v * dot s.u s.v = |squot s.u s.v| * |dot s.u s.v| := by
  have pos := norm_pos s hd
  unfold squot
  dsimp only
  split
  · rename_i hge
    have hq : 0 ≤ (dot s.u s.v + norm s.u / 2) / norm s.u :=
      Int.ediv_nonneg (by omega) pos.le
    rw [abs_of_nonneg hq, abs_of_nonneg hge]
  · rename_i hlt
    have hq : 0 ≤ (-dot s.u s.v + norm s.u / 2) / norm s.u :=
      Int.ediv_nonneg (by omega) pos.le
    rw [abs_neg, abs_of_nonneg hq, abs_of_neg (by omega)]
    ring

theorem squot_sq (s : Pair) : squot s.u s.v * squot s.u s.v = |squot s.u s.v| * |squot s.u s.v| := by
  simp

theorem reduceSigned_norm_abs (s : Pair) (hd : det s ≠ 0) :
    norm (reduceSigned s).v = norm s.v + |squot s.u s.v| *
      (|squot s.u s.v| * norm s.u - 2 * |dot s.u s.v|) := by
  rw [reduceSigned_norm]
  have h1 := squot_sq s
  have h2 := squot_mul_dot s hd
  have hL : squot s.u s.v * (squot s.u s.v * norm s.u - 2 * dot s.u s.v) =
      (squot s.u s.v * squot s.u s.v) * norm s.u - 2 * (squot s.u s.v * dot s.u s.v) := by ring
  rw [hL, h1, h2]
  ring

/-- The signed quotient centers the projection within `[-norm u / 2, norm u / 2]`. -/
theorem centered (s : Pair) (hd : det s ≠ 0) :
    -(norm s.u) ≤ 2 * dot (reduceSigned s).u (reduceSigned s).v ∧
      2 * dot (reduceSigned s).u (reduceSigned s).v ≤ norm s.u := by
  have pos := norm_pos s hd
  rw [reduceSigned_dot]
  unfold squot
  dsimp only
  split
  · rename_i hge
    have below : ((dot s.u s.v + norm s.u / 2) / norm s.u) * norm s.u ≤
        dot s.u s.v + norm s.u / 2 := Int.ediv_mul_le _ (ne_of_gt pos)
    have above : dot s.u s.v + norm s.u / 2 <
        ((dot s.u s.v + norm s.u / 2) / norm s.u + 1) * norm s.u := by
      apply (Int.ediv_lt_iff_lt_mul pos).mp
      omega
    rw [add_mul, one_mul] at above
    omega
  · rename_i hlt
    have below : ((-dot s.u s.v + norm s.u / 2) / norm s.u) * norm s.u ≤
        -dot s.u s.v + norm s.u / 2 := Int.ediv_mul_le _ (ne_of_gt pos)
    have above : -dot s.u s.v + norm s.u / 2 <
        ((-dot s.u s.v + norm s.u / 2) / norm s.u + 1) * norm s.u := by
      apply (Int.ediv_lt_iff_lt_mul pos).mp
      omega
    rw [add_mul, one_mul] at above
    have hneg : -((-dot s.u s.v + norm s.u / 2) / norm s.u) * norm s.u =
        - (((-dot s.u s.v + norm s.u / 2) / norm s.u) * norm s.u) := by ring
    omega

theorem centered_abs (s : Pair) (hd : det s ≠ 0) :
    2 * |dot (reduceSigned s).u (reduceSigned s).v| ≤ norm s.u := by
  have c := centered s hd
  by_cases h : 0 ≤ dot (reduceSigned s).u (reduceSigned s).v
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_neg (by omega)]; omega

/-- Signed nearest-integer reduction never increases `norm v`. -/
theorem reduceSigned_norm_le (s : Pair) (hd : det s ≠ 0) :
    norm (reduceSigned s).v ≤ norm s.v := by
  have pos := norm_pos s hd
  rw [reduceSigned_norm_abs s hd]
  set q := |squot s.u s.v|
  have hq_eq : q = (|dot s.u s.v| + norm s.u / 2) / norm s.u := squot_abs s hd
  have hq_nonneg : 0 ≤ q := abs_nonneg _
  by_cases hq0 : q = 0
  · rw [hq0]; omega
  · have hq1 : 1 ≤ q := by omega
    have hmul : q * norm s.u ≤ |dot s.u s.v| + norm s.u / 2 := by
      rw [hq_eq]
      exact Int.ediv_mul_le _ (ne_of_gt pos)
    have hge1 : norm s.u ≤ |dot s.u s.v| + norm s.u / 2 := by nlinarith
    have hle : q * norm s.u - 2 * |dot s.u s.v| ≤ 0 := by omega
    nlinarith

theorem reduceSigned_total_le (s : Pair) (hd : det s ≠ 0) :
    total (reduceSigned s) ≤ total s := by
  have hv := reduceSigned_norm_le s hd
  unfold total
  change norm s.u + norm (reduceSigned s).v ≤ norm s.u + norm s.v
  omega

theorem determinant_identity (s : Pair) :
    det s ^ 2 = norm s.u * norm s.v - dot s.u s.v ^ 2 := by
  unfold det norm dot
  ring

private theorem sq_ne_three_mul_sq (a b : Nat) (hb : 0 < b) : a * a ≠ 3 * (b * b) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    intro h
    have ha3 : a % 3 = 0 := by
      have h0 : (a * a) % 3 = 0 := by omega
      have hmod : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      rcases hmod with h1 | h1 | h1
      · exact h1
      · exfalso
        have hsq : (a * a) % 3 = ((a % 3) * (a % 3)) % 3 := Nat.mul_mod a a 3
        rw [h1] at hsq; omega
      · exfalso
        have hsq : (a * a) % 3 = ((a % 3) * (a % 3)) % 3 := Nat.mul_mod a a 3
        rw [h1] at hsq; omega
    have ha_eq : a = 3 * (a / 3) := by omega
    rw [ha_eq] at h
    have h' : 3 * ((a / 3) * (a / 3)) = b * b := by nlinarith
    have hb3 : b % 3 = 0 := by
      have h0 : (b * b) % 3 = 0 := by omega
      have hmod : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hmod with h1 | h1 | h1
      · exact h1
      · exfalso
        have hsq : (b * b) % 3 = ((b % 3) * (b % 3)) % 3 := Nat.mul_mod b b 3
        rw [h1] at hsq; omega
      · exfalso
        have hsq : (b * b) % 3 = ((b % 3) * (b % 3)) % 3 := Nat.mul_mod b b 3
        rw [h1] at hsq; omega
    have hb_eq : b = 3 * (b / 3) := by omega
    rw [hb_eq] at h'
    exact ih (b / 3) (by omega) (a / 3) (by omega) (by nlinarith)

/-- Sharp integer lattice lower bound: for any Gauss-reduced integer pair `(u, v)` with
    `det ≠ 0`, `norm u ≤ norm v`, and `2 * |dot u v| ≤ norm u`, integrality of `(N, M, d, D)`
    and irrationality of `√3` force `4 * D^2 ≥ 3 * N^2 + 2 * N - 1`. -/
theorem reduced_length_integer (s : Pair) (hd : det s ≠ 0)
    (order : norm s.u ≤ norm s.v) (angle : 2 * |dot s.u s.v| ≤ norm s.u) :
    3 * norm s.u ^ 2 + 2 * norm s.u - 1 ≤ 4 * |det s| ^ 2 := by
  have pos := norm_pos s hd
  have ident := determinant_identity s
  have dsq : |det s| ^ 2 = det s ^ 2 := sq_abs _
  have dotSq : (2 * |dot s.u s.v|) ^ 2 = 4 * dot s.u s.v ^ 2 := by
    have : |dot s.u s.v| ^ 2 = dot s.u s.v ^ 2 := sq_abs _
    nlinarith
  have h4 : 4 * |det s| ^ 2 = 4 * norm s.u * norm s.v - (2 * |dot s.u s.v|) ^ 2 := by
    nlinarith
  by_cases hlt : norm s.u < norm s.v
  · have hM : norm s.u + 1 ≤ norm s.v := by omega
    have hd_nonneg : 0 ≤ 2 * |dot s.u s.v| := by positivity
    have hdsq : (2 * |dot s.u s.v|) ^ 2 ≤ norm s.u ^ 2 := by nlinarith
    nlinarith
  · have hEq : norm s.v = norm s.u := by omega
    have hne : 2 * |dot s.u s.v| ≠ norm s.u := by
      intro heq
      have h3 : 4 * |det s| ^ 2 = 3 * norm s.u ^ 2 := by rw [h4, hEq, heq]; ring
      have ha : (2 * |det s|).toNat * (2 * |det s|).toNat =
          3 * ((norm s.u).toNat * (norm s.u).toNat) := by
        have hd0 : 0 ≤ 2 * |det s| := by have := abs_nonneg (det s); omega
        apply Int.ofNat_inj.mp
        push_cast
        rw [Int.toNat_of_nonneg hd0, Int.toNat_of_nonneg pos.le]
        nlinarith
      exact sq_ne_three_mul_sq (2 * |det s|).toNat (norm s.u).toNat (by omega) ha
    have hlt_d : 2 * |dot s.u s.v| ≤ norm s.u - 1 := by omega
    have hd_nonneg : 0 ≤ 2 * |dot s.u s.v| := by positivity
    have hdsq : (2 * |dot s.u s.v|) ^ 2 ≤ (norm s.u - 1) ^ 2 := by nlinarith
    rw [h4, hEq]
    nlinarith

/-- Strictly tighter rational multiplier `889406581/827686086` (`1.0745699318183295`),
    23,475 binary64 ULPs below the real Hermite constant `(4/3)^(1/4)`, valid for every
    Gauss-reduced integer pair with `norm u ≤ 2 * (2^17 - 1)^2 = 34359214082`. -/
theorem reduced_length_tight (s : Pair) (hd : det s ≠ 0)
    (order : norm s.u ≤ norm s.v) (angle : 2 * |dot s.u s.v| ≤ norm s.u)
    (hcap : norm s.u ≤ maxColNorm) :
    (827686086 : Int) ^ 2 * norm s.u ≤ (889406581 : Int) ^ 2 * |det s| := by
  have pos := norm_pos s hd
  have dnonneg := abs_nonneg (det s)
  have hint := reduced_length_integer s hd order angle
  set N := norm s.u
  set a : Int := 889406581
  set b : Int := 827686086
  set c : Int := 4 * b ^ 4 - 3 * a ^ 4
  have hc : 0 < c := by decide
  have hf1 : 0 ≤ a ^ 4 * (2 * 1 - 1) - c * 1 ^ 2 := by decide
  have hfN : 0 ≤ a ^ 4 * (2 * maxColNorm - 1) - c * maxColNorm ^ 2 := by decide
  have hpoly : 4 * b ^ 4 * N ^ 2 ≤ a ^ 4 * (3 * N ^ 2 + 2 * N - 1) := by
    have hident :
        (maxColNorm - 1) * (a ^ 4 * (2 * N - 1) - c * N ^ 2) =
          (maxColNorm - 1) * c * (N - 1) * (maxColNorm - N) +
          (maxColNorm - N) * (a ^ 4 * (2 * 1 - 1) - c * 1 ^ 2) +
          (N - 1) * (a ^ 4 * (2 * maxColNorm - 1) - c * maxColNorm ^ 2) := by
      ring
    have h1 : 0 ≤ (maxColNorm - 1) * c * (N - 1) * (maxColNorm - N) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by decide) hc.le) (by omega)) (by omega)
    have h2 : 0 ≤ (maxColNorm - N) * (a ^ 4 * (2 * 1 - 1) - c * 1 ^ 2) :=
      mul_nonneg (by omega) hf1
    have h3 : 0 ≤ (N - 1) * (a ^ 4 * (2 * maxColNorm - 1) - c * maxColNorm ^ 2) :=
      mul_nonneg (by omega) hfN
    have hprod : 0 ≤ (maxColNorm - 1) * (a ^ 4 * (2 * N - 1) - c * N ^ 2) := by linarith
    have hhm : (0 : Int) < maxColNorm - 1 := by decide
    have hdiff : 0 ≤ a ^ 4 * (2 * N - 1) - c * N ^ 2 := by nlinarith
    dsimp only [c] at hdiff
    linarith
  have ha4 : (0 : Int) ≤ a ^ 4 := by positivity
  have hsq : (b ^ 2 * N) ^ 2 ≤ (a ^ 2 * |det s|) ^ 2 := by
    have hmul : a ^ 4 * (3 * N ^ 2 + 2 * N - 1) ≤ a ^ 4 * (4 * |det s| ^ 2) :=
      mul_le_mul_of_nonneg_left hint ha4
    nlinarith
  have hL : 0 ≤ b ^ 2 * N := by positivity
  have hR : 0 ≤ a ^ 2 * |det s| := by positivity
  nlinarith

def InSpan (s : Pair) (w : Vec) : Prop :=
  ∃ a b : Int, w.x = a * s.u.x + b * s.v.x ∧ w.y = a * s.u.y + b * s.v.y

def Spans (source target : Pair) : Prop := InSpan source target.u ∧ InSpan source target.v

theorem inSpan_u (s : Pair) : InSpan s s.u := ⟨1, 0, by simp, by simp⟩
theorem inSpan_v (s : Pair) : InSpan s s.v := ⟨0, 1, by simp, by simp⟩
theorem spans_refl (s : Pair) : Spans s s := ⟨inSpan_u s, inSpan_v s⟩

theorem inSpan_trans {source middle : Pair} {w : Vec}
    (h : Spans source middle) (hw : InSpan middle w) : InSpan source w := by
  rcases h.1 with ⟨a, b, hux, huy⟩
  rcases h.2 with ⟨c, d, hvx, hvy⟩
  rcases hw with ⟨e, f, hwx, hwy⟩
  refine ⟨e * a + f * c, e * b + f * d, ?_, ?_⟩
  · rw [hwx, hux, hvx]; ring
  · rw [hwy, huy, hvy]; ring

theorem spans_trans {a b c : Pair} (hab : Spans a b) (hbc : Spans b c) : Spans a c :=
  ⟨inSpan_trans hab hbc.1, inSpan_trans hab hbc.2⟩

theorem spans_swap (s : Pair) : Spans s (swap s) := ⟨inSpan_v s, inSpan_u s⟩

theorem reduceSigned_spans (s : Pair) : Spans s (reduceSigned s) := by
  refine ⟨inSpan_u s, -squot s.u s.v, 1, ?_, ?_⟩ <;> simp only [reduceSigned] <;> ring

/-- No-sort signed-quotient Gauss reduction loop: reduces `v` by `u`, exits immediately
    when `norm u ≤ norm v'`, otherwise swaps `(u, v')` and repeats. -/
def runFuel : Nat → Pair → Pair
  | 0, s => s
  | fuel + 1, s =>
    let r := reduceSigned s
    if norm s.u ≤ norm r.v then r else runFuel fuel (swap r)

def iters : Nat → Pair → Nat
  | 0, _ => 0
  | fuel + 1, s =>
    let r := reduceSigned s
    if norm s.u ≤ norm r.v then 1 else 1 + iters fuel (swap r)

structure ReducedFrom (source result : Pair) : Prop where
  determinant : |det result| = |det source|
  lattice : Spans source result
  bounded : total result ≤ total source
  uDecreased : norm result.u ≤ norm source.u
  order : norm result.u ≤ norm result.v
  angle : 2 * |dot result.u result.v| ≤ norm result.u

theorem runFuel_spec (fuel : Nat) (s : Pair) (hd : det s ≠ 0) (enough : measure s ≤ fuel) :
    ReducedFrom s (runFuel fuel s) := by
  induction fuel generalizing s with
  | zero =>
    have pos := norm_pos s hd
    unfold measure at enough
    omega
  | succ fuel ih =>
    let r := reduceSigned s
    have rdet : det r = det s := reduceSigned_det s
    have rnz : det r ≠ 0 := by rwa [rdet]
    by_cases done : norm s.u ≤ norm r.v
    · change ReducedFrom s (if norm s.u ≤ norm r.v then r else runFuel fuel (swap r))
      rw [ite_eq_left done]
      exact ⟨congrArg abs rdet, reduceSigned_spans s, reduceSigned_total_le s hd,
        le_rfl, done, centered_abs s hd⟩
    · have hlt : norm r.v < norm s.u := by omega
      have snz : det (swap r) ≠ 0 := by rw [det_swap]; omega
      have spos : 0 < norm (swap r).u := norm_pos (swap r) snz
      have hmeas : measure (swap r) < measure s := by
        unfold measure
        change (norm r.v).toNat < (norm s.u).toNat
        have : 0 < norm r.v := spos
        omega
      have tail := ih (swap r) snz (by omega)
      change ReducedFrom s (if norm s.u ≤ norm r.v then r else runFuel fuel (swap r))
      rw [ite_eq_right done]
      refine ⟨?_, ?_, ?_, ?_, tail.order, tail.angle⟩
      · calc |det (runFuel fuel (swap r))| = |det (swap r)| := tail.determinant
          _ = |det r| := by rw [det_swap, abs_neg]
          _ = |det s| := congrArg abs rdet
      · exact spans_trans (reduceSigned_spans s) (spans_trans (spans_swap r) tail.lattice)
      · calc total (runFuel fuel (swap r)) ≤ total (swap r) := tail.bounded
          _ = total r := total_swap r
          _ ≤ total s := reduceSigned_total_le s hd
      · calc norm (runFuel fuel (swap r)).u ≤ norm (swap r).u := tail.uDecreased
          _ = norm r.v := rfl
          _ ≤ norm s.u := hlt.le

def Bounded (s : Pair) : Prop := total s < 2 ^ 36

theorem swap_bounded (s : Pair) (h : Bounded s) : Bounded (swap s) := by
  simpa only [Bounded, total_swap] using h

theorem reduceSigned_bounded (s : Pair) (hd : det s ≠ 0) (h : Bounded s) :
    Bounded (reduceSigned s) := lt_of_le_of_lt (reduceSigned_total_le s hd) h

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

theorem signed_num_bound (s : Pair) (h : Bounded s) :
    -(2 ^ 36) < (if 0 ≤ dot s.u s.v then dot s.u s.v + norm s.u / 2 else dot s.u s.v - norm s.u / 2) ∧
    (if 0 ≤ dot s.u s.v then dot s.u s.v + norm s.u / 2 else dot s.u s.v - norm s.u / 2) < 2 ^ 36 := by
  have norms := norm_bounds s h
  have dots := dot_bounds s
  unfold Bounded total at h
  unfold total at dots
  split <;> omega

theorem coordinate_bounds (s : Pair) (h : Bounded s) :
    |s.u.x| < 2 ^ 18 ∧ |s.u.y| < 2 ^ 18 ∧ |s.v.x| < 2 ^ 18 ∧ |s.v.y| < 2 ^ 18 := by
  have h1 : s.u.x ^ 2 < (2 ^ 18 : Int) ^ 2 := by
    have := sq_nonneg s.u.y; have := norm_nonneg s.v
    unfold Bounded total norm at h; nlinarith
  have h2 : s.u.y ^ 2 < (2 ^ 18 : Int) ^ 2 := by
    have := sq_nonneg s.u.x; have := norm_nonneg s.v
    unfold Bounded total norm at h; nlinarith
  have h3 : s.v.x ^ 2 < (2 ^ 18 : Int) ^ 2 := by
    have := sq_nonneg s.v.y; have := norm_nonneg s.u
    unfold Bounded total norm at h; nlinarith
  have h4 : s.v.y ^ 2 < (2 ^ 18 : Int) ^ 2 := by
    have := sq_nonneg s.v.x; have := norm_nonneg s.u
    unfold Bounded total norm at h; nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> nlinarith

theorem signed_word_exact (x : Int) (lo : -(2 ^ 62) < x) (hi : x < 2 ^ 62) :
    (BitVec.ofInt 64 x).toInt = x := by
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

theorem unsigned_word_exact (x : Int) (lo : 0 ≤ x) (hi : x < 2 ^ 36) :
    ((BitVec.ofInt 64 x).toNat : Int) = x := by
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt lo (by omega)]
  exact Int.toNat_of_nonneg lo

end HermiteSVP.Gauss
