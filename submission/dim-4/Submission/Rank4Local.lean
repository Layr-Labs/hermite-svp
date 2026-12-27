import Submission.Math3D
/-! Lift of the accepted rank-three local contraction argument to three vectors
in four-dimensional ambient space.  This file is independent of RV64 traces. -/
namespace HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (branch1_drop branch3_drop)
abbrev Vec4 := Int × Int × Int × Int
@[simp] def vadd (u v : Vec4) : Vec4 := (u.1+v.1,u.2.1+v.2.1,u.2.2.1+v.2.2.1,u.2.2.2+v.2.2.2)
@[simp] def vneg (u : Vec4) : Vec4 := (-u.1,-u.2.1,-u.2.2.1,-u.2.2.2)
@[simp] def vsmul (c : Int) (u : Vec4) : Vec4 := (c*u.1,c*u.2.1,c*u.2.2.1,c*u.2.2.2)
@[simp] def dot4 (u v : Vec4) : Int := u.1*v.1+u.2.1*v.2.1+u.2.2.1*v.2.2.1+u.2.2.2*v.2.2.2
@[simp] def norm4 (u : Vec4) : Int := dot4 u u
theorem norm4_nonneg (u : Vec4) : 0≤norm4 u := by simp only [norm4,dot4]; nlinarith [sq_nonneg u.1, sq_nonneg u.2.1, sq_nonneg u.2.2.1, sq_nonneg u.2.2.2]
theorem proj_lower_bound {v1 v2 v3 : Vec4}
    (ha : 0 < norm4 v1) (_hac : norm4 v1 ≤ norm4 v2)
    (hg12 : 2 * |dot4 v1 v2| ≤ norm4 v1)
    (hg13 : 2 * |dot4 v3 v1| ≤ norm4 v1)
    (hg23 : 2 * |dot4 v3 v2| ≤ norm4 v2)
    (hdiag : ∀ c1 c2 : Int, (c1 = 1 ∨ c1 = -1) → (c2 = 1 ∨ c2 = -1) →
      0 ≤ norm4 v1 + norm4 v2 + 2 * c1 * c2 * dot4 v1 v2 + 2 * c1 * dot4 v3 v1 + 2 * c2 * dot4 v3 v2)
    {y1 y3 : Int} (hk : 2 ≤ |y3|) :
    let a := norm4 v1
    let c := norm4 v2
    let b := norm4 v3
    let k := |y3|
    a * (4 * k ^ 2 * b - 4 * (k - 1) * c - k ^ 2 * a) ≤
      4 * a * norm4 (vadd v2 (vadd (vsmul y1 v1) (vsmul y3 v3))) := by
  dsimp only
  set a := norm4 v1
  set c := norm4 v2
  set b := norm4 v3
  set g12 := dot4 v1 v2
  set g13 := dot4 v3 v1
  set g23 := dot4 v3 v2
  set k := |y3|
  have hcs : a * norm4 (vadd v2 (vadd (vsmul y1 v1) (vsmul y3 v3))) ≥
      (a * c - g12 ^ 2) + y3 ^ 2 * (a * b - g13 ^ 2) + 2 * y3 * (a * g23 - g12 * g13) := by
    have hexp : a * norm4 (vadd v2 (vadd (vsmul y1 v1) (vsmul y3 v3))) -
        ((a * c - g12 ^ 2) + y3 ^ 2 * (a * b - g13 ^ 2) + 2 * y3 * (a * g23 - g12 * g13)) =
        (a * y1 + g12 + y3 * g13) ^ 2 := by
      simp only [a, c, b, g12, g13, g23, norm4, dot4, vadd, vsmul]; ring
    nlinarith [sq_nonneg (a * y1 + g12 + y3 * g13)]
  set s : Int := if 0 ≤ y3 then 1 else -1
  have hs_pm : s = 1 ∨ s = -1 := by unfold s; split_ifs <;> simp
  have hs2 : s ^ 2 = 1 := by rcases hs_pm with h | h <;> simp [h]
  have hy3_eq : y3 = s * k := by
    unfold s k
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.mp h)]; ring
  set x := 2 * g12
  set y := 2 * s * g13
  set z := 2 * s * g23
  suffices hcore : 0 ≤ 4 * k * a * (c + z) + k ^ 2 * a ^ 2 - (x + k * y) ^ 2 by
    have hlin : 4 * ((a * c - g12 ^ 2) + (s * k) ^ 2 * (a * b - g13 ^ 2)
        + 2 * (s * k) * (a * g23 - g12 * g13))
        - a * (4 * k ^ 2 * b - 4 * (k - 1) * c - k ^ 2 * a) =
        4 * k * a * (c + z) + k ^ 2 * a ^ 2 - (x + k * y) ^ 2 := by
      dsimp only [x, y, z]
      calc 4 * ((a * c - g12 ^ 2) + (s * k) ^ 2 * (a * b - g13 ^ 2)
              + 2 * (s * k) * (a * g23 - g12 * g13))
              - a * (4 * k ^ 2 * b - 4 * (k - 1) * c - k ^ 2 * a)
          = 4 * k * a * (c + 2 * s * g23) + k ^ 2 * a ^ 2
              - (2 * g12 + k * (2 * s * g13)) ^ 2
              + 4 * k ^ 2 * (a * b - g13 ^ 2) * (s ^ 2 - 1)
              + 4 * k ^ 2 * g13 ^ 2 * (s ^ 2 - 1) := by ring
        _ = 4 * k * a * (c + 2 * s * g23) + k ^ 2 * a ^ 2
              - (2 * g12 + k * (2 * s * g13)) ^ 2 := by rw [hs2]; ring
    rw [hy3_eq] at hcs ⊢
    linarith
  have hx : |x| ≤ a := by dsimp only [x]; rw [abs_mul, abs_of_nonneg (by norm_num)]; exact hg12
  have hy : |y| ≤ a := by
    dsimp only [y]; rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
    rcases hs_pm with h | h <;> simp [h, hg13]
  have hz : |z| ≤ c := by
    dsimp only [z]; rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
    rcases hs_pm with h | h <;> simp [h, hg23]
  have hcz : 0 ≤ c + z := by linarith [(abs_le.mp hz).1]
  by_cases hxy : x * y ≤ 0
  · have hbound : (x + k * y) ^ 2 ≤ k ^ 2 * a ^ 2 := by
      have habs : |x + k * y| ≤ k * a := by
        rw [abs_le]
        have hx' := abs_le.mp hx
        have hy' := abs_le.mp hy
        by_cases hxn : 0 ≤ x
        · by_cases hyn : y ≤ 0
          · constructor <;> nlinarith
          · have hypos : 0 < y := not_le.mp hyn
            have hx0 : x = 0 := by
              by_contra hxne
              have : 0 < x := lt_of_le_of_ne hxn (Ne.symm hxne)
              exact not_lt.mpr hxy (mul_pos this hypos)
            rw [hx0]; constructor <;> nlinarith
        · have hxneg : x < 0 := not_le.mp hxn
          have hyn : 0 ≤ y := by
            by_contra hylt
            exact not_lt.mpr hxy (mul_pos_of_neg_of_neg hxneg (not_le.mp hylt))
          constructor <;> nlinarith
      have hsq1 : (x + k * y) ^ 2 = |x + k * y| ^ 2 := (sq_abs _).symm
      have hpos : 0 ≤ |x + k * y| := abs_nonneg _
      have hka0 : 0 ≤ k * a := mul_nonneg (by omega) ha.le
      rw [hsq1]
      have hle2 := mul_le_mul habs habs hpos hka0
      linarith [show (k * a) * (k * a) = k ^ 2 * a ^ 2 by ring,
                show |x + k * y| * |x + k * y| = |x + k * y| ^ 2 by ring]
    have h4ka : 0 ≤ 4 * k * a * (c + z) := mul_nonneg (mul_nonneg (by omega) ha.le) hcz
    linarith
  · have hxy_pos : 0 < x * y := not_le.mp hxy
    set u := |x|
    set v := |y|
    have hsq : (x + k * y) ^ 2 = (u + k * v) ^ 2 := by
      have hxy_eq : x * y = u * v := (abs_of_pos hxy_pos).symm.trans (abs_mul x y)
      calc (x + k * y) ^ 2 = x ^ 2 + 2 * k * (x * y) + k ^ 2 * y ^ 2 := by ring
        _ = u ^ 2 + 2 * k * (u * v) + k ^ 2 * v ^ 2 := by rw [← sq_abs x, ← sq_abs y, hxy_eq]
        _ = (u + k * v) ^ 2 := by ring
    rw [hsq]
    have hu0 : 0 ≤ u := abs_nonneg x
    have hv0 : 0 ≤ v := abs_nonneg y
    have hua : u ≤ a := hx
    have hva : v ≤ a := hy
    by_cases huv : u + v ≤ a
    · have hle1 : u + k * v ≤ k * a := by
        have : (k - 1) * v ≤ (k - 1) * a := mul_le_mul_of_nonneg_left hva (by omega)
        linarith
      have hpos : 0 ≤ u + k * v := add_nonneg hu0 (mul_nonneg (by omega) hv0)
      have hka0 : 0 ≤ k * a := mul_nonneg (by omega) ha.le
      have hle2 := mul_le_mul hle1 hle1 hpos hka0
      have h4ka : 0 ≤ 4 * k * a * (c + z) := mul_nonneg (mul_nonneg (by omega) ha.le) hcz
      linarith [show (u + k * v) * (u + k * v) = (u + k * v) ^ 2 by ring,
                show (k * a) * (k * a) = k ^ 2 * a ^ 2 by ring]
    · have hcz_diag : u + v - a ≤ c + z := by
        set σ : Int := if 0 < x then 1 else -1
        have hσ_pm : σ = 1 ∨ σ = -1 := by unfold σ; split_ifs <;> simp
        have hxσ : σ * x = u := by
          unfold σ u; split_ifs with h
          · rw [one_mul, abs_of_pos h]
          · have hxn : x < 0 := by
              rcases lt_or_eq_of_le (not_lt.mp h) with hlt | heq
              · exact hlt
              · exfalso; rw [heq, zero_mul] at hxy_pos; exact lt_irrefl 0 hxy_pos
            rw [abs_of_neg hxn]; ring
        have hyσ : σ * y = v := by
          unfold σ v; split_ifs with h
          · have hyp : 0 < y := by nlinarith
            rw [one_mul, abs_of_pos hyp]
          · have hxn : x < 0 := by
              rcases lt_or_eq_of_le (not_lt.mp h) with hlt | heq
              · exact hlt
              · exfalso; rw [heq, zero_mul] at hxy_pos; exact lt_irrefl 0 hxy_pos
            have hyn : y < 0 := by nlinarith
            rw [abs_of_neg hyn]; ring
        have hd := hdiag (-(σ * s)) s
          (by rcases hσ_pm with h1 | h1 <;> rcases hs_pm with h2 | h2 <;> simp [h1, h2])
          hs_pm
        have heq1 : 2 * (-(σ * s)) * s * g12 = -(σ * x) := by
          dsimp only [x]; calc 2 * (-(σ * s)) * s * g12 = -(σ * (s ^ 2) * (2 * g12)) := by ring
            _ = -(σ * (2 * g12)) := by rw [hs2, mul_one]
        have heq2 : 2 * (-(σ * s)) * g13 = -(σ * y) := by dsimp only [y]; ring
        have heq3 : 2 * s * g23 = z := rfl
        linarith
      set p := u + v - a
      set q := a - v
      have hp0 : 0 ≤ p := by omega
      have hpa : p ≤ a := by omega
      have hq0 : 0 ≤ q := by omega
      have hqa : q ≤ a := by omega
      have hlin : u + k * v = k * a + p - (k - 1) * q := by dsimp only [p, q]; ring
      rw [hlin]
      have hid : 4 * k * a * p + k ^ 2 * a ^ 2 - (k * a + p - (k - 1) * q) ^ 2 =
          p * (2 * k * a - p) + (k - 1) * q * (2 * k * a - (k - 1) * q) + 2 * (k - 1) * p * q := by
        ring
      have hka_ge : a ≤ k * a := by nlinarith only [ha, hk]
      have hterm1 : 0 ≤ p * (2 * k * a - p) := mul_nonneg hp0 (by linarith)
      have hterm2 : 0 ≤ (k - 1) * q * (2 * k * a - (k - 1) * q) := by
        have h1 : (k - 1) * q ≤ (k - 1) * a := mul_le_mul_of_nonneg_left hqa (by omega)
        have h2 : (k - 1) * a ≤ 2 * k * a := by linarith
        exact mul_nonneg (mul_nonneg (by omega) hq0) (by linarith)
      have hterm3 : 0 ≤ 2 * (k - 1) * p * q :=
        mul_nonneg (mul_nonneg (by omega) hp0) hq0
      have hmono : 4 * k * a * p ≤ 4 * k * a * (c + z) :=
        mul_le_mul_of_nonneg_left hcz_diag (mul_nonneg (by omega) ha.le)
      linarith

def SameSpan2 (v1 v2 u1 u2 : Vec4) : Prop :=
  ∃ a b c d : Int, (a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
    u1 = vadd (vsmul a v1) (vsmul b v2) ∧
    u2 = vadd (vsmul c v1) (vsmul d v2)

theorem SameSpan2.comb_to_orig {v1 v2 u1 u2 : Vec4} (h : SameSpan2 v1 v2 u1 u2) (x1 x2 : Int) :
    ∃ y1 y2 : Int, vadd (vsmul x1 u1) (vsmul x2 u2) = vadd (vsmul y1 v1) (vsmul y2 v2) := by
  rcases h with ⟨a, b, c, d, _, rfl, rfl⟩
  refine ⟨x1 * a + x2 * c, x1 * b + x2 * d, ?_⟩
  simp only [vadd, vsmul]; ext <;> ring

structure IterRec where
  u1 : Vec4
  u2 : Vec4
  w : Vec4
  terminated : Bool
  ha_pos : 0 < norm4 u1
  hac : norm4 u1 ≤ norm4 u2
  hg12 : 2 * |dot4 u1 u2| ≤ norm4 u1
  hg13 : 2 * |dot4 w u1| ≤ norm4 u1
  hg23 : 2 * |dot4 w u2| ≤ norm4 u2
  hcvp : ∀ x1 x2 : Int, norm4 w ≤ norm4 (vadd w (vadd (vsmul x1 u1) (vsmul x2 u2)))
  hdiag : ∀ c1 c2 : Int, (c1 = 1 ∨ c1 = -1) → (c2 = 1 ∨ c2 = -1) →
    0 ≤ norm4 u1 + norm4 u2 + 2 * c1 * c2 * dot4 u1 u2 + 2 * c1 * dot4 w u1 + 2 * c2 * dot4 w u2
  hterm_iff : terminated = true ↔ norm4 u2 ≤ norm4 w

/-- Transition invariant between consecutive outer iterations `r0` and `r1`. -/
structure ValidNext (r0 r1 : IterRec) : Prop where
  not_term : r0.terminated = false
  span : SameSpan2 r0.u1 r0.w r1.u1 r1.u2
  w_comb : ∃ x1 x2 : Int, r1.w = vadd r0.u2 (vadd (vsmul x1 r1.u1) (vsmul x2 r1.u2))
  u1_le : norm4 r1.u1 ≤ min (norm4 r0.u1) (norm4 r0.w)
  u2_le : norm4 r1.u2 ≤ max (norm4 r0.u1) (norm4 r0.w)
  branch1_eq : norm4 r0.u1 ≤ norm4 r0.w → r1.u1 = r0.u1 ∧ r1.u2 = r0.w

private theorem gauss2d_min_u2 {u1 u2 : Vec4}
    (ha : 0 < norm4 u1) (hg12 : 2 * |dot4 u1 u2| ≤ norm4 u1) (y : Int) :
    norm4 u2 ≤ norm4 (vadd u2 (vsmul y u1)) := by
  have hexp : norm4 (vadd u2 (vsmul y u1)) = norm4 u2 + y ^ 2 * norm4 u1 + 2 * y * dot4 u1 u2 := by
    simp only [norm4, dot4, vadd, vsmul]; ring
  rw [hexp]
  have h1 : |2 * y * dot4 u1 u2| ≤ |y| * norm4 u1 := by
    calc |2 * y * dot4 u1 u2| = |y| * (2 * |dot4 u1 u2|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : Int) ≤ 2)]; ring
      _ ≤ |y| * norm4 u1 := mul_le_mul_of_nonneg_left hg12 (abs_nonneg y)
  have h2 : |y| ≤ y ^ 2 := by
    rw [← sq_abs y]
    by_cases hy : |y| = 0
    · rw [hy]; norm_num
    · have : 1 ≤ |y| := by have := abs_nonneg y; omega
      nlinarith
  have h3 : |y| * norm4 u1 ≤ y ^ 2 * norm4 u1 := mul_le_mul_of_nonneg_right h2 ha.le
  linarith [(abs_le.mp h1).1]

private theorem next_w_y3_ge2 {r0 r1 : IterRec} (hnext : ValidNext r0 r1)
    (hlt : norm4 r1.w < norm4 r0.w) :
    ∃ y1 y3 : Int, 2 ≤ |y3| ∧ r1.w = vadd r0.u2 (vadd (vsmul y1 r0.u1) (vsmul y3 r0.w)) := by
  rcases hnext.w_comb with ⟨x1, x2, hw⟩
  obtain ⟨y1, y3, hy⟩ := hnext.span.comb_to_orig x1 x2
  rw [hy] at hw
  have hbw : norm4 r0.w < norm4 r0.u2 := by
    have := hnext.not_term
    have hiff := r0.hterm_iff
    by_contra hge
    have : r0.terminated = true := hiff.mpr (not_lt.mp hge)
    rw [hnext.not_term] at this; exact Bool.false_ne_true this
  refine ⟨y1, y3, ?_, hw⟩
  by_contra hlt2
  have hlt2' := abs_lt.mp (show |y3| < 2 by omega)
  have hcases : y3 = 0 ∨ y3 = 1 ∨ y3 = -1 := by omega
  rcases hcases with rfl | rfl | rfl
  · have hsimp : vadd r0.u2 (vadd (vsmul y1 r0.u1) (vsmul 0 r0.w)) = vadd r0.u2 (vsmul y1 r0.u1) := by
      simp [vadd, vsmul]
    rw [hsimp] at hw
    have hge := gauss2d_min_u2 r0.ha_pos r0.hg12 y1
    rw [← hw] at hge
    omega
  · have hperm : vadd r0.u2 (vadd (vsmul y1 r0.u1) (vsmul 1 r0.w)) =
        vadd r0.w (vadd (vsmul y1 r0.u1) (vsmul 1 r0.u2)) := by
      simp only [vadd, vsmul]; ext <;> ring
    rw [hperm] at hw
    have hge := r0.hcvp y1 1
    rw [← hw] at hge
    omega
  · have hperm : vneg (vadd r0.u2 (vadd (vsmul y1 r0.u1) (vsmul (-1) r0.w))) =
        vadd r0.w (vadd (vsmul (-y1) r0.u1) (vsmul (-1) r0.u2)) := by
      simp only [vneg, vadd, vsmul]; ext <;> ring
    have hneg_norm : norm4 (vneg r1.w) = norm4 r1.w := by simp only [norm4, dot4, vneg]; ring
    have hge := r0.hcvp (-y1) (-1)
    rw [← hperm, ← hw, hneg_norm] at hge
    omega

private theorem nonterminal_short {r : IterRec} (h : r.terminated = false) :
    norm4 r.w < norm4 r.u2 := by
  by_contra hn
  have ht := r.hterm_iff.mpr (not_lt.mp hn)
  rw [h] at ht
  exact Bool.false_ne_true ht

/-- Keep the dependence on the first norm in the projection inequality
instead of replacing it by the second norm as in branch3_drop. -/
private theorem branch_first_sharper {a b c nw k : Int}
    (ha : 0 < a) (hac : a ≤ c) (hk : 2 ≤ k)
    (hproj : a * (4 * k ^ 2 * b - 4 * (k - 1) * c - k ^ 2 * a) ≤ 4 * a * nw)
    (hshort : nw < b) : 3 * b < a + c := by
  have h1 : 4 * k ^ 2 * b - 4 * (k - 1) * c - k ^ 2 * a ≤ 4 * nw := by
    nlinarith
  have h2 : 4 * (k ^ 2 - 1) * b < 4 * (k - 1) * c + k ^ 2 * a := by
    nlinarith only [h1, hshort]
  have hk2 : 4 ≤ k ^ 2 := by
    have hh := mul_nonneg (show 0 ≤ k - 2 by omega) (show 0 ≤ k + 2 by omega)
    nlinarith only [hh]
  by_contra hn
  have hm := mul_le_mul_of_nonneg_right (show a + c ≤ 3 * b by omega)
    (show 0 ≤ 4 * (k ^ 2 - 1) by omega)
  have hpa := mul_nonneg (show 0 ≤ k ^ 2 - 4 by omega) ha.le
  have hpc := mul_nonneg (mul_nonneg (show 0 ≤ k - 1 by omega)
    (show 0 ≤ k - 2 by omega)) (show 0 ≤ c by omega)
  nlinarith only [h2, hm, hpa, hpc]

private theorem second_insert_drop {r0 r1 : IterRec} (h01 : ValidNext r0 r1)
    (h1nt : r1.terminated = false) (hab : norm4 r0.u1 ≤ norm4 r0.w) :
    2 * norm4 r0.w < norm4 r0.u2 := by
  obtain ⟨_, hu2⟩ := h01.branch1_eq hab
  have hlt : norm4 r1.w < norm4 r0.w := by
    have h := nonterminal_short h1nt
    rwa [hu2] at h
  obtain ⟨y1, y3, hk, hw⟩ := next_w_y3_ge2 h01 hlt
  have hproj := proj_lower_bound r0.ha_pos r0.hac r0.hg12 r0.hg13 r0.hg23 r0.hdiag (y1 := y1) hk
  rw [← hw] at hproj
  exact branch1_drop r0.ha_pos hab hk hproj hlt

private def traceProduct (r : IterRec) : Int := norm4 r.u1 * norm4 r.u2
private theorem trace_product_next {r s : IterRec} (h : ValidNext r s) :
    traceProduct s ≤ norm4 r.u1 * norm4 r.w := by
  have hb := norm4_nonneg r.w
  have ha := h.u1_le
  have hc := h.u2_le
  unfold traceProduct
  by_cases hab : norm4 r.u1 ≤ norm4 r.w
  · rw [min_eq_left hab] at ha
    rw [max_eq_right hab] at hc
    exact mul_le_mul ha hc (norm4_nonneg _) r.ha_pos.le
  · rw [min_eq_right (le_of_not_ge hab)] at ha
    rw [max_eq_left (le_of_not_ge hab)] at hc
    calc
      _ ≤ norm4 r.w * norm4 r.u1 := mul_le_mul ha hc (norm4_nonneg _) hb
      _ = _ := mul_comm _ _

private theorem trace_product_mono {r s : IterRec} (h : ValidNext r s) :
    traceProduct s ≤ traceProduct r := by
  unfold traceProduct at ⊢
  exact (trace_product_next h).trans (mul_le_mul_of_nonneg_left (nonterminal_short h.not_term).le r.ha_pos.le)

/-- Every two visits with a nonterminal successor more than halve the
product of squared prefix lengths. -/
theorem two_step_product {r s t : IterRec} (hrs : ValidNext r s)
    (hst : ValidNext s t) (ht : t.terminated = false) : 2 * traceProduct t < traceProduct r := by
  have hp1 := trace_product_next hrs
  have hp2 := trace_product_next hst
  have hmono := trace_product_mono hst
  unfold traceProduct at hp1 hp2 hmono ⊢
  have hbw := nonterminal_short hrs.not_term
  have ha1 := hrs.u1_le
  have hc1 := hrs.u2_le
  have hbpos : 0 < norm4 r.w := s.ha_pos.trans_le (ha1.trans (min_le_right _ _))
  by_cases hab : norm4 r.u1 ≤ norm4 r.w
  · have hd := second_insert_drop hrs hst.not_term hab
    have hm := mul_lt_mul_of_pos_left hd r.ha_pos
    nlinarith only [hp1, hmono, hm]
  · have hab' : norm4 r.w < norm4 r.u1 := lt_of_not_ge hab
    rw [min_eq_right hab'.le] at ha1
    rw [max_eq_left hab'.le] at hc1
    by_cases hlt : norm4 s.w < norm4 r.w
    · obtain ⟨y1, y3, hk, hw⟩ := next_w_y3_ge2 hrs hlt
      have hproj := proj_lower_bound r.ha_pos r.hac r.hg12 r.hg13 r.hg23 r.hdiag (y1 := y1) hk
      rw [← hw] at hproj
      have hd := branch_first_sharper r.ha_pos r.hac hk hproj hlt
      have hp := mul_le_mul ha1 hlt.le (norm4_nonneg _) hbpos.le
      have hsq : 2 * norm4 r.w ^ 2 ≤ norm4 r.u1 * norm4 r.u2 := by
        by_cases hhalf : 2 * norm4 r.w ≤ norm4 r.u2
        · have hm1 := mul_le_mul_of_nonneg_right hhalf hbpos.le
          have hm2 := mul_le_mul_of_nonneg_right hab'.le (norm4_nonneg r.u2)
          nlinarith only [hm1, hm2]
        · have hm1 := mul_lt_mul_of_pos_right hd (r.ha_pos.trans_le r.hac)
          have hm2 := mul_nonneg (show 0 ≤ norm4 r.u2 - norm4 r.w by omega)
            (show 0 ≤ 2 * norm4 r.w - norm4 r.u2 by omega)
          nlinarith only [hm1, hm2]
      have hpstrict := mul_lt_mul_of_pos_left hlt hbpos
      have hp' := mul_le_mul_of_nonneg_right ha1 (norm4_nonneg s.w)
      nlinarith only [hp2, hp', hpstrict, hsq]
    · have hbs : norm4 s.u1 ≤ norm4 s.w := ha1.trans (le_of_not_gt hlt)
      have hd := second_insert_drop hst ht hbs
      have hm1 := mul_le_mul_of_nonneg_right ha1 (norm4_nonneg s.w)
      have hm2 := mul_lt_mul_of_pos_left (hd.trans_le hc1) hbpos
      have hm3 := mul_le_mul_of_nonneg_left hbw.le r.ha_pos.le
      nlinarith only [hp2, hm1, hm2, hm3]


end HermiteSVP.Rank4Local
#print axioms HermiteSVP.Rank4Local.two_step_product
