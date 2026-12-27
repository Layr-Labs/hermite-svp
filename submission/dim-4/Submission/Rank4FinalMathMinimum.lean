import Submission.Rank4FinalMathCoverage
namespace HermiteSVP.Rank4Research
open HermiteSVP.Rank4Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

theorem norm4_vsmul (i : Int) (v : Vec4) : norm4 (vsmul i v)=i^2*norm4 v := by
  simp only [norm4,dot4,vsmul]; ring

theorem comb4_norm_neg (u v z w : Vec4) (a b c d : Int) :
    norm4 (comb4 u v z w (-a) (-b) (-c) (-d))=norm4 (comb4 u v z w a b c d) := by
  simp only [norm4,dot4,comb4,vadd,vsmul]; ring

theorem comb4_residual (u v z w : Vec4) (a b c d : Int) :
    comb4 u v z w a b c d=residual4 (vsmul d w) u v z (-a) (-b) (-c) := by
  simp only [comb4,residual4,vadd,vsmul]; ext <;> ring

theorem comb4_zero (u v z w : Vec4) : comb4 u v z w 0 0 0 0=(0,0,0,0) := by simp [comb4,vadd,vsmul]

theorem norm4_zero_of_zero : norm4 (0,0,0,0)=0 := by decide

theorem norm4_eq_zero_iff (v : Vec4) : norm4 v=0 ↔ v=(0,0,0,0) := by
  constructor
  · intro h
    obtain ⟨h0,h1,h2,h3⟩ := norm4_component_bounds v
    rw [h] at h0 h1 h2 h3
    ext <;> nlinarith
  · rintro rfl; exact norm4_zero_of_zero

theorem abs_nonzero_int {i : Int} (hi : i≠0) : 1≤|i| := by
  rcases lt_or_gt_of_ne hi with h|h
  · rw [abs_of_neg h]; omega
  · rw [abs_of_pos h]; omega

theorem abs_atleast2 {i : Int} (h0 : i≠0) (h1 : i≠1) (hm : i ≠ -1) : 2 ≤ |i| := by
  by_cases h : 0 ≤ i
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_neg (by omega : i<0)]; omega

/-- The Gauss pair, even when embedded in four dimensions, attains its
    exact squared shortest length at its first column. -/
theorem pair_minimal {u v z w : Vec4} (ha : 0<norm4 u) (hs : norm4 u≤norm4 v)
    (hg : 2*|dot4 u v|≤norm4 u) (a b : Int) (hn : a≠0 ∨ b≠0) :
    norm4 u≤norm4 (comb4 u v z w a b 0 0) := by
  let A := norm4 u
  let C := norm4 v
  let G := dot4 u v
  let P := |a|
  let Q := |b|
  have hp : 0≤P := abs_nonneg _
  have hq : 0≤Q := abs_nonneg _
  have hpq : 1≤P^2+Q^2-P*Q := by
    have H := sq_nonneg (P-Q)
    by_cases h : a=0
    · have hP : P=0 := by simp [P,h]
      have hQ : 1≤Q := abs_nonzero_int (hn.resolve_left (by simpa [h]))
      have HH := mul_nonneg (show 0≤Q-1 by omega) (show 0≤Q+1 by omega)
      nlinarith only [H,hP,hQ,HH]
    · have hP : 1≤P := abs_nonzero_int h
      by_cases h' : b=0
      · have hQ : Q=0 := by simp [Q,h']
        have HH := mul_nonneg (show 0≤P-1 by omega) (show 0≤P+1 by omega)
        nlinarith only [H,hP,hQ,HH]
      · have hQ : 1≤Q := abs_nonzero_int h'
        have HH := mul_le_mul hP hQ (by decide : (0:Int)≤1) hp
        nlinarith only [H,HH]
  have hcross : -A*P*Q≤2*G*a*b := by
    have h := mul_le_mul_of_nonneg_left hg (mul_nonneg hp hq)
    change P*Q*(2*|G|)≤P*Q*A at h
    have he : |2*G*a*b|=2 * |G| * P * Q := by rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by decide : (0:Int)≤2)]
    have hh := neg_abs_le (2*G*a*b)
    rw [he] at hh
    nlinarith only [h,hh]
  have hsq1 : P^2=a^2 := sq_abs _
  have hsq2 : Q^2=b^2 := sq_abs _
  have h1 := mul_le_mul_of_nonneg_left hpq ha.le
  have h2 := mul_le_mul_of_nonneg_right hs (sq_nonneg b)
  have E : norm4 (comb4 u v z w a b 0 0)=A*a^2+C*b^2+2*G*a*b := by
    simp only [A,C,G,comb4,norm4,dot4,vadd,vsmul]; ring
  rw [E]
  change A≤A*a^2+C*b^2+2*G*a*b
  change A*1≤A*(P^2+Q^2-P*Q) at h1
  change A*b^2≤C*b^2 at h2
  rw [hsq1,hsq2] at h1
  nlinarith only [hcross,h1,h2]

/-- First three columns of a reduced prefix attain the exact shortest
    vector on the first column. -/
theorem prefix_minimal {u v z w : Vec4} (r : ReducedPrefix3 u v z) (a b c : Int)
    (hn : a≠0 ∨ b≠0 ∨ c≠0) : norm4 u≤norm4 (comb4 u v z w a b c 0) := by
  by_cases hc : c=0
  · subst c
    exact pair_minimal r.positive r.sorted12 r.gauss a b (by simpa using hn)
  by_cases h1 : c=1
  · subst c
    have hh := r.closest (-a) (-b)
    have he : comb4 u v z w a b 1 0=residual4 z u v z (-a) (-b) 0 := by
      simp only [comb4,residual4,vadd,vsmul]; ext <;> ring
    rw [he]
    exact r.sorted12.trans (r.sorted23.trans hh)
  by_cases hm : c = -1
  · subst c
    have hh := r.closest a b
    have he : norm4 (comb4 u v z w a b (-1) 0)=norm4 (residual4 z u v z a b 0) := by
      simp only [comb4,residual4,vadd,vsmul,norm4,dot4]; ring
    rw [he]
    exact r.sorted12.trans (r.sorted23.trans hh)
  have hab := abs_atleast2 hc h1 hm
  let p := vectorGram u v z w
  have h := r.covering (w:=w)
  have h2 := gauss_d2 r.positive r.sorted12 r.gauss
  have e1 : p.d1=(norm4 u:ℚ) := rfl
  have h2' : p.d2≤norm4 v := h2.2.2
  have hu : (norm4 u:ℚ)≤norm4 v := by exact_mod_cast r.sorted12
  have hv : (norm4 v:ℚ)≤norm4 z := by exact_mod_cast r.sorted23
  have hnz : (0:ℚ)<norm4 z := by exact_mod_cast (r.positive.trans_le (r.sorted12.trans r.sorted23))
  change (norm4 z:ℚ)-(p.d1+p.d2)/4≤p.d3 at h
  have hd : (norm4 z:ℚ)≤2*p.d3 := by linarith
  obtain ⟨hp1,hp2,hp3⟩ := r.gso_pos (w:=w)
  have e := fourth_decomp (w:=w) r a b c 0
  change (norm4 (comb4 u v z w a b c 0):ℚ)=_ + p.d1*((a:ℚ)+p.m21*b+p.m31*c+p.t1*(0:ℤ))^2+p.d2*((b:ℚ)+p.m32*c+p.t2*(0:ℤ))^2+p.d3*((c:ℚ)+p.t3*(0:ℤ))^2 at e
  push_cast at e
  simp only [zero_pow (by decide : 2≠0),zero_mul,mul_zero,zero_add,add_zero] at e
  have ha : 0≤p.d1*((a:ℚ)+p.m21*b+p.m31*c)^2 := by positivity
  have hb : 0≤p.d2*((b:ℚ)+p.m32*c)^2 := by positivity
  have hc' : (2:ℚ)≤|(c:ℚ)| := by exact_mod_cast hab
  have hsq : (4:ℚ)≤(c:ℚ)^2 := by
    have hh := mul_nonneg (show 0≤|(c:ℚ)|-2 by linarith) (show 0≤|(c:ℚ)|+2 by positivity)
    nlinarith only [hh,sq_abs (c:ℚ)]
  have HP := mul_le_mul_of_nonneg_left hsq hp3.le
  have H : (norm4 u:ℚ)≤(norm4 (comb4 u v z w a b c 0):ℚ) := by linarith only [e,ha,hb,HP,hd,hu,hv,hnz]
  exact_mod_cast H

/-- The sorted exit of the rank-four greedy reduction is an exact SVP
    solution. -/
theorem strong_minimal {u v z w : Vec4} (r : ReducedPrefix3 u v z) (red : Closest4 u v z w)
    (hs : norm4 z≤norm4 w) (a b c d : Int) (hn : a≠0 ∨ b≠0 ∨ c≠0 ∨ d≠0) :
    norm4 u≤norm4 (comb4 u v z w a b c d) := by
  by_cases h0 : d=0
  · subst d
    exact prefix_minimal r a b c (by simpa using hn)
  by_cases h1 : d=1
  · subst d
    have hh := red (-a) (-b) (-c)
    have E : comb4 u v z w a b c 1=residual4 w u v z (-a) (-b) (-c) := by simp only [comb4,residual4,vadd,vsmul]; ext <;> ring
    rw [E]
    exact r.sorted12.trans (r.sorted23.trans (hs.trans hh))
  by_cases hm : d = -1
  · subst d
    have hh := red a b c
    have E : norm4 (comb4 u v z w a b c (-1))=norm4 (residual4 w u v z a b c) := by simp only [comb4,residual4,norm4,dot4,vadd,vsmul]; ring
    rw [E]
    exact r.sorted12.trans (r.sorted23.trans (hs.trans hh))
  exact strong_last_large r red hs a b c d (abs_atleast2 h0 h1 hm)

/-- The finite enumeration over multiples 2..9 is sufficient. The best
    candidate must be no longer than u and w, and no longer than the
    exact three-dimensional CVP result for each tested positive multiple. -/
theorem weak_minimal {u v z w best : Vec4} (r : ReducedPrefix3 u v z) (red : Closest4 u v z w)
    (hw : 97*norm4 z≤128*norm4 w)
    (hu : norm4 best≤norm4 u) (hwb : norm4 best≤norm4 w)
    (henum : ∀ d : Int, 2≤d → d≤9 → ∀ i j k : Int,
      norm4 best≤norm4 (residual4 (vsmul d w) u v z i j k))
    (a b c d : Int) (hn : a≠0 ∨ b≠0 ∨ c≠0 ∨ d≠0) :
    norm4 best≤norm4 (comb4 u v z w a b c d) := by
  by_cases hshort : norm4 (comb4 u v z w a b c d)≤norm4 w
  · have hd := weak_coeff9 r red hw a b c d hshort
    by_cases h0 : d=0
    · subst d
      exact hu.trans (prefix_minimal r a b c (by simpa using hn))
    by_cases h1 : d=1
    · subst d
      have hh := red (-a) (-b) (-c)
      have E : comb4 u v z w a b c 1=residual4 w u v z (-a) (-b) (-c) := by simp only [comb4,residual4,vadd,vsmul]; ext <;> ring
      rw [E]; exact hwb.trans hh
    by_cases hm : d = -1
    · subst d
      have hh := red a b c
      have E : norm4 (comb4 u v z w a b c (-1))=norm4 (residual4 w u v z a b c) := by simp only [comb4,residual4,norm4,dot4,vadd,vsmul]; ring
      rw [E]; exact hwb.trans hh
    by_cases hp : 0<d
    · rw [abs_of_pos hp] at hd
      rw [comb4_residual]
      exact henum d (by omega) (by omega) (-a) (-b) (-c)
    · rw [abs_of_nonpos (by omega : d≤0)] at hd
      have hh := henum (-d) (by omega) (by omega) a b c
      have E := comb4_residual u v z w (-a) (-b) (-c) (-d)
      rw [neg_neg,neg_neg,neg_neg] at E
      rw [←E,comb4_norm_neg] at hh
      exact hh
  · omega

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.pair_minimal
#print axioms HermiteSVP.Rank4Research.prefix_minimal
#print axioms HermiteSVP.Rank4Research.strong_minimal
#print axioms HermiteSVP.Rank4Research.weak_minimal
