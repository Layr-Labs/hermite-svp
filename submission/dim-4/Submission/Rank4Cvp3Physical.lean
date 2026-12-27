import Submission.Rank4CvpGram
namespace HermiteSVP.Rank4Research
open HermiteSVP.Dim3
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

/-- Rational geometry of a greedily reduced sorted three-vector prefix,
    including targets up to nine times the original vector. -/
structure TriPhysical (p : TriGram) (n b : ℚ) : Prop where
  d1lo : 1≤p.d1
  d2lo : 3/4≤p.d2
  blo : 1≤b
  bcap : b≤68718428164
  d1cap : p.d1≤68718428164
  d2cap : p.d2≤68718428164
  d3lo : b≤2*p.d3
  d3cap : p.d3≤b
  mu32 : |p.m32|≤1
  energy : p.d1*p.t1^2+p.d2*p.t2^2+p.d3*p.t3^2≤n
  ncap : n≤81*68718428164

theorem TriPhysical.d1pos {p : TriGram} {n b : ℚ} (h : TriPhysical p n b) : 0<p.d1 := by linarith [h.d1lo]
theorem TriPhysical.d2pos {p : TriGram} {n b : ℚ} (h : TriPhysical p n b) : 0<p.d2 := by linarith [h.d2lo]
theorem TriPhysical.d3pos {p : TriGram} {n b : ℚ} (h : TriPhysical p n b) : 0<p.d3 := by linarith [h.d3lo,h.blo]
theorem TriPhysical.proj2 {p : TriGram} {n b : ℚ} (h : TriPhysical p n b) : p.d2*p.t2^2≤n := by
  have h1 := mul_nonneg h.d1pos.le (sq_nonneg p.t1)
  have h3 := mul_nonneg h.d3pos.le (sq_nonneg p.t3)
  linarith [h.energy]
theorem TriPhysical.proj3 {p : TriGram} {n b : ℚ} (h : TriPhysical p n b) : p.d3*p.t3^2≤n := by
  have h1 := mul_nonneg h.d1pos.le (sq_nonneg p.t1)
  have h2 := mul_nonneg h.d2pos.le (sq_nonneg p.t2)
  linarith [h.energy]

theorem TriPhysical.t3_bound {p : TriGram} {n b : ℚ} (h : TriPhysical p n b) : |p.t3|≤4000000 := by
  have hhalf : (1/2:ℚ)≤p.d3 := by linarith [h.d3lo,h.blo]
  have hs := mul_le_mul_of_nonneg_right hhalf (sq_nonneg p.t3)
  have hproj := h.proj3
  by_contra hn
  have hp := mul_pos (show 0 < |p.t3|-4000000 by linarith) (show 0 < |p.t3|+4000000 by positivity)
  nlinarith only [hp,sq_abs p.t3,hs,hproj,h.ncap]
theorem TriPhysical.t2_bound {p : TriGram} {n b : ℚ} (h : TriPhysical p n b) : |p.t2|≤3000000 := by
  have hs := mul_le_mul_of_nonneg_right h.d2lo (sq_nonneg p.t2)
  have hproj := h.proj2
  by_contra hn
  have hp := mul_pos (show 0 < |p.t2|-3000000 by linarith) (show 0 < |p.t2|+3000000 by positivity)
  nlinarith only [hp,sq_abs p.t2,hs,hproj,h.ncap]

theorem window_error {x : ℚ} {q k : Int} (hq : 100*|x-(q:ℚ)|≤51) (hk : |k-q|≤1) :
    |(k:ℚ)-x|≤2 := by
  have hh : |(k:ℚ)-(q:ℚ)|≤1 := by exact_mod_cast hk
  have ht := abs_sub ((k:ℚ)-(q:ℚ)) (x-(q:ℚ))
  rw [show (k:ℚ)-(q:ℚ)-(x-(q:ℚ))=(k:ℚ)-x by ring] at ht
  linarith

theorem TriPhysical.k_bound {p : TriGram} {n b : ℚ} (h : TriPhysical p n b)
    {k : Int} (hk : |(k:ℚ)-p.t3|≤2) : |k|≤4000002 := by
  have hh := abs_add_le ((k:ℚ)-p.t3) p.t3
  rw [show (k:ℚ)-p.t3+p.t3=(k:ℚ) by ring] at hh
  have hb : |(k:ℚ)|≤4000002 := by linarith [h.t3_bound,hh]
  exact_mod_cast hb

theorem TriPhysical.t2slice_bound {p : TriGram} {n b : ℚ} (h : TriPhysical p n b)
    {k : Int} (hk : |(k:ℚ)-p.t3|≤2) : |p.t2-p.m32*(k:ℚ)|≤7000002 := by
  have kb : |(k:ℚ)|≤4000002 := by exact_mod_cast h.k_bound hk
  have hm : |p.m32*(k:ℚ)|≤4000002 := by
    rw [abs_mul]
    simpa using mul_le_mul h.mu32 kb (abs_nonneg _) (by norm_num : (0:ℚ)≤1)
  exact (abs_sub _ _).trans (by linarith [h.t2_bound,hm])

theorem TriPhysical.j_bound {p : TriGram} {n b : ℚ} (h : TriPhysical p n b)
    {j k : Int} (hk : |(k:ℚ)-p.t3|≤2) (hj : |(j:ℚ)-(p.t2-p.m32*(k:ℚ))|≤2) :
    |j|≤7000004 := by
  have ht := abs_add_le ((j:ℚ)-(p.t2-p.m32*(k:ℚ))) (p.t2-p.m32*(k:ℚ))
  rw [show (j:ℚ)-(p.t2-p.m32*(k:ℚ))+(p.t2-p.m32*(k:ℚ))=(j:ℚ) by ring] at ht
  have hj' : |(j:ℚ)|≤7000004 := by linarith [h.t2slice_bound hk,ht]
  exact_mod_cast hj'

theorem TriPhysical.k_weight {p : TriGram} {n b : ℚ} (h : TriPhysical p n b)
    {k : Int} (hk : |(k:ℚ)-p.t3|≤2) : b*(k:ℚ)^2≤4*n+8*b := by
  have hb : 0≤b := by linarith [h.blo]
  obtain ⟨hl,hu⟩ := abs_le.mp hk
  have herr : ((k:ℚ)-p.t3)^2≤4 := by
    nlinarith only [mul_nonneg (show 0≤2-((k:ℚ)-p.t3) by linarith) (show 0≤2+((k:ℚ)-p.t3) by linarith)]
  have hsq : (k:ℚ)^2≤2*p.t3^2+8 := by nlinarith only [herr,sq_nonneg ((k:ℚ)-2*p.t3)]
  have hbt := mul_le_mul_of_nonneg_right h.d3lo (sq_nonneg p.t3)
  have hmul := mul_le_mul_of_nonneg_left hsq hb
  nlinarith only [hbt,h.proj3,hmul]

theorem TriPhysical.leaf_cost {p : TriGram} {n b : ℚ} (h : TriPhysical p n b)
    {i j k : Int} (hk : |(k:ℚ)-p.t3|≤2)
    (hj : |(j:ℚ)-(p.t2-p.m32*(k:ℚ))|≤2)
    (hi : |(i:ℚ)+p.m21*(j:ℚ)+p.m31*(k:ℚ)-p.t1|≤1/2) :
    0≤n-(p.d1*p.t1^2+p.d2*p.t2^2+p.d3*p.t3^2)+p.loss i j k ∧
    n-(p.d1*p.t1^2+p.d2*p.t2^2+p.d3*p.t3^2)+p.loss i j k ≤ n+9*68718428164 := by
  have err4 {u : ℚ} (hu : |u|≤2) : u^2≤4 := by
    obtain ⟨hl,hh⟩ := abs_le.mp hu
    nlinarith only [mul_nonneg (show 0≤2-u by linarith) (show 0≤2+u by linarith)]
  have hj' : |(j:ℚ)+p.m32*(k:ℚ)-p.t2|≤2 := by convert hj using 2 <;> ring
  have h1 := mul_le_mul_of_nonneg_left (err_sq_quarter hi) h.d1pos.le
  have h2 := mul_le_mul_of_nonneg_left (err4 hj') h.d2pos.le
  have h3 := mul_le_mul_of_nonneg_left (err4 hk) h.d3pos.le
  have e1 := mul_nonneg h.d1pos.le (sq_nonneg p.t1)
  have e2 := mul_nonneg h.d2pos.le (sq_nonneg p.t2)
  have e3 := mul_nonneg h.d3pos.le (sq_nonneg p.t3)
  have loss0 : 0≤p.loss i j k := by
    unfold TriGram.loss TriGram.loss2
    exact add_nonneg (add_nonneg (mul_nonneg h.d1pos.le (sq_nonneg _)) (mul_nonneg h.d2pos.le (sq_nonneg _))) (mul_nonneg h.d3pos.le (sq_nonneg _))
  have lossCap : p.loss i j k≤9*68718428164 := by
    unfold TriGram.loss TriGram.loss2
    linarith only [h1,h2,h3,h.d1cap,h.d2cap,h.d3cap,h.bcap]
  constructor <;> linarith [h.energy,loss0,lossCap,e1,e2,e3]

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.TriPhysical.k_weight
#print axioms HermiteSVP.Rank4Research.TriPhysical.leaf_cost
