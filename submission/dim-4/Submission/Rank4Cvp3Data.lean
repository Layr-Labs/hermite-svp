import Submission.Rank4Cvp3Physical
import Submission.Rank4CandidateCost
namespace HermiteSVP.Rank4Research
open HermiteSVP.Dim3
open RiscvZkvm.Rv64
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def ThirdContext.geo (p : ThirdContext) : TriGram :=
  gramTri p.a.toInt p.c.toInt p.b.toInt p.g.toInt p.f.toInt p.h.toInt p.x.toInt p.y.toInt p.z.toInt
def ThirdContext.firstNum (p : ThirdContext) : Int :=
  tripleNum p.a.toInt p.c.toInt p.g.toInt p.f.toInt p.h.toInt p.x.toInt p.y.toInt p.z.toInt
def ThirdContext.firstDen (p : ThirdContext) : Int :=
  tripleDen p.a.toInt p.c.toInt p.b.toInt p.g.toInt p.f.toInt p.h.toInt

structure Cvp3Physical (p : ThirdContext) : Prop where
  aPos : 0<p.a.toInt
  ac : p.a.toInt≤p.c.toInt
  cb : p.c.toInt≤p.b.toInt
  bCap : p.b.toInt≤68718428164
  gauss : 2*|p.g.toInt|≤p.a.toInt
  fCap : |p.f.toInt|≤68718428164
  hCap : |p.h.toInt|≤68718428164
  xCap : |p.x.toInt|≤9*68718428164
  yCap : |p.y.toInt|≤9*68718428164
  zCap : |p.z.toInt|≤9*68718428164
  nPos : 0≤p.n.toInt
  nCap : p.n.toInt≤81*68718428164
  zSq : p.z.toInt^2≤p.b.toInt*p.n.toInt
  covering : (p.b.toInt:ℚ)-(p.geo.d1+p.geo.d2)/4≤p.geo.d3
  energy : p.geo.d1*p.geo.t1^2+p.geo.d2*p.geo.t2^2+p.geo.d3*p.geo.t3^2≤(p.n.toInt:ℚ)

theorem Cvp3Physical.d2_id {p : ThirdContext} (h : Cvp3Physical p) :
    (p.a.toInt:ℚ)*p.geo.d2=(p.den:ℚ) := by
  have ha : (p.a.toInt:ℚ)≠0 := by exact_mod_cast h.aPos.ne'
  unfold ThirdContext.geo gramTri ThirdContext.den
  push_cast
  field_simp [ha]

theorem Cvp3Physical.d2_bounds {p : ThirdContext} (h : Cvp3Physical p) :
    3*(p.c.toInt:ℚ)≤4*p.geo.d2 ∧ p.geo.d2≤(p.c.toInt:ℚ) := by
  have ha : 0<(p.a.toInt:ℚ) := by exact_mod_cast h.aPos
  have opt : 3*p.a.toInt*p.c.toInt≤4*p.den := by
    have hgBound := h.gauss
    have haInt := h.aPos
    have hg := sq_nonneg (|p.g.toInt|)
    have hg' := mul_nonneg (show 0≤p.a.toInt-2*|p.g.toInt| by omega) (show 0≤p.a.toInt+2*|p.g.toInt| by have := abs_nonneg p.g.toInt; omega)
    have hmul := mul_le_mul_of_nonneg_left h.ac h.aPos.le
    unfold ThirdContext.den
    nlinarith only [hg',sq_abs p.g.toInt,hmul]
  have opt' : 3*(p.a.toInt:ℚ)*(p.c.toInt:ℚ)≤4*(p.den:ℚ) := by exact_mod_cast opt
  have up : (p.den:ℚ)≤(p.a.toInt:ℚ)*(p.c.toInt:ℚ) := by
    unfold ThirdContext.den
    push_cast
    nlinarith only [sq_nonneg (p.g.toInt:ℚ)]
  have hid := h.d2_id
  constructor
  · apply le_of_mul_le_mul_left _ ha
    nlinarith only [hid,opt']
  · apply le_of_mul_le_mul_left _ ha
    linarith only [up,hid]

theorem Cvp3Physical.den_pos {p : ThirdContext} (h : Cvp3Physical p) : 0<p.den := by
  have ha : 0<(p.a.toInt:ℚ) := by exact_mod_cast h.aPos
  have hc : 0<(p.c.toInt:ℚ) := by exact_mod_cast (h.aPos.trans_le h.ac)
  have hd : 0<p.geo.d2 := by linarith [h.d2_bounds.1]
  have hv := mul_pos ha hd
  rw [h.d2_id] at hv
  exact_mod_cast hv

theorem Cvp3Physical.geo_pos {p : ThirdContext} (h : Cvp3Physical p) : 0<p.geo.d2 ∧ 0<p.geo.d3 := by
  have ha : 0<(p.a.toInt:ℚ) := by exact_mod_cast h.aPos
  have hc : (p.a.toInt:ℚ)≤p.c.toInt := by exact_mod_cast h.ac
  have hb : (p.c.toInt:ℚ)≤p.b.toInt := by exact_mod_cast h.cb
  have hd1 : p.geo.d1=(p.a.toInt:ℚ) := rfl
  constructor <;> linarith [h.d2_bounds.1,h.d2_bounds.2,h.covering]

theorem Cvp3Physical.tri {p : ThirdContext} (h : Cvp3Physical p) :
    TriPhysical p.geo p.n.toInt p.b.toInt := by
  have haInt := h.aPos
  have ha : (1:ℚ)≤p.a.toInt := by exact_mod_cast (show 1≤p.a.toInt by omega)
  have hc : (p.a.toInt:ℚ)≤p.c.toInt := by exact_mod_cast h.ac
  have hb : (p.c.toInt:ℚ)≤p.b.toInt := by exact_mod_cast h.cb
  have hB : (p.b.toInt:ℚ)≤68718428164 := by exact_mod_cast h.bCap
  have hN : (p.n.toInt:ℚ)≤81*68718428164 := by exact_mod_cast h.nCap
  have hd1 : p.geo.d1=(p.a.toInt:ℚ) := rfl
  have db := h.d2_bounds
  have h2 : (p.c.toInt:ℚ)-(p.g.toInt:ℚ)^2/(p.a.toInt:ℚ)≠0 := h.geo_pos.1.ne'
  have h3 : (p.b.toInt:ℚ)-(p.f.toInt:ℚ)^2/(p.a.toInt:ℚ)-((p.h.toInt:ℚ)-(p.g.toInt:ℚ)*(p.f.toInt:ℚ)/(p.a.toInt:ℚ))^2/
      ((p.c.toInt:ℚ)-(p.g.toInt:ℚ)^2/(p.a.toInt:ℚ))≠0 := h.geo_pos.2.ne'
  have coeff := gramTri_coeffs (p.a.toInt:ℚ) (p.c.toInt:ℚ) (p.b.toInt:ℚ) (p.g.toInt:ℚ) (p.f.toInt:ℚ) (p.h.toInt:ℚ) (p.x.toInt:ℚ) (p.y.toInt:ℚ) (p.z.toInt:ℚ)
    (by linarith) h2 h3
  change p.geo.d1=p.a.toInt ∧ p.geo.d1*p.geo.m21^2+p.geo.d2=p.c.toInt ∧
    p.geo.d1*p.geo.m31^2+p.geo.d2*p.geo.m32^2+p.geo.d3=p.b.toInt ∧ _ at coeff
  have hpos : 0≤p.geo.d1*p.geo.m31^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hpos2 : 0≤p.geo.d2*p.geo.m32^2 := mul_nonneg h.geo_pos.1.le (sq_nonneg _)
  have hmu : |p.geo.m32|≤1 := by
    by_contra hn
    have hp := mul_pos (show 0 < |p.geo.m32|-1 by linarith) (show 0 < |p.geo.m32|+1 by positivity)
    have mpos : 0<p.geo.m32^2-1 := by nlinarith only [hp,sq_abs p.geo.m32]
    have big := mul_pos h.geo_pos.1 mpos
    have da : p.geo.d1≤(4/3)*p.geo.d2 := by linarith [db.1]
    nlinarith only [big,da,coeff.2.2.1,h.covering,hpos,h.geo_pos.1]
  refine ⟨by linarith,by linarith,by linarith,hB,by linarith,by linarith,?_,?_,hmu,h.energy,hN⟩
  · linarith [h.covering]
  · linarith [coeff.2.2.1]

theorem Cvp3Physical.ratios {p : ThirdContext} (h : Cvp3Physical p) :
    p.geo.d1+p.geo.d2≤4*p.geo.d3 ∧ p.geo.d1≤4*p.geo.d2 := by
  have hac : (p.a.toInt:ℚ)≤p.c.toInt := by exact_mod_cast h.ac
  have hcb : (p.c.toInt:ℚ)≤p.b.toInt := by exact_mod_cast h.cb
  exact greedy_gso_ratios rfl hac hcb h.d2_bounds.1 h.d2_bounds.2 h.covering

theorem Cvp3Physical.first_rel {p : ThirdContext} (h : Cvp3Physical p) :
    0<p.firstDen ∧ (p.firstNum:ℚ)=(p.firstDen:ℚ)*p.geo.t3 := by
  have ha : (p.a.toInt:ℚ)≠0 := by exact_mod_cast h.aPos.ne'
  have hd : (p.a.toInt:ℚ)*(p.c.toInt:ℚ)-(p.g.toInt:ℚ)^2≠0 := by
    have hh : (p.den:ℚ)≠0 := by exact_mod_cast h.den_pos.ne'
    simpa [ThirdContext.den] using hh
  have hh := HermiteSVP.Rank4Cycles.projected_cvp3_identity (p.a.toInt:ℚ) p.c.toInt p.b.toInt p.g.toInt p.f.toInt p.h.toInt p.x.toInt p.y.toInt p.z.toInt ha hd
  obtain ⟨hn,hd'⟩ := hh
  have e : (p.firstDen:ℚ)=p.geo.d3*(p.den:ℚ) := by
    unfold ThirdContext.firstDen tripleDen ThirdContext.den ThirdContext.geo gramTri
    push_cast
    simpa [pow_two] using hd'.symm
  have hp := mul_pos h.geo_pos.2 (show 0<(p.den:ℚ) by exact_mod_cast h.den_pos)
  rw [← e] at hp
  have hden : 0<p.firstDen := by exact_mod_cast hp
  have ht := gramTri_third (p.a.toInt:ℚ) p.c.toInt p.b.toInt p.g.toInt p.f.toInt p.h.toInt p.x.toInt p.y.toInt p.z.toInt ha hd h.geo_pos.2.ne'
  have eq : p.geo.t3=(p.firstNum:ℚ)/(p.firstDen:ℚ) := by
    unfold ThirdContext.firstNum ThirdContext.firstDen tripleNum tripleDen
    push_cast
    unfold ThirdContext.geo
    rw [ht]
    ring
  refine ⟨hden,?_⟩
  rw [eq]
  field_simp [hp.ne']

theorem Cvp3Physical.second_rel {p : ThirdContext} (h : Cvp3Physical p) (k : Word) :
    (p.num k:ℚ)=(p.den:ℚ)*(p.geo.t2-p.geo.m32*(k.toInt:ℚ)) := by
  have ha : (p.a.toInt:ℚ)≠0 := by exact_mod_cast h.aPos.ne'
  have hd : (p.a.toInt:ℚ)*(p.c.toInt:ℚ)-(p.g.toInt:ℚ)^2≠0 := by
    have hh : (p.den:ℚ)≠0 := by exact_mod_cast h.den_pos.ne'
    simpa [ThirdContext.den] using hh
  have eq := gramTri_second (p.a.toInt:ℚ) p.c.toInt p.b.toInt p.g.toInt p.f.toInt p.h.toInt p.x.toInt p.y.toInt p.z.toInt (k.toInt:ℚ) ha hd
  change p.geo.t2-p.geo.m32*(k.toInt:ℚ)=_ at eq
  rw [eq]
  unfold ThirdContext.num ThirdContext.adjX ThirdContext.adjY ThirdContext.den
  push_cast
  field_simp [hd]

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.Cvp3Physical.tri
#print axioms HermiteSVP.Rank4Research.Cvp3Physical.first_rel
#print axioms HermiteSVP.Rank4Research.Cvp3Physical.second_rel
