import Submission.Rank4Cvp3Data
namespace HermiteSVP.Rank4Research
open HermiteSVP.Dim3
open RiscvZkvm.Rv64
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

theorem Cvp3Physical.adjust_bounds {p : ThirdContext} (h : Cvp3Physical p)
    {k : Word} (hk : |(k.toInt:ℚ)-p.geo.t3|≤2) :
    Fits64 (p.adjX k) ∧ Fits64 (p.adjY k) ∧ Fits64 (p.adjNorm k) := by
  have kb := h.tri.k_bound hk
  have hmul {v : Int} (hv : |v|≤68718428164) : |k.toInt*v|≤4000002*68718428164 := by
    rw [abs_mul]
    exact mul_le_mul kb hv (abs_nonneg _) (by decide)
  have hx := abs_sub p.x.toInt (k.toInt*p.f.toInt)
  have hy := abs_sub p.y.toInt (k.toInt*p.h.toInt)
  have xx := hmul h.fCap
  have yy := hmul h.hCap
  have xcap := h.xCap
  have ycap := h.yCap
  have xf : Fits64 (p.adjX k) := by
    unfold ThirdContext.adjX Fits64
    have := le_abs_self (p.x.toInt-k.toInt*p.f.toInt)
    have := neg_abs_le (p.x.toInt-k.toInt*p.f.toInt)
    omega
  have yf : Fits64 (p.adjY k) := by
    unfold ThirdContext.adjY Fits64
    have := le_abs_self (p.y.toInt-k.toInt*p.h.toInt)
    have := neg_abs_le (p.y.toInt-k.toInt*p.h.toInt)
    omega
  have bb : 0<p.b.toInt := h.aPos.trans_le (h.ac.trans h.cb)
  have w : p.b.toInt*k.toInt^2≤4*p.n.toInt+8*p.b.toInt := by exact_mod_cast h.tri.k_weight hk
  have cross : 2*|p.z.toInt*k.toInt|≤p.n.toInt+p.b.toInt*k.toInt^2 := by
    rw [abs_mul]
    apply le_of_mul_le_mul_left _ bb
    have eq := congrArg (fun v : Int => p.b.toInt^2*v) (sq_abs k.toInt)
    nlinarith only [sq_nonneg (p.b.toInt*|k.toInt|-|p.z.toInt|),eq,sq_abs p.z.toInt,h.zSq]
  have zlo := neg_abs_le (p.z.toInt*k.toInt)
  have zhi := le_abs_self (p.z.toInt*k.toInt)
  have hb : 0≤p.b.toInt*k.toInt^2 := mul_nonneg bb.le (sq_nonneg _)
  have nf : Fits64 (p.adjNorm k) := by
    unfold ThirdContext.adjNorm Fits64
    constructor <;> nlinarith only [cross,zlo,zhi,hb,w,h.nCap,h.nPos,h.bCap]
  exact ⟨xf,yf,nf⟩

theorem Cvp3Physical.param_num_bound {p : ThirdContext} (h : Cvp3Physical p)
    {k j : Word} (hk : |(k.toInt:ℚ)-p.geo.t3|≤2)
    (hj : |(j.toInt:ℚ)-(p.geo.t2-p.geo.m32*(k.toInt:ℚ))|≤2) :
    -(2:Int)^60≤paramNum (p.leaf k) j ∧ paramNum (p.leaf k) j<2^60 := by
  have kb := h.tri.k_bound hk
  have jb := h.tri.j_bound hk hj
  have gcap : |p.g.toInt|≤68718428164 := by have := h.gauss; have := h.ac; have := h.cb; have := h.bCap; have := abs_nonneg p.g.toInt; omega
  have kf : |k.toInt*p.f.toInt|≤4000002*68718428164 := by
    rw [abs_mul]; exact mul_le_mul kb h.fCap (abs_nonneg _) (by decide)
  have jg : |j.toInt*p.g.toInt|≤7000004*68718428164 := by
    rw [abs_mul]; exact mul_le_mul jb gcap (abs_nonneg _) (by decide)
  have ht := abs_sub p.x.toInt (k.toInt*p.f.toInt)
  have hu := abs_sub (p.x.toInt-k.toInt*p.f.toInt) (j.toInt*p.g.toInt)
  have hp := le_abs_self (p.x.toInt-k.toInt*p.f.toInt-j.toInt*p.g.toInt)
  have hn := neg_abs_le (p.x.toInt-k.toInt*p.f.toInt-j.toInt*p.g.toInt)
  have eq : paramNum (p.leaf k) j = p.x.toInt-k.toInt*p.f.toInt-j.toInt*p.g.toInt := by
    unfold paramNum ThirdContext.leaf
    dsimp only
    rw [toInt_W64 (h.adjust_bounds hk).1]
    rfl
  rw [eq]
  have hx := h.xCap
  omega

theorem paramCost_exact_raw {p : ThirdContext} {k j : Word}
    (hx : Fits64 (p.adjX k)) (hy : Fits64 (p.adjY k)) (hn : Fits64 (p.adjNorm k)) :
    paramCost (p.leaf k) j = p.cost (roundTZ (p.x.toInt-k.toInt*p.f.toInt-j.toInt*p.g.toInt) p.a.toInt) j.toInt k.toInt := by
  have eq : paramQ (p.leaf k) j = roundTZ (p.x.toInt-k.toInt*p.f.toInt-j.toInt*p.g.toInt) p.a.toInt := by
    unfold paramQ paramNum ThirdContext.leaf
    dsimp only
    rw [toInt_W64 hx]
    rfl
  rw [← eq]
  unfold paramCost
  generalize he : paramQ (p.leaf k) j = r
  unfold paramNum ThirdContext.leaf
  dsimp only
  rw [toInt_W64 hx,toInt_W64 hy,toInt_W64 hn]
  unfold ThirdContext.adjX ThirdContext.adjY ThirdContext.adjNorm ThirdContext.cost cvpCost3
  ring

theorem Cvp3Physical.cost_identity {p : ThirdContext} (h : Cvp3Physical p) (i j k : Int) :
    (p.cost i j k:ℚ)=(p.n.toInt:ℚ)-(p.geo.d1*p.geo.t1^2+p.geo.d2*p.geo.t2^2+p.geo.d3*p.geo.t3^2)+p.geo.loss i j k := by
  exact gramTri_cost _ _ _ _ _ _ _ _ _ _ _ _ _ (by exact_mod_cast h.aPos.ne') h.geo_pos.1.ne' h.geo_pos.2.ne'

theorem Cvp3Physical.first_error {p : ThirdContext} (h : Cvp3Physical p) (j k : Int) :
    let r := roundTZ (p.x.toInt-k*p.f.toInt-j*p.g.toInt) p.a.toInt
    |(r:ℚ)+p.geo.m21*(j:ℚ)+p.geo.m31*(k:ℚ)-p.geo.t1|≤1/2 := by
  dsimp only
  let r := roundTZ (p.x.toInt-k*p.f.toInt-j*p.g.toInt) p.a.toInt
  change |(r:ℚ)+p.geo.m21*(j:ℚ)+p.geo.m31*(k:ℚ)-p.geo.t1|≤1/2
  have rem := roundTZ_rem_bound (g := p.x.toInt-k*p.f.toInt-j*p.g.toInt) h.aPos
  change 2*|p.x.toInt-k*p.f.toInt-j*p.g.toInt-r*p.a.toInt|≤p.a.toInt at rem
  have rem' : (2:ℚ)*|(p.x.toInt:ℚ)-(k:ℚ)*(p.f.toInt:ℚ)-(j:ℚ)*(p.g.toInt:ℚ)-(r:ℚ)*(p.a.toInt:ℚ)|≤p.a.toInt := by exact_mod_cast rem
  have ha : 0<(p.a.toInt:ℚ) := by exact_mod_cast h.aPos
  have eq : (p.a.toInt:ℚ)*((r:ℚ)+p.geo.m21*(j:ℚ)+p.geo.m31*(k:ℚ)-p.geo.t1) =
      -((p.x.toInt:ℚ)-(k:ℚ)*(p.f.toInt:ℚ)-(j:ℚ)*(p.g.toInt:ℚ)-(r:ℚ)*(p.a.toInt:ℚ)) := by
    unfold ThirdContext.geo gramTri
    dsimp only
    field_simp [ha.ne']
    ring
  have hh := congrArg abs eq
  rw [abs_mul,abs_of_pos ha,abs_neg] at hh
  apply le_of_mul_le_mul_left _ ha
  linarith

theorem Cvp3Physical.leaf_bounds {p : ThirdContext} (h : Cvp3Physical p)
    {k j : Word} (hk : |(k.toInt:ℚ)-p.geo.t3|≤2)
    (hj : |(j.toInt:ℚ)-(p.geo.t2-p.geo.m32*(k.toInt:ℚ))|≤2) :
    LeafBounds (p.leaf k) j := by
  obtain ⟨hx,hy,hn⟩ := h.adjust_bounds hk
  let r := roundTZ (p.x.toInt-k.toInt*p.f.toInt-j.toInt*p.g.toInt) p.a.toInt
  have cost := h.cost_identity r j.toInt k.toInt
  have range := h.tri.leaf_cost hk hj (h.first_error j.toInt k.toInt)
  change 0≤(p.n.toInt:ℚ)-(p.geo.d1*p.geo.t1^2+p.geo.d2*p.geo.t2^2+p.geo.d3*p.geo.t3^2)+p.geo.loss r j.toInt k.toInt ∧ _ at range
  rw [← cost] at range
  have lo : 0≤p.cost r j.toInt k.toInt := by exact_mod_cast range.1
  have hi : p.cost r j.toInt k.toInt≤p.n.toInt+9*68718428164 := by exact_mod_cast range.2
  refine ⟨h.param_num_bound hk hj,?_,?_⟩
  · change 0<p.a.toInt ∧ p.a.toInt<2^60
    have := h.ac; have := h.cb; have := h.bCap
    exact ⟨h.aPos,by omega⟩
  · rw [paramCost_exact_raw hx hy hn]
    change Fits64 (p.cost r j.toInt k.toInt)
    have := h.nCap
    unfold Fits64
    omega

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.Cvp3Physical.adjust_bounds
#print axioms HermiteSVP.Rank4Research.Cvp3Physical.leaf_bounds
