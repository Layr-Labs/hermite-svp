import Submission.Rank4FinalHermiteVolume
namespace HermiteSVP.Rank4Research
open scoped Matrix
open HermiteSVP.Rank4Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

/-- An integral-dual vector controls the determinant of an orthogonal
rank-three primal sublattice, hence the cubic shortest squared length. -/
theorem mordell_one {C : Basis 4} {v x : Vector 4}
    (hc : C.det≠0) (hv : IsMinNorm C v)
    (hx : x≠0) (hxl : InLattice (integralDual C) x) :
    squaredNorm v^3≤2*squaredNorm x := by
  obtain ⟨U,hU,min⟩:=exists_objective_min (NormalBasis C x)
    (colObjective (fun y=>(squaredNorm y).toNat)) (exists_normal_basis C x)
  have gram := normal_min_gram hc hU min
  have vol := gram3det_volume hU.2
  have normal := normal_dot_det hU.2
  let m := squaredNorm v
  let n := squaredNorm x
  let g := gram3det U
  let d := C.det^2
  let q := x ⬝ᵥ matCol U 3
  have hp : 0<m := squaredNorm_pos hv.1
  have hn : 0<n := squaredNorm_pos hx
  have hd : 0<d := by dsimp [d]; positivity
  have hUdet := hU.1.det_nonzero hc
  have h0 : m≤squaredNorm (matCol U 0) := hv.2.2 _ (col_ne_zero hUdet _) (hU.1.2 _)
  have h1 : m≤squaredNorm (matCol U 1) := hv.2.2 _ (col_ne_zero hUdet _) (hU.1.2 _)
  have h2 : m≤squaredNorm (matCol U 2) := hv.2.2 _ (col_ne_zero hUdet _) (hU.1.2 _)
  have hh01 := mul_le_mul h0 h1 hp.le (hp.le.trans h0)
  have hh2 := mul_le_mul hh01 h2 hp.le (mul_nonneg (hp.le.trans h0) (hp.le.trans h1))
  have hg : m^3≤2*g := by linarith only [hh2,gram]
  have hg0 : 0≤g := by nlinarith only [hg,pow_pos hp 3]
  have hqn : q≠0 := by
    intro he
    change (U.updateCol 3 x).det*q=U.det*n at normal
    rw [he,mul_zero] at normal
    exact (mul_ne_zero hUdet hn.ne') normal.symm
  have hqdvd : C.det∣q:=dual_dot_dvd hxl (hU.1.2 _)
  obtain ⟨k,hk⟩:=hqdvd
  have hk0 : k≠0 := by intro he; simp [he] at hk; exact hqn hk
  have hk2 : 1≤k^2 := by
    have H := abs_nonzero_int hk0
    rw [←sq_abs]
    nlinarith [mul_nonneg (show 0≤|k|-1 by omega) (show 0≤|k|+1 by omega)]
  have hq2 : d≤q^2 := by
    rw [hk,mul_pow]
    change d≤d*k^2
    exact le_mul_of_one_le_right hd.le hk2
  have E := congrArg (fun y : Int=>y^2) normal
  simp only [mul_pow] at E
  rw [vol,hU.1.1] at E
  change (g*n)*q^2=d*n^2 at E
  have E' : (g*q^2)*n=(d*n)*n := by linarith only [E]
  have E'' : g*q^2=d*n := mul_right_cancel₀ hn.ne' E'
  have H := mul_le_mul_of_nonneg_left hq2 hg0
  rw [E''] at H
  have hgn : g≤n := le_of_mul_le_mul_right (by simpa [mul_comm] using H) hd
  change m^3≤2*n
  linarith only [hg,hgn]

theorem squaredNorm_smul_int {k : Nat} (q : Int) (x : Vector k) :
    squaredNorm (q • x)=q^2*squaredNorm x := by
  simp [squaredNorm,mul_pow,Finset.mul_sum]

theorem dual_dual_min {C : Basis 4} {v : Vector 4}
    (hc : C.det≠0) (hv : IsMinNorm C v) :
    IsMinNorm (integralDual (integralDual C)) (C.det^2 • v) := by
  rw [integralDual_dual]
  have hd : C.det^2≠0:=pow_ne_zero _ hc
  refine ⟨?_,?_,?_⟩
  · intro hn
    apply hv.1
    funext j
    have h := congrFun hn j
    change C.det^2*v j=0 at h
    exact (mul_eq_zero.mp h).resolve_left hd
  · obtain ⟨a,ha⟩:=inLattice_mulVec.mp hv.2.1
    apply inLattice_mulVec.mpr
    exact ⟨a,by rw [ha,Matrix.smul_mulVec]⟩
  · intro y hy hyl
    obtain ⟨a,ha⟩:=inLattice_mulVec.mp hyl
    rw [Matrix.smul_mulVec] at ha
    have hna : C.mulVec a≠0 := by
      intro h; apply hy; rw [ha,h,smul_zero]
    have hm := hv.2.2 _ hna (inLattice_mulVec.mpr ⟨a,rfl⟩)
    rw [ha,squaredNorm_smul_int,squaredNorm_smul_int]
    exact mul_le_mul_of_nonneg_left hm (sq_nonneg _)

/-- Mordell in dimension four with an integral scaled dual:
    m³≤2n and n³≤2(det C)⁴ m imply m⁴≤4(det C)². -/
theorem hermite4_exact {C : Basis 4} {v : Vector 4} (hc : C.det≠0)
    (hv : IsMinNorm C v) : squaredNorm v^4≤4*C.det^2 := by
  have hd : (integralDual C).det≠0 := by rw [integralDual_det]; exact pow_ne_zero _ hc
  obtain ⟨x,hx⟩ := exists_min_norm (by decide : 0<4) (integralDual C) hd
  have p := mordell_one hc hv hx.1 hx.2.1
  have hy := dual_dual_min hc hv
  have q := mordell_one hd hx hy.1 hy.2.1
  rw [squaredNorm_smul_int] at q
  let m:=squaredNorm v
  let n:=squaredNorm x
  let d:=C.det^2
  have hm : 0<m:=squaredNorm_pos hv.1
  have hn : 0<n:=squaredNorm_pos hx.1
  have hd' : 0<d:=by dsimp [d]; positivity
  change m^3≤2*n at p
  change n^3≤2*(d^2*m) at q
  have p3 := pow_le_pow_left₀ (by positivity : 0≤m^3) p 3
  have ps : m^9≤8*n^3 := by linarith only [p3]
  have hs : m^9≤16*d^2*m := by linarith only [ps,q]
  have hs' : m^8*m≤(16*d^2)*m := by linarith only [hs]
  have hh := le_of_mul_le_mul_right hs' hm
  have hh' : (m^4)^2≤(4*d)^2 := by linarith only [hh]
  change m^4≤4*d
  exact le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity) hh'

theorem hermite4_min_short {C : Basis 4} {v : Vector 4} (hc : C.det≠0)
    (hv : IsMinNorm C v) : HermiteShortVector sharpA sharpB C v := by
  refine ⟨hv.1,hv.2.1,?_⟩
  apply hermiteLengthBound4_of_int (by decide) (squaredNorm_nonneg v)
  have hc' : (4:Int)*(sharpB:Int)^8≤(sharpA:Int)^8 := by decide
  have H:=hermite4_exact hc hv
  have H1 := mul_le_mul_of_nonneg_right H (by positivity : 0≤(sharpB:Int)^8)
  have H2 := mul_le_mul_of_nonneg_right hc' (sq_nonneg C.det)
  norm_num only
  linarith only [H1,H2]

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.mordell_one
#print axioms HermiteSVP.Rank4Research.hermite4_exact
#print axioms HermiteSVP.Rank4Research.hermite4_min_short
