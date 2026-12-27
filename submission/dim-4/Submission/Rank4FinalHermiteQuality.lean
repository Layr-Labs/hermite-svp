import Submission.Rank4FinalHermiteLow
import Submission.Rank4ReductionMachine
namespace HermiteSVP.Rank4Research
open scoped Matrix
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def padCoef {k : Nat} (a : Vector k) (j : Nat) : Int := if h : j<k then a ⟨j,h⟩ else 0

def combActive {k : Nat} (v : Columns4) (a : Vector k) : Vec4 :=
  comb4 (v 0) (v 1) (v 2) (v 3) (padCoef a 0) (padCoef a 1) (padCoef a 2) (padCoef a 3)

theorem combActive_zero {k : Nat} (v : Columns4) : combActive v (0:Vector k)=(0,0,0,0) := by
  have H (j : Nat) : padCoef (0:Vector k) j=0 := by unfold padCoef; split_ifs <;> rfl
  unfold combActive
  rw [H,H,H,H,comb4_zero]

theorem combActive_project {k : Nat} (hk : 0<k) (hk4 : k≤4) (v : Columns4) (a : Vector k) :
    projectVec hk4 (combActive v a)=(activeBasis hk4 v).mulVec a := by
  unfold combActive comb4
  simp only [project_vadd,project_vsmul]
  funext i
  interval_cases k <;>
    simp [padCoef,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,activeBasis,smul_eq_mul] <;> ring

theorem combActive_pad {k : Nat} (hk : 0<k) (hk4 : k≤4) {v : Columns4} (pad : PaddedColumns k v) (a : Vector k) :
    ∀ i : Fin 4, k ≤ i.val → officialVec (combActive v a) i=0 := by
  intro i hi
  unfold combActive comb4
  rw [official_vadd,official_vadd,official_vadd,official_vsmul,official_vsmul,official_vsmul,official_vsmul]
  have e (j : Nat) : padCoef a j*officialVec (v j) i=0 := by
    by_cases hj : j<k
    · rw [pad j hj i hi,mul_zero]
    · simp [padCoef,hj]
  change padCoef a 0*officialVec (v 0) i+(padCoef a 1*officialVec (v 1) i+
    (padCoef a 2*officialVec (v 2) i+padCoef a 3*officialVec (v 3) i))=0
  rw [e,e,e,e]; ring

theorem active_column_member {k : Nat} (hk : 0<k) (hk4 : k≤4) {B0 : Basis k} {v : Columns4}
    (eq : BasisEquivalent B0 (activeBasis hk4 v)) : InLattice B0 (projectVec hk4 (v 0)) := by
  exact (eq.2 _).mpr (col_in_lattice (activeBasis hk4 v) ⟨0,hk⟩)

theorem active_column_nonzero {k : Nat} (hk : 0<k) (hk4 : k≤4) {v : Columns4}
    (pad : PaddedColumns k v) (hpos : 0<norm4 (v 0)) : projectVec hk4 (v 0)≠0 := by
  intro h
  have hnorm := project_norm hk hk4 (v 0) (pad 0 hk)
  rw [h] at hnorm
  rw [show squaredNorm (0:Vector k)=0 by simp [squaredNorm]] at hnorm
  omega

theorem projected_column_min {k : Nat} (hk : 0<k) (hk4 : k≤4) {B0 : Basis k} {v : Columns4}
    (eq : BasisEquivalent B0 (activeBasis hk4 v)) (pad : PaddedColumns k v)
    (pos : 0<norm4 (v 0))
    (hmin : ∀ a : Vector k, a≠0 → norm4 (v 0)≤norm4 (combActive v a)) :
    IsMinNorm B0 (projectVec hk4 (v 0)) := by
  refine ⟨active_column_nonzero hk hk4 pad pos,active_column_member hk hk4 eq,?_⟩
  intro x hxn hxl
  obtain ⟨a,ha⟩:=inLattice_mulVec.mp ((eq.2 x).mp hxl)
  have han : a≠0 := by intro h; exact hxn (by rw [ha,h,Matrix.mulVec_zero])
  have he : x=projectVec hk4 (combActive v a) := ha.trans (combActive_project hk hk4 v a).symm
  rw [he,project_norm hk hk4 _ (pad 0 hk),project_norm hk hk4 _ (combActive_pad hk hk4 pad a)]
  exact hmin a han

theorem coef1_nonzero {a : Vector 1} (h : a≠0) : a 0≠0 := by
  intro h0; apply h; funext i; fin_cases i; exact h0

theorem coef2_nonzero {a : Vector 2} (h : a≠0) : a 0≠0 ∨ a 1≠0 := by
  by_contra! hh
  apply h
  funext i; fin_cases i
  · exact hh.1
  · exact hh.2

theorem coef3_nonzero {a : Vector 3} (h : a≠0) : a 0≠0 ∨ a 1≠0 ∨ a 2≠0 := by
  by_contra! hh
  apply h
  funext i; fin_cases i
  · exact hh.1
  · exact hh.2.1
  · exact hh.2.2

theorem coef4_nonzero {a : Vector 4} (h : a≠0) : a 0≠0 ∨ a 1≠0 ∨ a 2≠0 ∨ a 3≠0 := by
  by_contra! hh
  apply h
  funext i; fin_cases i
  · exact hh.1
  · exact hh.2.1
  · exact hh.2.2.1
  · exact hh.2.2.2

theorem sorted_prefix_min {k : Nat} (hk : 0<k) (hk4 : k≤4) {v : Columns4}
    (sorted : SortedColumns k v) (red : prefixReduced v k) (last : k=4 → exactLast v) :
    ∀ a : Vector k, a≠0 → norm4 (v 0)≤norm4 (combActive v a) := by
  intro a ha
  have pos := red.1
  interval_cases k
  · have hh := coef1_nonzero ha
    have H := abs_nonzero_int hh
    have hh2 : 1≤(a 0)^2 := by rw [←sq_abs]; nlinarith [mul_nonneg (show 0≤|a 0|-1 by omega) (show 0≤|a 0|+1 by omega)]
    have he : combActive v a=vsmul (a 0) (v 0) := by simp [combActive,padCoef,comb4]
    rw [he,norm4_vsmul]
    exact le_mul_of_one_le_left pos.le hh2
  · have rg := red.2.1 (by decide)
    simpa [combActive,padCoef] using pair_minimal (z:=v 2) (w:=v 3) pos rg.1 rg.2 (a 0) (a 1) (coef2_nonzero ha)
  · have rr := prefixReduced3 red
    simpa [combActive,padCoef] using prefix_minimal (w:=v 3) rr (a 0) (a 1) (a 2) (coef3_nonzero ha)
  · have rr := prefixReduced3 (v:=v) (by exact ⟨red.1,fun _=>red.2.1 (by decide),fun _=>red.2.2 (by decide)⟩)
    simpa [combActive,padCoef] using strong_minimal rr (last rfl) (sorted 2 (by decide)) (a 0) (a 1) (a 2) (a 3) (coef4_nonzero ha)

/-- Every returned unit vector is shortest, regardless of the current
prefix reduction state. -/
theorem unit_direct_min {k : Nat} (hk : 0<k) (hk4 : k≤4) {B0 : Basis k} {v : Columns4}
    (eq : BasisEquivalent B0 (activeBasis hk4 v)) (pad : PaddedColumns k v)
    (hunit : norm4 (v 0)=1) : IsMinNorm B0 (projectVec hk4 (v 0)) := by
  have hpos : 0<norm4 (v 0) := by omega
  refine ⟨active_column_nonzero hk hk4 pad hpos,active_column_member hk hk4 eq,?_⟩
  intro y hy _
  rw [project_norm hk hk4 _ (pad 0 hk),hunit]
  have h := squaredNorm_pos hy
  omega

theorem min_short_all {k : Nat} (hk : 0<k) (hk4 : k≤4) {B0 : Basis k} {v : Vector k}
    (hd : B0.det≠0) (hmin : IsMinNorm B0 v) : HermiteShortVector sharpA sharpB B0 v := by
  interval_cases k
  · refine ⟨hmin.1,hmin.2.1,?_⟩
    apply hermiteLengthBound4_k1
    have h := hmin.2.2 _ (col_ne_zero hd 0) (col_in_lattice B0 0)
    simpa [matCol,squaredNorm,rank4_det_fin1] using h
  · exact hermite2_min_short hd hmin
  · exact hermite3_min_short hd hmin
  · exact hermite4_min_short hd hmin

/-- Both possible direct exits (unit or sorted) satisfy the scored
quality guarantee for every actual dimension through four. -/
theorem terminal_direct_quality {p k : Nat} (hk : 0<k) (hk4 : k≤4) {B0 : Basis k}
    (hd : B0.det≠0) {s : State} {v : Columns4}
    (core : ReductionCore p k hk4 B0 s v) (term : ReductionTerminal p k s v)
    (pc : s.pc=pcAt 116) : HermiteShortVector sharpA sharpB B0 (outputProjection hk4 (v 0)) := by
  change HermiteShortVector sharpA sharpB B0 (projectVec hk4 (v 0))
  apply min_short_all hk hk4 hd
  rcases term with ⟨_,hu⟩ | ⟨_,sorted,red,last⟩ | ⟨hw,_⟩
  · exact unit_direct_min hk hk4 core.basis core.pad hu
  · exact projected_column_min hk hk4 core.basis core.pad red.1 (sorted_prefix_min hk hk4 sorted red last)
  · rw [pc] at hw
    contradiction

/-- Machine direct finalizer. Exact cost: 6+6k at PC116, including HALT.
May be used after any guarded trace from the official initial state. -/
theorem terminal_direct_halt {p k : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4) {hk4 : k≤4}
    {B0 : Basis k} (hd : B0.det≠0) {s0 s : State} {v : Columns4} {steps cycles : Nat}
    (run : GuardedRuns (initRegions p k) s0 s steps cycles)
    (core : ReductionCore p k hk4 B0 s v) (term : ReductionTerminal p k s v)
    (pc : s.pc=pcAt 116) (extra : Nat) :
    ∃ t, execute image (steps+(6+6*k)+extra) s0 (some (initRegions p k))=
        {exit:=.success,state:=t,cycles:=cycles+(6+6*k)} ∧
      HermiteShortVector sharpA sharpB B0 (riscvDimensionOutput p k A B t) := by
  obtain ⟨t,ex,out⟩ := output_halt hk hkp hp run pc core.r15 core.r11 core.r12 extra
  refine ⟨t,ex,?_⟩
  rw [out,show workVec s (initBase p k) 0=v 0 from (core.records 0 hk).1]
  exact terminal_direct_quality hk hk4 hd core term pc

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.terminal_direct_quality
#print axioms HermiteSVP.Rank4Research.terminal_direct_halt
