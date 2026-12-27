import Submission.Rank4Output
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (W64 Fits64 toInt_W64)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

/-- The least binary64 number above the exact length multiplier 2^(1/4).
    The older A/B in Rank4Image is retained as a machine-layout parameter.
    Both positive fractions have the same ceiling (2), and therefore the
    same input state, output encoding, and memory regions. -/
def sharpA : Nat := 2677856359996299
def sharpB : Nat := 2251799813685248

theorem sharp_upper : 2*sharpB^4 ≤ sharpA^4 := by decide
theorem sharp_predecessor_below : (2*sharpA-1)^4 < 2*(2*sharpB)^4 := by decide
theorem sharp_outputLimbs (p : Nat) :
    outputLimbs p sharpA sharpB = outputLimbs p A B := by rfl

/-- Integer-power bridge, with the dimension-four candidate's exact sharpA/sharpB.
    Applies uniformly at all positive dimensions. -/
theorem hermiteLengthBound4_of_int {k : Nat} (hk : 0<k)
    {basis : Basis k} {v : Vector k}
    (hsq_nonneg : 0≤squaredNorm v)
    (hpow : (squaredNorm v : Int)^k * (sharpB : Int)^(2*k)≤
      (sharpA : Int)^(2*k) * basis.det^2) :
    HermiteLengthBound sharpA sharpB basis v := by
  unfold HermiteLengthBound
  have hsnR : (0 : ℝ)≤(squaredNorm v : ℝ) := by exact_mod_cast hsq_nonneg
  have hdet_nonneg : (0 : ℝ)≤(|basis.det| : ℝ) := by positivity
  have hbpos : (0 : ℝ)<(sharpB : ℝ) := by unfold sharpB; positivity
  have hapos : (0 : ℝ)≤(sharpA : ℝ) := by unfold sharpA; positivity
  have hrhs_nonneg : (0 : ℝ)≤(sharpA : ℝ)/(sharpB : ℝ)*(|basis.det| : ℝ)^((k : ℝ)⁻¹) :=
    mul_nonneg (div_nonneg hapos hbpos.le) (Real.rpow_nonneg hdet_nonneg _)
  have hpowR : ((squaredNorm v : ℝ))^k * (sharpB : ℝ)^(2*k)≤
      (sharpA : ℝ)^(2*k) * (|basis.det| : ℝ)^2 := by
    have hdet2 : (|basis.det| : ℝ)^2=((basis.det^2 : Int) : ℝ) := by
      have : (|basis.det| : Int)^2=basis.det^2 := sq_abs basis.det
      exact_mod_cast this
    rw [hdet2]
    exact_mod_cast hpow
  have hlhs_pow : (Real.sqrt (squaredNorm v : ℝ))^(2*k)=(squaredNorm v : ℝ)^k := by
    rw [pow_mul,Real.sq_sqrt hsnR]
  have hdet_rpow : ((|basis.det| : ℝ)^((k : ℝ)⁻¹))^(2*k)=(|basis.det| : ℝ)^2 := by
    rw [mul_comm 2 k,pow_mul,Real.rpow_inv_natCast_pow hdet_nonneg (by omega : k≠0)]
  have hrhs_pow : ((sharpA : ℝ)/(sharpB : ℝ)*(|basis.det| : ℝ)^((k : ℝ)⁻¹))^(2*k)=
      ((sharpA : ℝ)^(2*k)/(sharpB : ℝ)^(2*k))*(|basis.det| : ℝ)^2 := by
    rw [mul_pow,div_pow,hdet_rpow]
  have h2k_le : (Real.sqrt (squaredNorm v : ℝ))^(2*k)≤
      ((sharpA : ℝ)/(sharpB : ℝ)*(|basis.det| : ℝ)^((k : ℝ)⁻¹))^(2*k) := by
    rw [hlhs_pow,hrhs_pow]
    have hden_pow_pos : (0 : ℝ)<(sharpB : ℝ)^(2*k) := pow_pos hbpos (2*k)
    rw [div_mul_eq_mul_div,le_div_iff₀ hden_pow_pos]
    exact hpowR
  exact le_of_pow_le_pow_left₀ (by omega : 2*k≠0) hrhs_nonneg h2k_le

theorem hermiteLengthBound4_k1 {basis : Basis 1} {v : Vector 1}
    (hnorm : squaredNorm v≤basis.det^2) :
    HermiteLengthBound sharpA sharpB basis v := by
  have hsn : 0≤squaredNorm v := by
    unfold squaredNorm
    exact Finset.sum_nonneg fun i _ => sq_nonneg (v i)
  apply hermiteLengthBound4_of_int (by decide) hsn
  have hgb : (sharpB : Int)^2≤(sharpA : Int)^2 := by decide
  norm_num only [pow_one]
  nlinarith [sq_nonneg basis.det]

theorem rank4_det_fin1 (basis : Basis 1) : basis.det=basis 0 0 := by simp

theorem rank4_column_k1_short {basis : Basis 1} (h : basis.det≠0) :
    HermiteShortVector sharpA sharpB basis (fun _ => basis 0 0) := by
  have hne0 : basis 0 0≠0 := by simpa [rank4_det_fin1] using h
  refine ⟨?_,?_,?_⟩
  · intro h0; exact hne0 (congrFun h0 0)
  · refine ⟨fun _ => 1,fun i => ?_⟩
    fin_cases i
    simp
  · apply hermiteLengthBound4_k1
    simp [squaredNorm,rank4_det_fin1]

/-- End-to-end certification of actual input dimension one, for every
    precision dimension 1 through 4.  The 41-cycle bound includes ECALL. -/
theorem rank4_run_k1 {p : Nat} (hp1 : 1≤p) (hp4 : p≤4) (basis : Basis 1)
    (hB : RiscvDimensionInput p basis) :
    let result := execute image W (initState (p:=p) basis) (some (initRegions p 1))
    result.exit=.success ∧
      HermiteShortVector sharpA sharpB basis (riscvDimensionOutput p 1 A B result.state) ∧
      result.cycles≤41 := by
  dsimp only
  obtain ⟨s,c,hc,run,pc,h9,h12,h15,h11,⟨v,records,perm,_,_⟩,_,_⟩ :=
    initial_sorted (k:=1) (p:=p) (by decide) hp1 hp4 basis hB
  have hc2 : c≤2 := by simpa [sortBudget] using hc
  obtain ⟨e,he⟩ := perm
  have e0 : e 0=0 := Subsingleton.elim _ _
  have hv : v 0=padColumn basis 0 := by
    simpa [e0] using he 0
  have hs : workVec s (initBase p 1) 0=padColumn basis 0 := by
    have h := (records 0 (by decide)).1
    simpa [hv] using h
  obtain ⟨u,run',pc',_,_,rf,mem⟩ :=
    sorted_dispatch (k:=1) (p:=p) (by decide) hp1 hp4 pc h15 h9
  have hpc' : u.pc=pcAt 116 := by simpa using pc'
  have hu : workVec u (initBase p 1) 0=padColumn basis 0 := by
    unfold workVec workWord at hs ⊢
    simpa only [mem] using hs
  have hu11 : u.getReg .x11=outputBase p 1 := (rf .x11 (by decide)).trans h11
  have hu12 : u.getReg .x12=BitVec.ofNat 64 1 := (rf .x12 (by decide)).trans h12
  have hu15 : u.getReg .x15=initBase p 1 := (rf .x15 (by decide)).trans h15
  have runAll : GuardedRuns (initRegions p 1) (initState (p:=p) basis) u (25+c) (27+c) := by
    convert run.thenDo run' using 1 <;> omega
  have fuelEq : 25+c+(6+6*1)+(W-(25+c+(6+6*1)))=W := by
    unfold W; omega
  obtain ⟨t,halt,hout⟩ := output_halt (p:=p) (k:=1) (by decide) hp1 hp4
    runAll hpc' hu15 hu11 hu12 (W-(25+c+(6+6*1)))
  rw [fuelEq] at halt
  rw [halt]
  have hval : riscvDimensionOutput p 1 A B t=fun _ => basis 0 0 := by
    rw [hout,hu]
    funext i
    fin_cases i
    simp [outputProjection,officialVec,padColumn,padEntry]
  refine ⟨rfl,?_,by dsimp; omega⟩
  rw [hval]
  exact rank4_column_k1_short hB.1

theorem rank4_run_k1_W {p : Nat} (hp1 : 1≤p) (hp4 : p≤4) (basis : Basis 1)
    (hB : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S A B) (some (dimensionRegions p 1 image S A B))
    result.exit=.success ∧
      HermiteShortVector sharpA sharpB basis (riscvDimensionOutput p 1 A B result.state) ∧
      result.cycles≤W := by
  obtain ⟨hhalt,hshort,hcyc⟩ := rank4_run_k1 hp1 hp4 basis hB
  exact ⟨hhalt,hshort,hcyc.trans (by decide)⟩

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.hermiteLengthBound4_of_int
#print axioms HermiteSVP.Rank4Research.rank4_run_k1
#print axioms HermiteSVP.Rank4Research.rank4_run_k1_W
