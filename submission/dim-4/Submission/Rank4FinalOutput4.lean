import Submission.Rank4EnumComplete
import Submission.Rank4FinalHermiteMordell
import Submission.Rank4ReductionMachine
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem activeBasis4_eq (b : Columns4) :
    activeBasis (by decide : 4≤4) b=officialBasis (b 0) (b 1) (b 2) (b 3) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem officialVec_surjective (v : Vector 4) :
    officialVec (v 0,v 1,v 2,v 3)=v := by
  funext i
  fin_cases i <;> rfl

theorem official_comb4 (u v z w : Vec4) (a b c d : Int) :
    officialVec (comb4 u v z w a b c d)=(officialBasis u v z w).mulVec ![a,b,c,d] := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,officialBasis,officialVec,comb4,vadd,vsmul,Fin.sum_univ_succ] <;> ring

theorem comb4_coeff_nonzero {u v z w : Vec4} (hd : (officialBasis u v z w).det≠0)
    {a b c d : Int} (hn : a≠0 ∨ b≠0 ∨ c≠0 ∨ d≠0) :
    officialVec (comb4 u v z w a b c d)≠0 := by
  intro hz
  have E := official_comb4 u v z w a b c d
  rw [hz] at E
  have h : (![a,b,c,d] : Vector 4)=0 :=
    Matrix.mulVec_injective_of_det_ne_zero hd (by rw [←E,Matrix.mulVec_zero])
  have ha := congrFun h 0
  have hb := congrFun h 1
  have hc := congrFun h 2
  have hh := congrFun h 3
  change a=0 at ha
  change b=0 at hb
  change c=0 at hc
  change d=0 at hh
  omega

theorem enumSource_coeff {b : Columns4} {q : Vec4} (h : EnumSource b q) :
    ∃ a b' c d : Int, q=comb4 (b 0) (b 1) (b 2) (b 3) a b' c d ∧
      (a≠0 ∨ b'≠0 ∨ c≠0 ∨ d≠0) := by
  rcases h with e|⟨n,hn,hn9,i,j,k,e⟩
  · refine ⟨1,0,0,0,?_,Or.inl (by decide)⟩
    rw [e]; simp [comb4,vadd,vsmul]
  · refine ⟨-i,-j,-k,(n:Int),?_,Or.inr (Or.inr (Or.inr (by omega)))⟩
    rw [e,comb4_residual]
    simp only [enumResidual,neg_neg]

theorem norm4_pos_of_official_ne {q : Vec4} (h : officialVec q≠0) : 0<norm4 q := by
  have h0 := norm4_nonneg q
  by_contra hn
  have hz : norm4 q=0 := by omega
  rw [norm4_eq_zero_iff] at hz
  apply h
  subst q
  funext i
  fin_cases i <;> rfl

theorem minnorm4_of_comb {C : Basis 4} {b : Columns4} {q : Vec4}
    (hd : C.det≠0) (eq : BasisEquivalent C (activeBasis (by decide : 4≤4) b))
    (src : EnumSource b q)
    (min : ∀ a b' c d : Int, a≠0 ∨ b'≠0 ∨ c≠0 ∨ d≠0 →
       norm4 q≤norm4 (comb4 (b 0) (b 1) (b 2) (b 3) a b' c d)) :
    IsMinNorm C (officialVec q) := by
  rw [activeBasis4_eq] at eq
  have hd' : (officialBasis (b 0) (b 1) (b 2) (b 3)).det≠0 := by
    intro hz; have he := eq.1; rw [hz,abs_zero,abs_eq_zero] at he; exact hd he
  obtain ⟨a,b',c,d,he,hn⟩ := enumSource_coeff src
  refine ⟨?_,?_,?_⟩
  · rw [he]; exact comb4_coeff_nonzero hd' hn
  · apply (eq.2 _).mpr
    apply (official_lattice _ _ _ _ _).mpr
    exact ⟨a,b',c,d,he⟩
  · intro x hx hm
    let x' : Vec4 := (x 0,x 1,x 2,x 3)
    have xe : officialVec x'=x := officialVec_surjective x
    have mem : InLattice (officialBasis (b 0) (b 1) (b 2) (b 3)) (officialVec x') := by
      rw [xe]
      exact (eq.2 _).mp hm
    obtain ⟨a',b'',c',d',hcomb⟩ := (official_lattice _ _ _ _ _).mp mem
    have hn' : a'≠0 ∨ b''≠0 ∨ c'≠0 ∨ d'≠0 := by
      by_contra hh
      push_neg at hh
      rw [hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,comb4_zero] at hcomb
      apply hx
      rw [←xe,hcomb]
      funext i; fin_cases i <;> rfl
    rw [official_norm,←xe,official_norm,hcomb]
    exact min _ _ _ _ hn'

theorem rank4_strong_short {C : Basis 4} {b : Columns4}
    (hd : C.det≠0) (eq : BasisEquivalent C (activeBasis (by decide : 4≤4) b))
    (red : ReducedPrefix3 (b 0) (b 1) (b 2))
    (last : exactLast b) (sorted : norm4 (b 2)≤norm4 (b 3)) :
    HermiteShortVector sharpA sharpB C (officialVec (b 0)) := by
  apply hermite4_min_short hd
  apply minnorm4_of_comb hd eq (Or.inl rfl)
  exact strong_minimal red last sorted

theorem rank4_unit_short {C : Basis 4} {b : Columns4}
    (hd : C.det≠0) (eq : BasisEquivalent C (activeBasis (by decide : 4≤4) b))
    (unit : norm4 (b 0)=1) :
    HermiteShortVector sharpA sharpB C (officialVec (b 0)) := by
  have hd' : (officialBasis (b 0) (b 1) (b 2) (b 3)).det≠0 := by
    rw [activeBasis4_eq] at eq
    intro hz; have he := eq.1; rw [hz,abs_zero,abs_eq_zero] at he; exact hd he
  apply hermite4_min_short hd
  apply minnorm4_of_comb hd eq (Or.inl rfl)
  intro a b' c d hn
  rw [unit]
  have h := norm4_pos_of_official_ne (comb4_coeff_nonzero hd' hn)
  omega

theorem rank4_weak_short {C : Basis 4} {b : Columns4} {q : Vec4}
    (hd : C.det≠0) (eq : BasisEquivalent C (activeBasis (by decide : 4≤4) b))
    (red : ReducedPrefix3 (b 0) (b 1) (b 2))
    (last : exactLast b) (weak : 97*norm4 (b 2)≤128*norm4 (b 3))
    (src : EnumSource b q) (m0 : norm4 q≤norm4 (b 0)) (m3 : norm4 q≤norm4 (b 3))
    (opt : ∀ m : Nat, 2≤m → m≤9 → ∀ i j k : Int,
      norm4 q=1 ∨ norm4 q≤norm4 (enumResidual b m i j k)) :
    HermiteShortVector sharpA sharpB C (officialVec q) := by
  apply hermite4_min_short hd
  apply minnorm4_of_comb hd eq src
  by_cases unit : norm4 q=1
  · have hd' : (officialBasis (b 0) (b 1) (b 2) (b 3)).det≠0 := by
      rw [activeBasis4_eq] at eq
      intro hz; have he := eq.1; rw [hz,abs_zero,abs_eq_zero] at he; exact hd he
    intro a b' c d hn
    rw [unit]
    have h := norm4_pos_of_official_ne (comb4_coeff_nonzero hd' hn)
    omega
  · have allOpt (d : Int) (h2 : 2≤d) (h9 : d≤9) (i j k : Int) :
        norm4 q≤norm4 (residual4 (vsmul d (b 3)) (b 0) (b 1) (b 2) i j k) := by
      have hh := (opt d.toNat (by omega) (by omega) i j k).resolve_left unit
      simpa only [enumResidual,Int.toNat_of_nonneg (by omega : 0≤d)] using hh
    exact weak_minimal red last weak m0 m3 allOpt

/-- All rank-four final states, including early-unit, strong greedy output,
    and weak greedy enumeration, reach a certified Hermite output. -/
theorem rank4_final_output {C : Basis 4} (hd : C.det≠0) {b : Columns4} {s0 s : State}
    {sp cy : Nat} (pre : GuardedRuns er s0 s sp cy)
    (core : ReductionCore 4 4 (by decide : 4≤4) C s b)
    (term : ReductionTerminal 4 4 s b) :
    ∃ t, ∃ steps cycles : Nat, steps≤12743 ∧ cycles≤12743 ∧
      (∀ extra : Nat, execute image (sp+steps+extra) s0 (some er)=
        {exit:=.success,state:=t,cycles:=cy+cycles}) ∧
      HermiteShortVector sharpA sharpB C (riscvDimensionOutput 4 4 A B t) := by
  have outputSimple (pc : s.pc=pcAt 116) (short : HermiteShortVector sharpA sharpB C (officialVec (b 0))) :
      ∃ t, ∃ steps cycles : Nat, steps≤12743 ∧ cycles≤12743 ∧
        (∀ extra : Nat, execute image (sp+steps+extra) s0 (some er)=
          {exit:=.success,state:=t,cycles:=cy+cycles}) ∧
        HermiteShortVector sharpA sharpB C (riscvDimensionOutput 4 4 A B t) := by
    obtain ⟨t,run,pc',h5,h10,proj,_,_⟩ := output_ready (by decide : 0<4) (by decide : 4≤4) (by decide : 4≤4)
      pc core.r15 core.r11 core.r12
    refine ⟨t,30,30,by decide,by decide,?_,?_⟩
    · intro extra
      have ex := (pre.thenDo run).halt_success (fetch_at t 127 (by decide) pc' (.base .ECALL) rfl) h5 h10 extra
      convert ex using 2 <;> omega
    · rw [proj,show workVec s eb 0=b 0 from (core.records 0 (by decide)).1]
      have hproj : outputProjection (by decide : 4≤4) (b 0)=officialVec (b 0) := by
        funext i; fin_cases i <;> rfl
      rw [hproj]; exact short
  rcases term with ⟨pc,unit⟩|⟨pc,sorted,red,last⟩|⟨pc,_,red,last,_,weak,cache,h8,nonunit⟩
  · exact outputSimple pc (rank4_unit_short hd core.basis unit)
  · exact outputSimple pc (rank4_strong_short hd core.basis (prefixReduced3 (by
        exact ⟨red.1,fun h => red.2.1 (by decide),fun h => red.2.2 (by decide)⟩))
      (last rfl) (sorted 2 (by decide)))
  · obtain ⟨t,q,steps,cycles,hs,hc,run,out,src,m0,m3,opt⟩ := enum_complete pre pc
      ⟨core.records,cache,core.r15,core.r11⟩ h8 (prefixReduced3 red) nonunit
    refine ⟨t,steps,cycles,by omega,by omega,run,?_⟩
    rw [out]
    exact rank4_weak_short hd core.basis (prefixReduced3 red) last weak src m0 m3 opt

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.rank4_final_output
