import Submission.Rank4EnumPrep
import Submission.Rank4EnumControl
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (W64)
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def enumResidual (b : Columns4) (n : Nat) (i j k : Int) : Vec4 :=
  residual4 (vsmul (n:Int) (b 3)) (b 0) (b 1) (b 2) i j k

def EnumSource (b : Columns4) (q : Vec4) : Prop :=
  q=b 0 ∨ ∃ n : Nat, 1≤n ∧ n≤9 ∧ ∃ i j k : Int, q=enumResidual b n i j k

theorem enum_source_b4 (b : Columns4) : EnumSource b (b 3) := by
  refine Or.inr ⟨1,by decide,by decide,0,0,0,?_⟩
  simp only [enumResidual,residual4,vsmul,vadd,Int.natCast_one,neg_zero,zero_mul,one_mul,add_zero]

theorem enum_loop_aux (fuel n : Nat) (total : n+fuel=10) (hn : 2≤n) (hn9 : n≤9)
    {s : State} {b : Columns4} {q : Vec4}
    (pc : s.pc=pcAt 323) (h : EnumCore s b)
    (red : ReducedPrefix3 (b 0) (b 1) (b 2))
    (flag : em s 448=W64 (n:Int)) (best : EnumBest s q) (source : EnumSource b q) :
    ∃ t q', ∃ steps cycles : Nat,
      steps≤1577*fuel ∧ cycles≤1577*fuel ∧ GuardedRuns er s t steps cycles ∧ t.pc=pcAt 371 ∧
      EnumCore t b ∧ EnumBest t q' ∧ EnumSource b q' ∧ norm4 q'≤norm4 q ∧
      (∀ m : Nat, n≤m → m≤9 → ∀ i j k : Int,
        norm4 q'=1 ∨ norm4 q'≤norm4 (enumResidual b m i j k)) := by
  induction fuel generalizing n s q with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨v,st,cy,i,j,k,hs,hcy,r,pcv,hv,v8,fv,bv,ve,vn,vc,opt⟩ :=
      enum_cvp pc h red hn hn9 flag best
    obtain ⟨u,qq,c,hc,r',pcu,hu,fu,bu,src,mn,mc⟩ := enum_choose pcv hv v8 fv bv vn vc
    have src' : EnumSource b qq := by
      rcases src with e|e
      · rwa [e]
      · exact Or.inr ⟨n,by omega,hn9,i,j,k,e.trans ve⟩
    have minHere (a b' c' : Int) : norm4 qq≤norm4 (enumResidual b n a b' c') :=
      mc.trans (opt a b' c')
    obtain ⟨w,d,hd,r'',hw,bw,branch⟩ := enum_advance pcu hu fu bu hn hn9
    have allRun := r.thenDo r' |>.thenDo r''
    rcases branch with ⟨pcw,endcase⟩|⟨pcw,hn',flag'⟩
    · refine ⟨w,qq,st+c+d,cy+c+d,by omega,by omega,allRun,pcw,hw,bw,src',mn,?_⟩
      intro m hm hm9 a b' c'
      rcases endcase with e|e
      · exact Or.inl e
      · have em : m=n := by omega
        subst m
        exact Or.inr (minHere _ _ _)
    · obtain ⟨t,qq',st',cy',hs',hc',rt,pct,ht,bt,srct,mt,hrest⟩ :=
        ih (n+1) (by omega) (by omega) (by omega) pcw hw flag' bw src'
      refine ⟨t,qq',st+c+d+st',cy+c+d+cy',by omega,by omega,allRun.thenDo rt,pct,ht,bt,srct,mt.trans mn,?_⟩
      intro m hm hm9 a b' c'
      by_cases e : m=n
      · subst m; exact Or.inr (mt.trans (minHere _ _ _))
      · exact hrest m (by omega) hm9 a b' c'

theorem enum_loop {s : State} {b : Columns4} {q : Vec4}
    (pc : s.pc=pcAt 323) (h : EnumCore s b)
    (red : ReducedPrefix3 (b 0) (b 1) (b 2))
    (flag : em s 448=W64 2) (best : EnumBest s q) (source : EnumSource b q) :
    ∃ t q', ∃ steps cycles : Nat,
      steps≤12616 ∧ cycles≤12616 ∧ GuardedRuns er s t steps cycles ∧ t.pc=pcAt 371 ∧
      EnumCore t b ∧ EnumBest t q' ∧ EnumSource b q' ∧ norm4 q'≤norm4 q ∧
      (∀ m : Nat, 2≤m → m≤9 → ∀ i j k : Int,
        norm4 q'=1 ∨ norm4 q'≤norm4 (enumResidual b m i j k)) :=
  enum_loop_aux 8 2 (by decide) (by decide) (by decide) pc h red flag best source

/-- Complete successful weak-finalization trace, including all eight
    possible CVP3 calls, output stores, and the final ECALL. -/
theorem enum_complete {s0 s : State} {b : Columns4} {sp cy : Nat}
    (pre : GuardedRuns er s0 s sp cy) (pc : s.pc=pcAt 303)
    (h : EnumCore s b) (h8 : s.getReg .x8=workAddr eb 120)
    (red : ReducedPrefix3 (b 0) (b 1) (b 2))
    (nonunit : norm4 (b 0)≠1) :
    ∃ t q, ∃ steps cycles : Nat, steps≤12638 ∧ cycles≤12638 ∧
      (∀ extra : Nat, execute image (sp+steps+extra) s0 (some er)=
        {exit:=.success,state:=t,cycles:=cy+cycles}) ∧
      riscvDimensionOutput 4 4 A B t=officialVec q ∧
      EnumSource b q ∧ norm4 q≤norm4 (b 0) ∧ norm4 q≤norm4 (b 3) ∧
      (∀ m : Nat, 2≤m → m≤9 → ∀ i j k : Int,
        norm4 q=1 ∨ norm4 q≤norm4 (enumResidual b m i j k)) := by
  obtain ⟨u,q,c,hc,run,pcu,hu,flag,be,src,m0,m3⟩ := enum_begin_nonunit pc h h8 nonunit
  have src' : EnumSource b q := by
    rcases src with e|e
    · exact Or.inl e
    · rw [e]; exact enum_source_b4 b
  obtain ⟨v,q',st,cv,hs,hcv,r,pcv,hv,bv,srcv,mv,opt⟩ := enum_loop pcu hu red flag be src'
  obtain ⟨t,final,pct,x5,x10,rf,mf⟩ := enum_halt_raw pcv hv.hb hv.ho
  have bfinal := bv.frame (mf _ (by decide)) (mf.output (by simp))
  have prefRun := pre.thenDo run |>.thenDo r |>.thenDo final
  refine ⟨t,q',c+st+3,c+cv+3,by omega,by omega,?_,?_,srcv,mv.trans m0,mv.trans m3,opt⟩
  · intro extra
    have exe := prefRun.halt_success (fetch_at t 373 (by decide) pct (.base .ECALL) rfl) x5 x10 extra
    convert exe using 2 <;> omega
  · rw [enum_decode,bfinal.output]

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.enum_loop
#print axioms HermiteSVP.Rank4Research.enum_complete
