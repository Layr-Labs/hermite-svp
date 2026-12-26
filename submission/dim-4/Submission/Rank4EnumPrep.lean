import Submission.Rank4EnumCore
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (W64 Fits64 toInt_W64 W64_mul W64_add)
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem enum_prepare_correct {s : State} {b : Columns4} {n : Nat}
    (pc : s.pc=pcAt 323) (h : EnumCore s b) (hn : n≤9) (flag : em s 448=W64 (n:Int)) :
    ∃ t, GuardedRuns er s t 28 34 ∧ t.pc=pcAt 374 ∧ EnumCore t b ∧
      t.getReg .x8=workAddr eb 408 ∧ PrefixRegs3 t eb ∧
      workVec t eb 408=vsmul (n:Int) (b 3) ∧
      em t 440=W64 (norm4 (workVec t eb 408)) ∧ em t 448=W64 (n:Int) ∧
      (∀ q, EnumBest s q → EnumBest t q) := by
  obtain ⟨t,run,pc',x8,x18,x19,x20,x21,x22,x23,m408,m416,m424,m432,m440,rf,mf⟩ :=
    enum_prep_raw pc h.hb h.ho
  have h' := h.frame (rf .x15 (by decide)) (rf .x11 (by decide)) (mf.core (by intro o ho; simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or]; exact ⟨enum_core_high ho (by decide) (by decide),enum_core_high ho (by decide) (by decide),enum_core_high ho (by decide) (by decide),enum_core_high ho (by decide) (by decide),enum_core_high ho (by decide) (by decide)⟩))
  have g : PrefixRegs3 t eb := by
    have a := (h'.recs 0 (by decide)).1
    have c := (h'.recs 1 (by decide)).1
    have b := (h'.recs 2 (by decide)).1
    have a0 := (h.recs 0 (by decide)).1
    have c0 := (h.recs 1 (by decide)).1
    have b0 := (h.recs 2 (by decide)).1
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [x18,show s.getMem (workAddr eb 160)=_ from h.gram.a,a0,a]
    · rw [x19,show s.getMem (workAddr eb 168)=_ from h.gram.c,c0,c]
    · rw [x20,show s.getMem (workAddr eb 176)=_ from h.gram.b,b0,b]
    · rw [x21,show s.getMem (workAddr eb 184)=_ from h.gram.g,W64_shift1,a0,c0,a,c]
    · rw [x22,show s.getMem (workAddr eb 192)=_ from h.gram.f,W64_shift1,a0,b0,a,b]
    · rw [x23,show s.getMem (workAddr eb 200)=_ from h.gram.h,W64_shift1,c0,b0,c,b]
  obtain ⟨e3,n3,cap3⟩ := h.recs 3 (by decide)
  have c := enum_scaled_cap hn cap3
  obtain ⟨f0,f1,f2,f3⟩ := norm4_fit c
  have e0 : em t 408=W64 ((n:Int)*(b 3).1) := by
    change em t 408=em s 120*em s 448 at m408
    rw [m408,flag,← word_as_int (em s 120),W64_mul,mul_comm]
    change W64 ((n:Int)*(workVec s eb 120).1)=_
    rw [e3]
  have e1 : em t 416=W64 ((n:Int)*(b 3).2.1) := by
    change em t 416=em s 128*em s 448 at m416
    rw [m416,flag,← word_as_int (em s 128),W64_mul,mul_comm]
    change W64 ((n:Int)*(workVec s eb 120).2.1)=_
    rw [e3]
  have e2 : em t 424=W64 ((n:Int)*(b 3).2.2.1) := by
    change em t 424=em s 136*em s 448 at m424
    rw [m424,flag,← word_as_int (em s 136),W64_mul,mul_comm]
    change W64 ((n:Int)*(workVec s eb 120).2.2.1)=_
    rw [e3]
  have e4 : em t 432=W64 ((n:Int)*(b 3).2.2.2) := by
    change em t 432=em s 144*em s 448 at m432
    rw [m432,flag,← word_as_int (em s 144),W64_mul,mul_comm]
    change W64 ((n:Int)*(workVec s eb 120).2.2.2)=_
    rw [e3]
  have ve : workVec t eb 408=vsmul (n:Int) (b 3) := by
    change ((em t 408).toInt,(em t 416).toInt,(em t 424).toInt,(em t 432).toInt)=_
    simp only [vsmul] at f0 f1 f2 f3
    rw [e0,e1,e2,e4,toInt_W64 f0,toInt_W64 f1,toInt_W64 f2,toInt_W64 f3]
    rfl
  refine ⟨t,run,pc',h',x8,g,ve,?_,?_,?_⟩
  · rw [ve,enum_norm_scaled]
    change em t 440=em s 152*em s 448*em s 448 at m440
    rw [m440,flag,show em s 152=_ from n3,W64_mul,W64_mul]
    congr 1; ring
  · exact (mf _ (by decide)).trans flag
  · intro q hq; exact hq.frame (mf _ (by decide)) (mf.output (by intro l hl; interval_cases l <;> decide))

theorem enum_cvp {s : State} {b : Columns4} {n : Nat} {q : Vec4}
    (pc : s.pc=pcAt 323) (h : EnumCore s b) (red : ReducedPrefix3 (b 0) (b 1) (b 2))
    (hn : 2≤n) (hn9 : n≤9) (flag : em s 448=W64 (n:Int)) (best : EnumBest s q) :
    ∃ t, ∃ steps cycles : Nat, ∃ i j k : Int,
      steps≤1377 ∧ cycles≤1557 ∧ GuardedRuns er s t steps cycles ∧ t.pc=pcAt 351 ∧
      EnumCore t b ∧ t.getReg .x8=workAddr eb 408 ∧ em t 448=W64 (n:Int) ∧ EnumBest t q ∧
      workVec t eb 408=residual4 (vsmul (n:Int) (b 3)) (b 0) (b 1) (b 2) i j k ∧
      em t 440=W64 (norm4 (workVec t eb 408)) ∧
      norm4 (workVec t eb 408)≤81*68718428164 ∧
      (∀ a b' c : Int, norm4 (workVec t eb 408)≤norm4 (residual4 (vsmul (n:Int) (b 3)) (b 0) (b 1) (b 2) a b' c)) := by
  obtain ⟨u,run,pc',hc,x8,pr,v,norm,flag',keep⟩ := enum_prepare_correct pc h hn9 flag
  have u0 := (hc.recs 0 (by decide)).1
  have u1 := (hc.recs 1 (by decide)).1
  have u2 := (hc.recs 2 (by decide)).1
  have hcap : norm4 (workVec u eb 408)≤81*68718428164 := by
    rw [v]; exact enum_scaled_cap hn9 (hc.recs 3 (by decide)).2.2
  obtain ⟨t,st,cy,i,j,k,hs,hcy,r,pt,z0,z1,z2,vout,opt,bound,stored,cache,regs,rf,mf⟩ :=
    cvp3_vectors_correct_full pc' hc.hb x8 (initial_scratch_safe (by decide : 0<4) (by decide : 4≤4) (by decide : 4≤4))
      (Or.inr rfl) pr (by rw [u0,u1,u2]; exact red)
      (by rw [u2]; exact (hc.recs 2 (by decide)).2.2) hcap norm
  have flagNZ : em u 448≠0#64 := by
    rw [flag',enum_W64_nat]; interval_cases n <;> decide
  have pt' : t.pc=pcAt 351 := by
    rw [pt,if_neg (show workWord u eb 448≠0#64 from flagNZ)]
  have read (o : Nat) (ho : o<160) : em t o=em u o :=
    mf.read_small (by omega) (by decide) (by
      simp [routineWrites,searchWrites,firstWrites,q3Writes,applyWrites]; omega)
  have hc' : EnumCore t b := by
    refine ⟨?_,cache,(rf .x15 (by decide)).trans hc.hb,(rf .x11 (by decide)).trans hc.ho⟩
    intro l hl
    obtain ⟨a,c,d⟩ := hc.recs l hl
    exact ⟨(enum_vec_equal (fun a ha => read _ (by omega))).trans a,(read _ (by omega)).trans c,d⟩
  have bo : EnumBest t q := by
    apply (keep q best).frame
    · exact mf.read_small (by decide) (by decide) (by decide)
    · intro l hl
      apply mf
      intro o ho
      exact Ne.symm (output_scratch_ne (by decide : 0<4) (by decide : 4≤4) (by decide : 4≤4) hl
        (by exact of_decide_eq_true (List.all_eq_true.mp (show (routineWrites 408).all (fun o => decide (o<464))=true by decide) o ho)))
  rw [u0,u1,u2,v] at vout opt
  exact ⟨t,28+st,34+cy,i,j,k,by omega,by omega,run.thenDo r,pt',hc',(rf .x8 (by decide)).trans x8,
    (mf.read_small (by decide) (by decide) (by decide)).trans flag',bo,vout,stored,bound.trans hcap,opt⟩

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.enum_cvp
