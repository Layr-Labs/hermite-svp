import Submission.Rank4EnumCore
import Submission.Rank4EnumEntryRaw
import Submission.Rank4EnumReturnRaw
import Submission.Rank4EnumAdvanceRaw
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (W64 Fits64 toInt_W64 W64_mul W64_add W64_slt_iff)
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem enum_word_unit_eq {q : Vec4} {x : Word} (h : x=W64 (norm4 q))
    (cap : norm4 q≤81*68718428164) :
    (x == ((0#64)+signExtend12 (1:BitVec 12)))=decide (norm4 q=1) := by
  have E : x=1#64 ↔ norm4 q=1 := by
    constructor
    · intro he
      have hh := congrArg BitVec.toInt he
      rw [h,toInt_W64 (enum_norm_fit cap)] at hh
      exact hh
    · intro he; rw [h,he]; rfl
  change (x==1#64)=decide (norm4 q=1)
  by_cases hh : norm4 q=1
  · rw [E.mpr hh,decide_eq_true hh]; decide
  · have he : x≠1#64 := fun he => hh (E.mp he)
    rw [decide_eq_false_iff_not.mpr hh]; exact beq_eq_false_iff_ne.mpr he

theorem enum_begin_nonunit {s : State} {b : Columns4} (pc : s.pc=pcAt 303)
    (h : EnumCore s b) (h8 : s.getReg .x8=workAddr eb 120) (nonunit : norm4 (b 0)≠1) :
    ∃ t q, ∃ cycles : Nat, cycles≤19 ∧ GuardedRuns er s t cycles cycles ∧ t.pc=pcAt 323 ∧
      EnumCore t b ∧ em t 448=W64 2 ∧ EnumBest t q ∧ (q=b 0 ∨ q=b 3) ∧
      norm4 q≤norm4 (b 0) ∧ norm4 q≤norm4 (b 3) := by
  obtain ⟨v0,n0,c0⟩ := h.recs 0 (by decide)
  obtain ⟨v3,n3,c3⟩ := h.recs 3 (by decide)
  have f0 : Fits64 (norm4 (b 0)) := enum_norm_fit (c0.trans (by norm_num))
  have f3 : Fits64 (norm4 (b 3)) := enum_norm_fit (c3.trans (by norm_num))
  have hh : ((em s 32) == (0#64+signExtend12 (1:BitVec 12)))=false := by
    rw [enum_word_unit_eq (show em s 32=_ from n0) (c0.trans (by norm_num))]
    exact decide_eq_false_iff_not.mpr nonunit
  have cmp : BitVec.slt (em s 152) (em s 32)=decide (norm4 (b 3)<norm4 (b 0)) := by
    rw [show em s 152=_ from n3,show em s 32=_ from n0,W64_slt_iff f3 f0]
  by_cases less : norm4 (b 3)<norm4 (b 0)
  · obtain ⟨t,run,pc',norm,flag,o0,o1,o2,o3,rf,mf⟩ := enum_entry_b1_raw pc h.hb h.ho h8 hh
      (by change BitVec.slt (em s 152) (em s 32)=true; rw [cmp]; exact decide_eq_true less)
    have co : EnumCore t b := h.frame (rf .x15 (by decide)) (rf .x11 (by decide)) (mf.core (by
      intro o ho
      simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or]
      exact ⟨enum_core_high ho (by decide) (by decide),enum_core_out ho (by decide),enum_core_out ho (by decide),
        enum_core_out ho (by decide),enum_core_out ho (by decide),enum_core_high ho (by decide) (by decide)⟩))
    have best : EnumBest t (b 3) :=
      ⟨norm.trans n3,(enum_out_copy (o:=120) o0 o1 o2 o3).trans v3,c3⟩
    exact ⟨t,b 3,19,by decide,run,pc',co,flag,best,Or.inr rfl,less.le,le_rfl⟩
  · obtain ⟨t,run,pc',norm,flag,o0,o1,o2,o3,rf,mf⟩ := enum_entry_b4_raw pc h.hb h.ho h8 hh
      (by change BitVec.slt (em s 152) (em s 32)=false; rw [cmp]; exact decide_eq_false_iff_not.mpr less)
    have co : EnumCore t b := h.frame (rf .x15 (by decide)) (rf .x11 (by decide)) (mf.core (by
      intro o ho
      simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or]
      exact ⟨enum_core_high ho (by decide) (by decide),enum_core_out ho (by decide),enum_core_out ho (by decide),
        enum_core_out ho (by decide),enum_core_out ho (by decide),enum_core_high ho (by decide) (by decide)⟩))
    have best : EnumBest t (b 0) :=
      ⟨norm.trans n0,(enum_out_copy (o:=0) o0 o1 o2 o3).trans v0,c0⟩
    exact ⟨t,b 0,17,by decide,run,pc',co,flag,best,Or.inl rfl,le_rfl,by omega⟩

theorem enum_choose {s : State} {b : Columns4} {q : Vec4} {n : Nat}
    (pc : s.pc=pcAt 351) (h : EnumCore s b) (h8 : s.getReg .x8=workAddr eb 408)
    (flag : em s 448=W64 (n:Int)) (best : EnumBest s q)
    (stored : em s 440=W64 (norm4 (workVec s eb 408)))
    (cap : norm4 (workVec s eb 408)≤81*68718428164) :
    ∃ t q', ∃ cy : Nat, cy≤12 ∧ GuardedRuns er s t cy cy ∧ t.pc=pcAt 363 ∧
      EnumCore t b ∧ em t 448=W64 (n:Int) ∧ EnumBest t q' ∧
      (q'=q ∨ q'=workVec s eb 408) ∧ norm4 q'≤norm4 q ∧ norm4 q'≤norm4 (workVec s eb 408) := by
  have cmp : BitVec.slt (em s 440) (em s 456)=decide (norm4 (workVec s eb 408)<norm4 q) := by
    rw [stored,best.norm,W64_slt_iff (enum_norm_fit cap) (enum_norm_fit (best.cap.trans (by norm_num)))]
  by_cases less : norm4 (workVec s eb 408)<norm4 q
  · obtain ⟨t,run,pc',norm,o0,o1,o2,o3,rf,mf⟩ := enum_ret_update_raw pc h.hb h.ho h8
      (by change BitVec.slt (em s 440) (em s 456)=true; rw [cmp]; exact decide_eq_true less)
    have co : EnumCore t b := h.frame (rf .x15 (by decide)) (rf .x11 (by decide)) (mf.core (by
      intro o ho
      simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or]
      exact ⟨enum_core_high ho (by decide) (by decide),enum_core_out ho (by decide),enum_core_out ho (by decide),
        enum_core_out ho (by decide),enum_core_out ho (by decide)⟩))
    have be : EnumBest t (workVec s eb 408) :=
      ⟨norm.trans stored,enum_out_copy (o:=408) o0 o1 o2 o3,less.le.trans best.cap⟩
    exact ⟨t,workVec s eb 408,12,by decide,run,pc',co,(mf _ (by decide)).trans flag,be,Or.inr rfl,less.le,le_rfl⟩
  · obtain ⟨t,run,pc',rf,mf⟩ := enum_ret_keep_raw pc h.hb h.ho h8
      (by change BitVec.slt (em s 440) (em s 456)=false; rw [cmp]; exact decide_eq_false_iff_not.mpr less)
    have co : EnumCore t b := h.frame (rf .x15 (by decide)) (rf .x11 (by decide)) (mf.core (by intro o ho; simp))
    have be := best.frame (mf _ (by decide)) (mf.output (by simp))
    exact ⟨t,q,3,by decide,run,pc',co,(mf _ (by decide)).trans flag,be,Or.inl rfl,le_rfl,by omega⟩

theorem enum_advance {s : State} {b : Columns4} {q : Vec4} {n : Nat}
    (pc : s.pc=pcAt 363) (h : EnumCore s b)
    (flag : em s 448=W64 (n:Int)) (best : EnumBest s q) (hn : 2≤n) (hn9 : n≤9) :
    ∃ t, ∃ cy : Nat, cy≤8 ∧ GuardedRuns er s t cy cy ∧
      EnumCore t b ∧ EnumBest t q ∧
      ((t.pc=pcAt 371 ∧ (norm4 q=1 ∨ n=9)) ∨
       (t.pc=pcAt 323 ∧ n<9 ∧ em t 448=W64 ((n+1:Nat):Int))) := by
  have cmp := enum_word_unit_eq best.norm (best.cap.trans (by norm_num))
  by_cases unit : norm4 q=1
  · obtain ⟨t,run,pc',rf,mf⟩ := enum_adv_unit_raw pc h.hb h.ho (by change (em s 456==0#64+signExtend12 1)=true; rw [cmp]; exact decide_eq_true unit)
    have co : EnumCore t b := h.frame (rf .x15 (by decide)) (rf .x11 (by decide)) (mf.core (by simp))
    have be := best.frame (mf _ (by decide)) (mf.output (by simp))
    exact ⟨t,3,by decide,run,co,be,Or.inl ⟨pc',Or.inl unit⟩⟩
  · have c1 : ((em s 456)==(0#64+signExtend12 (1:BitVec 12)))=false := by rw [cmp]; exact decide_eq_false_iff_not.mpr unit
    by_cases last : n=9
    · obtain ⟨t,run,pc',norm,rf,mf⟩ := enum_adv_end_raw pc h.hb h.ho c1 (by change BitVec.slt (em s 448+signExtend12 1) (0#64+signExtend12 10)=false; rw [flag,last]; decide)
      have co : EnumCore t b := h.frame (rf .x15 (by decide)) (rf .x11 (by decide)) (mf.core (by
        intro o ho; simp only [List.mem_cons,List.mem_nil_iff,or_false]; exact enum_core_high ho (by decide) (by decide)))
      have be := best.frame (mf _ (by decide)) (mf.output (by intro l hl; interval_cases l <;> decide))
      exact ⟨t,8,by decide,run,co,be,Or.inl ⟨pc',Or.inr last⟩⟩
    · obtain ⟨t,run,pc',norm,rf,mf⟩ := enum_adv_more_raw pc h.hb h.ho c1
        (by change BitVec.slt (em s 448+signExtend12 1) (0#64+signExtend12 10)=true; rw [flag]; interval_cases n <;> first | contradiction | decide)
      have co : EnumCore t b := h.frame (rf .x15 (by decide)) (rf .x11 (by decide)) (mf.core (by
        intro o ho; simp only [List.mem_cons,List.mem_nil_iff,or_false]; exact enum_core_high ho (by decide) (by decide)))
      have be := best.frame (mf _ (by decide)) (mf.output (by intro l hl; interval_cases l <;> decide))
      refine ⟨t,8,by decide,run,co,be,Or.inr ⟨pc',by omega,?_⟩⟩
      change em t 448=em s 448+signExtend12 1 at norm
      rw [norm,flag,show signExtend12 (1:BitVec 12)=W64 1 by decide,W64_add]
      rfl

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.enum_begin_nonunit
#print axioms HermiteSVP.Rank4Research.enum_choose
#print axioms HermiteSVP.Rank4Research.enum_advance
