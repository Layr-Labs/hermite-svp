import Submission.Rank4InsertPair
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (W64 Fits64 toInt_W64 W64_slt_iff W64_mul W64_add)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def insertTestPC (v : Columns4) (r : Nat) : Word :=
  if r=3 then
    if norm4 (v 2)≤norm4 (v 3) then pcAt 116 else
    if 97*norm4 (v 2)≤128*norm4 (v 3) then pcAt 303 else pcAt 105
  else pcAt 105

def insertTestCost (v : Columns4) (r : Nat) : Nat :=
  if r=3 then if norm4 (v 2)≤norm4 (v 3) then 4 else 10 else 2

theorem insertTestCost_le (v : Columns4) (r : Nat) : insertTestCost v r≤10 := by
  unfold insertTestCost; split_ifs <;> decide

theorem W64_shift7_insert (x : Int) : W64 x <<< 7=W64 (128*x) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 7=W64 128 by decide,W64_mul,mul_comm]
theorem W64_shift6_insert (x : Int) : W64 x <<< 6=W64 (64*x) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 6=W64 64 by decide,W64_mul,mul_comm]
theorem W64_shift5_insert (x : Int) : W64 x <<< 5=W64 (32*x) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 5=W64 32 by decide,W64_mul,mul_comm]

/-- Instructions 95–104 implement the rank-three global potential test.
    For lower ranks the special test is bypassed. For rank three the
    branches are exactly the integer predicates stated in insertTestPC.
    The two scaled norms fit signed 64 bits under RecordMatches. -/
theorem insert_test {regions : MemoryRegions} {s : State} {base : Word} {k r : Nat}
    (hk : k≤4) (hr : 0<r) (hrk : r<k) (pc : s.pc=pcAt 95)
    (h8 : s.getReg .x8=workAddr base (40*r))
    (h13 : s.getReg .x13=BitVec.ofNat 64 r) (safe : ScratchSafe regions base)
    {v : Columns4} (rec : RecordMatches s base k v)
    (h20 : r=3 → s.getReg .x20=W64 (norm4 (v 2))) :
    ∃ t, GuardedRuns regions s t (insertTestCost v r) (insertTestCost v r) ∧ t.pc=insertTestPC v r ∧
      RFrame s t [.x6,.x30,.x31] ∧ (∀ a, t.getMem a=s.getMem a) := by
  let u := (s.setReg .x6 3#64).setPC (pcAt 96)
  have e1 : GuardedRuns regions s u 1 1 :=
    step_addi (idx:=95) (rd:=.x6) (rs1:=.x0) (imm:=3) (by decide) pc rfl (getReg_x0_eq _)
  obtain ⟨_,u6,f1,m1⟩ := reg_write_spec (s:=s) (rd:=.x6) (v:=3#64) (p:=pcAt 96) (by decide)
  have h13u := (f1 .x13 (by decide)).trans h13
  have cmp : (u.getReg .x13 != u.getReg .x6)=decide (r≠3) := by
    rw [h13u,u6]
    have hr3 : r≤3 := by omega
    interval_cases r <;> decide
  by_cases h : r=3
  · have hk4 : k=4 := by omega
    subst r
    let a := u.setPC (pcAt 97)
    have e2 : GuardedRuns regions u a 1 1 :=
      step_bne_false (idx:=96) (rs1:=.x13) (rs2:=.x6) (by decide) rfl rfl (by rw [cmp]; decide)
    have a8 : a.getReg .x8=workAddr base 120 := (f1 .x8 (by decide)).trans h8
    obtain ⟨ha,pa,_⟩ := scratch_permits safe (off:=152) (by decide) (by decide)
    let n := norm4 (v 3)
    let b := norm4 (v 2)
    have hn0 : 0≤n := norm4_nonneg _
    have hb0 : 0≤b := norm4_nonneg _
    have hn1 : n≤68718428164 := (rec 3 (by omega)).2.2
    have hb1 : b≤68718428164 := (rec 2 (by omega)).2.2
    let w := (a.setReg .x30 (workWord a base 152)).setPC (pcAt 98)
    have e3 : GuardedRuns regions a w 1 1 :=
      step_ld (idx:=97) (rd:=.x30) (rs1:=.x8) (off:=32) (by decide) rfl rfl
        (by rw [a8]; exact workAddr_shift base 120 32 (by decide)) pa ha
    obtain ⟨_,w30raw,f3,m3⟩ := reg_write_spec (s:=a) (rd:=.x30) (v:=workWord a base 152) (p:=pcAt 98) (by decide)
    have w30 : w.getReg .x30=W64 n := by
      rw [w30raw,show workWord a base 152=workWord s base 152 from m1 _]
      exact (rec 3 (by omega)).2.1
    have w20 : w.getReg .x20=W64 b :=
      (f3 .x20 (by decide)).trans ((f1 .x20 (by decide)).trans (h20 rfl))
    have cmp98 : BitVec.slt (w.getReg .x30) (w.getReg .x20)=decide (n<b) := by
      rw [w30,w20,W64_slt_iff (norm_cap_fit hn1) (norm_cap_fit hb1)]
    have fw : RFrame s w [.x6,.x30,.x31] := by
      intro q hq; simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at hq
      exact (f3 q hq.2.1).trans (f1 q hq.1)
    have mw : ∀ a', w.getMem a'=s.getMem a' := fun a' => (m3 a').trans (m1 a')
    by_cases hnb : b≤n
    · let t := w.setPC (pcAt 116)
      have e4 : GuardedRuns regions w t 1 1 :=
        step_bge_true (idx:=98) (rs1:=.x30) (rs2:=.x20) (target:=pcAt 116) (by decide) rfl rfl
          (by rw [cmp98]; exact decide_eq_false (by omega)) (by decide)
      have hcost : insertTestCost v 3=4 := by unfold insertTestCost; rw [if_pos rfl,if_pos hnb]
      have hpc : insertTestPC v 3=pcAt 116 := by unfold insertTestPC; rw [if_pos rfl,if_pos hnb]
      exact ⟨t,by simpa only [hcost] using e1.thenDo e2 |>.thenDo e3 |>.thenDo e4,by rw [hpc]; rfl,fw,mw⟩
    · let z := w.setPC (pcAt 99)
      have e4 : GuardedRuns regions w z 1 1 :=
        step_bge_false (idx:=98) (rs1:=.x30) (rs2:=.x20) (by decide) rfl rfl
          (by rw [cmp98]; exact decide_eq_true (by omega))
      let z1 := (z.setReg .x31 (W64 (128*n))).setPC (pcAt 100)
      have e5 : GuardedRuns regions z z1 1 1 := by
        have e := step_slli (regions:=regions) (idx:=99) (rd:=.x31) (rs1:=.x30) (sh:=7) (by decide) (show z.pc=pcAt 99 from rfl) rfl (show z.getReg .x30=W64 n from w30)
        rw [show (7 : BitVec 6).toNat=7 from rfl,W64_shift7_insert] at e
        exact e
      obtain ⟨_,z131,f5,m5⟩ := reg_write_spec (s:=z) (rd:=.x31) (v:=W64 (128*n)) (p:=pcAt 100) (by decide)
      let z2 := (z1.setReg .x30 (W64 (64*b))).setPC (pcAt 101)
      have e6 : GuardedRuns regions z1 z2 1 1 := by
        have e := step_slli (regions:=regions) (idx:=100) (rd:=.x30) (rs1:=.x20) (sh:=6) (by decide) (show z1.pc=pcAt 100 from rfl) rfl ((f5 .x20 (by decide)).trans w20)
        rw [show (6 : BitVec 6).toNat=6 from rfl,W64_shift6_insert] at e
        exact e
      obtain ⟨_,z230,f6,m6⟩ := reg_write_spec (s:=z1) (rd:=.x30) (v:=W64 (64*b)) (p:=pcAt 101) (by decide)
      let z3 := (z2.setReg .x6 (W64 (32*b))).setPC (pcAt 102)
      have e7 : GuardedRuns regions z2 z3 1 1 := by
        have e := step_slli (regions:=regions) (idx:=101) (rd:=.x6) (rs1:=.x20) (sh:=5) (by decide) (show z2.pc=pcAt 101 from rfl) rfl ((f6 .x20 (by decide)).trans ((f5 .x20 (by decide)).trans w20))
        rw [show (5 : BitVec 6).toNat=5 from rfl,W64_shift5_insert] at e
        exact e
      obtain ⟨_,z36,f7,m7⟩ := reg_write_spec (s:=z2) (rd:=.x6) (v:=W64 (32*b)) (p:=pcAt 102) (by decide)
      let z4 := (z3.setReg .x30 (W64 (96*b))).setPC (pcAt 103)
      have e8 : GuardedRuns regions z3 z4 1 1 := by
        have e := step_add (regions:=regions) (idx:=102) (rd:=.x30) (rs1:=.x30) (rs2:=.x6) (by decide) (show z3.pc=pcAt 102 from rfl) rfl ((f7 .x30 (by decide)).trans z230) z36
        rw [W64_add,show 64*b+32*b=96*b by ring] at e
        exact e
      obtain ⟨_,z430,f8,m8⟩ := reg_write_spec (s:=z3) (rd:=.x30) (v:=W64 (96*b)) (p:=pcAt 103) (by decide)
      let z5 := (z4.setReg .x30 (W64 (97*b))).setPC (pcAt 104)
      have e9 : GuardedRuns regions z4 z5 1 1 := by
        have e := step_add (regions:=regions) (idx:=103) (rd:=.x30) (rs1:=.x30) (rs2:=.x20) (by decide) (show z4.pc=pcAt 103 from rfl) rfl z430 ((f8 .x20 (by decide)).trans ((f7 .x20 (by decide)).trans ((f6 .x20 (by decide)).trans ((f5 .x20 (by decide)).trans w20))))
        rw [W64_add,show 96*b+b=97*b by ring] at e
        exact e
      obtain ⟨_,z530,f9,m9⟩ := reg_write_spec (s:=z4) (rd:=.x30) (v:=W64 (97*b)) (p:=pcAt 104) (by decide)
      have z531 : z5.getReg .x31=W64 (128*n) :=
        (f9 .x31 (by decide)).trans ((f8 .x31 (by decide)).trans ((f7 .x31 (by decide)).trans ((f6 .x31 (by decide)).trans z131)))
      have fitn : Fits64 (128*n) := by unfold Fits64; omega
      have fitb : Fits64 (97*b) := by unfold Fits64; omega
      have cmp104 : BitVec.slt (z5.getReg .x31) (z5.getReg .x30)=decide (128*n<97*b) := by
        rw [z531,z530,W64_slt_iff fitn fitb]
      let t := z5.setPC (if 97*b≤128*n then pcAt 303 else pcAt 105)
      have e10 : GuardedRuns regions z5 t 1 1 := by
        by_cases ht : 97*b≤128*n
        · simpa only [t,if_pos ht] using (step_bge_true (regions:=regions) (idx:=104) (rs1:=.x31) (rs2:=.x30) (target:=pcAt 303) (by decide) (show z5.pc=pcAt 104 from rfl) rfl (by rw [cmp104]; exact decide_eq_false (by omega)) (by decide))
        · simpa only [t,if_neg ht] using (step_bge_false (regions:=regions) (idx:=104) (rs1:=.x31) (rs2:=.x30) (by decide) (show z5.pc=pcAt 104 from rfl) rfl (by rw [cmp104]; exact decide_eq_true (by omega)))
      have hcost : insertTestCost v 3=10 := by unfold insertTestCost; rw [if_pos rfl,if_neg hnb]
      have hpc : t.pc=insertTestPC v 3 := by unfold insertTestPC; rw [if_pos rfl,if_neg hnb]; rfl
      refine ⟨t,by simpa only [hcost] using e1.thenDo e2 |>.thenDo e3 |>.thenDo e4 |>.thenDo e5 |>.thenDo e6 |>.thenDo e7 |>.thenDo e8 |>.thenDo e9 |>.thenDo e10,hpc,?_,?_⟩
      · intro q hq
        have hq' := hq
        simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at hq'
        exact (f9 q hq'.2.1).trans ((f8 q hq'.2.1).trans ((f7 q hq'.1).trans ((f6 q hq'.2.1).trans ((f5 q hq'.2.2).trans (fw q hq)))))
      · intro addr; exact (m9 addr).trans ((m8 addr).trans ((m7 addr).trans ((m6 addr).trans ((m5 addr).trans (mw addr)))))
  · let t := u.setPC (pcAt 105)
    have e2 : GuardedRuns regions u t 1 1 :=
      step_bne_true (idx:=96) (rs1:=.x13) (rs2:=.x6) (target:=pcAt 105) (by decide) rfl rfl (by rw [cmp]; exact decide_eq_true h) (by decide)
    have hcost : insertTestCost v r=2 := by unfold insertTestCost; rw [if_neg h]
    refine ⟨t,by simpa only [hcost] using e1.thenDo e2,by unfold insertTestPC; rw [if_neg h]; rfl,?_,m1⟩
    intro q hq
    exact f1 q (by intro he; apply hq; simp [he])

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.insert_test
