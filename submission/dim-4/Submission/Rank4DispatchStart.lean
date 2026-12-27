import Submission.Rank4InitSorted
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (W64 toInt_W64)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- PC 34–36 initializes the greedy target at the second column, or
    goes directly to output in actual dimension one. -/
theorem sorted_dispatch {p k : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4) {s : State}
    (pc : s.pc=pcAt 34) (hb : s.getReg .x15=initBase p k)
    (h9 : s.getReg .x9=workAddr (initBase p k) (40*k)) :
    ∃ t, GuardedRuns (initRegions p k) s t 3 3 ∧
      t.pc=(if k=1 then pcAt 116 else pcAt 37) ∧
      t.getReg .x8=workAddr (initBase p k) 40 ∧ t.getReg .x13=1#64 ∧
      RFrame s t [.x8,.x13] ∧ (∀ a, t.getMem a=s.getMem a) := by
  let base := initBase p k
  let u := (s.setReg .x8 (workAddr base 40)).setPC (pcAt 35)
  have e1 : GuardedRuns (initRegions p k) s u 1 1 :=
    step_addi (idx:=34) (rd:=.x8) (rs1:=.x15) (imm:=40) (by decide) pc rfl hb
  obtain ⟨_,u8,f1,m1⟩ := reg_write_spec (s:=s) (rd:=.x8) (v:=workAddr base 40) (p:=pcAt 35) (by decide)
  let v := (u.setReg .x13 1#64).setPC (pcAt 36)
  have e2 : GuardedRuns (initRegions p k) u v 1 1 :=
    step_addi (idx:=35) (rd:=.x13) (rs1:=.x0) (imm:=1) (by decide) rfl rfl (getReg_x0_eq _)
  obtain ⟨_,v13,f2,m2⟩ := reg_write_spec (s:=u) (rd:=.x13) (v:=1#64) (p:=pcAt 36) (by decide)
  have cmp : BitVec.slt (v.getReg .x8) (v.getReg .x9)=decide (1<k) := by
    rw [f2 .x8 (by decide),u8,f2 .x9 (by decide),f1 .x9 (by decide),h9]
    exact col_end_cmp hk hkp hp (j:=0) hk
  let t := v.setPC (if k=1 then pcAt 116 else pcAt 37)
  have e3 : GuardedRuns (initRegions p k) v t 1 1 := by
    by_cases h : k=1
    · simpa only [t,if_pos h] using (step_bge_true (regions:=initRegions p k) (idx:=36) (rs1:=.x8) (rs2:=.x9) (target:=pcAt 116) (by decide) (show v.pc=pcAt 36 from rfl) rfl (by rw [cmp]; exact decide_eq_false (by omega)) (by decide))
    · simpa only [t,if_neg h] using (step_bge_false (regions:=initRegions p k) (idx:=36) (rs1:=.x8) (rs2:=.x9) (by decide) (show v.pc=pcAt 36 from rfl) rfl (by rw [cmp]; exact decide_eq_true (by omega)))
  refine ⟨t,e1.thenDo e2 |>.thenDo e3,rfl,(f2 .x8 (by decide)).trans u8,v13,?_,?_⟩
  · intro r hr
    simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at hr
    exact (f2 r hr.2).trans (f1 r hr.1)
  · intro a; exact (m2 a).trans (m1 a)

/-- Target entry: load the first squared norm, stop immediately if it is
    one, otherwise dispatch according to the active prefix rank. -/
theorem target_dispatch {regions : MemoryRegions} {s : State} {base : Word}
    {r : Nat} (hr : 0<r) (hr3 : r≤3)
    (pc : s.pc=pcAt 37) (hb : s.getReg .x15=base)
    (h13 : s.getReg .x13=BitVec.ofNat 64 r) (safe : ScratchSafe regions base)
    (hcap : norm4 (workVec s base 0)≤68718428164)
    (cache : workWord s base 32=W64 (norm4 (workVec s base 0))) :
    ∃ t, ∃ c : Nat, c≤4 ∧ GuardedRuns regions s t c c ∧
      t.pc=(if norm4 (workVec s base 0)=1 then pcAt 116 else if r=1 then pcAt 156 else pcAt 41) ∧
      t.getReg .x18=W64 (norm4 (workVec s base 0)) ∧ RFrame s t [.x18,.x6] ∧
      (∀ a, t.getMem a=s.getMem a) := by
  let n := norm4 (workVec s base 0)
  let u := (s.setReg .x18 (workWord s base 32)).setPC (pcAt 38)
  have e1 : GuardedRuns regions s u 1 1 :=
    step_work_ld (idx:=37) (off:=32) (rd:=.x18) (by decide) pc hb safe (by decide) (by decide) rfl
  obtain ⟨_,u18,f1,m1⟩ := reg_write_spec (s:=s) (rd:=.x18) (v:=workWord s base 32) (p:=pcAt 38) (by decide)
  let v := (u.setReg .x6 1#64).setPC (pcAt 39)
  have e2 : GuardedRuns regions u v 1 1 :=
    step_addi (idx:=38) (rd:=.x6) (rs1:=.x0) (imm:=1) (by decide) rfl rfl (getReg_x0_eq _)
  obtain ⟨_,v6,f2,m2⟩ := reg_write_spec (s:=u) (rd:=.x6) (v:=1#64) (p:=pcAt 39) (by decide)
  have v18 : v.getReg .x18=W64 n := (f2 .x18 (by decide)).trans (u18.trans cache)
  have cmp : (v.getReg .x18 == v.getReg .x6)=decide (n=1) := by
    rw [v18,v6]
    by_cases h : n=1
    · rw [h]; decide
    · have neq : W64 n≠1#64 := by
        intro he
        have e := congrArg BitVec.toInt he
        rw [toInt_W64 (norm_cap_fit hcap)] at e
        change n=1 at e
        exact h e
      rw [decide_eq_false h]; exact beq_eq_false_iff_ne.mpr neq
  have frame : RFrame s v [.x18,.x6] := by
    intro reg hh
    simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at hh
    exact (f2 reg hh.2).trans (f1 reg hh.1)
  have mem : ∀ a, v.getMem a=s.getMem a := fun a => (m2 a).trans (m1 a)
  by_cases h : n=1
  · let t := v.setPC (pcAt 116)
    have e3 : GuardedRuns regions v t 1 1 :=
      step_beq_true (idx:=39) (rs1:=.x18) (rs2:=.x6) (target:=pcAt 116) (by decide) rfl rfl (by rw [cmp]; exact decide_eq_true h) (by decide)
    exact ⟨t,3,by decide,e1.thenDo e2 |>.thenDo e3,by change pcAt 116=(if n=1 then pcAt 116 else _); rw [if_pos h],v18,frame,mem⟩
  · let w := v.setPC (pcAt 40)
    have e3 : GuardedRuns regions v w 1 1 :=
      step_beq_false (idx:=39) (rs1:=.x18) (rs2:=.x6) (by decide) rfl rfl (by rw [cmp]; exact decide_eq_false h)
    have w13 : w.getReg .x13=BitVec.ofNat 64 r := (frame .x13 (by decide)).trans h13
    have cmp' : (w.getReg .x13 == w.getReg .x6)=decide (r=1) := by
      rw [w13,show w.getReg .x6=1#64 from v6]; interval_cases r <;> decide
    let t := w.setPC (if r=1 then pcAt 156 else pcAt 41)
    have e4 : GuardedRuns regions w t 1 1 := by
      by_cases h' : r=1
      · simpa only [t,if_pos h'] using (step_beq_true (regions:=regions) (idx:=40) (rs1:=.x13) (rs2:=.x6) (target:=pcAt 156) (by decide) (show w.pc=pcAt 40 from rfl) rfl (by rw [cmp']; exact decide_eq_true h') (by decide))
      · simpa only [t,if_neg h'] using (step_beq_false (regions:=regions) (idx:=40) (rs1:=.x13) (rs2:=.x6) (by decide) (show w.pc=pcAt 40 from rfl) rfl (by rw [cmp']; exact decide_eq_false h'))
    refine ⟨t,4,by decide,e1.thenDo e2 |>.thenDo e3 |>.thenDo e4,?_,v18,frame,mem⟩
    change (if r=1 then pcAt 156 else pcAt 41)=(if n=1 then pcAt 116 else _)
    rw [if_neg h]

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.sorted_dispatch
#print axioms HermiteSVP.Rank4Research.target_dispatch
