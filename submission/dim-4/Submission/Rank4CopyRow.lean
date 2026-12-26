import Submission.Rank4Swap
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

theorem copy_off_add (base : Word) (o : Nat) (h : o+8<464) :
    workAddr base o + 8#64=workAddr base (o+8) := by
  have hh := workAddr_shift base o 8 h
  exact hh

def rowClobber : List Reg := [.x6,.x7,.x16,.x17,.x30,.x31]

/-- Instructions 10–17: fetch one input limb, store it into the current
    column record, accumulate its square and advance both pointers. -/
theorem copy_row {regions : MemoryRegions} {s : State} {base src stride val acc : Word} {o count : Nat}
    (hpc : s.pc=pcAt 10) (hs : s.getReg .x6=src) (hd : s.getReg .x7=workAddr base o)
    (hst : s.getReg .x13=stride) (hc : s.getReg .x16=BitVec.ofNat 64 count)
    (ha : s.getReg .x17=acc) (hv : s.getMem src=val)
    (countPos : 0<count) (countCap : count≤4)
    (hr : regions.permits image src.toNat 8 false=true) (hal : accessValid src 8=true)
    (safe : ScratchSafe regions base) (offAlign : o%8=0) (offCap : o+8<464) :
    ∃ t, GuardedRuns regions s t 8 9 ∧ t.pc=(if count=1 then pcAt 18 else pcAt 10) ∧
      t.getReg .x6=src+stride ∧ t.getReg .x7=workAddr base (o+8) ∧
      t.getReg .x16=BitVec.ofNat 64 (count-1) ∧ t.getReg .x17=acc+val*val ∧
      workWord t base o=val ∧ RFrame s t rowClobber ∧ MFrame s t base [o] := by
  let s1 := (s.setReg .x30 val).setPC (pcAt 11)
  have e1 : GuardedRuns regions s s1 1 1 := by
    have e := step_ld (regions:=regions) (idx:=10) (rd:=.x30) (rs1:=.x6) (off:=0) (addr:=src) (by decide) hpc rfl
      (by rw [hs,show signExtend12 0=0#64 by decide,BitVec.add_zero]) hr hal
    simpa only [hv] using e
  obtain ⟨_,v1,f1,m1⟩ := reg_write_spec (s:=s) (rd:=.x30) (v:=val) (p:=pcAt 11) (by decide)
  obtain ⟨ac,_,pe⟩ := scratch_permits safe offAlign (by omega : o<464)
  let s2 := (s1.setMem (workAddr base o) val).setPC (pcAt 12)
  have e2 : GuardedRuns regions s1 s2 1 1 := by
    have e := step_sd (regions:=regions) (idx:=11) (rs1:=.x7) (rs2:=.x30) (off:=0) (addr:=workAddr base o) (by decide) (show s1.pc=pcAt 11 from rfl) rfl
      (by rw [f1 .x7 (by decide),hd,show signExtend12 0=0#64 by decide,BitVec.add_zero]) pe ac
    rwa [v1] at e
  obtain ⟨_,f2,v2,m2⟩ := mem_write_spec (s:=s1) (addr:=workAddr base o) (v:=val) (p:=pcAt 12)
  let s3 := (s2.setReg .x31 (val*val)).setPC (pcAt 13)
  have vv : s2.getReg .x30=val := (f2 .x30).trans v1
  have e3 : GuardedRuns regions s2 s3 1 2 :=
    step_mul (idx:=12) (by decide) rfl rfl vv vv
  obtain ⟨_,v3,f3,m3⟩ := reg_write_spec (s:=s2) (rd:=.x31) (v:=val*val) (p:=pcAt 13) (by decide)
  let s4 := (s3.setReg .x17 (acc+val*val)).setPC (pcAt 14)
  have av : s3.getReg .x17=acc := (f3 .x17 (by decide)).trans ((f2 .x17).trans ((f1 .x17 (by decide)).trans ha))
  have e4 : GuardedRuns regions s3 s4 1 1 := step_add (idx:=13) (by decide) rfl rfl av v3
  obtain ⟨_,v4,f4,m4⟩ := reg_write_spec (s:=s3) (rd:=.x17) (v:=acc+val*val) (p:=pcAt 14) (by decide)
  let s5 := (s4.setReg .x7 (workAddr base (o+8))).setPC (pcAt 15)
  have dv : s4.getReg .x7=workAddr base o := (f4 .x7 (by decide)).trans ((f3 .x7 (by decide)).trans ((f2 .x7).trans ((f1 .x7 (by decide)).trans hd)))
  have e5 : GuardedRuns regions s4 s5 1 1 := by
    have hh := step_addi (regions:=regions) (idx:=14) (rd:=.x7) (rs1:=.x7) (imm:=8) (by decide) (show s4.pc=pcAt 14 from rfl) rfl dv
    rw [show signExtend12 (8:BitVec 12)=8#64 by decide,copy_off_add base o offCap] at hh
    exact hh
  obtain ⟨_,v5,f5,m5⟩ := reg_write_spec (s:=s4) (rd:=.x7) (v:=workAddr base (o+8)) (p:=pcAt 15) (by decide)
  let s6 := (s5.setReg .x6 (src+stride)).setPC (pcAt 16)
  have sv : s5.getReg .x6=src := (f5 .x6 (by decide)).trans ((f4 .x6 (by decide)).trans ((f3 .x6 (by decide)).trans ((f2 .x6).trans ((f1 .x6 (by decide)).trans hs))))
  have stv : s5.getReg .x13=stride := (f5 .x13 (by decide)).trans ((f4 .x13 (by decide)).trans ((f3 .x13 (by decide)).trans ((f2 .x13).trans ((f1 .x13 (by decide)).trans hst))))
  have e6 : GuardedRuns regions s5 s6 1 1 := step_add (idx:=15) (by decide) rfl rfl sv stv
  obtain ⟨_,v6,f6,m6⟩ := reg_write_spec (s:=s5) (rd:=.x6) (v:=src+stride) (p:=pcAt 16) (by decide)
  let s7 := (s6.setReg .x16 (BitVec.ofNat 64 (count-1))).setPC (pcAt 17)
  have cv : s6.getReg .x16=BitVec.ofNat 64 count :=
    (f6 .x16 (by decide)).trans ((f5 .x16 (by decide)).trans ((f4 .x16 (by decide)).trans ((f3 .x16 (by decide)).trans ((f2 .x16).trans ((f1 .x16 (by decide)).trans hc)))))
  have e7 : GuardedRuns regions s6 s7 1 1 := by
    have e := step_addi (regions:=regions) (idx:=16) (rd:=.x16) (rs1:=.x16) (imm:=-1) (by decide) (show s6.pc=pcAt 16 from rfl) rfl cv
    have h : BitVec.ofNat 64 count+signExtend12 (-1:BitVec 12)=BitVec.ofNat 64 (count-1) := by interval_cases count <;> decide
    rwa [h] at e
  obtain ⟨_,v7,f7,m7⟩ := reg_write_spec (s:=s6) (rd:=.x16) (v:=BitVec.ofNat 64 (count-1)) (p:=pcAt 17) (by decide)
  let t := s7.setPC (if count=1 then pcAt 18 else pcAt 10)
  have e8 : GuardedRuns regions s7 t 1 1 := by
    by_cases h : count=1
    · have hnot : (s7.getReg .x16 != s7.getReg .x0)=false := by rw [v7,getReg_x0_eq,h]; decide
      simpa only [t,h,if_true] using (step_bne_false (regions:=regions) (idx:=17) (by decide) (show s7.pc=pcAt 17 from rfl) rfl hnot)
    · have hyes : (s7.getReg .x16 != s7.getReg .x0)=true := by
        rw [v7,getReg_x0_eq]
        interval_cases count <;> first | contradiction | decide
      simpa only [t,h,if_false] using (step_bne_true (regions:=regions) (idx:=17) (target:=pcAt 10) (by decide) (show s7.pc=pcAt 17 from rfl) rfl hyes (by decide))
  refine ⟨t,e1.thenDo e2 |>.thenDo e3 |>.thenDo e4 |>.thenDo e5 |>.thenDo e6 |>.thenDo e7 |>.thenDo e8,rfl,?_,?_,v7,?_,?_,?_,?_⟩
  · exact (f7 .x6 (by decide)).trans v6
  · exact (f7 .x7 (by decide)).trans ((f6 .x7 (by decide)).trans v5)
  · exact (f7 .x17 (by decide)).trans ((f6 .x17 (by decide)).trans ((f5 .x17 (by decide)).trans v4))
  · change s7.getMem (workAddr base o)=val
    rw [m7,m6,m5,m4,m3,v2]
  · intro r hr
    change s7.getReg r=s.getReg r
    simp only [rowClobber,List.mem_cons,List.mem_nil_iff,or_false,not_or] at hr
    rw [f7 r hr.2.2.1,f6 r hr.1,f5 r hr.2.1,f4 r hr.2.2.2.1,f3 r hr.2.2.2.2.2,f2,f1 r hr.2.2.2.2.1]
  · intro addr hh
    change s7.getMem addr=s.getMem addr
    rw [m7,m6,m5,m4,m3,m2 addr (hh o (by simp)),m1]

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.copy_row
