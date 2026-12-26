import Submission.Rank4CopyRows
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (W64)
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

theorem rowSum_norm {k : Nat} (hk : 0<k) (hk4 : k≤4) (B0 : Basis k) (j : Nat) :
    rowSum B0 j 0 k=norm4 (padColumn B0 j) := by
  have padZero (i : Nat) (hi : k ≤ i) : padEntry B0 i j=0 := by
    unfold padEntry
    split
    · rename_i h
      omega
    · rfl
  interval_cases k <;> simp only [rowSum,padColumn,norm4,dot4,Nat.reduceAdd]
  · rw [padZero 1 (by decide),padZero 2 (by decide),padZero 3 (by decide)]
    ring
  · rw [padZero 2 (by decide),padZero 3 (by decide)]
    ring
  · rw [padZero 3 (by decide)]
    ring
  · ring

def preambleClobber : List Reg := [.x6,.x8,.x9,.x13,.x14]

/-- Instructions 0–5: initialize scratch record pointer, row stride,
    first input column pointer and one-past-end pointer. -/
theorem copy_preamble {regions : MemoryRegions} {s : State} {base : Word} {k : Nat}
    (hk : 0<k) (hk4 : k≤4)
    (pc : s.pc=pcAt 0) (hb : s.getReg .x15=base)
    (hn : s.getReg .x12=BitVec.ofNat 64 k)
    (hin : s.getReg .x10=BitVec.ofNat 64 DIMENSION_INPUT_BASE) :
    ∃ t, GuardedRuns regions s t 6 7 ∧ t.pc=pcAt 6 ∧
      t.getReg .x8=base ∧ t.getReg .x13=BitVec.ofNat 64 (8*k) ∧
      t.getReg .x14=inputAddr k 0 0 ∧ t.getReg .x9=workAddr base (40*k) ∧
      RFrame s t preambleClobber ∧ MFrame s t base [] := by
  let s1 := (s.setReg .x8 base).setPC (pcAt 1)
  have e1 : GuardedRuns regions s s1 1 1 := step_mv (idx:=0) (by decide) pc rfl hb
  obtain ⟨_,v1,f1,m1⟩ := reg_write_spec (s:=s) (rd:=.x8) (v:=base) (p:=pcAt 1) (by decide)
  let s2 := (s1.setReg .x13 (BitVec.ofNat 64 (8*k))).setPC (pcAt 2)
  have n1 := (f1 .x12 (by decide)).trans hn
  have e2 : GuardedRuns regions s1 s2 1 1 := by
    have e := step_slli (regions:=regions) (idx:=1) (rd:=.x13) (rs1:=.x12) (sh:=3) (by decide) (show s1.pc=pcAt 1 from rfl) rfl n1
    have h : BitVec.ofNat 64 k <<< (3:BitVec 6).toNat = BitVec.ofNat 64 (8*k) := by interval_cases k <;> decide
    rwa [h] at e
  obtain ⟨_,v2,f2,m2⟩ := reg_write_spec (s:=s1) (rd:=.x13) (v:=BitVec.ofNat 64 (8*k)) (p:=pcAt 2) (by decide)
  let s3 := (s2.setReg .x14 (inputAddr k 0 0)).setPC (pcAt 3)
  have in2 := (f2 .x10 (by decide)).trans ((f1 .x10 (by decide)).trans hin)
  have e3 : GuardedRuns regions s2 s3 1 1 := by
    have hh := step_addi (regions:=regions) (idx:=2) (rd:=.x14) (rs1:=.x10) (imm:=8) (by decide) (show s2.pc=pcAt 2 from rfl) rfl in2
    have h : BitVec.ofNat 64 DIMENSION_INPUT_BASE+signExtend12 (8:BitVec 12)=inputAddr k 0 0 := by interval_cases k <;> decide
    rwa [h] at hh
  obtain ⟨_,v3,f3,m3⟩ := reg_write_spec (s:=s2) (rd:=.x14) (v:=inputAddr k 0 0) (p:=pcAt 3) (by decide)
  let s4 := (s3.setReg .x6 40#64).setPC (pcAt 4)
  have e4 : GuardedRuns regions s3 s4 1 1 := step_addi (idx:=3) (by decide) rfl rfl (getReg_x0_eq _)
  obtain ⟨_,v4,f4,m4⟩ := reg_write_spec (s:=s3) (rd:=.x6) (v:=40#64) (p:=pcAt 4) (by decide)
  let s5 := (s4.setReg .x9 (signExtend12 (BitVec.ofNat 12 (40*k)))).setPC (pcAt 5)
  have n4 := (f4 .x12 (by decide)).trans ((f3 .x12 (by decide)).trans ((f2 .x12 (by decide)).trans n1))
  have e5 : GuardedRuns regions s4 s5 1 2 := by
    have e := step_mul (regions:=regions) (idx:=4) (by decide) (show s4.pc=pcAt 4 from rfl) rfl n4 v4
    have h : BitVec.ofNat 64 k*40#64=signExtend12 (BitVec.ofNat 12 (40*k)) := by interval_cases k <;> decide
    rwa [h] at e
  obtain ⟨_,v5,f5,m5⟩ := reg_write_spec (s:=s4) (rd:=.x9) (v:=signExtend12 (BitVec.ofNat 12 (40*k))) (p:=pcAt 5) (by decide)
  let t := (s5.setReg .x9 (workAddr base (40*k))).setPC (pcAt 6)
  have b5 := (f5 .x15 (by decide)).trans ((f4 .x15 (by decide)).trans ((f3 .x15 (by decide)).trans ((f2 .x15 (by decide)).trans ((f1 .x15 (by decide)).trans hb))))
  have e6 : GuardedRuns regions s5 t 1 1 := by
    have e := step_add (regions:=regions) (idx:=5) (by decide) (show s5.pc=pcAt 5 from rfl) rfl v5 b5
    change GuardedRuns regions s5 ((s5.setReg .x9 (signExtend12 (BitVec.ofNat 12 (40*k))+base)).setPC (pcAt 6)) 1 1 at e
    simpa only [t,workAddr,BitVec.add_comm (signExtend12 (BitVec.ofNat 12 (40*k))) base] using e
  obtain ⟨_,v6,f6,m6⟩ := reg_write_spec (s:=s5) (rd:=.x9) (v:=workAddr base (40*k)) (p:=pcAt 6) (by decide)
  refine ⟨t,e1.thenDo e2 |>.thenDo e3 |>.thenDo e4 |>.thenDo e5 |>.thenDo e6,rfl,?_,?_,?_,v6,?_,?_⟩
  · rw [f6 .x8 (by decide),f5 .x8 (by decide),f4 .x8 (by decide),f3 .x8 (by decide),f2 .x8 (by decide),v1]
  · rw [f6 .x13 (by decide),f5 .x13 (by decide),f4 .x13 (by decide),f3 .x13 (by decide),v2]
  · rw [f6 .x14 (by decide),f5 .x14 (by decide),f4 .x14 (by decide),v3]
  · intro r hr
    simp only [preambleClobber,List.mem_cons,List.mem_nil_iff,or_false,not_or] at hr
    rw [f6 r hr.2.2.1,f5 r hr.2.2.1,f4 r hr.1,f3 r hr.2.2.2.2,f2 r hr.2.2.2.1,f1 r hr.2.1]
  · exact MFrame.empty (fun a => (m6 a).trans ((m5 a).trans ((m4 a).trans ((m3 a).trans ((m2 a).trans (m1 a))))))

def colSetupClobber : List Reg := [.x6,.x7,.x16,.x17]

/-- Instructions 6–9, which reset copy pointers and accumulator at each
    column boundary. -/
theorem copy_col_setup {regions : MemoryRegions} {s : State} {base src dest : Word} {k : Nat}
    (pc : s.pc=pcAt 6) (h14 : s.getReg .x14=src)
    (h8 : s.getReg .x8=dest) (h12 : s.getReg .x12=BitVec.ofNat 64 k) :
    ∃ t, GuardedRuns regions s t 4 4 ∧ t.pc=pcAt 10 ∧
      t.getReg .x6=src ∧ t.getReg .x7=dest ∧ t.getReg .x16=BitVec.ofNat 64 k ∧
      t.getReg .x17=0#64 ∧ RFrame s t colSetupClobber ∧ MFrame s t base [] := by
  let s1 := (s.setReg .x6 src).setPC (pcAt 7)
  have e1 : GuardedRuns regions s s1 1 1 := step_mv (idx:=6) (by decide) pc rfl h14
  obtain ⟨_,v1,f1,m1⟩ := reg_write_spec (s:=s) (rd:=.x6) (v:=src) (p:=pcAt 7) (by decide)
  let s2 := (s1.setReg .x7 dest).setPC (pcAt 8)
  have e2 : GuardedRuns regions s1 s2 1 1 := step_mv (idx:=7) (by decide) rfl rfl ((f1 .x8 (by decide)).trans h8)
  obtain ⟨_,v2,f2,m2⟩ := reg_write_spec (s:=s1) (rd:=.x7) (v:=dest) (p:=pcAt 8) (by decide)
  let s3 := (s2.setReg .x17 0#64).setPC (pcAt 9)
  have e3 : GuardedRuns regions s2 s3 1 1 := step_mv (idx:=8) (by decide) rfl rfl (getReg_x0_eq _)
  obtain ⟨_,v3,f3,m3⟩ := reg_write_spec (s:=s2) (rd:=.x17) (v:=0#64) (p:=pcAt 9) (by decide)
  let t := (s3.setReg .x16 (BitVec.ofNat 64 k)).setPC (pcAt 10)
  have e4 : GuardedRuns regions s3 t 1 1 := step_mv (idx:=9) (by decide) rfl rfl ((f3 .x12 (by decide)).trans ((f2 .x12 (by decide)).trans ((f1 .x12 (by decide)).trans h12)))
  obtain ⟨_,v4,f4,m4⟩ := reg_write_spec (s:=s3) (rd:=.x16) (v:=BitVec.ofNat 64 k) (p:=pcAt 10) (by decide)
  refine ⟨t,e1.thenDo e2 |>.thenDo e3 |>.thenDo e4,rfl,?_,?_,v4,?_,?_,?_⟩
  · exact (f4 .x6 (by decide)).trans ((f3 .x6 (by decide)).trans ((f2 .x6 (by decide)).trans v1))
  · exact (f4 .x7 (by decide)).trans ((f3 .x7 (by decide)).trans v2)
  · exact (f4 .x17 (by decide)).trans v3
  · intro r hr
    simp only [colSetupClobber,List.mem_cons,List.mem_nil_iff,or_false,not_or] at hr
    rw [f4 r hr.2.2.1,f3 r hr.2.2.2,f2 r hr.2.1,f1 r hr.1]
  · exact MFrame.empty (fun a => (m4 a).trans ((m3 a).trans ((m2 a).trans (m1 a))))

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.copy_preamble
#print axioms HermiteSVP.Rank4Research.copy_col_setup
