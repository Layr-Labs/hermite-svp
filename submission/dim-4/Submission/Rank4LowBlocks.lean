import Submission.Rank4CandidateMath
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def LowTargetOffset (o : Nat) : Prop := o=40 ∨ o=80

theorem low_target_offset_bounds {o : Nat} (h : LowTargetOffset o) : 40≤o ∧ o≤80 ∧ o%8=0 := by
  rcases h with rfl|rfl <;> decide

theorem step_low_ld {regions : MemoryRegions} {s : State} {base : Word} {idx o off : Nat} {rd : Reg}
    (hidx : idx<755) (hpc : s.pc = pcAt idx) (ht : s.getReg .x8 = workAddr base o)
    (safe : ScratchSafe regions base) (hal : (o+off)%8=0) (hhi : o+off<464)
    (hexp : expectedInstr idx = some (.base (.LD rd .x8 (BitVec.ofNat 12 off)))) :
    GuardedRuns regions s ((s.setReg rd (workWord s base (o+off))).setPC (pcAt (idx+1))) 1 1 := by
  have ⟨ac,pe,_⟩ := scratch_permits safe (off := o+off) (by omega) (by omega)
  exact step_ld hidx hpc hexp (addr := workAddr base (o+off)) (by rw [ht,← workAddr_shift base o off (by omega)]; rfl) pe ac

theorem step_low_sd {regions : MemoryRegions} {s : State} {base : Word} {idx o off : Nat} {rs : Reg}
    (hidx : idx<755) (hpc : s.pc = pcAt idx) (ht : s.getReg .x8 = workAddr base o)
    (safe : ScratchSafe regions base) (hal : (o+off)%8=0) (hhi : o+off<464)
    (hexp : expectedInstr idx = some (.base (.SD .x8 rs (BitVec.ofNat 12 off)))) :
    GuardedRuns regions s ((s.setMem (workAddr base (o+off)) (s.getReg rs)).setPC (pcAt (idx+1))) 1 1 := by
  have ⟨ac,_,pe⟩ := scratch_permits safe (off := o+off) (by omega) (by omega)
  exact step_sd hidx hpc hexp (addr := workAddr base (o+off)) (by rw [ht,← workAddr_shift base o off (by omega)]; rfl) pe ac


/-- Exact execution of instructions 156 through 171. -/
theorem cvp1_dot_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 156) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) (ht : s.getReg .x8 = workAddr base 40) :
    ∃ t, GuardedRuns regions s t 16 20 ∧ t.pc = pcAt 172 ∧
      t.getReg .x28 = (((((workWord s base 0) * (workWord s base 40)) + ((workWord s base 8) * (workWord s base 48))) + ((workWord s base 16) * (workWord s base 56))) + ((workWord s base 24) * (workWord s base 64))) ∧
      t.getReg .x27 = ((s.getReg .x18) + signExtend12 (0 : BitVec 12)) ∧
      RFrame s t [.x30,.x31,.x28,.x27] ∧ MFrame s t base [] := by
  let s1 := (s.setReg .x30 (workWord s base 0)).setPC (pcAt 157)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (off := 0) (s := s) (idx := 156) (rd := .x30) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x30) (v := workWord s base 0) (p := pcAt 157) (by decide)
  have v1 : s1.getReg .x30 = (workWord s base 0) := raw1.trans rfl
  let s2 := (s1.setReg .x31 (workWord s1 base 40)).setPC (pcAt 158)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_low_ld (o := 40) (off := 0) (s := s1) (idx := 157) (rd := .x31) (by decide) p1 ((f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p2,raw2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x31) (v := workWord s1 base 40) (p := pcAt 158) (by decide)
  have v2 : s2.getReg .x31 = (workWord s base 40) := raw2.trans ((m1 (workAddr base 40)))
  let s3 := (s2.setReg .x28 ((workWord s base 0) * (workWord s base 40))).setPC (pcAt 159)
  have run3 : GuardedRuns regions s2 s3 1 2 := step_mul (s := s2) (idx := 158) (rd := .x28) (rs1 := .x30) (rs2 := .x31) (by decide) p2 rfl ((f2 .x30 (by decide)) |>.trans v1) v2
  have ⟨p3,v3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x28) (v := ((workWord s base 0) * (workWord s base 40))) (p := pcAt 159) (by decide)
  let s4 := (s3.setReg .x30 (workWord s3 base 8)).setPC (pcAt 160)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_work_ld (off := 8) (s := s3) (idx := 159) (rd := .x30) (by decide) p3 ((f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p4,raw4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x30) (v := workWord s3 base 8) (p := pcAt 160) (by decide)
  have v4 : s4.getReg .x30 = (workWord s base 8) := raw4.trans ((m3 (workAddr base 8)) |>.trans (m2 (workAddr base 8)) |>.trans (m1 (workAddr base 8)))
  let s5 := (s4.setReg .x31 (workWord s4 base 48)).setPC (pcAt 161)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_low_ld (o := 40) (off := 8) (s := s4) (idx := 160) (rd := .x31) (by decide) p4 ((f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p5,raw5,f5,m5⟩ := reg_write_spec (s := s4) (rd := .x31) (v := workWord s4 base 48) (p := pcAt 161) (by decide)
  have v5 : s5.getReg .x31 = (workWord s base 48) := raw5.trans ((m4 (workAddr base 48)) |>.trans (m3 (workAddr base 48)) |>.trans (m2 (workAddr base 48)) |>.trans (m1 (workAddr base 48)))
  let s6 := (s5.setReg .x30 ((workWord s base 8) * (workWord s base 48))).setPC (pcAt 162)
  have run6 : GuardedRuns regions s5 s6 1 2 := step_mul (s := s5) (idx := 161) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p5 rfl ((f5 .x30 (by decide)) |>.trans v4) v5
  have ⟨p6,v6,f6,m6⟩ := reg_write_spec (s := s5) (rd := .x30) (v := ((workWord s base 8) * (workWord s base 48))) (p := pcAt 162) (by decide)
  let s7 := (s6.setReg .x28 (((workWord s base 0) * (workWord s base 40)) + ((workWord s base 8) * (workWord s base 48)))).setPC (pcAt 163)
  have run7 : GuardedRuns regions s6 s7 1 1 := step_add (s := s6) (idx := 162) (rd := .x28) (rs1 := .x28) (rs2 := .x30) (by decide) p6 rfl ((f6 .x28 (by decide)) |>.trans (f5 .x28 (by decide)) |>.trans (f4 .x28 (by decide)) |>.trans v3) v6
  have ⟨p7,v7,f7,m7⟩ := reg_write_spec (s := s6) (rd := .x28) (v := (((workWord s base 0) * (workWord s base 40)) + ((workWord s base 8) * (workWord s base 48)))) (p := pcAt 163) (by decide)
  let s8 := (s7.setReg .x30 (workWord s7 base 16)).setPC (pcAt 164)
  have run8 : GuardedRuns regions s7 s8 1 1 := step_work_ld (off := 16) (s := s7) (idx := 163) (rd := .x30) (by decide) p7 ((f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p8,raw8,f8,m8⟩ := reg_write_spec (s := s7) (rd := .x30) (v := workWord s7 base 16) (p := pcAt 164) (by decide)
  have v8 : s8.getReg .x30 = (workWord s base 16) := raw8.trans ((m7 (workAddr base 16)) |>.trans (m6 (workAddr base 16)) |>.trans (m5 (workAddr base 16)) |>.trans (m4 (workAddr base 16)) |>.trans (m3 (workAddr base 16)) |>.trans (m2 (workAddr base 16)) |>.trans (m1 (workAddr base 16)))
  let s9 := (s8.setReg .x31 (workWord s8 base 56)).setPC (pcAt 165)
  have run9 : GuardedRuns regions s8 s9 1 1 := step_low_ld (o := 40) (off := 16) (s := s8) (idx := 164) (rd := .x31) (by decide) p8 ((f8 .x8 (by decide)) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p9,raw9,f9,m9⟩ := reg_write_spec (s := s8) (rd := .x31) (v := workWord s8 base 56) (p := pcAt 165) (by decide)
  have v9 : s9.getReg .x31 = (workWord s base 56) := raw9.trans ((m8 (workAddr base 56)) |>.trans (m7 (workAddr base 56)) |>.trans (m6 (workAddr base 56)) |>.trans (m5 (workAddr base 56)) |>.trans (m4 (workAddr base 56)) |>.trans (m3 (workAddr base 56)) |>.trans (m2 (workAddr base 56)) |>.trans (m1 (workAddr base 56)))
  let s10 := (s9.setReg .x30 ((workWord s base 16) * (workWord s base 56))).setPC (pcAt 166)
  have run10 : GuardedRuns regions s9 s10 1 2 := step_mul (s := s9) (idx := 165) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p9 rfl ((f9 .x30 (by decide)) |>.trans v8) v9
  have ⟨p10,v10,f10,m10⟩ := reg_write_spec (s := s9) (rd := .x30) (v := ((workWord s base 16) * (workWord s base 56))) (p := pcAt 166) (by decide)
  let s11 := (s10.setReg .x28 ((((workWord s base 0) * (workWord s base 40)) + ((workWord s base 8) * (workWord s base 48))) + ((workWord s base 16) * (workWord s base 56)))).setPC (pcAt 167)
  have run11 : GuardedRuns regions s10 s11 1 1 := step_add (s := s10) (idx := 166) (rd := .x28) (rs1 := .x28) (rs2 := .x30) (by decide) p10 rfl ((f10 .x28 (by decide)) |>.trans (f9 .x28 (by decide)) |>.trans (f8 .x28 (by decide)) |>.trans v7) v10
  have ⟨p11,v11,f11,m11⟩ := reg_write_spec (s := s10) (rd := .x28) (v := ((((workWord s base 0) * (workWord s base 40)) + ((workWord s base 8) * (workWord s base 48))) + ((workWord s base 16) * (workWord s base 56)))) (p := pcAt 167) (by decide)
  let s12 := (s11.setReg .x30 (workWord s11 base 24)).setPC (pcAt 168)
  have run12 : GuardedRuns regions s11 s12 1 1 := step_work_ld (off := 24) (s := s11) (idx := 167) (rd := .x30) (by decide) p11 ((f11 .x15 (by decide)) |>.trans (f10 .x15 (by decide)) |>.trans (f9 .x15 (by decide)) |>.trans (f8 .x15 (by decide)) |>.trans (f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p12,raw12,f12,m12⟩ := reg_write_spec (s := s11) (rd := .x30) (v := workWord s11 base 24) (p := pcAt 168) (by decide)
  have v12 : s12.getReg .x30 = (workWord s base 24) := raw12.trans ((m11 (workAddr base 24)) |>.trans (m10 (workAddr base 24)) |>.trans (m9 (workAddr base 24)) |>.trans (m8 (workAddr base 24)) |>.trans (m7 (workAddr base 24)) |>.trans (m6 (workAddr base 24)) |>.trans (m5 (workAddr base 24)) |>.trans (m4 (workAddr base 24)) |>.trans (m3 (workAddr base 24)) |>.trans (m2 (workAddr base 24)) |>.trans (m1 (workAddr base 24)))
  let s13 := (s12.setReg .x31 (workWord s12 base 64)).setPC (pcAt 169)
  have run13 : GuardedRuns regions s12 s13 1 1 := step_low_ld (o := 40) (off := 24) (s := s12) (idx := 168) (rd := .x31) (by decide) p12 ((f12 .x8 (by decide)) |>.trans (f11 .x8 (by decide)) |>.trans (f10 .x8 (by decide)) |>.trans (f9 .x8 (by decide)) |>.trans (f8 .x8 (by decide)) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p13,raw13,f13,m13⟩ := reg_write_spec (s := s12) (rd := .x31) (v := workWord s12 base 64) (p := pcAt 169) (by decide)
  have v13 : s13.getReg .x31 = (workWord s base 64) := raw13.trans ((m12 (workAddr base 64)) |>.trans (m11 (workAddr base 64)) |>.trans (m10 (workAddr base 64)) |>.trans (m9 (workAddr base 64)) |>.trans (m8 (workAddr base 64)) |>.trans (m7 (workAddr base 64)) |>.trans (m6 (workAddr base 64)) |>.trans (m5 (workAddr base 64)) |>.trans (m4 (workAddr base 64)) |>.trans (m3 (workAddr base 64)) |>.trans (m2 (workAddr base 64)) |>.trans (m1 (workAddr base 64)))
  let s14 := (s13.setReg .x30 ((workWord s base 24) * (workWord s base 64))).setPC (pcAt 170)
  have run14 : GuardedRuns regions s13 s14 1 2 := step_mul (s := s13) (idx := 169) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p13 rfl ((f13 .x30 (by decide)) |>.trans v12) v13
  have ⟨p14,v14,f14,m14⟩ := reg_write_spec (s := s13) (rd := .x30) (v := ((workWord s base 24) * (workWord s base 64))) (p := pcAt 170) (by decide)
  let s15 := (s14.setReg .x28 (((((workWord s base 0) * (workWord s base 40)) + ((workWord s base 8) * (workWord s base 48))) + ((workWord s base 16) * (workWord s base 56))) + ((workWord s base 24) * (workWord s base 64)))).setPC (pcAt 171)
  have run15 : GuardedRuns regions s14 s15 1 1 := step_add (s := s14) (idx := 170) (rd := .x28) (rs1 := .x28) (rs2 := .x30) (by decide) p14 rfl ((f14 .x28 (by decide)) |>.trans (f13 .x28 (by decide)) |>.trans (f12 .x28 (by decide)) |>.trans v11) v14
  have ⟨p15,v15,f15,m15⟩ := reg_write_spec (s := s14) (rd := .x28) (v := (((((workWord s base 0) * (workWord s base 40)) + ((workWord s base 8) * (workWord s base 48))) + ((workWord s base 16) * (workWord s base 56))) + ((workWord s base 24) * (workWord s base 64)))) (p := pcAt 171) (by decide)
  let s16 := (s15.setReg .x27 ((s.getReg .x18) + signExtend12 (0 : BitVec 12))).setPC (pcAt 172)
  have run16 : GuardedRuns regions s15 s16 1 1 := step_addi (s := s15) (idx := 171) (rd := .x27) (rs1 := .x18) (imm := (0 : BitVec 12)) (by decide) p15 rfl ((f15 .x18 (by decide)) |>.trans (f14 .x18 (by decide)) |>.trans (f13 .x18 (by decide)) |>.trans (f12 .x18 (by decide)) |>.trans (f11 .x18 (by decide)) |>.trans (f10 .x18 (by decide)) |>.trans (f9 .x18 (by decide)) |>.trans (f8 .x18 (by decide)) |>.trans (f7 .x18 (by decide)) |>.trans (f6 .x18 (by decide)) |>.trans (f5 .x18 (by decide)) |>.trans (f4 .x18 (by decide)) |>.trans (f3 .x18 (by decide)) |>.trans (f2 .x18 (by decide)) |>.trans (f1 .x18 (by decide)) |>.trans rfl)
  have ⟨p16,v16,f16,m16⟩ := reg_write_spec (s := s15) (rd := .x27) (v := ((s.getReg .x18) + signExtend12 (0 : BitVec 12))) (p := pcAt 172) (by decide)
  refine ⟨s16,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9 |>.thenDo run10 |>.thenDo run11 |>.thenDo run12 |>.thenDo run13 |>.thenDo run14 |>.thenDo run15 |>.thenDo run16,p16,?_,?_,?_,?_⟩
  · exact ((f16 .x28 (by decide)) |>.trans v15)
  · exact v16
  · intro r hr
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    have h28 : r ≠ .x28 := by intro h; apply hr; simp [h]
    have h27 : r ≠ .x27 := by intro h; apply hr; simp [h]
    exact (f16 r h27) |>.trans (f15 r h28) |>.trans (f14 r h30) |>.trans (f13 r h31) |>.trans (f12 r h30) |>.trans (f11 r h28) |>.trans (f10 r h30) |>.trans (f9 r h31) |>.trans (f8 r h30) |>.trans (f7 r h28) |>.trans (f6 r h30) |>.trans (f5 r h31) |>.trans (f4 r h30) |>.trans (f3 r h28) |>.trans (f2 r h31) |>.trans (f1 r h30)
  · intro a ha
    exact (m16 a) |>.trans (m15 a) |>.trans (m14 a) |>.trans (m13 a) |>.trans (m12 a) |>.trans (m11 a) |>.trans (m10 a) |>.trans (m9 a) |>.trans (m8 a) |>.trans (m7 a) |>.trans (m6 a) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Exact execution of instructions 174 through 181. -/
theorem cvp1_norm_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 174) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) (ht : s.getReg .x8 = workAddr base 40) :
    ∃ t, GuardedRuns regions s t 8 10 ∧ t.pc = pcAt 182 ∧
      t.getReg .x14 = ((s.getReg .x31) + signExtend12 (0 : BitVec 12)) ∧
      workWord t base 72 = ((workWord s base 72) - ((((s.getReg .x28) <<< 1) - (((s.getReg .x31) + signExtend12 (0 : BitVec 12)) * (s.getReg .x18))) * ((s.getReg .x31) + signExtend12 (0 : BitVec 12)))) ∧
      RFrame s t [.x14,.x30,.x28] ∧ MFrame s t base [72] := by
  let s1 := (s.setReg .x14 ((s.getReg .x31) + signExtend12 (0 : BitVec 12))).setPC (pcAt 175)
  have run1 : GuardedRuns regions s s1 1 1 := step_addi (s := s) (idx := 174) (rd := .x14) (rs1 := .x31) (imm := (0 : BitVec 12)) (by decide) hpc rfl rfl
  have ⟨p1,v1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x14) (v := ((s.getReg .x31) + signExtend12 (0 : BitVec 12))) (p := pcAt 175) (by decide)
  let s2 := (s1.setReg .x30 (((s.getReg .x31) + signExtend12 (0 : BitVec 12)) * (s.getReg .x18))).setPC (pcAt 176)
  have run2 : GuardedRuns regions s1 s2 1 2 := step_mul (s := s1) (idx := 175) (rd := .x30) (rs1 := .x14) (rs2 := .x18) (by decide) p1 rfl v1 ((f1 .x18 (by decide)) |>.trans rfl)
  have ⟨p2,v2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x30) (v := (((s.getReg .x31) + signExtend12 (0 : BitVec 12)) * (s.getReg .x18))) (p := pcAt 176) (by decide)
  let s3 := (s2.setReg .x28 ((s.getReg .x28) <<< 1)).setPC (pcAt 177)
  have run3 : GuardedRuns regions s2 s3 1 1 := step_slli (s := s2) (idx := 176) (rd := .x28) (rs1 := .x28) (sh := 1) (by decide) p2 rfl ((f2 .x28 (by decide)) |>.trans (f1 .x28 (by decide)) |>.trans rfl)
  have ⟨p3,v3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x28) (v := ((s.getReg .x28) <<< 1)) (p := pcAt 177) (by decide)
  let s4 := (s3.setReg .x28 (((s.getReg .x28) <<< 1) - (((s.getReg .x31) + signExtend12 (0 : BitVec 12)) * (s.getReg .x18)))).setPC (pcAt 178)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_sub (s := s3) (idx := 177) (rd := .x28) (rs1 := .x28) (rs2 := .x30) (by decide) p3 rfl v3 ((f3 .x30 (by decide)) |>.trans v2)
  have ⟨p4,v4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x28) (v := (((s.getReg .x28) <<< 1) - (((s.getReg .x31) + signExtend12 (0 : BitVec 12)) * (s.getReg .x18)))) (p := pcAt 178) (by decide)
  let s5 := (s4.setReg .x28 ((((s.getReg .x28) <<< 1) - (((s.getReg .x31) + signExtend12 (0 : BitVec 12)) * (s.getReg .x18))) * ((s.getReg .x31) + signExtend12 (0 : BitVec 12)))).setPC (pcAt 179)
  have run5 : GuardedRuns regions s4 s5 1 2 := step_mul (s := s4) (idx := 178) (rd := .x28) (rs1 := .x28) (rs2 := .x14) (by decide) p4 rfl v4 ((f4 .x14 (by decide)) |>.trans (f3 .x14 (by decide)) |>.trans (f2 .x14 (by decide)) |>.trans v1)
  have ⟨p5,v5,f5,m5⟩ := reg_write_spec (s := s4) (rd := .x28) (v := ((((s.getReg .x28) <<< 1) - (((s.getReg .x31) + signExtend12 (0 : BitVec 12)) * (s.getReg .x18))) * ((s.getReg .x31) + signExtend12 (0 : BitVec 12)))) (p := pcAt 179) (by decide)
  let s6 := (s5.setReg .x30 (workWord s5 base 72)).setPC (pcAt 180)
  have run6 : GuardedRuns regions s5 s6 1 1 := step_low_ld (o := 40) (off := 32) (s := s5) (idx := 179) (rd := .x30) (by decide) p5 ((f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p6,raw6,f6,m6⟩ := reg_write_spec (s := s5) (rd := .x30) (v := workWord s5 base 72) (p := pcAt 180) (by decide)
  have v6 : s6.getReg .x30 = (workWord s base 72) := raw6.trans ((m5 (workAddr base 72)) |>.trans (m4 (workAddr base 72)) |>.trans (m3 (workAddr base 72)) |>.trans (m2 (workAddr base 72)) |>.trans (m1 (workAddr base 72)))
  let s7 := (s6.setReg .x30 ((workWord s base 72) - ((((s.getReg .x28) <<< 1) - (((s.getReg .x31) + signExtend12 (0 : BitVec 12)) * (s.getReg .x18))) * ((s.getReg .x31) + signExtend12 (0 : BitVec 12))))).setPC (pcAt 181)
  have run7 : GuardedRuns regions s6 s7 1 1 := step_sub (s := s6) (idx := 180) (rd := .x30) (rs1 := .x30) (rs2 := .x28) (by decide) p6 rfl v6 ((f6 .x28 (by decide)) |>.trans v5)
  have ⟨p7,v7,f7,m7⟩ := reg_write_spec (s := s6) (rd := .x30) (v := ((workWord s base 72) - ((((s.getReg .x28) <<< 1) - (((s.getReg .x31) + signExtend12 (0 : BitVec 12)) * (s.getReg .x18))) * ((s.getReg .x31) + signExtend12 (0 : BitVec 12))))) (p := pcAt 181) (by decide)
  let s8 := (s7.setMem (workAddr base 72) (s7.getReg .x30)).setPC (pcAt 182)
  have run8 : GuardedRuns regions s7 s8 1 1 := step_low_sd (o := 40) (off := 32) (s := s7) (idx := 181) (rs := .x30) (by decide) p7 ((f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p8,f8,v8,m8⟩ := mem_write_spec (s := s7) (addr := workAddr base 72) (v := s7.getReg .x30) (p := pcAt 182)
  have stored8 : workWord s8 base 72 = ((workWord s base 72) - ((((s.getReg .x28) <<< 1) - (((s.getReg .x31) + signExtend12 (0 : BitVec 12)) * (s.getReg .x18))) * ((s.getReg .x31) + signExtend12 (0 : BitVec 12)))) := v8.trans (v7)
  refine ⟨s8,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8,p8,?_,?_,?_,?_⟩
  · exact ((f8 .x14) |>.trans (f7 .x14 (by decide)) |>.trans (f6 .x14 (by decide)) |>.trans (f5 .x14 (by decide)) |>.trans (f4 .x14 (by decide)) |>.trans (f3 .x14 (by decide)) |>.trans (f2 .x14 (by decide)) |>.trans v1)
  · exact (stored8)
  · intro r hr
    have h14 : r ≠ .x14 := by intro h; apply hr; simp [h]
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h28 : r ≠ .x28 := by intro h; apply hr; simp [h]
    exact (f8 r) |>.trans (f7 r h30) |>.trans (f6 r h30) |>.trans (f5 r h28) |>.trans (f4 r h28) |>.trans (f3 r h28) |>.trans (f2 r h30) |>.trans (f1 r h14)
  · intro a ha
    exact (m8 a (ha 72 (by simp))) |>.trans (m7 a) |>.trans (m6 a) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Exact execution of instructions 182 through 186. -/
theorem cvp1_coord_0_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 182) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) (ht : s.getReg .x8 = workAddr base 40) :
    ∃ t, GuardedRuns regions s t 5 6 ∧ t.pc = pcAt 187 ∧
      workWord t base 40 = ((workWord s base 40) - ((workWord s base 0) * (s.getReg .x14))) ∧
      RFrame s t [.x30,.x31] ∧ MFrame s t base [40] := by
  let s1 := (s.setReg .x30 (workWord s base 0)).setPC (pcAt 183)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (off := 0) (s := s) (idx := 182) (rd := .x30) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x30) (v := workWord s base 0) (p := pcAt 183) (by decide)
  have v1 : s1.getReg .x30 = (workWord s base 0) := raw1.trans rfl
  let s2 := (s1.setReg .x30 ((workWord s base 0) * (s.getReg .x14))).setPC (pcAt 184)
  have run2 : GuardedRuns regions s1 s2 1 2 := step_mul (s := s1) (idx := 183) (rd := .x30) (rs1 := .x30) (rs2 := .x14) (by decide) p1 rfl v1 ((f1 .x14 (by decide)) |>.trans rfl)
  have ⟨p2,v2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x30) (v := ((workWord s base 0) * (s.getReg .x14))) (p := pcAt 184) (by decide)
  let s3 := (s2.setReg .x31 (workWord s2 base 40)).setPC (pcAt 185)
  have run3 : GuardedRuns regions s2 s3 1 1 := step_low_ld (o := 40) (off := 0) (s := s2) (idx := 184) (rd := .x31) (by decide) p2 ((f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p3,raw3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x31) (v := workWord s2 base 40) (p := pcAt 185) (by decide)
  have v3 : s3.getReg .x31 = (workWord s base 40) := raw3.trans ((m2 (workAddr base 40)) |>.trans (m1 (workAddr base 40)))
  let s4 := (s3.setReg .x31 ((workWord s base 40) - ((workWord s base 0) * (s.getReg .x14)))).setPC (pcAt 186)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_sub (s := s3) (idx := 185) (rd := .x31) (rs1 := .x31) (rs2 := .x30) (by decide) p3 rfl v3 ((f3 .x30 (by decide)) |>.trans v2)
  have ⟨p4,v4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x31) (v := ((workWord s base 40) - ((workWord s base 0) * (s.getReg .x14)))) (p := pcAt 186) (by decide)
  let s5 := (s4.setMem (workAddr base 40) (s4.getReg .x31)).setPC (pcAt 187)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_low_sd (o := 40) (off := 0) (s := s4) (idx := 186) (rs := .x31) (by decide) p4 ((f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p5,f5,v5,m5⟩ := mem_write_spec (s := s4) (addr := workAddr base 40) (v := s4.getReg .x31) (p := pcAt 187)
  have stored5 : workWord s5 base 40 = ((workWord s base 40) - ((workWord s base 0) * (s.getReg .x14))) := v5.trans (v4)
  refine ⟨s5,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5,p5,?_,?_,?_⟩
  · exact (stored5)
  · intro r hr
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    exact (f5 r) |>.trans (f4 r h31) |>.trans (f3 r h31) |>.trans (f2 r h30) |>.trans (f1 r h30)
  · intro a ha
    exact (m5 a (ha 40 (by simp))) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Exact execution of instructions 187 through 191. -/
theorem cvp1_coord_1_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 187) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) (ht : s.getReg .x8 = workAddr base 40) :
    ∃ t, GuardedRuns regions s t 5 6 ∧ t.pc = pcAt 192 ∧
      workWord t base 48 = ((workWord s base 48) - ((workWord s base 8) * (s.getReg .x14))) ∧
      RFrame s t [.x30,.x31] ∧ MFrame s t base [48] := by
  let s1 := (s.setReg .x30 (workWord s base 8)).setPC (pcAt 188)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (off := 8) (s := s) (idx := 187) (rd := .x30) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x30) (v := workWord s base 8) (p := pcAt 188) (by decide)
  have v1 : s1.getReg .x30 = (workWord s base 8) := raw1.trans rfl
  let s2 := (s1.setReg .x30 ((workWord s base 8) * (s.getReg .x14))).setPC (pcAt 189)
  have run2 : GuardedRuns regions s1 s2 1 2 := step_mul (s := s1) (idx := 188) (rd := .x30) (rs1 := .x30) (rs2 := .x14) (by decide) p1 rfl v1 ((f1 .x14 (by decide)) |>.trans rfl)
  have ⟨p2,v2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x30) (v := ((workWord s base 8) * (s.getReg .x14))) (p := pcAt 189) (by decide)
  let s3 := (s2.setReg .x31 (workWord s2 base 48)).setPC (pcAt 190)
  have run3 : GuardedRuns regions s2 s3 1 1 := step_low_ld (o := 40) (off := 8) (s := s2) (idx := 189) (rd := .x31) (by decide) p2 ((f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p3,raw3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x31) (v := workWord s2 base 48) (p := pcAt 190) (by decide)
  have v3 : s3.getReg .x31 = (workWord s base 48) := raw3.trans ((m2 (workAddr base 48)) |>.trans (m1 (workAddr base 48)))
  let s4 := (s3.setReg .x31 ((workWord s base 48) - ((workWord s base 8) * (s.getReg .x14)))).setPC (pcAt 191)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_sub (s := s3) (idx := 190) (rd := .x31) (rs1 := .x31) (rs2 := .x30) (by decide) p3 rfl v3 ((f3 .x30 (by decide)) |>.trans v2)
  have ⟨p4,v4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x31) (v := ((workWord s base 48) - ((workWord s base 8) * (s.getReg .x14)))) (p := pcAt 191) (by decide)
  let s5 := (s4.setMem (workAddr base 48) (s4.getReg .x31)).setPC (pcAt 192)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_low_sd (o := 40) (off := 8) (s := s4) (idx := 191) (rs := .x31) (by decide) p4 ((f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p5,f5,v5,m5⟩ := mem_write_spec (s := s4) (addr := workAddr base 48) (v := s4.getReg .x31) (p := pcAt 192)
  have stored5 : workWord s5 base 48 = ((workWord s base 48) - ((workWord s base 8) * (s.getReg .x14))) := v5.trans (v4)
  refine ⟨s5,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5,p5,?_,?_,?_⟩
  · exact (stored5)
  · intro r hr
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    exact (f5 r) |>.trans (f4 r h31) |>.trans (f3 r h31) |>.trans (f2 r h30) |>.trans (f1 r h30)
  · intro a ha
    exact (m5 a (ha 48 (by simp))) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Exact execution of instructions 192 through 196. -/
theorem cvp1_coord_2_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 192) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) (ht : s.getReg .x8 = workAddr base 40) :
    ∃ t, GuardedRuns regions s t 5 6 ∧ t.pc = pcAt 197 ∧
      workWord t base 56 = ((workWord s base 56) - ((workWord s base 16) * (s.getReg .x14))) ∧
      RFrame s t [.x30,.x31] ∧ MFrame s t base [56] := by
  let s1 := (s.setReg .x30 (workWord s base 16)).setPC (pcAt 193)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (off := 16) (s := s) (idx := 192) (rd := .x30) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x30) (v := workWord s base 16) (p := pcAt 193) (by decide)
  have v1 : s1.getReg .x30 = (workWord s base 16) := raw1.trans rfl
  let s2 := (s1.setReg .x30 ((workWord s base 16) * (s.getReg .x14))).setPC (pcAt 194)
  have run2 : GuardedRuns regions s1 s2 1 2 := step_mul (s := s1) (idx := 193) (rd := .x30) (rs1 := .x30) (rs2 := .x14) (by decide) p1 rfl v1 ((f1 .x14 (by decide)) |>.trans rfl)
  have ⟨p2,v2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x30) (v := ((workWord s base 16) * (s.getReg .x14))) (p := pcAt 194) (by decide)
  let s3 := (s2.setReg .x31 (workWord s2 base 56)).setPC (pcAt 195)
  have run3 : GuardedRuns regions s2 s3 1 1 := step_low_ld (o := 40) (off := 16) (s := s2) (idx := 194) (rd := .x31) (by decide) p2 ((f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p3,raw3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x31) (v := workWord s2 base 56) (p := pcAt 195) (by decide)
  have v3 : s3.getReg .x31 = (workWord s base 56) := raw3.trans ((m2 (workAddr base 56)) |>.trans (m1 (workAddr base 56)))
  let s4 := (s3.setReg .x31 ((workWord s base 56) - ((workWord s base 16) * (s.getReg .x14)))).setPC (pcAt 196)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_sub (s := s3) (idx := 195) (rd := .x31) (rs1 := .x31) (rs2 := .x30) (by decide) p3 rfl v3 ((f3 .x30 (by decide)) |>.trans v2)
  have ⟨p4,v4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x31) (v := ((workWord s base 56) - ((workWord s base 16) * (s.getReg .x14)))) (p := pcAt 196) (by decide)
  let s5 := (s4.setMem (workAddr base 56) (s4.getReg .x31)).setPC (pcAt 197)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_low_sd (o := 40) (off := 16) (s := s4) (idx := 196) (rs := .x31) (by decide) p4 ((f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p5,f5,v5,m5⟩ := mem_write_spec (s := s4) (addr := workAddr base 56) (v := s4.getReg .x31) (p := pcAt 197)
  have stored5 : workWord s5 base 56 = ((workWord s base 56) - ((workWord s base 16) * (s.getReg .x14))) := v5.trans (v4)
  refine ⟨s5,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5,p5,?_,?_,?_⟩
  · exact (stored5)
  · intro r hr
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    exact (f5 r) |>.trans (f4 r h31) |>.trans (f3 r h31) |>.trans (f2 r h30) |>.trans (f1 r h30)
  · intro a ha
    exact (m5 a (ha 56 (by simp))) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Exact execution of instructions 197 through 201. -/
theorem cvp1_coord_3_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 197) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) (ht : s.getReg .x8 = workAddr base 40) :
    ∃ t, GuardedRuns regions s t 5 6 ∧ t.pc = pcAt 202 ∧
      workWord t base 64 = ((workWord s base 64) - ((workWord s base 24) * (s.getReg .x14))) ∧
      RFrame s t [.x30,.x31] ∧ MFrame s t base [64] := by
  let s1 := (s.setReg .x30 (workWord s base 24)).setPC (pcAt 198)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (off := 24) (s := s) (idx := 197) (rd := .x30) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x30) (v := workWord s base 24) (p := pcAt 198) (by decide)
  have v1 : s1.getReg .x30 = (workWord s base 24) := raw1.trans rfl
  let s2 := (s1.setReg .x30 ((workWord s base 24) * (s.getReg .x14))).setPC (pcAt 199)
  have run2 : GuardedRuns regions s1 s2 1 2 := step_mul (s := s1) (idx := 198) (rd := .x30) (rs1 := .x30) (rs2 := .x14) (by decide) p1 rfl v1 ((f1 .x14 (by decide)) |>.trans rfl)
  have ⟨p2,v2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x30) (v := ((workWord s base 24) * (s.getReg .x14))) (p := pcAt 199) (by decide)
  let s3 := (s2.setReg .x31 (workWord s2 base 64)).setPC (pcAt 200)
  have run3 : GuardedRuns regions s2 s3 1 1 := step_low_ld (o := 40) (off := 24) (s := s2) (idx := 199) (rd := .x31) (by decide) p2 ((f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p3,raw3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x31) (v := workWord s2 base 64) (p := pcAt 200) (by decide)
  have v3 : s3.getReg .x31 = (workWord s base 64) := raw3.trans ((m2 (workAddr base 64)) |>.trans (m1 (workAddr base 64)))
  let s4 := (s3.setReg .x31 ((workWord s base 64) - ((workWord s base 24) * (s.getReg .x14)))).setPC (pcAt 201)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_sub (s := s3) (idx := 200) (rd := .x31) (rs1 := .x31) (rs2 := .x30) (by decide) p3 rfl v3 ((f3 .x30 (by decide)) |>.trans v2)
  have ⟨p4,v4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x31) (v := ((workWord s base 64) - ((workWord s base 24) * (s.getReg .x14)))) (p := pcAt 201) (by decide)
  let s5 := (s4.setMem (workAddr base 64) (s4.getReg .x31)).setPC (pcAt 202)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_low_sd (o := 40) (off := 24) (s := s4) (idx := 201) (rs := .x31) (by decide) p4 ((f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p5,f5,v5,m5⟩ := mem_write_spec (s := s4) (addr := workAddr base 64) (v := s4.getReg .x31) (p := pcAt 202)
  have stored5 : workWord s5 base 64 = ((workWord s base 64) - ((workWord s base 24) * (s.getReg .x14))) := v5.trans (v4)
  refine ⟨s5,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5,p5,?_,?_,?_⟩
  · exact (stored5)
  · intro r hr
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    exact (f5 r) |>.trans (f4 r h31) |>.trans (f3 r h31) |>.trans (f2 r h30) |>.trans (f1 r h30)
  · intro a ha
    exact (m5 a (ha 64 (by simp))) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Exact execution of instructions 203 through 217. -/
theorem cvp2_dot1_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 203) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) (ht : s.getReg .x8 = workAddr base 80) :
    ∃ t, GuardedRuns regions s t 15 19 ∧ t.pc = pcAt 218 ∧
      t.getReg .x24 = (((((workWord s base 0) * (workWord s base 80)) + ((workWord s base 8) * (workWord s base 88))) + ((workWord s base 16) * (workWord s base 96))) + ((workWord s base 24) * (workWord s base 104))) ∧
      RFrame s t [.x30,.x31,.x24] ∧ MFrame s t base [] := by
  let s1 := (s.setReg .x30 (workWord s base 0)).setPC (pcAt 204)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (off := 0) (s := s) (idx := 203) (rd := .x30) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x30) (v := workWord s base 0) (p := pcAt 204) (by decide)
  have v1 : s1.getReg .x30 = (workWord s base 0) := raw1.trans rfl
  let s2 := (s1.setReg .x31 (workWord s1 base 80)).setPC (pcAt 205)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_low_ld (o := 80) (off := 0) (s := s1) (idx := 204) (rd := .x31) (by decide) p1 ((f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p2,raw2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x31) (v := workWord s1 base 80) (p := pcAt 205) (by decide)
  have v2 : s2.getReg .x31 = (workWord s base 80) := raw2.trans ((m1 (workAddr base 80)))
  let s3 := (s2.setReg .x24 ((workWord s base 0) * (workWord s base 80))).setPC (pcAt 206)
  have run3 : GuardedRuns regions s2 s3 1 2 := step_mul (s := s2) (idx := 205) (rd := .x24) (rs1 := .x30) (rs2 := .x31) (by decide) p2 rfl ((f2 .x30 (by decide)) |>.trans v1) v2
  have ⟨p3,v3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x24) (v := ((workWord s base 0) * (workWord s base 80))) (p := pcAt 206) (by decide)
  let s4 := (s3.setReg .x30 (workWord s3 base 8)).setPC (pcAt 207)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_work_ld (off := 8) (s := s3) (idx := 206) (rd := .x30) (by decide) p3 ((f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p4,raw4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x30) (v := workWord s3 base 8) (p := pcAt 207) (by decide)
  have v4 : s4.getReg .x30 = (workWord s base 8) := raw4.trans ((m3 (workAddr base 8)) |>.trans (m2 (workAddr base 8)) |>.trans (m1 (workAddr base 8)))
  let s5 := (s4.setReg .x31 (workWord s4 base 88)).setPC (pcAt 208)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_low_ld (o := 80) (off := 8) (s := s4) (idx := 207) (rd := .x31) (by decide) p4 ((f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p5,raw5,f5,m5⟩ := reg_write_spec (s := s4) (rd := .x31) (v := workWord s4 base 88) (p := pcAt 208) (by decide)
  have v5 : s5.getReg .x31 = (workWord s base 88) := raw5.trans ((m4 (workAddr base 88)) |>.trans (m3 (workAddr base 88)) |>.trans (m2 (workAddr base 88)) |>.trans (m1 (workAddr base 88)))
  let s6 := (s5.setReg .x30 ((workWord s base 8) * (workWord s base 88))).setPC (pcAt 209)
  have run6 : GuardedRuns regions s5 s6 1 2 := step_mul (s := s5) (idx := 208) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p5 rfl ((f5 .x30 (by decide)) |>.trans v4) v5
  have ⟨p6,v6,f6,m6⟩ := reg_write_spec (s := s5) (rd := .x30) (v := ((workWord s base 8) * (workWord s base 88))) (p := pcAt 209) (by decide)
  let s7 := (s6.setReg .x24 (((workWord s base 0) * (workWord s base 80)) + ((workWord s base 8) * (workWord s base 88)))).setPC (pcAt 210)
  have run7 : GuardedRuns regions s6 s7 1 1 := step_add (s := s6) (idx := 209) (rd := .x24) (rs1 := .x24) (rs2 := .x30) (by decide) p6 rfl ((f6 .x24 (by decide)) |>.trans (f5 .x24 (by decide)) |>.trans (f4 .x24 (by decide)) |>.trans v3) v6
  have ⟨p7,v7,f7,m7⟩ := reg_write_spec (s := s6) (rd := .x24) (v := (((workWord s base 0) * (workWord s base 80)) + ((workWord s base 8) * (workWord s base 88)))) (p := pcAt 210) (by decide)
  let s8 := (s7.setReg .x30 (workWord s7 base 16)).setPC (pcAt 211)
  have run8 : GuardedRuns regions s7 s8 1 1 := step_work_ld (off := 16) (s := s7) (idx := 210) (rd := .x30) (by decide) p7 ((f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p8,raw8,f8,m8⟩ := reg_write_spec (s := s7) (rd := .x30) (v := workWord s7 base 16) (p := pcAt 211) (by decide)
  have v8 : s8.getReg .x30 = (workWord s base 16) := raw8.trans ((m7 (workAddr base 16)) |>.trans (m6 (workAddr base 16)) |>.trans (m5 (workAddr base 16)) |>.trans (m4 (workAddr base 16)) |>.trans (m3 (workAddr base 16)) |>.trans (m2 (workAddr base 16)) |>.trans (m1 (workAddr base 16)))
  let s9 := (s8.setReg .x31 (workWord s8 base 96)).setPC (pcAt 212)
  have run9 : GuardedRuns regions s8 s9 1 1 := step_low_ld (o := 80) (off := 16) (s := s8) (idx := 211) (rd := .x31) (by decide) p8 ((f8 .x8 (by decide)) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p9,raw9,f9,m9⟩ := reg_write_spec (s := s8) (rd := .x31) (v := workWord s8 base 96) (p := pcAt 212) (by decide)
  have v9 : s9.getReg .x31 = (workWord s base 96) := raw9.trans ((m8 (workAddr base 96)) |>.trans (m7 (workAddr base 96)) |>.trans (m6 (workAddr base 96)) |>.trans (m5 (workAddr base 96)) |>.trans (m4 (workAddr base 96)) |>.trans (m3 (workAddr base 96)) |>.trans (m2 (workAddr base 96)) |>.trans (m1 (workAddr base 96)))
  let s10 := (s9.setReg .x30 ((workWord s base 16) * (workWord s base 96))).setPC (pcAt 213)
  have run10 : GuardedRuns regions s9 s10 1 2 := step_mul (s := s9) (idx := 212) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p9 rfl ((f9 .x30 (by decide)) |>.trans v8) v9
  have ⟨p10,v10,f10,m10⟩ := reg_write_spec (s := s9) (rd := .x30) (v := ((workWord s base 16) * (workWord s base 96))) (p := pcAt 213) (by decide)
  let s11 := (s10.setReg .x24 ((((workWord s base 0) * (workWord s base 80)) + ((workWord s base 8) * (workWord s base 88))) + ((workWord s base 16) * (workWord s base 96)))).setPC (pcAt 214)
  have run11 : GuardedRuns regions s10 s11 1 1 := step_add (s := s10) (idx := 213) (rd := .x24) (rs1 := .x24) (rs2 := .x30) (by decide) p10 rfl ((f10 .x24 (by decide)) |>.trans (f9 .x24 (by decide)) |>.trans (f8 .x24 (by decide)) |>.trans v7) v10
  have ⟨p11,v11,f11,m11⟩ := reg_write_spec (s := s10) (rd := .x24) (v := ((((workWord s base 0) * (workWord s base 80)) + ((workWord s base 8) * (workWord s base 88))) + ((workWord s base 16) * (workWord s base 96)))) (p := pcAt 214) (by decide)
  let s12 := (s11.setReg .x30 (workWord s11 base 24)).setPC (pcAt 215)
  have run12 : GuardedRuns regions s11 s12 1 1 := step_work_ld (off := 24) (s := s11) (idx := 214) (rd := .x30) (by decide) p11 ((f11 .x15 (by decide)) |>.trans (f10 .x15 (by decide)) |>.trans (f9 .x15 (by decide)) |>.trans (f8 .x15 (by decide)) |>.trans (f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p12,raw12,f12,m12⟩ := reg_write_spec (s := s11) (rd := .x30) (v := workWord s11 base 24) (p := pcAt 215) (by decide)
  have v12 : s12.getReg .x30 = (workWord s base 24) := raw12.trans ((m11 (workAddr base 24)) |>.trans (m10 (workAddr base 24)) |>.trans (m9 (workAddr base 24)) |>.trans (m8 (workAddr base 24)) |>.trans (m7 (workAddr base 24)) |>.trans (m6 (workAddr base 24)) |>.trans (m5 (workAddr base 24)) |>.trans (m4 (workAddr base 24)) |>.trans (m3 (workAddr base 24)) |>.trans (m2 (workAddr base 24)) |>.trans (m1 (workAddr base 24)))
  let s13 := (s12.setReg .x31 (workWord s12 base 104)).setPC (pcAt 216)
  have run13 : GuardedRuns regions s12 s13 1 1 := step_low_ld (o := 80) (off := 24) (s := s12) (idx := 215) (rd := .x31) (by decide) p12 ((f12 .x8 (by decide)) |>.trans (f11 .x8 (by decide)) |>.trans (f10 .x8 (by decide)) |>.trans (f9 .x8 (by decide)) |>.trans (f8 .x8 (by decide)) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p13,raw13,f13,m13⟩ := reg_write_spec (s := s12) (rd := .x31) (v := workWord s12 base 104) (p := pcAt 216) (by decide)
  have v13 : s13.getReg .x31 = (workWord s base 104) := raw13.trans ((m12 (workAddr base 104)) |>.trans (m11 (workAddr base 104)) |>.trans (m10 (workAddr base 104)) |>.trans (m9 (workAddr base 104)) |>.trans (m8 (workAddr base 104)) |>.trans (m7 (workAddr base 104)) |>.trans (m6 (workAddr base 104)) |>.trans (m5 (workAddr base 104)) |>.trans (m4 (workAddr base 104)) |>.trans (m3 (workAddr base 104)) |>.trans (m2 (workAddr base 104)) |>.trans (m1 (workAddr base 104)))
  let s14 := (s13.setReg .x30 ((workWord s base 24) * (workWord s base 104))).setPC (pcAt 217)
  have run14 : GuardedRuns regions s13 s14 1 2 := step_mul (s := s13) (idx := 216) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p13 rfl ((f13 .x30 (by decide)) |>.trans v12) v13
  have ⟨p14,v14,f14,m14⟩ := reg_write_spec (s := s13) (rd := .x30) (v := ((workWord s base 24) * (workWord s base 104))) (p := pcAt 217) (by decide)
  let s15 := (s14.setReg .x24 (((((workWord s base 0) * (workWord s base 80)) + ((workWord s base 8) * (workWord s base 88))) + ((workWord s base 16) * (workWord s base 96))) + ((workWord s base 24) * (workWord s base 104)))).setPC (pcAt 218)
  have run15 : GuardedRuns regions s14 s15 1 1 := step_add (s := s14) (idx := 217) (rd := .x24) (rs1 := .x24) (rs2 := .x30) (by decide) p14 rfl ((f14 .x24 (by decide)) |>.trans (f13 .x24 (by decide)) |>.trans (f12 .x24 (by decide)) |>.trans v11) v14
  have ⟨p15,v15,f15,m15⟩ := reg_write_spec (s := s14) (rd := .x24) (v := (((((workWord s base 0) * (workWord s base 80)) + ((workWord s base 8) * (workWord s base 88))) + ((workWord s base 16) * (workWord s base 96))) + ((workWord s base 24) * (workWord s base 104)))) (p := pcAt 218) (by decide)
  refine ⟨s15,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9 |>.thenDo run10 |>.thenDo run11 |>.thenDo run12 |>.thenDo run13 |>.thenDo run14 |>.thenDo run15,p15,?_,?_,?_⟩
  · exact v15
  · intro r hr
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    have h24 : r ≠ .x24 := by intro h; apply hr; simp [h]
    exact (f15 r h24) |>.trans (f14 r h30) |>.trans (f13 r h31) |>.trans (f12 r h30) |>.trans (f11 r h24) |>.trans (f10 r h30) |>.trans (f9 r h31) |>.trans (f8 r h30) |>.trans (f7 r h24) |>.trans (f6 r h30) |>.trans (f5 r h31) |>.trans (f4 r h30) |>.trans (f3 r h24) |>.trans (f2 r h31) |>.trans (f1 r h30)
  · intro a ha
    exact (m15 a) |>.trans (m14 a) |>.trans (m13 a) |>.trans (m12 a) |>.trans (m11 a) |>.trans (m10 a) |>.trans (m9 a) |>.trans (m8 a) |>.trans (m7 a) |>.trans (m6 a) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Exact execution of instructions 218 through 232. -/
theorem cvp2_dot2_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 218) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) (ht : s.getReg .x8 = workAddr base 80) :
    ∃ t, GuardedRuns regions s t 15 19 ∧ t.pc = pcAt 233 ∧
      t.getReg .x25 = (((((workWord s base 40) * (workWord s base 80)) + ((workWord s base 48) * (workWord s base 88))) + ((workWord s base 56) * (workWord s base 96))) + ((workWord s base 64) * (workWord s base 104))) ∧
      RFrame s t [.x30,.x31,.x25] ∧ MFrame s t base [] := by
  let s1 := (s.setReg .x30 (workWord s base 40)).setPC (pcAt 219)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (off := 40) (s := s) (idx := 218) (rd := .x30) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x30) (v := workWord s base 40) (p := pcAt 219) (by decide)
  have v1 : s1.getReg .x30 = (workWord s base 40) := raw1.trans rfl
  let s2 := (s1.setReg .x31 (workWord s1 base 80)).setPC (pcAt 220)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_low_ld (o := 80) (off := 0) (s := s1) (idx := 219) (rd := .x31) (by decide) p1 ((f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p2,raw2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x31) (v := workWord s1 base 80) (p := pcAt 220) (by decide)
  have v2 : s2.getReg .x31 = (workWord s base 80) := raw2.trans ((m1 (workAddr base 80)))
  let s3 := (s2.setReg .x25 ((workWord s base 40) * (workWord s base 80))).setPC (pcAt 221)
  have run3 : GuardedRuns regions s2 s3 1 2 := step_mul (s := s2) (idx := 220) (rd := .x25) (rs1 := .x30) (rs2 := .x31) (by decide) p2 rfl ((f2 .x30 (by decide)) |>.trans v1) v2
  have ⟨p3,v3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x25) (v := ((workWord s base 40) * (workWord s base 80))) (p := pcAt 221) (by decide)
  let s4 := (s3.setReg .x30 (workWord s3 base 48)).setPC (pcAt 222)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_work_ld (off := 48) (s := s3) (idx := 221) (rd := .x30) (by decide) p3 ((f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p4,raw4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x30) (v := workWord s3 base 48) (p := pcAt 222) (by decide)
  have v4 : s4.getReg .x30 = (workWord s base 48) := raw4.trans ((m3 (workAddr base 48)) |>.trans (m2 (workAddr base 48)) |>.trans (m1 (workAddr base 48)))
  let s5 := (s4.setReg .x31 (workWord s4 base 88)).setPC (pcAt 223)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_low_ld (o := 80) (off := 8) (s := s4) (idx := 222) (rd := .x31) (by decide) p4 ((f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p5,raw5,f5,m5⟩ := reg_write_spec (s := s4) (rd := .x31) (v := workWord s4 base 88) (p := pcAt 223) (by decide)
  have v5 : s5.getReg .x31 = (workWord s base 88) := raw5.trans ((m4 (workAddr base 88)) |>.trans (m3 (workAddr base 88)) |>.trans (m2 (workAddr base 88)) |>.trans (m1 (workAddr base 88)))
  let s6 := (s5.setReg .x30 ((workWord s base 48) * (workWord s base 88))).setPC (pcAt 224)
  have run6 : GuardedRuns regions s5 s6 1 2 := step_mul (s := s5) (idx := 223) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p5 rfl ((f5 .x30 (by decide)) |>.trans v4) v5
  have ⟨p6,v6,f6,m6⟩ := reg_write_spec (s := s5) (rd := .x30) (v := ((workWord s base 48) * (workWord s base 88))) (p := pcAt 224) (by decide)
  let s7 := (s6.setReg .x25 (((workWord s base 40) * (workWord s base 80)) + ((workWord s base 48) * (workWord s base 88)))).setPC (pcAt 225)
  have run7 : GuardedRuns regions s6 s7 1 1 := step_add (s := s6) (idx := 224) (rd := .x25) (rs1 := .x25) (rs2 := .x30) (by decide) p6 rfl ((f6 .x25 (by decide)) |>.trans (f5 .x25 (by decide)) |>.trans (f4 .x25 (by decide)) |>.trans v3) v6
  have ⟨p7,v7,f7,m7⟩ := reg_write_spec (s := s6) (rd := .x25) (v := (((workWord s base 40) * (workWord s base 80)) + ((workWord s base 48) * (workWord s base 88)))) (p := pcAt 225) (by decide)
  let s8 := (s7.setReg .x30 (workWord s7 base 56)).setPC (pcAt 226)
  have run8 : GuardedRuns regions s7 s8 1 1 := step_work_ld (off := 56) (s := s7) (idx := 225) (rd := .x30) (by decide) p7 ((f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p8,raw8,f8,m8⟩ := reg_write_spec (s := s7) (rd := .x30) (v := workWord s7 base 56) (p := pcAt 226) (by decide)
  have v8 : s8.getReg .x30 = (workWord s base 56) := raw8.trans ((m7 (workAddr base 56)) |>.trans (m6 (workAddr base 56)) |>.trans (m5 (workAddr base 56)) |>.trans (m4 (workAddr base 56)) |>.trans (m3 (workAddr base 56)) |>.trans (m2 (workAddr base 56)) |>.trans (m1 (workAddr base 56)))
  let s9 := (s8.setReg .x31 (workWord s8 base 96)).setPC (pcAt 227)
  have run9 : GuardedRuns regions s8 s9 1 1 := step_low_ld (o := 80) (off := 16) (s := s8) (idx := 226) (rd := .x31) (by decide) p8 ((f8 .x8 (by decide)) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p9,raw9,f9,m9⟩ := reg_write_spec (s := s8) (rd := .x31) (v := workWord s8 base 96) (p := pcAt 227) (by decide)
  have v9 : s9.getReg .x31 = (workWord s base 96) := raw9.trans ((m8 (workAddr base 96)) |>.trans (m7 (workAddr base 96)) |>.trans (m6 (workAddr base 96)) |>.trans (m5 (workAddr base 96)) |>.trans (m4 (workAddr base 96)) |>.trans (m3 (workAddr base 96)) |>.trans (m2 (workAddr base 96)) |>.trans (m1 (workAddr base 96)))
  let s10 := (s9.setReg .x30 ((workWord s base 56) * (workWord s base 96))).setPC (pcAt 228)
  have run10 : GuardedRuns regions s9 s10 1 2 := step_mul (s := s9) (idx := 227) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p9 rfl ((f9 .x30 (by decide)) |>.trans v8) v9
  have ⟨p10,v10,f10,m10⟩ := reg_write_spec (s := s9) (rd := .x30) (v := ((workWord s base 56) * (workWord s base 96))) (p := pcAt 228) (by decide)
  let s11 := (s10.setReg .x25 ((((workWord s base 40) * (workWord s base 80)) + ((workWord s base 48) * (workWord s base 88))) + ((workWord s base 56) * (workWord s base 96)))).setPC (pcAt 229)
  have run11 : GuardedRuns regions s10 s11 1 1 := step_add (s := s10) (idx := 228) (rd := .x25) (rs1 := .x25) (rs2 := .x30) (by decide) p10 rfl ((f10 .x25 (by decide)) |>.trans (f9 .x25 (by decide)) |>.trans (f8 .x25 (by decide)) |>.trans v7) v10
  have ⟨p11,v11,f11,m11⟩ := reg_write_spec (s := s10) (rd := .x25) (v := ((((workWord s base 40) * (workWord s base 80)) + ((workWord s base 48) * (workWord s base 88))) + ((workWord s base 56) * (workWord s base 96)))) (p := pcAt 229) (by decide)
  let s12 := (s11.setReg .x30 (workWord s11 base 64)).setPC (pcAt 230)
  have run12 : GuardedRuns regions s11 s12 1 1 := step_work_ld (off := 64) (s := s11) (idx := 229) (rd := .x30) (by decide) p11 ((f11 .x15 (by decide)) |>.trans (f10 .x15 (by decide)) |>.trans (f9 .x15 (by decide)) |>.trans (f8 .x15 (by decide)) |>.trans (f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p12,raw12,f12,m12⟩ := reg_write_spec (s := s11) (rd := .x30) (v := workWord s11 base 64) (p := pcAt 230) (by decide)
  have v12 : s12.getReg .x30 = (workWord s base 64) := raw12.trans ((m11 (workAddr base 64)) |>.trans (m10 (workAddr base 64)) |>.trans (m9 (workAddr base 64)) |>.trans (m8 (workAddr base 64)) |>.trans (m7 (workAddr base 64)) |>.trans (m6 (workAddr base 64)) |>.trans (m5 (workAddr base 64)) |>.trans (m4 (workAddr base 64)) |>.trans (m3 (workAddr base 64)) |>.trans (m2 (workAddr base 64)) |>.trans (m1 (workAddr base 64)))
  let s13 := (s12.setReg .x31 (workWord s12 base 104)).setPC (pcAt 231)
  have run13 : GuardedRuns regions s12 s13 1 1 := step_low_ld (o := 80) (off := 24) (s := s12) (idx := 230) (rd := .x31) (by decide) p12 ((f12 .x8 (by decide)) |>.trans (f11 .x8 (by decide)) |>.trans (f10 .x8 (by decide)) |>.trans (f9 .x8 (by decide)) |>.trans (f8 .x8 (by decide)) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p13,raw13,f13,m13⟩ := reg_write_spec (s := s12) (rd := .x31) (v := workWord s12 base 104) (p := pcAt 231) (by decide)
  have v13 : s13.getReg .x31 = (workWord s base 104) := raw13.trans ((m12 (workAddr base 104)) |>.trans (m11 (workAddr base 104)) |>.trans (m10 (workAddr base 104)) |>.trans (m9 (workAddr base 104)) |>.trans (m8 (workAddr base 104)) |>.trans (m7 (workAddr base 104)) |>.trans (m6 (workAddr base 104)) |>.trans (m5 (workAddr base 104)) |>.trans (m4 (workAddr base 104)) |>.trans (m3 (workAddr base 104)) |>.trans (m2 (workAddr base 104)) |>.trans (m1 (workAddr base 104)))
  let s14 := (s13.setReg .x30 ((workWord s base 64) * (workWord s base 104))).setPC (pcAt 232)
  have run14 : GuardedRuns regions s13 s14 1 2 := step_mul (s := s13) (idx := 231) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p13 rfl ((f13 .x30 (by decide)) |>.trans v12) v13
  have ⟨p14,v14,f14,m14⟩ := reg_write_spec (s := s13) (rd := .x30) (v := ((workWord s base 64) * (workWord s base 104))) (p := pcAt 232) (by decide)
  let s15 := (s14.setReg .x25 (((((workWord s base 40) * (workWord s base 80)) + ((workWord s base 48) * (workWord s base 88))) + ((workWord s base 56) * (workWord s base 96))) + ((workWord s base 64) * (workWord s base 104)))).setPC (pcAt 233)
  have run15 : GuardedRuns regions s14 s15 1 1 := step_add (s := s14) (idx := 232) (rd := .x25) (rs1 := .x25) (rs2 := .x30) (by decide) p14 rfl ((f14 .x25 (by decide)) |>.trans (f13 .x25 (by decide)) |>.trans (f12 .x25 (by decide)) |>.trans v11) v14
  have ⟨p15,v15,f15,m15⟩ := reg_write_spec (s := s14) (rd := .x25) (v := (((((workWord s base 40) * (workWord s base 80)) + ((workWord s base 48) * (workWord s base 88))) + ((workWord s base 56) * (workWord s base 96))) + ((workWord s base 64) * (workWord s base 104)))) (p := pcAt 233) (by decide)
  refine ⟨s15,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9 |>.thenDo run10 |>.thenDo run11 |>.thenDo run12 |>.thenDo run13 |>.thenDo run14 |>.thenDo run15,p15,?_,?_,?_⟩
  · exact v15
  · intro r hr
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    have h25 : r ≠ .x25 := by intro h; apply hr; simp [h]
    exact (f15 r h25) |>.trans (f14 r h30) |>.trans (f13 r h31) |>.trans (f12 r h30) |>.trans (f11 r h25) |>.trans (f10 r h30) |>.trans (f9 r h31) |>.trans (f8 r h30) |>.trans (f7 r h25) |>.trans (f6 r h30) |>.trans (f5 r h31) |>.trans (f4 r h30) |>.trans (f3 r h25) |>.trans (f2 r h31) |>.trans (f1 r h30)
  · intro a ha
    exact (m15 a) |>.trans (m14 a) |>.trans (m13 a) |>.trans (m12 a) |>.trans (m11 a) |>.trans (m10 a) |>.trans (m9 a) |>.trans (m8 a) |>.trans (m7 a) |>.trans (m6 a) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Exact execution of instructions 233 through 240. -/
theorem cvp2_project_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 233) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 8 13 ∧ t.pc = pcAt 241 ∧
      t.getReg .x27 = (((s.getReg .x19) <<< 26) - ((rv64_div ((s.getReg .x20) <<< 26) (s.getReg .x18)) * (s.getReg .x20))) ∧
      t.getReg .x28 = (((s.getReg .x25) <<< 26) - ((rv64_div ((s.getReg .x20) <<< 26) (s.getReg .x18)) * (s.getReg .x24))) ∧
      RFrame s t [.x27,.x28,.x30] ∧ MFrame s t base [] := by
  let s1 := (s.setReg .x27 ((s.getReg .x20) <<< 26)).setPC (pcAt 234)
  have run1 : GuardedRuns regions s s1 1 1 := step_slli (s := s) (idx := 233) (rd := .x27) (rs1 := .x20) (sh := 26) (by decide) hpc rfl rfl
  have ⟨p1,v1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x27) (v := ((s.getReg .x20) <<< 26)) (p := pcAt 234) (by decide)
  let s2 := (s1.setReg .x27 (rv64_div ((s.getReg .x20) <<< 26) (s.getReg .x18))).setPC (pcAt 235)
  have run2 : GuardedRuns regions s1 s2 1 4 := step_div (s := s1) (idx := 234) (rd := .x27) (rs1 := .x27) (rs2 := .x18) (by decide) p1 rfl v1 ((f1 .x18 (by decide)) |>.trans rfl)
  have ⟨p2,v2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x27) (v := (rv64_div ((s.getReg .x20) <<< 26) (s.getReg .x18))) (p := pcAt 235) (by decide)
  let s3 := (s2.setReg .x28 ((rv64_div ((s.getReg .x20) <<< 26) (s.getReg .x18)) * (s.getReg .x24))).setPC (pcAt 236)
  have run3 : GuardedRuns regions s2 s3 1 2 := step_mul (s := s2) (idx := 235) (rd := .x28) (rs1 := .x27) (rs2 := .x24) (by decide) p2 rfl v2 ((f2 .x24 (by decide)) |>.trans (f1 .x24 (by decide)) |>.trans rfl)
  have ⟨p3,v3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x28) (v := ((rv64_div ((s.getReg .x20) <<< 26) (s.getReg .x18)) * (s.getReg .x24))) (p := pcAt 236) (by decide)
  let s4 := (s3.setReg .x30 ((s.getReg .x25) <<< 26)).setPC (pcAt 237)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_slli (s := s3) (idx := 236) (rd := .x30) (rs1 := .x25) (sh := 26) (by decide) p3 rfl ((f3 .x25 (by decide)) |>.trans (f2 .x25 (by decide)) |>.trans (f1 .x25 (by decide)) |>.trans rfl)
  have ⟨p4,v4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x30) (v := ((s.getReg .x25) <<< 26)) (p := pcAt 237) (by decide)
  let s5 := (s4.setReg .x28 (((s.getReg .x25) <<< 26) - ((rv64_div ((s.getReg .x20) <<< 26) (s.getReg .x18)) * (s.getReg .x24)))).setPC (pcAt 238)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_sub (s := s4) (idx := 237) (rd := .x28) (rs1 := .x30) (rs2 := .x28) (by decide) p4 rfl v4 ((f4 .x28 (by decide)) |>.trans v3)
  have ⟨p5,v5,f5,m5⟩ := reg_write_spec (s := s4) (rd := .x28) (v := (((s.getReg .x25) <<< 26) - ((rv64_div ((s.getReg .x20) <<< 26) (s.getReg .x18)) * (s.getReg .x24)))) (p := pcAt 238) (by decide)
  let s6 := (s5.setReg .x27 ((rv64_div ((s.getReg .x20) <<< 26) (s.getReg .x18)) * (s.getReg .x20))).setPC (pcAt 239)
  have run6 : GuardedRuns regions s5 s6 1 2 := step_mul (s := s5) (idx := 238) (rd := .x27) (rs1 := .x27) (rs2 := .x20) (by decide) p5 rfl ((f5 .x27 (by decide)) |>.trans (f4 .x27 (by decide)) |>.trans (f3 .x27 (by decide)) |>.trans v2) ((f5 .x20 (by decide)) |>.trans (f4 .x20 (by decide)) |>.trans (f3 .x20 (by decide)) |>.trans (f2 .x20 (by decide)) |>.trans (f1 .x20 (by decide)) |>.trans rfl)
  have ⟨p6,v6,f6,m6⟩ := reg_write_spec (s := s5) (rd := .x27) (v := ((rv64_div ((s.getReg .x20) <<< 26) (s.getReg .x18)) * (s.getReg .x20))) (p := pcAt 239) (by decide)
  let s7 := (s6.setReg .x30 ((s.getReg .x19) <<< 26)).setPC (pcAt 240)
  have run7 : GuardedRuns regions s6 s7 1 1 := step_slli (s := s6) (idx := 239) (rd := .x30) (rs1 := .x19) (sh := 26) (by decide) p6 rfl ((f6 .x19 (by decide)) |>.trans (f5 .x19 (by decide)) |>.trans (f4 .x19 (by decide)) |>.trans (f3 .x19 (by decide)) |>.trans (f2 .x19 (by decide)) |>.trans (f1 .x19 (by decide)) |>.trans rfl)
  have ⟨p7,v7,f7,m7⟩ := reg_write_spec (s := s6) (rd := .x30) (v := ((s.getReg .x19) <<< 26)) (p := pcAt 240) (by decide)
  let s8 := (s7.setReg .x27 (((s.getReg .x19) <<< 26) - ((rv64_div ((s.getReg .x20) <<< 26) (s.getReg .x18)) * (s.getReg .x20)))).setPC (pcAt 241)
  have run8 : GuardedRuns regions s7 s8 1 1 := step_sub (s := s7) (idx := 240) (rd := .x27) (rs1 := .x30) (rs2 := .x27) (by decide) p7 rfl v7 ((f7 .x27 (by decide)) |>.trans v6)
  have ⟨p8,v8,f8,m8⟩ := reg_write_spec (s := s7) (rd := .x27) (v := (((s.getReg .x19) <<< 26) - ((rv64_div ((s.getReg .x20) <<< 26) (s.getReg .x18)) * (s.getReg .x20)))) (p := pcAt 241) (by decide)
  refine ⟨s8,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8,p8,?_,?_,?_,?_⟩
  · exact v8
  · exact ((f8 .x28 (by decide)) |>.trans (f7 .x28 (by decide)) |>.trans (f6 .x28 (by decide)) |>.trans v5)
  · intro r hr
    have h27 : r ≠ .x27 := by intro h; apply hr; simp [h]
    have h28 : r ≠ .x28 := by intro h; apply hr; simp [h]
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    exact (f8 r h27) |>.trans (f7 r h30) |>.trans (f6 r h27) |>.trans (f5 r h28) |>.trans (f4 r h30) |>.trans (f3 r h28) |>.trans (f2 r h27) |>.trans (f1 r h27)
  · intro a ha
    exact (m8 a) |>.trans (m7 a) |>.trans (m6 a) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Exact execution of instructions 242 through 246. -/
theorem cvp2_window_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 242) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 5 5 ∧ t.pc = pcAt 247 ∧
      t.getReg .x26 = ((s.getReg .x31) + signExtend12 (-1 : BitVec 12)) ∧
      t.getReg .x29 = ((s.getReg .x31) + signExtend12 (2 : BitVec 12)) ∧
      t.getReg .x17 = (0#64 + signExtend12 (0 : BitVec 12)) ∧
      t.getReg .x14 = (0#64 + signExtend12 (0 : BitVec 12)) ∧
      t.getReg .x16 = (0#64 + signExtend12 (0 : BitVec 12)) ∧
      RFrame s t [.x26,.x29,.x17,.x14,.x16] ∧ MFrame s t base [] := by
  let s1 := (s.setReg .x26 ((s.getReg .x31) + signExtend12 (-1 : BitVec 12))).setPC (pcAt 243)
  have run1 : GuardedRuns regions s s1 1 1 := step_addi (s := s) (idx := 242) (rd := .x26) (rs1 := .x31) (imm := (-1 : BitVec 12)) (by decide) hpc rfl rfl
  have ⟨p1,v1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x26) (v := ((s.getReg .x31) + signExtend12 (-1 : BitVec 12))) (p := pcAt 243) (by decide)
  let s2 := (s1.setReg .x29 ((s.getReg .x31) + signExtend12 (2 : BitVec 12))).setPC (pcAt 244)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_addi (s := s1) (idx := 243) (rd := .x29) (rs1 := .x31) (imm := (2 : BitVec 12)) (by decide) p1 rfl ((f1 .x31 (by decide)) |>.trans rfl)
  have ⟨p2,v2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x29) (v := ((s.getReg .x31) + signExtend12 (2 : BitVec 12))) (p := pcAt 244) (by decide)
  let s3 := (s2.setReg .x17 (0#64 + signExtend12 (0 : BitVec 12))).setPC (pcAt 245)
  have run3 : GuardedRuns regions s2 s3 1 1 := step_addi (s := s2) (idx := 244) (rd := .x17) (rs1 := .x0) (imm := (0 : BitVec 12)) (by decide) p2 rfl ((f2 .x0 (by decide)) |>.trans (f1 .x0 (by decide)) |>.trans (by simp : s.getReg .x0 = 0#64))
  have ⟨p3,v3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x17) (v := (0#64 + signExtend12 (0 : BitVec 12))) (p := pcAt 245) (by decide)
  let s4 := (s3.setReg .x14 (0#64 + signExtend12 (0 : BitVec 12))).setPC (pcAt 246)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_addi (s := s3) (idx := 245) (rd := .x14) (rs1 := .x0) (imm := (0 : BitVec 12)) (by decide) p3 rfl ((f3 .x0 (by decide)) |>.trans (f2 .x0 (by decide)) |>.trans (f1 .x0 (by decide)) |>.trans (by simp : s.getReg .x0 = 0#64))
  have ⟨p4,v4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x14) (v := (0#64 + signExtend12 (0 : BitVec 12))) (p := pcAt 246) (by decide)
  let s5 := (s4.setReg .x16 (0#64 + signExtend12 (0 : BitVec 12))).setPC (pcAt 247)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_addi (s := s4) (idx := 246) (rd := .x16) (rs1 := .x0) (imm := (0 : BitVec 12)) (by decide) p4 rfl ((f4 .x0 (by decide)) |>.trans (f3 .x0 (by decide)) |>.trans (f2 .x0 (by decide)) |>.trans (f1 .x0 (by decide)) |>.trans (by simp : s.getReg .x0 = 0#64))
  have ⟨p5,v5,f5,m5⟩ := reg_write_spec (s := s4) (rd := .x16) (v := (0#64 + signExtend12 (0 : BitVec 12))) (p := pcAt 247) (by decide)
  refine ⟨s5,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5,p5,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ((f5 .x26 (by decide)) |>.trans (f4 .x26 (by decide)) |>.trans (f3 .x26 (by decide)) |>.trans (f2 .x26 (by decide)) |>.trans v1)
  · exact ((f5 .x29 (by decide)) |>.trans (f4 .x29 (by decide)) |>.trans (f3 .x29 (by decide)) |>.trans v2)
  · exact ((f5 .x17 (by decide)) |>.trans (f4 .x17 (by decide)) |>.trans v3)
  · exact ((f5 .x14 (by decide)) |>.trans v4)
  · exact v5
  · intro r hr
    have h26 : r ≠ .x26 := by intro h; apply hr; simp [h]
    have h29 : r ≠ .x29 := by intro h; apply hr; simp [h]
    have h17 : r ≠ .x17 := by intro h; apply hr; simp [h]
    have h14 : r ≠ .x14 := by intro h; apply hr; simp [h]
    have h16 : r ≠ .x16 := by intro h; apply hr; simp [h]
    exact (f5 r h16) |>.trans (f4 r h14) |>.trans (f3 r h17) |>.trans (f2 r h29) |>.trans (f1 r h26)
  · intro a ha
    exact (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Exact execution of instructions 247 through 249. -/
theorem cvp2_inputs_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 247) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 3 4 ∧ t.pc = pcAt 250 ∧
      t.getReg .x27 = ((s.getReg .x18) + signExtend12 (0 : BitVec 12)) ∧
      t.getReg .x28 = ((s.getReg .x24) - ((s.getReg .x26) * (s.getReg .x20))) ∧
      RFrame s t [.x28,.x27] ∧ MFrame s t base [] := by
  let s1 := (s.setReg .x28 ((s.getReg .x26) * (s.getReg .x20))).setPC (pcAt 248)
  have run1 : GuardedRuns regions s s1 1 2 := step_mul (s := s) (idx := 247) (rd := .x28) (rs1 := .x26) (rs2 := .x20) (by decide) hpc rfl rfl rfl
  have ⟨p1,v1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x28) (v := ((s.getReg .x26) * (s.getReg .x20))) (p := pcAt 248) (by decide)
  let s2 := (s1.setReg .x28 ((s.getReg .x24) - ((s.getReg .x26) * (s.getReg .x20)))).setPC (pcAt 249)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_sub (s := s1) (idx := 248) (rd := .x28) (rs1 := .x24) (rs2 := .x28) (by decide) p1 rfl ((f1 .x24 (by decide)) |>.trans rfl) v1
  have ⟨p2,v2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x28) (v := ((s.getReg .x24) - ((s.getReg .x26) * (s.getReg .x20)))) (p := pcAt 249) (by decide)
  let s3 := (s2.setReg .x27 ((s.getReg .x18) + signExtend12 (0 : BitVec 12))).setPC (pcAt 250)
  have run3 : GuardedRuns regions s2 s3 1 1 := step_addi (s := s2) (idx := 249) (rd := .x27) (rs1 := .x18) (imm := (0 : BitVec 12)) (by decide) p2 rfl ((f2 .x18 (by decide)) |>.trans (f1 .x18 (by decide)) |>.trans rfl)
  have ⟨p3,v3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x27) (v := ((s.getReg .x18) + signExtend12 (0 : BitVec 12))) (p := pcAt 250) (by decide)
  refine ⟨s3,run1 |>.thenDo run2 |>.thenDo run3,p3,?_,?_,?_,?_⟩
  · exact v3
  · exact ((f3 .x28 (by decide)) |>.trans v2)
  · intro r hr
    have h28 : r ≠ .x28 := by intro h; apply hr; simp [h]
    have h27 : r ≠ .x27 := by intro h; apply hr; simp [h]
    exact (f3 r h27) |>.trans (f2 r h28) |>.trans (f1 r h28)
  · intro a ha
    exact (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Exact execution of instructions 251 through 259. -/
theorem cvp2_gain_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 251) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 9 13 ∧ t.pc = pcAt 260 ∧
      t.getReg .x27 = (((((s.getReg .x25) <<< 1) - ((s.getReg .x26) * (s.getReg .x19))) * (s.getReg .x26)) + ((((s.getReg .x28) <<< 1) - ((s.getReg .x31) * (s.getReg .x18))) * (s.getReg .x31))) ∧
      RFrame s t [.x30,.x28,.x27] ∧ MFrame s t base [] := by
  let s1 := (s.setReg .x30 ((s.getReg .x31) * (s.getReg .x18))).setPC (pcAt 252)
  have run1 : GuardedRuns regions s s1 1 2 := step_mul (s := s) (idx := 251) (rd := .x30) (rs1 := .x31) (rs2 := .x18) (by decide) hpc rfl rfl rfl
  have ⟨p1,v1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x30) (v := ((s.getReg .x31) * (s.getReg .x18))) (p := pcAt 252) (by decide)
  let s2 := (s1.setReg .x28 ((s.getReg .x28) <<< 1)).setPC (pcAt 253)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_slli (s := s1) (idx := 252) (rd := .x28) (rs1 := .x28) (sh := 1) (by decide) p1 rfl ((f1 .x28 (by decide)) |>.trans rfl)
  have ⟨p2,v2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x28) (v := ((s.getReg .x28) <<< 1)) (p := pcAt 253) (by decide)
  let s3 := (s2.setReg .x28 (((s.getReg .x28) <<< 1) - ((s.getReg .x31) * (s.getReg .x18)))).setPC (pcAt 254)
  have run3 : GuardedRuns regions s2 s3 1 1 := step_sub (s := s2) (idx := 253) (rd := .x28) (rs1 := .x28) (rs2 := .x30) (by decide) p2 rfl v2 ((f2 .x30 (by decide)) |>.trans v1)
  have ⟨p3,v3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x28) (v := (((s.getReg .x28) <<< 1) - ((s.getReg .x31) * (s.getReg .x18)))) (p := pcAt 254) (by decide)
  let s4 := (s3.setReg .x28 ((((s.getReg .x28) <<< 1) - ((s.getReg .x31) * (s.getReg .x18))) * (s.getReg .x31))).setPC (pcAt 255)
  have run4 : GuardedRuns regions s3 s4 1 2 := step_mul (s := s3) (idx := 254) (rd := .x28) (rs1 := .x28) (rs2 := .x31) (by decide) p3 rfl v3 ((f3 .x31 (by decide)) |>.trans (f2 .x31 (by decide)) |>.trans (f1 .x31 (by decide)) |>.trans rfl)
  have ⟨p4,v4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x28) (v := ((((s.getReg .x28) <<< 1) - ((s.getReg .x31) * (s.getReg .x18))) * (s.getReg .x31))) (p := pcAt 255) (by decide)
  let s5 := (s4.setReg .x30 ((s.getReg .x26) * (s.getReg .x19))).setPC (pcAt 256)
  have run5 : GuardedRuns regions s4 s5 1 2 := step_mul (s := s4) (idx := 255) (rd := .x30) (rs1 := .x26) (rs2 := .x19) (by decide) p4 rfl ((f4 .x26 (by decide)) |>.trans (f3 .x26 (by decide)) |>.trans (f2 .x26 (by decide)) |>.trans (f1 .x26 (by decide)) |>.trans rfl) ((f4 .x19 (by decide)) |>.trans (f3 .x19 (by decide)) |>.trans (f2 .x19 (by decide)) |>.trans (f1 .x19 (by decide)) |>.trans rfl)
  have ⟨p5,v5,f5,m5⟩ := reg_write_spec (s := s4) (rd := .x30) (v := ((s.getReg .x26) * (s.getReg .x19))) (p := pcAt 256) (by decide)
  let s6 := (s5.setReg .x27 ((s.getReg .x25) <<< 1)).setPC (pcAt 257)
  have run6 : GuardedRuns regions s5 s6 1 1 := step_slli (s := s5) (idx := 256) (rd := .x27) (rs1 := .x25) (sh := 1) (by decide) p5 rfl ((f5 .x25 (by decide)) |>.trans (f4 .x25 (by decide)) |>.trans (f3 .x25 (by decide)) |>.trans (f2 .x25 (by decide)) |>.trans (f1 .x25 (by decide)) |>.trans rfl)
  have ⟨p6,v6,f6,m6⟩ := reg_write_spec (s := s5) (rd := .x27) (v := ((s.getReg .x25) <<< 1)) (p := pcAt 257) (by decide)
  let s7 := (s6.setReg .x27 (((s.getReg .x25) <<< 1) - ((s.getReg .x26) * (s.getReg .x19)))).setPC (pcAt 258)
  have run7 : GuardedRuns regions s6 s7 1 1 := step_sub (s := s6) (idx := 257) (rd := .x27) (rs1 := .x27) (rs2 := .x30) (by decide) p6 rfl v6 ((f6 .x30 (by decide)) |>.trans v5)
  have ⟨p7,v7,f7,m7⟩ := reg_write_spec (s := s6) (rd := .x27) (v := (((s.getReg .x25) <<< 1) - ((s.getReg .x26) * (s.getReg .x19)))) (p := pcAt 258) (by decide)
  let s8 := (s7.setReg .x27 ((((s.getReg .x25) <<< 1) - ((s.getReg .x26) * (s.getReg .x19))) * (s.getReg .x26))).setPC (pcAt 259)
  have run8 : GuardedRuns regions s7 s8 1 2 := step_mul (s := s7) (idx := 258) (rd := .x27) (rs1 := .x27) (rs2 := .x26) (by decide) p7 rfl v7 ((f7 .x26 (by decide)) |>.trans (f6 .x26 (by decide)) |>.trans (f5 .x26 (by decide)) |>.trans (f4 .x26 (by decide)) |>.trans (f3 .x26 (by decide)) |>.trans (f2 .x26 (by decide)) |>.trans (f1 .x26 (by decide)) |>.trans rfl)
  have ⟨p8,v8,f8,m8⟩ := reg_write_spec (s := s7) (rd := .x27) (v := ((((s.getReg .x25) <<< 1) - ((s.getReg .x26) * (s.getReg .x19))) * (s.getReg .x26))) (p := pcAt 259) (by decide)
  let s9 := (s8.setReg .x27 (((((s.getReg .x25) <<< 1) - ((s.getReg .x26) * (s.getReg .x19))) * (s.getReg .x26)) + ((((s.getReg .x28) <<< 1) - ((s.getReg .x31) * (s.getReg .x18))) * (s.getReg .x31)))).setPC (pcAt 260)
  have run9 : GuardedRuns regions s8 s9 1 1 := step_add (s := s8) (idx := 259) (rd := .x27) (rs1 := .x27) (rs2 := .x28) (by decide) p8 rfl v8 ((f8 .x28 (by decide)) |>.trans (f7 .x28 (by decide)) |>.trans (f6 .x28 (by decide)) |>.trans (f5 .x28 (by decide)) |>.trans v4)
  have ⟨p9,v9,f9,m9⟩ := reg_write_spec (s := s8) (rd := .x27) (v := (((((s.getReg .x25) <<< 1) - ((s.getReg .x26) * (s.getReg .x19))) * (s.getReg .x26)) + ((((s.getReg .x28) <<< 1) - ((s.getReg .x31) * (s.getReg .x18))) * (s.getReg .x31)))) (p := pcAt 260) (by decide)
  refine ⟨s9,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9,p9,?_,?_,?_⟩
  · exact v9
  · intro r hr
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h28 : r ≠ .x28 := by intro h; apply hr; simp [h]
    have h27 : r ≠ .x27 := by intro h; apply hr; simp [h]
    exact (f9 r h27) |>.trans (f8 r h27) |>.trans (f7 r h27) |>.trans (f6 r h27) |>.trans (f5 r h30) |>.trans (f4 r h28) |>.trans (f3 r h28) |>.trans (f2 r h28) |>.trans (f1 r h30)
  · intro a ha
    exact (m9 a) |>.trans (m8 a) |>.trans (m7 a) |>.trans (m6 a) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Exact execution of instructions 261 through 263. -/
theorem cvp2_record_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 261) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 3 3 ∧ t.pc = pcAt 264 ∧
      t.getReg .x17 = ((s.getReg .x27) + signExtend12 (0 : BitVec 12)) ∧
      t.getReg .x14 = ((s.getReg .x31) + signExtend12 (0 : BitVec 12)) ∧
      t.getReg .x16 = ((s.getReg .x26) + signExtend12 (0 : BitVec 12)) ∧
      RFrame s t [.x17,.x14,.x16] ∧ MFrame s t base [] := by
  let s1 := (s.setReg .x17 ((s.getReg .x27) + signExtend12 (0 : BitVec 12))).setPC (pcAt 262)
  have run1 : GuardedRuns regions s s1 1 1 := step_addi (s := s) (idx := 261) (rd := .x17) (rs1 := .x27) (imm := (0 : BitVec 12)) (by decide) hpc rfl rfl
  have ⟨p1,v1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x17) (v := ((s.getReg .x27) + signExtend12 (0 : BitVec 12))) (p := pcAt 262) (by decide)
  let s2 := (s1.setReg .x14 ((s.getReg .x31) + signExtend12 (0 : BitVec 12))).setPC (pcAt 263)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_addi (s := s1) (idx := 262) (rd := .x14) (rs1 := .x31) (imm := (0 : BitVec 12)) (by decide) p1 rfl ((f1 .x31 (by decide)) |>.trans rfl)
  have ⟨p2,v2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x14) (v := ((s.getReg .x31) + signExtend12 (0 : BitVec 12))) (p := pcAt 263) (by decide)
  let s3 := (s2.setReg .x16 ((s.getReg .x26) + signExtend12 (0 : BitVec 12))).setPC (pcAt 264)
  have run3 : GuardedRuns regions s2 s3 1 1 := step_addi (s := s2) (idx := 263) (rd := .x16) (rs1 := .x26) (imm := (0 : BitVec 12)) (by decide) p2 rfl ((f2 .x26 (by decide)) |>.trans (f1 .x26 (by decide)) |>.trans rfl)
  have ⟨p3,v3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x16) (v := ((s.getReg .x26) + signExtend12 (0 : BitVec 12))) (p := pcAt 264) (by decide)
  refine ⟨s3,run1 |>.thenDo run2 |>.thenDo run3,p3,?_,?_,?_,?_,?_⟩
  · exact ((f3 .x17 (by decide)) |>.trans (f2 .x17 (by decide)) |>.trans v1)
  · exact ((f3 .x14 (by decide)) |>.trans v2)
  · exact v3
  · intro r hr
    have h17 : r ≠ .x17 := by intro h; apply hr; simp [h]
    have h14 : r ≠ .x14 := by intro h; apply hr; simp [h]
    have h16 : r ≠ .x16 := by intro h; apply hr; simp [h]
    exact (f3 r h16) |>.trans (f2 r h14) |>.trans (f1 r h17)
  · intro a ha
    exact (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Exact execution of instructions 264 through 264. -/
theorem cvp2_inc_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 264) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 1 1 ∧ t.pc = pcAt 265 ∧
      t.getReg .x26 = ((s.getReg .x26) + signExtend12 (1 : BitVec 12)) ∧
      RFrame s t [.x26] ∧ MFrame s t base [] := by
  let s1 := (s.setReg .x26 ((s.getReg .x26) + signExtend12 (1 : BitVec 12))).setPC (pcAt 265)
  have run1 : GuardedRuns regions s s1 1 1 := step_addi (s := s) (idx := 264) (rd := .x26) (rs1 := .x26) (imm := (1 : BitVec 12)) (by decide) hpc rfl rfl
  have ⟨p1,v1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x26) (v := ((s.getReg .x26) + signExtend12 (1 : BitVec 12))) (p := pcAt 265) (by decide)
  refine ⟨s1,run1,p1,?_,?_,?_⟩
  · exact v1
  · intro r hr
    have h26 : r ≠ .x26 := by intro h; apply hr; simp [h]
    exact (f1 r h26)
  · intro a ha
    exact (m1 a)

/-- Exact execution of instructions 267 through 269. -/
theorem cvp2_norm_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 267) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) (ht : s.getReg .x8 = workAddr base 80) :
    ∃ t, GuardedRuns regions s t 3 3 ∧ t.pc = pcAt 270 ∧
      workWord t base 112 = ((workWord s base 112) - (s.getReg .x17)) ∧
      RFrame s t [.x30] ∧ MFrame s t base [112] := by
  let s1 := (s.setReg .x30 (workWord s base 112)).setPC (pcAt 268)
  have run1 : GuardedRuns regions s s1 1 1 := step_low_ld (o := 80) (off := 32) (s := s) (idx := 267) (rd := .x30) (by decide) hpc ht safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x30) (v := workWord s base 112) (p := pcAt 268) (by decide)
  have v1 : s1.getReg .x30 = (workWord s base 112) := raw1.trans rfl
  let s2 := (s1.setReg .x30 ((workWord s base 112) - (s.getReg .x17))).setPC (pcAt 269)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_sub (s := s1) (idx := 268) (rd := .x30) (rs1 := .x30) (rs2 := .x17) (by decide) p1 rfl v1 ((f1 .x17 (by decide)) |>.trans rfl)
  have ⟨p2,v2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x30) (v := ((workWord s base 112) - (s.getReg .x17))) (p := pcAt 269) (by decide)
  let s3 := (s2.setMem (workAddr base 112) (s2.getReg .x30)).setPC (pcAt 270)
  have run3 : GuardedRuns regions s2 s3 1 1 := step_low_sd (o := 80) (off := 32) (s := s2) (idx := 269) (rs := .x30) (by decide) p2 ((f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p3,f3,v3,m3⟩ := mem_write_spec (s := s2) (addr := workAddr base 112) (v := s2.getReg .x30) (p := pcAt 270)
  have stored3 : workWord s3 base 112 = ((workWord s base 112) - (s.getReg .x17)) := v3.trans (v2)
  refine ⟨s3,run1 |>.thenDo run2 |>.thenDo run3,p3,?_,?_,?_⟩
  · exact (stored3)
  · intro r hr
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    exact (f3 r) |>.trans (f2 r h30) |>.trans (f1 r h30)
  · intro a ha
    exact (m3 a (ha 112 (by simp))) |>.trans (m2 a) |>.trans (m1 a)

/-- Exact execution of instructions 270 through 277. -/
theorem cvp2_coord_0_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 270) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) (ht : s.getReg .x8 = workAddr base 80) :
    ∃ t, GuardedRuns regions s t 8 10 ∧ t.pc = pcAt 278 ∧
      workWord t base 80 = ((workWord s base 80) - (((workWord s base 0) * (s.getReg .x14)) + ((workWord s base 40) * (s.getReg .x16)))) ∧
      RFrame s t [.x30,.x31] ∧ MFrame s t base [80] := by
  let s1 := (s.setReg .x30 (workWord s base 0)).setPC (pcAt 271)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (off := 0) (s := s) (idx := 270) (rd := .x30) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x30) (v := workWord s base 0) (p := pcAt 271) (by decide)
  have v1 : s1.getReg .x30 = (workWord s base 0) := raw1.trans rfl
  let s2 := (s1.setReg .x31 (workWord s1 base 40)).setPC (pcAt 272)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_work_ld (off := 40) (s := s1) (idx := 271) (rd := .x31) (by decide) p1 ((f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p2,raw2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x31) (v := workWord s1 base 40) (p := pcAt 272) (by decide)
  have v2 : s2.getReg .x31 = (workWord s base 40) := raw2.trans ((m1 (workAddr base 40)))
  let s3 := (s2.setReg .x30 ((workWord s base 0) * (s.getReg .x14))).setPC (pcAt 273)
  have run3 : GuardedRuns regions s2 s3 1 2 := step_mul (s := s2) (idx := 272) (rd := .x30) (rs1 := .x30) (rs2 := .x14) (by decide) p2 rfl ((f2 .x30 (by decide)) |>.trans v1) ((f2 .x14 (by decide)) |>.trans (f1 .x14 (by decide)) |>.trans rfl)
  have ⟨p3,v3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x30) (v := ((workWord s base 0) * (s.getReg .x14))) (p := pcAt 273) (by decide)
  let s4 := (s3.setReg .x31 ((workWord s base 40) * (s.getReg .x16))).setPC (pcAt 274)
  have run4 : GuardedRuns regions s3 s4 1 2 := step_mul (s := s3) (idx := 273) (rd := .x31) (rs1 := .x31) (rs2 := .x16) (by decide) p3 rfl ((f3 .x31 (by decide)) |>.trans v2) ((f3 .x16 (by decide)) |>.trans (f2 .x16 (by decide)) |>.trans (f1 .x16 (by decide)) |>.trans rfl)
  have ⟨p4,v4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x31) (v := ((workWord s base 40) * (s.getReg .x16))) (p := pcAt 274) (by decide)
  let s5 := (s4.setReg .x30 (((workWord s base 0) * (s.getReg .x14)) + ((workWord s base 40) * (s.getReg .x16)))).setPC (pcAt 275)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_add (s := s4) (idx := 274) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p4 rfl ((f4 .x30 (by decide)) |>.trans v3) v4
  have ⟨p5,v5,f5,m5⟩ := reg_write_spec (s := s4) (rd := .x30) (v := (((workWord s base 0) * (s.getReg .x14)) + ((workWord s base 40) * (s.getReg .x16)))) (p := pcAt 275) (by decide)
  let s6 := (s5.setReg .x31 (workWord s5 base 80)).setPC (pcAt 276)
  have run6 : GuardedRuns regions s5 s6 1 1 := step_low_ld (o := 80) (off := 0) (s := s5) (idx := 275) (rd := .x31) (by decide) p5 ((f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p6,raw6,f6,m6⟩ := reg_write_spec (s := s5) (rd := .x31) (v := workWord s5 base 80) (p := pcAt 276) (by decide)
  have v6 : s6.getReg .x31 = (workWord s base 80) := raw6.trans ((m5 (workAddr base 80)) |>.trans (m4 (workAddr base 80)) |>.trans (m3 (workAddr base 80)) |>.trans (m2 (workAddr base 80)) |>.trans (m1 (workAddr base 80)))
  let s7 := (s6.setReg .x31 ((workWord s base 80) - (((workWord s base 0) * (s.getReg .x14)) + ((workWord s base 40) * (s.getReg .x16))))).setPC (pcAt 277)
  have run7 : GuardedRuns regions s6 s7 1 1 := step_sub (s := s6) (idx := 276) (rd := .x31) (rs1 := .x31) (rs2 := .x30) (by decide) p6 rfl v6 ((f6 .x30 (by decide)) |>.trans v5)
  have ⟨p7,v7,f7,m7⟩ := reg_write_spec (s := s6) (rd := .x31) (v := ((workWord s base 80) - (((workWord s base 0) * (s.getReg .x14)) + ((workWord s base 40) * (s.getReg .x16))))) (p := pcAt 277) (by decide)
  let s8 := (s7.setMem (workAddr base 80) (s7.getReg .x31)).setPC (pcAt 278)
  have run8 : GuardedRuns regions s7 s8 1 1 := step_low_sd (o := 80) (off := 0) (s := s7) (idx := 277) (rs := .x31) (by decide) p7 ((f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p8,f8,v8,m8⟩ := mem_write_spec (s := s7) (addr := workAddr base 80) (v := s7.getReg .x31) (p := pcAt 278)
  have stored8 : workWord s8 base 80 = ((workWord s base 80) - (((workWord s base 0) * (s.getReg .x14)) + ((workWord s base 40) * (s.getReg .x16)))) := v8.trans (v7)
  refine ⟨s8,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8,p8,?_,?_,?_⟩
  · exact (stored8)
  · intro r hr
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    exact (f8 r) |>.trans (f7 r h31) |>.trans (f6 r h31) |>.trans (f5 r h30) |>.trans (f4 r h31) |>.trans (f3 r h30) |>.trans (f2 r h31) |>.trans (f1 r h30)
  · intro a ha
    exact (m8 a (ha 80 (by simp))) |>.trans (m7 a) |>.trans (m6 a) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Exact execution of instructions 278 through 285. -/
theorem cvp2_coord_1_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 278) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) (ht : s.getReg .x8 = workAddr base 80) :
    ∃ t, GuardedRuns regions s t 8 10 ∧ t.pc = pcAt 286 ∧
      workWord t base 88 = ((workWord s base 88) - (((workWord s base 8) * (s.getReg .x14)) + ((workWord s base 48) * (s.getReg .x16)))) ∧
      RFrame s t [.x30,.x31] ∧ MFrame s t base [88] := by
  let s1 := (s.setReg .x30 (workWord s base 8)).setPC (pcAt 279)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (off := 8) (s := s) (idx := 278) (rd := .x30) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x30) (v := workWord s base 8) (p := pcAt 279) (by decide)
  have v1 : s1.getReg .x30 = (workWord s base 8) := raw1.trans rfl
  let s2 := (s1.setReg .x31 (workWord s1 base 48)).setPC (pcAt 280)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_work_ld (off := 48) (s := s1) (idx := 279) (rd := .x31) (by decide) p1 ((f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p2,raw2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x31) (v := workWord s1 base 48) (p := pcAt 280) (by decide)
  have v2 : s2.getReg .x31 = (workWord s base 48) := raw2.trans ((m1 (workAddr base 48)))
  let s3 := (s2.setReg .x30 ((workWord s base 8) * (s.getReg .x14))).setPC (pcAt 281)
  have run3 : GuardedRuns regions s2 s3 1 2 := step_mul (s := s2) (idx := 280) (rd := .x30) (rs1 := .x30) (rs2 := .x14) (by decide) p2 rfl ((f2 .x30 (by decide)) |>.trans v1) ((f2 .x14 (by decide)) |>.trans (f1 .x14 (by decide)) |>.trans rfl)
  have ⟨p3,v3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x30) (v := ((workWord s base 8) * (s.getReg .x14))) (p := pcAt 281) (by decide)
  let s4 := (s3.setReg .x31 ((workWord s base 48) * (s.getReg .x16))).setPC (pcAt 282)
  have run4 : GuardedRuns regions s3 s4 1 2 := step_mul (s := s3) (idx := 281) (rd := .x31) (rs1 := .x31) (rs2 := .x16) (by decide) p3 rfl ((f3 .x31 (by decide)) |>.trans v2) ((f3 .x16 (by decide)) |>.trans (f2 .x16 (by decide)) |>.trans (f1 .x16 (by decide)) |>.trans rfl)
  have ⟨p4,v4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x31) (v := ((workWord s base 48) * (s.getReg .x16))) (p := pcAt 282) (by decide)
  let s5 := (s4.setReg .x30 (((workWord s base 8) * (s.getReg .x14)) + ((workWord s base 48) * (s.getReg .x16)))).setPC (pcAt 283)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_add (s := s4) (idx := 282) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p4 rfl ((f4 .x30 (by decide)) |>.trans v3) v4
  have ⟨p5,v5,f5,m5⟩ := reg_write_spec (s := s4) (rd := .x30) (v := (((workWord s base 8) * (s.getReg .x14)) + ((workWord s base 48) * (s.getReg .x16)))) (p := pcAt 283) (by decide)
  let s6 := (s5.setReg .x31 (workWord s5 base 88)).setPC (pcAt 284)
  have run6 : GuardedRuns regions s5 s6 1 1 := step_low_ld (o := 80) (off := 8) (s := s5) (idx := 283) (rd := .x31) (by decide) p5 ((f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p6,raw6,f6,m6⟩ := reg_write_spec (s := s5) (rd := .x31) (v := workWord s5 base 88) (p := pcAt 284) (by decide)
  have v6 : s6.getReg .x31 = (workWord s base 88) := raw6.trans ((m5 (workAddr base 88)) |>.trans (m4 (workAddr base 88)) |>.trans (m3 (workAddr base 88)) |>.trans (m2 (workAddr base 88)) |>.trans (m1 (workAddr base 88)))
  let s7 := (s6.setReg .x31 ((workWord s base 88) - (((workWord s base 8) * (s.getReg .x14)) + ((workWord s base 48) * (s.getReg .x16))))).setPC (pcAt 285)
  have run7 : GuardedRuns regions s6 s7 1 1 := step_sub (s := s6) (idx := 284) (rd := .x31) (rs1 := .x31) (rs2 := .x30) (by decide) p6 rfl v6 ((f6 .x30 (by decide)) |>.trans v5)
  have ⟨p7,v7,f7,m7⟩ := reg_write_spec (s := s6) (rd := .x31) (v := ((workWord s base 88) - (((workWord s base 8) * (s.getReg .x14)) + ((workWord s base 48) * (s.getReg .x16))))) (p := pcAt 285) (by decide)
  let s8 := (s7.setMem (workAddr base 88) (s7.getReg .x31)).setPC (pcAt 286)
  have run8 : GuardedRuns regions s7 s8 1 1 := step_low_sd (o := 80) (off := 8) (s := s7) (idx := 285) (rs := .x31) (by decide) p7 ((f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p8,f8,v8,m8⟩ := mem_write_spec (s := s7) (addr := workAddr base 88) (v := s7.getReg .x31) (p := pcAt 286)
  have stored8 : workWord s8 base 88 = ((workWord s base 88) - (((workWord s base 8) * (s.getReg .x14)) + ((workWord s base 48) * (s.getReg .x16)))) := v8.trans (v7)
  refine ⟨s8,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8,p8,?_,?_,?_⟩
  · exact (stored8)
  · intro r hr
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    exact (f8 r) |>.trans (f7 r h31) |>.trans (f6 r h31) |>.trans (f5 r h30) |>.trans (f4 r h31) |>.trans (f3 r h30) |>.trans (f2 r h31) |>.trans (f1 r h30)
  · intro a ha
    exact (m8 a (ha 88 (by simp))) |>.trans (m7 a) |>.trans (m6 a) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Exact execution of instructions 286 through 293. -/
theorem cvp2_coord_2_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 286) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) (ht : s.getReg .x8 = workAddr base 80) :
    ∃ t, GuardedRuns regions s t 8 10 ∧ t.pc = pcAt 294 ∧
      workWord t base 96 = ((workWord s base 96) - (((workWord s base 16) * (s.getReg .x14)) + ((workWord s base 56) * (s.getReg .x16)))) ∧
      RFrame s t [.x30,.x31] ∧ MFrame s t base [96] := by
  let s1 := (s.setReg .x30 (workWord s base 16)).setPC (pcAt 287)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (off := 16) (s := s) (idx := 286) (rd := .x30) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x30) (v := workWord s base 16) (p := pcAt 287) (by decide)
  have v1 : s1.getReg .x30 = (workWord s base 16) := raw1.trans rfl
  let s2 := (s1.setReg .x31 (workWord s1 base 56)).setPC (pcAt 288)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_work_ld (off := 56) (s := s1) (idx := 287) (rd := .x31) (by decide) p1 ((f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p2,raw2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x31) (v := workWord s1 base 56) (p := pcAt 288) (by decide)
  have v2 : s2.getReg .x31 = (workWord s base 56) := raw2.trans ((m1 (workAddr base 56)))
  let s3 := (s2.setReg .x30 ((workWord s base 16) * (s.getReg .x14))).setPC (pcAt 289)
  have run3 : GuardedRuns regions s2 s3 1 2 := step_mul (s := s2) (idx := 288) (rd := .x30) (rs1 := .x30) (rs2 := .x14) (by decide) p2 rfl ((f2 .x30 (by decide)) |>.trans v1) ((f2 .x14 (by decide)) |>.trans (f1 .x14 (by decide)) |>.trans rfl)
  have ⟨p3,v3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x30) (v := ((workWord s base 16) * (s.getReg .x14))) (p := pcAt 289) (by decide)
  let s4 := (s3.setReg .x31 ((workWord s base 56) * (s.getReg .x16))).setPC (pcAt 290)
  have run4 : GuardedRuns regions s3 s4 1 2 := step_mul (s := s3) (idx := 289) (rd := .x31) (rs1 := .x31) (rs2 := .x16) (by decide) p3 rfl ((f3 .x31 (by decide)) |>.trans v2) ((f3 .x16 (by decide)) |>.trans (f2 .x16 (by decide)) |>.trans (f1 .x16 (by decide)) |>.trans rfl)
  have ⟨p4,v4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x31) (v := ((workWord s base 56) * (s.getReg .x16))) (p := pcAt 290) (by decide)
  let s5 := (s4.setReg .x30 (((workWord s base 16) * (s.getReg .x14)) + ((workWord s base 56) * (s.getReg .x16)))).setPC (pcAt 291)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_add (s := s4) (idx := 290) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p4 rfl ((f4 .x30 (by decide)) |>.trans v3) v4
  have ⟨p5,v5,f5,m5⟩ := reg_write_spec (s := s4) (rd := .x30) (v := (((workWord s base 16) * (s.getReg .x14)) + ((workWord s base 56) * (s.getReg .x16)))) (p := pcAt 291) (by decide)
  let s6 := (s5.setReg .x31 (workWord s5 base 96)).setPC (pcAt 292)
  have run6 : GuardedRuns regions s5 s6 1 1 := step_low_ld (o := 80) (off := 16) (s := s5) (idx := 291) (rd := .x31) (by decide) p5 ((f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p6,raw6,f6,m6⟩ := reg_write_spec (s := s5) (rd := .x31) (v := workWord s5 base 96) (p := pcAt 292) (by decide)
  have v6 : s6.getReg .x31 = (workWord s base 96) := raw6.trans ((m5 (workAddr base 96)) |>.trans (m4 (workAddr base 96)) |>.trans (m3 (workAddr base 96)) |>.trans (m2 (workAddr base 96)) |>.trans (m1 (workAddr base 96)))
  let s7 := (s6.setReg .x31 ((workWord s base 96) - (((workWord s base 16) * (s.getReg .x14)) + ((workWord s base 56) * (s.getReg .x16))))).setPC (pcAt 293)
  have run7 : GuardedRuns regions s6 s7 1 1 := step_sub (s := s6) (idx := 292) (rd := .x31) (rs1 := .x31) (rs2 := .x30) (by decide) p6 rfl v6 ((f6 .x30 (by decide)) |>.trans v5)
  have ⟨p7,v7,f7,m7⟩ := reg_write_spec (s := s6) (rd := .x31) (v := ((workWord s base 96) - (((workWord s base 16) * (s.getReg .x14)) + ((workWord s base 56) * (s.getReg .x16))))) (p := pcAt 293) (by decide)
  let s8 := (s7.setMem (workAddr base 96) (s7.getReg .x31)).setPC (pcAt 294)
  have run8 : GuardedRuns regions s7 s8 1 1 := step_low_sd (o := 80) (off := 16) (s := s7) (idx := 293) (rs := .x31) (by decide) p7 ((f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p8,f8,v8,m8⟩ := mem_write_spec (s := s7) (addr := workAddr base 96) (v := s7.getReg .x31) (p := pcAt 294)
  have stored8 : workWord s8 base 96 = ((workWord s base 96) - (((workWord s base 16) * (s.getReg .x14)) + ((workWord s base 56) * (s.getReg .x16)))) := v8.trans (v7)
  refine ⟨s8,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8,p8,?_,?_,?_⟩
  · exact (stored8)
  · intro r hr
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    exact (f8 r) |>.trans (f7 r h31) |>.trans (f6 r h31) |>.trans (f5 r h30) |>.trans (f4 r h31) |>.trans (f3 r h30) |>.trans (f2 r h31) |>.trans (f1 r h30)
  · intro a ha
    exact (m8 a (ha 96 (by simp))) |>.trans (m7 a) |>.trans (m6 a) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Exact execution of instructions 294 through 301. -/
theorem cvp2_coord_3_raw {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 294) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) (ht : s.getReg .x8 = workAddr base 80) :
    ∃ t, GuardedRuns regions s t 8 10 ∧ t.pc = pcAt 302 ∧
      workWord t base 104 = ((workWord s base 104) - (((workWord s base 24) * (s.getReg .x14)) + ((workWord s base 64) * (s.getReg .x16)))) ∧
      RFrame s t [.x30,.x31] ∧ MFrame s t base [104] := by
  let s1 := (s.setReg .x30 (workWord s base 24)).setPC (pcAt 295)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (off := 24) (s := s) (idx := 294) (rd := .x30) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x30) (v := workWord s base 24) (p := pcAt 295) (by decide)
  have v1 : s1.getReg .x30 = (workWord s base 24) := raw1.trans rfl
  let s2 := (s1.setReg .x31 (workWord s1 base 64)).setPC (pcAt 296)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_work_ld (off := 64) (s := s1) (idx := 295) (rd := .x31) (by decide) p1 ((f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p2,raw2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x31) (v := workWord s1 base 64) (p := pcAt 296) (by decide)
  have v2 : s2.getReg .x31 = (workWord s base 64) := raw2.trans ((m1 (workAddr base 64)))
  let s3 := (s2.setReg .x30 ((workWord s base 24) * (s.getReg .x14))).setPC (pcAt 297)
  have run3 : GuardedRuns regions s2 s3 1 2 := step_mul (s := s2) (idx := 296) (rd := .x30) (rs1 := .x30) (rs2 := .x14) (by decide) p2 rfl ((f2 .x30 (by decide)) |>.trans v1) ((f2 .x14 (by decide)) |>.trans (f1 .x14 (by decide)) |>.trans rfl)
  have ⟨p3,v3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x30) (v := ((workWord s base 24) * (s.getReg .x14))) (p := pcAt 297) (by decide)
  let s4 := (s3.setReg .x31 ((workWord s base 64) * (s.getReg .x16))).setPC (pcAt 298)
  have run4 : GuardedRuns regions s3 s4 1 2 := step_mul (s := s3) (idx := 297) (rd := .x31) (rs1 := .x31) (rs2 := .x16) (by decide) p3 rfl ((f3 .x31 (by decide)) |>.trans v2) ((f3 .x16 (by decide)) |>.trans (f2 .x16 (by decide)) |>.trans (f1 .x16 (by decide)) |>.trans rfl)
  have ⟨p4,v4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x31) (v := ((workWord s base 64) * (s.getReg .x16))) (p := pcAt 298) (by decide)
  let s5 := (s4.setReg .x30 (((workWord s base 24) * (s.getReg .x14)) + ((workWord s base 64) * (s.getReg .x16)))).setPC (pcAt 299)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_add (s := s4) (idx := 298) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p4 rfl ((f4 .x30 (by decide)) |>.trans v3) v4
  have ⟨p5,v5,f5,m5⟩ := reg_write_spec (s := s4) (rd := .x30) (v := (((workWord s base 24) * (s.getReg .x14)) + ((workWord s base 64) * (s.getReg .x16)))) (p := pcAt 299) (by decide)
  let s6 := (s5.setReg .x31 (workWord s5 base 104)).setPC (pcAt 300)
  have run6 : GuardedRuns regions s5 s6 1 1 := step_low_ld (o := 80) (off := 24) (s := s5) (idx := 299) (rd := .x31) (by decide) p5 ((f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p6,raw6,f6,m6⟩ := reg_write_spec (s := s5) (rd := .x31) (v := workWord s5 base 104) (p := pcAt 300) (by decide)
  have v6 : s6.getReg .x31 = (workWord s base 104) := raw6.trans ((m5 (workAddr base 104)) |>.trans (m4 (workAddr base 104)) |>.trans (m3 (workAddr base 104)) |>.trans (m2 (workAddr base 104)) |>.trans (m1 (workAddr base 104)))
  let s7 := (s6.setReg .x31 ((workWord s base 104) - (((workWord s base 24) * (s.getReg .x14)) + ((workWord s base 64) * (s.getReg .x16))))).setPC (pcAt 301)
  have run7 : GuardedRuns regions s6 s7 1 1 := step_sub (s := s6) (idx := 300) (rd := .x31) (rs1 := .x31) (rs2 := .x30) (by decide) p6 rfl v6 ((f6 .x30 (by decide)) |>.trans v5)
  have ⟨p7,v7,f7,m7⟩ := reg_write_spec (s := s6) (rd := .x31) (v := ((workWord s base 104) - (((workWord s base 24) * (s.getReg .x14)) + ((workWord s base 64) * (s.getReg .x16))))) (p := pcAt 301) (by decide)
  let s8 := (s7.setMem (workAddr base 104) (s7.getReg .x31)).setPC (pcAt 302)
  have run8 : GuardedRuns regions s7 s8 1 1 := step_low_sd (o := 80) (off := 24) (s := s7) (idx := 301) (rs := .x31) (by decide) p7 ((f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht) safe (by decide) (by decide) rfl
  have ⟨p8,f8,v8,m8⟩ := mem_write_spec (s := s7) (addr := workAddr base 104) (v := s7.getReg .x31) (p := pcAt 302)
  have stored8 : workWord s8 base 104 = ((workWord s base 104) - (((workWord s base 24) * (s.getReg .x14)) + ((workWord s base 64) * (s.getReg .x16)))) := v8.trans (v7)
  refine ⟨s8,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8,p8,?_,?_,?_⟩
  · exact (stored8)
  · intro r hr
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    exact (f8 r) |>.trans (f7 r h31) |>.trans (f6 r h31) |>.trans (f5 r h30) |>.trans (f4 r h31) |>.trans (f3 r h30) |>.trans (f2 r h31) |>.trans (f1 r h30)
  · intro a ha
    exact (m8 a (ha 104 (by simp))) |>.trans (m7 a) |>.trans (m6 a) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

end HermiteSVP.Rank4Research
