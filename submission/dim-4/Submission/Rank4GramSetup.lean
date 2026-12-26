import Submission.Rank4ProjectedCall
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def TargetSafe (regions : MemoryRegions) (target : Word) : Prop :=
  ∀ i : Fin 5, let addr := workAddr target (8*i.val)
    accessValid addr 8 = true ∧ regions.permits image addr.toNat 8 false = true

theorem target_permits {regions : MemoryRegions} {target : Word} (h : TargetSafe regions target)
    {off : Nat} (hal : off % 8 = 0) (hhi : off < 40) :
    accessValid (workAddr target off) 8 = true ∧
      regions.permits image (workAddr target off).toNat 8 false = true := by
  have hh := h ⟨off/8, by omega⟩
  have he : 8*(off/8) = off := by omega
  simpa only [he] using hh

/-- Normal reduction targets the fourth vector; final enumeration targets
    the separately reserved record at offset 408. -/
def TargetRecord (base target : Word) : Prop :=
  target = workAddr base 120 ∨ target = workAddr base 408

theorem workAddr_shift (base : Word) (a b : Nat) (hab : a+b<464) :
    workAddr (workAddr base a) b = workAddr base (a+b) := by
  have conv (x : Nat) (hx : x<464) : signExtend12 (BitVec.ofNat 12 x) = BitVec.ofNat 64 x := by
    apply BitVec.eq_of_toNat_eq
    have h := workAddr_numeric 0 x hx (by omega)
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : x<2^64)]
    simpa [workAddr] using h
  unfold workAddr
  rw [conv a (by omega),conv b (by omega),conv (a+b) hab,BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a<2^64),Nat.mod_eq_of_lt (by omega : b<2^64)]

theorem target_record_safe {regions : MemoryRegions} {base target : Word}
    (safe : ScratchSafe regions base) (record : TargetRecord base target) : TargetSafe regions target := by
  intro i
  have hi := i.isLt
  dsimp only
  rcases record with h|h
  · rw [h, workAddr_shift base 120 (8*i.val) (by omega)]
    obtain ⟨a,b,_⟩ := scratch_permits safe (off := 120+8*i.val) (by omega) (by omega)
    exact ⟨a,b⟩
  · rw [h, workAddr_shift base 408 (8*i.val) (by omega)]
    obtain ⟨a,b,_⟩ := scratch_permits safe (off := 408+8*i.val) (by omega) (by omega)
    exact ⟨a,b⟩

theorem target_norm_disjoint {base target : Word} (record : TargetRecord base target)
    {off : Nat} (hlo : 160 ≤ off) (hhi : off ≤ 400) :
    workAddr target 32 ≠ workAddr base off := by
  rcases record with h|h
  · rw [h, show workAddr (workAddr base 120) 32 = workAddr base 152 by
      unfold workAddr; rw [BitVec.add_assoc]; rfl]
    exact workAddr_distinct base (by decide) (by omega) (by omega)
  · rw [h, show workAddr (workAddr base 408) 32 = workAddr base 440 by
      unfold workAddr; rw [BitVec.add_assoc]; rfl]
    exact workAddr_distinct base (by decide) (by omega) (by omega)

def dotWord (s : State) (base target : Word) (off : Nat) : Word :=
  workWord s base off * workWord s target 0 +
  workWord s base (off+8) * workWord s target 8 +
  workWord s base (off+16) * workWord s target 16 +
  workWord s base (off+24) * workWord s target 24

/-- Verified exact instructions 374 through 388. -/
theorem dot4_374 {regions : MemoryRegions} {s : State} {base target : Word}
    (hpc : s.pc = pcAt 374) (hb : s.getReg .x15 = base) (ht : s.getReg .x8 = target)
    (safe : ScratchSafe regions base) (tSafe : TargetSafe regions target) :
    ∃ t, GuardedRuns regions s t 15 19 ∧ t.pc = pcAt 389 ∧
      t.getReg .x24 = dotWord s base target 0 ∧
      (∀ r : Reg, r ∉ ([.x30,.x31,.x24] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  let s1 := (s.setReg .x30 (workWord s base 0)).setPC (pcAt 375)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (s := s) (idx := 374) (off := 0) (rd := .x30) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x30) (v := workWord s base 0) (p := pcAt 375) (by decide)
  have v1 : s1.getReg .x30 = (workWord s base 0) := raw1.trans rfl
  let s2 := (s1.setReg .x31 (workWord s1 target 0)).setPC (pcAt 376)
  have ⟨ac2,pe2⟩ := target_permits tSafe (off := 0) (by decide) (by decide)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_ld (s := s1) (idx := 375) (rd := .x31) (rs1 := .x8) (off := 0) (addr := workAddr target 0) (by decide) p1 rfl (by unfold workAddr; rw [((f1 .x8 (by decide)) |>.trans ht)] <;> rfl) pe2 ac2
  have ⟨p2,raw2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x31) (v := workWord s1 target 0) (p := pcAt 376) (by decide)
  have v2 : s2.getReg .x31 = (workWord s target 0) := raw2.trans ((m1 (workAddr target 0)))
  let s3 := (s2.setReg .x24 ((workWord s base 0) * (workWord s target 0))).setPC (pcAt 377)
  have run3 : GuardedRuns regions s2 s3 1 2 := step_mul (s := s2) (idx := 376) (rd := .x24) (rs1 := .x30) (rs2 := .x31) (by decide) p2 rfl ((f2 .x30 (by decide)) |>.trans v1) v2
  have ⟨p3,v3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x24) (v := ((workWord s base 0) * (workWord s target 0))) (p := pcAt 377) (by decide)
  let s4 := (s3.setReg .x30 (workWord s3 base 8)).setPC (pcAt 378)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_work_ld (s := s3) (idx := 377) (off := 8) (rd := .x30) (by decide) p3 ((f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p4,raw4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x30) (v := workWord s3 base 8) (p := pcAt 378) (by decide)
  have v4 : s4.getReg .x30 = (workWord s base 8) := raw4.trans ((m3 (workAddr base 8)) |>.trans (m2 (workAddr base 8)) |>.trans (m1 (workAddr base 8)))
  let s5 := (s4.setReg .x31 (workWord s4 target 8)).setPC (pcAt 379)
  have ⟨ac5,pe5⟩ := target_permits tSafe (off := 8) (by decide) (by decide)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_ld (s := s4) (idx := 378) (rd := .x31) (rs1 := .x8) (off := 8) (addr := workAddr target 8) (by decide) p4 rfl (by unfold workAddr; rw [((f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht)] <;> rfl) pe5 ac5
  have ⟨p5,raw5,f5,m5⟩ := reg_write_spec (s := s4) (rd := .x31) (v := workWord s4 target 8) (p := pcAt 379) (by decide)
  have v5 : s5.getReg .x31 = (workWord s target 8) := raw5.trans ((m4 (workAddr target 8)) |>.trans (m3 (workAddr target 8)) |>.trans (m2 (workAddr target 8)) |>.trans (m1 (workAddr target 8)))
  let s6 := (s5.setReg .x30 ((workWord s base 8) * (workWord s target 8))).setPC (pcAt 380)
  have run6 : GuardedRuns regions s5 s6 1 2 := step_mul (s := s5) (idx := 379) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p5 rfl ((f5 .x30 (by decide)) |>.trans v4) v5
  have ⟨p6,v6,f6,m6⟩ := reg_write_spec (s := s5) (rd := .x30) (v := ((workWord s base 8) * (workWord s target 8))) (p := pcAt 380) (by decide)
  let s7 := (s6.setReg .x24 (((workWord s base 0) * (workWord s target 0)) + ((workWord s base 8) * (workWord s target 8)))).setPC (pcAt 381)
  have run7 : GuardedRuns regions s6 s7 1 1 := step_add (s := s6) (idx := 380) (rd := .x24) (rs1 := .x24) (rs2 := .x30) (by decide) p6 rfl ((f6 .x24 (by decide)) |>.trans (f5 .x24 (by decide)) |>.trans (f4 .x24 (by decide)) |>.trans v3) v6
  have ⟨p7,v7,f7,m7⟩ := reg_write_spec (s := s6) (rd := .x24) (v := (((workWord s base 0) * (workWord s target 0)) + ((workWord s base 8) * (workWord s target 8)))) (p := pcAt 381) (by decide)
  let s8 := (s7.setReg .x30 (workWord s7 base 16)).setPC (pcAt 382)
  have run8 : GuardedRuns regions s7 s8 1 1 := step_work_ld (s := s7) (idx := 381) (off := 16) (rd := .x30) (by decide) p7 ((f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p8,raw8,f8,m8⟩ := reg_write_spec (s := s7) (rd := .x30) (v := workWord s7 base 16) (p := pcAt 382) (by decide)
  have v8 : s8.getReg .x30 = (workWord s base 16) := raw8.trans ((m7 (workAddr base 16)) |>.trans (m6 (workAddr base 16)) |>.trans (m5 (workAddr base 16)) |>.trans (m4 (workAddr base 16)) |>.trans (m3 (workAddr base 16)) |>.trans (m2 (workAddr base 16)) |>.trans (m1 (workAddr base 16)))
  let s9 := (s8.setReg .x31 (workWord s8 target 16)).setPC (pcAt 383)
  have ⟨ac9,pe9⟩ := target_permits tSafe (off := 16) (by decide) (by decide)
  have run9 : GuardedRuns regions s8 s9 1 1 := step_ld (s := s8) (idx := 382) (rd := .x31) (rs1 := .x8) (off := 16) (addr := workAddr target 16) (by decide) p8 rfl (by unfold workAddr; rw [((f8 .x8 (by decide)) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht)] <;> rfl) pe9 ac9
  have ⟨p9,raw9,f9,m9⟩ := reg_write_spec (s := s8) (rd := .x31) (v := workWord s8 target 16) (p := pcAt 383) (by decide)
  have v9 : s9.getReg .x31 = (workWord s target 16) := raw9.trans ((m8 (workAddr target 16)) |>.trans (m7 (workAddr target 16)) |>.trans (m6 (workAddr target 16)) |>.trans (m5 (workAddr target 16)) |>.trans (m4 (workAddr target 16)) |>.trans (m3 (workAddr target 16)) |>.trans (m2 (workAddr target 16)) |>.trans (m1 (workAddr target 16)))
  let s10 := (s9.setReg .x30 ((workWord s base 16) * (workWord s target 16))).setPC (pcAt 384)
  have run10 : GuardedRuns regions s9 s10 1 2 := step_mul (s := s9) (idx := 383) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p9 rfl ((f9 .x30 (by decide)) |>.trans v8) v9
  have ⟨p10,v10,f10,m10⟩ := reg_write_spec (s := s9) (rd := .x30) (v := ((workWord s base 16) * (workWord s target 16))) (p := pcAt 384) (by decide)
  let s11 := (s10.setReg .x24 ((((workWord s base 0) * (workWord s target 0)) + ((workWord s base 8) * (workWord s target 8))) + ((workWord s base 16) * (workWord s target 16)))).setPC (pcAt 385)
  have run11 : GuardedRuns regions s10 s11 1 1 := step_add (s := s10) (idx := 384) (rd := .x24) (rs1 := .x24) (rs2 := .x30) (by decide) p10 rfl ((f10 .x24 (by decide)) |>.trans (f9 .x24 (by decide)) |>.trans (f8 .x24 (by decide)) |>.trans v7) v10
  have ⟨p11,v11,f11,m11⟩ := reg_write_spec (s := s10) (rd := .x24) (v := ((((workWord s base 0) * (workWord s target 0)) + ((workWord s base 8) * (workWord s target 8))) + ((workWord s base 16) * (workWord s target 16)))) (p := pcAt 385) (by decide)
  let s12 := (s11.setReg .x30 (workWord s11 base 24)).setPC (pcAt 386)
  have run12 : GuardedRuns regions s11 s12 1 1 := step_work_ld (s := s11) (idx := 385) (off := 24) (rd := .x30) (by decide) p11 ((f11 .x15 (by decide)) |>.trans (f10 .x15 (by decide)) |>.trans (f9 .x15 (by decide)) |>.trans (f8 .x15 (by decide)) |>.trans (f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p12,raw12,f12,m12⟩ := reg_write_spec (s := s11) (rd := .x30) (v := workWord s11 base 24) (p := pcAt 386) (by decide)
  have v12 : s12.getReg .x30 = (workWord s base 24) := raw12.trans ((m11 (workAddr base 24)) |>.trans (m10 (workAddr base 24)) |>.trans (m9 (workAddr base 24)) |>.trans (m8 (workAddr base 24)) |>.trans (m7 (workAddr base 24)) |>.trans (m6 (workAddr base 24)) |>.trans (m5 (workAddr base 24)) |>.trans (m4 (workAddr base 24)) |>.trans (m3 (workAddr base 24)) |>.trans (m2 (workAddr base 24)) |>.trans (m1 (workAddr base 24)))
  let s13 := (s12.setReg .x31 (workWord s12 target 24)).setPC (pcAt 387)
  have ⟨ac13,pe13⟩ := target_permits tSafe (off := 24) (by decide) (by decide)
  have run13 : GuardedRuns regions s12 s13 1 1 := step_ld (s := s12) (idx := 386) (rd := .x31) (rs1 := .x8) (off := 24) (addr := workAddr target 24) (by decide) p12 rfl (by unfold workAddr; rw [((f12 .x8 (by decide)) |>.trans (f11 .x8 (by decide)) |>.trans (f10 .x8 (by decide)) |>.trans (f9 .x8 (by decide)) |>.trans (f8 .x8 (by decide)) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht)] <;> rfl) pe13 ac13
  have ⟨p13,raw13,f13,m13⟩ := reg_write_spec (s := s12) (rd := .x31) (v := workWord s12 target 24) (p := pcAt 387) (by decide)
  have v13 : s13.getReg .x31 = (workWord s target 24) := raw13.trans ((m12 (workAddr target 24)) |>.trans (m11 (workAddr target 24)) |>.trans (m10 (workAddr target 24)) |>.trans (m9 (workAddr target 24)) |>.trans (m8 (workAddr target 24)) |>.trans (m7 (workAddr target 24)) |>.trans (m6 (workAddr target 24)) |>.trans (m5 (workAddr target 24)) |>.trans (m4 (workAddr target 24)) |>.trans (m3 (workAddr target 24)) |>.trans (m2 (workAddr target 24)) |>.trans (m1 (workAddr target 24)))
  let s14 := (s13.setReg .x30 ((workWord s base 24) * (workWord s target 24))).setPC (pcAt 388)
  have run14 : GuardedRuns regions s13 s14 1 2 := step_mul (s := s13) (idx := 387) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p13 rfl ((f13 .x30 (by decide)) |>.trans v12) v13
  have ⟨p14,v14,f14,m14⟩ := reg_write_spec (s := s13) (rd := .x30) (v := ((workWord s base 24) * (workWord s target 24))) (p := pcAt 388) (by decide)
  let s15 := (s14.setReg .x24 (((((workWord s base 0) * (workWord s target 0)) + ((workWord s base 8) * (workWord s target 8))) + ((workWord s base 16) * (workWord s target 16))) + ((workWord s base 24) * (workWord s target 24)))).setPC (pcAt 389)
  have run15 : GuardedRuns regions s14 s15 1 1 := step_add (s := s14) (idx := 388) (rd := .x24) (rs1 := .x24) (rs2 := .x30) (by decide) p14 rfl ((f14 .x24 (by decide)) |>.trans (f13 .x24 (by decide)) |>.trans (f12 .x24 (by decide)) |>.trans v11) v14
  have ⟨p15,v15,f15,m15⟩ := reg_write_spec (s := s14) (rd := .x24) (v := (((((workWord s base 0) * (workWord s target 0)) + ((workWord s base 8) * (workWord s target 8))) + ((workWord s base 16) * (workWord s target 16))) + ((workWord s base 24) * (workWord s target 24)))) (p := pcAt 389) (by decide)
  refine ⟨s15,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9 |>.thenDo run10 |>.thenDo run11 |>.thenDo run12 |>.thenDo run13 |>.thenDo run14 |>.thenDo run15,p15,?_,?_,?_⟩
  · exact v15
  · intro r hr
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    have h24 : r ≠ .x24 := by intro h; apply hr; simp [h]
    exact (f15 r h24) |>.trans (f14 r h30) |>.trans (f13 r h31) |>.trans (f12 r h30) |>.trans (f11 r h24) |>.trans (f10 r h30) |>.trans (f9 r h31) |>.trans (f8 r h30) |>.trans (f7 r h24) |>.trans (f6 r h30) |>.trans (f5 r h31) |>.trans (f4 r h30) |>.trans (f3 r h24) |>.trans (f2 r h31) |>.trans (f1 r h30)
  · intro a
    exact (m15 a) |>.trans (m14 a) |>.trans (m13 a) |>.trans (m12 a) |>.trans (m11 a) |>.trans (m10 a) |>.trans (m9 a) |>.trans (m8 a) |>.trans (m7 a) |>.trans (m6 a) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Verified exact instructions 389 through 403. -/
theorem dot4_389 {regions : MemoryRegions} {s : State} {base target : Word}
    (hpc : s.pc = pcAt 389) (hb : s.getReg .x15 = base) (ht : s.getReg .x8 = target)
    (safe : ScratchSafe regions base) (tSafe : TargetSafe regions target) :
    ∃ t, GuardedRuns regions s t 15 19 ∧ t.pc = pcAt 404 ∧
      t.getReg .x25 = dotWord s base target 40 ∧
      (∀ r : Reg, r ∉ ([.x30,.x31,.x25] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  let s1 := (s.setReg .x30 (workWord s base 40)).setPC (pcAt 390)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (s := s) (idx := 389) (off := 40) (rd := .x30) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x30) (v := workWord s base 40) (p := pcAt 390) (by decide)
  have v1 : s1.getReg .x30 = (workWord s base 40) := raw1.trans rfl
  let s2 := (s1.setReg .x31 (workWord s1 target 0)).setPC (pcAt 391)
  have ⟨ac2,pe2⟩ := target_permits tSafe (off := 0) (by decide) (by decide)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_ld (s := s1) (idx := 390) (rd := .x31) (rs1 := .x8) (off := 0) (addr := workAddr target 0) (by decide) p1 rfl (by unfold workAddr; rw [((f1 .x8 (by decide)) |>.trans ht)] <;> rfl) pe2 ac2
  have ⟨p2,raw2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x31) (v := workWord s1 target 0) (p := pcAt 391) (by decide)
  have v2 : s2.getReg .x31 = (workWord s target 0) := raw2.trans ((m1 (workAddr target 0)))
  let s3 := (s2.setReg .x25 ((workWord s base 40) * (workWord s target 0))).setPC (pcAt 392)
  have run3 : GuardedRuns regions s2 s3 1 2 := step_mul (s := s2) (idx := 391) (rd := .x25) (rs1 := .x30) (rs2 := .x31) (by decide) p2 rfl ((f2 .x30 (by decide)) |>.trans v1) v2
  have ⟨p3,v3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x25) (v := ((workWord s base 40) * (workWord s target 0))) (p := pcAt 392) (by decide)
  let s4 := (s3.setReg .x30 (workWord s3 base 48)).setPC (pcAt 393)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_work_ld (s := s3) (idx := 392) (off := 48) (rd := .x30) (by decide) p3 ((f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p4,raw4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x30) (v := workWord s3 base 48) (p := pcAt 393) (by decide)
  have v4 : s4.getReg .x30 = (workWord s base 48) := raw4.trans ((m3 (workAddr base 48)) |>.trans (m2 (workAddr base 48)) |>.trans (m1 (workAddr base 48)))
  let s5 := (s4.setReg .x31 (workWord s4 target 8)).setPC (pcAt 394)
  have ⟨ac5,pe5⟩ := target_permits tSafe (off := 8) (by decide) (by decide)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_ld (s := s4) (idx := 393) (rd := .x31) (rs1 := .x8) (off := 8) (addr := workAddr target 8) (by decide) p4 rfl (by unfold workAddr; rw [((f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht)] <;> rfl) pe5 ac5
  have ⟨p5,raw5,f5,m5⟩ := reg_write_spec (s := s4) (rd := .x31) (v := workWord s4 target 8) (p := pcAt 394) (by decide)
  have v5 : s5.getReg .x31 = (workWord s target 8) := raw5.trans ((m4 (workAddr target 8)) |>.trans (m3 (workAddr target 8)) |>.trans (m2 (workAddr target 8)) |>.trans (m1 (workAddr target 8)))
  let s6 := (s5.setReg .x30 ((workWord s base 48) * (workWord s target 8))).setPC (pcAt 395)
  have run6 : GuardedRuns regions s5 s6 1 2 := step_mul (s := s5) (idx := 394) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p5 rfl ((f5 .x30 (by decide)) |>.trans v4) v5
  have ⟨p6,v6,f6,m6⟩ := reg_write_spec (s := s5) (rd := .x30) (v := ((workWord s base 48) * (workWord s target 8))) (p := pcAt 395) (by decide)
  let s7 := (s6.setReg .x25 (((workWord s base 40) * (workWord s target 0)) + ((workWord s base 48) * (workWord s target 8)))).setPC (pcAt 396)
  have run7 : GuardedRuns regions s6 s7 1 1 := step_add (s := s6) (idx := 395) (rd := .x25) (rs1 := .x25) (rs2 := .x30) (by decide) p6 rfl ((f6 .x25 (by decide)) |>.trans (f5 .x25 (by decide)) |>.trans (f4 .x25 (by decide)) |>.trans v3) v6
  have ⟨p7,v7,f7,m7⟩ := reg_write_spec (s := s6) (rd := .x25) (v := (((workWord s base 40) * (workWord s target 0)) + ((workWord s base 48) * (workWord s target 8)))) (p := pcAt 396) (by decide)
  let s8 := (s7.setReg .x30 (workWord s7 base 56)).setPC (pcAt 397)
  have run8 : GuardedRuns regions s7 s8 1 1 := step_work_ld (s := s7) (idx := 396) (off := 56) (rd := .x30) (by decide) p7 ((f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p8,raw8,f8,m8⟩ := reg_write_spec (s := s7) (rd := .x30) (v := workWord s7 base 56) (p := pcAt 397) (by decide)
  have v8 : s8.getReg .x30 = (workWord s base 56) := raw8.trans ((m7 (workAddr base 56)) |>.trans (m6 (workAddr base 56)) |>.trans (m5 (workAddr base 56)) |>.trans (m4 (workAddr base 56)) |>.trans (m3 (workAddr base 56)) |>.trans (m2 (workAddr base 56)) |>.trans (m1 (workAddr base 56)))
  let s9 := (s8.setReg .x31 (workWord s8 target 16)).setPC (pcAt 398)
  have ⟨ac9,pe9⟩ := target_permits tSafe (off := 16) (by decide) (by decide)
  have run9 : GuardedRuns regions s8 s9 1 1 := step_ld (s := s8) (idx := 397) (rd := .x31) (rs1 := .x8) (off := 16) (addr := workAddr target 16) (by decide) p8 rfl (by unfold workAddr; rw [((f8 .x8 (by decide)) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht)] <;> rfl) pe9 ac9
  have ⟨p9,raw9,f9,m9⟩ := reg_write_spec (s := s8) (rd := .x31) (v := workWord s8 target 16) (p := pcAt 398) (by decide)
  have v9 : s9.getReg .x31 = (workWord s target 16) := raw9.trans ((m8 (workAddr target 16)) |>.trans (m7 (workAddr target 16)) |>.trans (m6 (workAddr target 16)) |>.trans (m5 (workAddr target 16)) |>.trans (m4 (workAddr target 16)) |>.trans (m3 (workAddr target 16)) |>.trans (m2 (workAddr target 16)) |>.trans (m1 (workAddr target 16)))
  let s10 := (s9.setReg .x30 ((workWord s base 56) * (workWord s target 16))).setPC (pcAt 399)
  have run10 : GuardedRuns regions s9 s10 1 2 := step_mul (s := s9) (idx := 398) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p9 rfl ((f9 .x30 (by decide)) |>.trans v8) v9
  have ⟨p10,v10,f10,m10⟩ := reg_write_spec (s := s9) (rd := .x30) (v := ((workWord s base 56) * (workWord s target 16))) (p := pcAt 399) (by decide)
  let s11 := (s10.setReg .x25 ((((workWord s base 40) * (workWord s target 0)) + ((workWord s base 48) * (workWord s target 8))) + ((workWord s base 56) * (workWord s target 16)))).setPC (pcAt 400)
  have run11 : GuardedRuns regions s10 s11 1 1 := step_add (s := s10) (idx := 399) (rd := .x25) (rs1 := .x25) (rs2 := .x30) (by decide) p10 rfl ((f10 .x25 (by decide)) |>.trans (f9 .x25 (by decide)) |>.trans (f8 .x25 (by decide)) |>.trans v7) v10
  have ⟨p11,v11,f11,m11⟩ := reg_write_spec (s := s10) (rd := .x25) (v := ((((workWord s base 40) * (workWord s target 0)) + ((workWord s base 48) * (workWord s target 8))) + ((workWord s base 56) * (workWord s target 16)))) (p := pcAt 400) (by decide)
  let s12 := (s11.setReg .x30 (workWord s11 base 64)).setPC (pcAt 401)
  have run12 : GuardedRuns regions s11 s12 1 1 := step_work_ld (s := s11) (idx := 400) (off := 64) (rd := .x30) (by decide) p11 ((f11 .x15 (by decide)) |>.trans (f10 .x15 (by decide)) |>.trans (f9 .x15 (by decide)) |>.trans (f8 .x15 (by decide)) |>.trans (f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p12,raw12,f12,m12⟩ := reg_write_spec (s := s11) (rd := .x30) (v := workWord s11 base 64) (p := pcAt 401) (by decide)
  have v12 : s12.getReg .x30 = (workWord s base 64) := raw12.trans ((m11 (workAddr base 64)) |>.trans (m10 (workAddr base 64)) |>.trans (m9 (workAddr base 64)) |>.trans (m8 (workAddr base 64)) |>.trans (m7 (workAddr base 64)) |>.trans (m6 (workAddr base 64)) |>.trans (m5 (workAddr base 64)) |>.trans (m4 (workAddr base 64)) |>.trans (m3 (workAddr base 64)) |>.trans (m2 (workAddr base 64)) |>.trans (m1 (workAddr base 64)))
  let s13 := (s12.setReg .x31 (workWord s12 target 24)).setPC (pcAt 402)
  have ⟨ac13,pe13⟩ := target_permits tSafe (off := 24) (by decide) (by decide)
  have run13 : GuardedRuns regions s12 s13 1 1 := step_ld (s := s12) (idx := 401) (rd := .x31) (rs1 := .x8) (off := 24) (addr := workAddr target 24) (by decide) p12 rfl (by unfold workAddr; rw [((f12 .x8 (by decide)) |>.trans (f11 .x8 (by decide)) |>.trans (f10 .x8 (by decide)) |>.trans (f9 .x8 (by decide)) |>.trans (f8 .x8 (by decide)) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht)] <;> rfl) pe13 ac13
  have ⟨p13,raw13,f13,m13⟩ := reg_write_spec (s := s12) (rd := .x31) (v := workWord s12 target 24) (p := pcAt 402) (by decide)
  have v13 : s13.getReg .x31 = (workWord s target 24) := raw13.trans ((m12 (workAddr target 24)) |>.trans (m11 (workAddr target 24)) |>.trans (m10 (workAddr target 24)) |>.trans (m9 (workAddr target 24)) |>.trans (m8 (workAddr target 24)) |>.trans (m7 (workAddr target 24)) |>.trans (m6 (workAddr target 24)) |>.trans (m5 (workAddr target 24)) |>.trans (m4 (workAddr target 24)) |>.trans (m3 (workAddr target 24)) |>.trans (m2 (workAddr target 24)) |>.trans (m1 (workAddr target 24)))
  let s14 := (s13.setReg .x30 ((workWord s base 64) * (workWord s target 24))).setPC (pcAt 403)
  have run14 : GuardedRuns regions s13 s14 1 2 := step_mul (s := s13) (idx := 402) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p13 rfl ((f13 .x30 (by decide)) |>.trans v12) v13
  have ⟨p14,v14,f14,m14⟩ := reg_write_spec (s := s13) (rd := .x30) (v := ((workWord s base 64) * (workWord s target 24))) (p := pcAt 403) (by decide)
  let s15 := (s14.setReg .x25 (((((workWord s base 40) * (workWord s target 0)) + ((workWord s base 48) * (workWord s target 8))) + ((workWord s base 56) * (workWord s target 16))) + ((workWord s base 64) * (workWord s target 24)))).setPC (pcAt 404)
  have run15 : GuardedRuns regions s14 s15 1 1 := step_add (s := s14) (idx := 403) (rd := .x25) (rs1 := .x25) (rs2 := .x30) (by decide) p14 rfl ((f14 .x25 (by decide)) |>.trans (f13 .x25 (by decide)) |>.trans (f12 .x25 (by decide)) |>.trans v11) v14
  have ⟨p15,v15,f15,m15⟩ := reg_write_spec (s := s14) (rd := .x25) (v := (((((workWord s base 40) * (workWord s target 0)) + ((workWord s base 48) * (workWord s target 8))) + ((workWord s base 56) * (workWord s target 16))) + ((workWord s base 64) * (workWord s target 24)))) (p := pcAt 404) (by decide)
  refine ⟨s15,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9 |>.thenDo run10 |>.thenDo run11 |>.thenDo run12 |>.thenDo run13 |>.thenDo run14 |>.thenDo run15,p15,?_,?_,?_⟩
  · exact v15
  · intro r hr
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    have h25 : r ≠ .x25 := by intro h; apply hr; simp [h]
    exact (f15 r h25) |>.trans (f14 r h30) |>.trans (f13 r h31) |>.trans (f12 r h30) |>.trans (f11 r h25) |>.trans (f10 r h30) |>.trans (f9 r h31) |>.trans (f8 r h30) |>.trans (f7 r h25) |>.trans (f6 r h30) |>.trans (f5 r h31) |>.trans (f4 r h30) |>.trans (f3 r h25) |>.trans (f2 r h31) |>.trans (f1 r h30)
  · intro a
    exact (m15 a) |>.trans (m14 a) |>.trans (m13 a) |>.trans (m12 a) |>.trans (m11 a) |>.trans (m10 a) |>.trans (m9 a) |>.trans (m8 a) |>.trans (m7 a) |>.trans (m6 a) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Verified exact instructions 404 through 418. -/
theorem dot4_404 {regions : MemoryRegions} {s : State} {base target : Word}
    (hpc : s.pc = pcAt 404) (hb : s.getReg .x15 = base) (ht : s.getReg .x8 = target)
    (safe : ScratchSafe regions base) (tSafe : TargetSafe regions target) :
    ∃ t, GuardedRuns regions s t 15 19 ∧ t.pc = pcAt 419 ∧
      t.getReg .x26 = dotWord s base target 80 ∧
      (∀ r : Reg, r ∉ ([.x30,.x31,.x26] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  let s1 := (s.setReg .x30 (workWord s base 80)).setPC (pcAt 405)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_ld (s := s) (idx := 404) (off := 80) (rd := .x30) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,raw1,f1,m1⟩ := reg_write_spec (s := s) (rd := .x30) (v := workWord s base 80) (p := pcAt 405) (by decide)
  have v1 : s1.getReg .x30 = (workWord s base 80) := raw1.trans rfl
  let s2 := (s1.setReg .x31 (workWord s1 target 0)).setPC (pcAt 406)
  have ⟨ac2,pe2⟩ := target_permits tSafe (off := 0) (by decide) (by decide)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_ld (s := s1) (idx := 405) (rd := .x31) (rs1 := .x8) (off := 0) (addr := workAddr target 0) (by decide) p1 rfl (by unfold workAddr; rw [((f1 .x8 (by decide)) |>.trans ht)] <;> rfl) pe2 ac2
  have ⟨p2,raw2,f2,m2⟩ := reg_write_spec (s := s1) (rd := .x31) (v := workWord s1 target 0) (p := pcAt 406) (by decide)
  have v2 : s2.getReg .x31 = (workWord s target 0) := raw2.trans ((m1 (workAddr target 0)))
  let s3 := (s2.setReg .x26 ((workWord s base 80) * (workWord s target 0))).setPC (pcAt 407)
  have run3 : GuardedRuns regions s2 s3 1 2 := step_mul (s := s2) (idx := 406) (rd := .x26) (rs1 := .x30) (rs2 := .x31) (by decide) p2 rfl ((f2 .x30 (by decide)) |>.trans v1) v2
  have ⟨p3,v3,f3,m3⟩ := reg_write_spec (s := s2) (rd := .x26) (v := ((workWord s base 80) * (workWord s target 0))) (p := pcAt 407) (by decide)
  let s4 := (s3.setReg .x30 (workWord s3 base 88)).setPC (pcAt 408)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_work_ld (s := s3) (idx := 407) (off := 88) (rd := .x30) (by decide) p3 ((f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p4,raw4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x30) (v := workWord s3 base 88) (p := pcAt 408) (by decide)
  have v4 : s4.getReg .x30 = (workWord s base 88) := raw4.trans ((m3 (workAddr base 88)) |>.trans (m2 (workAddr base 88)) |>.trans (m1 (workAddr base 88)))
  let s5 := (s4.setReg .x31 (workWord s4 target 8)).setPC (pcAt 409)
  have ⟨ac5,pe5⟩ := target_permits tSafe (off := 8) (by decide) (by decide)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_ld (s := s4) (idx := 408) (rd := .x31) (rs1 := .x8) (off := 8) (addr := workAddr target 8) (by decide) p4 rfl (by unfold workAddr; rw [((f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht)] <;> rfl) pe5 ac5
  have ⟨p5,raw5,f5,m5⟩ := reg_write_spec (s := s4) (rd := .x31) (v := workWord s4 target 8) (p := pcAt 409) (by decide)
  have v5 : s5.getReg .x31 = (workWord s target 8) := raw5.trans ((m4 (workAddr target 8)) |>.trans (m3 (workAddr target 8)) |>.trans (m2 (workAddr target 8)) |>.trans (m1 (workAddr target 8)))
  let s6 := (s5.setReg .x30 ((workWord s base 88) * (workWord s target 8))).setPC (pcAt 410)
  have run6 : GuardedRuns regions s5 s6 1 2 := step_mul (s := s5) (idx := 409) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p5 rfl ((f5 .x30 (by decide)) |>.trans v4) v5
  have ⟨p6,v6,f6,m6⟩ := reg_write_spec (s := s5) (rd := .x30) (v := ((workWord s base 88) * (workWord s target 8))) (p := pcAt 410) (by decide)
  let s7 := (s6.setReg .x26 (((workWord s base 80) * (workWord s target 0)) + ((workWord s base 88) * (workWord s target 8)))).setPC (pcAt 411)
  have run7 : GuardedRuns regions s6 s7 1 1 := step_add (s := s6) (idx := 410) (rd := .x26) (rs1 := .x26) (rs2 := .x30) (by decide) p6 rfl ((f6 .x26 (by decide)) |>.trans (f5 .x26 (by decide)) |>.trans (f4 .x26 (by decide)) |>.trans v3) v6
  have ⟨p7,v7,f7,m7⟩ := reg_write_spec (s := s6) (rd := .x26) (v := (((workWord s base 80) * (workWord s target 0)) + ((workWord s base 88) * (workWord s target 8)))) (p := pcAt 411) (by decide)
  let s8 := (s7.setReg .x30 (workWord s7 base 96)).setPC (pcAt 412)
  have run8 : GuardedRuns regions s7 s8 1 1 := step_work_ld (s := s7) (idx := 411) (off := 96) (rd := .x30) (by decide) p7 ((f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p8,raw8,f8,m8⟩ := reg_write_spec (s := s7) (rd := .x30) (v := workWord s7 base 96) (p := pcAt 412) (by decide)
  have v8 : s8.getReg .x30 = (workWord s base 96) := raw8.trans ((m7 (workAddr base 96)) |>.trans (m6 (workAddr base 96)) |>.trans (m5 (workAddr base 96)) |>.trans (m4 (workAddr base 96)) |>.trans (m3 (workAddr base 96)) |>.trans (m2 (workAddr base 96)) |>.trans (m1 (workAddr base 96)))
  let s9 := (s8.setReg .x31 (workWord s8 target 16)).setPC (pcAt 413)
  have ⟨ac9,pe9⟩ := target_permits tSafe (off := 16) (by decide) (by decide)
  have run9 : GuardedRuns regions s8 s9 1 1 := step_ld (s := s8) (idx := 412) (rd := .x31) (rs1 := .x8) (off := 16) (addr := workAddr target 16) (by decide) p8 rfl (by unfold workAddr; rw [((f8 .x8 (by decide)) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht)] <;> rfl) pe9 ac9
  have ⟨p9,raw9,f9,m9⟩ := reg_write_spec (s := s8) (rd := .x31) (v := workWord s8 target 16) (p := pcAt 413) (by decide)
  have v9 : s9.getReg .x31 = (workWord s target 16) := raw9.trans ((m8 (workAddr target 16)) |>.trans (m7 (workAddr target 16)) |>.trans (m6 (workAddr target 16)) |>.trans (m5 (workAddr target 16)) |>.trans (m4 (workAddr target 16)) |>.trans (m3 (workAddr target 16)) |>.trans (m2 (workAddr target 16)) |>.trans (m1 (workAddr target 16)))
  let s10 := (s9.setReg .x30 ((workWord s base 96) * (workWord s target 16))).setPC (pcAt 414)
  have run10 : GuardedRuns regions s9 s10 1 2 := step_mul (s := s9) (idx := 413) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p9 rfl ((f9 .x30 (by decide)) |>.trans v8) v9
  have ⟨p10,v10,f10,m10⟩ := reg_write_spec (s := s9) (rd := .x30) (v := ((workWord s base 96) * (workWord s target 16))) (p := pcAt 414) (by decide)
  let s11 := (s10.setReg .x26 ((((workWord s base 80) * (workWord s target 0)) + ((workWord s base 88) * (workWord s target 8))) + ((workWord s base 96) * (workWord s target 16)))).setPC (pcAt 415)
  have run11 : GuardedRuns regions s10 s11 1 1 := step_add (s := s10) (idx := 414) (rd := .x26) (rs1 := .x26) (rs2 := .x30) (by decide) p10 rfl ((f10 .x26 (by decide)) |>.trans (f9 .x26 (by decide)) |>.trans (f8 .x26 (by decide)) |>.trans v7) v10
  have ⟨p11,v11,f11,m11⟩ := reg_write_spec (s := s10) (rd := .x26) (v := ((((workWord s base 80) * (workWord s target 0)) + ((workWord s base 88) * (workWord s target 8))) + ((workWord s base 96) * (workWord s target 16)))) (p := pcAt 415) (by decide)
  let s12 := (s11.setReg .x30 (workWord s11 base 104)).setPC (pcAt 416)
  have run12 : GuardedRuns regions s11 s12 1 1 := step_work_ld (s := s11) (idx := 415) (off := 104) (rd := .x30) (by decide) p11 ((f11 .x15 (by decide)) |>.trans (f10 .x15 (by decide)) |>.trans (f9 .x15 (by decide)) |>.trans (f8 .x15 (by decide)) |>.trans (f7 .x15 (by decide)) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15 (by decide)) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15 (by decide)) |>.trans (f2 .x15 (by decide)) |>.trans (f1 .x15 (by decide)) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p12,raw12,f12,m12⟩ := reg_write_spec (s := s11) (rd := .x30) (v := workWord s11 base 104) (p := pcAt 416) (by decide)
  have v12 : s12.getReg .x30 = (workWord s base 104) := raw12.trans ((m11 (workAddr base 104)) |>.trans (m10 (workAddr base 104)) |>.trans (m9 (workAddr base 104)) |>.trans (m8 (workAddr base 104)) |>.trans (m7 (workAddr base 104)) |>.trans (m6 (workAddr base 104)) |>.trans (m5 (workAddr base 104)) |>.trans (m4 (workAddr base 104)) |>.trans (m3 (workAddr base 104)) |>.trans (m2 (workAddr base 104)) |>.trans (m1 (workAddr base 104)))
  let s13 := (s12.setReg .x31 (workWord s12 target 24)).setPC (pcAt 417)
  have ⟨ac13,pe13⟩ := target_permits tSafe (off := 24) (by decide) (by decide)
  have run13 : GuardedRuns regions s12 s13 1 1 := step_ld (s := s12) (idx := 416) (rd := .x31) (rs1 := .x8) (off := 24) (addr := workAddr target 24) (by decide) p12 rfl (by unfold workAddr; rw [((f12 .x8 (by decide)) |>.trans (f11 .x8 (by decide)) |>.trans (f10 .x8 (by decide)) |>.trans (f9 .x8 (by decide)) |>.trans (f8 .x8 (by decide)) |>.trans (f7 .x8 (by decide)) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8 (by decide)) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8 (by decide)) |>.trans (f2 .x8 (by decide)) |>.trans (f1 .x8 (by decide)) |>.trans ht)] <;> rfl) pe13 ac13
  have ⟨p13,raw13,f13,m13⟩ := reg_write_spec (s := s12) (rd := .x31) (v := workWord s12 target 24) (p := pcAt 417) (by decide)
  have v13 : s13.getReg .x31 = (workWord s target 24) := raw13.trans ((m12 (workAddr target 24)) |>.trans (m11 (workAddr target 24)) |>.trans (m10 (workAddr target 24)) |>.trans (m9 (workAddr target 24)) |>.trans (m8 (workAddr target 24)) |>.trans (m7 (workAddr target 24)) |>.trans (m6 (workAddr target 24)) |>.trans (m5 (workAddr target 24)) |>.trans (m4 (workAddr target 24)) |>.trans (m3 (workAddr target 24)) |>.trans (m2 (workAddr target 24)) |>.trans (m1 (workAddr target 24)))
  let s14 := (s13.setReg .x30 ((workWord s base 104) * (workWord s target 24))).setPC (pcAt 418)
  have run14 : GuardedRuns regions s13 s14 1 2 := step_mul (s := s13) (idx := 417) (rd := .x30) (rs1 := .x30) (rs2 := .x31) (by decide) p13 rfl ((f13 .x30 (by decide)) |>.trans v12) v13
  have ⟨p14,v14,f14,m14⟩ := reg_write_spec (s := s13) (rd := .x30) (v := ((workWord s base 104) * (workWord s target 24))) (p := pcAt 418) (by decide)
  let s15 := (s14.setReg .x26 (((((workWord s base 80) * (workWord s target 0)) + ((workWord s base 88) * (workWord s target 8))) + ((workWord s base 96) * (workWord s target 16))) + ((workWord s base 104) * (workWord s target 24)))).setPC (pcAt 419)
  have run15 : GuardedRuns regions s14 s15 1 1 := step_add (s := s14) (idx := 418) (rd := .x26) (rs1 := .x26) (rs2 := .x30) (by decide) p14 rfl ((f14 .x26 (by decide)) |>.trans (f13 .x26 (by decide)) |>.trans (f12 .x26 (by decide)) |>.trans v11) v14
  have ⟨p15,v15,f15,m15⟩ := reg_write_spec (s := s14) (rd := .x26) (v := (((((workWord s base 80) * (workWord s target 0)) + ((workWord s base 88) * (workWord s target 8))) + ((workWord s base 96) * (workWord s target 16))) + ((workWord s base 104) * (workWord s target 24)))) (p := pcAt 419) (by decide)
  refine ⟨s15,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9 |>.thenDo run10 |>.thenDo run11 |>.thenDo run12 |>.thenDo run13 |>.thenDo run14 |>.thenDo run15,p15,?_,?_,?_⟩
  · exact v15
  · intro r hr
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    have h26 : r ≠ .x26 := by intro h; apply hr; simp [h]
    exact (f15 r h26) |>.trans (f14 r h30) |>.trans (f13 r h31) |>.trans (f12 r h30) |>.trans (f11 r h26) |>.trans (f10 r h30) |>.trans (f9 r h31) |>.trans (f8 r h30) |>.trans (f7 r h26) |>.trans (f6 r h30) |>.trans (f5 r h31) |>.trans (f4 r h30) |>.trans (f3 r h26) |>.trans (f2 r h31) |>.trans (f1 r h30)
  · intro a
    exact (m15 a) |>.trans (m14 a) |>.trans (m13 a) |>.trans (m12 a) |>.trans (m11 a) |>.trans (m10 a) |>.trans (m9 a) |>.trans (m8 a) |>.trans (m7 a) |>.trans (m6 a) |>.trans (m5 a) |>.trans (m4 a) |>.trans (m3 a) |>.trans (m2 a) |>.trans (m1 a)

/-- Verified exact instructions 419 through 436. -/
theorem gram_cache_setup {regions : MemoryRegions} {s : State} {base target : Word}
    (hpc : s.pc = pcAt 419) (hb : s.getReg .x15 = base) (ht : s.getReg .x8 = target)
    (safe : ScratchSafe regions base) (tSafe : TargetSafe regions target) (record : TargetRecord base target) :
    ∃ t, GuardedRuns regions s t 18 18 ∧ t.pc = pcAt 437 ∧
      GramCache t base ∧
      t.getReg .x21 = (s.getReg .x21).sshiftRight 1 ∧
      t.getReg .x22 = (s.getReg .x22).sshiftRight 1 ∧
      t.getReg .x23 = (s.getReg .x23).sshiftRight 1 ∧
      workWord t base 160 = (s.getReg .x18) ∧
      workWord t base 168 = (s.getReg .x19) ∧
      workWord t base 176 = (s.getReg .x20) ∧
      workWord t base 184 = (BitVec.sshiftRight (s.getReg .x21) 1) ∧
      workWord t base 192 = (BitVec.sshiftRight (s.getReg .x22) 1) ∧
      workWord t base 200 = (BitVec.sshiftRight (s.getReg .x23) 1) ∧
      workWord t base 208 = (s.getReg .x24) ∧
      workWord t base 216 = (s.getReg .x25) ∧
      workWord t base 224 = (s.getReg .x26) ∧
      workWord t base 232 = (workWord s target 32) ∧
      workWord t base 376 = (workWord s target 32) ∧
      workWord t base 384 = 0#64 ∧
      workWord t base 392 = 0#64 ∧
      workWord t base 400 = 0#64 ∧
      (∀ r : Reg, r ∉ ([.x21,.x22,.x23,.x30] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a : Word, a ∉ ([workAddr base 160,workAddr base 168,workAddr base 176,workAddr base 184,workAddr base 192,workAddr base 200,workAddr base 208,workAddr base 216,workAddr base 224,workAddr base 232,workAddr base 376,workAddr base 384,workAddr base 392,workAddr base 400] : List Word) → t.getMem a = s.getMem a) := by
  let s1 := (s.setMem (workAddr base 160) (s.getReg .x18)).setPC (pcAt 420)
  have run1 : GuardedRuns regions s s1 1 1 := step_work_sd (s := s) (idx := 419) (off := 160) (rs := .x18) (by decide) hpc hb safe (by decide) (by decide) rfl
  have ⟨p1,f1,v1,m1⟩ := mem_write_spec (s := s) (addr := workAddr base 160) (v := s.getReg .x18) (p := pcAt 420)
  have stored1 : workWord s1 base 160 = (s.getReg .x18) := v1.trans (rfl)
  let s2 := (s1.setMem (workAddr base 168) (s1.getReg .x19)).setPC (pcAt 421)
  have run2 : GuardedRuns regions s1 s2 1 1 := step_work_sd (s := s1) (idx := 420) (off := 168) (rs := .x19) (by decide) p1 ((f1 .x15) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p2,f2,v2,m2⟩ := mem_write_spec (s := s1) (addr := workAddr base 168) (v := s1.getReg .x19) (p := pcAt 421)
  have stored2 : workWord s2 base 168 = (s.getReg .x19) := v2.trans (((f1 .x19) |>.trans rfl))
  let s3 := (s2.setMem (workAddr base 176) (s2.getReg .x20)).setPC (pcAt 422)
  have run3 : GuardedRuns regions s2 s3 1 1 := step_work_sd (s := s2) (idx := 421) (off := 176) (rs := .x20) (by decide) p2 ((f2 .x15) |>.trans (f1 .x15) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p3,f3,v3,m3⟩ := mem_write_spec (s := s2) (addr := workAddr base 176) (v := s2.getReg .x20) (p := pcAt 422)
  have stored3 : workWord s3 base 176 = (s.getReg .x20) := v3.trans (((f2 .x20) |>.trans (f1 .x20) |>.trans rfl))
  let s4 := (s3.setReg .x21 (BitVec.sshiftRight (s.getReg .x21) 1)).setPC (pcAt 423)
  have run4 : GuardedRuns regions s3 s4 1 1 := step_srai (s := s3) (idx := 422) (rd := .x21) (rs1 := .x21) (sh := 1) (by decide) p3 rfl ((f3 .x21) |>.trans (f2 .x21) |>.trans (f1 .x21) |>.trans rfl)
  have ⟨p4,v4,f4,m4⟩ := reg_write_spec (s := s3) (rd := .x21) (v := (BitVec.sshiftRight (s.getReg .x21) 1)) (p := pcAt 423) (by decide)
  let s5 := (s4.setMem (workAddr base 184) (s4.getReg .x21)).setPC (pcAt 424)
  have run5 : GuardedRuns regions s4 s5 1 1 := step_work_sd (s := s4) (idx := 423) (off := 184) (rs := .x21) (by decide) p4 ((f4 .x15 (by decide)) |>.trans (f3 .x15) |>.trans (f2 .x15) |>.trans (f1 .x15) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p5,f5,v5,m5⟩ := mem_write_spec (s := s4) (addr := workAddr base 184) (v := s4.getReg .x21) (p := pcAt 424)
  have stored5 : workWord s5 base 184 = (BitVec.sshiftRight (s.getReg .x21) 1) := v5.trans (v4)
  let s6 := (s5.setReg .x22 (BitVec.sshiftRight (s.getReg .x22) 1)).setPC (pcAt 425)
  have run6 : GuardedRuns regions s5 s6 1 1 := step_srai (s := s5) (idx := 424) (rd := .x22) (rs1 := .x22) (sh := 1) (by decide) p5 rfl ((f5 .x22) |>.trans (f4 .x22 (by decide)) |>.trans (f3 .x22) |>.trans (f2 .x22) |>.trans (f1 .x22) |>.trans rfl)
  have ⟨p6,v6,f6,m6⟩ := reg_write_spec (s := s5) (rd := .x22) (v := (BitVec.sshiftRight (s.getReg .x22) 1)) (p := pcAt 425) (by decide)
  let s7 := (s6.setMem (workAddr base 192) (s6.getReg .x22)).setPC (pcAt 426)
  have run7 : GuardedRuns regions s6 s7 1 1 := step_work_sd (s := s6) (idx := 425) (off := 192) (rs := .x22) (by decide) p6 ((f6 .x15 (by decide)) |>.trans (f5 .x15) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15) |>.trans (f2 .x15) |>.trans (f1 .x15) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p7,f7,v7,m7⟩ := mem_write_spec (s := s6) (addr := workAddr base 192) (v := s6.getReg .x22) (p := pcAt 426)
  have stored7 : workWord s7 base 192 = (BitVec.sshiftRight (s.getReg .x22) 1) := v7.trans (v6)
  let s8 := (s7.setReg .x23 (BitVec.sshiftRight (s.getReg .x23) 1)).setPC (pcAt 427)
  have run8 : GuardedRuns regions s7 s8 1 1 := step_srai (s := s7) (idx := 426) (rd := .x23) (rs1 := .x23) (sh := 1) (by decide) p7 rfl ((f7 .x23) |>.trans (f6 .x23 (by decide)) |>.trans (f5 .x23) |>.trans (f4 .x23 (by decide)) |>.trans (f3 .x23) |>.trans (f2 .x23) |>.trans (f1 .x23) |>.trans rfl)
  have ⟨p8,v8,f8,m8⟩ := reg_write_spec (s := s7) (rd := .x23) (v := (BitVec.sshiftRight (s.getReg .x23) 1)) (p := pcAt 427) (by decide)
  let s9 := (s8.setMem (workAddr base 200) (s8.getReg .x23)).setPC (pcAt 428)
  have run9 : GuardedRuns regions s8 s9 1 1 := step_work_sd (s := s8) (idx := 427) (off := 200) (rs := .x23) (by decide) p8 ((f8 .x15 (by decide)) |>.trans (f7 .x15) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15) |>.trans (f2 .x15) |>.trans (f1 .x15) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p9,f9,v9,m9⟩ := mem_write_spec (s := s8) (addr := workAddr base 200) (v := s8.getReg .x23) (p := pcAt 428)
  have stored9 : workWord s9 base 200 = (BitVec.sshiftRight (s.getReg .x23) 1) := v9.trans (v8)
  let s10 := (s9.setMem (workAddr base 208) (s9.getReg .x24)).setPC (pcAt 429)
  have run10 : GuardedRuns regions s9 s10 1 1 := step_work_sd (s := s9) (idx := 428) (off := 208) (rs := .x24) (by decide) p9 ((f9 .x15) |>.trans (f8 .x15 (by decide)) |>.trans (f7 .x15) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15) |>.trans (f2 .x15) |>.trans (f1 .x15) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p10,f10,v10,m10⟩ := mem_write_spec (s := s9) (addr := workAddr base 208) (v := s9.getReg .x24) (p := pcAt 429)
  have stored10 : workWord s10 base 208 = (s.getReg .x24) := v10.trans (((f9 .x24) |>.trans (f8 .x24 (by decide)) |>.trans (f7 .x24) |>.trans (f6 .x24 (by decide)) |>.trans (f5 .x24) |>.trans (f4 .x24 (by decide)) |>.trans (f3 .x24) |>.trans (f2 .x24) |>.trans (f1 .x24) |>.trans rfl))
  let s11 := (s10.setMem (workAddr base 216) (s10.getReg .x25)).setPC (pcAt 430)
  have run11 : GuardedRuns regions s10 s11 1 1 := step_work_sd (s := s10) (idx := 429) (off := 216) (rs := .x25) (by decide) p10 ((f10 .x15) |>.trans (f9 .x15) |>.trans (f8 .x15 (by decide)) |>.trans (f7 .x15) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15) |>.trans (f2 .x15) |>.trans (f1 .x15) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p11,f11,v11,m11⟩ := mem_write_spec (s := s10) (addr := workAddr base 216) (v := s10.getReg .x25) (p := pcAt 430)
  have stored11 : workWord s11 base 216 = (s.getReg .x25) := v11.trans (((f10 .x25) |>.trans (f9 .x25) |>.trans (f8 .x25 (by decide)) |>.trans (f7 .x25) |>.trans (f6 .x25 (by decide)) |>.trans (f5 .x25) |>.trans (f4 .x25 (by decide)) |>.trans (f3 .x25) |>.trans (f2 .x25) |>.trans (f1 .x25) |>.trans rfl))
  let s12 := (s11.setMem (workAddr base 224) (s11.getReg .x26)).setPC (pcAt 431)
  have run12 : GuardedRuns regions s11 s12 1 1 := step_work_sd (s := s11) (idx := 430) (off := 224) (rs := .x26) (by decide) p11 ((f11 .x15) |>.trans (f10 .x15) |>.trans (f9 .x15) |>.trans (f8 .x15 (by decide)) |>.trans (f7 .x15) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15) |>.trans (f2 .x15) |>.trans (f1 .x15) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p12,f12,v12,m12⟩ := mem_write_spec (s := s11) (addr := workAddr base 224) (v := s11.getReg .x26) (p := pcAt 431)
  have stored12 : workWord s12 base 224 = (s.getReg .x26) := v12.trans (((f11 .x26) |>.trans (f10 .x26) |>.trans (f9 .x26) |>.trans (f8 .x26 (by decide)) |>.trans (f7 .x26) |>.trans (f6 .x26 (by decide)) |>.trans (f5 .x26) |>.trans (f4 .x26 (by decide)) |>.trans (f3 .x26) |>.trans (f2 .x26) |>.trans (f1 .x26) |>.trans rfl))
  let s13 := (s12.setReg .x30 (workWord s12 target 32)).setPC (pcAt 432)
  have ⟨ac13,pe13⟩ := target_permits tSafe (off := 32) (by decide) (by decide)
  have run13 : GuardedRuns regions s12 s13 1 1 := step_ld (s := s12) (idx := 431) (rd := .x30) (rs1 := .x8) (off := 32) (addr := workAddr target 32) (by decide) p12 rfl (by unfold workAddr; rw [((f12 .x8) |>.trans (f11 .x8) |>.trans (f10 .x8) |>.trans (f9 .x8) |>.trans (f8 .x8 (by decide)) |>.trans (f7 .x8) |>.trans (f6 .x8 (by decide)) |>.trans (f5 .x8) |>.trans (f4 .x8 (by decide)) |>.trans (f3 .x8) |>.trans (f2 .x8) |>.trans (f1 .x8) |>.trans ht)] <;> rfl) pe13 ac13
  have ⟨p13,raw13,f13,m13⟩ := reg_write_spec (s := s12) (rd := .x30) (v := workWord s12 target 32) (p := pcAt 432) (by decide)
  have v13 : s13.getReg .x30 = (workWord s target 32) := raw13.trans ((m12 (workAddr target 32) (target_norm_disjoint record (by decide) (by decide))) |>.trans (m11 (workAddr target 32) (target_norm_disjoint record (by decide) (by decide))) |>.trans (m10 (workAddr target 32) (target_norm_disjoint record (by decide) (by decide))) |>.trans (m9 (workAddr target 32) (target_norm_disjoint record (by decide) (by decide))) |>.trans (m8 (workAddr target 32)) |>.trans (m7 (workAddr target 32) (target_norm_disjoint record (by decide) (by decide))) |>.trans (m6 (workAddr target 32)) |>.trans (m5 (workAddr target 32) (target_norm_disjoint record (by decide) (by decide))) |>.trans (m4 (workAddr target 32)) |>.trans (m3 (workAddr target 32) (target_norm_disjoint record (by decide) (by decide))) |>.trans (m2 (workAddr target 32) (target_norm_disjoint record (by decide) (by decide))) |>.trans (m1 (workAddr target 32) (target_norm_disjoint record (by decide) (by decide))))
  let s14 := (s13.setMem (workAddr base 232) (s13.getReg .x30)).setPC (pcAt 433)
  have run14 : GuardedRuns regions s13 s14 1 1 := step_work_sd (s := s13) (idx := 432) (off := 232) (rs := .x30) (by decide) p13 ((f13 .x15 (by decide)) |>.trans (f12 .x15) |>.trans (f11 .x15) |>.trans (f10 .x15) |>.trans (f9 .x15) |>.trans (f8 .x15 (by decide)) |>.trans (f7 .x15) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15) |>.trans (f2 .x15) |>.trans (f1 .x15) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p14,f14,v14,m14⟩ := mem_write_spec (s := s13) (addr := workAddr base 232) (v := s13.getReg .x30) (p := pcAt 433)
  have stored14 : workWord s14 base 232 = (workWord s target 32) := v14.trans (v13)
  let s15 := (s14.setMem (workAddr base 376) (s14.getReg .x30)).setPC (pcAt 434)
  have run15 : GuardedRuns regions s14 s15 1 1 := step_work_sd (s := s14) (idx := 433) (off := 376) (rs := .x30) (by decide) p14 ((f14 .x15) |>.trans (f13 .x15 (by decide)) |>.trans (f12 .x15) |>.trans (f11 .x15) |>.trans (f10 .x15) |>.trans (f9 .x15) |>.trans (f8 .x15 (by decide)) |>.trans (f7 .x15) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15) |>.trans (f2 .x15) |>.trans (f1 .x15) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p15,f15,v15,m15⟩ := mem_write_spec (s := s14) (addr := workAddr base 376) (v := s14.getReg .x30) (p := pcAt 434)
  have stored15 : workWord s15 base 376 = (workWord s target 32) := v15.trans (((f14 .x30) |>.trans v13))
  let s16 := (s15.setMem (workAddr base 384) (s15.getReg .x0)).setPC (pcAt 435)
  have run16 : GuardedRuns regions s15 s16 1 1 := step_work_sd (s := s15) (idx := 434) (off := 384) (rs := .x0) (by decide) p15 ((f15 .x15) |>.trans (f14 .x15) |>.trans (f13 .x15 (by decide)) |>.trans (f12 .x15) |>.trans (f11 .x15) |>.trans (f10 .x15) |>.trans (f9 .x15) |>.trans (f8 .x15 (by decide)) |>.trans (f7 .x15) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15) |>.trans (f2 .x15) |>.trans (f1 .x15) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p16,f16,v16,m16⟩ := mem_write_spec (s := s15) (addr := workAddr base 384) (v := s15.getReg .x0) (p := pcAt 435)
  have stored16 : workWord s16 base 384 = 0#64 := v16.trans (by simp)
  let s17 := (s16.setMem (workAddr base 392) (s16.getReg .x0)).setPC (pcAt 436)
  have run17 : GuardedRuns regions s16 s17 1 1 := step_work_sd (s := s16) (idx := 435) (off := 392) (rs := .x0) (by decide) p16 ((f16 .x15) |>.trans (f15 .x15) |>.trans (f14 .x15) |>.trans (f13 .x15 (by decide)) |>.trans (f12 .x15) |>.trans (f11 .x15) |>.trans (f10 .x15) |>.trans (f9 .x15) |>.trans (f8 .x15 (by decide)) |>.trans (f7 .x15) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15) |>.trans (f2 .x15) |>.trans (f1 .x15) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p17,f17,v17,m17⟩ := mem_write_spec (s := s16) (addr := workAddr base 392) (v := s16.getReg .x0) (p := pcAt 436)
  have stored17 : workWord s17 base 392 = 0#64 := v17.trans (by simp)
  let s18 := (s17.setMem (workAddr base 400) (s17.getReg .x0)).setPC (pcAt 437)
  have run18 : GuardedRuns regions s17 s18 1 1 := step_work_sd (s := s17) (idx := 436) (off := 400) (rs := .x0) (by decide) p17 ((f17 .x15) |>.trans (f16 .x15) |>.trans (f15 .x15) |>.trans (f14 .x15) |>.trans (f13 .x15 (by decide)) |>.trans (f12 .x15) |>.trans (f11 .x15) |>.trans (f10 .x15) |>.trans (f9 .x15) |>.trans (f8 .x15 (by decide)) |>.trans (f7 .x15) |>.trans (f6 .x15 (by decide)) |>.trans (f5 .x15) |>.trans (f4 .x15 (by decide)) |>.trans (f3 .x15) |>.trans (f2 .x15) |>.trans (f1 .x15) |>.trans hb) safe (by decide) (by decide) rfl
  have ⟨p18,f18,v18,m18⟩ := mem_write_spec (s := s17) (addr := workAddr base 400) (v := s17.getReg .x0) (p := pcAt 437)
  have stored18 : workWord s18 base 400 = 0#64 := v18.trans (by simp)
  refine ⟨s18,run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9 |>.thenDo run10 |>.thenDo run11 |>.thenDo run12 |>.thenDo run13 |>.thenDo run14 |>.thenDo run15 |>.thenDo run16 |>.thenDo run17 |>.thenDo run18,p18,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold GramCache
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact (((m18 (workAddr base 176) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m17 (workAddr base 176) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m16 (workAddr base 176) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m15 (workAddr base 176) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m14 (workAddr base 176) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m13 (workAddr base 176)) |>.trans (m12 (workAddr base 176) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m11 (workAddr base 176) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m10 (workAddr base 176) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m9 (workAddr base 176) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m8 (workAddr base 176)) |>.trans (m7 (workAddr base 176) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m6 (workAddr base 176)) |>.trans (m5 (workAddr base 176) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m4 (workAddr base 176)))).trans (stored3.trans (((f18 .x20) |>.trans (f17 .x20) |>.trans (f16 .x20) |>.trans (f15 .x20) |>.trans (f14 .x20) |>.trans (f13 .x20 (by decide)) |>.trans (f12 .x20) |>.trans (f11 .x20) |>.trans (f10 .x20) |>.trans (f9 .x20) |>.trans (f8 .x20 (by decide)) |>.trans (f7 .x20) |>.trans (f6 .x20 (by decide)) |>.trans (f5 .x20) |>.trans (f4 .x20 (by decide)) |>.trans (f3 .x20) |>.trans (f2 .x20) |>.trans (f1 .x20) |>.trans rfl)).symm)
    · exact (((m18 (workAddr base 192) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m17 (workAddr base 192) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m16 (workAddr base 192) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m15 (workAddr base 192) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m14 (workAddr base 192) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m13 (workAddr base 192)) |>.trans (m12 (workAddr base 192) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m11 (workAddr base 192) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m10 (workAddr base 192) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m9 (workAddr base 192) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m8 (workAddr base 192)))).trans (stored7.trans (((f18 .x22) |>.trans (f17 .x22) |>.trans (f16 .x22) |>.trans (f15 .x22) |>.trans (f14 .x22) |>.trans (f13 .x22 (by decide)) |>.trans (f12 .x22) |>.trans (f11 .x22) |>.trans (f10 .x22) |>.trans (f9 .x22) |>.trans (f8 .x22 (by decide)) |>.trans (f7 .x22) |>.trans v6)).symm)
    · exact (((m18 (workAddr base 200) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m17 (workAddr base 200) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m16 (workAddr base 200) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m15 (workAddr base 200) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m14 (workAddr base 200) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m13 (workAddr base 200)) |>.trans (m12 (workAddr base 200) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m11 (workAddr base 200) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m10 (workAddr base 200) (workAddr_distinct base (by decide) (by decide) (by decide))))).trans (stored9.trans (((f18 .x23) |>.trans (f17 .x23) |>.trans (f16 .x23) |>.trans (f15 .x23) |>.trans (f14 .x23) |>.trans (f13 .x23 (by decide)) |>.trans (f12 .x23) |>.trans (f11 .x23) |>.trans (f10 .x23) |>.trans (f9 .x23) |>.trans v8)).symm)
    · exact (((m18 (workAddr base 208) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m17 (workAddr base 208) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m16 (workAddr base 208) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m15 (workAddr base 208) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m14 (workAddr base 208) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m13 (workAddr base 208)) |>.trans (m12 (workAddr base 208) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m11 (workAddr base 208) (workAddr_distinct base (by decide) (by decide) (by decide))))).trans (stored10.trans (((f18 .x24) |>.trans (f17 .x24) |>.trans (f16 .x24) |>.trans (f15 .x24) |>.trans (f14 .x24) |>.trans (f13 .x24 (by decide)) |>.trans (f12 .x24) |>.trans (f11 .x24) |>.trans (f10 .x24) |>.trans (f9 .x24) |>.trans (f8 .x24 (by decide)) |>.trans (f7 .x24) |>.trans (f6 .x24 (by decide)) |>.trans (f5 .x24) |>.trans (f4 .x24 (by decide)) |>.trans (f3 .x24) |>.trans (f2 .x24) |>.trans (f1 .x24) |>.trans rfl)).symm)
    · exact (((m18 (workAddr base 216) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m17 (workAddr base 216) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m16 (workAddr base 216) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m15 (workAddr base 216) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m14 (workAddr base 216) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m13 (workAddr base 216)) |>.trans (m12 (workAddr base 216) (workAddr_distinct base (by decide) (by decide) (by decide))))).trans (stored11.trans (((f18 .x25) |>.trans (f17 .x25) |>.trans (f16 .x25) |>.trans (f15 .x25) |>.trans (f14 .x25) |>.trans (f13 .x25 (by decide)) |>.trans (f12 .x25) |>.trans (f11 .x25) |>.trans (f10 .x25) |>.trans (f9 .x25) |>.trans (f8 .x25 (by decide)) |>.trans (f7 .x25) |>.trans (f6 .x25 (by decide)) |>.trans (f5 .x25) |>.trans (f4 .x25 (by decide)) |>.trans (f3 .x25) |>.trans (f2 .x25) |>.trans (f1 .x25) |>.trans rfl)).symm)
    · exact (((m18 (workAddr base 224) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m17 (workAddr base 224) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m16 (workAddr base 224) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m15 (workAddr base 224) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m14 (workAddr base 224) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m13 (workAddr base 224)))).trans (stored12.trans (((f18 .x26) |>.trans (f17 .x26) |>.trans (f16 .x26) |>.trans (f15 .x26) |>.trans (f14 .x26) |>.trans (f13 .x26 (by decide)) |>.trans (f12 .x26) |>.trans (f11 .x26) |>.trans (f10 .x26) |>.trans (f9 .x26) |>.trans (f8 .x26 (by decide)) |>.trans (f7 .x26) |>.trans (f6 .x26 (by decide)) |>.trans (f5 .x26) |>.trans (f4 .x26 (by decide)) |>.trans (f3 .x26) |>.trans (f2 .x26) |>.trans (f1 .x26) |>.trans rfl)).symm)
  · exact ((f18 .x21) |>.trans (f17 .x21) |>.trans (f16 .x21) |>.trans (f15 .x21) |>.trans (f14 .x21) |>.trans (f13 .x21 (by decide)) |>.trans (f12 .x21) |>.trans (f11 .x21) |>.trans (f10 .x21) |>.trans (f9 .x21) |>.trans (f8 .x21 (by decide)) |>.trans (f7 .x21) |>.trans (f6 .x21 (by decide)) |>.trans (f5 .x21) |>.trans v4)
  · exact ((f18 .x22) |>.trans (f17 .x22) |>.trans (f16 .x22) |>.trans (f15 .x22) |>.trans (f14 .x22) |>.trans (f13 .x22 (by decide)) |>.trans (f12 .x22) |>.trans (f11 .x22) |>.trans (f10 .x22) |>.trans (f9 .x22) |>.trans (f8 .x22 (by decide)) |>.trans (f7 .x22) |>.trans v6)
  · exact ((f18 .x23) |>.trans (f17 .x23) |>.trans (f16 .x23) |>.trans (f15 .x23) |>.trans (f14 .x23) |>.trans (f13 .x23 (by decide)) |>.trans (f12 .x23) |>.trans (f11 .x23) |>.trans (f10 .x23) |>.trans (f9 .x23) |>.trans v8)
  · exact (((m18 (workAddr base 160) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m17 (workAddr base 160) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m16 (workAddr base 160) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m15 (workAddr base 160) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m14 (workAddr base 160) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m13 (workAddr base 160)) |>.trans (m12 (workAddr base 160) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m11 (workAddr base 160) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m10 (workAddr base 160) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m9 (workAddr base 160) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m8 (workAddr base 160)) |>.trans (m7 (workAddr base 160) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m6 (workAddr base 160)) |>.trans (m5 (workAddr base 160) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m4 (workAddr base 160)) |>.trans (m3 (workAddr base 160) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m2 (workAddr base 160) (workAddr_distinct base (by decide) (by decide) (by decide))))).trans stored1
  · exact (((m18 (workAddr base 168) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m17 (workAddr base 168) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m16 (workAddr base 168) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m15 (workAddr base 168) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m14 (workAddr base 168) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m13 (workAddr base 168)) |>.trans (m12 (workAddr base 168) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m11 (workAddr base 168) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m10 (workAddr base 168) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m9 (workAddr base 168) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m8 (workAddr base 168)) |>.trans (m7 (workAddr base 168) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m6 (workAddr base 168)) |>.trans (m5 (workAddr base 168) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m4 (workAddr base 168)) |>.trans (m3 (workAddr base 168) (workAddr_distinct base (by decide) (by decide) (by decide))))).trans stored2
  · exact (((m18 (workAddr base 176) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m17 (workAddr base 176) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m16 (workAddr base 176) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m15 (workAddr base 176) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m14 (workAddr base 176) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m13 (workAddr base 176)) |>.trans (m12 (workAddr base 176) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m11 (workAddr base 176) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m10 (workAddr base 176) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m9 (workAddr base 176) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m8 (workAddr base 176)) |>.trans (m7 (workAddr base 176) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m6 (workAddr base 176)) |>.trans (m5 (workAddr base 176) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m4 (workAddr base 176)))).trans stored3
  · exact (((m18 (workAddr base 184) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m17 (workAddr base 184) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m16 (workAddr base 184) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m15 (workAddr base 184) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m14 (workAddr base 184) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m13 (workAddr base 184)) |>.trans (m12 (workAddr base 184) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m11 (workAddr base 184) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m10 (workAddr base 184) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m9 (workAddr base 184) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m8 (workAddr base 184)) |>.trans (m7 (workAddr base 184) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m6 (workAddr base 184)))).trans stored5
  · exact (((m18 (workAddr base 192) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m17 (workAddr base 192) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m16 (workAddr base 192) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m15 (workAddr base 192) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m14 (workAddr base 192) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m13 (workAddr base 192)) |>.trans (m12 (workAddr base 192) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m11 (workAddr base 192) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m10 (workAddr base 192) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m9 (workAddr base 192) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m8 (workAddr base 192)))).trans stored7
  · exact (((m18 (workAddr base 200) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m17 (workAddr base 200) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m16 (workAddr base 200) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m15 (workAddr base 200) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m14 (workAddr base 200) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m13 (workAddr base 200)) |>.trans (m12 (workAddr base 200) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m11 (workAddr base 200) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m10 (workAddr base 200) (workAddr_distinct base (by decide) (by decide) (by decide))))).trans stored9
  · exact (((m18 (workAddr base 208) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m17 (workAddr base 208) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m16 (workAddr base 208) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m15 (workAddr base 208) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m14 (workAddr base 208) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m13 (workAddr base 208)) |>.trans (m12 (workAddr base 208) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m11 (workAddr base 208) (workAddr_distinct base (by decide) (by decide) (by decide))))).trans stored10
  · exact (((m18 (workAddr base 216) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m17 (workAddr base 216) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m16 (workAddr base 216) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m15 (workAddr base 216) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m14 (workAddr base 216) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m13 (workAddr base 216)) |>.trans (m12 (workAddr base 216) (workAddr_distinct base (by decide) (by decide) (by decide))))).trans stored11
  · exact (((m18 (workAddr base 224) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m17 (workAddr base 224) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m16 (workAddr base 224) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m15 (workAddr base 224) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m14 (workAddr base 224) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m13 (workAddr base 224)))).trans stored12
  · exact (((m18 (workAddr base 232) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m17 (workAddr base 232) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m16 (workAddr base 232) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m15 (workAddr base 232) (workAddr_distinct base (by decide) (by decide) (by decide))))).trans stored14
  · exact (((m18 (workAddr base 376) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m17 (workAddr base 376) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m16 (workAddr base 376) (workAddr_distinct base (by decide) (by decide) (by decide))))).trans stored15
  · exact (((m18 (workAddr base 384) (workAddr_distinct base (by decide) (by decide) (by decide))) |>.trans (m17 (workAddr base 384) (workAddr_distinct base (by decide) (by decide) (by decide))))).trans stored16
  · exact (((m18 (workAddr base 392) (workAddr_distinct base (by decide) (by decide) (by decide))))).trans stored17
  · exact (rfl).trans stored18
  · intro r hr
    have h21 : r ≠ .x21 := by intro h; apply hr; simp [h]
    have h22 : r ≠ .x22 := by intro h; apply hr; simp [h]
    have h23 : r ≠ .x23 := by intro h; apply hr; simp [h]
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    exact (f18 r) |>.trans (f17 r) |>.trans (f16 r) |>.trans (f15 r) |>.trans (f14 r) |>.trans (f13 r h30) |>.trans (f12 r) |>.trans (f11 r) |>.trans (f10 r) |>.trans (f9 r) |>.trans (f8 r h23) |>.trans (f7 r) |>.trans (f6 r h22) |>.trans (f5 r) |>.trans (f4 r h21) |>.trans (f3 r) |>.trans (f2 r) |>.trans (f1 r)
  · intro a ha
    have h160 : a ≠ workAddr base 160 := by intro h; apply ha; simp [h]
    have h168 : a ≠ workAddr base 168 := by intro h; apply ha; simp [h]
    have h176 : a ≠ workAddr base 176 := by intro h; apply ha; simp [h]
    have h184 : a ≠ workAddr base 184 := by intro h; apply ha; simp [h]
    have h192 : a ≠ workAddr base 192 := by intro h; apply ha; simp [h]
    have h200 : a ≠ workAddr base 200 := by intro h; apply ha; simp [h]
    have h208 : a ≠ workAddr base 208 := by intro h; apply ha; simp [h]
    have h216 : a ≠ workAddr base 216 := by intro h; apply ha; simp [h]
    have h224 : a ≠ workAddr base 224 := by intro h; apply ha; simp [h]
    have h232 : a ≠ workAddr base 232 := by intro h; apply ha; simp [h]
    have h376 : a ≠ workAddr base 376 := by intro h; apply ha; simp [h]
    have h384 : a ≠ workAddr base 384 := by intro h; apply ha; simp [h]
    have h392 : a ≠ workAddr base 392 := by intro h; apply ha; simp [h]
    have h400 : a ≠ workAddr base 400 := by intro h; apply ha; simp [h]
    exact (m18 a h400) |>.trans (m17 a h392) |>.trans (m16 a h384) |>.trans (m15 a h376) |>.trans (m14 a h232) |>.trans (m13 a) |>.trans (m12 a h224) |>.trans (m11 a h216) |>.trans (m10 a h208) |>.trans (m9 a h200) |>.trans (m8 a) |>.trans (m7 a h192) |>.trans (m6 a) |>.trans (m5 a h184) |>.trans (m4 a) |>.trans (m3 a h176) |>.trans (m2 a h168) |>.trans (m1 a h160)

end HermiteSVP.Rank4Research
