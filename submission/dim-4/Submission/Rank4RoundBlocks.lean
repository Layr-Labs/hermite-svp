import Submission.Rank4Steps

namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem round64_nonneg {regions : MemoryRegions} {s : State} {retIdx : Nat} (hret : retIdx < 755) (hra : s.getReg .x1 = pcAt retIdx)
    (hpc : s.pc = pcAt 149)
    (hc151 : ((s.getReg .x28).slt (0#64)) = false) :
    ∃ s', GuardedRuns regions s s' 6 9 ∧
      s'.pc = pcAt retIdx ∧
      s'.getReg .x30 = (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat) ∧
      s'.getReg .x31 = (rv64_div ((s.getReg .x28) + (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) (s.getReg .x27)) ∧
      (∀ r : Reg, r ∉ ([.x30, .x31] : List Reg) → s'.getReg r = s.getReg r) ∧
      (∀ a : Word, s'.getMem a = s.getMem a) := by
  let s1 := ((s.setReg .x30 ((s.getReg .x27) + signExtend12 (-1 : BitVec 12))).setPC (pcAt 150))
  have r1 : GuardedRuns regions s s1 1 1 :=
    step_addi (regions := regions) (s := s) (idx := 149) (rd := .x30) (rs1 := .x27) (imm := (-1 : BitVec 12)) (by decide) hpc rfl (show s.getReg .x27 = (s.getReg .x27) by rfl)
  have sp1 := reg_write_spec (s := s) (rd := .x30) (v := ((s.getReg .x27) + signExtend12 (-1 : BitVec 12))) (p := pcAt 150) (by decide)
  have w1 : s1.getReg .x30 = ((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) := sp1.2.1
  have f1 : ∀ r, r ≠ .x30 → s1.getReg r = s.getReg r := sp1.2.2.1
  have m1 : ∀ a, s1.getMem a = s.getMem a := sp1.2.2.2
  let s2 := ((s1.setReg .x30 (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)).setPC (pcAt 151))
  have r2 : GuardedRuns regions s1 s2 1 1 :=
    step_srli (regions := regions) (s := s1) (idx := 150) (rd := .x30) (rs1 := .x30) (sh := 1) (by decide) rfl rfl (show s1.getReg .x30 = ((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) from w1)
  have sp2 := reg_write_spec (s := s1) (rd := .x30) (v := (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) (p := pcAt 151) (by decide)
  have w2 : s2.getReg .x30 = (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat) := sp2.2.1
  have f2 : ∀ r, r ≠ .x30 → s2.getReg r = s1.getReg r := sp2.2.2.1
  have m2 : ∀ a, s2.getMem a = s1.getMem a := sp2.2.2.2
  let s3 := (s2.setPC (pcAt 153))
  have r3 : GuardedRuns regions s2 s3 1 1 :=
    step_bge_true (regions := regions) (s := s2) (idx := 151) (rs1 := .x28) (rs2 := .x0) (off := (8 : BitVec 13)) (target := pcAt 153) (by decide) rfl rfl (show ((s2.getReg .x28).slt (s2.getReg .x0)) = false by rw [(show s2.getReg .x28 = (s.getReg .x28) from (Eq.trans (f2 .x28 (by decide)) (f1 .x28 (by decide)))), (getReg_x0_eq s2)]; exact hc151) (by decide)
  have f3 (r : Reg) : s3.getReg r = s2.getReg r := rfl
  have m3 (a : Word) : s3.getMem a = s2.getMem a := rfl
  let s4 := ((s3.setReg .x31 ((s.getReg .x28) + (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat))).setPC (pcAt 154))
  have r4 : GuardedRuns regions s3 s4 1 1 :=
    step_add (regions := regions) (s := s3) (idx := 153) (rd := .x31) (rs1 := .x28) (rs2 := .x30) (by decide) rfl rfl (show s3.getReg .x28 = (s.getReg .x28) from (Eq.trans (f3 .x28) (Eq.trans (f2 .x28 (by decide)) (f1 .x28 (by decide))))) (show s3.getReg .x30 = (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat) from (Eq.trans (f3 .x30) w2))
  have sp4 := reg_write_spec (s := s3) (rd := .x31) (v := ((s.getReg .x28) + (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat))) (p := pcAt 154) (by decide)
  have w4 : s4.getReg .x31 = ((s.getReg .x28) + (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) := sp4.2.1
  have f4 : ∀ r, r ≠ .x31 → s4.getReg r = s3.getReg r := sp4.2.2.1
  have m4 : ∀ a, s4.getMem a = s3.getMem a := sp4.2.2.2
  let s5 := ((s4.setReg .x31 (rv64_div ((s.getReg .x28) + (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) (s.getReg .x27))).setPC (pcAt 155))
  have r5 : GuardedRuns regions s4 s5 1 4 :=
    step_div (regions := regions) (s := s4) (idx := 154) (rd := .x31) (rs1 := .x31) (rs2 := .x27) (by decide) rfl rfl (show s4.getReg .x31 = ((s.getReg .x28) + (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) from w4) (show s4.getReg .x27 = (s.getReg .x27) from (Eq.trans (f4 .x27 (by decide)) (Eq.trans (f3 .x27) (Eq.trans (f2 .x27 (by decide)) (f1 .x27 (by decide))))))
  have sp5 := reg_write_spec (s := s4) (rd := .x31) (v := (rv64_div ((s.getReg .x28) + (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) (s.getReg .x27))) (p := pcAt 155) (by decide)
  have w5 : s5.getReg .x31 = (rv64_div ((s.getReg .x28) + (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) (s.getReg .x27)) := sp5.2.1
  have f5 : ∀ r, r ≠ .x31 → s5.getReg r = s4.getReg r := sp5.2.2.1
  have m5 : ∀ a, s5.getMem a = s4.getMem a := sp5.2.2.2
  let s6 := (s5.setPC (pcAt retIdx))
  have r6 : GuardedRuns regions s5 s6 1 1 :=
    step_jalr_ret (regions := regions) (s := s5) (idx := 155) (retIdx := retIdx) (rs1 := .x1) (by decide) hret rfl rfl (show s5.getReg .x1 = pcAt retIdx by rw [(show s5.getReg .x1 = (s.getReg .x1) from (Eq.trans (f5 .x1 (by decide)) (Eq.trans (f4 .x1 (by decide)) (Eq.trans (f3 .x1) (Eq.trans (f2 .x1 (by decide)) (f1 .x1 (by decide)))))))]; exact hra)
  have f6 (r : Reg) : s6.getReg r = s5.getReg r := rfl
  have m6 (a : Word) : s6.getMem a = s5.getMem a := rfl
  refine ⟨s6, r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6, rfl, ?_ , ?_ , ?_, ?_⟩
  · exact (Eq.trans (f6 .x30) (Eq.trans (f5 .x30 (by decide)) (Eq.trans (f4 .x30 (by decide)) (Eq.trans (f3 .x30) w2))))
  · exact (Eq.trans (f6 .x31) w5)
  · intro r hr
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    exact (Eq.trans (f6 r) (Eq.trans (f5 r h31) (Eq.trans (f4 r h31) (Eq.trans (f3 r) (Eq.trans (f2 r h30) (f1 r h30))))))
  · intro a; exact (Eq.trans (m6 a) (Eq.trans (m5 a) (Eq.trans (m4 a) (Eq.trans (m3 a) (Eq.trans (m2 a) (m1 a))))))

theorem round64_neg {regions : MemoryRegions} {s : State} {retIdx : Nat} (hret : retIdx < 755) (hra : s.getReg .x1 = pcAt retIdx)
    (hpc : s.pc = pcAt 149)
    (hc151 : ((s.getReg .x28).slt (0#64)) = true) :
    ∃ s', GuardedRuns regions s s' 7 10 ∧
      s'.pc = pcAt retIdx ∧
      s'.getReg .x30 = ((0#64) - (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) ∧
      s'.getReg .x31 = (rv64_div ((s.getReg .x28) + ((0#64) - (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat))) (s.getReg .x27)) ∧
      (∀ r : Reg, r ∉ ([.x30, .x31] : List Reg) → s'.getReg r = s.getReg r) ∧
      (∀ a : Word, s'.getMem a = s.getMem a) := by
  let s1 := ((s.setReg .x30 ((s.getReg .x27) + signExtend12 (-1 : BitVec 12))).setPC (pcAt 150))
  have r1 : GuardedRuns regions s s1 1 1 :=
    step_addi (regions := regions) (s := s) (idx := 149) (rd := .x30) (rs1 := .x27) (imm := (-1 : BitVec 12)) (by decide) hpc rfl (show s.getReg .x27 = (s.getReg .x27) by rfl)
  have sp1 := reg_write_spec (s := s) (rd := .x30) (v := ((s.getReg .x27) + signExtend12 (-1 : BitVec 12))) (p := pcAt 150) (by decide)
  have w1 : s1.getReg .x30 = ((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) := sp1.2.1
  have f1 : ∀ r, r ≠ .x30 → s1.getReg r = s.getReg r := sp1.2.2.1
  have m1 : ∀ a, s1.getMem a = s.getMem a := sp1.2.2.2
  let s2 := ((s1.setReg .x30 (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)).setPC (pcAt 151))
  have r2 : GuardedRuns regions s1 s2 1 1 :=
    step_srli (regions := regions) (s := s1) (idx := 150) (rd := .x30) (rs1 := .x30) (sh := 1) (by decide) rfl rfl (show s1.getReg .x30 = ((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) from w1)
  have sp2 := reg_write_spec (s := s1) (rd := .x30) (v := (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) (p := pcAt 151) (by decide)
  have w2 : s2.getReg .x30 = (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat) := sp2.2.1
  have f2 : ∀ r, r ≠ .x30 → s2.getReg r = s1.getReg r := sp2.2.2.1
  have m2 : ∀ a, s2.getMem a = s1.getMem a := sp2.2.2.2
  let s3 := (s2.setPC (pcAt 152))
  have r3 : GuardedRuns regions s2 s3 1 1 :=
    step_bge_false (regions := regions) (s := s2) (idx := 151) (rs1 := .x28) (rs2 := .x0) (off := (8 : BitVec 13)) (by decide) rfl rfl (show ((s2.getReg .x28).slt (s2.getReg .x0)) = true by rw [(show s2.getReg .x28 = (s.getReg .x28) from (Eq.trans (f2 .x28 (by decide)) (f1 .x28 (by decide)))), (getReg_x0_eq s2)]; exact hc151)
  have f3 (r : Reg) : s3.getReg r = s2.getReg r := rfl
  have m3 (a : Word) : s3.getMem a = s2.getMem a := rfl
  let s4 := ((s3.setReg .x30 ((0#64) - (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat))).setPC (pcAt 153))
  have r4 : GuardedRuns regions s3 s4 1 1 :=
    step_sub (regions := regions) (s := s3) (idx := 152) (rd := .x30) (rs1 := .x0) (rs2 := .x30) (by decide) rfl rfl (getReg_x0_eq s3) (show s3.getReg .x30 = (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat) from (Eq.trans (f3 .x30) w2))
  have sp4 := reg_write_spec (s := s3) (rd := .x30) (v := ((0#64) - (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat))) (p := pcAt 153) (by decide)
  have w4 : s4.getReg .x30 = ((0#64) - (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) := sp4.2.1
  have f4 : ∀ r, r ≠ .x30 → s4.getReg r = s3.getReg r := sp4.2.2.1
  have m4 : ∀ a, s4.getMem a = s3.getMem a := sp4.2.2.2
  let s5 := ((s4.setReg .x31 ((s.getReg .x28) + ((0#64) - (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)))).setPC (pcAt 154))
  have r5 : GuardedRuns regions s4 s5 1 1 :=
    step_add (regions := regions) (s := s4) (idx := 153) (rd := .x31) (rs1 := .x28) (rs2 := .x30) (by decide) rfl rfl (show s4.getReg .x28 = (s.getReg .x28) from (Eq.trans (f4 .x28 (by decide)) (Eq.trans (f3 .x28) (Eq.trans (f2 .x28 (by decide)) (f1 .x28 (by decide)))))) (show s4.getReg .x30 = ((0#64) - (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) from w4)
  have sp5 := reg_write_spec (s := s4) (rd := .x31) (v := ((s.getReg .x28) + ((0#64) - (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)))) (p := pcAt 154) (by decide)
  have w5 : s5.getReg .x31 = ((s.getReg .x28) + ((0#64) - (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat))) := sp5.2.1
  have f5 : ∀ r, r ≠ .x31 → s5.getReg r = s4.getReg r := sp5.2.2.1
  have m5 : ∀ a, s5.getMem a = s4.getMem a := sp5.2.2.2
  let s6 := ((s5.setReg .x31 (rv64_div ((s.getReg .x28) + ((0#64) - (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat))) (s.getReg .x27))).setPC (pcAt 155))
  have r6 : GuardedRuns regions s5 s6 1 4 :=
    step_div (regions := regions) (s := s5) (idx := 154) (rd := .x31) (rs1 := .x31) (rs2 := .x27) (by decide) rfl rfl (show s5.getReg .x31 = ((s.getReg .x28) + ((0#64) - (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat))) from w5) (show s5.getReg .x27 = (s.getReg .x27) from (Eq.trans (f5 .x27 (by decide)) (Eq.trans (f4 .x27 (by decide)) (Eq.trans (f3 .x27) (Eq.trans (f2 .x27 (by decide)) (f1 .x27 (by decide)))))))
  have sp6 := reg_write_spec (s := s5) (rd := .x31) (v := (rv64_div ((s.getReg .x28) + ((0#64) - (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat))) (s.getReg .x27))) (p := pcAt 155) (by decide)
  have w6 : s6.getReg .x31 = (rv64_div ((s.getReg .x28) + ((0#64) - (((s.getReg .x27) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat))) (s.getReg .x27)) := sp6.2.1
  have f6 : ∀ r, r ≠ .x31 → s6.getReg r = s5.getReg r := sp6.2.2.1
  have m6 : ∀ a, s6.getMem a = s5.getMem a := sp6.2.2.2
  let s7 := (s6.setPC (pcAt retIdx))
  have r7 : GuardedRuns regions s6 s7 1 1 :=
    step_jalr_ret (regions := regions) (s := s6) (idx := 155) (retIdx := retIdx) (rs1 := .x1) (by decide) hret rfl rfl (show s6.getReg .x1 = pcAt retIdx by rw [(show s6.getReg .x1 = (s.getReg .x1) from (Eq.trans (f6 .x1 (by decide)) (Eq.trans (f5 .x1 (by decide)) (Eq.trans (f4 .x1 (by decide)) (Eq.trans (f3 .x1) (Eq.trans (f2 .x1 (by decide)) (f1 .x1 (by decide))))))))]; exact hra)
  have f7 (r : Reg) : s7.getReg r = s6.getReg r := rfl
  have m7 (a : Word) : s7.getMem a = s6.getMem a := rfl
  refine ⟨s7, r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7, rfl, ?_ , ?_ , ?_, ?_⟩
  · exact (Eq.trans (f7 .x30) (Eq.trans (f6 .x30 (by decide)) (Eq.trans (f5 .x30 (by decide)) w4)))
  · exact (Eq.trans (f7 .x31) w6)
  · intro r hr
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    exact (Eq.trans (f7 r) (Eq.trans (f6 r h31) (Eq.trans (f5 r h31) (Eq.trans (f4 r h30) (Eq.trans (f3 r) (Eq.trans (f2 r h30) (f1 r h30)))))))
  · intro a; exact (Eq.trans (m7 a) (Eq.trans (m6 a) (Eq.trans (m5 a) (Eq.trans (m4 a) (Eq.trans (m3 a) (Eq.trans (m2 a) (m1 a)))))))

theorem round128_nonneg {regions : MemoryRegions} {s : State} 
    (hpc : s.pc = pcAt 728)
    (hc729 : ((if (s.getReg .x28).slt (0#64) then (1#64) else 0#64) == (0#64)) = true) :
    ∃ s', GuardedRuns regions s s' 2 2 ∧
      s'.pc = pcAt 734 ∧
      s'.getReg .x17 = (if (s.getReg .x28).slt (0#64) then (1#64) else 0#64) ∧
      (∀ r : Reg, r ∉ ([.x17] : List Reg) → s'.getReg r = s.getReg r) ∧
      (∀ a : Word, s'.getMem a = s.getMem a) := by
  let s1 := ((s.setReg .x17 (if (s.getReg .x28).slt (0#64) then (1#64) else 0#64)).setPC (pcAt 729))
  have r1 : GuardedRuns regions s s1 1 1 :=
    step_slt (regions := regions) (s := s) (idx := 728) (rd := .x17) (rs1 := .x28) (rs2 := .x0) (by decide) hpc rfl (show s.getReg .x28 = (s.getReg .x28) by rfl) (getReg_x0_eq s)
  have sp1 := reg_write_spec (s := s) (rd := .x17) (v := (if (s.getReg .x28).slt (0#64) then (1#64) else 0#64)) (p := pcAt 729) (by decide)
  have w1 : s1.getReg .x17 = (if (s.getReg .x28).slt (0#64) then (1#64) else 0#64) := sp1.2.1
  have f1 : ∀ r, r ≠ .x17 → s1.getReg r = s.getReg r := sp1.2.2.1
  have m1 : ∀ a, s1.getMem a = s.getMem a := sp1.2.2.2
  let s2 := (s1.setPC (pcAt 734))
  have r2 : GuardedRuns regions s1 s2 1 1 :=
    step_beq_true (regions := regions) (s := s1) (idx := 729) (rs1 := .x17) (rs2 := .x0) (off := (20 : BitVec 13)) (target := pcAt 734) (by decide) rfl rfl (show (s1.getReg .x17 == s1.getReg .x0) = true by rw [(show s1.getReg .x17 = (if (s.getReg .x28).slt (0#64) then (1#64) else 0#64) from w1), (getReg_x0_eq s1)]; exact hc729) (by decide)
  have f2 (r : Reg) : s2.getReg r = s1.getReg r := rfl
  have m2 (a : Word) : s2.getMem a = s1.getMem a := rfl
  refine ⟨s2, r1.thenDo r2, rfl, ?_ , ?_, ?_⟩
  · exact (Eq.trans (f2 .x17) w1)
  · intro r hr
    have h17 : r ≠ .x17 := by intro h; apply hr; simp [h]
    exact (Eq.trans (f2 r) (f1 r h17))
  · intro a; exact (Eq.trans (m2 a) (m1 a))

theorem round128_neg {regions : MemoryRegions} {s : State} 
    (hpc : s.pc = pcAt 728)
    (hc729 : ((if (s.getReg .x28).slt (0#64) then (1#64) else 0#64) == (0#64)) = false) :
    ∃ s', GuardedRuns regions s s' 6 6 ∧
      s'.pc = pcAt 734 ∧
      s'.getReg .x6 = (if (0#64).ult (s.getReg .x27) then (1#64) else 0#64) ∧
      s'.getReg .x17 = (if (s.getReg .x28).slt (0#64) then (1#64) else 0#64) ∧
      s'.getReg .x27 = ((0#64) - (s.getReg .x27)) ∧
      s'.getReg .x28 = (((0#64) - (s.getReg .x28)) - (if (0#64).ult (s.getReg .x27) then (1#64) else 0#64)) ∧
      (∀ r : Reg, r ∉ ([.x6, .x17, .x27, .x28] : List Reg) → s'.getReg r = s.getReg r) ∧
      (∀ a : Word, s'.getMem a = s.getMem a) := by
  let s1 := ((s.setReg .x17 (if (s.getReg .x28).slt (0#64) then (1#64) else 0#64)).setPC (pcAt 729))
  have r1 : GuardedRuns regions s s1 1 1 :=
    step_slt (regions := regions) (s := s) (idx := 728) (rd := .x17) (rs1 := .x28) (rs2 := .x0) (by decide) hpc rfl (show s.getReg .x28 = (s.getReg .x28) by rfl) (getReg_x0_eq s)
  have sp1 := reg_write_spec (s := s) (rd := .x17) (v := (if (s.getReg .x28).slt (0#64) then (1#64) else 0#64)) (p := pcAt 729) (by decide)
  have w1 : s1.getReg .x17 = (if (s.getReg .x28).slt (0#64) then (1#64) else 0#64) := sp1.2.1
  have f1 : ∀ r, r ≠ .x17 → s1.getReg r = s.getReg r := sp1.2.2.1
  have m1 : ∀ a, s1.getMem a = s.getMem a := sp1.2.2.2
  let s2 := (s1.setPC (pcAt 730))
  have r2 : GuardedRuns regions s1 s2 1 1 :=
    step_beq_false (regions := regions) (s := s1) (idx := 729) (rs1 := .x17) (rs2 := .x0) (off := (20 : BitVec 13)) (by decide) rfl rfl (show (s1.getReg .x17 == s1.getReg .x0) = false by rw [(show s1.getReg .x17 = (if (s.getReg .x28).slt (0#64) then (1#64) else 0#64) from w1), (getReg_x0_eq s1)]; exact hc729)
  have f2 (r : Reg) : s2.getReg r = s1.getReg r := rfl
  have m2 (a : Word) : s2.getMem a = s1.getMem a := rfl
  let s3 := ((s2.setReg .x6 (if (0#64).ult (s.getReg .x27) then (1#64) else 0#64)).setPC (pcAt 731))
  have r3 : GuardedRuns regions s2 s3 1 1 :=
    step_sltu (regions := regions) (s := s2) (idx := 730) (rd := .x6) (rs1 := .x0) (rs2 := .x27) (by decide) rfl rfl (getReg_x0_eq s2) (show s2.getReg .x27 = (s.getReg .x27) from (Eq.trans (f2 .x27) (f1 .x27 (by decide))))
  have sp3 := reg_write_spec (s := s2) (rd := .x6) (v := (if (0#64).ult (s.getReg .x27) then (1#64) else 0#64)) (p := pcAt 731) (by decide)
  have w3 : s3.getReg .x6 = (if (0#64).ult (s.getReg .x27) then (1#64) else 0#64) := sp3.2.1
  have f3 : ∀ r, r ≠ .x6 → s3.getReg r = s2.getReg r := sp3.2.2.1
  have m3 : ∀ a, s3.getMem a = s2.getMem a := sp3.2.2.2
  let s4 := ((s3.setReg .x27 ((0#64) - (s.getReg .x27))).setPC (pcAt 732))
  have r4 : GuardedRuns regions s3 s4 1 1 :=
    step_sub (regions := regions) (s := s3) (idx := 731) (rd := .x27) (rs1 := .x0) (rs2 := .x27) (by decide) rfl rfl (getReg_x0_eq s3) (show s3.getReg .x27 = (s.getReg .x27) from (Eq.trans (f3 .x27 (by decide)) (Eq.trans (f2 .x27) (f1 .x27 (by decide)))))
  have sp4 := reg_write_spec (s := s3) (rd := .x27) (v := ((0#64) - (s.getReg .x27))) (p := pcAt 732) (by decide)
  have w4 : s4.getReg .x27 = ((0#64) - (s.getReg .x27)) := sp4.2.1
  have f4 : ∀ r, r ≠ .x27 → s4.getReg r = s3.getReg r := sp4.2.2.1
  have m4 : ∀ a, s4.getMem a = s3.getMem a := sp4.2.2.2
  let s5 := ((s4.setReg .x28 ((0#64) - (s.getReg .x28))).setPC (pcAt 733))
  have r5 : GuardedRuns regions s4 s5 1 1 :=
    step_sub (regions := regions) (s := s4) (idx := 732) (rd := .x28) (rs1 := .x0) (rs2 := .x28) (by decide) rfl rfl (getReg_x0_eq s4) (show s4.getReg .x28 = (s.getReg .x28) from (Eq.trans (f4 .x28 (by decide)) (Eq.trans (f3 .x28 (by decide)) (Eq.trans (f2 .x28) (f1 .x28 (by decide))))))
  have sp5 := reg_write_spec (s := s4) (rd := .x28) (v := ((0#64) - (s.getReg .x28))) (p := pcAt 733) (by decide)
  have w5 : s5.getReg .x28 = ((0#64) - (s.getReg .x28)) := sp5.2.1
  have f5 : ∀ r, r ≠ .x28 → s5.getReg r = s4.getReg r := sp5.2.2.1
  have m5 : ∀ a, s5.getMem a = s4.getMem a := sp5.2.2.2
  let s6 := ((s5.setReg .x28 (((0#64) - (s.getReg .x28)) - (if (0#64).ult (s.getReg .x27) then (1#64) else 0#64))).setPC (pcAt 734))
  have r6 : GuardedRuns regions s5 s6 1 1 :=
    step_sub (regions := regions) (s := s5) (idx := 733) (rd := .x28) (rs1 := .x28) (rs2 := .x6) (by decide) rfl rfl (show s5.getReg .x28 = ((0#64) - (s.getReg .x28)) from w5) (show s5.getReg .x6 = (if (0#64).ult (s.getReg .x27) then (1#64) else 0#64) from (Eq.trans (f5 .x6 (by decide)) (Eq.trans (f4 .x6 (by decide)) w3)))
  have sp6 := reg_write_spec (s := s5) (rd := .x28) (v := (((0#64) - (s.getReg .x28)) - (if (0#64).ult (s.getReg .x27) then (1#64) else 0#64))) (p := pcAt 734) (by decide)
  have w6 : s6.getReg .x28 = (((0#64) - (s.getReg .x28)) - (if (0#64).ult (s.getReg .x27) then (1#64) else 0#64)) := sp6.2.1
  have f6 : ∀ r, r ≠ .x28 → s6.getReg r = s5.getReg r := sp6.2.2.1
  have m6 : ∀ a, s6.getMem a = s5.getMem a := sp6.2.2.2
  refine ⟨s6, r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6, rfl, ?_ , ?_ , ?_ , ?_ , ?_, ?_⟩
  · exact (Eq.trans (f6 .x6 (by decide)) (Eq.trans (f5 .x6 (by decide)) (Eq.trans (f4 .x6 (by decide)) w3)))
  · exact (Eq.trans (f6 .x17 (by decide)) (Eq.trans (f5 .x17 (by decide)) (Eq.trans (f4 .x17 (by decide)) (Eq.trans (f3 .x17 (by decide)) (Eq.trans (f2 .x17) w1)))))
  · exact (Eq.trans (f6 .x27 (by decide)) (Eq.trans (f5 .x27 (by decide)) w4))
  · exact w6
  · intro r hr
    have h6 : r ≠ .x6 := by intro h; apply hr; simp [h]
    have h17 : r ≠ .x17 := by intro h; apply hr; simp [h]
    have h27 : r ≠ .x27 := by intro h; apply hr; simp [h]
    have h28 : r ≠ .x28 := by intro h; apply hr; simp [h]
    exact (Eq.trans (f6 r h28) (Eq.trans (f5 r h28) (Eq.trans (f4 r h27) (Eq.trans (f3 r h6) (Eq.trans (f2 r) (f1 r h17))))))
  · intro a; exact (Eq.trans (m6 a) (Eq.trans (m5 a) (Eq.trans (m4 a) (Eq.trans (m3 a) (Eq.trans (m2 a) (m1 a))))))

theorem scale128_done {regions : MemoryRegions} {s : State} 
    (hpc : s.pc = pcAt 734)
    (hc738 : (((((s.getReg .x27) ||| (s.getReg .x29)) >>> (62 : BitVec 6).toNat) ||| ((s.getReg .x28) ||| (s.getReg .x30))) == (0#64)) = true) :
    ∃ s', GuardedRuns regions s s' 5 5 ∧
      s'.pc = pcAt 748 ∧
      s'.getReg .x6 = ((((s.getReg .x27) ||| (s.getReg .x29)) >>> (62 : BitVec 6).toNat) ||| ((s.getReg .x28) ||| (s.getReg .x30))) ∧
      s'.getReg .x31 = ((s.getReg .x28) ||| (s.getReg .x30)) ∧
      (∀ r : Reg, r ∉ ([.x6, .x31] : List Reg) → s'.getReg r = s.getReg r) ∧
      (∀ a : Word, s'.getMem a = s.getMem a) := by
  let s1 := ((s.setReg .x31 ((s.getReg .x28) ||| (s.getReg .x30))).setPC (pcAt 735))
  have r1 : GuardedRuns regions s s1 1 1 :=
    step_or (regions := regions) (s := s) (idx := 734) (rd := .x31) (rs1 := .x28) (rs2 := .x30) (by decide) hpc rfl (show s.getReg .x28 = (s.getReg .x28) by rfl) (show s.getReg .x30 = (s.getReg .x30) by rfl)
  have sp1 := reg_write_spec (s := s) (rd := .x31) (v := ((s.getReg .x28) ||| (s.getReg .x30))) (p := pcAt 735) (by decide)
  have w1 : s1.getReg .x31 = ((s.getReg .x28) ||| (s.getReg .x30)) := sp1.2.1
  have f1 : ∀ r, r ≠ .x31 → s1.getReg r = s.getReg r := sp1.2.2.1
  have m1 : ∀ a, s1.getMem a = s.getMem a := sp1.2.2.2
  let s2 := ((s1.setReg .x6 ((s.getReg .x27) ||| (s.getReg .x29))).setPC (pcAt 736))
  have r2 : GuardedRuns regions s1 s2 1 1 :=
    step_or (regions := regions) (s := s1) (idx := 735) (rd := .x6) (rs1 := .x27) (rs2 := .x29) (by decide) rfl rfl (show s1.getReg .x27 = (s.getReg .x27) from (f1 .x27 (by decide))) (show s1.getReg .x29 = (s.getReg .x29) from (f1 .x29 (by decide)))
  have sp2 := reg_write_spec (s := s1) (rd := .x6) (v := ((s.getReg .x27) ||| (s.getReg .x29))) (p := pcAt 736) (by decide)
  have w2 : s2.getReg .x6 = ((s.getReg .x27) ||| (s.getReg .x29)) := sp2.2.1
  have f2 : ∀ r, r ≠ .x6 → s2.getReg r = s1.getReg r := sp2.2.2.1
  have m2 : ∀ a, s2.getMem a = s1.getMem a := sp2.2.2.2
  let s3 := ((s2.setReg .x6 (((s.getReg .x27) ||| (s.getReg .x29)) >>> (62 : BitVec 6).toNat)).setPC (pcAt 737))
  have r3 : GuardedRuns regions s2 s3 1 1 :=
    step_srli (regions := regions) (s := s2) (idx := 736) (rd := .x6) (rs1 := .x6) (sh := 62) (by decide) rfl rfl (show s2.getReg .x6 = ((s.getReg .x27) ||| (s.getReg .x29)) from w2)
  have sp3 := reg_write_spec (s := s2) (rd := .x6) (v := (((s.getReg .x27) ||| (s.getReg .x29)) >>> (62 : BitVec 6).toNat)) (p := pcAt 737) (by decide)
  have w3 : s3.getReg .x6 = (((s.getReg .x27) ||| (s.getReg .x29)) >>> (62 : BitVec 6).toNat) := sp3.2.1
  have f3 : ∀ r, r ≠ .x6 → s3.getReg r = s2.getReg r := sp3.2.2.1
  have m3 : ∀ a, s3.getMem a = s2.getMem a := sp3.2.2.2
  let s4 := ((s3.setReg .x6 ((((s.getReg .x27) ||| (s.getReg .x29)) >>> (62 : BitVec 6).toNat) ||| ((s.getReg .x28) ||| (s.getReg .x30)))).setPC (pcAt 738))
  have r4 : GuardedRuns regions s3 s4 1 1 :=
    step_or (regions := regions) (s := s3) (idx := 737) (rd := .x6) (rs1 := .x6) (rs2 := .x31) (by decide) rfl rfl (show s3.getReg .x6 = (((s.getReg .x27) ||| (s.getReg .x29)) >>> (62 : BitVec 6).toNat) from w3) (show s3.getReg .x31 = ((s.getReg .x28) ||| (s.getReg .x30)) from (Eq.trans (f3 .x31 (by decide)) (Eq.trans (f2 .x31 (by decide)) w1)))
  have sp4 := reg_write_spec (s := s3) (rd := .x6) (v := ((((s.getReg .x27) ||| (s.getReg .x29)) >>> (62 : BitVec 6).toNat) ||| ((s.getReg .x28) ||| (s.getReg .x30)))) (p := pcAt 738) (by decide)
  have w4 : s4.getReg .x6 = ((((s.getReg .x27) ||| (s.getReg .x29)) >>> (62 : BitVec 6).toNat) ||| ((s.getReg .x28) ||| (s.getReg .x30))) := sp4.2.1
  have f4 : ∀ r, r ≠ .x6 → s4.getReg r = s3.getReg r := sp4.2.2.1
  have m4 : ∀ a, s4.getMem a = s3.getMem a := sp4.2.2.2
  let s5 := (s4.setPC (pcAt 748))
  have r5 : GuardedRuns regions s4 s5 1 1 :=
    step_beq_true (regions := regions) (s := s4) (idx := 738) (rs1 := .x6) (rs2 := .x0) (off := (40 : BitVec 13)) (target := pcAt 748) (by decide) rfl rfl (show (s4.getReg .x6 == s4.getReg .x0) = true by rw [(show s4.getReg .x6 = ((((s.getReg .x27) ||| (s.getReg .x29)) >>> (62 : BitVec 6).toNat) ||| ((s.getReg .x28) ||| (s.getReg .x30))) from w4), (getReg_x0_eq s4)]; exact hc738) (by decide)
  have f5 (r : Reg) : s5.getReg r = s4.getReg r := rfl
  have m5 (a : Word) : s5.getMem a = s4.getMem a := rfl
  refine ⟨s5, r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5, rfl, ?_ , ?_ , ?_, ?_⟩
  · exact (Eq.trans (f5 .x6) w4)
  · exact (Eq.trans (f5 .x31) (Eq.trans (f4 .x31 (by decide)) (Eq.trans (f3 .x31 (by decide)) (Eq.trans (f2 .x31 (by decide)) w1))))
  · intro r hr
    have h6 : r ≠ .x6 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    exact (Eq.trans (f5 r) (Eq.trans (f4 r h6) (Eq.trans (f3 r h6) (Eq.trans (f2 r h6) (f1 r h31)))))
  · intro a; exact (Eq.trans (m5 a) (Eq.trans (m4 a) (Eq.trans (m3 a) (Eq.trans (m2 a) (m1 a)))))

theorem scale128_more {regions : MemoryRegions} {s : State} 
    (hpc : s.pc = pcAt 734)
    (hc738 : (((((s.getReg .x27) ||| (s.getReg .x29)) >>> (62 : BitVec 6).toNat) ||| ((s.getReg .x28) ||| (s.getReg .x30))) == (0#64)) = false) :
    ∃ s', GuardedRuns regions s s' 14 14 ∧
      s'.pc = pcAt 734 ∧
      s'.getReg .x6 = ((s.getReg .x30) <<< (56 : BitVec 6).toNat) ∧
      s'.getReg .x27 = (((s.getReg .x27) >>> (8 : BitVec 6).toNat) ||| ((s.getReg .x28) <<< (56 : BitVec 6).toNat)) ∧
      s'.getReg .x28 = ((s.getReg .x28) >>> (8 : BitVec 6).toNat) ∧
      s'.getReg .x29 = (((s.getReg .x29) >>> (8 : BitVec 6).toNat) ||| ((s.getReg .x30) <<< (56 : BitVec 6).toNat)) ∧
      s'.getReg .x30 = ((s.getReg .x30) >>> (8 : BitVec 6).toNat) ∧
      s'.getReg .x31 = ((s.getReg .x28) ||| (s.getReg .x30)) ∧
      (∀ r : Reg, r ∉ ([.x6, .x27, .x28, .x29, .x30, .x31] : List Reg) → s'.getReg r = s.getReg r) ∧
      (∀ a : Word, s'.getMem a = s.getMem a) := by
  let s1 := ((s.setReg .x31 ((s.getReg .x28) ||| (s.getReg .x30))).setPC (pcAt 735))
  have r1 : GuardedRuns regions s s1 1 1 :=
    step_or (regions := regions) (s := s) (idx := 734) (rd := .x31) (rs1 := .x28) (rs2 := .x30) (by decide) hpc rfl (show s.getReg .x28 = (s.getReg .x28) by rfl) (show s.getReg .x30 = (s.getReg .x30) by rfl)
  have sp1 := reg_write_spec (s := s) (rd := .x31) (v := ((s.getReg .x28) ||| (s.getReg .x30))) (p := pcAt 735) (by decide)
  have w1 : s1.getReg .x31 = ((s.getReg .x28) ||| (s.getReg .x30)) := sp1.2.1
  have f1 : ∀ r, r ≠ .x31 → s1.getReg r = s.getReg r := sp1.2.2.1
  have m1 : ∀ a, s1.getMem a = s.getMem a := sp1.2.2.2
  let s2 := ((s1.setReg .x6 ((s.getReg .x27) ||| (s.getReg .x29))).setPC (pcAt 736))
  have r2 : GuardedRuns regions s1 s2 1 1 :=
    step_or (regions := regions) (s := s1) (idx := 735) (rd := .x6) (rs1 := .x27) (rs2 := .x29) (by decide) rfl rfl (show s1.getReg .x27 = (s.getReg .x27) from (f1 .x27 (by decide))) (show s1.getReg .x29 = (s.getReg .x29) from (f1 .x29 (by decide)))
  have sp2 := reg_write_spec (s := s1) (rd := .x6) (v := ((s.getReg .x27) ||| (s.getReg .x29))) (p := pcAt 736) (by decide)
  have w2 : s2.getReg .x6 = ((s.getReg .x27) ||| (s.getReg .x29)) := sp2.2.1
  have f2 : ∀ r, r ≠ .x6 → s2.getReg r = s1.getReg r := sp2.2.2.1
  have m2 : ∀ a, s2.getMem a = s1.getMem a := sp2.2.2.2
  let s3 := ((s2.setReg .x6 (((s.getReg .x27) ||| (s.getReg .x29)) >>> (62 : BitVec 6).toNat)).setPC (pcAt 737))
  have r3 : GuardedRuns regions s2 s3 1 1 :=
    step_srli (regions := regions) (s := s2) (idx := 736) (rd := .x6) (rs1 := .x6) (sh := 62) (by decide) rfl rfl (show s2.getReg .x6 = ((s.getReg .x27) ||| (s.getReg .x29)) from w2)
  have sp3 := reg_write_spec (s := s2) (rd := .x6) (v := (((s.getReg .x27) ||| (s.getReg .x29)) >>> (62 : BitVec 6).toNat)) (p := pcAt 737) (by decide)
  have w3 : s3.getReg .x6 = (((s.getReg .x27) ||| (s.getReg .x29)) >>> (62 : BitVec 6).toNat) := sp3.2.1
  have f3 : ∀ r, r ≠ .x6 → s3.getReg r = s2.getReg r := sp3.2.2.1
  have m3 : ∀ a, s3.getMem a = s2.getMem a := sp3.2.2.2
  let s4 := ((s3.setReg .x6 ((((s.getReg .x27) ||| (s.getReg .x29)) >>> (62 : BitVec 6).toNat) ||| ((s.getReg .x28) ||| (s.getReg .x30)))).setPC (pcAt 738))
  have r4 : GuardedRuns regions s3 s4 1 1 :=
    step_or (regions := regions) (s := s3) (idx := 737) (rd := .x6) (rs1 := .x6) (rs2 := .x31) (by decide) rfl rfl (show s3.getReg .x6 = (((s.getReg .x27) ||| (s.getReg .x29)) >>> (62 : BitVec 6).toNat) from w3) (show s3.getReg .x31 = ((s.getReg .x28) ||| (s.getReg .x30)) from (Eq.trans (f3 .x31 (by decide)) (Eq.trans (f2 .x31 (by decide)) w1)))
  have sp4 := reg_write_spec (s := s3) (rd := .x6) (v := ((((s.getReg .x27) ||| (s.getReg .x29)) >>> (62 : BitVec 6).toNat) ||| ((s.getReg .x28) ||| (s.getReg .x30)))) (p := pcAt 738) (by decide)
  have w4 : s4.getReg .x6 = ((((s.getReg .x27) ||| (s.getReg .x29)) >>> (62 : BitVec 6).toNat) ||| ((s.getReg .x28) ||| (s.getReg .x30))) := sp4.2.1
  have f4 : ∀ r, r ≠ .x6 → s4.getReg r = s3.getReg r := sp4.2.2.1
  have m4 : ∀ a, s4.getMem a = s3.getMem a := sp4.2.2.2
  let s5 := (s4.setPC (pcAt 739))
  have r5 : GuardedRuns regions s4 s5 1 1 :=
    step_beq_false (regions := regions) (s := s4) (idx := 738) (rs1 := .x6) (rs2 := .x0) (off := (40 : BitVec 13)) (by decide) rfl rfl (show (s4.getReg .x6 == s4.getReg .x0) = false by rw [(show s4.getReg .x6 = ((((s.getReg .x27) ||| (s.getReg .x29)) >>> (62 : BitVec 6).toNat) ||| ((s.getReg .x28) ||| (s.getReg .x30))) from w4), (getReg_x0_eq s4)]; exact hc738)
  have f5 (r : Reg) : s5.getReg r = s4.getReg r := rfl
  have m5 (a : Word) : s5.getMem a = s4.getMem a := rfl
  let s6 := ((s5.setReg .x6 ((s.getReg .x28) <<< (56 : BitVec 6).toNat)).setPC (pcAt 740))
  have r6 : GuardedRuns regions s5 s6 1 1 :=
    step_slli (regions := regions) (s := s5) (idx := 739) (rd := .x6) (rs1 := .x28) (sh := 56) (by decide) rfl rfl (show s5.getReg .x28 = (s.getReg .x28) from (Eq.trans (f5 .x28) (Eq.trans (f4 .x28 (by decide)) (Eq.trans (f3 .x28 (by decide)) (Eq.trans (f2 .x28 (by decide)) (f1 .x28 (by decide)))))))
  have sp6 := reg_write_spec (s := s5) (rd := .x6) (v := ((s.getReg .x28) <<< (56 : BitVec 6).toNat)) (p := pcAt 740) (by decide)
  have w6 : s6.getReg .x6 = ((s.getReg .x28) <<< (56 : BitVec 6).toNat) := sp6.2.1
  have f6 : ∀ r, r ≠ .x6 → s6.getReg r = s5.getReg r := sp6.2.2.1
  have m6 : ∀ a, s6.getMem a = s5.getMem a := sp6.2.2.2
  let s7 := ((s6.setReg .x27 ((s.getReg .x27) >>> (8 : BitVec 6).toNat)).setPC (pcAt 741))
  have r7 : GuardedRuns regions s6 s7 1 1 :=
    step_srli (regions := regions) (s := s6) (idx := 740) (rd := .x27) (rs1 := .x27) (sh := 8) (by decide) rfl rfl (show s6.getReg .x27 = (s.getReg .x27) from (Eq.trans (f6 .x27 (by decide)) (Eq.trans (f5 .x27) (Eq.trans (f4 .x27 (by decide)) (Eq.trans (f3 .x27 (by decide)) (Eq.trans (f2 .x27 (by decide)) (f1 .x27 (by decide))))))))
  have sp7 := reg_write_spec (s := s6) (rd := .x27) (v := ((s.getReg .x27) >>> (8 : BitVec 6).toNat)) (p := pcAt 741) (by decide)
  have w7 : s7.getReg .x27 = ((s.getReg .x27) >>> (8 : BitVec 6).toNat) := sp7.2.1
  have f7 : ∀ r, r ≠ .x27 → s7.getReg r = s6.getReg r := sp7.2.2.1
  have m7 : ∀ a, s7.getMem a = s6.getMem a := sp7.2.2.2
  let s8 := ((s7.setReg .x27 (((s.getReg .x27) >>> (8 : BitVec 6).toNat) ||| ((s.getReg .x28) <<< (56 : BitVec 6).toNat))).setPC (pcAt 742))
  have r8 : GuardedRuns regions s7 s8 1 1 :=
    step_or (regions := regions) (s := s7) (idx := 741) (rd := .x27) (rs1 := .x27) (rs2 := .x6) (by decide) rfl rfl (show s7.getReg .x27 = ((s.getReg .x27) >>> (8 : BitVec 6).toNat) from w7) (show s7.getReg .x6 = ((s.getReg .x28) <<< (56 : BitVec 6).toNat) from (Eq.trans (f7 .x6 (by decide)) w6))
  have sp8 := reg_write_spec (s := s7) (rd := .x27) (v := (((s.getReg .x27) >>> (8 : BitVec 6).toNat) ||| ((s.getReg .x28) <<< (56 : BitVec 6).toNat))) (p := pcAt 742) (by decide)
  have w8 : s8.getReg .x27 = (((s.getReg .x27) >>> (8 : BitVec 6).toNat) ||| ((s.getReg .x28) <<< (56 : BitVec 6).toNat)) := sp8.2.1
  have f8 : ∀ r, r ≠ .x27 → s8.getReg r = s7.getReg r := sp8.2.2.1
  have m8 : ∀ a, s8.getMem a = s7.getMem a := sp8.2.2.2
  let s9 := ((s8.setReg .x28 ((s.getReg .x28) >>> (8 : BitVec 6).toNat)).setPC (pcAt 743))
  have r9 : GuardedRuns regions s8 s9 1 1 :=
    step_srli (regions := regions) (s := s8) (idx := 742) (rd := .x28) (rs1 := .x28) (sh := 8) (by decide) rfl rfl (show s8.getReg .x28 = (s.getReg .x28) from (Eq.trans (f8 .x28 (by decide)) (Eq.trans (f7 .x28 (by decide)) (Eq.trans (f6 .x28 (by decide)) (Eq.trans (f5 .x28) (Eq.trans (f4 .x28 (by decide)) (Eq.trans (f3 .x28 (by decide)) (Eq.trans (f2 .x28 (by decide)) (f1 .x28 (by decide))))))))))
  have sp9 := reg_write_spec (s := s8) (rd := .x28) (v := ((s.getReg .x28) >>> (8 : BitVec 6).toNat)) (p := pcAt 743) (by decide)
  have w9 : s9.getReg .x28 = ((s.getReg .x28) >>> (8 : BitVec 6).toNat) := sp9.2.1
  have f9 : ∀ r, r ≠ .x28 → s9.getReg r = s8.getReg r := sp9.2.2.1
  have m9 : ∀ a, s9.getMem a = s8.getMem a := sp9.2.2.2
  let s10 := ((s9.setReg .x6 ((s.getReg .x30) <<< (56 : BitVec 6).toNat)).setPC (pcAt 744))
  have r10 : GuardedRuns regions s9 s10 1 1 :=
    step_slli (regions := regions) (s := s9) (idx := 743) (rd := .x6) (rs1 := .x30) (sh := 56) (by decide) rfl rfl (show s9.getReg .x30 = (s.getReg .x30) from (Eq.trans (f9 .x30 (by decide)) (Eq.trans (f8 .x30 (by decide)) (Eq.trans (f7 .x30 (by decide)) (Eq.trans (f6 .x30 (by decide)) (Eq.trans (f5 .x30) (Eq.trans (f4 .x30 (by decide)) (Eq.trans (f3 .x30 (by decide)) (Eq.trans (f2 .x30 (by decide)) (f1 .x30 (by decide)))))))))))
  have sp10 := reg_write_spec (s := s9) (rd := .x6) (v := ((s.getReg .x30) <<< (56 : BitVec 6).toNat)) (p := pcAt 744) (by decide)
  have w10 : s10.getReg .x6 = ((s.getReg .x30) <<< (56 : BitVec 6).toNat) := sp10.2.1
  have f10 : ∀ r, r ≠ .x6 → s10.getReg r = s9.getReg r := sp10.2.2.1
  have m10 : ∀ a, s10.getMem a = s9.getMem a := sp10.2.2.2
  let s11 := ((s10.setReg .x29 ((s.getReg .x29) >>> (8 : BitVec 6).toNat)).setPC (pcAt 745))
  have r11 : GuardedRuns regions s10 s11 1 1 :=
    step_srli (regions := regions) (s := s10) (idx := 744) (rd := .x29) (rs1 := .x29) (sh := 8) (by decide) rfl rfl (show s10.getReg .x29 = (s.getReg .x29) from (Eq.trans (f10 .x29 (by decide)) (Eq.trans (f9 .x29 (by decide)) (Eq.trans (f8 .x29 (by decide)) (Eq.trans (f7 .x29 (by decide)) (Eq.trans (f6 .x29 (by decide)) (Eq.trans (f5 .x29) (Eq.trans (f4 .x29 (by decide)) (Eq.trans (f3 .x29 (by decide)) (Eq.trans (f2 .x29 (by decide)) (f1 .x29 (by decide))))))))))))
  have sp11 := reg_write_spec (s := s10) (rd := .x29) (v := ((s.getReg .x29) >>> (8 : BitVec 6).toNat)) (p := pcAt 745) (by decide)
  have w11 : s11.getReg .x29 = ((s.getReg .x29) >>> (8 : BitVec 6).toNat) := sp11.2.1
  have f11 : ∀ r, r ≠ .x29 → s11.getReg r = s10.getReg r := sp11.2.2.1
  have m11 : ∀ a, s11.getMem a = s10.getMem a := sp11.2.2.2
  let s12 := ((s11.setReg .x29 (((s.getReg .x29) >>> (8 : BitVec 6).toNat) ||| ((s.getReg .x30) <<< (56 : BitVec 6).toNat))).setPC (pcAt 746))
  have r12 : GuardedRuns regions s11 s12 1 1 :=
    step_or (regions := regions) (s := s11) (idx := 745) (rd := .x29) (rs1 := .x29) (rs2 := .x6) (by decide) rfl rfl (show s11.getReg .x29 = ((s.getReg .x29) >>> (8 : BitVec 6).toNat) from w11) (show s11.getReg .x6 = ((s.getReg .x30) <<< (56 : BitVec 6).toNat) from (Eq.trans (f11 .x6 (by decide)) w10))
  have sp12 := reg_write_spec (s := s11) (rd := .x29) (v := (((s.getReg .x29) >>> (8 : BitVec 6).toNat) ||| ((s.getReg .x30) <<< (56 : BitVec 6).toNat))) (p := pcAt 746) (by decide)
  have w12 : s12.getReg .x29 = (((s.getReg .x29) >>> (8 : BitVec 6).toNat) ||| ((s.getReg .x30) <<< (56 : BitVec 6).toNat)) := sp12.2.1
  have f12 : ∀ r, r ≠ .x29 → s12.getReg r = s11.getReg r := sp12.2.2.1
  have m12 : ∀ a, s12.getMem a = s11.getMem a := sp12.2.2.2
  let s13 := ((s12.setReg .x30 ((s.getReg .x30) >>> (8 : BitVec 6).toNat)).setPC (pcAt 747))
  have r13 : GuardedRuns regions s12 s13 1 1 :=
    step_srli (regions := regions) (s := s12) (idx := 746) (rd := .x30) (rs1 := .x30) (sh := 8) (by decide) rfl rfl (show s12.getReg .x30 = (s.getReg .x30) from (Eq.trans (f12 .x30 (by decide)) (Eq.trans (f11 .x30 (by decide)) (Eq.trans (f10 .x30 (by decide)) (Eq.trans (f9 .x30 (by decide)) (Eq.trans (f8 .x30 (by decide)) (Eq.trans (f7 .x30 (by decide)) (Eq.trans (f6 .x30 (by decide)) (Eq.trans (f5 .x30) (Eq.trans (f4 .x30 (by decide)) (Eq.trans (f3 .x30 (by decide)) (Eq.trans (f2 .x30 (by decide)) (f1 .x30 (by decide))))))))))))))
  have sp13 := reg_write_spec (s := s12) (rd := .x30) (v := ((s.getReg .x30) >>> (8 : BitVec 6).toNat)) (p := pcAt 747) (by decide)
  have w13 : s13.getReg .x30 = ((s.getReg .x30) >>> (8 : BitVec 6).toNat) := sp13.2.1
  have f13 : ∀ r, r ≠ .x30 → s13.getReg r = s12.getReg r := sp13.2.2.1
  have m13 : ∀ a, s13.getMem a = s12.getMem a := sp13.2.2.2
  let s14 := (s13.setPC (pcAt 734))
  have r14 : GuardedRuns regions s13 s14 1 1 :=
    step_j (regions := regions) (s := s13) (idx := 747) (off := (-52 : BitVec 21)) (target := pcAt 734) (by decide) rfl rfl (by decide)
  have f14 (r : Reg) : s14.getReg r = s13.getReg r := rfl
  have m14 (a : Word) : s14.getMem a = s13.getMem a := rfl
  refine ⟨s14, r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8 |>.thenDo r9 |>.thenDo r10 |>.thenDo r11 |>.thenDo r12 |>.thenDo r13 |>.thenDo r14, rfl, ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_, ?_⟩
  · exact (Eq.trans (f14 .x6) (Eq.trans (f13 .x6 (by decide)) (Eq.trans (f12 .x6 (by decide)) (Eq.trans (f11 .x6 (by decide)) w10))))
  · exact (Eq.trans (f14 .x27) (Eq.trans (f13 .x27 (by decide)) (Eq.trans (f12 .x27 (by decide)) (Eq.trans (f11 .x27 (by decide)) (Eq.trans (f10 .x27 (by decide)) (Eq.trans (f9 .x27 (by decide)) w8))))))
  · exact (Eq.trans (f14 .x28) (Eq.trans (f13 .x28 (by decide)) (Eq.trans (f12 .x28 (by decide)) (Eq.trans (f11 .x28 (by decide)) (Eq.trans (f10 .x28 (by decide)) w9)))))
  · exact (Eq.trans (f14 .x29) (Eq.trans (f13 .x29 (by decide)) w12))
  · exact (Eq.trans (f14 .x30) w13)
  · exact (Eq.trans (f14 .x31) (Eq.trans (f13 .x31 (by decide)) (Eq.trans (f12 .x31 (by decide)) (Eq.trans (f11 .x31 (by decide)) (Eq.trans (f10 .x31 (by decide)) (Eq.trans (f9 .x31 (by decide)) (Eq.trans (f8 .x31 (by decide)) (Eq.trans (f7 .x31 (by decide)) (Eq.trans (f6 .x31 (by decide)) (Eq.trans (f5 .x31) (Eq.trans (f4 .x31 (by decide)) (Eq.trans (f3 .x31 (by decide)) (Eq.trans (f2 .x31 (by decide)) w1)))))))))))))
  · intro r hr
    have h6 : r ≠ .x6 := by intro h; apply hr; simp [h]
    have h27 : r ≠ .x27 := by intro h; apply hr; simp [h]
    have h28 : r ≠ .x28 := by intro h; apply hr; simp [h]
    have h29 : r ≠ .x29 := by intro h; apply hr; simp [h]
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    exact (Eq.trans (f14 r) (Eq.trans (f13 r h30) (Eq.trans (f12 r h29) (Eq.trans (f11 r h29) (Eq.trans (f10 r h6) (Eq.trans (f9 r h28) (Eq.trans (f8 r h27) (Eq.trans (f7 r h27) (Eq.trans (f6 r h6) (Eq.trans (f5 r) (Eq.trans (f4 r h6) (Eq.trans (f3 r h6) (Eq.trans (f2 r h6) (f1 r h31))))))))))))))
  · intro a; exact (Eq.trans (m14 a) (Eq.trans (m13 a) (Eq.trans (m12 a) (Eq.trans (m11 a) (Eq.trans (m10 a) (Eq.trans (m9 a) (Eq.trans (m8 a) (Eq.trans (m7 a) (Eq.trans (m6 a) (Eq.trans (m5 a) (Eq.trans (m4 a) (Eq.trans (m3 a) (Eq.trans (m2 a) (m1 a))))))))))))))

theorem divide128_nonneg {regions : MemoryRegions} {s : State} {retIdx : Nat} (hret : retIdx < 755) (hra : s.getReg .x1 = pcAt retIdx)
    (hpc : s.pc = pcAt 748)
    (hc752 : ((s.getReg .x17) == (0#64)) = true) :
    ∃ s', GuardedRuns regions s s' 6 9 ∧
      s'.pc = pcAt retIdx ∧
      s'.getReg .x31 = (rv64_divu ((s.getReg .x27) + (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) (s.getReg .x29)) ∧
      (∀ r : Reg, r ∉ ([.x31] : List Reg) → s'.getReg r = s.getReg r) ∧
      (∀ a : Word, s'.getMem a = s.getMem a) := by
  let s1 := ((s.setReg .x31 ((s.getReg .x29) + signExtend12 (-1 : BitVec 12))).setPC (pcAt 749))
  have r1 : GuardedRuns regions s s1 1 1 :=
    step_addi (regions := regions) (s := s) (idx := 748) (rd := .x31) (rs1 := .x29) (imm := (-1 : BitVec 12)) (by decide) hpc rfl (show s.getReg .x29 = (s.getReg .x29) by rfl)
  have sp1 := reg_write_spec (s := s) (rd := .x31) (v := ((s.getReg .x29) + signExtend12 (-1 : BitVec 12))) (p := pcAt 749) (by decide)
  have w1 : s1.getReg .x31 = ((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) := sp1.2.1
  have f1 : ∀ r, r ≠ .x31 → s1.getReg r = s.getReg r := sp1.2.2.1
  have m1 : ∀ a, s1.getMem a = s.getMem a := sp1.2.2.2
  let s2 := ((s1.setReg .x31 (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)).setPC (pcAt 750))
  have r2 : GuardedRuns regions s1 s2 1 1 :=
    step_srli (regions := regions) (s := s1) (idx := 749) (rd := .x31) (rs1 := .x31) (sh := 1) (by decide) rfl rfl (show s1.getReg .x31 = ((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) from w1)
  have sp2 := reg_write_spec (s := s1) (rd := .x31) (v := (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) (p := pcAt 750) (by decide)
  have w2 : s2.getReg .x31 = (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat) := sp2.2.1
  have f2 : ∀ r, r ≠ .x31 → s2.getReg r = s1.getReg r := sp2.2.2.1
  have m2 : ∀ a, s2.getMem a = s1.getMem a := sp2.2.2.2
  let s3 := ((s2.setReg .x31 ((s.getReg .x27) + (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat))).setPC (pcAt 751))
  have r3 : GuardedRuns regions s2 s3 1 1 :=
    step_add (regions := regions) (s := s2) (idx := 750) (rd := .x31) (rs1 := .x27) (rs2 := .x31) (by decide) rfl rfl (show s2.getReg .x27 = (s.getReg .x27) from (Eq.trans (f2 .x27 (by decide)) (f1 .x27 (by decide)))) (show s2.getReg .x31 = (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat) from w2)
  have sp3 := reg_write_spec (s := s2) (rd := .x31) (v := ((s.getReg .x27) + (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat))) (p := pcAt 751) (by decide)
  have w3 : s3.getReg .x31 = ((s.getReg .x27) + (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) := sp3.2.1
  have f3 : ∀ r, r ≠ .x31 → s3.getReg r = s2.getReg r := sp3.2.2.1
  have m3 : ∀ a, s3.getMem a = s2.getMem a := sp3.2.2.2
  let s4 := ((s3.setReg .x31 (rv64_divu ((s.getReg .x27) + (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) (s.getReg .x29))).setPC (pcAt 752))
  have r4 : GuardedRuns regions s3 s4 1 4 :=
    step_divu (regions := regions) (s := s3) (idx := 751) (rd := .x31) (rs1 := .x31) (rs2 := .x29) (by decide) rfl rfl (show s3.getReg .x31 = ((s.getReg .x27) + (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) from w3) (show s3.getReg .x29 = (s.getReg .x29) from (Eq.trans (f3 .x29 (by decide)) (Eq.trans (f2 .x29 (by decide)) (f1 .x29 (by decide)))))
  have sp4 := reg_write_spec (s := s3) (rd := .x31) (v := (rv64_divu ((s.getReg .x27) + (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) (s.getReg .x29))) (p := pcAt 752) (by decide)
  have w4 : s4.getReg .x31 = (rv64_divu ((s.getReg .x27) + (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) (s.getReg .x29)) := sp4.2.1
  have f4 : ∀ r, r ≠ .x31 → s4.getReg r = s3.getReg r := sp4.2.2.1
  have m4 : ∀ a, s4.getMem a = s3.getMem a := sp4.2.2.2
  let s5 := (s4.setPC (pcAt 754))
  have r5 : GuardedRuns regions s4 s5 1 1 :=
    step_beq_true (regions := regions) (s := s4) (idx := 752) (rs1 := .x17) (rs2 := .x0) (off := (8 : BitVec 13)) (target := pcAt 754) (by decide) rfl rfl (show (s4.getReg .x17 == s4.getReg .x0) = true by rw [(show s4.getReg .x17 = (s.getReg .x17) from (Eq.trans (f4 .x17 (by decide)) (Eq.trans (f3 .x17 (by decide)) (Eq.trans (f2 .x17 (by decide)) (f1 .x17 (by decide)))))), (getReg_x0_eq s4)]; exact hc752) (by decide)
  have f5 (r : Reg) : s5.getReg r = s4.getReg r := rfl
  have m5 (a : Word) : s5.getMem a = s4.getMem a := rfl
  let s6 := (s5.setPC (pcAt retIdx))
  have r6 : GuardedRuns regions s5 s6 1 1 :=
    step_jalr_ret (regions := regions) (s := s5) (idx := 754) (retIdx := retIdx) (rs1 := .x1) (by decide) hret rfl rfl (show s5.getReg .x1 = pcAt retIdx by rw [(show s5.getReg .x1 = (s.getReg .x1) from (Eq.trans (f5 .x1) (Eq.trans (f4 .x1 (by decide)) (Eq.trans (f3 .x1 (by decide)) (Eq.trans (f2 .x1 (by decide)) (f1 .x1 (by decide)))))))]; exact hra)
  have f6 (r : Reg) : s6.getReg r = s5.getReg r := rfl
  have m6 (a : Word) : s6.getMem a = s5.getMem a := rfl
  refine ⟨s6, r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6, rfl, ?_ , ?_, ?_⟩
  · exact (Eq.trans (f6 .x31) (Eq.trans (f5 .x31) w4))
  · intro r hr
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    exact (Eq.trans (f6 r) (Eq.trans (f5 r) (Eq.trans (f4 r h31) (Eq.trans (f3 r h31) (Eq.trans (f2 r h31) (f1 r h31))))))
  · intro a; exact (Eq.trans (m6 a) (Eq.trans (m5 a) (Eq.trans (m4 a) (Eq.trans (m3 a) (Eq.trans (m2 a) (m1 a))))))

theorem divide128_neg {regions : MemoryRegions} {s : State} {retIdx : Nat} (hret : retIdx < 755) (hra : s.getReg .x1 = pcAt retIdx)
    (hpc : s.pc = pcAt 748)
    (hc752 : ((s.getReg .x17) == (0#64)) = false) :
    ∃ s', GuardedRuns regions s s' 7 10 ∧
      s'.pc = pcAt retIdx ∧
      s'.getReg .x31 = ((0#64) - (rv64_divu ((s.getReg .x27) + (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) (s.getReg .x29))) ∧
      (∀ r : Reg, r ∉ ([.x31] : List Reg) → s'.getReg r = s.getReg r) ∧
      (∀ a : Word, s'.getMem a = s.getMem a) := by
  let s1 := ((s.setReg .x31 ((s.getReg .x29) + signExtend12 (-1 : BitVec 12))).setPC (pcAt 749))
  have r1 : GuardedRuns regions s s1 1 1 :=
    step_addi (regions := regions) (s := s) (idx := 748) (rd := .x31) (rs1 := .x29) (imm := (-1 : BitVec 12)) (by decide) hpc rfl (show s.getReg .x29 = (s.getReg .x29) by rfl)
  have sp1 := reg_write_spec (s := s) (rd := .x31) (v := ((s.getReg .x29) + signExtend12 (-1 : BitVec 12))) (p := pcAt 749) (by decide)
  have w1 : s1.getReg .x31 = ((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) := sp1.2.1
  have f1 : ∀ r, r ≠ .x31 → s1.getReg r = s.getReg r := sp1.2.2.1
  have m1 : ∀ a, s1.getMem a = s.getMem a := sp1.2.2.2
  let s2 := ((s1.setReg .x31 (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)).setPC (pcAt 750))
  have r2 : GuardedRuns regions s1 s2 1 1 :=
    step_srli (regions := regions) (s := s1) (idx := 749) (rd := .x31) (rs1 := .x31) (sh := 1) (by decide) rfl rfl (show s1.getReg .x31 = ((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) from w1)
  have sp2 := reg_write_spec (s := s1) (rd := .x31) (v := (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) (p := pcAt 750) (by decide)
  have w2 : s2.getReg .x31 = (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat) := sp2.2.1
  have f2 : ∀ r, r ≠ .x31 → s2.getReg r = s1.getReg r := sp2.2.2.1
  have m2 : ∀ a, s2.getMem a = s1.getMem a := sp2.2.2.2
  let s3 := ((s2.setReg .x31 ((s.getReg .x27) + (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat))).setPC (pcAt 751))
  have r3 : GuardedRuns regions s2 s3 1 1 :=
    step_add (regions := regions) (s := s2) (idx := 750) (rd := .x31) (rs1 := .x27) (rs2 := .x31) (by decide) rfl rfl (show s2.getReg .x27 = (s.getReg .x27) from (Eq.trans (f2 .x27 (by decide)) (f1 .x27 (by decide)))) (show s2.getReg .x31 = (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat) from w2)
  have sp3 := reg_write_spec (s := s2) (rd := .x31) (v := ((s.getReg .x27) + (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat))) (p := pcAt 751) (by decide)
  have w3 : s3.getReg .x31 = ((s.getReg .x27) + (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) := sp3.2.1
  have f3 : ∀ r, r ≠ .x31 → s3.getReg r = s2.getReg r := sp3.2.2.1
  have m3 : ∀ a, s3.getMem a = s2.getMem a := sp3.2.2.2
  let s4 := ((s3.setReg .x31 (rv64_divu ((s.getReg .x27) + (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) (s.getReg .x29))).setPC (pcAt 752))
  have r4 : GuardedRuns regions s3 s4 1 4 :=
    step_divu (regions := regions) (s := s3) (idx := 751) (rd := .x31) (rs1 := .x31) (rs2 := .x29) (by decide) rfl rfl (show s3.getReg .x31 = ((s.getReg .x27) + (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) from w3) (show s3.getReg .x29 = (s.getReg .x29) from (Eq.trans (f3 .x29 (by decide)) (Eq.trans (f2 .x29 (by decide)) (f1 .x29 (by decide)))))
  have sp4 := reg_write_spec (s := s3) (rd := .x31) (v := (rv64_divu ((s.getReg .x27) + (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) (s.getReg .x29))) (p := pcAt 752) (by decide)
  have w4 : s4.getReg .x31 = (rv64_divu ((s.getReg .x27) + (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) (s.getReg .x29)) := sp4.2.1
  have f4 : ∀ r, r ≠ .x31 → s4.getReg r = s3.getReg r := sp4.2.2.1
  have m4 : ∀ a, s4.getMem a = s3.getMem a := sp4.2.2.2
  let s5 := (s4.setPC (pcAt 753))
  have r5 : GuardedRuns regions s4 s5 1 1 :=
    step_beq_false (regions := regions) (s := s4) (idx := 752) (rs1 := .x17) (rs2 := .x0) (off := (8 : BitVec 13)) (by decide) rfl rfl (show (s4.getReg .x17 == s4.getReg .x0) = false by rw [(show s4.getReg .x17 = (s.getReg .x17) from (Eq.trans (f4 .x17 (by decide)) (Eq.trans (f3 .x17 (by decide)) (Eq.trans (f2 .x17 (by decide)) (f1 .x17 (by decide)))))), (getReg_x0_eq s4)]; exact hc752)
  have f5 (r : Reg) : s5.getReg r = s4.getReg r := rfl
  have m5 (a : Word) : s5.getMem a = s4.getMem a := rfl
  let s6 := ((s5.setReg .x31 ((0#64) - (rv64_divu ((s.getReg .x27) + (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) (s.getReg .x29)))).setPC (pcAt 754))
  have r6 : GuardedRuns regions s5 s6 1 1 :=
    step_sub (regions := regions) (s := s5) (idx := 753) (rd := .x31) (rs1 := .x0) (rs2 := .x31) (by decide) rfl rfl (getReg_x0_eq s5) (show s5.getReg .x31 = (rv64_divu ((s.getReg .x27) + (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) (s.getReg .x29)) from (Eq.trans (f5 .x31) w4))
  have sp6 := reg_write_spec (s := s5) (rd := .x31) (v := ((0#64) - (rv64_divu ((s.getReg .x27) + (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) (s.getReg .x29)))) (p := pcAt 754) (by decide)
  have w6 : s6.getReg .x31 = ((0#64) - (rv64_divu ((s.getReg .x27) + (((s.getReg .x29) + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) (s.getReg .x29))) := sp6.2.1
  have f6 : ∀ r, r ≠ .x31 → s6.getReg r = s5.getReg r := sp6.2.2.1
  have m6 : ∀ a, s6.getMem a = s5.getMem a := sp6.2.2.2
  let s7 := (s6.setPC (pcAt retIdx))
  have r7 : GuardedRuns regions s6 s7 1 1 :=
    step_jalr_ret (regions := regions) (s := s6) (idx := 754) (retIdx := retIdx) (rs1 := .x1) (by decide) hret rfl rfl (show s6.getReg .x1 = pcAt retIdx by rw [(show s6.getReg .x1 = (s.getReg .x1) from (Eq.trans (f6 .x1 (by decide)) (Eq.trans (f5 .x1) (Eq.trans (f4 .x1 (by decide)) (Eq.trans (f3 .x1 (by decide)) (Eq.trans (f2 .x1 (by decide)) (f1 .x1 (by decide))))))))]; exact hra)
  have f7 (r : Reg) : s7.getReg r = s6.getReg r := rfl
  have m7 (a : Word) : s7.getMem a = s6.getMem a := rfl
  refine ⟨s7, r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7, rfl, ?_ , ?_, ?_⟩
  · exact (Eq.trans (f7 .x31) w6)
  · intro r hr
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    exact (Eq.trans (f7 r) (Eq.trans (f6 r h31) (Eq.trans (f5 r) (Eq.trans (f4 r h31) (Eq.trans (f3 r h31) (Eq.trans (f2 r h31) (f1 r h31)))))))
  · intro a; exact (Eq.trans (m7 a) (Eq.trans (m6 a) (Eq.trans (m5 a) (Eq.trans (m4 a) (Eq.trans (m3 a) (Eq.trans (m2 a) (m1 a)))))))

end HermiteSVP.Rank4Research
