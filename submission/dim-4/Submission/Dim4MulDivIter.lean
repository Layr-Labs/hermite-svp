import Submission.Dim4MulDivOps

/-! Modular, linear-time `run_div_loop_iter` (`idx = 712..758`, ≤ 47 steps/cycles)
split into four standalone helpers (`run_div_shift`, `run_div_cmp`, `run_div_sub`, `run_div_tail`)
with zero cross-step `rfl`/`simp` unfolding. -/

namespace HermiteSVP.Dim4

open Riscv RiscvZkvm.Rv64 Starter

private theorem pc_adv_iter (st : State) (k : Nat) (h : st.pc = BitVec.ofNat 64 (4096 + 4 * k)) :
    st.pc + 4 = BitVec.ofNat 64 (4096 + 4 * (k + 1)) := by
  rw [h]; change BitVec.ofNat 64 _ + BitVec.ofNat 64 4 = _
  rw [← BitVec.ofNat_add]; congr 1

private theorem step_srli (s : State) (rd rs : Reg) (sh : BitVec 6) (hdr : rd ≠ .x0) :
    (execInstrBr s (.SRLI rd rs sh)).mem = s.mem ∧
    (execInstrBr s (.SRLI rd rs sh)).getReg rd = (s.getReg rs) >>> sh.toNat ∧
    ∀ r : Reg, r ≠ rd → (execInstrBr s (.SRLI rd rs sh)).getReg r = s.getReg r := by
  refine ⟨by simp [execInstrBr, MachineState.setReg, MachineState.setPC], ?_, fun r hr => ?_⟩
  · simp [execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setPC, hdr]
  · simp [execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, hr.symm]

private theorem step_slli (s : State) (rd rs : Reg) (sh : BitVec 6) (hdr : rd ≠ .x0) :
    (execInstrBr s (.SLLI rd rs sh)).mem = s.mem ∧
    (execInstrBr s (.SLLI rd rs sh)).getReg rd = (s.getReg rs) <<< sh.toNat ∧
    ∀ r : Reg, r ≠ rd → (execInstrBr s (.SLLI rd rs sh)).getReg r = s.getReg r := by
  refine ⟨by simp [execInstrBr, MachineState.setReg, MachineState.setPC], ?_, fun r hr => ?_⟩
  · simp [execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setPC, hdr]
  · simp [execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, hr.symm]

private theorem step_or (s : State) (rd ra rb : Reg) (hdr : rd ≠ .x0) :
    (execInstrBr s (.OR rd ra rb)).mem = s.mem ∧
    (execInstrBr s (.OR rd ra rb)).getReg rd = (s.getReg ra) ||| (s.getReg rb) ∧
    ∀ r : Reg, r ≠ rd → (execInstrBr s (.OR rd ra rb)).getReg r = s.getReg r := by
  refine ⟨by simp [execInstrBr, MachineState.setReg, MachineState.setPC], ?_, fun r hr => ?_⟩
  · simp [execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setPC, hdr]
  · simp [execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, hr.symm]

private theorem step_sltu (s : State) (rd ra rb : Reg) (hdr : rd ≠ .x0) :
    (execInstrBr s (.SLTU rd ra rb)).mem = s.mem ∧
    (execInstrBr s (.SLTU rd ra rb)).getReg rd = (if BitVec.ult (s.getReg ra) (s.getReg rb) then 1#64 else 0#64) ∧
    ∀ r : Reg, r ≠ rd → (execInstrBr s (.SLTU rd ra rb)).getReg r = s.getReg r := by
  refine ⟨by simp [execInstrBr, MachineState.setReg, MachineState.setPC], ?_, fun r hr => ?_⟩
  · simp [execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setPC, hdr]
  · simp [execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, hr.symm]

private theorem step_sub (s : State) (rd ra rb : Reg) (hdr : rd ≠ .x0) :
    (execInstrBr s (.SUB rd ra rb)).mem = s.mem ∧
    (execInstrBr s (.SUB rd ra rb)).getReg rd = s.getReg ra - s.getReg rb ∧
    ∀ r : Reg, r ≠ rd → (execInstrBr s (.SUB rd ra rb)).getReg r = s.getReg r := by
  refine ⟨by simp [execInstrBr, MachineState.setReg, MachineState.setPC], ?_, fun r hr => ?_⟩
  · simp [execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setPC, hdr]
  · simp [execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, hr.symm]

private theorem step_ori (s : State) (rd rs : Reg) (imm : BitVec 12) (hdr : rd ≠ .x0) :
    (execInstrBr s (.ORI rd rs imm)).mem = s.mem ∧
    (execInstrBr s (.ORI rd rs imm)).getReg rd = (s.getReg rs) ||| signExtend12 imm ∧
    ∀ r : Reg, r ≠ rd → (execInstrBr s (.ORI rd rs imm)).getReg r = s.getReg r := by
  refine ⟨by simp [execInstrBr, MachineState.setReg, MachineState.setPC], ?_, fun r hr => ?_⟩
  · simp [execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setPC, hdr]
  · simp [execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, hr.symm]

/-- Compose a 3-instruction limb shift `(t := lo >>> 63; hi := hi <<< 1; hi := hi ||| t)`. -/
private theorem run_shift_limb {regions : MemoryRegions} {s : State} {idx : Nat}
    {hi lo : Reg} (hidx : idx + 3 < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hhi0 : hi ≠ .x0) (hhi_t : hi ≠ .x30) (hlo_t : lo ≠ .x30) (hlo_hi : lo ≠ hi)
    (d0 : (image.code[idx]?).bind decodeInstruction = some (.base (.SRLI .x30 lo 63)))
    (d1 : (image.code[idx+1]?).bind decodeInstruction = some (.base (.SLLI hi hi 1)))
    (d2 : (image.code[idx+2]?).bind decodeInstruction = some (.base (.OR hi hi .x30))) :
    ∃ s', GuardedRuns regions image s s' 3 3 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 3)) ∧
      s'.mem = s.mem ∧
      s'.getReg hi = ((s.getReg hi) <<< 1) ||| ((s.getReg lo) >>> 63) ∧
      ∀ r : Reg, r ≠ hi → r ≠ .x30 → s'.getReg r = s.getReg r := by
  let s1 := execInstrBr s (.SRLI .x30 lo 63)
  let s2 := execInstrBr s1 (.SLLI hi hi 1)
  let s3 := execInstrBr s2 (.OR hi hi .x30)
  have p1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) := pc_adv_iter s idx hpc
  have p2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 2)) := pc_adv_iter s1 (idx + 1) p1
  have p3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 3)) := pc_adv_iter s2 (idx + 2) p2
  have r := ((pure_step_exec (regions := regions) (by omega) hpc d0).thenDo
    (pure_step_exec (regions := regions) (by omega) p1 d1)).thenDo
    (pure_step_exec (regions := regions) (by omega) p2 d2)
  have t1 := step_srli s .x30 lo 63 (by decide)
  have t2 := step_slli s1 hi hi 1 hhi0
  have t3 := step_or s2 hi hi .x30 hhi0
  refine ⟨s3, by simpa only [instructionCycles, Nat.reduceAdd] using r, p3,
    t3.1.trans (t2.1.trans t1.1), ?_, fun r hrh hrt => ?_⟩
  · rw [t3.2.1, t2.2.1, t2.2.2 .x30 hhi_t.symm, t1.2.1, t1.2.2 hi hhi_t]
    simp only [show (1 : BitVec 6).toNat = 1 from rfl, show (63 : BitVec 6).toNat = 63 from rfl]
  · rw [t3.2.2 r hrh, t2.2.2 r hrh, t1.2.2 r hrt]

/-- Phase 1 of `div_loop` (`idx = 712..733`, 22 steps, 22 cycles): 512-bit left shift of `(R, N)`. -/
private theorem run_div_shift {regions : MemoryRegions} (s : State)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 712))
    (hR1_lt : toU256 (s.getReg .x5) (s.getReg .x6) (s.getReg .x7) (s.getReg .x28) * 2 +
      (toU256 (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13) * 2) / B256 < B256) :
    let N := toU256 (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13)
    let R := toU256 (s.getReg .x5) (s.getReg .x6) (s.getReg .x7) (s.getReg .x28)
    ∃ s', GuardedRuns regions image s s' 22 22 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * 734) ∧
      s'.mem = s.mem ∧
      (s'.getReg .x10).toNat % 2 = 0 ∧
      toU256 (s'.getReg .x10) (s'.getReg .x11) (s'.getReg .x12) (s'.getReg .x13) = (N * 2) % B256 ∧
      toU256 (s'.getReg .x5) (s'.getReg .x6) (s'.getReg .x7) (s'.getReg .x28) = R * 2 + (N * 2) / B256 ∧
      ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 →
        r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → s'.getReg r = s.getReg r := by
  intro N R
  -- 712: SRLI t4, a3, 63
  let s1 := execInstrBr s (.SRLI .x29 .x13 63)
  have p1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 713) := pc_adv_iter s 712 hpc
  have r1 := pure_step_exec (regions := regions) (by decide) hpc dec_712
  have t1 := step_srli s .x29 .x13 63 (by decide)
  -- 713..715: a3 := (a3 <<< 1) ||| (a2 >>> 63)
  obtain ⟨s2, r2, p2, m2, h2_13, g2⟩ := run_shift_limb (regions := regions) (idx := 713) (hi := .x13) (lo := .x12)
    (by decide) p1 (by decide) (by decide) (by decide) (by decide) dec_713 dec_714 dec_715
  -- 716..718: a2 := (a2 <<< 1) ||| (a1 >>> 63)
  obtain ⟨s3, r3, p3, m3, h3_12, g3⟩ := run_shift_limb (regions := regions) (idx := 716) (hi := .x12) (lo := .x11)
    (by decide) p2 (by decide) (by decide) (by decide) (by decide) dec_716 dec_717 dec_718
  -- 719..721: a1 := (a1 <<< 1) ||| (a0 >>> 63)
  obtain ⟨s4, r4, p4, m4, h4_11, g4⟩ := run_shift_limb (regions := regions) (idx := 719) (hi := .x11) (lo := .x10)
    (by decide) p3 (by decide) (by decide) (by decide) (by decide) dec_719 dec_720 dec_721
  -- 722: SLLI a0, a0, 1
  let s5 := execInstrBr s4 (.SLLI .x10 .x10 1)
  have p5 : s5.pc = BitVec.ofNat 64 (4096 + 4 * 723) := pc_adv_iter s4 722 p4
  have r5 := pure_step_exec (regions := regions) (by decide) p4 dec_722
  have t5 := step_slli s4 .x10 .x10 1 (by decide)
  -- 723..725: t3 := (t3 <<< 1) ||| (t2 >>> 63)
  obtain ⟨s6, r6, p6, m6, h6_28, g6⟩ := run_shift_limb (regions := regions) (idx := 723) (hi := .x28) (lo := .x7)
    (by decide) p5 (by decide) (by decide) (by decide) (by decide) dec_723 dec_724 dec_725
  -- 726..728: t2 := (t2 <<< 1) ||| (t1 >>> 63)
  obtain ⟨s7, r7, p7, m7, h7_7, g7⟩ := run_shift_limb (regions := regions) (idx := 726) (hi := .x7) (lo := .x6)
    (by decide) p6 (by decide) (by decide) (by decide) (by decide) dec_726 dec_727 dec_728
  -- 729..731: t1 := (t1 <<< 1) ||| (t0 >>> 63)
  obtain ⟨s8, r8, p8, m8, h8_6, g8⟩ := run_shift_limb (regions := regions) (idx := 729) (hi := .x6) (lo := .x5)
    (by decide) p7 (by decide) (by decide) (by decide) (by decide) dec_729 dec_730 dec_731
  -- 732..733: t0 := (t0 <<< 1) ||| t4
  let s9 := execInstrBr s8 (.SLLI .x5 .x5 1)
  let s10 := execInstrBr s9 (.OR .x5 .x5 .x29)
  have p9 : s9.pc = BitVec.ofNat 64 (4096 + 4 * 733) := pc_adv_iter s8 732 p8
  have p10 : s10.pc = BitVec.ofNat 64 (4096 + 4 * 734) := pc_adv_iter s9 733 p9
  have r9 := pure_step_exec (regions := regions) (by decide) p8 dec_732
  have r10 := pure_step_exec (regions := regions) (by decide) p9 dec_733
  have t9 := step_slli s8 .x5 .x5 1 (by decide)
  have t10 := step_or s9 .x5 .x5 .x29 (by decide)
  have r_all := ((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10
  have hmem : s10.mem = s.mem :=
    t10.1.trans (t9.1.trans (m8.trans (m7.trans (m6.trans (t5.1.trans (m4.trans (m3.trans (m2.trans t1.1))))))))
  -- Extract final shifted limbs linearly
  have o_13 : s10.getReg .x13 = ((s.getReg .x13) <<< 1) ||| ((s.getReg .x12) >>> 63) := by
    rw [t10.2.2 .x13 (by decide), t9.2.2 .x13 (by decide), g8 .x13 (by decide) (by decide),
      g7 .x13 (by decide) (by decide), g6 .x13 (by decide) (by decide), t5.2.2 .x13 (by decide),
      g4 .x13 (by decide) (by decide), g3 .x13 (by decide) (by decide), h2_13,
      t1.2.2 .x13 (by decide), t1.2.2 .x12 (by decide)]
  have o_12 : s10.getReg .x12 = ((s.getReg .x12) <<< 1) ||| ((s.getReg .x11) >>> 63) := by
    rw [t10.2.2 .x12 (by decide), t9.2.2 .x12 (by decide), g8 .x12 (by decide) (by decide),
      g7 .x12 (by decide) (by decide), g6 .x12 (by decide) (by decide), t5.2.2 .x12 (by decide),
      g4 .x12 (by decide) (by decide), h3_12, g2 .x12 (by decide) (by decide), g2 .x11 (by decide) (by decide),
      t1.2.2 .x12 (by decide), t1.2.2 .x11 (by decide)]
  have o_11 : s10.getReg .x11 = ((s.getReg .x11) <<< 1) ||| ((s.getReg .x10) >>> 63) := by
    rw [t10.2.2 .x11 (by decide), t9.2.2 .x11 (by decide), g8 .x11 (by decide) (by decide),
      g7 .x11 (by decide) (by decide), g6 .x11 (by decide) (by decide), t5.2.2 .x11 (by decide),
      h4_11, g3 .x11 (by decide) (by decide), g3 .x10 (by decide) (by decide),
      g2 .x11 (by decide) (by decide), g2 .x10 (by decide) (by decide),
      t1.2.2 .x11 (by decide), t1.2.2 .x10 (by decide)]
  have o_10 : s10.getReg .x10 = (s.getReg .x10) <<< 1 := by
    rw [t10.2.2 .x10 (by decide), t9.2.2 .x10 (by decide), g8 .x10 (by decide) (by decide),
      g7 .x10 (by decide) (by decide), g6 .x10 (by decide) (by decide), t5.2.1,
      g4 .x10 (by decide) (by decide), g3 .x10 (by decide) (by decide), g2 .x10 (by decide) (by decide),
      t1.2.2 .x10 (by decide)]
    simp only [show (1 : BitVec 6).toNat = 1 from rfl]
  have o_28 : s10.getReg .x28 = ((s.getReg .x28) <<< 1) ||| ((s.getReg .x7) >>> 63) := by
    rw [t10.2.2 .x28 (by decide), t9.2.2 .x28 (by decide), g8 .x28 (by decide) (by decide),
      g7 .x28 (by decide) (by decide), h6_28, t5.2.2 .x28 (by decide), t5.2.2 .x7 (by decide),
      g4 .x28 (by decide) (by decide), g4 .x7 (by decide) (by decide),
      g3 .x28 (by decide) (by decide), g3 .x7 (by decide) (by decide),
      g2 .x28 (by decide) (by decide), g2 .x7 (by decide) (by decide),
      t1.2.2 .x28 (by decide), t1.2.2 .x7 (by decide)]
  have o_7 : s10.getReg .x7 = ((s.getReg .x7) <<< 1) ||| ((s.getReg .x6) >>> 63) := by
    rw [t10.2.2 .x7 (by decide), t9.2.2 .x7 (by decide), g8 .x7 (by decide) (by decide), h7_7,
      g6 .x7 (by decide) (by decide), g6 .x6 (by decide) (by decide),
      t5.2.2 .x7 (by decide), t5.2.2 .x6 (by decide),
      g4 .x7 (by decide) (by decide), g4 .x6 (by decide) (by decide),
      g3 .x7 (by decide) (by decide), g3 .x6 (by decide) (by decide),
      g2 .x7 (by decide) (by decide), g2 .x6 (by decide) (by decide),
      t1.2.2 .x7 (by decide), t1.2.2 .x6 (by decide)]
  have o_6 : s10.getReg .x6 = ((s.getReg .x6) <<< 1) ||| ((s.getReg .x5) >>> 63) := by
    rw [t10.2.2 .x6 (by decide), t9.2.2 .x6 (by decide), h8_6,
      g7 .x6 (by decide) (by decide), g7 .x5 (by decide) (by decide),
      g6 .x6 (by decide) (by decide), g6 .x5 (by decide) (by decide),
      t5.2.2 .x6 (by decide), t5.2.2 .x5 (by decide),
      g4 .x6 (by decide) (by decide), g4 .x5 (by decide) (by decide),
      g3 .x6 (by decide) (by decide), g3 .x5 (by decide) (by decide),
      g2 .x6 (by decide) (by decide), g2 .x5 (by decide) (by decide),
      t1.2.2 .x6 (by decide), t1.2.2 .x5 (by decide)]
  have o_5 : s10.getReg .x5 = ((s.getReg .x5) <<< 1) ||| ((s.getReg .x13) >>> 63) := by
    rw [t10.2.1, t9.2.1, t9.2.2 .x29 (by decide),
      g8 .x5 (by decide) (by decide), g8 .x29 (by decide) (by decide),
      g7 .x5 (by decide) (by decide), g7 .x29 (by decide) (by decide),
      g6 .x5 (by decide) (by decide), g6 .x29 (by decide) (by decide),
      t5.2.2 .x5 (by decide), t5.2.2 .x29 (by decide),
      g4 .x5 (by decide) (by decide), g4 .x29 (by decide) (by decide),
      g3 .x5 (by decide) (by decide), g3 .x29 (by decide) (by decide),
      g2 .x5 (by decide) (by decide), g2 .x29 (by decide) (by decide),
      t1.2.2 .x5 (by decide), t1.2.1]
    simp only [show (1 : BitVec 6).toNat = 1 from rfl, show (63 : BitVec 6).toNat = 63 from rfl]
  have hsh := shift_left_256_pair
    (s.getReg .x5) (s.getReg .x6) (s.getReg .x7) (s.getReg .x28)
    (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13)
  refine ⟨s10, by simpa only [instructionCycles, Nat.reduceAdd] using r_all, p10, hmem,
    by rw [o_10, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega, ?_, ?_, ?_⟩
  · rw [o_10, o_11, o_12, o_13]; exact hsh.1
  · rw [o_5, o_6, o_7, o_28]; have := hsh.2; rwa [Nat.mod_eq_of_lt hR1_lt] at this
  · intro r h5 h6 h7 h28 h29 h30 h10 h11 h12 h13
    rw [t10.2.2 r h5, t9.2.2 r h5, g8 r h6 h30, g7 r h7 h30, g6 r h28 h30, t5.2.2 r h10,
      g4 r h11 h30, g3 r h12 h30, g2 r h13 h30, t1.2.2 r h29]

/-- Phase 2 of `div_loop` (`idx = 734..741`, ≤ 8 steps/cycles): compare `R1` vs `D` and branch. -/
private theorem run_div_cmp {regions : MemoryRegions} (s : State)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 734)) :
    let R1 := toU256 (s.getReg .x5) (s.getReg .x6) (s.getReg .x7) (s.getReg .x28)
    let D := toU256 (s.getReg .x14) (s.getReg .x15) (s.getReg .x16) (s.getReg .x17)
    ∃ st, GuardedRunsLe regions image s st 8 8 ∧
      st.mem = s.mem ∧ (∀ r : Reg, st.getReg r = s.getReg r) ∧
      ((R1 < D ∧ st.pc = BitVec.ofNat 64 (4096 + 4 * 757)) ∨
       (D ≤ R1 ∧ st.pc = BitVec.ofNat 64 (4096 + 4 * 742))) := by
  intro R1 D
  have hlt_iff := lt_u256_iff (s.getReg .x5) (s.getReg .x6) (s.getReg .x7) (s.getReg .x28)
    (s.getReg .x14) (s.getReg .x15) (s.getReg .x16) (s.getReg .x17)
  have step_bltu_t : ∀ (u : State) (k : Nat) (ra rb : Reg) (off : BitVec 13) (tgt : Nat),
      k < 2 ^ 40 → u.pc = BitVec.ofNat 64 (4096 + 4 * k) →
      (image.code[k]?).bind decodeInstruction = some (.base (.BLTU ra rb off)) →
      (u.getReg ra).toNat < (u.getReg rb).toNat →
      BitVec.ofNat 64 (4096 + 4 * k) + signExtend13 off = BitVec.ofNat 64 (4096 + 4 * tgt) →
      ∃ u', GuardedRuns regions image u u' 1 1 ∧ u'.pc = BitVec.ofNat 64 (4096 + 4 * tgt) ∧
        u'.mem = u.mem ∧ ∀ r, u'.getReg r = u.getReg r := by
    intro u k ra rb off tgt hk hpu hd hlt hto
    refine ⟨execInstrBr u (.BLTU ra rb off), by simpa only [instructionCycles, Nat.reduceAdd] using pure_step_exec (regions := regions) hk hpu hd,
      ?_, by dsimp [execInstrBr]; split_ifs <;> rfl, fun r => by dsimp [execInstrBr]; split_ifs <;> rfl⟩
    have hb : BitVec.ult (u.getReg ra) (u.getReg rb) = true := by simp [BitVec.ult, hlt]
    simp [execInstrBr, hb, MachineState.setPC, hpu, hto]
  have step_bltu_nt : ∀ (u : State) (k : Nat) (ra rb : Reg) (off : BitVec 13),
      k < 2 ^ 40 → u.pc = BitVec.ofNat 64 (4096 + 4 * k) →
      (image.code[k]?).bind decodeInstruction = some (.base (.BLTU ra rb off)) →
      ¬((u.getReg ra).toNat < (u.getReg rb).toNat) →
      ∃ u', GuardedRuns regions image u u' 1 1 ∧ u'.pc = BitVec.ofNat 64 (4096 + 4 * (k + 1)) ∧
        u'.mem = u.mem ∧ ∀ r, u'.getReg r = u.getReg r := by
    intro u k ra rb off hk hpu hd hlt
    refine ⟨execInstrBr u (.BLTU ra rb off), by simpa only [instructionCycles, Nat.reduceAdd] using pure_step_exec (regions := regions) hk hpu hd,
      ?_, by dsimp [execInstrBr]; split_ifs <;> rfl, fun r => by dsimp [execInstrBr]; split_ifs <;> rfl⟩
    have hb : ¬BitVec.ult (u.getReg ra) (u.getReg rb) := by simp [BitVec.ult, hlt]
    simp only [execInstrBr, hb, ite_false, MachineState.setPC]
    exact pc_adv_iter u k hpu
  have step_bne_t : ∀ (u : State) (k : Nat) (ra rb : Reg) (off : BitVec 13) (tgt : Nat),
      k < 2 ^ 40 → u.pc = BitVec.ofNat 64 (4096 + 4 * k) →
      (image.code[k]?).bind decodeInstruction = some (.base (.BNE ra rb off)) →
      u.getReg ra ≠ u.getReg rb →
      BitVec.ofNat 64 (4096 + 4 * k) + signExtend13 off = BitVec.ofNat 64 (4096 + 4 * tgt) →
      ∃ u', GuardedRuns regions image u u' 1 1 ∧ u'.pc = BitVec.ofNat 64 (4096 + 4 * tgt) ∧
        u'.mem = u.mem ∧ ∀ r, u'.getReg r = u.getReg r := by
    intro u k ra rb off tgt hk hpu hd hne hto
    refine ⟨execInstrBr u (.BNE ra rb off), by simpa only [instructionCycles, Nat.reduceAdd] using pure_step_exec (regions := regions) hk hpu hd,
      ?_, by dsimp [execInstrBr]; split_ifs <;> rfl, fun r => by dsimp [execInstrBr]; split_ifs <;> rfl⟩
    simp [execInstrBr, hne, MachineState.setPC, hpu, hto]
  have step_bne_nt : ∀ (u : State) (k : Nat) (ra rb : Reg) (off : BitVec 13),
      k < 2 ^ 40 → u.pc = BitVec.ofNat 64 (4096 + 4 * k) →
      (image.code[k]?).bind decodeInstruction = some (.base (.BNE ra rb off)) →
      u.getReg ra = u.getReg rb →
      ∃ u', GuardedRuns regions image u u' 1 1 ∧ u'.pc = BitVec.ofNat 64 (4096 + 4 * (k + 1)) ∧
        u'.mem = u.mem ∧ ∀ r, u'.getReg r = u.getReg r := by
    intro u k ra rb off hk hpu hd heq
    refine ⟨execInstrBr u (.BNE ra rb off), by simpa only [instructionCycles, Nat.reduceAdd] using pure_step_exec (regions := regions) hk hpu hd,
      ?_, by dsimp [execInstrBr]; split_ifs <;> rfl, fun r => by dsimp [execInstrBr]; split_ifs <;> rfl⟩
    simp only [execInstrBr, heq, bne_self_eq_false, Bool.false_eq_true, ite_false, MachineState.setPC]
    exact pc_adv_iter u k hpu
  by_cases h3lt : (s.getReg .x28).toNat < (s.getReg .x17).toNat
  · obtain ⟨u, ru, pu, mu, gu⟩ := step_bltu_t s 734 .x28 .x17 92 757 (by decide) hpc dec_734 h3lt (by decide)
    exact ⟨u, (GuardedRunsLe.of_exact ru).mono (by decide) (by decide), mu, gu, Or.inl ⟨hlt_iff.mpr (Or.inl h3lt), pu⟩⟩
  · obtain ⟨u1, r1, p1, m1, g1⟩ := step_bltu_nt s 734 .x28 .x17 92 (by decide) hpc dec_734 h3lt
    by_cases h3eq : s.getReg .x28 = s.getReg .x17
    · obtain ⟨u2, r2, p2, m2, g2⟩ := step_bne_nt u1 735 .x28 .x17 28 (by decide) p1 dec_735 (by rw [g1, g1, h3eq])
      by_cases h2lt : (s.getReg .x7).toNat < (s.getReg .x16).toNat
      · obtain ⟨u3, r3, p3, m3, g3⟩ := step_bltu_t u2 736 .x7 .x16 84 757 (by decide) p2 dec_736 (by rw [g2, g2, g1, g1]; exact h2lt) (by decide)
        exact ⟨u3, (GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).mono (by decide) (by decide),
          m3.trans (m2.trans m1), fun r => (g3 r).trans ((g2 r).trans (g1 r)),
          Or.inl ⟨hlt_iff.mpr (Or.inr ⟨h3eq, Or.inl h2lt⟩), p3⟩⟩
      · obtain ⟨u3, r3, p3, m3, g3⟩ := step_bltu_nt u2 736 .x7 .x16 84 (by decide) p2 dec_736 (by rw [g2, g2, g1, g1]; exact h2lt)
        by_cases h2eq : s.getReg .x7 = s.getReg .x16
        · obtain ⟨u4, r4, p4, m4, g4⟩ := step_bne_nt u3 737 .x7 .x16 20 (by decide) p3 dec_737 (by rw [g3, g3, g2, g2, g1, g1, h2eq])
          by_cases h1lt : (s.getReg .x6).toNat < (s.getReg .x15).toNat
          · obtain ⟨u5, r5, p5, m5, g5⟩ := step_bltu_t u4 738 .x6 .x15 76 757 (by decide) p4 dec_738 (by rw [g4, g4, g3, g3, g2, g2, g1, g1]; exact h1lt) (by decide)
            exact ⟨u5, (GuardedRunsLe.of_exact ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5)).mono (by decide) (by decide),
              m5.trans (m4.trans (m3.trans (m2.trans m1))),
              fun r => (g5 r).trans ((g4 r).trans ((g3 r).trans ((g2 r).trans (g1 r)))),
              Or.inl ⟨hlt_iff.mpr (Or.inr ⟨h3eq, Or.inr ⟨h2eq, Or.inl h1lt⟩⟩), p5⟩⟩
          · obtain ⟨u5, r5, p5, m5, g5⟩ := step_bltu_nt u4 738 .x6 .x15 76 (by decide) p4 dec_738 (by rw [g4, g4, g3, g3, g2, g2, g1, g1]; exact h1lt)
            by_cases h1eq : s.getReg .x6 = s.getReg .x15
            · obtain ⟨u6, r6, p6, m6, g6⟩ := step_bne_nt u5 739 .x6 .x15 12 (by decide) p5 dec_739 (by rw [g5, g5, g4, g4, g3, g3, g2, g2, g1, g1, h1eq])
              by_cases h0lt : (s.getReg .x5).toNat < (s.getReg .x14).toNat
              · obtain ⟨u7, r7, p7, m7, g7⟩ := step_bltu_t u6 740 .x5 .x14 68 757 (by decide) p6 dec_740
                  (by rw [g6, g6, g5, g5, g4, g4, g3, g3, g2, g2, g1, g1]; exact h0lt) (by decide)
                exact ⟨u7, (GuardedRunsLe.of_exact ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7)).mono (by decide) (by decide),
                  m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1))))),
                  fun r => (g7 r).trans ((g6 r).trans ((g5 r).trans ((g4 r).trans ((g3 r).trans ((g2 r).trans (g1 r)))))),
                  Or.inl ⟨hlt_iff.mpr (Or.inr ⟨h3eq, Or.inr ⟨h2eq, Or.inr ⟨h1eq, h0lt⟩⟩⟩), p7⟩⟩
              · obtain ⟨u7, r7, p7, m7, g7⟩ := step_bltu_nt u6 740 .x5 .x14 68 (by decide) p6 dec_740
                  (by rw [g6, g6, g5, g5, g4, g4, g3, g3, g2, g2, g1, g1]; exact h0lt)
                let u8 := execInstrBr u7 (.JAL .x0 4)
                have r8 := pure_step_exec (regions := regions) (by decide) p7 dec_741
                have p8 : u8.pc = BitVec.ofNat 64 (4096 + 4 * 742) := by
                  dsimp [u8, execInstrBr]; rw [p7]; change BitVec.ofNat 64 _ + signExtend21 4 = _; decide
                have hge : D ≤ R1 := by
                  by_contra hlt'; push Not at hlt'
                  rcases hlt_iff.mp hlt' with h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩ <;> omega
                exact ⟨u8, (GuardedRunsLe.of_exact (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8)).mono (by decide) (by decide),
                  m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1))))),
                  fun r => (g7 r).trans ((g6 r).trans ((g5 r).trans ((g4 r).trans ((g3 r).trans ((g2 r).trans (g1 r)))))),
                  Or.inr ⟨hge, p8⟩⟩
            · obtain ⟨u6, r6, p6, m6, g6⟩ := step_bne_t u5 739 .x6 .x15 12 742 (by decide) p5 dec_739
                (by rw [g5, g5, g4, g4, g3, g3, g2, g2, g1, g1]; exact h1eq) (by decide)
              have hge : D ≤ R1 := by
                by_contra hlt'; push Not at hlt'
                rcases hlt_iff.mp hlt' with h | ⟨_, h | ⟨_, h | ⟨he, _⟩⟩⟩ <;> [omega; omega; omega; exact h1eq he]
              exact ⟨u6, (GuardedRunsLe.of_exact (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6)).mono (by decide) (by decide),
                m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1)))),
                fun r => (g6 r).trans ((g5 r).trans ((g4 r).trans ((g3 r).trans ((g2 r).trans (g1 r))))),
                Or.inr ⟨hge, p6⟩⟩
        · obtain ⟨u4, r4, p4, m4, g4⟩ := step_bne_t u3 737 .x7 .x16 20 742 (by decide) p3 dec_737
            (by rw [g3, g3, g2, g2, g1, g1]; exact h2eq) (by decide)
          have hge : D ≤ R1 := by
            by_contra hlt'; push Not at hlt'
            rcases hlt_iff.mp hlt' with h | ⟨_, h | ⟨he, _⟩⟩ <;> [omega; omega; exact h2eq he]
          exact ⟨u4, (GuardedRunsLe.of_exact (((r1.thenDo r2).thenDo r3).thenDo r4)).mono (by decide) (by decide),
            m4.trans (m3.trans (m2.trans m1)),
            fun r => (g4 r).trans ((g3 r).trans ((g2 r).trans (g1 r))),
            Or.inr ⟨hge, p4⟩⟩
    · obtain ⟨u2, r2, p2, m2, g2⟩ := step_bne_t u1 735 .x28 .x17 28 742 (by decide) p1 dec_735
        (by rw [g1, g1]; exact h3eq) (by decide)
      have hge : D ≤ R1 := by
        by_contra hlt'; push Not at hlt'
        rcases hlt_iff.mp hlt' with h | ⟨he, _⟩ <;> [omega; exact h3eq he]
      exact ⟨u2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by decide) (by decide),
        m2.trans m1, fun r => (g2 r).trans (g1 r), Or.inr ⟨hge, p2⟩⟩

/-- Phase 3 of `div_loop` (`idx = 742..756`, 15 steps, 15 cycles): `R := R - D; N |= 1`. -/
private theorem run_div_sub {regions : MemoryRegions} (st : State)
    (hpc : st.pc = BitVec.ofNat 64 (4096 + 4 * 742))
    (hge : toU256 (st.getReg .x14) (st.getReg .x15) (st.getReg .x16) (st.getReg .x17) ≤
           toU256 (st.getReg .x5) (st.getReg .x6) (st.getReg .x7) (st.getReg .x28))
    (ha0_even : (st.getReg .x10).toNat % 2 = 0) :
    ∃ sf, GuardedRuns regions image st sf 15 15 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 757) ∧
      sf.mem = st.mem ∧
      toU256 (sf.getReg .x5) (sf.getReg .x6) (sf.getReg .x7) (sf.getReg .x28) =
        toU256 (st.getReg .x5) (st.getReg .x6) (st.getReg .x7) (st.getReg .x28) -
        toU256 (st.getReg .x14) (st.getReg .x15) (st.getReg .x16) (st.getReg .x17) ∧
      toU256 (sf.getReg .x10) (sf.getReg .x11) (sf.getReg .x12) (sf.getReg .x13) =
        toU256 (st.getReg .x10) (st.getReg .x11) (st.getReg .x12) (st.getReg .x13) + 1 ∧
      ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        r ≠ .x10 → sf.getReg r = st.getReg r := by
  set a0 := st.getReg .x5; set a1 := st.getReg .x6; set a2 := st.getReg .x7; set a3 := st.getReg .x28
  set b0 := st.getReg .x14; set b1 := st.getReg .x15; set b2 := st.getReg .x16; set b3 := st.getReg .x17
  let v1 := execInstrBr st (.SLTU .x29 .x5 .x14)
  let v2 := execInstrBr v1 (.SUB .x5 .x5 .x14)
  let v3 := execInstrBr v2 (.SLTU .x30 .x6 .x15)
  let v4 := execInstrBr v3 (.SUB .x6 .x6 .x15)
  let v5 := execInstrBr v4 (.SLTU .x31 .x6 .x29)
  let v6 := execInstrBr v5 (.SUB .x6 .x6 .x29)
  let v7 := execInstrBr v6 (.OR .x29 .x30 .x31)
  let v8 := execInstrBr v7 (.SLTU .x30 .x7 .x16)
  let v9 := execInstrBr v8 (.SUB .x7 .x7 .x16)
  let v10 := execInstrBr v9 (.SLTU .x31 .x7 .x29)
  let v11 := execInstrBr v10 (.SUB .x7 .x7 .x29)
  let v12 := execInstrBr v11 (.OR .x29 .x30 .x31)
  let v13 := execInstrBr v12 (.SUB .x28 .x28 .x17)
  let v14 := execInstrBr v13 (.SUB .x28 .x28 .x29)
  let v15 := execInstrBr v14 (.ORI .x10 .x10 1)
  have q1 : v1.pc = BitVec.ofNat 64 (4096 + 4 * 743) := pc_adv_iter st 742 hpc
  have q2 : v2.pc = BitVec.ofNat 64 (4096 + 4 * 744) := pc_adv_iter v1 743 q1
  have q3 : v3.pc = BitVec.ofNat 64 (4096 + 4 * 745) := pc_adv_iter v2 744 q2
  have q4 : v4.pc = BitVec.ofNat 64 (4096 + 4 * 746) := pc_adv_iter v3 745 q3
  have q5 : v5.pc = BitVec.ofNat 64 (4096 + 4 * 747) := pc_adv_iter v4 746 q4
  have q6 : v6.pc = BitVec.ofNat 64 (4096 + 4 * 748) := pc_adv_iter v5 747 q5
  have q7 : v7.pc = BitVec.ofNat 64 (4096 + 4 * 749) := pc_adv_iter v6 748 q6
  have q8 : v8.pc = BitVec.ofNat 64 (4096 + 4 * 750) := pc_adv_iter v7 749 q7
  have q9 : v9.pc = BitVec.ofNat 64 (4096 + 4 * 751) := pc_adv_iter v8 750 q8
  have q10 : v10.pc = BitVec.ofNat 64 (4096 + 4 * 752) := pc_adv_iter v9 751 q9
  have q11 : v11.pc = BitVec.ofNat 64 (4096 + 4 * 753) := pc_adv_iter v10 752 q10
  have q12 : v12.pc = BitVec.ofNat 64 (4096 + 4 * 754) := pc_adv_iter v11 753 q11
  have q13 : v13.pc = BitVec.ofNat 64 (4096 + 4 * 755) := pc_adv_iter v12 754 q12
  have q14 : v14.pc = BitVec.ofNat 64 (4096 + 4 * 756) := pc_adv_iter v13 755 q13
  have q15 : v15.pc = BitVec.ofNat 64 (4096 + 4 * 757) := pc_adv_iter v14 756 q14
  have rv := pure_step_exec (regions := regions) (by decide) hpc dec_742
    |>.thenDo (pure_step_exec (regions := regions) (by decide) q1 dec_743)
    |>.thenDo (pure_step_exec (regions := regions) (by decide) q2 dec_744)
    |>.thenDo (pure_step_exec (regions := regions) (by decide) q3 dec_745)
    |>.thenDo (pure_step_exec (regions := regions) (by decide) q4 dec_746)
    |>.thenDo (pure_step_exec (regions := regions) (by decide) q5 dec_747)
    |>.thenDo (pure_step_exec (regions := regions) (by decide) q6 dec_748)
    |>.thenDo (pure_step_exec (regions := regions) (by decide) q7 dec_749)
    |>.thenDo (pure_step_exec (regions := regions) (by decide) q8 dec_750)
    |>.thenDo (pure_step_exec (regions := regions) (by decide) q9 dec_751)
    |>.thenDo (pure_step_exec (regions := regions) (by decide) q10 dec_752)
    |>.thenDo (pure_step_exec (regions := regions) (by decide) q11 dec_753)
    |>.thenDo (pure_step_exec (regions := regions) (by decide) q12 dec_754)
    |>.thenDo (pure_step_exec (regions := regions) (by decide) q13 dec_755)
    |>.thenDo (pure_step_exec (regions := regions) (by decide) q14 dec_756)
  have e1 := step_sltu st .x29 .x5 .x14 (by decide)
  have e2 := step_sub v1 .x5 .x5 .x14 (by decide)
  have e3 := step_sltu v2 .x30 .x6 .x15 (by decide)
  have e4 := step_sub v3 .x6 .x6 .x15 (by decide)
  have e5 := step_sltu v4 .x31 .x6 .x29 (by decide)
  have e6 := step_sub v5 .x6 .x6 .x29 (by decide)
  have e7 := step_or v6 .x29 .x30 .x31 (by decide)
  have e8 := step_sltu v7 .x30 .x7 .x16 (by decide)
  have e9 := step_sub v8 .x7 .x7 .x16 (by decide)
  have e10 := step_sltu v9 .x31 .x7 .x29 (by decide)
  have e11 := step_sub v10 .x7 .x7 .x29 (by decide)
  have e12 := step_or v11 .x29 .x30 .x31 (by decide)
  have e13 := step_sub v12 .x28 .x28 .x17 (by decide)
  have e14 := step_sub v13 .x28 .x28 .x29 (by decide)
  have e15 := step_ori v14 .x10 .x10 1 (by decide)
  have hkeep : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
      r ≠ .x10 → v15.getReg r = st.getReg r := fun r h5 h6 h7 h28 h29 h30 h31 h10 => by
    rw [e15.2.2 r h10, e14.2.2 r h28, e13.2.2 r h28, e12.2.2 r h29, e11.2.2 r h7, e10.2.2 r h31,
      e9.2.2 r h7, e8.2.2 r h30, e7.2.2 r h29, e6.2.2 r h6, e5.2.2 r h31, e4.2.2 r h6,
      e3.2.2 r h30, e2.2.2 r h5, e1.2.2 r h29]
  have hmem : v15.mem = st.mem :=
    e15.1.trans (e14.1.trans (e13.1.trans (e12.1.trans (e11.1.trans (e10.1.trans (e9.1.trans (e8.1.trans
      (e7.1.trans (e6.1.trans (e5.1.trans (e4.1.trans (e3.1.trans (e2.1.trans e1.1)))))))))))))
  have hv1_29 : v1.getReg .x29 = if BitVec.ult a0 b0 then 1#64 else 0#64 := e1.2.1
  have hv2_5 : v2.getReg .x5 = a0 - b0 := by
    rw [e2.2.1, e1.2.2 .x5 (by decide), e1.2.2 .x14 (by decide)]
  have hv3_30 : v3.getReg .x30 = if BitVec.ult a1 b1 then 1#64 else 0#64 := by
    rw [e3.2.1, e2.2.2 .x6 (by decide), e1.2.2 .x6 (by decide), e2.2.2 .x15 (by decide), e1.2.2 .x15 (by decide)]
  have hv4_6 : v4.getReg .x6 = a1 - b1 := by
    rw [e4.2.1, e3.2.2 .x6 (by decide), e2.2.2 .x6 (by decide), e1.2.2 .x6 (by decide),
      e3.2.2 .x15 (by decide), e2.2.2 .x15 (by decide), e1.2.2 .x15 (by decide)]
  have hv5_31 : v5.getReg .x31 = if BitVec.ult (a1 - b1) (v1.getReg .x29) then 1#64 else 0#64 := by
    rw [e5.2.1, hv4_6, e4.2.2 .x29 (by decide), e3.2.2 .x29 (by decide), e2.2.2 .x29 (by decide)]
  have hv6_6 : v6.getReg .x6 = (a1 - b1) - v1.getReg .x29 := by
    rw [e6.2.1, e5.2.2 .x6 (by decide), hv4_6, e5.2.2 .x29 (by decide), e4.2.2 .x29 (by decide),
      e3.2.2 .x29 (by decide), e2.2.2 .x29 (by decide)]
  have hv7_29 : v7.getReg .x29 = v3.getReg .x30 ||| v5.getReg .x31 := by
    rw [e7.2.1, e6.2.2 .x30 (by decide), e5.2.2 .x30 (by decide), e4.2.2 .x30 (by decide), e6.2.2 .x31 (by decide)]
  have hv8_30 : v8.getReg .x30 = if BitVec.ult a2 b2 then 1#64 else 0#64 := by
    rw [e8.2.1, e7.2.2 .x7 (by decide), e6.2.2 .x7 (by decide), e5.2.2 .x7 (by decide), e4.2.2 .x7 (by decide),
      e3.2.2 .x7 (by decide), e2.2.2 .x7 (by decide), e1.2.2 .x7 (by decide),
      e7.2.2 .x16 (by decide), e6.2.2 .x16 (by decide), e5.2.2 .x16 (by decide), e4.2.2 .x16 (by decide),
      e3.2.2 .x16 (by decide), e2.2.2 .x16 (by decide), e1.2.2 .x16 (by decide)]
  have hv9_7 : v9.getReg .x7 = a2 - b2 := by
    rw [e9.2.1, e8.2.2 .x7 (by decide), e7.2.2 .x7 (by decide), e6.2.2 .x7 (by decide), e5.2.2 .x7 (by decide),
      e4.2.2 .x7 (by decide), e3.2.2 .x7 (by decide), e2.2.2 .x7 (by decide), e1.2.2 .x7 (by decide),
      e8.2.2 .x16 (by decide), e7.2.2 .x16 (by decide), e6.2.2 .x16 (by decide), e5.2.2 .x16 (by decide),
      e4.2.2 .x16 (by decide), e3.2.2 .x16 (by decide), e2.2.2 .x16 (by decide), e1.2.2 .x16 (by decide)]
  have hv10_31 : v10.getReg .x31 = if BitVec.ult (a2 - b2) (v7.getReg .x29) then 1#64 else 0#64 := by
    rw [e10.2.1, hv9_7, e9.2.2 .x29 (by decide), e8.2.2 .x29 (by decide)]
  have hv11_7 : v11.getReg .x7 = (a2 - b2) - v7.getReg .x29 := by
    rw [e11.2.1, e10.2.2 .x7 (by decide), hv9_7, e10.2.2 .x29 (by decide), e9.2.2 .x29 (by decide), e8.2.2 .x29 (by decide)]
  have hv12_29 : v12.getReg .x29 = v8.getReg .x30 ||| v10.getReg .x31 := by
    rw [e12.2.1, e11.2.2 .x30 (by decide), e10.2.2 .x30 (by decide), e9.2.2 .x30 (by decide), e11.2.2 .x31 (by decide)]
  have hv13_28 : v13.getReg .x28 = a3 - b3 := by
    rw [e13.2.1,
      e12.2.2 .x28 (by decide), e11.2.2 .x28 (by decide), e10.2.2 .x28 (by decide), e9.2.2 .x28 (by decide),
      e8.2.2 .x28 (by decide), e7.2.2 .x28 (by decide), e6.2.2 .x28 (by decide), e5.2.2 .x28 (by decide),
      e4.2.2 .x28 (by decide), e3.2.2 .x28 (by decide), e2.2.2 .x28 (by decide), e1.2.2 .x28 (by decide),
      e12.2.2 .x17 (by decide), e11.2.2 .x17 (by decide), e10.2.2 .x17 (by decide), e9.2.2 .x17 (by decide),
      e8.2.2 .x17 (by decide), e7.2.2 .x17 (by decide), e6.2.2 .x17 (by decide), e5.2.2 .x17 (by decide),
      e4.2.2 .x17 (by decide), e3.2.2 .x17 (by decide), e2.2.2 .x17 (by decide), e1.2.2 .x17 (by decide)]
  have hv14_28 : v14.getReg .x28 = (a3 - b3) - v12.getReg .x29 := by
    rw [e14.2.1, hv13_28, e13.2.2 .x29 (by decide)]
  have hv15_5 : v15.getReg .x5 = v2.getReg .x5 := by
    rw [e15.2.2 .x5 (by decide), e14.2.2 .x5 (by decide), e13.2.2 .x5 (by decide), e12.2.2 .x5 (by decide),
      e11.2.2 .x5 (by decide), e10.2.2 .x5 (by decide), e9.2.2 .x5 (by decide), e8.2.2 .x5 (by decide),
      e7.2.2 .x5 (by decide), e6.2.2 .x5 (by decide), e5.2.2 .x5 (by decide), e4.2.2 .x5 (by decide), e3.2.2 .x5 (by decide)]
  have hv15_6 : v15.getReg .x6 = v6.getReg .x6 := by
    rw [e15.2.2 .x6 (by decide), e14.2.2 .x6 (by decide), e13.2.2 .x6 (by decide), e12.2.2 .x6 (by decide),
      e11.2.2 .x6 (by decide), e10.2.2 .x6 (by decide), e9.2.2 .x6 (by decide), e8.2.2 .x6 (by decide), e7.2.2 .x6 (by decide)]
  have hv15_7 : v15.getReg .x7 = v11.getReg .x7 := by
    rw [e15.2.2 .x7 (by decide), e14.2.2 .x7 (by decide), e13.2.2 .x7 (by decide), e12.2.2 .x7 (by decide)]
  have hv15_28 : v15.getReg .x28 = v14.getReg .x28 := e15.2.2 .x28 (by decide)
  have hv15_10 : v15.getReg .x10 = st.getReg .x10 ||| 1#64 := by
    rw [e15.2.1, show signExtend12 (1 : BitVec 12) = 1#64 by decide,
      e14.2.2 .x10 (by decide), e13.2.2 .x10 (by decide), e12.2.2 .x10 (by decide), e11.2.2 .x10 (by decide),
      e10.2.2 .x10 (by decide), e9.2.2 .x10 (by decide), e8.2.2 .x10 (by decide), e7.2.2 .x10 (by decide),
      e6.2.2 .x10 (by decide), e5.2.2 .x10 (by decide), e4.2.2 .x10 (by decide), e3.2.2 .x10 (by decide),
      e2.2.2 .x10 (by decide), e1.2.2 .x10 (by decide)]
  have hor1 : (st.getReg .x10 ||| 1#64).toNat = (st.getReg .x10).toNat + 1 := by
    rw [BitVec.toNat_or]; change (st.getReg .x10).toNat ||| 1 = _
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero => simp [Nat.testBit_or, Nat.testBit_zero]; omega
    | succ j =>
      simp only [Nat.testBit_succ]
      have hdiv : ((st.getReg .x10).toNat ||| 1) / 2 = (st.getReg .x10).toNat / 2 := by
        have h : ((st.getReg .x10).toNat ||| 1) >>> 1 = ((st.getReg .x10).toNat >>> 1) ||| (1 >>> 1) :=
          Nat.shiftRight_or_distrib
        simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one] at h
        rw [h]; simp
      rw [hdiv]
      exact congrArg (fun x => Nat.testBit x j) (by omega)
  refine ⟨v15, by simpa only [instructionCycles, Nat.reduceAdd] using rv, q15, hmem, ?_, ?_, hkeep⟩
  · rw [hv15_5, hv15_6, hv15_7, hv15_28, hv2_5, hv6_6, hv11_7, hv14_28, hv12_29, hv10_31, hv8_30, hv7_29, hv5_31, hv3_30, hv1_29]
    exact sub256_spec a0 a1 a2 a3 b0 b1 b2 b3 hge
  · rw [hv15_10, hkeep .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hkeep .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hkeep .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    unfold toU256; rw [hor1]; ring

private theorem sext12_4095 : signExtend12 (4095 : BitVec 12) = BitVec.ofInt 64 (-1) := rfl

private theorem sext13_8008 : signExtend13 (8008 : BitVec 13) = BitVec.ofInt 64 (-184) := rfl

private theorem pc_back_758_712 :
    BitVec.ofNat 64 (4096 + 4 * 758) + signExtend13 8008 = BitVec.ofNat 64 (4096 + 4 * 712) := rfl

private theorem step_bne_gen (w : State) (rs1 rs2 : Reg) (off : BitVec 13) :
    (execInstrBr w (.BNE rs1 rs2 off)).mem = w.mem ∧
    (∀ r : Reg, (execInstrBr w (.BNE rs1 rs2 off)).getReg r = w.getReg r) ∧
    (execInstrBr w (.BNE rs1 rs2 off)).pc =
      (if w.getReg rs1 ≠ w.getReg rs2 then w.pc + signExtend13 off else w.pc + 4) := by
  dsimp only [execInstrBr]
  by_cases h : w.getReg rs1 = w.getReg rs2
  · simp only [MachineState.getReg] at h
    simp [h, MachineState.setPC, MachineState.getReg]
  · simp only [MachineState.getReg] at h
    simp [h, MachineState.setPC, MachineState.getReg]

/-- Phase 4 of `div_loop` (`idx = 757..758`, 2 steps, 2 cycles): decrement counter and loop. -/
private theorem run_div_tail {regions : MemoryRegions} (st : State)
    (hpc : st.pc = BitVec.ofNat 64 (4096 + 4 * 757))
    (hs0_pos : 0 < (st.getReg .x8).toNat ∧ (st.getReg .x8).toNat ≤ 256) :
    ∃ s', GuardedRuns regions image st s' 2 2 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (if (st.getReg .x8).toNat = 1 then 759 else 712)) ∧
      s'.mem = st.mem ∧
      s'.getReg .x8 = st.getReg .x8 + signExtend12 4095 ∧
      ∀ r : Reg, r ≠ .x8 → s'.getReg r = st.getReg r := by
  have pu1 : (execInstrBr st (.ADDI .x8 .x8 4095)).pc = BitVec.ofNat 64 (4096 + 4 * 758) :=
    pc_adv_iter st 757 hpc
  have r1 : GuardedRuns regions image st (execInstrBr st (.ADDI .x8 .x8 4095)) 1 1 :=
    pure_step_exec (regions := regions) (by decide) hpc dec_757
  have r2 : GuardedRuns regions image (execInstrBr st (.ADDI .x8 .x8 4095))
      (execInstrBr (execInstrBr st (.ADDI .x8 .x8 4095)) (.BNE .x8 .x0 8008)) 1 1 :=
    pure_step_exec (regions := regions) (by decide) pu1 dec_758
  have r12 : GuardedRuns regions image st
      (execInstrBr (execInstrBr st (.ADDI .x8 .x8 4095)) (.BNE .x8 .x0 8008)) 2 2 :=
    r1.thenDo r2
  have hbne := step_bne_gen (execInstrBr st (.ADDI .x8 .x8 4095)) .x8 .x0 8008
  have hu1_x8 : (execInstrBr st (.ADDI .x8 .x8 4095)).getReg .x8 = st.getReg .x8 + signExtend12 4095 := by
    simp [execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setPC]
  have hcnt : (st.getReg .x8 + signExtend12 4095).toNat = (st.getReg .x8).toNat - 1 := by
    rw [sext12_4095, BitVec.toNat_add]
    have hM : (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 := rfl
    rw [hM]
    have hsum : (st.getReg .x8).toNat + (2 ^ 64 - 1) = ((st.getReg .x8).toNat - 1) + 2 ^ 64 := by
      have := hs0_pos.1; omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := hs0_pos.2; omega)]
  have hu1_mem : (execInstrBr st (.ADDI .x8 .x8 4095)).mem = st.mem := by
    simp [execInstrBr, MachineState.setReg, MachineState.setPC]
  have hu1_other : ∀ r : Reg, r ≠ .x8 → (execInstrBr st (.ADDI .x8 .x8 4095)).getReg r = st.getReg r :=
    fun r hr => by simp [execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, hr.symm]
  refine ⟨_, r12, ?_, hbne.1.trans hu1_mem, (hbne.2.1 .x8).trans hu1_x8,
    fun r hr => (hbne.2.1 r).trans (hu1_other r hr)⟩
  rw [hbne.2.2]
  by_cases h1 : (st.getReg .x8).toNat = 1
  · have hz : (execInstrBr st (.ADDI .x8 .x8 4095)).getReg .x8 = 0#64 :=
      BitVec.eq_of_toNat_eq (by rw [hu1_x8, hcnt, h1]; rfl)
    rw [ite_eq_left h1, ite_eq_right (by rw [hz, show (execInstrBr st (.ADDI .x8 .x8 4095)).getReg .x0 = 0#64 from rfl]; intro h; exact h rfl)]
    exact pc_adv_iter _ 758 pu1
  · have hnz : (execInstrBr st (.ADDI .x8 .x8 4095)).getReg .x8 ≠ 0#64 := fun hz => by
      have := congrArg BitVec.toNat hz; rw [hu1_x8, hcnt] at this; change _ = 0 at this; omega
    rw [ite_eq_right h1, ite_eq_left (by rw [show (execInstrBr st (.ADDI .x8 .x8 4095)).getReg .x0 = 0#64 from rfl]; exact hnz), pu1]
    exact pc_back_758_712

/-- **One iteration of `div_loop` (`idx = 712..758`, ≤ 47 steps/cycles).** -/
theorem run_div_loop_iter {regions : MemoryRegions} (s : State)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 712))
    (hd_pos : 0 < toU256 (s.getReg .x14) (s.getReg .x15) (s.getReg .x16) (s.getReg .x17))
    (hd_lt : toU256 (s.getReg .x14) (s.getReg .x15) (s.getReg .x16) (s.getReg .x17) < HALF256)
    (hr_lt : toU256 (s.getReg .x5) (s.getReg .x6) (s.getReg .x7) (s.getReg .x28) <
      toU256 (s.getReg .x14) (s.getReg .x15) (s.getReg .x16) (s.getReg .x17))
    (hs0_pos : 0 < (s.getReg .x8).toNat ∧ (s.getReg .x8).toNat ≤ 256) :
    ∃ s', GuardedRunsLe regions image s s' 47 47 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (if (s.getReg .x8).toNat = 1 then 759 else 712)) ∧
      s'.mem = s.mem ∧
      s'.getReg .x8 = s.getReg .x8 + signExtend12 4095 ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x8 → s'.getReg r = s.getReg r) ∧
      (let N := toU256 (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13)
       let R := toU256 (s.getReg .x5) (s.getReg .x6) (s.getReg .x7) (s.getReg .x28)
       let D := toU256 (s.getReg .x14) (s.getReg .x15) (s.getReg .x16) (s.getReg .x17)
       let bit := (N * 2) / B256
       let R1 := 2 * R + bit
       let N1 := (N * 2) % B256
       toU256 (s'.getReg .x5) (s'.getReg .x6) (s'.getReg .x7) (s'.getReg .x28) =
         (if R1 ≥ D then R1 - D else R1) ∧
       toU256 (s'.getReg .x10) (s'.getReg .x11) (s'.getReg .x12) (s'.getReg .x13) =
         (if R1 ≥ D then N1 + 1 else N1)) := by
  set N := toU256 (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13)
  set R := toU256 (s.getReg .x5) (s.getReg .x6) (s.getReg .x7) (s.getReg .x28)
  set D := toU256 (s.getReg .x14) (s.getReg .x15) (s.getReg .x16) (s.getReg .x17)
  have hN_lt : N < B256 := toU256_lt _ _ _ _
  have hbit_le : (N * 2) / B256 ≤ 1 := by unfold B256 at *; omega
  have hR1_lt : R * 2 + (N * 2) / B256 < B256 := by unfold HALF256 B256 at *; omega
  obtain ⟨s1, r1, p1, m1, h1_even, h1_N, h1_R, g1⟩ := run_div_shift (regions := regions) s hpc hR1_lt
  obtain ⟨s2, r2, m2, g2, hcase⟩ := run_div_cmp (regions := regions) s1 p1
  have h2_d : ∀ r, r = .x14 ∨ r = .x15 ∨ r = .x16 ∨ r = .x17 → s2.getReg r = s.getReg r := fun r hr => by
    rw [g2 r]; rcases hr with rfl|rfl|rfl|rfl <;>
      exact g1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2_x8 : s2.getReg .x8 = s.getReg .x8 :=
    (g2 .x8).trans (g1 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have h2_R : toU256 (s2.getReg .x5) (s2.getReg .x6) (s2.getReg .x7) (s2.getReg .x28) = R * 2 + (N * 2) / B256 := by
    rw [g2 .x5, g2 .x6, g2 .x7, g2 .x28]; exact h1_R
  have h2_N : toU256 (s2.getReg .x10) (s2.getReg .x11) (s2.getReg .x12) (s2.getReg .x13) = (N * 2) % B256 := by
    rw [g2 .x10, g2 .x11, g2 .x12, g2 .x13]; exact h1_N
  have h2_D : toU256 (s2.getReg .x14) (s2.getReg .x15) (s2.getReg .x16) (s2.getReg .x17) = D := by
    rw [h2_d .x14 (by simp), h2_d .x15 (by simp), h2_d .x16 (by simp), h2_d .x17 (by simp)]
  rcases hcase with ⟨hlt, p2⟩ | ⟨hge, p2⟩
  · have h1_d : toU256 (s1.getReg .x14) (s1.getReg .x15) (s1.getReg .x16) (s1.getReg .x17) = D := by
      have f14 := g1 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have f15 := g1 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have f16 := g1 .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have f17 := g1 .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [f14, f15, f16, f17]
    have hlt' : R * 2 + (N * 2) / B256 < D := by rwa [h1_R, h1_d] at hlt
    obtain ⟨sf, rf, pf, mf, hfx8, gf⟩ := run_div_tail (regions := regions) s2 p2 (by rw [h2_x8]; exact hs0_pos)
    refine ⟨sf, (((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact rf)).mono (by decide) (by decide),
      by rwa [h2_x8] at pf, mf.trans (m2.trans m1), by rwa [h2_x8] at hfx8, ?_, ?_, ?_⟩
    · intro r h5 h6 h7 h28 h29 h30 h31 h10 h11 h12 h13 h8
      rw [gf r h8, g2 r]; exact g1 r h5 h6 h7 h28 h29 h30 h10 h11 h12 h13
    · rw [if_neg (by omega), gf .x5 (by decide), gf .x6 (by decide), gf .x7 (by decide), gf .x28 (by decide), h2_R]; omega
    · rw [if_neg (by omega), gf .x10 (by decide), gf .x11 (by decide), gf .x12 (by decide), gf .x13 (by decide), h2_N]
  · have hge' : toU256 (s2.getReg .x14) (s2.getReg .x15) (s2.getReg .x16) (s2.getReg .x17) ≤
        toU256 (s2.getReg .x5) (s2.getReg .x6) (s2.getReg .x7) (s2.getReg .x28) := by
      rw [g2 .x5, g2 .x6, g2 .x7, g2 .x28, g2 .x14, g2 .x15, g2 .x16, g2 .x17]; exact hge
    obtain ⟨s3, r3, p3, m3, h3_R, h3_N, g3⟩ := run_div_sub (regions := regions) s2 p2 hge' (by rw [g2 .x10]; exact h1_even)
    have h3_x8 : s3.getReg .x8 = s.getReg .x8 :=
      (g3 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2_x8
    obtain ⟨sf, rf, pf, mf, hfx8, gf⟩ := run_div_tail (regions := regions) s3 p3 (by rw [h3_x8]; exact hs0_pos)
    refine ⟨sf, ((((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact rf)).mono (by decide) (by decide),
      by rwa [h3_x8] at pf, mf.trans (m3.trans (m2.trans m1)), by rwa [h3_x8] at hfx8, ?_, ?_, ?_⟩
    · intro r h5 h6 h7 h28 h29 h30 h31 h10 h11 h12 h13 h8
      rw [gf r h8, g3 r h5 h6 h7 h28 h29 h30 h31 h10, g2 r]; exact g1 r h5 h6 h7 h28 h29 h30 h10 h11 h12 h13
    · rw [if_pos (by omega), gf .x5 (by decide), gf .x6 (by decide), gf .x7 (by decide), gf .x28 (by decide), h3_R, h2_R, h2_D]; omega
    · rw [if_pos (by omega), gf .x10 (by decide), gf .x11 (by decide), gf .x12 (by decide), gf .x13 (by decide), h3_N, h2_N]

end HermiteSVP.Dim4
