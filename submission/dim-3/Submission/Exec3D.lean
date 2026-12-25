import Submission.ExecCore

/-!
# 3D Greedy Outer Loop Execution Proofs & Certified Trace Bounds (`dim-3`)

Proves:
- `step_b1_spec`: alternating 1D projections (`indices 29..71`), fixed-point optimality,
  `P ≤ 6 + 2 * dTel`, `16^dTel * norm3 v2 < norm3 v3` when `1 ≤ dTel`, and `cycles ≤ 48 + 41 * P`.
- `step_b2_spec`: single diagonal check (`indices 72..107`), exact 2D-CVP minimality, `cycles ≤ 39`.
- `step_c_spec`: termination check & swap `(v2 ↔ v3)` (`indices 108..121`), `cycles ≤ 14`.
- `outer_loop_spec`: full outer 3D greedy loop (`index 28 → index 133`) with exact `List IterRec`
  trace satisfying `T ≤ 76`, `∑ G ≤ 99`, `∑ P ≤ 472`, and total loop `cycles ≤ 35163`.
-/

namespace HermiteSVP.Dim3

open Riscv RiscvZkvm.Rv64

/-! ## Step B1: Alternating 1D Projections (`indices 29..71`) -/

private theorem b1_v1_step {regions : MemoryRegions} {s : State} {a1 : Word}
    {v1 v2 v3 : Vec3} {mem : Word → Word} (first : Bool)
    (hframe : BasisFrame s (pcAt 30) a1 v1 v2 v3 (norm3 v1) (norm3 v2) (norm3 v3) mem)
    (ht0 : s.getReg .x5 = if first then 1#64 else 0#64)
    (hn1_pos : 0 < norm3 v1) (hn1_le : norm3 v1 ≤ M0_max) (hn3_le : norm3 v3 ≤ M0_max) :
    let q1 := roundTZ (dot3 v3 v1) (norm3 v1)
    if q1 = 0 then
      if first then
        ∃ s', GuardedRuns regions s s' 18 24 ∧
          BasisFrame s' (pcAt 51) a1 v1 v2 v3 (norm3 v1) (norm3 v2) (norm3 v3) mem
      else
        ∃ s', GuardedRuns regions s s' 17 23 ∧
          BasisFrame s' (pcAt 72) a1 v1 v2 v3 (norm3 v1) (norm3 v2) (norm3 v3) mem
    else
      ∃ s', GuardedRuns regions s s' 27 39 ∧
        BasisFrame s' (pcAt 51) a1 v1 v2 (subMul3 v3 q1 v1)
          (norm3 v1) (norm3 v2) (norm3 (subMul3 v3 q1 v1)) mem := by
  dsimp only
  set q1 := roundTZ (dot3 v3 v1) (norm3 v1)
  obtain ⟨s1, r_dot, hs1_pc, hs1_a0, hs1_pres, hs1_mem⟩ :=
    exec_dot3 (regions := regions) (idx := 30) (by decide) hframe.pc_eq
      rfl rfl rfl rfl rfl (by decide) (by decide)
      hframe.v3x hframe.v3y hframe.v3z hframe.v1x hframe.v1y hframe.v1z
  obtain ⟨s2, r_mv, hs2_pc, hs2_a3, hs2_pres, hs2_mem⟩ :=
    lift_reg_step (by decide) (step_mv (regions := regions) (s := s1) (idx := 35) (by decide) hs1_pc rfl
      ((hs1_pres .x8 (by decide) (by decide) (by decide)).trans hframe.n1_eq))
  obtain ⟨s3, r_jal, hs3_pc, hs3_ra, hs3_pres, hs3_mem⟩ :=
    lift_reg_step (by decide) (step_jal (regions := regions) (s := s2) (idx := 36) (by decide) hs2_pc rfl
      (show pcAt 36 + signExtend21 552 = pcAt 174 by decide))
  have hm0 : M0_max = 51538821123 := by decide
  have hdot_bd := abs_le.mp (dot3_bound_of_norm hn3_le hn1_le)
  have hs3_a0 : s3.getReg .x10 = W64 (dot3 v3 v1) :=
    (hs3_pres .x10 (by decide)).trans ((hs2_pres .x10 (by decide)).trans hs1_a0)
  have hs3_a3 : s3.getReg .x13 = W64 (norm3 v1) :=
    (hs3_pres .x13 (by decide)).trans hs2_a3
  obtain ⟨s4, r_rtz, hs4_pc, hs4_a0, hs4_pres, hs4_mem⟩ :=
    round_tz_spec (regions := regions) (s := s3) (g := dot3 v3 v1) (den := norm3 v1)
      (retIdx := 37) (by decide) hs3_pc hs3_ra hs3_a0 hs3_a3
      ⟨by omega, by omega⟩ ⟨hn1_pos, by omega⟩
  have hpre : GuardedRuns regions s s4 15 21 :=
    r_dot.thenDo r_mv |>.thenDo r_jal |>.thenDo r_rtz
  have hs4_pres_s (r : Reg) (hr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x13 ∧ r ≠ .x30 ∧ r ≠ .x31 ∧ r ≠ .x6 ∧ r ≠ .x7) :
      s4.getReg r = s.getReg r := by
    rw [hs4_pres r hr.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2]
    rw [hs3_pres r hr.1, hs2_pres r hr.2.2.1]
    exact hs1_pres r hr.2.1 hr.2.2.2.1 hr.2.2.2.2.1
  have hs4_mem_s (a : Word) : s4.getMem a = mem a := by
    rw [hs4_mem, hs3_mem, hs2_mem, hs1_mem]; exact hframe.mem_eq a
  have hq_bd := abs_lt.mp (roundTZ_bound_of_norm hn3_le hn1_pos)
  have hbne : (s4.getReg .x10 != s4.getReg .x0) = decide (q1 ≠ 0) := by
    rw [hs4_a0, getReg_x0_eq, ← W64_zero, W64_ne_iff ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
  split_ifs with hq0 hfirst
  · have r_bne := step_bne_false (regions := regions) (s := s4) (idx := 37) (by decide) hs4_pc rfl
      (by rw [hbne]; exact decide_eq_false (not_not.mpr hq0))
    set s5 := s4.setPC (pcAt 38)
    have hs5_t0 : s5.getReg .x5 = 1#64 := by
      simp only [s5, MachineState.getReg_setPC, hs4_pres_s .x5 (by decide), ht0, hfirst, ↓reduceIte]
    have r_beq := step_beq_false (regions := regions) (s := s5) (idx := 38) (by decide) rfl rfl
      (by rw [hs5_t0, getReg_x0_eq]; rfl)
    set s6 := s5.setPC (pcAt 39)
    have r_j := step_j (regions := regions) (s := s6) (idx := 39) (by decide) rfl rfl
      (show pcAt 39 + signExtend21 48 = pcAt 51 by decide)
    refine ⟨_, hpre.thenDo r_bne |>.thenDo r_beq |>.thenDo r_j, ?_⟩
    exact hframe.of_pres rfl (fun r hr => by
      simp only [s6, s5, MachineState.getReg_setPC]
      fin_cases hr <;> exact hs4_pres_s _ (by decide)) (fun a => by
      simp only [s6, s5, MachineState.getMem_setPC]; rw [hs4_mem_s, hframe.mem_eq])
  · have r_bne := step_bne_false (regions := regions) (s := s4) (idx := 37) (by decide) hs4_pc rfl
      (by rw [hbne]; exact decide_eq_false (not_not.mpr hq0))
    set s5 := s4.setPC (pcAt 38)
    have hs5_t0 : s5.getReg .x5 = 0#64 := by
      have hf : first = false := Bool.eq_false_iff.mpr hfirst
      simp only [s5, MachineState.getReg_setPC, hs4_pres_s .x5 (by decide), ht0, hf,
        Bool.false_eq_true, ↓reduceIte]
    have r_beq := step_beq_true (regions := regions) (s := s5) (idx := 38) (by decide) rfl rfl
      (by rw [hs5_t0, getReg_x0_eq]; rfl) (show pcAt 38 + signExtend13 136 = pcAt 72 by decide)
    refine ⟨_, hpre.thenDo r_bne |>.thenDo r_beq, ?_⟩
    exact hframe.of_pres rfl (fun r hr => by
      simp only [s5, MachineState.getReg_setPC]
      fin_cases hr <;> exact hs4_pres_s _ (by decide)) (fun a => by
      simp only [s5, MachineState.getMem_setPC]; rw [hs4_mem_s, hframe.mem_eq])
  · have r_bne := step_bne_true (regions := regions) (s := s4) (idx := 37) (by decide) hs4_pc rfl
      (by rw [hbne]; exact decide_eq_true hq0) (show pcAt 37 + signExtend13 12 = pcAt 40 by decide)
    set s5 := s4.setPC (pcAt 40)
    have hs5_10 : s5.getReg .x10 = W64 q1 := hs4_a0
    have hs5_reg (r : Reg) (hr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x13 ∧ r ≠ .x30 ∧ r ≠ .x31 ∧ r ≠ .x6 ∧ r ≠ .x7) :
        s5.getReg r = s.getReg r := hs4_pres_s r hr
    obtain ⟨s6, r_sm, hs6_pc, hv3x, hv3y, hv3z, hs6_pres, hs6_mem⟩ :=
      exec_sub_mul3 (regions := regions) (s := s5) (idx := 40) (by decide) rfl
        rfl rfl rfl rfl rfl rfl (by decide) (by decide) hs5_10
        ((hs5_reg .x24 (by decide)).trans hframe.v3x)
        ((hs5_reg .x25 (by decide)).trans hframe.v3y)
        ((hs5_reg .x26 (by decide)).trans hframe.v3z)
        ((hs5_reg .x18 (by decide)).trans hframe.v1x)
        ((hs5_reg .x19 (by decide)).trans hframe.v1y)
        ((hs5_reg .x20 (by decide)).trans hframe.v1z)
    obtain ⟨s7, r_n3, hs7_pc, hn3', hs7_pres, hs7_mem⟩ :=
      exec_dot3 (regions := regions) (s := s6) (idx := 46) (by decide) hs6_pc
        rfl rfl rfl rfl rfl (by decide) (by decide)
        hv3x hv3y hv3z hv3x hv3y hv3z
    have hs7_pres_s (r : Reg) (hr : r ≠ .x24 ∧ r ≠ .x25 ∧ r ≠ .x26 ∧ r ≠ .x27 ∧
        r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x13 ∧ r ≠ .x30 ∧ r ≠ .x31 ∧ r ≠ .x6 ∧ r ≠ .x7) :
        s7.getReg r = s.getReg r := by
      rw [hs7_pres r hr.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.1]
      rw [hs6_pres r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.2.2.2.2.1]
      exact hs5_reg r ⟨hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1,
        hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2⟩
    refine ⟨s7, hpre.thenDo r_bne |>.thenDo r_sm |>.thenDo r_n3,
      ⟨hs7_pc,
       (hs7_pres_s .x11 (by decide)).trans hframe.a1_eq,
       (hs7_pres_s .x18 (by decide)).trans hframe.v1x,
       (hs7_pres_s .x19 (by decide)).trans hframe.v1y,
       (hs7_pres_s .x20 (by decide)).trans hframe.v1z,
       (hs7_pres_s .x21 (by decide)).trans hframe.v2x,
       (hs7_pres_s .x22 (by decide)).trans hframe.v2y,
       (hs7_pres_s .x23 (by decide)).trans hframe.v2z,
       (hs7_pres .x24 (by decide) (by decide) (by decide)).trans hv3x,
       (hs7_pres .x25 (by decide) (by decide) (by decide)).trans hv3y,
       (hs7_pres .x26 (by decide) (by decide) (by decide)).trans hv3z,
       (hs7_pres_s .x8 (by decide)).trans hframe.n1_eq,
       (hs7_pres_s .x9 (by decide)).trans hframe.n2_eq,
       hn3',
       fun a => by rw [hs7_mem, hs6_mem]; exact hs4_mem_s a⟩⟩

private theorem b1_v2_step {regions : MemoryRegions} {s : State} {a1 : Word}
    {v1 v2 v3 : Vec3} {mem : Word → Word}
    (hframe : BasisFrame s (pcAt 51) a1 v1 v2 v3 (norm3 v1) (norm3 v2) (norm3 v3) mem)
    (hn2_pos : 0 < norm3 v2) (hn2_le : norm3 v2 ≤ M0_max) (hn3_le : norm3 v3 ≤ M0_max) :
    let q2 := roundTZ (dot3 v3 v2) (norm3 v2)
    if q2 = 0 then
      ∃ s', GuardedRuns regions s s' 17 23 ∧
        BasisFrame s' (pcAt 72) a1 v1 v2 v3 (norm3 v1) (norm3 v2) (norm3 v3) mem
    else
      ∃ s', GuardedRuns regions s s' 29 41 ∧
        BasisFrame s' (pcAt 30) a1 v1 v2 (subMul3 v3 q2 v2)
          (norm3 v1) (norm3 v2) (norm3 (subMul3 v3 q2 v2)) mem ∧
        s'.getReg .x5 = 0#64 := by
  dsimp only
  set q2 := roundTZ (dot3 v3 v2) (norm3 v2)
  obtain ⟨s0, r_li, hs0_pc, hs0_t0, hs0_pres, hs0_mem⟩ :=
    lift_reg_step (by decide) (step_mv (regions := regions) (s := s) (idx := 51) (by decide)
      hframe.pc_eq rfl (getReg_x0_eq s))
  obtain ⟨s1, r_dot, hs1_pc, hs1_a0, hs1_pres, hs1_mem⟩ :=
    exec_dot3 (regions := regions) (s := s0) (idx := 52) (by decide) hs0_pc
      rfl rfl rfl rfl rfl (by decide) (by decide)
      ((hs0_pres .x24 (by decide)).trans hframe.v3x)
      ((hs0_pres .x25 (by decide)).trans hframe.v3y)
      ((hs0_pres .x26 (by decide)).trans hframe.v3z)
      ((hs0_pres .x21 (by decide)).trans hframe.v2x)
      ((hs0_pres .x22 (by decide)).trans hframe.v2y)
      ((hs0_pres .x23 (by decide)).trans hframe.v2z)
  obtain ⟨s2, r_mv, hs2_pc, hs2_a3, hs2_pres, hs2_mem⟩ :=
    lift_reg_step (by decide) (step_mv (regions := regions) (s := s1) (idx := 57) (by decide) hs1_pc rfl
      ((hs1_pres .x9 (by decide) (by decide) (by decide)).trans
        ((hs0_pres .x9 (by decide)).trans hframe.n2_eq)))
  obtain ⟨s3, r_jal, hs3_pc, hs3_ra, hs3_pres, hs3_mem⟩ :=
    lift_reg_step (by decide) (step_jal (regions := regions) (s := s2) (idx := 58) (by decide) hs2_pc rfl
      (show pcAt 58 + signExtend21 464 = pcAt 174 by decide))
  have hm0 : M0_max = 51538821123 := by decide
  have hdot_bd := abs_le.mp (dot3_bound_of_norm hn3_le hn2_le)
  have hs3_a0 : s3.getReg .x10 = W64 (dot3 v3 v2) :=
    (hs3_pres .x10 (by decide)).trans ((hs2_pres .x10 (by decide)).trans hs1_a0)
  have hs3_a3 : s3.getReg .x13 = W64 (norm3 v2) :=
    (hs3_pres .x13 (by decide)).trans hs2_a3
  obtain ⟨s4, r_rtz, hs4_pc, hs4_a0, hs4_pres, hs4_mem⟩ :=
    round_tz_spec (regions := regions) (s := s3) (g := dot3 v3 v2) (den := norm3 v2)
      (retIdx := 59) (by decide) hs3_pc hs3_ra hs3_a0 hs3_a3
      ⟨by omega, by omega⟩ ⟨hn2_pos, by omega⟩
  have hpre : GuardedRuns regions s s4 16 22 :=
    r_li.thenDo r_dot |>.thenDo r_mv |>.thenDo r_jal |>.thenDo r_rtz
  have hs4_pres_s (r : Reg) (hr : r ≠ .x5 ∧ r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x13 ∧ r ≠ .x30 ∧ r ≠ .x31 ∧ r ≠ .x6 ∧ r ≠ .x7) :
      s4.getReg r = s.getReg r := by
    rw [hs4_pres r hr.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2]
    rw [hs3_pres r hr.2.1, hs2_pres r hr.2.2.2.1]
    rw [hs1_pres r hr.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1]
    exact hs0_pres r hr.1
  have hs4_t0 : s4.getReg .x5 = 0#64 := by
    rw [hs4_pres .x5 (by decide) (by decide) (by decide),
      hs3_pres .x5 (by decide), hs2_pres .x5 (by decide),
      hs1_pres .x5 (by decide) (by decide) (by decide), hs0_t0]
  have hs4_mem_s (a : Word) : s4.getMem a = mem a := by
    rw [hs4_mem, hs3_mem, hs2_mem, hs1_mem, hs0_mem]; exact hframe.mem_eq a
  have hq_bd := abs_lt.mp (roundTZ_bound_of_norm hn3_le hn2_pos)
  have hbeq : (s4.getReg .x10 == s4.getReg .x0) = decide (q2 = 0) := by
    rw [hs4_a0, getReg_x0_eq, ← W64_zero, W64_eq_iff ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
  split_ifs with hq0
  · have r_beq := step_beq_true (regions := regions) (s := s4) (idx := 59) (by decide) hs4_pc rfl
      (by rw [hbeq]; exact decide_eq_true hq0) (show pcAt 59 + signExtend13 52 = pcAt 72 by decide)
    refine ⟨_, hpre.thenDo r_beq, ?_⟩
    exact hframe.of_pres rfl (fun r hr => by
      simp only [MachineState.getReg_setPC]
      fin_cases hr <;> exact hs4_pres_s _ (by decide)) (fun a => by
      simp only [MachineState.getMem_setPC]; rw [hs4_mem_s, hframe.mem_eq])
  · have r_beq := step_beq_false (regions := regions) (s := s4) (idx := 59) (by decide) hs4_pc rfl
      (by rw [hbeq]; exact decide_eq_false hq0)
    set s5 := s4.setPC (pcAt 60)
    have hs5_10 : s5.getReg .x10 = W64 q2 := hs4_a0
    have hs5_reg (r : Reg) (hr : r ≠ .x5 ∧ r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x13 ∧ r ≠ .x30 ∧ r ≠ .x31 ∧ r ≠ .x6 ∧ r ≠ .x7) :
        s5.getReg r = s.getReg r := hs4_pres_s r hr
    obtain ⟨s6, r_sm, hs6_pc, hv3x, hv3y, hv3z, hs6_pres, hs6_mem⟩ :=
      exec_sub_mul3 (regions := regions) (s := s5) (idx := 60) (by decide) rfl
        rfl rfl rfl rfl rfl rfl (by decide) (by decide) hs5_10
        ((hs5_reg .x24 (by decide)).trans hframe.v3x)
        ((hs5_reg .x25 (by decide)).trans hframe.v3y)
        ((hs5_reg .x26 (by decide)).trans hframe.v3z)
        ((hs5_reg .x21 (by decide)).trans hframe.v2x)
        ((hs5_reg .x22 (by decide)).trans hframe.v2y)
        ((hs5_reg .x23 (by decide)).trans hframe.v2z)
    obtain ⟨s7, r_n3, hs7_pc, hn3', hs7_pres, hs7_mem⟩ :=
      exec_dot3 (regions := regions) (s := s6) (idx := 66) (by decide) hs6_pc
        rfl rfl rfl rfl rfl (by decide) (by decide)
        hv3x hv3y hv3z hv3x hv3y hv3z
    have r_j := step_j (regions := regions) (s := s7) (idx := 71) (by decide) hs7_pc rfl
      (show pcAt 71 + signExtend21 (-164) = pcAt 30 by decide)
    have hs7_pres_s (r : Reg) (hr : r ≠ .x24 ∧ r ≠ .x25 ∧ r ≠ .x26 ∧ r ≠ .x27 ∧
        r ≠ .x5 ∧ r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x13 ∧ r ≠ .x30 ∧ r ≠ .x31 ∧ r ≠ .x6 ∧ r ≠ .x7) :
        s7.getReg r = s.getReg r := by
      rw [hs7_pres r hr.2.2.2.1 hr.2.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2.2.1]
      rw [hs6_pres r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.2.2.2.2.2.1]
      exact hs5_reg r ⟨hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1,
        hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.2⟩
    refine ⟨_, hpre.thenDo r_beq |>.thenDo r_sm |>.thenDo r_n3 |>.thenDo r_j,
      ⟨rfl,
       by simp only [MachineState.getReg_setPC]; exact (hs7_pres_s .x11 (by decide)).trans hframe.a1_eq,
       by simp only [MachineState.getReg_setPC]; exact (hs7_pres_s .x18 (by decide)).trans hframe.v1x,
       by simp only [MachineState.getReg_setPC]; exact (hs7_pres_s .x19 (by decide)).trans hframe.v1y,
       by simp only [MachineState.getReg_setPC]; exact (hs7_pres_s .x20 (by decide)).trans hframe.v1z,
       by simp only [MachineState.getReg_setPC]; exact (hs7_pres_s .x21 (by decide)).trans hframe.v2x,
       by simp only [MachineState.getReg_setPC]; exact (hs7_pres_s .x22 (by decide)).trans hframe.v2y,
       by simp only [MachineState.getReg_setPC]; exact (hs7_pres_s .x23 (by decide)).trans hframe.v2z,
       by simp only [MachineState.getReg_setPC]; exact (hs7_pres .x24 (by decide) (by decide) (by decide)).trans hv3x,
       by simp only [MachineState.getReg_setPC]; exact (hs7_pres .x25 (by decide) (by decide) (by decide)).trans hv3y,
       by simp only [MachineState.getReg_setPC]; exact (hs7_pres .x26 (by decide) (by decide) (by decide)).trans hv3z,
       by simp only [MachineState.getReg_setPC]; exact (hs7_pres_s .x8 (by decide)).trans hframe.n1_eq,
       by simp only [MachineState.getReg_setPC]; exact (hs7_pres_s .x9 (by decide)).trans hframe.n2_eq,
       by simp only [MachineState.getReg_setPC]; exact hn3',
       fun a => by simp only [MachineState.getMem_setPC]; rw [hs7_mem, hs6_mem]; exact hs4_mem_s a⟩,
      by simp only [MachineState.getReg_setPC]
         rw [hs7_pres .x5 (by decide) (by decide) (by decide),
             hs6_pres .x5 (by decide) (by decide) (by decide) (by decide)]
         exact hs4_t0⟩

/-- Tail of Step B1 starting at `proj_v1` (`t0 = 0`) right after an active `v2` step with `|q2| ≤ 4^d`. -/
private theorem b1_tail_loop {regions : MemoryRegions} {a1 : Word} {v1 v2 : Vec3} {mem : Word → Word}
    (hn1_pos : 0 < norm3 v1) (h12le : norm3 v1 ≤ norm3 v2)
    (hn2_le : norm3 v2 ≤ M0_max) (hg12 : 2 * |dot3 v1 v2| ≤ norm3 v1)
    (d : Nat) :
    ∀ (s : State) (v3_prev : Vec3) (q2 : Int),
      let v3 := subMul3 v3_prev q2 v2
      BasisFrame s (pcAt 30) a1 v1 v2 v3 (norm3 v1) (norm3 v2) (norm3 v3) mem →
      s.getReg .x5 = 0#64 →
      norm3 v3 ≤ M0_max →
      2 * |dot3 v3_prev v1| ≤ norm3 v1 →
      q2 = roundTZ (dot3 v3_prev v2) (norm3 v2) →
      q2 ≠ 0 →
      |q2| ≤ (4 : Int) ^ d →
      ∃ s' w c1 c2 P steps cycles,
        GuardedRuns regions s s' steps cycles ∧
        BasisFrame s' (pcAt 72) a1 v1 v2 w (norm3 v1) (norm3 v2) (norm3 w) mem ∧
        w = vadd v3 (vadd (vsmul c1 v1) (vsmul c2 v2)) ∧
        norm3 w ≤ norm3 v3 ∧
        2 * |dot3 w v1| ≤ norm3 v1 ∧
        2 * |dot3 w v2| ≤ norm3 v2 ∧
        P ≤ 2 + 2 * d ∧
        steps ≤ cycles ∧
        cycles ≤ 23 + 41 * P := by
  have hn1_le : norm3 v1 ≤ M0_max := h12le.trans hn2_le
  have hn2_pos : 0 < norm3 v2 := lt_of_lt_of_le hn1_pos h12le
  induction d with
  | zero =>
    intro s v3_prev q2 v3 hframe ht0 hn3_le h13_prev hq2_def hq2_ne hq2_le1
    have hq2_unit : |q2| = 1 := by
      have : 0 < |q2| := abs_pos.mpr hq2_ne
      norm_num at hq2_le1; omega
    have hdot_v3_v2 : 2 * |dot3 v3 v2| ≤ norm3 v2 := by
      have : dot3 v3 v2 = dot3 v3_prev v2 - q2 * norm3 v2 := by
        dsimp only [v3]; rw [dot3_subMul3_left]; rfl
      rw [this, hq2_def]; exact roundTZ_rem_bound hn2_pos
    have hstep1 := b1_v1_step (regions := regions) false hframe ht0 hn1_pos hn1_le hn3_le
    set q1 := roundTZ (dot3 v3 v1) (norm3 v1)
    by_cases hq1_0 : q1 = 0
    · simp only [hq1_0, ↓reduceIte, Bool.false_eq_true] at hstep1
      obtain ⟨s', hr1, hf'⟩ := hstep1
      refine ⟨s', v3, 0, 0, 0, 17, 23, hr1, hf', by simp, le_rfl,
        (roundTZ_eq_zero_iff hn1_pos).mp hq1_0, hdot_v3_v2, by omega, by omega, by omega⟩
    · simp only [hq1_0, ↓reduceIte] at hstep1
      obtain ⟨s1, hr1, hf1⟩ := hstep1
      set v3_a := subMul3 v3 q1 v1
      have hv3_a_lt : norm3 v3_a < norm3 v3 := norm3_subMul3_lt hn1_pos hq1_0
      have hv3_a_le : norm3 v3_a ≤ M0_max := by omega
      have hdot_a_v1 : 2 * |dot3 v3_a v1| ≤ norm3 v1 := by
        have : dot3 v3_a v1 = dot3 v3 v1 - q1 * norm3 v1 := by
          dsimp only [v3_a]; rw [dot3_subMul3_left]; rfl
        rw [this]; exact roundTZ_rem_bound hn1_pos
      have hstep2 := b1_v2_step (regions := regions) hf1 hn2_pos hn2_le hv3_a_le
      set q2' := roundTZ (dot3 v3_a v2) (norm3 v2)
      by_cases hq2'_0 : q2' = 0
      · simp only [hq2'_0, ↓reduceIte] at hstep2
        obtain ⟨s', hr2, hf'⟩ := hstep2
        refine ⟨s', v3_a, -q1, 0, 1, 27 + 17, 39 + 23, hr1.thenDo hr2, hf',
          by simp only [v3_a, subMul3, vadd, vsmul]; refine Prod.ext (by ring) (Prod.ext (by ring) (by ring)),
          hv3_a_lt.le, hdot_a_v1, (roundTZ_eq_zero_iff hn2_pos).mp hq2'_0,
          by omega, by omega, by omega⟩
      · simp only [hq2'_0, ↓reduceIte] at hstep2
        obtain ⟨s2, hr2, hf2, ht0_2⟩ := hstep2
        set v3_b := subMul3 v3_a q2' v2
        have hv3_b_lt : norm3 v3_b < norm3 v3_a := norm3_subMul3_lt hn2_pos hq2'_0
        have hv3_b_le : norm3 v3_b ≤ M0_max := by omega
        have hdot_b_v2 : 2 * |dot3 v3_b v2| ≤ norm3 v2 := by
          have : dot3 v3_b v2 = dot3 v3_a v2 - q2' * norm3 v2 := by
            dsimp only [v3_b]; rw [dot3_subMul3_left]; rfl
          rw [this]; exact roundTZ_rem_bound hn2_pos
        -- By `proj1d_unit_tail`, the next `v1` quotient MUST be 0!
        have hq1_eq : q1 = roundTZ (dot3 v3_prev v1 - q2 * dot3 v1 v2) (norm3 v1) := by
          dsimp only [q1, v3]; rw [dot3_subMul3_left, dot3_comm v2 v1]
        have hq2'_eq : q2' = roundTZ ((dot3 v3_prev v2 - q2 * norm3 v2) - q1 * dot3 v1 v2) (norm3 v2) := by
          dsimp only [q2', v3_a, v3]; rw [dot3_subMul3_left, dot3_subMul3_left]; rfl
        have hq1'_zero : roundTZ (dot3 v3_b v1) (norm3 v1) = 0 := by
          have hd : dot3 v3_b v1 = ((dot3 v3_prev v1 - q2 * dot3 v1 v2) - q1 * norm3 v1) - q2' * dot3 v1 v2 := by
            dsimp only [v3_b, v3_a, v3]
            rw [dot3_subMul3_left, dot3_subMul3_left, dot3_subMul3_left, dot3_comm v2 v1]; rfl
          rw [hd]
          exact proj1d_unit_tail hn1_pos h12le hg12 h13_prev hq2_def hq2_unit hq1_eq hq1_0 hq2'_eq hq2'_0
        have hstep3 := b1_v1_step (regions := regions) false hf2 ht0_2 hn1_pos hn1_le hv3_b_le
        simp only [hq1'_zero, ↓reduceIte, Bool.false_eq_true] at hstep3
        obtain ⟨s', hr3, hf'⟩ := hstep3
        refine ⟨s', v3_b, -q1, -q2', 2, 27 + 29 + 17, 39 + 41 + 23,
          hr1.thenDo hr2 |>.thenDo hr3, hf',
          by simp only [v3_b, v3_a, subMul3, vadd, vsmul]; refine Prod.ext (by ring) (Prod.ext (by ring) (by ring)),
          by omega, (roundTZ_eq_zero_iff hn1_pos).mp hq1'_zero, hdot_b_v2,
          by omega, by omega, by omega⟩
  | succ d ih =>
    intro s v3_prev q2 v3 hframe ht0 hn3_le h13_prev hq2_def hq2_ne hq2_le
    have hdot_v3_v2 : 2 * |dot3 v3 v2| ≤ norm3 v2 := by
      have : dot3 v3 v2 = dot3 v3_prev v2 - q2 * norm3 v2 := by
        dsimp only [v3]; rw [dot3_subMul3_left]; rfl
      rw [this, hq2_def]; exact roundTZ_rem_bound hn2_pos
    have hstep1 := b1_v1_step (regions := regions) false hframe ht0 hn1_pos hn1_le hn3_le
    set q1 := roundTZ (dot3 v3 v1) (norm3 v1)
    by_cases hq1_0 : q1 = 0
    · simp only [hq1_0, ↓reduceIte, Bool.false_eq_true] at hstep1
      obtain ⟨s', hr1, hf'⟩ := hstep1
      refine ⟨s', v3, 0, 0, 0, 17, 23, hr1, hf', by simp, le_rfl,
        (roundTZ_eq_zero_iff hn1_pos).mp hq1_0, hdot_v3_v2, by omega, by omega, by omega⟩
    · simp only [hq1_0, ↓reduceIte] at hstep1
      obtain ⟨s1, hr1, hf1⟩ := hstep1
      set v3_a := subMul3 v3 q1 v1
      have hv3_a_lt : norm3 v3_a < norm3 v3 := norm3_subMul3_lt hn1_pos hq1_0
      have hv3_a_le : norm3 v3_a ≤ M0_max := by omega
      have hdot_a_v1 : 2 * |dot3 v3_a v1| ≤ norm3 v1 := by
        have : dot3 v3_a v1 = dot3 v3 v1 - q1 * norm3 v1 := by
          dsimp only [v3_a]; rw [dot3_subMul3_left]; rfl
        rw [this]; exact roundTZ_rem_bound hn1_pos
      have hstep2 := b1_v2_step (regions := regions) hf1 hn2_pos hn2_le hv3_a_le
      set q2' := roundTZ (dot3 v3_a v2) (norm3 v2)
      by_cases hq2'_0 : q2' = 0
      · simp only [hq2'_0, ↓reduceIte] at hstep2
        obtain ⟨s', hr2, hf'⟩ := hstep2
        refine ⟨s', v3_a, -q1, 0, 1, 27 + 17, 39 + 23, hr1.thenDo hr2, hf',
          by simp only [v3_a, subMul3, vadd, vsmul]; refine Prod.ext (by ring) (Prod.ext (by ring) (by ring)),
          hv3_a_lt.le, hdot_a_v1, (roundTZ_eq_zero_iff hn2_pos).mp hq2'_0,
          by omega, by omega, by omega⟩
      · simp only [hq2'_0, ↓reduceIte] at hstep2
        obtain ⟨s2, hr2, hf2, ht0_2⟩ := hstep2
        set v3_b := subMul3 v3_a q2' v2
        have hv3_b_lt : norm3 v3_b < norm3 v3_a := norm3_subMul3_lt hn2_pos hq2'_0
        have hv3_b_le : norm3 v3_b ≤ M0_max := by omega
        have hq2'_shrink : |q2'| ≤ (4 : Int) ^ d := by
          have hq1_eq : q1 = roundTZ (dot3 v3_prev v1 - q2 * dot3 v1 v2) (norm3 v1) := by
            dsimp only [q1, v3]; rw [dot3_subMul3_left, dot3_comm v2 v1]
          have hpair : |q2'| ≤ (|q2| + 3) / 4 := by
            have hd : dot3 v3_a v2 = dot3 v3 v2 - q1 * dot3 v1 v2 := by
              dsimp only [v3_a]; rw [dot3_subMul3_left]
            dsimp only [q2']; rw [hd]
            exact proj1d_pair_step hn1_pos h12le hg12 h13_prev hq1_eq hdot_v3_v2
          have h4pow : (4 : Int) ^ (d + 1) = 4 * (4 : Int) ^ d := by rw [pow_succ]; ring
          omega
        obtain ⟨s', w, c1', c2', P', st', cyc', hr_t, hf', hw_eq, hnw_le, h13', h23', hP', hst', hcyc'⟩ :=
          ih s2 v3_a q2' hf2 ht0_2 hv3_b_le hdot_a_v1 rfl hq2'_0 hq2'_shrink
        refine ⟨s', w, c1' - q1, c2' - q2', P' + 2, (27 + 29) + st', (39 + 41) + cyc',
          hr1.thenDo hr2 |>.thenDo hr_t, hf', ?_, hnw_le.trans (hv3_b_lt.le.trans hv3_a_lt.le), h13', h23',
          by omega, by omega, by omega⟩
        rw [hw_eq]; simp only [v3_a, subMul3, vadd, vsmul]; ext <;> ring

private theorem pow4_bracket : ∀ (m : Nat), 1 ≤ m →
    ∃ d : Nat, (m : Int) ≤ (4 : Int) ^ (d + 1) ∧ (1 ≤ d → (4 : Int) ^ d + 1 ≤ (m : Int)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases h4 : m ≤ 4
    · exact ⟨0, by norm_num; omega, by omega⟩
    · have hm' : 1 ≤ (m + 3) / 4 ∧ (m + 3) / 4 < m := by omega
      obtain ⟨d', hle', hgt'⟩ := ih ((m + 3) / 4) hm'.2 hm'.1
      refine ⟨d' + 1, ?_, ?_⟩
      · have h4p : (4 : Int) ^ (d' + 2) = 4 * (4 : Int) ^ (d' + 1) := by rw [pow_succ]; ring
        have h1 : (((m + 3) / 4 : Nat) : Int) ≤ (4 : Int) ^ (d' + 1) := hle'
        omega
      · intro _
        by_cases hd0 : d' = 0
        · subst hd0; norm_num; omega
        · have h1 := hgt' (by omega)
          have h4p : (4 : Int) ^ (d' + 1) = 4 * (4 : Int) ^ d' := by rw [pow_succ]; ring
          omega

/-- Full specification of Step B1 (`indices 29..71`). -/
theorem step_b1_spec {regions : MemoryRegions} {s : State} {a1 : Word}
    {v1 v2 v3 : Vec3} {mem : Word → Word}
    (hframe : BasisFrame s (pcAt 29) a1 v1 v2 v3 (norm3 v1) (norm3 v2) (norm3 v3) mem)
    (hn1_pos : 0 < norm3 v1) (h12le : norm3 v1 ≤ norm3 v2)
    (hn2_le : norm3 v2 ≤ M0_max) (hn3_le : norm3 v3 ≤ M0_max)
    (hg12 : 2 * |dot3 v1 v2| ≤ norm3 v1) :
    ∃ s' w c1 c2 P dTel steps cycles,
      GuardedRuns regions s s' steps cycles ∧
      BasisFrame s' (pcAt 72) a1 v1 v2 w (norm3 v1) (norm3 v2) (norm3 w) mem ∧
      w = vadd v3 (vadd (vsmul c1 v1) (vsmul c2 v2)) ∧
      norm3 w ≤ norm3 v3 ∧
      2 * |dot3 w v1| ≤ norm3 v1 ∧
      2 * |dot3 w v2| ≤ norm3 v2 ∧
      P ≤ 6 + 2 * dTel ∧
      (1 ≤ dTel → (16 : Int) ^ dTel * norm3 v2 < norm3 v3) ∧
      steps ≤ cycles ∧
      cycles ≤ 48 + 41 * P := by
  have hn1_le : norm3 v1 ≤ M0_max := h12le.trans hn2_le
  have hn2_pos : 0 < norm3 v2 := lt_of_lt_of_le hn1_pos h12le
  obtain ⟨s0, r_li, hs0_pc, hs0_t0, hs0_pres, hs0_mem⟩ :=
    lift_reg_step (by decide) (step_addi (regions := regions) (s := s) (idx := 29) (by decide)
      hframe.pc_eq rfl (getReg_x0_eq s))
  have hs0_t0' : s0.getReg .x5 = if true then 1#64 else 0#64 := by
    rw [hs0_t0]; decide
  have hf0 : BasisFrame s0 (pcAt 30) a1 v1 v2 v3 (norm3 v1) (norm3 v2) (norm3 v3) mem :=
    hframe.of_pres hs0_pc (fun r hr => by fin_cases hr <;> exact hs0_pres _ (by decide)) hs0_mem
  have hstep1 := b1_v1_step (regions := regions) true hf0 hs0_t0' hn1_pos hn1_le hn3_le
  set q1 := roundTZ (dot3 v3 v1) (norm3 v1)
  have hv1_done : ∃ s1 v3_a a1_c P1 st1 cyc1,
      GuardedRuns regions s0 s1 st1 cyc1 ∧
      BasisFrame s1 (pcAt 51) a1 v1 v2 v3_a (norm3 v1) (norm3 v2) (norm3 v3_a) mem ∧
      v3_a = vadd v3 (vsmul a1_c v1) ∧
      norm3 v3_a ≤ norm3 v3 ∧
      2 * |dot3 v3_a v1| ≤ norm3 v1 ∧
      P1 ≤ 1 ∧ st1 ≤ cyc1 ∧ cyc1 ≤ 24 + 41 * P1 := by
    by_cases hq1_0 : q1 = 0
    · simp only [hq1_0, ↓reduceIte] at hstep1
      obtain ⟨s1, hr1, hf1⟩ := hstep1
      exact ⟨s1, v3, 0, 0, 18, 24, hr1, hf1, by simp, le_rfl,
        (roundTZ_eq_zero_iff hn1_pos).mp hq1_0, by omega, by omega, by omega⟩
    · simp only [hq1_0, ↓reduceIte] at hstep1
      obtain ⟨s1, hr1, hf1⟩ := hstep1
      set v3_a := subMul3 v3 q1 v1
      have hdot_a : 2 * |dot3 v3_a v1| ≤ norm3 v1 := by
        have : dot3 v3_a v1 = dot3 v3 v1 - q1 * norm3 v1 := by
          dsimp only [v3_a]; rw [dot3_subMul3_left]; rfl
        rw [this]; exact roundTZ_rem_bound hn1_pos
      exact ⟨s1, v3_a, -q1, 1, 27, 39, hr1, hf1,
        by simp only [v3_a, subMul3, vadd, vsmul]; refine Prod.ext (by ring) (Prod.ext (by ring) (by ring)),
        (norm3_subMul3_lt hn1_pos hq1_0).le, hdot_a, le_rfl, by omega, by omega⟩
  obtain ⟨s1, v3_a, a1_c, P1, st1, cyc1, hr_v1, hf1, hv3a_eq, hnv3a_le, hdot_a_v1, hP1_le, hst1_le, hcyc1_le⟩ := hv1_done
  have hnv3a_M0 : norm3 v3_a ≤ M0_max := hnv3a_le.trans hn3_le
  have hstep2 := b1_v2_step (regions := regions) hf1 hn2_pos hn2_le hnv3a_M0
  set q2 := roundTZ (dot3 v3_a v2) (norm3 v2)
  by_cases hq2_0 : q2 = 0
  · simp only [hq2_0, ↓reduceIte] at hstep2
    obtain ⟨s', hr2, hf'⟩ := hstep2
    refine ⟨s', v3_a, a1_c, 0, P1, 0, 1 + st1 + 17, 1 + cyc1 + 23,
      r_li.thenDo hr_v1 |>.thenDo hr2, hf',
      by rw [hv3a_eq]; simp, hnv3a_le, hdot_a_v1, (roundTZ_eq_zero_iff hn2_pos).mp hq2_0,
      by omega, by omega, by omega, by omega⟩
  · simp only [hq2_0, ↓reduceIte] at hstep2
    obtain ⟨s2, hr2, hf2, ht0_2⟩ := hstep2
    set v3_b := subMul3 v3_a q2 v2
    have hnv3b_lt : norm3 v3_b < norm3 v3_a := norm3_subMul3_lt hn2_pos hq2_0
    have hnv3b_M0 : norm3 v3_b ≤ M0_max := by omega
    have hm_pos : 1 ≤ q2.natAbs := by omega
    obtain ⟨dTel, hq2_hi, hq2_lo⟩ := pow4_bracket q2.natAbs hm_pos
    have hq2_abs : |q2| = (q2.natAbs : Int) := (Int.natCast_natAbs q2).symm
    rw [← hq2_abs] at hq2_hi hq2_lo
    obtain ⟨s', w, c1', c2', P_t, st_t, cyc_t, hr_t, hf', hw_eq, hnw_le, h13', h23', hPt_le, hst_t, hcyc_t⟩ :=
      b1_tail_loop hn1_pos h12le hn2_le hg12 (dTel + 1) s2 v3_a q2 hf2 ht0_2 hnv3b_M0 hdot_a_v1 rfl hq2_0 hq2_hi
    refine ⟨s', w, a1_c + c1', c2' - q2, P1 + 1 + P_t, dTel, 1 + st1 + 29 + st_t, 1 + cyc1 + 41 + cyc_t,
      r_li.thenDo hr_v1 |>.thenDo hr2 |>.thenDo hr_t, hf', ?_,
      hnw_le.trans (hnv3b_lt.le.trans hnv3a_le), h13', h23',
      by omega, ?_, by omega, by omega⟩
    · rw [hw_eq, hv3a_eq]; simp only [subMul3, vadd, vsmul]; ext <;> ring
    · intro hd1
      exact proj1d_telescope_drop hn2_pos hnv3a_le hd1 (hq2_lo hd1)

/-! ## Step B2: Single Diagonal Check (`indices 72..107`) -/

/-- Full specification of Step B2 (`indices 72..107`). -/
theorem step_b2_spec {regions : MemoryRegions} {s : State} {a1 : Word}
    {v1 v2 v3 : Vec3} {mem : Word → Word}
    (hframe : BasisFrame s (pcAt 72) a1 v1 v2 v3 (norm3 v1) (norm3 v2) (norm3 v3) mem)
    (hn1_pos : 0 < norm3 v1) (h12le : norm3 v1 ≤ norm3 v2)
    (hn2_le : norm3 v2 ≤ M0_max) (hn3_le : norm3 v3 ≤ M0_max)
    (hg12 : 2 * |dot3 v1 v2| ≤ norm3 v1)
    (hg13 : 2 * |dot3 v3 v1| ≤ norm3 v1)
    (hg23 : 2 * |dot3 v3 v2| ≤ norm3 v2) :
    ∃ s' w c1 c2 steps cycles,
      GuardedRuns regions s s' steps cycles ∧
      BasisFrame s' (pcAt 108) a1 v1 v2 w (norm3 v1) (norm3 v2) (norm3 w) mem ∧
      w = vadd v3 (vadd (vsmul c1 v1) (vsmul c2 v2)) ∧
      norm3 w ≤ norm3 v3 ∧
      2 * |dot3 w v1| ≤ norm3 v1 ∧
      2 * |dot3 w v2| ≤ norm3 v2 ∧
      (∀ d1 d2 : Int, (d1 = 1 ∨ d1 = -1) → (d2 = 1 ∨ d2 = -1) →
        norm3 w ≤ norm3 (vadd w (vadd (vsmul d1 v1) (vsmul d2 v2)))) ∧
      (∀ x1 x2 : Int, norm3 w ≤ norm3 (vadd w (vadd (vsmul x1 v1) (vsmul x2 v2)))) ∧
      steps ≤ cycles ∧
      cycles ≤ 39 := by
  have hn1_le : norm3 v1 ≤ M0_max := h12le.trans hn2_le
  have hm0 : M0_max = 51538821123 := by decide
  obtain ⟨s1, r_d1, hs1_pc, hs1_t3, hs1_pres, hs1_mem⟩ :=
    exec_dot3 (regions := regions) (idx := 72) (by decide) hframe.pc_eq
      rfl rfl rfl rfl rfl (by decide) (by decide)
      hframe.v3x hframe.v3y hframe.v3z hframe.v1x hframe.v1y hframe.v1z
  obtain ⟨s2, r_d2, hs2_pc, hs2_t4, hs2_pres, hs2_mem⟩ :=
    exec_dot3 (regions := regions) (s := s1) (idx := 77) (by decide) hs1_pc
      rfl rfl rfl rfl rfl (by decide) (by decide)
      ((hs1_pres .x24 (by decide) (by decide) (by decide)).trans hframe.v3x)
      ((hs1_pres .x25 (by decide) (by decide) (by decide)).trans hframe.v3y)
      ((hs1_pres .x26 (by decide) (by decide) (by decide)).trans hframe.v3z)
      ((hs1_pres .x21 (by decide) (by decide) (by decide)).trans hframe.v2x)
      ((hs1_pres .x22 (by decide) (by decide) (by decide)).trans hframe.v2y)
      ((hs1_pres .x23 (by decide) (by decide) (by decide)).trans hframe.v2z)
  have hs2_pres_s (r : Reg) (hr : r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31) :
      s2.getReg r = s.getReg r :=
    (hs2_pres r hr.2.1 hr.2.2.1 hr.2.2.2).trans (hs1_pres r hr.1 hr.2.2.1 hr.2.2.2)
  have hs2_t3 : s2.getReg .x28 = W64 (dot3 v3 v1) :=
    (hs2_pres .x28 (by decide) (by decide) (by decide)).trans hs1_t3
  have hs2_mem_s (a : Word) : s2.getMem a = mem a := by
    rw [hs2_mem, hs1_mem]; exact hframe.mem_eq a
  -- Step 1 of diagonal: `cand1 = v3 + c1 * v1` (indices `82..89 -> 90`, ≤ 5 cycles)
  set c1 := diagSign (dot3 v3 v1)
  set cand1 := vadd v3 (vsmul c1 v1)
  have hd13 := abs_le.mp (dot3_bound_of_norm hn3_le hn1_le)
  have hslt1 : BitVec.slt (s2.getReg .x28) (s2.getReg .x0) = decide (dot3 v3 v1 < 0) := by
    rw [hs2_t3, getReg_x0_eq, ← W64_zero, W64_slt_iff ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
  have hpart1 : ∃ s3 st3, GuardedRuns regions s2 s3 st3 st3 ∧ st3 ≤ 5 ∧
      s3.pc = pcAt 90 ∧
      s3.getReg .x14 = W64 cand1.1 ∧ s3.getReg .x15 = W64 cand1.2.1 ∧ s3.getReg .x16 = W64 cand1.2.2 ∧
      (∀ r, r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → s3.getReg r = s2.getReg r) ∧
      (∀ a, s3.getMem a = mem a) := by
    by_cases hneg : dot3 v3 v1 < 0
    · have hc1 : c1 = 1 := by simp only [c1, diagSign, hneg, ↓reduceIte]
      have r_b := step_blt_true (regions := regions) (s := s2) (idx := 82) (by decide) hs2_pc rfl
        (by rw [hslt1]; exact decide_eq_true hneg) (show pcAt 82 + signExtend13 20 = pcAt 87 by decide)
      set t0 := s2.setPC (pcAt 87)
      obtain ⟨t1, r1, p1, h14, h1r, h1m⟩ := lift_reg_step (by decide)
        (step_add (regions := regions) (s := t0) (idx := 87) (by decide) rfl rfl
          ((hs2_pres_s .x24 (by decide)).trans hframe.v3x)
          ((hs2_pres_s .x18 (by decide)).trans hframe.v1x))
      obtain ⟨t2, r2, p2, h15, h2r, h2m⟩ := lift_reg_step (by decide)
        (step_add (regions := regions) (s := t1) (idx := 88) (by decide) p1 rfl
          ((h1r .x25 (by decide)).trans ((hs2_pres_s .x25 (by decide)).trans hframe.v3y))
          ((h1r .x19 (by decide)).trans ((hs2_pres_s .x19 (by decide)).trans hframe.v1y)))
      obtain ⟨t3, r3, p3, h16, h3r, h3m⟩ := lift_reg_step (by decide)
        (step_add (regions := regions) (s := t2) (idx := 89) (by decide) p2 rfl
          ((h2r .x26 (by decide)).trans ((h1r .x26 (by decide)).trans ((hs2_pres_s .x26 (by decide)).trans hframe.v3z)))
          ((h2r .x20 (by decide)).trans ((h1r .x20 (by decide)).trans ((hs2_pres_s .x20 (by decide)).trans hframe.v1z))))
      refine ⟨t3, 4, r_b.thenDo r1 |>.thenDo r2 |>.thenDo r3, by omega, p3, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h3r .x14 (by decide), h2r .x14 (by decide), h14, W64_add]; simp [cand1, hc1]
      · rw [h3r .x15 (by decide), h15, W64_add]; simp [cand1, hc1]
      · rw [h16, W64_add]; simp [cand1, hc1]
      · intro r ha hb hc; rw [h3r r hc, h2r r hb, h1r r ha]; rfl
      · intro a; rw [h3m, h2m, h1m]; exact hs2_mem_s a
    · have hc1 : c1 = -1 := by simp only [c1, diagSign, hneg, ↓reduceIte]
      have r_b := step_blt_false (regions := regions) (s := s2) (idx := 82) (by decide) hs2_pc rfl
        (by rw [hslt1]; exact decide_eq_false hneg)
      set t0 := s2.setPC (pcAt 83)
      obtain ⟨t1, r1, p1, h14, h1r, h1m⟩ := lift_reg_step (by decide)
        (step_sub (regions := regions) (s := t0) (idx := 83) (by decide) rfl rfl
          ((hs2_pres_s .x24 (by decide)).trans hframe.v3x)
          ((hs2_pres_s .x18 (by decide)).trans hframe.v1x))
      obtain ⟨t2, r2, p2, h15, h2r, h2m⟩ := lift_reg_step (by decide)
        (step_sub (regions := regions) (s := t1) (idx := 84) (by decide) p1 rfl
          ((h1r .x25 (by decide)).trans ((hs2_pres_s .x25 (by decide)).trans hframe.v3y))
          ((h1r .x19 (by decide)).trans ((hs2_pres_s .x19 (by decide)).trans hframe.v1y)))
      obtain ⟨t3, r3, p3, h16, h3r, h3m⟩ := lift_reg_step (by decide)
        (step_sub (regions := regions) (s := t2) (idx := 85) (by decide) p2 rfl
          ((h2r .x26 (by decide)).trans ((h1r .x26 (by decide)).trans ((hs2_pres_s .x26 (by decide)).trans hframe.v3z)))
          ((h2r .x20 (by decide)).trans ((h1r .x20 (by decide)).trans ((hs2_pres_s .x20 (by decide)).trans hframe.v1z))))
      have r4 := step_j (regions := regions) (s := t3) (idx := 86) (by decide) p3 rfl
        (show pcAt 86 + signExtend21 16 = pcAt 90 by decide)
      refine ⟨_, 5, r_b.thenDo r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4, le_rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [MachineState.getReg_setPC]; rw [h3r .x14 (by decide), h2r .x14 (by decide), h14, W64_sub]
        simp [cand1, hc1, sub_eq_add_neg]
      · simp only [MachineState.getReg_setPC]; rw [h3r .x15 (by decide), h15, W64_sub]
        simp [cand1, hc1, sub_eq_add_neg]
      · simp only [MachineState.getReg_setPC]; rw [h16, W64_sub]
        simp [cand1, hc1, sub_eq_add_neg]
      · intro r ha hb hc; simp only [MachineState.getReg_setPC]; rw [h3r r hc, h2r r hb, h1r r ha]; rfl
      · intro a; simp only [MachineState.getMem_setPC]; rw [h3m, h2m, h1m]; exact hs2_mem_s a
  obtain ⟨s3, st3, hr3, hst3, hs3_pc, hs3_14, hs3_15, hs3_16, hs3_pres, hs3_mem⟩ := hpart1
  -- Step 2 of diagonal: `cand = cand1 + c2 * v2` (indices `90..97 -> 98`, ≤ 5 cycles)
  set c2 := diagSign (dot3 v3 v2)
  set cand := vadd v3 (vadd (vsmul c1 v1) (vsmul c2 v2))
  have hd23 := abs_le.mp (dot3_bound_of_norm hn3_le hn2_le)
  have hs3_t4 : s3.getReg .x29 = W64 (dot3 v3 v2) :=
    (hs3_pres .x29 (by decide) (by decide) (by decide)).trans hs2_t4
  have hslt2 : BitVec.slt (s3.getReg .x29) (s3.getReg .x0) = decide (dot3 v3 v2 < 0) := by
    rw [hs3_t4, getReg_x0_eq, ← W64_zero, W64_slt_iff ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
  have hs3_v2x : s3.getReg .x21 = W64 v2.1 :=
    (hs3_pres .x21 (by decide) (by decide) (by decide)).trans ((hs2_pres_s .x21 (by decide)).trans hframe.v2x)
  have hs3_v2y : s3.getReg .x22 = W64 v2.2.1 :=
    (hs3_pres .x22 (by decide) (by decide) (by decide)).trans ((hs2_pres_s .x22 (by decide)).trans hframe.v2y)
  have hs3_v2z : s3.getReg .x23 = W64 v2.2.2 :=
    (hs3_pres .x23 (by decide) (by decide) (by decide)).trans ((hs2_pres_s .x23 (by decide)).trans hframe.v2z)
  have hpart2 : ∃ s4 st4, GuardedRuns regions s3 s4 st4 st4 ∧ st4 ≤ 5 ∧
      s4.pc = pcAt 98 ∧
      s4.getReg .x14 = W64 cand.1 ∧ s4.getReg .x15 = W64 cand.2.1 ∧ s4.getReg .x16 = W64 cand.2.2 ∧
      (∀ r, r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → s4.getReg r = s3.getReg r) ∧
      (∀ a, s4.getMem a = mem a) := by
    by_cases hneg : dot3 v3 v2 < 0
    · have hc2 : c2 = 1 := by simp only [c2, diagSign, hneg, ↓reduceIte]
      have r_b := step_blt_true (regions := regions) (s := s3) (idx := 90) (by decide) hs3_pc rfl
        (by rw [hslt2]; exact decide_eq_true hneg) (show pcAt 90 + signExtend13 20 = pcAt 95 by decide)
      set t0 := s3.setPC (pcAt 95)
      obtain ⟨t1, r1, p1, h14, h1r, h1m⟩ := lift_reg_step (by decide)
        (step_add (regions := regions) (s := t0) (idx := 95) (by decide) rfl rfl hs3_14 hs3_v2x)
      obtain ⟨t2, r2, p2, h15, h2r, h2m⟩ := lift_reg_step (by decide)
        (step_add (regions := regions) (s := t1) (idx := 96) (by decide) p1 rfl
          ((h1r .x15 (by decide)).trans hs3_15) ((h1r .x22 (by decide)).trans hs3_v2y))
      obtain ⟨t3, r3, p3, h16, h3r, h3m⟩ := lift_reg_step (by decide)
        (step_add (regions := regions) (s := t2) (idx := 97) (by decide) p2 rfl
          ((h2r .x16 (by decide)).trans ((h1r .x16 (by decide)).trans hs3_16))
          ((h2r .x23 (by decide)).trans ((h1r .x23 (by decide)).trans hs3_v2z)))
      refine ⟨t3, 4, r_b.thenDo r1 |>.thenDo r2 |>.thenDo r3, by omega, p3, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h3r .x14 (by decide), h2r .x14 (by decide), h14, W64_add]; simp [cand, cand1, hc2, add_assoc]
      · rw [h3r .x15 (by decide), h15, W64_add]; simp [cand, cand1, hc2, add_assoc]
      · rw [h16, W64_add]; simp [cand, cand1, hc2, add_assoc]
      · intro r ha hb hc; rw [h3r r hc, h2r r hb, h1r r ha]; rfl
      · intro a; rw [h3m, h2m, h1m]; exact hs3_mem a
    · have hc2 : c2 = -1 := by simp only [c2, diagSign, hneg, ↓reduceIte]
      have r_b := step_blt_false (regions := regions) (s := s3) (idx := 90) (by decide) hs3_pc rfl
        (by rw [hslt2]; exact decide_eq_false hneg)
      set t0 := s3.setPC (pcAt 91)
      obtain ⟨t1, r1, p1, h14, h1r, h1m⟩ := lift_reg_step (by decide)
        (step_sub (regions := regions) (s := t0) (idx := 91) (by decide) rfl rfl hs3_14 hs3_v2x)
      obtain ⟨t2, r2, p2, h15, h2r, h2m⟩ := lift_reg_step (by decide)
        (step_sub (regions := regions) (s := t1) (idx := 92) (by decide) p1 rfl
          ((h1r .x15 (by decide)).trans hs3_15) ((h1r .x22 (by decide)).trans hs3_v2y))
      obtain ⟨t3, r3, p3, h16, h3r, h3m⟩ := lift_reg_step (by decide)
        (step_sub (regions := regions) (s := t2) (idx := 93) (by decide) p2 rfl
          ((h2r .x16 (by decide)).trans ((h1r .x16 (by decide)).trans hs3_16))
          ((h2r .x23 (by decide)).trans ((h1r .x23 (by decide)).trans hs3_v2z)))
      have r4 := step_j (regions := regions) (s := t3) (idx := 94) (by decide) p3 rfl
        (show pcAt 94 + signExtend21 16 = pcAt 98 by decide)
      refine ⟨_, 5, r_b.thenDo r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4, le_rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [MachineState.getReg_setPC]; rw [h3r .x14 (by decide), h2r .x14 (by decide), h14, W64_sub]
        simp [cand, cand1, hc2]; ring_nf
      · simp only [MachineState.getReg_setPC]; rw [h3r .x15 (by decide), h15, W64_sub]
        simp [cand, cand1, hc2]; ring_nf
      · simp only [MachineState.getReg_setPC]; rw [h16, W64_sub]
        simp [cand, cand1, hc2]; ring_nf
      · intro r ha hb hc; simp only [MachineState.getReg_setPC]; rw [h3r r hc, h2r r hb, h1r r ha]; rfl
      · intro a; simp only [MachineState.getMem_setPC]; rw [h3m, h2m, h1m]; exact hs3_mem a
  obtain ⟨s4, st4, hr4, hst4, hs4_pc, hs4_14, hs4_15, hs4_16, hs4_pres, hs4_mem⟩ := hpart2
  -- Step 3: `t3 = norm3 cand` (indices `98..102`, 5 steps, 8 cycles) and conditional copy (`103..107`)
  obtain ⟨s5, r_nc, hs5_pc, hs5_t3, hs5_pres, hs5_mem⟩ :=
    exec_dot3 (regions := regions) (s := s4) (idx := 98) (by decide) hs4_pc
      rfl rfl rfl rfl rfl (by decide) (by decide)
      hs4_14 hs4_15 hs4_16 hs4_14 hs4_15 hs4_16
  have hs5_pres_s (r : Reg) (hr : r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31) :
      s5.getReg r = s.getReg r := by
    rw [hs5_pres r hr.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2]
    rw [hs4_pres r hr.1 hr.2.1 hr.2.2.1, hs3_pres r hr.1 hr.2.1 hr.2.2.1]
    exact hs2_pres_s r ⟨hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2⟩
  have hcand_le : norm3 cand ≤ 9 * 51538821123 := by
    rw [← hm0]; exact diag_cand_norm_bound hn1_le hn2_le hn3_le (diagSign_spec _).1 (diagSign_spec _).1
  have hn3_le_num : norm3 v3 ≤ 51538821123 := by rw [← hm0]; exact hn3_le
  have hcand_0 := norm3_nonneg cand
  have hn3_0 := norm3_nonneg v3
  have hfit_c : Fits64 (norm3 cand) := ⟨by omega, by omega⟩
  have hfit_3 : Fits64 (norm3 v3) := ⟨by omega, by omega⟩
  have hslt3 : BitVec.slt (s5.getReg .x28) (s5.getReg .x27) = decide (norm3 cand < norm3 v3) := by
    rw [hs5_t3, hs5_pres_s .x27 (by decide), hframe.n3_eq]
    exact W64_slt_iff hfit_c hfit_3
  have hdiag_res : norm3 (if norm3 cand < norm3 v3 then cand else v3) ≤ norm3 v3 ∧
      2 * |dot3 (if norm3 cand < norm3 v3 then cand else v3) v1| ≤ norm3 v1 ∧
      2 * |dot3 (if norm3 cand < norm3 v3 then cand else v3) v2| ≤ norm3 v2 ∧
      (∀ d1 d2 : Int, (d1 = 1 ∨ d1 = -1) → (d2 = 1 ∨ d2 = -1) →
        norm3 (if norm3 cand < norm3 v3 then cand else v3) ≤
          norm3 (vadd (if norm3 cand < norm3 v3 then cand else v3) (vadd (vsmul d1 v1) (vsmul d2 v2)))) :=
    diag_step_complete hn1_pos h12le hg12 hg13 hg23
  have hpre : GuardedRuns regions s s5 (5 + 5 + st3 + st4 + 5) (8 + 8 + st3 + st4 + 8) :=
    r_d1.thenDo r_d2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo r_nc
  by_cases hlt : norm3 cand < norm3 v3
  · simp only [hlt, ↓reduceIte] at hdiag_res
    obtain ⟨hnorm_le, hd1, hd2, hdiag_min⟩ := hdiag_res
    have r_bge := step_bge_false (regions := regions) (s := s5) (idx := 103) (by decide) hs5_pc rfl
      (by rw [hslt3]; exact decide_eq_true hlt)
    set t0 := s5.setPC (pcAt 104)
    obtain ⟨t1, r1, p1, hx24, h1r, h1m⟩ := lift_reg_step (by decide)
      (step_mv (regions := regions) (s := t0) (idx := 104) (by decide) rfl rfl
        ((hs5_pres .x14 (by decide) (by decide) (by decide)).trans hs4_14))
    obtain ⟨t2, r2, p2, hx25, h2r, h2m⟩ := lift_reg_step (by decide)
      (step_mv (regions := regions) (s := t1) (idx := 105) (by decide) p1 rfl
        ((h1r .x15 (by decide)).trans ((hs5_pres .x15 (by decide) (by decide) (by decide)).trans hs4_15)))
    obtain ⟨t3, r3, p3, hx26, h3r, h3m⟩ := lift_reg_step (by decide)
      (step_mv (regions := regions) (s := t2) (idx := 106) (by decide) p2 rfl
        ((h2r .x16 (by decide)).trans ((h1r .x16 (by decide)).trans
          ((hs5_pres .x16 (by decide) (by decide) (by decide)).trans hs4_16))))
    obtain ⟨t4, r4, p4, hx27, h4r, h4m⟩ := lift_reg_step (by decide)
      (step_mv (regions := regions) (s := t3) (idx := 107) (by decide) p3 rfl
        ((h3r .x28 (by decide)).trans ((h2r .x28 (by decide)).trans ((h1r .x28 (by decide)).trans hs5_t3))))
    have ht4_other (r : Reg) (hr : r ≠ .x24 ∧ r ≠ .x25 ∧ r ≠ .x26 ∧ r ≠ .x27 ∧
        r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31) :
        t4.getReg r = s.getReg r := by
      rw [h4r r hr.2.2.2.1, h3r r hr.2.2.1, h2r r hr.2.1, h1r r hr.1]
      exact hs5_pres_s r ⟨hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1,
        hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2⟩
    refine ⟨t4, cand, c1, c2, 5 + 5 + st3 + st4 + 5 + 5, 8 + 8 + st3 + st4 + 8 + 5,
      hpre.thenDo r_bge |>.thenDo r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4,
      ⟨p4,
       (ht4_other .x11 (by decide)).trans hframe.a1_eq,
       (ht4_other .x18 (by decide)).trans hframe.v1x,
       (ht4_other .x19 (by decide)).trans hframe.v1y,
       (ht4_other .x20 (by decide)).trans hframe.v1z,
       (ht4_other .x21 (by decide)).trans hframe.v2x,
       (ht4_other .x22 (by decide)).trans hframe.v2y,
       (ht4_other .x23 (by decide)).trans hframe.v2z,
       (h4r .x24 (by decide)).trans ((h3r .x24 (by decide)).trans ((h2r .x24 (by decide)).trans hx24)),
       (h4r .x25 (by decide)).trans ((h3r .x25 (by decide)).trans hx25),
       (h4r .x26 (by decide)).trans hx26,
       (ht4_other .x8 (by decide)).trans hframe.n1_eq,
       (ht4_other .x9 (by decide)).trans hframe.n2_eq,
       hx27,
       fun a => by rw [h4m, h3m, h2m, h1m]; simp only [t0, MachineState.getMem_setPC]; rw [hs5_mem, hs4_mem]⟩,
      rfl, hnorm_le, hd1, hd2, hdiag_min,
      fun x1 x2 => cvp2d_minimal hn1_pos h12le hg12 hd1 hd2 hdiag_min x1 x2,
      by omega, by omega⟩
  · simp only [hlt, ↓reduceIte] at hdiag_res
    obtain ⟨hnorm_le, hd1, hd2, hdiag_min⟩ := hdiag_res
    have r_bge := step_bge_true (regions := regions) (s := s5) (idx := 103) (by decide) hs5_pc rfl
      (by rw [hslt3]; exact decide_eq_false hlt) (show pcAt 103 + signExtend13 20 = pcAt 108 by decide)
    refine ⟨_, v3, 0, 0, 5 + 5 + st3 + st4 + 5 + 1, 8 + 8 + st3 + st4 + 8 + 1,
      hpre.thenDo r_bge,
      hframe.of_pres rfl (fun r hr => by
        simp only [MachineState.getReg_setPC]
        fin_cases hr <;> exact hs5_pres_s _ (by decide)) (fun a => by
        simp only [MachineState.getMem_setPC]; rw [hs5_mem, hs4_mem, hframe.mem_eq]),
      by simp, hnorm_le, hd1, hd2, hdiag_min,
      fun x1 x2 => cvp2d_minimal hn1_pos h12le hg12 hd1 hd2 hdiag_min x1 x2,
      by omega, by omega⟩

/-! ## Step C: Termination Check & Swap `(v2 ↔ v3)` (`indices 108..121`) -/

theorem step_c_spec {regions : MemoryRegions} {s : State} {a1 : Word}
    {v1 v2 v3 : Vec3} {mem : Word → Word}
    (hframe : BasisFrame s (pcAt 108) a1 v1 v2 v3 (norm3 v1) (norm3 v2) (norm3 v3) mem)
    (hn2_le : norm3 v2 ≤ M0_max) (hn3_le : norm3 v3 ≤ M0_max) :
    if norm3 v2 ≤ norm3 v3 then
      ∃ s', GuardedRuns regions s s' 1 1 ∧
        BasisFrame s' (pcAt 133) a1 v1 v2 v3 (norm3 v1) (norm3 v2) (norm3 v3) mem
    else
      ∃ s', GuardedRuns regions s s' 14 14 ∧
        BasisFrame s' (pcAt 28) a1 v1 v3 v2 (norm3 v1) (norm3 v3) (norm3 v2) mem := by
  have hm0 : M0_max = 51538821123 := by decide
  have hn2_0 := norm3_nonneg v2
  have hn3_0 := norm3_nonneg v3
  have hslt : BitVec.slt (s.getReg .x27) (s.getReg .x9) = decide (norm3 v3 < norm3 v2) := by
    rw [hframe.n3_eq, hframe.n2_eq, W64_slt_iff ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  split_ifs with hge
  · have r0 := step_bge_true (regions := regions) (s := s) (idx := 108) (by decide) hframe.pc_eq rfl
      (by rw [hslt]; exact decide_eq_false (not_lt.mpr hge))
      (show pcAt 108 + signExtend13 100 = pcAt 133 by decide)
    exact ⟨_, r0, hframe.of_pres rfl (fun _ _ => rfl) (fun _ => rfl)⟩
  · have hlt : norm3 v3 < norm3 v2 := not_le.mp hge
    have r0 := step_bge_false (regions := regions) (s := s) (idx := 108) (by decide) hframe.pc_eq rfl
      (by rw [hslt]; exact decide_eq_true hlt)
    set s0 := s.setPC (pcAt 109)
    obtain ⟨s1, r1, hp1, hx21, hx24, hp1_r, hm1⟩ := exec_swap1 (regions := regions) (s := s0) (idx := 109)
      (by decide) rfl rfl rfl rfl (by decide) hframe.v2x hframe.v3x
    obtain ⟨s2, r2, hp2, hx22, hx25, hp2_r, hm2⟩ := exec_swap1 (regions := regions) (s := s1) (idx := 112)
      (by decide) hp1 rfl rfl rfl (by decide)
      ((hp1_r .x22 (by decide) (by decide) (by decide)).trans hframe.v2y)
      ((hp1_r .x25 (by decide) (by decide) (by decide)).trans hframe.v3y)
    obtain ⟨s3, r3, hp3, hx23, hx26, hp3_r, hm3⟩ := exec_swap1 (regions := regions) (s := s2) (idx := 115)
      (by decide) hp2 rfl rfl rfl (by decide)
      ((hp2_r .x23 (by decide) (by decide) (by decide)).trans
        ((hp1_r .x23 (by decide) (by decide) (by decide)).trans hframe.v2z))
      ((hp2_r .x26 (by decide) (by decide) (by decide)).trans
        ((hp1_r .x26 (by decide) (by decide) (by decide)).trans hframe.v3z))
    obtain ⟨s4, r4, hp4, hx9, hx27, hp4_r, hm4⟩ := exec_swap1 (regions := regions) (s := s3) (idx := 118)
      (by decide) hp3 rfl rfl rfl (by decide)
      ((hp3_r .x9 (by decide) (by decide) (by decide)).trans
        ((hp2_r .x9 (by decide) (by decide) (by decide)).trans
          ((hp1_r .x9 (by decide) (by decide) (by decide)).trans hframe.n2_eq)))
      ((hp3_r .x27 (by decide) (by decide) (by decide)).trans
        ((hp2_r .x27 (by decide) (by decide) (by decide)).trans
          ((hp1_r .x27 (by decide) (by decide) (by decide)).trans hframe.n3_eq)))
    have r5 := step_j (regions := regions) (s := s4) (idx := 121) (by decide) hp4 rfl
      (show pcAt 121 + signExtend21 (-372) = pcAt 28 by decide)
    have hother (r : Reg) (hr : r ≠ .x21 ∧ r ≠ .x24 ∧ r ≠ .x22 ∧ r ≠ .x25 ∧
        r ≠ .x23 ∧ r ≠ .x26 ∧ r ≠ .x9 ∧ r ≠ .x27 ∧ r ≠ .x30) : s4.getReg r = s.getReg r := by
      rw [hp4_r r hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2]
      rw [hp3_r r hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.2.2]
      rw [hp2_r r hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.2.2.2.2]
      exact hp1_r r hr.1 hr.2.1 hr.2.2.2.2.2.2.2.2
    refine ⟨_, r0.thenDo r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5,
      ⟨rfl,
       by simp only [MachineState.getReg_setPC]; exact (hother .x11 (by decide)).trans hframe.a1_eq,
       by simp only [MachineState.getReg_setPC]; exact (hother .x18 (by decide)).trans hframe.v1x,
       by simp only [MachineState.getReg_setPC]; exact (hother .x19 (by decide)).trans hframe.v1y,
       by simp only [MachineState.getReg_setPC]; exact (hother .x20 (by decide)).trans hframe.v1z,
       by simp only [MachineState.getReg_setPC]
          exact (hp4_r .x21 (by decide) (by decide) (by decide)).trans
            ((hp3_r .x21 (by decide) (by decide) (by decide)).trans
              ((hp2_r .x21 (by decide) (by decide) (by decide)).trans hx21)),
       by simp only [MachineState.getReg_setPC]
          exact (hp4_r .x22 (by decide) (by decide) (by decide)).trans
            ((hp3_r .x22 (by decide) (by decide) (by decide)).trans hx22),
       by simp only [MachineState.getReg_setPC]
          exact (hp4_r .x23 (by decide) (by decide) (by decide)).trans hx23,
       by simp only [MachineState.getReg_setPC]
          exact (hp4_r .x24 (by decide) (by decide) (by decide)).trans
            ((hp3_r .x24 (by decide) (by decide) (by decide)).trans
              ((hp2_r .x24 (by decide) (by decide) (by decide)).trans hx24)),
       by simp only [MachineState.getReg_setPC]
          exact (hp4_r .x25 (by decide) (by decide) (by decide)).trans
            ((hp3_r .x25 (by decide) (by decide) (by decide)).trans hx25),
       by simp only [MachineState.getReg_setPC]
          exact (hp4_r .x26 (by decide) (by decide) (by decide)).trans hx26,
       by simp only [MachineState.getReg_setPC]; exact (hother .x8 (by decide)).trans hframe.n1_eq,
       by simp only [MachineState.getReg_setPC]; exact hx9,
       by simp only [MachineState.getReg_setPC]; exact hx27,
       fun a => by simp only [MachineState.getMem_setPC]; rw [hm4, hm3, hm2, hm1]; exact hframe.mem_eq a⟩⟩

/-! ## Pure `List IterRec` Trace Record & Certified `O(log M)` Bounds -/

structure IterRec where
  u1 : Vec3
  u2 : Vec3
  w : Vec3
  G : Nat
  kS : Nat
  P : Nat
  dTel : Nat
  steps : Nat
  cycles : Nat
  terminated : Bool
  ha_pos : 0 < norm3 u1
  hac : norm3 u1 ≤ norm3 u2
  hg12 : 2 * |dot3 u1 u2| ≤ norm3 u1
  hg13 : 2 * |dot3 w u1| ≤ norm3 u1
  hg23 : 2 * |dot3 w u2| ≤ norm3 u2
  hcvp : ∀ x1 x2 : Int, norm3 w ≤ norm3 (vadd w (vadd (vsmul x1 u1) (vsmul x2 u2)))
  hdiag : ∀ c1 c2 : Int, (c1 = 1 ∨ c1 = -1) → (c2 = 1 ∨ c2 = -1) →
    0 ≤ norm3 u1 + norm3 u2 + 2 * c1 * c2 * dot3 u1 u2 + 2 * c1 * dot3 w u1 + 2 * c2 * dot3 w u2
  hterm_iff : terminated = true ↔ norm3 u2 ≤ norm3 w
  hP_le : P ≤ 6 + 2 * dTel
  hst_le : steps ≤ cycles
  hcyc_le : cycles ≤ 139 + 53 * G + 41 * P

/-- Transition invariant between consecutive outer iterations `r0` and `r1`. -/
structure ValidNext (r0 r1 : IterRec) : Prop where
  not_term : r0.terminated = false
  span : SameSpan2 r0.u1 r0.w r1.u1 r1.u2
  w_comb : ∃ x1 x2 : Int, r1.w = vadd r0.u2 (vadd (vsmul x1 r1.u1) (vsmul x2 r1.u2))
  u1_le : norm3 r1.u1 ≤ min (norm3 r0.u1) (norm3 r0.w)
  u2_le : norm3 r1.u2 ≤ max (norm3 r0.u1) (norm3 r0.w)
  kS_drop : (3 : Int) ^ r1.kS * norm3 r1.u1 ≤ norm3 r0.u1
  G_le : r1.G ≤ 1 + r1.kS
  dTel_drop : (16 : Int) ^ r1.dTel * norm3 r1.u2 ≤ norm3 r0.u2
  branch1_eq : norm3 r0.u1 ≤ norm3 r0.w → r1.u1 = r0.u1 ∧ r1.u2 = r0.w

private theorem gauss2d_min_u2 {u1 u2 : Vec3}
    (ha : 0 < norm3 u1) (hg12 : 2 * |dot3 u1 u2| ≤ norm3 u1) (y : Int) :
    norm3 u2 ≤ norm3 (vadd u2 (vsmul y u1)) := by
  have hexp : norm3 (vadd u2 (vsmul y u1)) = norm3 u2 + y ^ 2 * norm3 u1 + 2 * y * dot3 u1 u2 := by
    simp only [norm3, dot3, vadd, vsmul]; ring
  rw [hexp]
  have h1 : |2 * y * dot3 u1 u2| ≤ |y| * norm3 u1 := by
    calc |2 * y * dot3 u1 u2| = |y| * (2 * |dot3 u1 u2|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : Int) ≤ 2)]; ring
      _ ≤ |y| * norm3 u1 := mul_le_mul_of_nonneg_left hg12 (abs_nonneg y)
  have h2 : |y| ≤ y ^ 2 := by
    rw [← sq_abs y]
    by_cases hy : |y| = 0
    · rw [hy]; norm_num
    · have : 1 ≤ |y| := by have := abs_nonneg y; omega
      nlinarith
  have h3 : |y| * norm3 u1 ≤ y ^ 2 * norm3 u1 := mul_le_mul_of_nonneg_right h2 ha.le
  linarith [(abs_le.mp h1).1]

private theorem next_w_y3_ge2 {r0 r1 : IterRec} (hnext : ValidNext r0 r1)
    (hlt : norm3 r1.w < norm3 r0.w) :
    ∃ y1 y3 : Int, 2 ≤ |y3| ∧ r1.w = vadd r0.u2 (vadd (vsmul y1 r0.u1) (vsmul y3 r0.w)) := by
  rcases hnext.w_comb with ⟨x1, x2, hw⟩
  obtain ⟨y1, y3, hy⟩ := hnext.span.comb_to_orig x1 x2
  rw [hy] at hw
  have hbw : norm3 r0.w < norm3 r0.u2 := by
    have := hnext.not_term
    have hiff := r0.hterm_iff
    by_contra hge
    have : r0.terminated = true := hiff.mpr (not_lt.mp hge)
    rw [hnext.not_term] at this; exact Bool.false_ne_true this
  refine ⟨y1, y3, ?_, hw⟩
  by_contra hlt2
  have hlt2' := abs_lt.mp (show |y3| < 2 by omega)
  have hcases : y3 = 0 ∨ y3 = 1 ∨ y3 = -1 := by omega
  rcases hcases with rfl | rfl | rfl
  · have hsimp : vadd r0.u2 (vadd (vsmul y1 r0.u1) (vsmul 0 r0.w)) = vadd r0.u2 (vsmul y1 r0.u1) := by
      simp [vadd, vsmul]
    rw [hsimp] at hw
    have hge := gauss2d_min_u2 r0.ha_pos r0.hg12 y1
    rw [← hw] at hge
    omega
  · have hperm : vadd r0.u2 (vadd (vsmul y1 r0.u1) (vsmul 1 r0.w)) =
        vadd r0.w (vadd (vsmul y1 r0.u1) (vsmul 1 r0.u2)) := by
      simp only [vadd, vsmul]; ext <;> ring
    rw [hperm] at hw
    have hge := r0.hcvp y1 1
    rw [← hw] at hge
    omega
  · have hperm : vneg (vadd r0.u2 (vadd (vsmul y1 r0.u1) (vsmul (-1) r0.w))) =
        vadd r0.w (vadd (vsmul (-y1) r0.u1) (vsmul (-1) r0.u2)) := by
      simp only [vneg, vadd, vsmul]; ext <;> ring
    have hneg_norm : norm3 (vneg r1.w) = norm3 r1.w := by simp only [norm3, dot3, vneg]; ring
    have hge := r0.hcvp (-y1) (-1)
    rw [← hperm, ← hw, hneg_norm] at hge
    omega

private theorem two_step_drop {r0 r1 r2 : IterRec}
    (h01 : ValidNext r0 r1) (h12 : ValidNext r1 r2) (h2_nt : r2.terminated = false) :
    3 * norm3 r2.u2 < 2 * norm3 r0.u2 := by
  have hb0 : norm3 r0.w < norm3 r0.u2 := by
    by_contra hge
    have : r0.terminated = true := r0.hterm_iff.mpr (not_lt.mp hge)
    rw [h01.not_term] at this; exact Bool.false_ne_true this
  have hb1 : norm3 r1.w < norm3 r1.u2 := by
    by_contra hge
    have : r1.terminated = true := r1.hterm_iff.mpr (not_lt.mp hge)
    rw [h12.not_term] at this; exact Bool.false_ne_true this
  have hb2 : norm3 r2.w < norm3 r2.u2 := by
    by_contra hge
    have : r2.terminated = true := r2.hterm_iff.mpr (not_lt.mp hge)
    rw [h2_nt] at this; exact Bool.false_ne_true this
  by_cases hbr1 : norm3 r0.u1 ≤ norm3 r0.w
  · -- Branch 1: `a0 ≤ b0 < c0`
    obtain ⟨hu1, hu2⟩ := h01.branch1_eq hbr1
    have hlt1 : norm3 r1.w < norm3 r0.w := by rw [hu2] at hb1; exact hb1
    obtain ⟨y1, y3, hk, hw⟩ := next_w_y3_ge2 h01 hlt1
    have hproj := proj_lower_bound r0.ha_pos r0.hac r0.hg12 r0.hg13 r0.hg23 r0.hdiag (y1 := y1) hk
    rw [← hw] at hproj
    have hdrop := branch1_drop r0.ha_pos hbr1 hk hproj hlt1
    have hu2_2 : norm3 r2.u2 ≤ norm3 r0.w := by
      have := h12.u2_le; rw [hu1] at this; omega
    omega
  · -- `b0 < a0`
    have hlt_b0a0 : norm3 r0.w < norm3 r0.u1 := not_le.mp hbr1
    by_cases hbr3 : norm3 r1.w < norm3 r0.w
    · -- Branch 3: `b0 < a0` and `b1 < b0`
      obtain ⟨y1, y3, hk, hw⟩ := next_w_y3_ge2 h01 hbr3
      have hproj := proj_lower_bound r0.ha_pos r0.hac r0.hg12 r0.hg13 r0.hg23 r0.hdiag (y1 := y1) hk
      rw [← hw] at hproj
      have hdrop := branch3_drop r0.ha_pos (by have := norm3_nonneg r1.w; omega) r0.hac hk hproj hbr3
      have hu2_2 : norm3 r2.u2 ≤ norm3 r0.w := by
        have h1 := h01.u1_le; have h2 := h12.u2_le; omega
      omega
    · -- Branch 2: `b0 < a0` and `b0 ≤ b1`, so `r1` enters Branch 1!
      have hb0_le_b1 : norm3 r0.w ≤ norm3 r1.w := not_lt.mp hbr3
      have ha1_le_b1 : norm3 r1.u1 ≤ norm3 r1.w := by have := h01.u1_le; omega
      obtain ⟨hu1_2, hu2_2⟩ := h12.branch1_eq ha1_le_b1
      have hlt2 : norm3 r2.w < norm3 r1.w := by rw [hu2_2] at hb2; exact hb2
      obtain ⟨y1, y3, hk, hw⟩ := next_w_y3_ge2 h12 hlt2
      have hproj := proj_lower_bound r1.ha_pos r1.hac r1.hg12 r1.hg13 r1.hg23 r1.hdiag (y1 := y1) hk
      rw [← hw] at hproj
      have hdrop := branch1_drop r1.ha_pos ha1_le_b1 hk hproj hlt2
      have hc1_le_c0 : norm3 r1.u2 ≤ norm3 r0.u2 := by
        have := h01.u2_le; have := r0.hac; omega
      rw [hu2_2]
      omega

/-- Inductive chain of valid outer iterations ending in a terminating record. -/
inductive ValidChain : List IterRec → Prop
  | single (r : IterRec) (ht : r.terminated = true) : ValidChain [r]
  | cons (r0 r1 : IterRec) (tl : List IterRec) (hnext : ValidNext r0 r1)
      (hrest : ValidChain (r1 :: tl)) : ValidChain (r0 :: r1 :: tl)

private theorem chain_nonempty {l : List IterRec} (h : ValidChain l) : l ≠ [] := by
  cases h <;> simp

private theorem chain_last_term {l : List IterRec} (h : ValidChain l) (hne : l ≠ []) :
    (l.getLast hne).terminated = true := by
  induction h with
  | single r ht => exact ht
  | cons r0 r1 tl _ _ ih =>
    simpa [List.getLast_cons (List.cons_ne_nil r1 tl)] using ih (List.cons_ne_nil r1 tl)

private theorem chain_not_term_of_lt {l : List IterRec} (h : ValidChain l)
    {i : Nat} (hi : i + 1 < l.length) : (l[i]'(by omega)).terminated = false := by
  induction h generalizing i with
  | single r _ => simp at hi
  | cons r0 r1 tl hnext _ ih =>
    cases i with
    | zero => exact hnext.not_term
    | succ j => exact ih (by simpa using hi)

private theorem chain_validNext_at {l : List IterRec} (h : ValidChain l)
    {i : Nat} (hi : i + 1 < l.length) :
    ValidNext (l[i]'(by omega)) (l[i + 1]'hi) := by
  induction h generalizing i with
  | single r _ => simp at hi
  | cons r0 r1 tl hnext _ ih =>
    cases i with
    | zero => exact hnext
    | succ j => exact ih (by simpa using hi)

theorem chain_len_le_119 {l : List IterRec} (h : ValidChain l)
    (h0_le : norm3 (l[0]'(Nat.pos_of_ne_zero (List.length_pos_of_ne_nil (chain_nonempty h)).ne')).u2 ≤ M0_max) :
    l.length ≤ 119 := by
  by_contra hgt
  have h120 : 120 ≤ l.length := by omega
  have hstep : ∀ k, (hk : k ≤ 59) → (norm3 (l[2 * k]'(by omega)).u2).toNat ≤ drop23N k M0_max_nat := by
    intro k hk
    induction k with
    | zero =>
      simp only [drop23N, Nat.mul_zero]
      have hm0 := M0_max_val
      have h0 := norm3_nonneg (l[0]'(by omega)).u2
      omega
    | succ k ih =>
      have hk59 : k ≤ 59 := by omega
      have hprev := ih hk59
      have h01 := chain_validNext_at h (i := 2 * k) (by omega)
      have h12 := chain_validNext_at h (i := 2 * k + 1) (by omega)
      have h2_nt := chain_not_term_of_lt h (i := 2 * k + 2) (by omega)
      have hdrop := two_step_drop h01 h12 h2_nt
      have hle_drop := drop23_of_lt hdrop
        (norm3_nonneg (l[2 * k]'(by omega)).u2)
        (norm3_nonneg (l[2 * k + 2]'(by omega)).u2)
      have hmono := drop23_mono hprev
      have hdrop_comm : ∀ n m, drop23 (drop23N n m) = drop23N (n + 1) m := by
        intro n
        induction n with
        | zero => intro m; rfl
        | succ n ihn => intro m; exact ihn (drop23 m)
      have : (norm3 (l[2 * (k + 1)]'(by omega)).u2).toNat ≤ drop23 (drop23N k M0_max_nat) :=
        hle_drop.trans hmono
      rwa [hdrop_comm] at this
  have h59 := hstep 59 le_rfl
  rw [drop23N_59_eq_zero] at h59
  have hpos : 0 < norm3 (l[2 * 59]'(by omega)).u2 :=
    lt_of_lt_of_le (l[2 * 59]'(by omega)).ha_pos (l[2 * 59]'(by omega)).hac
  omega

/-! New weighted first-two-norm potential. The evaluated code and all
instruction-level execution lemmas are unchanged. -/

private def traceWeight (r : IterRec) : Int := 23 * norm3 r.u1 + 10 * norm3 r.u2

private theorem traceWeight_min (r : IterRec) : 33 ≤ traceWeight r := by
  have h1 := r.ha_pos
  have h2 := r.hac
  unfold traceWeight
  omega

private theorem nonterminal_short {r : IterRec} (h : r.terminated = false) :
    norm3 r.w < norm3 r.u2 := by
  by_contra hn
  have ht := r.hterm_iff.mpr (not_lt.mp hn)
  rw [h] at ht
  exact Bool.false_ne_true ht

/-- Keep the dependence on the first norm in the projection inequality
instead of replacing it by the second norm as in branch3_drop. -/
private theorem branch_first_sharper {a b c nw k : Int}
    (ha : 0 < a) (hac : a ≤ c) (hk : 2 ≤ k)
    (hproj : a * (4 * k ^ 2 * b - 4 * (k - 1) * c - k ^ 2 * a) ≤ 4 * a * nw)
    (hshort : nw < b) : 3 * b < a + c := by
  have h1 : 4 * k ^ 2 * b - 4 * (k - 1) * c - k ^ 2 * a ≤ 4 * nw := by
    nlinarith
  have h2 : 4 * (k ^ 2 - 1) * b < 4 * (k - 1) * c + k ^ 2 * a := by
    nlinarith only [h1, hshort]
  have hk2 : 4 ≤ k ^ 2 := by
    have hh := mul_nonneg (show 0 ≤ k - 2 by omega) (show 0 ≤ k + 2 by omega)
    nlinarith only [hh]
  by_contra hn
  have hm := mul_le_mul_of_nonneg_right (show a + c ≤ 3 * b by omega)
    (show 0 ≤ 4 * (k ^ 2 - 1) by omega)
  have hpa := mul_nonneg (show 0 ≤ k ^ 2 - 4 by omega) ha.le
  have hpc := mul_nonneg (mul_nonneg (show 0 ≤ k - 1 by omega)
    (show 0 ≤ k - 2 by omega)) (show 0 ≤ c by omega)
  nlinarith only [h2, hm, hpa, hpc]

private theorem second_insert_drop {r0 r1 : IterRec} (h01 : ValidNext r0 r1)
    (h1nt : r1.terminated = false) (hab : norm3 r0.u1 ≤ norm3 r0.w) :
    2 * norm3 r0.w < norm3 r0.u2 := by
  obtain ⟨_, hu2⟩ := h01.branch1_eq hab
  have hlt : norm3 r1.w < norm3 r0.w := by
    have h := nonterminal_short h1nt
    rwa [hu2] at h
  obtain ⟨y1, y3, hk, hw⟩ := next_w_y3_ge2 h01 hlt
  have hproj := proj_lower_bound r0.ha_pos r0.hac r0.hg12 r0.hg13 r0.hg23 r0.hdiag (y1 := y1) hk
  rw [← hw] at hproj
  exact branch1_drop r0.ha_pos hab hk hproj hlt

private theorem weighted_second {r0 r1 : IterRec} (h01 : ValidNext r0 r1)
    (h1nt : r1.terminated = false) (hab : norm3 r0.u1 ≤ norm3 r0.w) :
    69 * traceWeight r1 ≤ 53 * traceWeight r0 := by
  have hd := second_insert_drop h01 h1nt hab
  obtain ⟨hu1, hu2⟩ := h01.branch1_eq hab
  unfold traceWeight
  rw [hu1, hu2]
  have hpos := r0.ha_pos
  omega

private theorem weighted_first {r0 r1 : IterRec} (h01 : ValidNext r0 r1)
    (hab : norm3 r0.w < norm3 r0.u1) (hlt : norm3 r1.w < norm3 r0.w) :
    69 * traceWeight r1 ≤ 53 * traceWeight r0 := by
  obtain ⟨y1, y3, hk, hw⟩ := next_w_y3_ge2 h01 hlt
  have hproj := proj_lower_bound r0.ha_pos r0.hac r0.hg12 r0.hg13 r0.hg23 r0.hdiag (y1 := y1) hk
  rw [← hw] at hproj
  have hd := branch_first_sharper r0.ha_pos r0.hac hk hproj hlt
  have ha := h01.u1_le
  have hb := h01.u2_le
  rw [min_eq_right hab.le] at ha
  rw [max_eq_left hab.le] at hb
  have hc := r0.hac
  unfold traceWeight
  omega

/-- If the previous insertion was first but the next CVP cannot shorten
that inserted vector, the next insertion is second. Charge two visits to
one halving of the weighted potential. -/
private theorem weighted_pair {r0 r1 r2 : IterRec} (h01 : ValidNext r0 r1)
    (h12 : ValidNext r1 r2) (h2nt : r2.terminated = false)
    (hab : norm3 r0.w < norm3 r0.u1) (hlt : norm3 r0.w ≤ norm3 r1.w) :
    2 * traceWeight r2 ≤ traceWeight r0 := by
  have ha1 := h01.u1_le
  have hb1 := h01.u2_le
  rw [min_eq_right hab.le] at ha1
  rw [max_eq_left hab.le] at hb1
  have hab1 : norm3 r1.u1 ≤ norm3 r1.w := ha1.trans hlt
  have hd := second_insert_drop h12 h2nt hab1
  obtain ⟨_, hb2⟩ := h12.branch1_eq hab1
  have ha2 := r2.hac
  rw [hb2] at ha2
  have h0 := r0.hac
  unfold traceWeight
  rw [hb2]
  omega

private theorem chain_head {r0 r1 : IterRec} {tl : List IterRec}
    (h : ValidChain (r0 :: r1 :: tl)) : ValidNext r0 r1 := by
  cases h
  assumption

private theorem chain_tail {r0 r1 : IterRec} {tl : List IterRec}
    (h : ValidChain (r0 :: r1 :: tl)) : ValidChain (r1 :: tl) := by
  cases h
  assumption

private theorem weight_extend {a b : Int} {n d : Nat}
    (hdrop : (69 : Int)^d * b ≤ (53 : Int)^d * a)
    (hrec : 33 * (69 : Int)^n ≤ b * (53 : Int)^n) :
    33 * (69 : Int)^(n+d) ≤ a * (53 : Int)^(n+d) := by
  rw [pow_add, pow_add]
  have h1 := mul_le_mul_of_nonneg_right hrec (pow_nonneg (by decide : (0 : Int) ≤ 69) d)
  have h2 := mul_le_mul_of_nonneg_right hdrop (pow_nonneg (by decide : (0 : Int) ≤ 53) n)
  nlinarith only [h1, h2]

/-- At most three tail visits need no contraction. At every earlier visit
one step contracts by 53/69, or two steps contract by 1/2 < (53/69)^2. -/
private theorem chain_weighted (r : IterRec) (tl : List IterRec)
    (h : ValidChain (r :: tl)) :
    33 * (69 : Int)^((r :: tl).length-3) ≤ traceWeight r * (53 : Int)^((r :: tl).length-3) := by
  cases tl with
  | nil => simpa using traceWeight_min r
  | cons r1 tl1 =>
    cases tl1 with
    | nil => simpa using traceWeight_min r
    | cons r2 tl2 =>
      cases tl2 with
      | nil => simpa using traceWeight_min r
      | cons r3 tl3 =>
        have h01 := chain_head h
        have hr1 := chain_tail h
        have h12 := chain_head hr1
        have hr2 := chain_tail hr1
        have h23 := chain_head hr2
        by_cases hab : norm3 r.u1 ≤ norm3 r.w
        · have hs := weighted_second h01 h12.not_term hab
          have hh := chain_weighted r1 (r2 :: r3 :: tl3) hr1
          have hlen : (r :: r1 :: r2 :: r3 :: tl3).length - 3 =
              (r1 :: r2 :: r3 :: tl3).length - 3 + 1 := by simp
          rw [hlen]
          exact weight_extend (d := 1) (by simpa using hs) hh
        · have hab' : norm3 r.w < norm3 r.u1 := lt_of_not_ge hab
          by_cases hlt : norm3 r1.w < norm3 r.w
          · have hs := weighted_first h01 hab' hlt
            have hh := chain_weighted r1 (r2 :: r3 :: tl3) hr1
            have hlen : (r :: r1 :: r2 :: r3 :: tl3).length - 3 =
                (r1 :: r2 :: r3 :: tl3).length - 3 + 1 := by simp
            rw [hlen]
            exact weight_extend (d := 1) (by simpa using hs) hh
          · have hs := weighted_pair h01 h12 h23.not_term hab' (le_of_not_gt hlt)
            have hpos := traceWeight_min r
            have hh := chain_weighted r2 (r3 :: tl3) hr2
            cases tl3 with
            | nil =>
              have hs' : 69 * traceWeight r2 ≤ 53 * traceWeight r := by omega
              simpa using weight_extend (n := 0) (d := 1) (by simpa using hs') hh
            | cons r4 tl4 =>
              have hlen : (r :: r1 :: r2 :: r3 :: r4 :: tl4).length - 3 =
                  (r2 :: r3 :: r4 :: tl4).length - 3 + 2 := by simp
              have hs' : (69 : Int)^2 * traceWeight r2 ≤ (53 : Int)^2 * traceWeight r := by
                norm_num; omega
              rw [hlen]
              exact weight_extend (d := 2) hs' hh
termination_by tl.length

private theorem pow_weighted_bad : (69 : Int)^94 > M0_max * (53 : Int)^94 := by decide

/-- Strictly stronger outer count than the evaluated 119 bound. -/
theorem chain_len_le_96 {r0 : IterRec} {tl : List IterRec} (h : ValidChain (r0 :: tl))
    (h0 : norm3 r0.u2 ≤ M0_max) : (r0 :: tl).length ≤ 96 := by
  have hpot := chain_weighted r0 tl h
  let n := (r0 :: tl).length - 3
  have hn : (69 : Int)^n ≤ M0_max * (53 : Int)^n := by
    have hW : traceWeight r0 ≤ 33 * M0_max := by
      unfold traceWeight; have h12 := r0.hac; omega
    have hmul := mul_le_mul_of_nonneg_right hW (pow_nonneg (by decide : (0 : Int) ≤ 53) n)
    change 33 * (69 : Int)^n ≤ traceWeight r0 * (53 : Int)^n at hpot
    nlinarith only [hpot, hmul]
  by_contra hgt
  have h94 : 94 ≤ n := by
    dsimp [n]
    simp only [List.length_cons] at hgt ⊢
    omega
  let e := n - 94
  have hne : n = 94 + e := by omega
  have he : (53 : Int)^e ≤ (69 : Int)^e := pow_le_pow_left₀ (by decide) (by decide) _
  have hp : (0 : Int) < (53 : Int)^e := pow_pos (by decide) _
  have h1 := mul_lt_mul_of_pos_right pow_weighted_bad hp
  have h2 := mul_le_mul_of_nonneg_left he (pow_nonneg (by decide : (0 : Int) ≤ 69) 94)
  rw [hne, pow_add, pow_add] at hn
  nlinarith only [h1, h2, hn]


/-! Global two-phase bound, adapted from Nguyen--Stehlé §6.
The product of the two squared prefix lengths contracts before the first
weak visit. Thereafter use determinant preservation and simultaneous local
contractions of the product and larger norm for an explicit constant tail. -/

private def traceProduct (r : IterRec) : Int := norm3 r.u1 * norm3 r.u2
private def traceDet (r : IterRec) : Int := det3 r.u1 r.u2 r.w ^ 2

private theorem traceProduct_pos (r : IterRec) : 1 ≤ traceProduct r := by
  unfold traceProduct
  exact mul_pos r.ha_pos (r.ha_pos.trans_le r.hac)

private theorem trace_det_next {r s : IterRec} (h : ValidNext r s) :
    traceDet s = traceDet r := by
  obtain ⟨x, y, hw⟩ := h.w_comb
  unfold traceDet
  rw [hw, det3_add_comb3, h.span.det3_sq_eq, det3_swap23, neg_sq]

private theorem trace_det_upper (r : IterRec) :
    traceDet r ≤ traceProduct r * norm3 r.w := by
  let u := r.u1
  let v := r.u2
  let z : Vec3 := (u.2.1 * v.2.2 - u.2.2 * v.2.1,
    u.2.2 * v.1 - u.1 * v.2.2,
    u.1 * v.2.1 - u.2.1 * v.1)
  have hd : det3 r.u1 r.u2 r.w = dot3 z r.w := by
    simp only [u, v, z, det3, dot3]; ring
  have hz : norm3 z = norm3 r.u1 * norm3 r.u2 - dot3 r.u1 r.u2 ^ 2 := by
    simp only [u, v, z, norm3, dot3]; ring
  unfold traceDet traceProduct
  rw [hd]
  calc
    _ ≤ norm3 z * norm3 r.w := cauchy_schwarz3 z r.w
    _ ≤ norm3 r.u1 * norm3 r.u2 * norm3 r.w := by
      rw [hz]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (dot3 r.u1 r.u2)]) (norm3_nonneg _)

/-- Weak visit: the emitted vector retains ≥121/240 of the larger squared
prefix norm. Reuse the scalar Hermite inequality with the larger norm in
place of the emitted norm, then correct the Gram determinant linearly. -/
private theorem weak_det_lower (r : IterRec)
    (hnt : r.terminated = false) (hweak : 121 * norm3 r.u2 ≤ 240 * norm3 r.w) :
    traceProduct r * norm3 r.u2 ≤ 240 * traceDet r := by
  have hb := nonterminal_short hnt
  have hc : 0 ≤ norm3 r.u2 := r.ha_pos.le.trans r.hac
  have hg := hermite3d_bound r.ha_pos r.hac (le_refl (norm3 r.u2))
    r.hg12 r.hg13 r.hg23 r.hdiag
  have hsq := mul_nonneg (show 0 ≤ norm3 r.u2 - norm3 r.w by omega) (sq_nonneg (dot3 r.u1 r.u2))
  have hmul := mul_nonneg (mul_nonneg r.ha_pos.le hc)
    (show 0 ≤ 240 * norm3 r.w - 121 * norm3 r.u2 by omega)
  unfold traceDet traceProduct
  rw [det3_sq_eq_gram, dot3_comm r.u2 r.w, dot3_comm r.u1 r.w]
  nlinarith only [hg, hsq, hmul]

private theorem trace_product_next {r s : IterRec} (h : ValidNext r s) :
    traceProduct s ≤ norm3 r.u1 * norm3 r.w := by
  have hb := norm3_nonneg r.w
  have ha := h.u1_le
  have hc := h.u2_le
  unfold traceProduct
  by_cases hab : norm3 r.u1 ≤ norm3 r.w
  · rw [min_eq_left hab] at ha
    rw [max_eq_right hab] at hc
    exact mul_le_mul ha hc (norm3_nonneg _) r.ha_pos.le
  · rw [min_eq_right (le_of_not_ge hab)] at ha
    rw [max_eq_left (le_of_not_ge hab)] at hc
    calc
      _ ≤ norm3 r.w * norm3 r.u1 := mul_le_mul ha hc (norm3_nonneg _) hb
      _ = _ := mul_comm _ _

private theorem trace_product_mono {r s : IterRec} (h : ValidNext r s) :
    traceProduct s ≤ traceProduct r := by
  unfold traceProduct at ⊢
  exact (trace_product_next h).trans (mul_le_mul_of_nonneg_left (nonterminal_short h.not_term).le r.ha_pos.le)

/-- Every two visits with a nonterminal successor more than halve the
product of squared prefix lengths. -/
private theorem two_step_product {r s t : IterRec} (hrs : ValidNext r s)
    (hst : ValidNext s t) (ht : t.terminated = false) : 2 * traceProduct t < traceProduct r := by
  have hp1 := trace_product_next hrs
  have hp2 := trace_product_next hst
  have hmono := trace_product_mono hst
  unfold traceProduct at hp1 hp2 hmono ⊢
  have hbw := nonterminal_short hrs.not_term
  have ha1 := hrs.u1_le
  have hc1 := hrs.u2_le
  have hbpos : 0 < norm3 r.w := s.ha_pos.trans_le (ha1.trans (min_le_right _ _))
  by_cases hab : norm3 r.u1 ≤ norm3 r.w
  · have hd := second_insert_drop hrs hst.not_term hab
    have hm := mul_lt_mul_of_pos_left hd r.ha_pos
    nlinarith only [hp1, hmono, hm]
  · have hab' : norm3 r.w < norm3 r.u1 := lt_of_not_ge hab
    rw [min_eq_right hab'.le] at ha1
    rw [max_eq_left hab'.le] at hc1
    by_cases hlt : norm3 s.w < norm3 r.w
    · obtain ⟨y1, y3, hk, hw⟩ := next_w_y3_ge2 hrs hlt
      have hproj := proj_lower_bound r.ha_pos r.hac r.hg12 r.hg13 r.hg23 r.hdiag (y1 := y1) hk
      rw [← hw] at hproj
      have hd := branch_first_sharper r.ha_pos r.hac hk hproj hlt
      have hp := mul_le_mul ha1 hlt.le (norm3_nonneg _) hbpos.le
      have hsq : 2 * norm3 r.w ^ 2 ≤ norm3 r.u1 * norm3 r.u2 := by
        by_cases hhalf : 2 * norm3 r.w ≤ norm3 r.u2
        · have hm1 := mul_le_mul_of_nonneg_right hhalf hbpos.le
          have hm2 := mul_le_mul_of_nonneg_right hab'.le (norm3_nonneg r.u2)
          nlinarith only [hm1, hm2]
        · have hm1 := mul_lt_mul_of_pos_right hd (r.ha_pos.trans_le r.hac)
          have hm2 := mul_nonneg (show 0 ≤ norm3 r.u2 - norm3 r.w by omega)
            (show 0 ≤ 2 * norm3 r.w - norm3 r.u2 by omega)
          nlinarith only [hm1, hm2]
      have hpstrict := mul_lt_mul_of_pos_left hlt hbpos
      have hp' := mul_le_mul_of_nonneg_right ha1 (norm3_nonneg s.w)
      nlinarith only [hp2, hp', hpstrict, hsq]
    · have hbs : norm3 s.u1 ≤ norm3 s.w := ha1.trans (le_of_not_gt hlt)
      have hd := second_insert_drop hst ht hbs
      have hm1 := mul_le_mul_of_nonneg_right ha1 (norm3_nonneg s.w)
      have hm2 := mul_lt_mul_of_pos_left (hd.trans_le hc1) hbpos
      have hm3 := mul_le_mul_of_nonneg_left hbw.le r.ha_pos.le
      nlinarith only [hp2, hm1, hm2, hm3]

private theorem trace_det_at {r : IterRec} {tl : List IterRec} (h : ValidChain (r :: tl))
    (i : Nat) (hi : i < (r :: tl).length) : traceDet ((r :: tl)[i]'hi) = traceDet r := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hp : i < (r :: tl).length := by omega
    have hs := chain_validNext_at h (i := i) hi
    exact (trace_det_next hs).trans (ih hp)

/-- Simultaneous contractions of the larger squared norm and the prefix
product over two nonterminal visits. -/
private theorem global_drop_at {r : IterRec} {tl : List IterRec} (h : ValidChain (r :: tl))
    (i : Nat) (hi : i + 3 < (r :: tl).length) :
    3 * norm3 ((r :: tl)[i+2]'(by omega)).u2 < 2 * norm3 ((r :: tl)[i]'(by omega)).u2 ∧
    2 * traceProduct ((r :: tl)[i+2]'(by omega)) < traceProduct ((r :: tl)[i]'(by omega)) := by
  have h01 := chain_validNext_at h (i := i) (by omega)
  have h12 := chain_validNext_at h (i := i+1) (by omega)
  have hnt := chain_not_term_of_lt h (i := i+2) (by omega)
  exact ⟨two_step_drop h01 h12 hnt, two_step_product h01 h12 hnt⟩

/-- At the first weak visit the determinant is at least 1/240 of the
upper bound P*c. Five more two-visit contractions would reduce P*c by
3^5=243, which contradicts preservation of the determinant. -/
private theorem weak_tail_le_11 {r : IterRec} {tl : List IterRec} (h : ValidChain (r :: tl))
    (hweak : 121 * norm3 r.u2 ≤ 240 * norm3 r.w) : (r :: tl).length ≤ 11 := by
  by_contra hn
  have hlen : 12 ≤ (r :: tl).length := by omega
  let l := r :: tl
  have hlen' : 12 ≤ l.length := hlen
  have hweakdet := weak_det_lower r (show r.terminated = false from chain_not_term_of_lt h (i := 0) (by omega)) hweak
  have h0 := global_drop_at h 0 (by omega)
  have h2 := global_drop_at h 2 (by omega)
  have h4 := global_drop_at h 4 (by omega)
  have h6 := global_drop_at h 6 (by omega)
  have h8 := global_drop_at h 8 (by omega)
  change 3 * norm3 (l[2]'(by omega)).u2 < 2 * norm3 r.u2 ∧ 2 * traceProduct (l[2]'(by omega)) < traceProduct r at h0
  change 3 * norm3 (l[4]'(by omega)).u2 < 2 * norm3 (l[2]'(by omega)).u2 ∧ 2 * traceProduct (l[4]'(by omega)) < traceProduct (l[2]'(by omega)) at h2
  change 3 * norm3 (l[6]'(by omega)).u2 < 2 * norm3 (l[4]'(by omega)).u2 ∧ 2 * traceProduct (l[6]'(by omega)) < traceProduct (l[4]'(by omega)) at h4
  change 3 * norm3 (l[8]'(by omega)).u2 < 2 * norm3 (l[6]'(by omega)).u2 ∧ 2 * traceProduct (l[8]'(by omega)) < traceProduct (l[6]'(by omega)) at h6
  let z := l[10]'(by omega)
  change 3 * norm3 z.u2 < 2 * norm3 (l[8]'(by omega)).u2 ∧ 2 * traceProduct z < traceProduct (l[8]'(by omega)) at h8
  have hc : 243 * norm3 z.u2 ≤ 32 * norm3 r.u2 := by omega
  have hp : 32 * traceProduct z ≤ traceProduct r := by omega
  have hzd : traceDet z = traceDet r := trace_det_at h 10 (by omega)
  have hznt : z.terminated = false := chain_not_term_of_lt h (i := 10) (by omega)
  have hzup := trace_det_upper z
  have hzb := nonterminal_short hznt
  have hPz := traceProduct_pos z
  have hPr := traceProduct_pos r
  have hmul := mul_le_mul hp hc (show 0 ≤ 243 * norm3 z.u2 by have := norm3_nonneg z.u2; omega) (by omega)
  have hupper : traceDet r ≤ traceProduct z * norm3 z.u2 := by
    rw [← hzd]
    exact hzup.trans (mul_le_mul_of_nonneg_left hzb.le (by omega))
  have hpos := mul_pos (show 0 < traceProduct r by omega) (r.ha_pos.trans_le r.hac)
  nlinarith only [hweakdet, hupper, hmul, hpos]

/-- Any chain of ≥11 visits starts with product ≥63: apply four strict
halvings, and the ninth visit has at least one successor, so its prefix
squared norms have product at least 3. -/
private theorem product_min_of_tail {r : IterRec} {tl : List IterRec} (h : ValidChain (r :: tl))
    (hlen : 11 ≤ (r :: tl).length) : 63 ≤ traceProduct r := by
  let l := r :: tl
  have hlen' : 11 ≤ l.length := hlen
  have h0 := (global_drop_at h 0 (by omega)).2
  have h2 := (global_drop_at h 2 (by omega)).2
  have h4 := (global_drop_at h 4 (by omega)).2
  have h6 := (global_drop_at h 6 (by omega)).2
  change 2 * traceProduct (l[2]'(by omega)) < traceProduct r at h0
  change 2 * traceProduct (l[4]'(by omega)) < traceProduct (l[2]'(by omega)) at h2
  change 2 * traceProduct (l[6]'(by omega)) < traceProduct (l[4]'(by omega)) at h4
  let z := l[8]'(by omega)
  change 2 * traceProduct z < traceProduct (l[6]'(by omega)) at h6
  have hn := chain_validNext_at h (i := 8) (by omega)
  have hnt := nonterminal_short hn.not_term
  have hpos := ((r :: tl)[9]'(by omega)).ha_pos
  have hm := hn.u1_le.trans (min_le_right _ _)
  change norm3 z.w < norm3 z.u2 at hnt
  change norm3 ((r :: tl)[9]'(by omega)).u1 ≤ norm3 z.w at hm
  have hP : 3 ≤ traceProduct z := by
    unfold traceProduct
    have ha := z.ha_pos
    have hzord := z.hac
    by_cases hab : norm3 z.u1 ≤ norm3 z.w
    · have hnt9 := chain_not_term_of_lt h (i := 9) (by omega)
      have hd := second_insert_drop hn hnt9 hab
      change 2 * norm3 z.w < norm3 z.u2 at hd
      have hc : 3 ≤ norm3 z.u2 := by omega
      nlinarith [mul_nonneg (show 0 ≤ norm3 z.u1 - 1 by omega) (show 0 ≤ norm3 z.u2 by omega)]
    · have ha2 : 2 ≤ norm3 z.u1 := by omega
      have hc2 : 2 ≤ norm3 z.u2 := by omega
      nlinarith [mul_nonneg (show 0 ≤ norm3 z.u1 - 2 by omega) (show 0 ≤ norm3 z.u2 - 2 by omega)]
  omega

private theorem strong_product {r s : IterRec} (h : ValidNext r s)
    (hstrong : 240 * norm3 r.w ≤ 121 * norm3 r.u2) :
    240 * traceProduct s ≤ 121 * traceProduct r := by
  have hp := trace_product_next h
  have hm := mul_le_mul_of_nonneg_left hstrong r.ha_pos.le
  unfold traceProduct at hp ⊢
  nlinarith only [hp, hm]

/-- Before the last 11 visits every visit is strong. The last 11 visits
also require a nontrivial initial product of at least 63. -/
private theorem chain_global (r : IterRec) (tl : List IterRec) (h : ValidChain (r :: tl))
    (hl : 11 ≤ (r :: tl).length) :
    63 * (240 : Int)^((r :: tl).length - 11) ≤ traceProduct r * (121 : Int)^((r :: tl).length - 11) := by
  by_cases hshort : (r :: tl).length ≤ 11
  · have hh : (r :: tl).length - 11 = 0 := by omega
    rw [hh]; simpa using product_min_of_tail h hl
  · cases tl with
    | nil => simp at hshort
    | cons s ts =>
      have hn := chain_head h
      have ht := chain_tail h
      have hstrong : 240 * norm3 r.w ≤ 121 * norm3 r.u2 := by
        by_contra hbad
        have hh := weak_tail_le_11 h (by omega)
        exact hshort hh
      have hrec := chain_global s ts ht (by simp only [List.length_cons] at hshort ⊢; omega)
      have hdrop := strong_product hn hstrong
      have hlen : (r :: s :: ts).length - 11 = (s :: ts).length - 11 + 1 := by
        simp only [List.length_cons] at hshort ⊢
        omega
      rw [hlen, pow_succ, pow_succ]
      have h1 := mul_le_mul_of_nonneg_right hrec (show (0 : Int) ≤ 240 by decide)
      have h2 := mul_le_mul_of_nonneg_right hdrop (pow_nonneg (by decide : (0 : Int) ≤ 121) ((s :: ts).length - 11))
      nlinarith only [h1, h2]
termination_by tl.length

private theorem pow_global_bad : 63 * (240 : Int)^66 > M0_max^2 * (121 : Int)^66 := by decide

/-- Explicit global two-phase bound: at most 65 visits before the final 11. -/
theorem chain_len_le_76 {r : IterRec} {tl : List IterRec} (h : ValidChain (r :: tl))
    (h0 : norm3 r.u2 ≤ M0_max) : (r :: tl).length ≤ 76 := by
  by_contra hgt
  have hl : 11 ≤ (r :: tl).length := by omega
  have hpot := chain_global r tl h hl
  let n := (r :: tl).length - 11
  have hP : traceProduct r ≤ M0_max^2 := by
    unfold traceProduct
    have hh := mul_le_mul (r.hac.trans h0) h0 (norm3_nonneg _) (show 0 ≤ M0_max from r.ha_pos.le.trans (r.hac.trans h0))
    nlinarith only [hh]
  have hmul := mul_le_mul_of_nonneg_right hP (pow_nonneg (by decide : (0 : Int) ≤ 121) n)
  change 63 * (240 : Int)^n ≤ traceProduct r * (121 : Int)^n at hpot
  have hn : 63 * (240 : Int)^n ≤ M0_max^2 * (121 : Int)^n := hpot.trans hmul
  have h66 : 66 ≤ n := by
    dsimp [n]
    simp only [List.length_cons] at hgt ⊢
    omega
  let e := n - 66
  have hne : n = 66 + e := by omega
  have he : (121 : Int)^e ≤ (240 : Int)^e := pow_le_pow_left₀ (by decide) (by decide) _
  have hp : (0 : Int) < (121 : Int)^e := pow_pos (by decide) _
  have h1 := mul_lt_mul_of_pos_right pow_global_bad hp
  have h2 := mul_le_mul_of_nonneg_left he (show 0 ≤ 63 * (240 : Int)^66 by decide)
  rw [hne, pow_add, pow_add] at hn
  nlinarith only [h1, h2, hn]


def sumKS (l : List IterRec) : Nat := (l.map (·.kS)).sum
def sumG (l : List IterRec) : Nat := (l.map (·.G)).sum
def sumDTel (l : List IterRec) : Nat := (l.map (·.dTel)).sum
def sumP (l : List IterRec) : Nat := (l.map (·.P)).sum
def sumSteps (l : List IterRec) : Nat := (l.map (·.steps)).sum
def sumCycles (l : List IterRec) : Nat := (l.map (·.cycles)).sum

private theorem chain_pow3_tail {l : List IterRec} (h : ValidChain l) :
    ∀ (r : IterRec) (tl : List IterRec), l = r :: tl →
      (3 : Int) ^ sumKS tl * norm3 (l.getLast (chain_nonempty h)).u1 ≤ norm3 r.u1 := by
  induction h with
  | single r0 _ =>
    intro r tl heq
    injection heq with hr htl
    subst hr htl; simp [sumKS]
  | cons r0 r1 tl0 hnext hrest ih =>
    intro r tl heq
    injection heq with hr htl
    subst hr htl
    have hrec := ih r1 tl0 rfl
    have hlast : (r0 :: r1 :: tl0).getLast (by simp) = (r1 :: tl0).getLast (by simp) :=
      List.getLast_cons (List.cons_ne_nil r1 tl0)
    rw [hlast]
    have hsum : sumKS (r1 :: tl0) = r1.kS + sumKS tl0 := rfl
    rw [hsum, pow_add]
    have h3pos : (0 : Int) ≤ (3 : Int) ^ r1.kS := pow_nonneg (by norm_num) _
    calc (3 : Int) ^ r1.kS * (3 : Int) ^ sumKS tl0 * norm3 ((r1 :: tl0).getLast (by simp)).u1
        = (3 : Int) ^ r1.kS * ((3 : Int) ^ sumKS tl0 * norm3 ((r1 :: tl0).getLast (by simp)).u1) := by ring
      _ ≤ (3 : Int) ^ r1.kS * norm3 r1.u1 := mul_le_mul_of_nonneg_left hrec h3pos
      _ ≤ norm3 r0.u1 := hnext.kS_drop

private theorem chain_pow16_tail {l : List IterRec} (h : ValidChain l) :
    ∀ (r : IterRec) (tl : List IterRec), l = r :: tl →
      (16 : Int) ^ sumDTel tl * norm3 (l.getLast (chain_nonempty h)).u2 ≤ norm3 r.u2 := by
  induction h with
  | single r0 _ =>
    intro r tl heq
    injection heq with hr htl
    subst hr htl; simp [sumDTel]
  | cons r0 r1 tl0 hnext hrest ih =>
    intro r tl heq
    injection heq with hr htl
    subst hr htl
    have hrec := ih r1 tl0 rfl
    have hlast : (r0 :: r1 :: tl0).getLast (by simp) = (r1 :: tl0).getLast (by simp) :=
      List.getLast_cons (List.cons_ne_nil r1 tl0)
    rw [hlast]
    have hsum : sumDTel (r1 :: tl0) = r1.dTel + sumDTel tl0 := rfl
    rw [hsum, pow_add]
    have h16pos : (0 : Int) ≤ (16 : Int) ^ r1.dTel := pow_nonneg (by norm_num) _
    calc (16 : Int) ^ r1.dTel * (16 : Int) ^ sumDTel tl0 * norm3 ((r1 :: tl0).getLast (by simp)).u2
        = (16 : Int) ^ r1.dTel * ((16 : Int) ^ sumDTel tl0 * norm3 ((r1 :: tl0).getLast (by simp)).u2) := by ring
      _ ≤ (16 : Int) ^ r1.dTel * norm3 r1.u2 := mul_le_mul_of_nonneg_left hrec h16pos
      _ ≤ norm3 r0.u2 := hnext.dTel_drop

private theorem chain_sumG_tail {l : List IterRec} (h : ValidChain l) :
    ∀ (r : IterRec) (tl : List IterRec), l = r :: tl →
      sumG tl ≤ tl.length + sumKS tl := by
  induction h with
  | single r0 _ =>
    intro r tl heq; injection heq with hr htl; subst hr htl; simp [sumG, sumKS]
  | cons r0 r1 tl0 hnext _ ih =>
    intro r tl heq; injection heq with hr htl; subst hr htl
    have hrec := ih r1 tl0 rfl
    have hG1 := hnext.G_le
    simp only [sumG, sumKS, List.map_cons, List.sum_cons, List.length_cons] at hrec ⊢
    omega

private theorem list_sumP_bound : ∀ (l : List IterRec),
    sumP l ≤ 6 * l.length + 2 * sumDTel l
  | [] => by simp [sumP, sumDTel]
  | r :: tl => by
    have ih := list_sumP_bound tl
    have hr := r.hP_le
    simp only [sumP, sumDTel, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private theorem list_sumSteps_le_cycles : ∀ (l : List IterRec),
    sumSteps l ≤ sumCycles l
  | [] => by simp [sumSteps, sumCycles]
  | r :: tl => by
    have ih := list_sumSteps_le_cycles tl
    have hr := r.hst_le
    simp only [sumSteps, sumCycles, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem list_sumCycles_bound : ∀ (l : List IterRec),
    sumCycles l ≤ 139 * l.length + 53 * sumG l + 41 * sumP l
  | [] => by simp [sumCycles, sumG, sumP]
  | r :: tl => by
    have ih := list_sumCycles_bound tl
    have hr := r.hcyc_le
    simp only [sumCycles, sumG, sumP, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private theorem nat_lt_of_pow_lt {b k e : Nat} (hb : 2 ≤ b) (h : (b : Int) ^ k < (b : Int) ^ e) :
    k < e := by
  by_contra hge
  have hle : e ≤ k := not_lt.mp hge
  have hpow : (b : Int) ^ e ≤ (b : Int) ^ k := pow_le_pow_right₀ (by omega) hle
  linarith

theorem chain_budget_bounds {r0 : IterRec} {tl : List IterRec} (h : ValidChain (r0 :: tl))
    (hr0_u2 : norm3 r0.u2 ≤ M0_max)
    (hr0_kS : (3 : Int) ^ r0.kS * norm3 r0.u1 ≤ M0_max)
    (hr0_G : r0.G ≤ 2 + r0.kS)
    (hr0_dTel : (16 : Int) ^ r0.dTel * norm3 r0.u2 ≤ M0_max) :
    sumSteps (r0 :: tl) ≤ sumCycles (r0 :: tl) ∧ sumCycles (r0 :: tl) ≤ 35163 := by
  set l := r0 :: tl
  have hlen : l.length ≤ 76 := chain_len_le_76 h hr0_u2
  have hlast_pos1 : 1 ≤ norm3 (l.getLast (chain_nonempty h)).u1 :=
    (l.getLast (chain_nonempty h)).ha_pos
  have hlast_pos2 : 1 ≤ norm3 (l.getLast (chain_nonempty h)).u2 :=
    lt_of_lt_of_le (l.getLast (chain_nonempty h)).ha_pos (l.getLast (chain_nonempty h)).hac
  have h3_tail := chain_pow3_tail h r0 tl rfl
  have h3_all : (3 : Int) ^ sumKS l < 3 ^ 23 := by
    have h3pos : (0 : Int) ≤ (3 : Int) ^ r0.kS := pow_nonneg (by norm_num) _
    have hsum : sumKS l = r0.kS + sumKS tl := rfl
    have hmul : (3 : Int) ^ sumKS l ≤ M0_max := by
      calc (3 : Int) ^ sumKS l
          ≤ (3 : Int) ^ sumKS l * norm3 (l.getLast (chain_nonempty h)).u1 := by
            nlinarith [pow_nonneg (by norm_num : (0 : Int) ≤ 3) (sumKS l)]
        _ = (3 : Int) ^ r0.kS * ((3 : Int) ^ sumKS tl * norm3 (l.getLast (chain_nonempty h)).u1) := by
            rw [hsum, pow_add]; ring
        _ ≤ (3 : Int) ^ r0.kS * norm3 r0.u1 := mul_le_mul_of_nonneg_left h3_tail h3pos
        _ ≤ M0_max := hr0_kS
    exact lt_of_le_of_lt hmul pow3_23_gt_M0
  have hsumKS_le : sumKS l ≤ 22 := by
    have := nat_lt_of_pow_lt (b := 3) (by decide) h3_all; omega
  have hG_tail := chain_sumG_tail h r0 tl rfl
  have hsumG_le : sumG l ≤ 99 := by
    have h1 : sumG l = r0.G + sumG tl := rfl
    have h2 : sumKS l = r0.kS + sumKS tl := rfl
    have h3 : l.length = tl.length + 1 := rfl
    omega
  have h16_tail := chain_pow16_tail h r0 tl rfl
  have h16_all : (16 : Int) ^ sumDTel l < 16 ^ 9 := by
    have h16pos : (0 : Int) ≤ (16 : Int) ^ r0.dTel := pow_nonneg (by norm_num) _
    have hsum : sumDTel l = r0.dTel + sumDTel tl := rfl
    have hmul : (16 : Int) ^ sumDTel l ≤ M0_max := by
      calc (16 : Int) ^ sumDTel l
          ≤ (16 : Int) ^ sumDTel l * norm3 (l.getLast (chain_nonempty h)).u2 := by
            nlinarith [pow_nonneg (by norm_num : (0 : Int) ≤ 16) (sumDTel l)]
        _ = (16 : Int) ^ r0.dTel * ((16 : Int) ^ sumDTel tl * norm3 (l.getLast (chain_nonempty h)).u2) := by
            rw [hsum, pow_add]; ring
        _ ≤ (16 : Int) ^ r0.dTel * norm3 r0.u2 := mul_le_mul_of_nonneg_left h16_tail h16pos
        _ ≤ M0_max := hr0_dTel
    exact lt_of_le_of_lt hmul pow16_9_gt_M0
  have hsumD_le : sumDTel l ≤ 8 := by
    have := nat_lt_of_pow_lt (b := 16) (by decide) h16_all; omega
  have hsumP_le : sumP l ≤ 472 := by
    have := list_sumP_bound l; omega
  have hcyc_le : sumCycles l ≤ 35163 := by
    have := list_sumCycles_bound l; omega
  exact ⟨list_sumSteps_le_cycles l, hcyc_le⟩

/-! ## Unrolling the Outer Loop (`index 28 → index 133`) -/

private theorem outer_iter_spec {regions : MemoryRegions} {s : State} {a1 : Word}
    {B : Basis 3} {v1 v2 v3 : Vec3} {mem : Word → Word} (preRed : Bool)
    (hframe : BasisFrame s (pcAt 28) a1 v1 v2 v3 (norm3 v1) (norm3 v2) (norm3 v3) mem)
    (hlat1 : InLat3 B v1) (hlat2 : InLat3 B v2) (hlat3 : InLat3 B v3)
    (hdet : det3 v1 v2 v3 ^ 2 = B.det ^ 2) (hBdet : B.det ≠ 0)
    (hn1_le : norm3 v1 ≤ M0_max) (hn2_le : norm3 v2 ≤ M0_max) (hn3_le : norm3 v3 ≤ M0_max)
    (hpre : preRed = true → 2 * |dot3 v1 v2| ≤ max (norm3 v1) (norm3 v2)) :
    ∃ (s' : State) (r : IterRec),
      GuardedRuns regions s s' r.steps r.cycles ∧
      SameSpan2 v1 v2 r.u1 r.u2 ∧
      (∃ x1 x2 : Int, r.w = vadd v3 (vadd (vsmul x1 r.u1) (vsmul x2 r.u2))) ∧
      InLat3 B r.u1 ∧ InLat3 B r.u2 ∧ InLat3 B r.w ∧
      det3 r.u1 r.u2 r.w ^ 2 = B.det ^ 2 ∧
      norm3 r.u1 ≤ min (norm3 v1) (norm3 v2) ∧
      norm3 r.u2 ≤ max (norm3 v1) (norm3 v2) ∧
      norm3 r.w ≤ norm3 v3 ∧
      (3 : Int) ^ r.kS * norm3 r.u1 ≤ max (norm3 v1) (norm3 v2) ∧
      (norm3 v1 ≤ norm3 v2 → 2 * |dot3 v1 v2| ≤ norm3 v1 →
        r.u1 = v1 ∧ r.u2 = v2 ∧ r.G = 0 ∧ r.kS = 0) ∧
      r.G ≤ (if preRed then 1 else 2) + r.kS ∧
      (1 ≤ r.dTel → (16 : Int) ^ r.dTel * norm3 r.u2 < norm3 v3) ∧
      (r.terminated = true →
        BasisFrame s' (pcAt 133) a1 r.u1 r.u2 r.w (norm3 r.u1) (norm3 r.u2) (norm3 r.w) mem) ∧
      (r.terminated = false →
        BasisFrame s' (pcAt 28) a1 r.u1 r.w r.u2 (norm3 r.u1) (norm3 r.w) (norm3 r.u2) mem) := by
  have hdet_ne : det3 v1 v2 v3 ≠ 0 := by
    intro h0; rw [h0] at hdet; simp at hdet; exact hBdet (sq_eq_zero_iff.mp hdet.symm)
  obtain ⟨hn1_pos, hn2_pos, _⟩ := norm3_pos_of_det3_ne_zero hdet_ne
  have hpos_span : ∀ u1 u2, SameSpan2 v1 v2 u1 u2 → 0 < norm3 u1 ∧ 0 < norm3 u2 := by
    intro u1 u2 hsp
    have hd : det3 u1 u2 v3 ≠ 0 := by
      intro h0
      have := hsp.det3_sq_eq (v3 := v3)
      rw [h0, hdet] at this; simp at this; exact hBdet (sq_eq_zero_iff.mp this.symm)
    obtain ⟨h1, h2, _⟩ := norm3_pos_of_det3_ne_zero hd
    exact ⟨h1, h2⟩
  obtain ⟨s1, r_jal, hs1_pc, hs1_ra, hs1_pres, hs1_mem⟩ :=
    lift_reg_step (by decide) (step_jal (regions := regions) (s := s) (idx := 28) (by decide)
      hframe.pc_eq rfl (show pcAt 28 + signExtend21 444 = pcAt 139 by decide))
  have hf1 : BasisFrame s1 (pcAt 139) a1 v1 v2 v3 (norm3 v1) (norm3 v2) (norm3 v3) mem :=
    hframe.of_pres hs1_pc (fun r hr => by fin_cases hr <;> exact hs1_pres _ (by decide)) hs1_mem
  obtain ⟨s2, u1, u2, G, kS, st_g, cyc_g, hr_g, hf2, hspan, hu1_pos, hu12, hu1_min, hu2_max,
          hg12, h3pow, hshort, hG_le, hstg_le, hcycg_le⟩ :=
    gauss2d_spec (regions := regions) (retIdx := 29) (by decide) hf1 hs1_ra
      hn1_pos hn2_pos hn1_le hn2_le preRed hpre hpos_span
  have hu2_le : norm3 u2 ≤ M0_max := by omega
  obtain ⟨s3, w1, c1_b1, c2_b1, P, dTel, st_b1, cyc_b1, hr_b1, hf3, hw1_eq, hnw1_le,
          hg13_1, hg23_1, hP_le, hdTel_drop, hstb1_le, hcycb1_le⟩ :=
    step_b1_spec (regions := regions) hf2 hu1_pos hu12 hu2_le hn3_le hg12
  have hnw1_M0 : norm3 w1 ≤ M0_max := hnw1_le.trans hn3_le
  obtain ⟨s4, w, c1_b2, c2_b2, st_b2, cyc_b2, hr_b2, hf4, hw_eq, hnw_le,
          hg13, hg23, hdiag_v, hcvp, hstb2_le, hcycb2_le⟩ :=
    step_b2_spec (regions := regions) hf3 hu1_pos hu12 hu2_le hnw1_M0 hg12 hg13_1 hg23_1
  have hnw_M0 : norm3 w ≤ M0_max := (hnw_le.trans hnw1_le).trans hn3_le
  have hw_comb : ∃ x1 x2 : Int, w = vadd v3 (vadd (vsmul x1 u1) (vsmul x2 u2)) := by
    refine ⟨c1_b1 + c1_b2, c2_b1 + c2_b2, ?_⟩
    rw [hw_eq, hw1_eq]; simp only [vadd, vsmul]; ext <;> ring
  obtain ⟨hlat_u1, hlat_u2⟩ := hspan.inLat3 hlat1 hlat2
  have hlat_w : InLat3 B w := by
    rcases hw_comb with ⟨x1, x2, hweq⟩
    rw [hweq]; exact inLat3_add_comb x1 x2 hlat3 hlat_u1 hlat_u2
  have hdet_w : det3 u1 u2 w ^ 2 = B.det ^ 2 := by
    rcases hw_comb with ⟨x1, x2, hweq⟩
    rw [hweq, det3_add_comb3, hspan.det3_sq_eq, hdet]
  have hdiag_alg : ∀ c1 c2 : Int, (c1 = 1 ∨ c1 = -1) → (c2 = 1 ∨ c2 = -1) →
      0 ≤ norm3 u1 + norm3 u2 + 2 * c1 * c2 * dot3 u1 u2 + 2 * c1 * dot3 w u1 + 2 * c2 * dot3 w u2 := by
    intro c1 c2 hc1 hc2
    have h := hdiag_v c1 c2 hc1 hc2
    rw [norm3_add_comb] at h
    have hc1s : c1 ^ 2 = 1 := by rcases hc1 with rfl | rfl <;> norm_num
    have hc2s : c2 ^ 2 = 1 := by rcases hc2 with rfl | rfl <;> norm_num
    rw [hc1s, hc2s] at h; linarith
  have hstepc := step_c_spec (regions := regions) hf4 hu2_le hnw_M0
  by_cases hterm : norm3 u2 ≤ norm3 w
  · simp only [hterm, ↓reduceIte] at hstepc
    obtain ⟨s', hr_c, hf'⟩ := hstepc
    let rec0 : IterRec := {
      u1 := u1, u2 := u2, w := w, G := G, kS := kS, P := P, dTel := dTel,
      steps := 1 + st_g + st_b1 + st_b2 + 1,
      cycles := 1 + cyc_g + cyc_b1 + cyc_b2 + 1,
      terminated := true,
      ha_pos := hu1_pos, hac := hu12, hg12 := hg12, hg13 := hg13, hg23 := hg23,
      hcvp := hcvp, hdiag := hdiag_alg,
      hterm_iff := by simp only [hterm],
      hP_le := hP_le, hst_le := by omega, hcyc_le := by omega }
    refine ⟨s', rec0, r_jal.thenDo hr_g |>.thenDo hr_b1 |>.thenDo hr_b2 |>.thenDo hr_c,
      hspan, hw_comb, hlat_u1, hlat_u2, hlat_w, hdet_w, hu1_min, hu2_max, hnw_le.trans hnw1_le,
      h3pow, hshort, hG_le, hdTel_drop, fun _ => hf', fun h => by simp [rec0] at h⟩
  · simp only [hterm, ↓reduceIte] at hstepc
    obtain ⟨s', hr_c, hf'⟩ := hstepc
    let rec0 : IterRec := {
      u1 := u1, u2 := u2, w := w, G := G, kS := kS, P := P, dTel := dTel,
      steps := 1 + st_g + st_b1 + st_b2 + 14,
      cycles := 1 + cyc_g + cyc_b1 + cyc_b2 + 14,
      terminated := false,
      ha_pos := hu1_pos, hac := hu12, hg12 := hg12, hg13 := hg13, hg23 := hg23,
      hcvp := hcvp, hdiag := hdiag_alg,
      hterm_iff := by simp only [hterm, Bool.false_eq_true],
      hP_le := hP_le, hst_le := by omega, hcyc_le := by omega }
    refine ⟨s', rec0, r_jal.thenDo hr_g |>.thenDo hr_b1 |>.thenDo hr_b2 |>.thenDo hr_c,
      hspan, hw_comb, hlat_u1, hlat_u2, hlat_w, hdet_w, hu1_min, hu2_max, hnw_le.trans hnw1_le,
      h3pow, hshort, hG_le, hdTel_drop, fun h => by simp [rec0] at h, fun _ => hf'⟩

private theorem outer_loop_chain {regions : MemoryRegions} {a1 : Word} {B : Basis 3} {mem : Word → Word}
    (hBdet : B.det ≠ 0) (bound : Nat) :
    ∀ (s : State) (v1 v2 v3 : Vec3) (preRed : Bool),
      (norm3 v1 + norm3 v2).toNat ≤ bound →
      BasisFrame s (pcAt 28) a1 v1 v2 v3 (norm3 v1) (norm3 v2) (norm3 v3) mem →
      InLat3 B v1 → InLat3 B v2 → InLat3 B v3 →
      det3 v1 v2 v3 ^ 2 = B.det ^ 2 →
      norm3 v1 ≤ M0_max → norm3 v2 ≤ M0_max → norm3 v3 ≤ M0_max →
      (preRed = true → 2 * |dot3 v1 v2| ≤ max (norm3 v1) (norm3 v2)) →
      ∃ (s' : State) (r0 : IterRec) (tl : List IterRec),
        ValidChain (r0 :: tl) ∧
        GuardedRuns regions s s' (sumSteps (r0 :: tl)) (sumCycles (r0 :: tl)) ∧
        (let rL := (r0 :: tl).getLast (List.cons_ne_nil r0 tl)
         BasisFrame s' (pcAt 133) a1 rL.u1 rL.u2 rL.w (norm3 rL.u1) (norm3 rL.u2) (norm3 rL.w) mem ∧
         InLat3 B rL.u1 ∧ det3 rL.u1 rL.u2 rL.w ^ 2 = B.det ^ 2) ∧
        SameSpan2 v1 v2 r0.u1 r0.u2 ∧
        (∃ x1 x2 : Int, r0.w = vadd v3 (vadd (vsmul x1 r0.u1) (vsmul x2 r0.u2))) ∧
        norm3 r0.u1 ≤ min (norm3 v1) (norm3 v2) ∧
        norm3 r0.u2 ≤ max (norm3 v1) (norm3 v2) ∧
        (3 : Int) ^ r0.kS * norm3 r0.u1 ≤ max (norm3 v1) (norm3 v2) ∧
        (norm3 v1 ≤ norm3 v2 → 2 * |dot3 v1 v2| ≤ norm3 v1 →
          r0.u1 = v1 ∧ r0.u2 = v2 ∧ r0.G = 0 ∧ r0.kS = 0) ∧
        r0.G ≤ (if preRed then 1 else 2) + r0.kS ∧
        (1 ≤ r0.dTel → (16 : Int) ^ r0.dTel * norm3 r0.u2 < norm3 v3) := by
  induction bound with
  | zero =>
    intro s v1 v2 v3 _ hle _ _ _ _ hdet _ _ _ _
    have hdet_ne : det3 v1 v2 v3 ≠ 0 := by
      intro h0; rw [h0] at hdet; simp at hdet; exact hBdet (sq_eq_zero_iff.mp hdet.symm)
    obtain ⟨h1, h2, _⟩ := norm3_pos_of_det3_ne_zero hdet_ne
    omega
  | succ bound ih =>
    intro s v1 v2 v3 preRed hle hframe hlat1 hlat2 hlat3 hdet hn1_le hn2_le hn3_le hpre
    obtain ⟨s1, r0, hr0, hspan0, hw0, hlu1, hlu2, hlw, hdet0, hu1_min, hu2_max, hnw_le,
            h3p0, hsh0, hG0, hdTel0, hterm_f, hcont_f⟩ :=
      outer_iter_spec (regions := regions) preRed hframe hlat1 hlat2 hlat3 hdet hBdet
        hn1_le hn2_le hn3_le hpre
    cases ht0 : r0.terminated with
    | true =>
      refine ⟨s1, r0, [], ValidChain.single r0 ht0,
        by simpa [sumSteps, sumCycles] using hr0,
        ⟨hterm_f ht0, hlu1, hdet0⟩,
        hspan0, hw0, hu1_min, hu2_max, h3p0, hsh0, hG0, hdTel0⟩
    | false =>
      have hf_next := hcont_f ht0
      have hbw : norm3 r0.w < norm3 r0.u2 := by
        by_contra hge
        have : r0.terminated = true := r0.hterm_iff.mpr (not_lt.mp hge)
        rw [ht0] at this; exact Bool.false_ne_true this
      have hle_next : (norm3 r0.u1 + norm3 r0.w).toNat ≤ bound := by omega
      have hdet_next : det3 r0.u1 r0.w r0.u2 ^ 2 = B.det ^ 2 := by
        rw [det3_swap23, neg_sq]; exact hdet0
      have hpre_next : true = true → 2 * |dot3 r0.u1 r0.w| ≤ max (norm3 r0.u1) (norm3 r0.w) := by
        intro _; rw [dot3_comm]; have := r0.hg13; omega
      obtain ⟨s', r1, tl1, hch1, hr1, ⟨hf_end, hlat_end, hdet_end⟩, hspan1, hw1,
              hu1_min1, hu2_max1, h3p1, hsh1, hG1, hdTel1⟩ :=
        ih s1 r0.u1 r0.w r0.u2 true hle_next hf_next hlu1 hlw hlu2 hdet_next
          (by omega) (by omega) (by omega) hpre_next
      have hvalidNext : ValidNext r0 r1 := {
        not_term := ht0,
        span := hspan1,
        w_comb := hw1,
        u1_le := hu1_min1,
        u2_le := hu2_max1,
        kS_drop := by
          by_cases h12 : norm3 r0.u1 ≤ norm3 r0.w
          · obtain ⟨hu1_eq, _, _, hkS0⟩ := hsh1 h12 (by rw [dot3_comm]; exact r0.hg13)
            rw [hkS0, pow_zero, one_mul, hu1_eq]
          · have hmax : max (norm3 r0.u1) (norm3 r0.w) = norm3 r0.u1 := by omega
            rwa [hmax] at h3p1,
        G_le := by simpa using hG1,
        dTel_drop := by
          by_cases hd0 : r1.dTel = 0
          · rw [hd0, pow_zero, one_mul]; have := r0.hac; omega
          · exact (hdTel1 (by omega)).le,
        branch1_eq := fun h12 => by
          obtain ⟨h1, h2, _, _⟩ := hsh1 h12 (by rw [dot3_comm]; exact r0.hg13)
          exact ⟨h1, h2⟩ }
      refine ⟨s', r0, r1 :: tl1, ValidChain.cons r0 r1 tl1 hvalidNext hch1,
        by simpa [sumSteps, sumCycles] using hr0.thenDo hr1,
        ⟨by simpa [List.getLast_cons (List.cons_ne_nil r1 tl1)] using hf_end,
         by simpa [List.getLast_cons (List.cons_ne_nil r1 tl1)] using hlat_end,
         by simpa [List.getLast_cons (List.cons_ne_nil r1 tl1)] using hdet_end⟩,
        hspan0, hw0, hu1_min, hu2_max, h3p0, hsh0, hG0, hdTel0⟩

/-- Complete certified specification of the 3D outer loop (`index 28 → index 133`). -/
theorem outer_loop_spec {regions : MemoryRegions} {s : State} {a1 : Word}
    {B : Basis 3} {v1 v2 v3 : Vec3} {mem : Word → Word}
    (hframe : BasisFrame s (pcAt 28) a1 v1 v2 v3 (norm3 v1) (norm3 v2) (norm3 v3) mem)
    (hlat1 : InLat3 B v1) (hlat2 : InLat3 B v2) (hlat3 : InLat3 B v3)
    (hdet : det3 v1 v2 v3 ^ 2 = B.det ^ 2) (hBdet : B.det ≠ 0)
    (hn1_le : norm3 v1 ≤ M0_max) (hn2_le : norm3 v2 ≤ M0_max) (hn3_le : norm3 v3 ≤ M0_max) :
    ∃ s' u1 u2 w steps cycles,
      GuardedRuns regions s s' steps cycles ∧
      BasisFrame s' (pcAt 133) a1 u1 u2 w (norm3 u1) (norm3 u2) (norm3 w) mem ∧
      InLat3 B u1 ∧
      0 < norm3 u1 ∧
      norm3 u1 ≤ M0_max ∧
      norm3 u1 ^ 3 ≤ 2 * B.det ^ 2 ∧
      steps ≤ cycles ∧
      cycles ≤ 35163 := by
  obtain ⟨s', r0, tl, hch, hrun, ⟨hf_end, hlat_end, hdet_end⟩, _, _, hu1_min, hu2_max,
          h3p0, _, hG0, hdTel0⟩ :=
    outer_loop_chain (regions := regions) hBdet (norm3 v1 + norm3 v2).toNat
      s v1 v2 v3 false le_rfl hframe hlat1 hlat2 hlat3 hdet hn1_le hn2_le hn3_le (by simp)
  have hbud := chain_budget_bounds hch (by omega) (by omega) (by simpa using hG0) (by
    by_cases hd0 : r0.dTel = 0
    · rw [hd0, pow_zero, one_mul]; omega
    · exact (hdTel0 (by omega)).le.trans hn3_le)
  set rL := (r0 :: tl).getLast (List.cons_ne_nil r0 tl)
  have hterm_L : norm3 rL.u2 ≤ norm3 rL.w :=
    rL.hterm_iff.mp (chain_last_term hch (List.cons_ne_nil r0 tl))
  have h3d : norm3 rL.u1 * norm3 rL.u2 * norm3 rL.w ≤ 2 * B.det ^ 2 := by
    have hgram := hermite3d_bound rL.ha_pos rL.hac hterm_L rL.hg12 rL.hg13 rL.hg23 rL.hdiag
    rw [dot3_comm rL.w rL.u1, dot3_comm rL.w rL.u2, ← det3_sq_eq_gram, hdet_end] at hgram
    exact hgram
  have hcube : norm3 rL.u1 ^ 3 ≤ 2 * B.det ^ 2 := by
    have ha := rL.ha_pos
    have hb := rL.hac
    have hc := hterm_L
    have h1 : norm3 rL.u1 ^ 2 ≤ norm3 rL.u1 * norm3 rL.u2 := by nlinarith
    have h2 : norm3 rL.u1 ^ 3 ≤ norm3 rL.u1 * norm3 rL.u2 * norm3 rL.w := by nlinarith
    exact h2.trans h3d
  have hu1_M0 : norm3 rL.u1 ≤ M0_max := by
    have h3t : (3 : Int) ^ sumKS tl * norm3 rL.u1 ≤ norm3 r0.u1 := chain_pow3_tail hch r0 tl rfl
    have h3pos : (1 : Int) ≤ (3 : Int) ^ sumKS tl := one_le_pow₀ (by norm_num)
    have h3r0 : norm3 r0.u1 ≤ M0_max := by omega
    nlinarith [rL.ha_pos]
  exact ⟨s', rL.u1, rL.u2, rL.w, sumSteps (r0 :: tl), sumCycles (r0 :: tl),
    hrun, hf_end, hlat_end, rL.ha_pos, hu1_M0, hcube, hbud.1, hbud.2⟩

end HermiteSVP.Dim3
