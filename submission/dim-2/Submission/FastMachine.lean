import Submission.FastStep

namespace HermiteSVP.Fast244

open Riscv RiscvZkvm.Rv64 RiscvCandidate HermiteSVP.Gauss35

/-! ### Helper lemmas for lattice membership, norms, and determinants -/

private abbrev word := BitVec.ofNat 64

private theorem permits_of_in (regions : MemoryRegions) (addr : Nat) (store : Bool)
    (hlt : addr < 2^64)
    (h : regionContains regions.input addr 8 = true ∨
         regionContains regions.output addr 8 = true ∨
         regionContains regions.scratch addr 8 = true) :
    regions.permits image (word addr).toNat 8 store = true := by
  have hw : (word addr).toNat = addr := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hlt)
  rw [hw]
  rcases h with h | h | h <;> simp [MemoryRegions.permits, h]

private theorem accessValid_of_nat {addr : Nat} (hlt : addr + 8 ≤ MEMORY_BYTES) (hal : addr % 8 = 0) :
    accessValid (word addr) 8 = true := by
  have h64 : addr < 2^64 := by unfold MEMORY_BYTES at hlt; omega
  have hnat : (word addr).toNat = addr := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, hlt, hal]

private lemma execInstrBr_beq (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) :
    (execInstrBr s (.BEQ rs1 rs2 imm)).pc =
      (if (s.getReg rs1 == s.getReg rs2) = true then s.pc + signExtend13 imm else s.pc + 4#64) ∧
    (∀ r, (execInstrBr s (.BEQ rs1 rs2 imm)).getReg r = s.getReg r) ∧
    (∀ a, (execInstrBr s (.BEQ rs1 rs2 imm)).getMem a = s.getMem a) := by
  dsimp [execInstrBr]; split <;> simp [MachineState.setPC, MachineState.getReg, MachineState.getMem]

private lemma run_ld (regs : MemoryRegions) {s : State} {idx : Nat} {rd rs1 : Reg} {imm : BitVec 12}
    {addr : Nat}
    (hm : instrMatches idx (.LD rd rs1 imm) = true) (hpc : s.pc = pcOf idx)
    (hlt : idx < 500) (hnz : rd ≠ .x0)
    (haddr : s.getReg rs1 + signExtend12 imm = word addr)
    (hperm : regs.permits image (word addr).toNat 8 false = true)
    (hval : accessValid (word addr) 8 = true) :
    ∃ s', GuardedRunsLE regs image s s' 1 1 ∧ s'.pc = pcOf (idx + 1) ∧
      s'.getReg rd = s.getMem (word addr) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) ∧
      (∀ a, s'.getMem a = s.getMem a) := by
  refine ⟨execInstrBr s (.LD rd rs1 imm),
    GuardedRunsLE.ordinary (fetch_of_instrMatches hm hpc hlt)
      (by change regs.permits image (s.getReg rs1 + signExtend12 imm).toNat 8 false = true
          rw [haddr]; exact hperm)
      (by change (if accessValid (s.getReg rs1 + signExtend12 imm) 8 then some _ else none) = some _
          rw [haddr, hval]; rfl), ?_, ?_, ?_, ?_⟩
  · change s.pc + 4#64 = _; rw [hpc, pcOf_add4 idx hlt]
  · change ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 imm))).setPC _).getReg rd = _
    rw [haddr]; cases rd <;> simp_all [MachineState.getReg, MachineState.setReg, MachineState.setPC]
  · intro r hne
    change ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 imm))).setPC _).getReg r = s.getReg r
    generalize s.getMem (s.getReg rs1 + signExtend12 imm) = v
    unfold MachineState.getReg MachineState.setPC MachineState.setReg
    split
    · rfl
    · split
      · rfl
      · simp [hne]
  · intro a; simp [execInstrBr, MachineState.getMem, MachineState.setReg, MachineState.setPC]

private lemma run_beq (regs : MemoryRegions) {s : State} {idx tgt : Nat} {rs1 rs2 : Reg}
    (hm : instrMatches idx (.BEQ rs1 rs2 (off13 idx tgt)) = true) (hpc : s.pc = pcOf idx)
    (h1 : idx < 500) (h2 : tgt < 500) :
    ∃ s', GuardedRunsLE regs image s s' 1 1 ∧
      s'.pc = (if (s.getReg rs1 == s.getReg rs2) = true then pcOf tgt else pcOf (idx + 1)) ∧
      (∀ r, s'.getReg r = s.getReg r) ∧
      (∀ a, s'.getMem a = s.getMem a) := by
  refine ⟨execInstrBr s (.BEQ rs1 rs2 (off13 idx tgt)),
    GuardedRunsLE.ordinary (fetch_of_instrMatches hm hpc h1) rfl rfl, ?_, ?_, ?_⟩
  · dsimp [execInstrBr]
    split
    · simp only [MachineState.setPC, hpc, pcOf_add_off13 idx tgt h1 h2]
    · simp only [MachineState.setPC, hpc, pcOf_add4 idx h1]
  · intro r; dsimp [execInstrBr]; split <;> simp [MachineState.getReg, MachineState.setPC]
  · intro a; dsimp [execInstrBr]; split <;> simp [MachineState.getMem, MachineState.setPC]

private lemma vec_cauchy_schwarz (u v : Vec2) : (u.dot v)^2 ≤ u.norm * v.norm := by
  unfold Vec2.dot Vec2.norm
  nlinarith [sq_nonneg (u.x * v.y - u.y * v.x)]

private def vecToFin2 (w : Vec2) : Fin 2 → Int :=
  fun i => match i with | ⟨0, _⟩ => w.x | ⟨1, _⟩ => w.y

private lemma inLattice_subMul {basis : Basis 2} {u v : Vec2} (q : Int)
    (hu : InLattice basis (vecToFin2 u)) (hv : InLattice basis (vecToFin2 v)) :
    InLattice basis (vecToFin2 (v.subMul q u)) := by
  obtain ⟨cu, hcu⟩ := hu
  obtain ⟨cv, hcv⟩ := hv
  refine ⟨fun j => cv j - q * cu j, fun i => ?_⟩
  have h1 := hcu i; have h2 := hcv i
  fin_cases i <;>
    (simp only [vecToFin2, Vec2.subMul, Fin.sum_univ_two] at h1 h2 ⊢; rw [h1, h2]; ring)

private lemma inLattice_neg {basis : Basis 2} {v : Vec2}
    (hv : InLattice basis (vecToFin2 v)) :
    InLattice basis (vecToFin2 ⟨-v.x, -v.y⟩) := by
  obtain ⟨cv, hcv⟩ := hv
  refine ⟨fun j => -cv j, fun i => ?_⟩
  have h1 := hcv i
  fin_cases i <;> (simp only [vecToFin2, Fin.sum_univ_two] at h1 ⊢; rw [h1]; ring)

private lemma norm_pos_of_det_ne_zero {u v : Vec2} (h : u.det v ≠ 0) : 1 ≤ u.norm := by
  unfold Vec2.norm
  by_contra hlt
  have h0 : u.x ^ 2 + u.y ^ 2 ≤ 0 := by omega
  have hx : u.x = 0 := by nlinarith [sq_nonneg u.x, sq_nonneg u.y]
  have hy : u.y = 0 := by nlinarith [sq_nonneg u.x, sq_nonneg u.y]
  apply h; unfold Vec2.det; rw [hx, hy]; ring

private lemma det_swap_subMul (u v : Vec2) (q : Int) :
    |(v.subMul q u).det u| = |u.det v| := by
  have h1 : (v.subMul q u).det u = -(u.det (v.subMul q u)) := by
    unfold Vec2.det; ring
  rw [h1, abs_neg, Vec2.det_subMul]

private lemma coords_bound_of_norm_lt {w : Vec2} (h : w.norm < 2^35) :
    (-(2^31 : Int) ≤ w.x ∧ w.x < 2^31) ∧ (-(2^31 : Int) ≤ w.y ∧ w.y < 2^31) := by
  have hx2 : w.x^2 < 2^35 := by have := sq_nonneg w.y; unfold Vec2.norm at h; linarith
  have hy2 : w.y^2 < 2^35 := by have := sq_nonneg w.x; unfold Vec2.norm at h; linarith
  have hlim : (2^35 : Int) < (2^18)^2 := by norm_num
  have h18 : (2^18 : Int) < 2^31 := by norm_num
  have hxa : |w.x| < 2^18 := by nlinarith [sq_abs w.x, abs_nonneg w.x]
  have hya : |w.y| < 2^18 := by nlinarith [sq_abs w.y, abs_nonneg w.y]
  rw [abs_lt] at hxa hya
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-! ### Strong induction for the main 4-state SWAR Gauss loop -/

theorem loop_run {regs : MemoryRegions} {basis : Basis 2} {outBase : Nat}
    (hdet : basis.det ≠ 0) :
    ∀ {roleA isPos : Bool} {u v : Vec2} {s : State},
      LoopInv roleA isPos u v outBase s →
      InLattice basis (vecToFin2 u) →
      InLattice basis (vecToFin2 v) →
      |u.det v| = |basis.det| →
      1 ≤ u.norm → u.norm < v.norm → v.norm < 2^35 →
      0 ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v) →
      (stateCfg roleA isPos).sgn * (2 * u.dot v) ≤ v.norm →
      ∃ (isA : Bool) (w w' : Vec2) (c : Nat) (s_exit : State),
        GuardedRunsLE regs image s s_exit c c ∧
        ExitInv isA w outBase s_exit ∧
        LoopBudget c u v ∧
        w.norm < 2^35 ∧
        InLattice basis (vecToFin2 w) ∧
        |w.det w'| = |basis.det| ∧
        w.norm ≤ w'.norm ∧
        |2 * w.dot w'| ≤ w.norm := by
  intro roleA isPos u v s
  generalize hm : u.norm.toNat = m
  induction m using Nat.strongRecOn generalizing roleA isPos u v s with
  | ind m ih =>
    intro hinv hu_lat hv_lat hdet_uv hnu1 hlt_uv hnv_lt hd2_nn hd2_nv
    set c := stateCfg roleA isPos
    have hsgn : c.sgn = 1 ∨ c.sgn = -1 := by cases roleA <;> cases isPos <;> decide
    have habs_d2 : |2 * u.dot v| = c.sgn * (2 * u.dot v) := by
      have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
      rw [show |2 * u.dot v| = |c.sgn * (2 * u.dot v)| by rw [abs_mul c.sgn, h1, one_mul],
        abs_of_nonneg hd2_nn]
    have hd2_abs_nv : |2 * u.dot v| ≤ v.norm := by rw [habs_d2]; exact hd2_nv
    have hstep := step_loop_one (regs := regs) hinv hnu1 hlt_uv hnv_lt hd2_nn hd2_nv
    rcases hstep with
      ⟨s', r5, hex, hd2_le3⟩ |
      ⟨q, tc, s', rtc, hex, hge_u, hd2'_abs, hcases⟩ |
      ⟨tc, s', rtc, htc12, hex, hv'_lt, hd2_gt3, hd2'_le0⟩ |
      ⟨q, np, tc, s', rtc, hinv', hv'_lt, hd2'_abs, hsign, hcases⟩
    · -- Case 1: early exit (5 cyc)
      obtain ⟨v', hdv', hle', hred'⟩ := early_exit_reduced u v hnu1 hlt_uv hd2_abs_nv hd2_le3
      refine ⟨roleA, u, v', 5, s', r5, hex, Or.inl ⟨rfl, hd2_le3⟩, by linarith, hu_lat,
        by rw [hdv']; exact hdet_uv, hle', hred'⟩
    · -- Case 2: exitU after q ≥ 2 with nv' ≥ nu
      set v' := v.subMul (c.sgn * q) u
      have hnv'_eq : v'.norm = v.norm - q * (|2 * u.dot v| - q * u.norm) := by
        dsimp only [v']; rw [Vec2.norm_subMul, habs_d2]
        rcases hsgn with h | h <;> rw [h] <;> ring
      have hbud : LoopBudget tc u v := by
        rw [hnv'_eq] at hge_u
        rcases hcases with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨hq6, rfl, h1⟩
        · exact Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; exact h1, hge_u⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; exact h1, hge_u⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; exact h1, hge_u⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; exact h1, hge_u⟩)))))
        · have h31 : 31 * u.norm ≤ v.norm := by
            rw [← habs_d2] at h1
            have hstep1 : (q - 1) * u.norm ≤ |2 * u.dot v| - q * u.norm := by linarith
            have hstep2 : 30 * u.norm ≤ q * (|2 * u.dot v| - q * u.norm) := by nlinarith
            linarith
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h31⟩))))))
      refine ⟨roleA, u, v', tc, s', rtc, hex, hbud, by linarith, hu_lat,
        by rw [Vec2.det_subMul]; exact hdet_uv, hge_u, hd2'_abs⟩
    · -- Case 3: q = 2 sign-preservation exitV (tc ≤ 12)
      set v' := v.subMul (c.sgn * 2) u
      have hdet_v' : |v'.det u| = |basis.det| := by rw [det_swap_subMul, hdet_uv]
      have hv'_pos : 1 ≤ v'.norm := norm_pos_of_det_ne_zero (by
        intro h0; rw [h0, abs_zero] at hdet_v'; exact hdet (abs_eq_zero.mp hdet_v'.symm))
      have hred_v' : |2 * v'.dot u| ≤ v'.norm := by
        rw [Vec2.dot_comm]; exact q2_sign_exit u v c.sgn hsgn hd2_abs_nv hd2_gt3 hd2'_le0
      have hbud : LoopBudget tc u v :=
        Or.inr (Or.inr (Or.inl ⟨htc12, by omega, by rw [habs_d2]; exact hd2_gt3⟩))
      refine ⟨!roleA, v', u, tc, s', rtc, hex, hbud, by linarith,
        inLattice_subMul _ hu_lat hv_lat, hdet_v', le_of_lt hv'_lt, hred_v'⟩
    · -- Case 4: nonterminal step to (!roleA, np, v', u)
      set v' := v.subMul (c.sgn * q) u
      have hdet_v' : |v'.det u| = |basis.det| := by rw [det_swap_subMul, hdet_uv]
      have hv'_pos : 1 ≤ v'.norm := norm_pos_of_det_ne_zero (by
        intro h0; rw [h0, abs_zero] at hdet_v'; exact hdet (abs_eq_zero.mp hdet_v'.symm))
      have hlt_m : v'.norm.toNat < m := by omega
      have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
      have hd2'_next_nn : 0 ≤ (stateCfg (!roleA) np).sgn * (2 * v'.dot u) := by
        rw [hcomm]
        by_cases heq : np = isPos
        · subst heq
          have hs_eq : (stateCfg (!roleA) np).sgn = c.sgn := by cases roleA <;> cases np <;> rfl
          simp only [beq_self_eq_true, ↓reduceIte] at hsign
          rw [hs_eq]; exact hsign
        · have hne : np = !isPos := by cases np <;> cases isPos <;> first | rfl | exact absurd rfl heq
          subst hne
          have hs_eq : (stateCfg (!roleA) (!isPos)).sgn = -c.sgn := by cases roleA <;> cases isPos <;> decide
          have hbeq : ((!isPos) == isPos) = false := by cases isPos <;> decide
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hsign
          rw [hs_eq]; linarith
      have hd2'_next_le : (stateCfg (!roleA) np).sgn * (2 * v'.dot u) ≤ u.norm := by
        have h1 : |(stateCfg (!roleA) np).sgn| = 1 := by cases roleA <;> cases np <;> decide
        have h2 : |(stateCfg (!roleA) np).sgn * (2 * v'.dot u)| = |2 * u.dot v'| := by
          rw [abs_mul, h1, one_mul, hcomm]
        rw [← abs_of_nonneg hd2'_next_nn, h2]; exact hd2'_abs
      obtain ⟨isA, w, w', crest, sex, rrest, hex, hbud_rest, hw_lt, hw_lat, hw_det, hw_le, hw_red⟩ :=
        ih v'.norm.toNat hlt_m rfl hinv' (inLattice_subMul _ hu_lat hv_lat) hu_lat hdet_v'
          hv'_pos hv'_lt (by linarith) hd2'_next_nn hd2'_next_le
      have h1_sgn : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
      have hd2'_rel : c.sgn * (2 * u.dot v') = |2 * u.dot v| - 2 * q * u.norm := by
        dsimp only [v']; rw [d2_subMul, habs_d2]; rcases hsgn with h | h <;> rw [h] <;> ring
      have hd2_ge_2qm1 : (2 * q - 1) * u.norm ≤ |2 * u.dot v| := by
        have habs_s : |c.sgn * (2 * u.dot v')| = |2 * u.dot v'| := by rw [abs_mul c.sgn, h1_sgn, one_mul]
        have hlo := (abs_le.mp (by rw [habs_s]; exact hd2'_abs : |c.sgn * (2 * u.dot v')| ≤ u.norm)).1
        linarith
      have hq2_dpos : q = 2 → 1 ≤ |2 * u.dot v'| := by
        intro hq2
        rcases hcases with ⟨_, _, _, hpos, _⟩ | ⟨h3, _, _, _⟩ | ⟨h3, _, _, _⟩ | ⟨h4, _, _⟩ |
            ⟨h4, _, _⟩ | ⟨h5, _, _⟩ | ⟨h5, _, _⟩ | ⟨h6, _, _⟩ | ⟨h6, _, _⟩
        · subst hq2
          rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1_sgn, one_mul],
            abs_of_pos hpos]; omega
        all_goals omega
      have hd2_bucket :
          (q = 2 → |2 * u.dot v| < 5 * u.norm) ∧
          (q = 3 → 5 * u.norm ≤ |2 * u.dot v| ∧ |2 * u.dot v| < 7 * u.norm) ∧
          (4 ≤ q → 7 * u.norm ≤ |2 * u.dot v|) := by
        refine ⟨fun hq2 => ?_, fun hq3 => ⟨by subst hq3; linarith, ?_⟩, fun hq4 => by nlinarith⟩
        · rcases hcases with ⟨_, _, _, _, hlt5⟩ | ⟨h3, _, _, _⟩ | ⟨h3, _, _, _⟩ | ⟨h4, _, _⟩ |
              ⟨h4, _, _⟩ | ⟨h5, _, _⟩ | ⟨h5, _, _⟩ | ⟨h6, _, _⟩ | ⟨h6, _, _⟩
          · rw [habs_d2]; exact hlt5
          all_goals omega
        · rcases hcases with ⟨h2, _, _, _, _⟩ | ⟨_, _, _, hlt7⟩ | ⟨_, _, _, hlt7⟩ | ⟨h4, _, _⟩ |
              ⟨h4, _, _⟩ | ⟨h5, _, _⟩ | ⟨h5, _, _⟩ | ⟨h6, _, _⟩ | ⟨h6, _, _⟩
          · omega
          · rw [habs_d2]; exact hlt7
          · rw [habs_d2]; exact hlt7
          all_goals omega
      have hbud_tot : LoopBudget (tc + crest) u v := by
        by_cases heq : np = isPos
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte] at hsign
          have hsign_eq : c.sgn * (2 * u.dot v') = 1 * |2 * u.dot v'| := by
            rw [one_mul, show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1_sgn, one_mul],
              abs_of_nonneg hsign]
          apply phi_step_budget hsgn hnu1 hv'_pos hv'_lt hd2'_abs 1 (Or.inl rfl) hsign_eq hq2_dpos ?_ hd2_bucket hbud_rest
          rcases hcases with ⟨rfl, _, rfl, _, _⟩ | ⟨rfl, hbad, _, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, hbad, _⟩ |
              ⟨rfl, _, rfl⟩ | ⟨rfl, hbad, _⟩ | ⟨rfl, _, rfl⟩ | ⟨hq6, hbad, _⟩ | ⟨hq6, _, rfl⟩
          · exact Or.inl ⟨rfl, rfl, rfl⟩
          · cases np <;> contradiction
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
          · cases np <;> contradiction
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
          · cases np <;> contradiction
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))
          · cases np <;> contradiction
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq6, rfl, rfl⟩)))))))
        · have hne : np = !isPos := by cases np <;> cases isPos <;> first | rfl | exact absurd rfl heq
          subst hne
          have hbeq : ((!isPos) == isPos) = false := by cases isPos <;> decide
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hsign
          have hsign_eq : c.sgn * (2 * u.dot v') = (-1) * |2 * u.dot v'| := by
            rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1_sgn, one_mul],
              abs_of_neg hsign]; ring
          apply phi_step_budget hsgn hnu1 hv'_pos hv'_lt hd2'_abs (-1) (Or.inr rfl) hsign_eq hq2_dpos ?_ hd2_bucket hbud_rest
          rcases hcases with ⟨rfl, hbad, _, _, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, hbad, _, _⟩ | ⟨rfl, _, rfl⟩ |
              ⟨rfl, hbad, _⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, hbad, _⟩ | ⟨hq6, _, rfl⟩ | ⟨hq6, hbad, _⟩
          · cases isPos <;> contradiction
          · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
          · cases isPos <;> contradiction
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
          · cases isPos <;> contradiction
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
          · cases isPos <;> contradiction
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq6, rfl, rfl⟩)))))))
          · cases isPos <;> contradiction
      exact ⟨isA, w, w', tc + crest, sex, (rtc.thenDo rrest).weaken (by omega) (by omega),
        hex, hbud_tot, hw_lt, hw_lat, hw_det, hw_le, hw_red⟩

/-! ### Round 0 (`R0_A` at idx 23..44 and `R0_B` at idx 46..67) -/

private def r0Part (roleA : Bool) : List (Nat × Instr) :=
  let c := stateCfg roleA true
  let r0 := if roleA then 23 else 46
  let ge2 := r0 + 11
  [ (r0 + 0,  .BGEU c.nuReg c.dinReg (off13 (r0 + 0) c.idxExitU)),
    (r0 + 1,  .SLLI .x28 c.nuReg 1),
    (r0 + 2,  .SUB  c.doutReg c.dinReg .x28),
    (r0 + 3,  .BLT  c.nuReg c.doutReg (off13 (r0 + 3) ge2)),
    (r0 + 4,  .ADD  .x29 c.doutReg c.nuReg),
    (r0 + 5,  .SUB  c.nvReg c.nvReg .x29),
    (r0 + 6,  .BGEU c.nvReg c.nuReg (off13 (r0 + 6) c.idxExitU)),
    (r0 + 7,  .SUB  c.vReg c.vReg c.uReg),
    (r0 + 8,  .BGE  c.doutReg .x0 (off13 (r0 + 8) c.idxSame)),
    (r0 + 9,  .SUB  c.doutReg .x0 c.doutReg),
    (r0 + 10, .JAL  .x0 (off21 (r0 + 10) c.idxAlt)),
    (r0 + 11, .SUB  c.doutReg c.doutReg .x28),
    (r0 + 12, .SLLI .x28 .x28 1),
    (r0 + 13, .BGE  c.doutReg c.nuReg (off13 (r0 + 13) c.idxG3)),
    (r0 + 14, .ADD  .x29 c.dinReg c.doutReg),
    (r0 + 15, .SUB  c.nvReg c.nvReg .x29),
    (r0 + 16, .BGEU c.nvReg c.nuReg (off13 (r0 + 16) c.idxExitU)),
    (r0 + 17, .SLLI .x29 c.uReg 1),
    (r0 + 18, .SUB  c.vReg c.vReg .x29),
    (r0 + 19, .BGE  c.doutReg .x0 (off13 (r0 + 19) c.idxSame)),
    (r0 + 20, .SUB  c.doutReg .x0 c.doutReg),
    (r0 + 21, .JAL  .x0 (off21 (r0 + 21) c.idxAlt)) ]

private theorem check_r0 (roleA : Bool) : checkList (r0Part roleA) = true := by
  cases roleA <;> decide

private lemma r0_mem (roleA : Bool) (idx : Nat) (ins : Instr) (hm : (idx, ins) ∈ r0Part roleA) :
    instrMatches idx ins = true :=
  instrMatches_of_mem (check_r0 roleA) hm

/-- Execute Round 0 + the entire main loop, proving total cycles ≤ 197! -/
theorem step_R0_and_loop {regs : MemoryRegions} {basis : Basis 2} {roleA : Bool}
    {u v : Vec2} {outBase : Nat} {s : State}
    (hdet : basis.det ≠ 0)
    (hpc : s.pc = pcOf (if roleA then 23 else 46))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA true).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA true).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA true).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA true).nvReg = BitVec.ofInt 64 v.norm)
    (hd2 : s.getReg (stateCfg roleA true).dinReg = BitVec.ofInt 64 (2 * u.dot v))
    (hu_lat : InLattice basis (vecToFin2 u)) (hv_lat : InLattice basis (vecToFin2 v))
    (hdet_uv : |u.det v| = |basis.det|)
    (hnu1 : 1 ≤ u.norm) (hle_uv : u.norm ≤ v.norm) (hnv_lim : v.norm ≤ 2 * 131071^2)
    (hd2_nn : 0 ≤ 2 * u.dot v) :
    ∃ (isA : Bool) (w w' : Vec2) (c : Nat) (s_exit : State),
      GuardedRunsLE regs image s s_exit c c ∧ c ≤ 197 ∧
      ExitInv isA w outBase s_exit ∧
      w.norm < 2^35 ∧
      InLattice basis (vecToFin2 w) ∧
      |w.det w'| = |basis.det| ∧
      w.norm ≤ w'.norm ∧
      |2 * w.dot w'| ≤ w.norm := by
  set c := stateCfg roleA true
  set r0 := if roleA then 23 else 46
  have hr0_lt : r0 < 100 := by cases roleA <;> decide
  have hexu_lt : c.idxExitU < 500 := by cases roleA <;> decide
  have hsame_lt : c.idxSame < 500 := by cases roleA <;> decide
  have halt_lt : c.idxAlt < 500 := by cases roleA <;> decide
  have hg3_lt : c.idxG3 < 500 := by cases roleA <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> decide
  have hsgn1 : c.sgn = 1 := by cases roleA <;> rfl
  have hnv_lt : v.norm < 2^35 := by
    have : (2 * 131071^2 : Int) < 2^35 := by norm_num
    linarith
  have hd2_le2nv : 2 * u.dot v ≤ 2 * v.norm := by
    have hcs := vec_cauchy_schwarz u v
    have hsq : (2 * u.dot v)^2 ≤ (2 * v.norm)^2 := by nlinarith
    nlinarith
  have h63 : (2^36 : Int) + 4 * 2^35 < 2^63 := by norm_num
  have h64 : (2^36 : Int) < 2^64 := by norm_num
  have hd_u : c.uReg ≠ .x28 ∧ c.uReg ≠ .x29 ∧ c.uReg ≠ c.doutReg ∧ c.uReg ≠ c.nvReg := by cases roleA <;> decide
  have hd_v : c.vReg ≠ .x28 ∧ c.vReg ≠ .x29 ∧ c.vReg ≠ c.doutReg ∧ c.vReg ≠ c.nvReg := by cases roleA <;> decide
  have hd_nu : c.nuReg ≠ .x28 ∧ c.nuReg ≠ .x29 ∧ c.nuReg ≠ c.doutReg ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> decide
  have hd_nv : c.nvReg ≠ .x28 ∧ c.nvReg ≠ .x29 ∧ c.nvReg ≠ c.doutReg := by cases roleA <;> decide
  have hd_din : c.dinReg ≠ .x28 ∧ c.dinReg ≠ .x29 ∧ c.dinReg ≠ c.doutReg ∧ c.dinReg ≠ c.nvReg := by cases roleA <;> decide
  have hd_dout : c.doutReg ≠ .x28 ∧ c.doutReg ≠ .x29 ∧ c.doutReg ≠ c.nvReg := by cases roleA <;> decide
  have hd_a1 : Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ Reg.x29 ∧ Reg.x11 ≠ c.doutReg ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> decide
  -- Helper: finish any nonterminal round 0 transition into `loop_run` using `r0_bound_cycles`!
  have finish_loop : ∀ (q : Int) (nextPos : Bool) (c0 : Nat) (s_mid : State) (ssame : Int),
      GuardedRunsLE regs image s s_mid c0 c0 →
      LoopInv (!roleA) nextPos (v.subMul q u) u outBase s_mid →
      (v.subMul q u).norm < u.norm →
      |2 * u.dot (v.subMul q u)| ≤ u.norm →
      0 ≤ (stateCfg (!roleA) nextPos).sgn * (2 * (v.subMul q u).dot u) →
      (ssame = 1 ∨ ssame = -1) →
      2 * u.dot (v.subMul q u) = ssame * |2 * u.dot (v.subMul q u)| →
      R0Cond q ssame c0 →
      ∃ (isA : Bool) (w w' : Vec2) (tot : Nat) (s_exit : State),
        GuardedRunsLE regs image s s_exit tot tot ∧ tot ≤ 197 ∧
        ExitInv isA w outBase s_exit ∧ w.norm < 2^35 ∧
        InLattice basis (vecToFin2 w) ∧ |w.det w'| = |basis.det| ∧
        w.norm ≤ w'.norm ∧ |2 * w.dot w'| ≤ w.norm := by
    intro q nextPos c0 s_mid ssame r0m hinv' hv'_lt hd2'_abs hd2'_nn hsame_eq hd2'_sign hcond
    set v' := v.subMul q u
    have hdet_v' : |v'.det u| = |basis.det| := by rw [det_swap_subMul, hdet_uv]
    have hv'_pos : 1 ≤ v'.norm := norm_pos_of_det_ne_zero (by
      intro h0; rw [h0, abs_zero] at hdet_v'; exact hdet (abs_eq_zero.mp hdet_v'.symm))
    have hd2'_le : (stateCfg (!roleA) nextPos).sgn * (2 * v'.dot u) ≤ u.norm := by
      have h1 : |(stateCfg (!roleA) nextPos).sgn| = 1 := by cases roleA <;> cases nextPos <;> decide
      have h2 : |(stateCfg (!roleA) nextPos).sgn * (2 * v'.dot u)| = |2 * u.dot v'| := by
        rw [abs_mul, h1, one_mul, Vec2.dot_comm]
      rw [← abs_of_nonneg hd2'_nn, h2]; exact hd2'_abs
    obtain ⟨isA, w, w', crest, sex, rrest, hex, hbud_rest, hw_lt, hw_lat, hw_det, hw_le, hw_red⟩ :=
      loop_run hdet hinv' (inLattice_subMul q hu_lat hv_lat) hu_lat hdet_v'
        hv'_pos hv'_lt (by linarith) hd2'_nn hd2'_le
    have hle197 : c0 + crest ≤ 197 := by
      have h1 := r0_bound_cycles (u := u) (v := v) (sgn := 1) (q := q) (c0 := c0) (crest := crest)
        (Or.inl rfl) hnu1 hle_uv hnv_lim
        (by simpa [one_mul] using hv'_pos) (by simpa [one_mul] using hv'_lt)
        (by simpa [one_mul] using hd2'_abs) ssame hsame_eq
        (by simpa [one_mul] using hd2'_sign) hcond (by simpa [one_mul] using hbud_rest)
      exact h1
    exact ⟨isA, w, w', c0 + crest, sex, (r0m.thenDo rrest).weaken (by omega) (by omega),
      hle197, hex, hw_lt, hw_lat, hw_det, hw_le, hw_red⟩
  -- Execute r0 + 0: BGEU nu, din, idxExitU
  obtain ⟨s1, r1, pc1, reg1⟩ := run_bgeu regs (r0_mem roleA (r0 + 0) (.BGEU c.nuReg c.dinReg (off13 (r0 + 0) c.idxExitU)) (by simp [r0Part, r0, c])) hpc (by omega) hexu_lt
  have hult0 : (s.getReg c.nuReg).ult (s.getReg c.dinReg) = true ↔ u.norm < 2 * u.dot v := by
    rw [hnu, hd2]; exact ofInt_ult_iff (by omega) (by linarith) hd2_nn (by linarith)
  by_cases hle_nu : 2 * u.dot v ≤ u.norm
  · have hnot : ¬ (s.getReg c.nuReg).ult (s.getReg c.dinReg) = true := by rw [hult0]; omega
    simp only [hnot, ↓reduceIte] at pc1
    refine ⟨roleA, u, v, 1, s1, r1, by omega, ?_, by linarith, hu_lat, hdet_uv, hle_uv, ?_⟩
    · refine ⟨by rw [pc1]; cases roleA <;> rfl, by rw [reg1]; exact ha1, by rw [reg1]; cases roleA <;> exact hu⟩
    · rw [abs_of_nonneg hd2_nn]; exact hle_nu
  · have hgt_nu : u.norm < 2 * u.dot v := by omega
    have hult : (s.getReg c.nuReg).ult (s.getReg c.dinReg) = true := hult0.mpr hgt_nu
    simp only [hult, not_true_eq_false, ↓reduceIte] at pc1
    obtain ⟨s2, r2, pc2, hx28_2, reg2⟩ := run_slli regs (r0_mem roleA (r0 + 1) (.SLLI .x28 c.nuReg 1) (by simp [r0Part, r0, c])) pc1 (by omega) (by decide)
    obtain ⟨s3, r3, pc3, hdout_3, reg3⟩ := run_sub regs (r0_mem roleA (r0 + 2) (.SUB c.doutReg c.dinReg .x28) (by simp [r0Part, r0, c])) pc2 (by omega) hdnz
    obtain ⟨s4, r4, pc4, reg4⟩ := run_blt regs (r0_mem roleA (r0 + 3) (.BLT c.nuReg c.doutReg (off13 (r0 + 3) (r0 + 11))) (by simp [r0Part, r0, c])) pc3 (by omega) (by omega)
    have hv28_2 : s2.getReg .x28 = BitVec.ofInt 64 (2 * u.norm) := by
      rw [hx28_2, reg1, hnu, ofInt_slli]; congr 1; norm_num; ring
    have hvdout_3 : s3.getReg c.doutReg = BitVec.ofInt 64 (2 * u.dot v - 2 * u.norm) := by
      rw [hdout_3, reg2 _ hd_din.1, reg1, hd2, hv28_2, ofInt_sub]
    have hs3_nu : s3.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
      rw [reg3 _ hd_nu.2.2.1, reg2 _ hd_nu.1, reg1, hnu]
    have hslt_ge2 : (s3.getReg c.nuReg).slt (s3.getReg c.doutReg) = true ↔ 3 * u.norm < 2 * u.dot v := by
      rw [hs3_nu, hvdout_3]
      rw [ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]
      omega
    have r04 : GuardedRunsLE regs image s s4 4 4 :=
      (((r1.thenDo r2).thenDo r3).thenDo r4).weaken (by omega) (by omega)
    by_cases hgt3 : 3 * u.norm < 2 * u.dot v
    · -- Branch to r0 + 11 (ge2): q0 ≥ 2
      have hbr : (s3.getReg c.nuReg).slt (s3.getReg c.doutReg) = true := hslt_ge2.mpr hgt3
      simp only [hbr, ↓reduceIte] at pc4
      obtain ⟨s5, r5, pc5, hdout_5, reg5⟩ := run_sub regs (r0_mem roleA (r0 + 11) (.SUB c.doutReg c.doutReg .x28) (by simp [r0Part, r0, c])) pc4 (by omega) hdnz
      obtain ⟨s6, r6, pc6, hx28_6, reg6⟩ := run_slli regs (r0_mem roleA (r0 + 12) (.SLLI .x28 .x28 1) (by simp [r0Part, r0, c])) pc5 (by omega) (by decide)
      obtain ⟨s7, r7, pc7, reg7⟩ := run_bge regs (r0_mem roleA (r0 + 13) (.BGE c.doutReg c.nuReg (off13 (r0 + 13) c.idxG3)) (by simp [r0Part, r0, c])) pc6 (by omega) hg3_lt
      have hvdout_5 : s5.getReg c.doutReg = BitVec.ofInt 64 (2 * u.dot v - 4 * u.norm) := by
        rw [hdout_5, reg4, reg4, hvdout_3, reg3 _ hd_dout.1.symm, hv28_2, ofInt_sub]; congr 1; ring
      have hv28_6 : s6.getReg .x28 = BitVec.ofInt 64 (4 * u.norm) := by
        rw [hx28_6, reg5 _ hd_dout.1.symm, reg4, reg3 _ hd_dout.1.symm, hv28_2, ofInt_slli]; congr 1; norm_num; ring
      have hs6_dout : s6.getReg c.doutReg = BitVec.ofInt 64 (2 * u.dot v - 4 * u.norm) := by
        rw [reg6 _ hd_dout.1, hvdout_5]
      have hs6_nu : s6.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
        rw [reg6 _ hd_nu.1, reg5 _ hd_nu.2.2.1, reg4, hs3_nu]
      have hs6_a1 : s6.getReg .x11 = BitVec.ofNat 64 outBase := by
        rw [reg6 _ hd_a1.1, reg5 _ hd_a1.2.2.1, reg4, reg3 _ hd_a1.2.2.1, reg2 _ hd_a1.1, reg1, ha1]
      have hs6_u : s6.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
        rw [reg6 _ hd_u.1, reg5 _ hd_u.2.2.1, reg4, reg3 _ hd_u.2.2.1, reg2 _ hd_u.1, reg1, hu]
      have hs6_v : s6.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
        rw [reg6 _ hd_v.1, reg5 _ hd_v.2.2.1, reg4, reg3 _ hd_v.2.2.1, reg2 _ hd_v.1, reg1, hv]
      have hs6_nv : s6.getReg c.nvReg = BitVec.ofInt 64 v.norm := by
        rw [reg6 _ hd_nv.1, reg5 _ hd_nv.2.2, reg4, reg3 _ hd_nv.2.2, reg2 _ hd_nv.1, reg1, hnv]
      have hs6_din : s6.getReg c.dinReg = BitVec.ofInt 64 (2 * u.dot v) := by
        rw [reg6 _ hd_din.1, reg5 _ hd_din.2.2.1, reg4, reg3 _ hd_din.2.2.1, reg2 _ hd_din.1, reg1, hd2]
      have r07 : GuardedRunsLE regs image s s7 7 7 :=
        (((r04.thenDo r5).thenDo r6).thenDo r7).weaken (by omega) (by omega)
      have hslt_g3 : (s6.getReg c.doutReg).slt (s6.getReg c.nuReg) = true ↔ 2 * u.dot v < 5 * u.norm := by
        rw [hs6_dout, hs6_nu]
        rw [ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]
        omega
      by_cases hge5 : 5 * u.norm ≤ 2 * u.dot v
      · -- Jump to `c.idxG3` (`step_g3_all`!)
        have hnot : ¬ (s6.getReg c.doutReg).slt (s6.getReg c.nuReg) = true := by rw [hslt_g3]; omega
        simp only [hnot, ↓reduceIte] at pc7
        have hg3 := step_g3_all (regs := regs) (roleA := roleA) (isPos := true) (u := u) (v := v) (outBase := outBase)
          pc7 (by rw [reg7]; exact hs6_a1) (by rw [reg7]; exact hs6_u) (by rw [reg7]; exact hs6_v)
          (by rw [reg7]; exact hs6_nu) (by rw [reg7]; exact hs6_nv)
          (by rw [reg7, hsgn1, one_mul]; exact hs6_din)
          (by rw [reg7]; exact hv28_6) (by rw [reg7, hsgn1, one_mul]; exact hs6_dout)
          hnu1 (by linarith) hnv_lt (by rw [hsgn1, one_mul]; exact hge5) (by rw [hsgn1, one_mul]; linarith)
        rcases hg3 with ⟨q, tc, s', rg3, hex, hge, habs, hcases⟩ | ⟨q, np, tc, s', rg3, hinv', hv'_lt, habs, hsign, hcases⟩
        · have htc_le : tc ≤ 18 := by
            rcases hcases with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
          refine ⟨roleA, u, v.subMul (c.sgn * q) u, 7 + tc, s', (r07.thenDo rg3).weaken (by omega) (by omega),
            by omega, hex, by linarith, hu_lat, by rw [Vec2.det_subMul]; exact hdet_uv, hge, habs⟩
        · simp only [show (stateCfg roleA true).sgn = 1 from hsgn1, one_mul] at hinv' hv'_lt habs hsign
          have hd2'_nn : 0 ≤ (stateCfg (!roleA) np).sgn * (2 * (v.subMul q u).dot u) := by
            rw [Vec2.dot_comm]
            cases np
            · simp only [beq_iff_eq, Bool.false_eq_true, ↓reduceIte] at hsign
              rw [show (stateCfg (!roleA) false).sgn = -1 by cases roleA <;> rfl]; omega
            · simp only [beq_self_eq_true, ↓reduceIte] at hsign
              rw [show (stateCfg (!roleA) true).sgn = 1 by cases roleA <;> rfl]; omega
          rcases hcases with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
              ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hq6, rfl, rfl⟩ | ⟨hq6, rfl, rfl⟩
          · simp only [Bool.not_true, beq_iff_eq, Bool.false_eq_true, ↓reduceIte] at hsign
            exact finish_loop 3 false 19 s' (-1) ((r07.thenDo rg3).weaken (by omega) (by omega)) hinv' hv'_lt habs hd2'_nn (Or.inr rfl)
              (by rw [abs_of_neg hsign]; ring) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
          · simp only [beq_self_eq_true, ↓reduceIte] at hsign
            exact finish_loop 3 true 21 s' 1 ((r07.thenDo rg3).weaken (by omega) (by omega)) hinv' hv'_lt habs hd2'_nn (Or.inl rfl)
              (by rw [one_mul, abs_of_nonneg hsign]) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
          · simp only [Bool.not_true, beq_iff_eq, Bool.false_eq_true, ↓reduceIte] at hsign
            exact finish_loop 4 false 19 s' (-1) ((r07.thenDo rg3).weaken (by omega) (by omega)) hinv' hv'_lt habs hd2'_nn (Or.inr rfl)
              (by rw [abs_of_neg hsign]; ring) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))
          · simp only [beq_self_eq_true, ↓reduceIte] at hsign
            exact finish_loop 4 true 21 s' 1 ((r07.thenDo rg3).weaken (by omega) (by omega)) hinv' hv'_lt habs hd2'_nn (Or.inl rfl)
              (by rw [one_mul, abs_of_nonneg hsign]) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))
          · simp only [Bool.not_true, beq_iff_eq, Bool.false_eq_true, ↓reduceIte] at hsign
            exact finish_loop 5 false 23 s' (-1) ((r07.thenDo rg3).weaken (by omega) (by omega)) hinv' hv'_lt habs hd2'_nn (Or.inr rfl)
              (by rw [abs_of_neg hsign]; ring) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))
          · simp only [beq_self_eq_true, ↓reduceIte] at hsign
            exact finish_loop 5 true 25 s' 1 ((r07.thenDo rg3).weaken (by omega) (by omega)) hinv' hv'_lt habs hd2'_nn (Or.inl rfl)
              (by rw [one_mul, abs_of_nonneg hsign]) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))
          · simp only [Bool.not_true, beq_iff_eq, Bool.false_eq_true, ↓reduceIte] at hsign
            exact finish_loop q false 30 s' (-1) ((r07.thenDo rg3).weaken (by omega) (by omega)) hinv' hv'_lt habs hd2'_nn (Or.inr rfl)
              (by rw [abs_of_neg hsign]; ring) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq6, rfl, rfl⟩))))))))))
          · simp only [beq_self_eq_true, ↓reduceIte] at hsign
            exact finish_loop q true 32 s' 1 ((r07.thenDo rg3).weaken (by omega) (by omega)) hinv' hv'_lt habs hd2'_nn (Or.inl rfl)
              (by rw [one_mul, abs_of_nonneg hsign]) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq6, rfl, rfl⟩))))))))))
      · -- q0 = 2 (r0 + 14 .. r0 + 21)
        have hlt5 : 2 * u.dot v < 5 * u.norm := by omega
        have hslt5 : (s6.getReg c.doutReg).slt (s6.getReg c.nuReg) = true := hslt_g3.mpr hlt5
        simp only [hslt5, not_true_eq_false, ↓reduceIte] at pc7
        obtain ⟨s8, r8, pc8, hx29_8, reg8⟩ := run_add regs (r0_mem roleA (r0 + 14) (.ADD .x29 c.dinReg c.doutReg) (by simp [r0Part, r0, c])) pc7 (by omega) (by decide)
        obtain ⟨s9, r9, pc9, hnv_9, reg9⟩ := run_sub regs (r0_mem roleA (r0 + 15) (.SUB c.nvReg c.nvReg .x29) (by simp [r0Part, r0, c])) pc8 (by omega) hnvnz
        obtain ⟨s10, r10, pc10, reg10⟩ := run_bgeu regs (r0_mem roleA (r0 + 16) (.BGEU c.nvReg c.nuReg (off13 (r0 + 16) c.idxExitU)) (by simp [r0Part, r0, c])) pc9 (by omega) hexu_lt
        set v' := v.subMul 2 u
        have hd2'_eq : 2 * u.dot v' = 2 * u.dot v - 4 * u.norm := by dsimp only [v']; rw [d2_subMul]; ring
        have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by rw [hd2'_eq, abs_le]; constructor <;> linarith
        have hnv'_eq : v'.norm = v.norm - 2 * (2 * u.dot v - 2 * u.norm) := by dsimp only [v']; exact Vec2.norm_subMul u v 2
        have hv29_8 : s8.getReg .x29 = BitVec.ofInt 64 (2 * (2 * u.dot v - 2 * u.norm)) := by
          rw [hx29_8, reg7, reg7, hs6_din, hs6_dout, ofInt_add]; congr 1; ring
        have hvnv_9 : s9.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
          rw [hnv_9, reg8 _ hd_nv.2.1, reg7, hs6_nv, hv29_8, ofInt_sub, hnv'_eq]
        have hs9_nu : s9.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg9 _ hd_nu.2.2.2, reg8 _ hd_nu.2.1, reg7, hs6_nu]
        have hs9_a1 : s9.getReg .x11 = BitVec.ofNat 64 outBase := by rw [reg9 _ hd_a1.2.2.2, reg8 _ hd_a1.2.1, reg7, hs6_a1]
        have hs9_u : s9.getReg c.uReg = BitVec.ofInt 64 (pack u) := by rw [reg9 _ hd_u.2.2.2, reg8 _ hd_u.2.1, reg7, hs6_u]
        have hs9_v : s9.getReg c.vReg = BitVec.ofInt 64 (pack v) := by rw [reg9 _ hd_v.2.2.2, reg8 _ hd_v.2.1, reg7, hs6_v]
        have hs9_dout : s9.getReg c.doutReg = BitVec.ofInt 64 (2 * u.dot v') := by
          rw [reg9 _ hd_dout.2.2, reg8 _ hd_dout.2.1, reg7, hs6_dout, hd2'_eq]
        have r010 : GuardedRunsLE regs image s s10 10 10 :=
          (((r07.thenDo r8).thenDo r9).thenDo r10).weaken (by omega) (by omega)
        have hult_iff : (s9.getReg c.nvReg).ult (s9.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
          rw [hvnv_9, hs9_nu]; exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
        by_cases hdone : u.norm ≤ v'.norm
        · have hnot : ¬ (s9.getReg c.nvReg).ult (s9.getReg c.nuReg) = true := by rw [hult_iff]; omega
          simp only [hnot, ↓reduceIte] at pc10
          refine ⟨roleA, u, v', 10, s10, r010, by omega, ?_, by linarith, hu_lat,
            by rw [Vec2.det_subMul]; exact hdet_uv, hdone, hd2'_abs⟩
          exact ⟨by rw [pc10]; cases roleA <;> rfl, by rw [reg10]; exact hs9_a1, by rw [reg10]; cases roleA <;> exact hs9_u⟩
        · have hv'_lt : v'.norm < u.norm := by omega
          have hult : (s9.getReg c.nvReg).ult (s9.getReg c.nuReg) = true := hult_iff.mpr hv'_lt
          simp only [hult, not_true_eq_false, ↓reduceIte] at pc10
          obtain ⟨s11, r11, pc11, hx29_11, reg11⟩ := run_slli regs (r0_mem roleA (r0 + 17) (.SLLI .x29 c.uReg 1) (by simp [r0Part, r0, c])) pc10 (by omega) (by decide)
          obtain ⟨s12, r12, pc12, hv_12, reg12⟩ := run_sub regs (r0_mem roleA (r0 + 18) (.SUB c.vReg c.vReg .x29) (by simp [r0Part, r0, c])) pc11 (by omega) hvnz
          obtain ⟨s13, r13, pc13, reg13⟩ := run_bge regs (r0_mem roleA (r0 + 19) (.BGE c.doutReg .x0 (off13 (r0 + 19) c.idxSame)) (by simp [r0Part, r0, c])) pc12 (by omega) hsame_lt
          have hs12_a1 : s12.getReg .x11 = BitVec.ofNat 64 outBase := by rw [reg12 _ (by cases roleA <;> decide), reg11 _ hd_a1.2.1, reg10, hs9_a1]
          have hs12_u : s12.getReg c.uReg = BitVec.ofInt 64 (pack u) := by rw [reg12 _ (by cases roleA <;> decide), reg11 _ hd_u.2.1, reg10, hs9_u]
          have hs12_nu : s12.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg12 _ (by cases roleA <;> decide), reg11 _ hd_nu.2.1, reg10, hs9_nu]
          have hs12_nv : s12.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by rw [reg12 _ (by cases roleA <;> decide), reg11 _ hd_nv.2.1, reg10, hvnv_9]
          have hs12_dout : s12.getReg c.doutReg = BitVec.ofInt 64 (2 * u.dot v') := by rw [reg12 _ (by cases roleA <;> decide), reg11 _ hd_dout.2.1, reg10, hs9_dout]
          have hs12_v : s12.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
            rw [hv_12, reg11 _ hd_v.2.1, reg10, hs9_v, hx29_11, reg10, hs9_u, ofInt_slli,
              show ((2 ^ (1 : BitVec 6).toNat : Nat) : Int) = 2 by decide, mul_comm (pack u) 2,
              ← ofInt_mul, pack_subMul]
          have r013 : GuardedRunsLE regs image s s13 13 13 :=
            (((r010.thenDo r11).thenDo r12).thenDo r13).weaken (by omega) (by omega)
          have hslt_sign : (s12.getReg c.doutReg).slt (s12.getReg .x0) = true ↔ 2 * u.dot v' < 0 := by
            rw [hs12_dout, show s12.getReg .x0 = BitVec.ofInt 64 0 from rfl]
            exact ofInt_slt_iff (by linarith) (by linarith) (by norm_num) (by norm_num)
          have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
          by_cases hnn : 0 ≤ 2 * u.dot v'
          · have hnot : ¬ (s12.getReg c.doutReg).slt (s12.getReg .x0) = true := by rw [hslt_sign]; omega
            simp only [hnot, ↓reduceIte] at pc13
            have hinv' : LoopInv (!roleA) true v' u outBase s13 := by
              refine ⟨by rw [pc13]; cases roleA <;> rfl, by rw [reg13]; exact hs12_a1,
                by rw [reg13]; cases roleA <;> exact hs12_v, by rw [reg13]; cases roleA <;> exact hs12_u,
                by rw [reg13]; cases roleA <;> exact hs12_nv, by rw [reg13]; cases roleA <;> exact hs12_nu, ?_⟩
              rw [reg13]
              have hreg_eq : (stateCfg (!roleA) true).dinReg = c.doutReg := by cases roleA <;> rfl
              have hs_eq : (stateCfg (!roleA) true).sgn = 1 := by cases roleA <;> rfl
              rw [hreg_eq, hs_eq, one_mul, hcomm]; exact hs12_dout
            exact finish_loop 2 true 13 s13 1 r013 hinv' hv'_lt hd2'_abs
              (by rw [show (stateCfg (!roleA) true).sgn = 1 by cases roleA <;> rfl, one_mul, hcomm]; exact hnn)
              (Or.inl rfl) (by rw [one_mul, abs_of_nonneg hnn])
              (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
          · have hneg : 2 * u.dot v' < 0 := by omega
            have hslt : (s12.getReg c.doutReg).slt (s12.getReg .x0) = true := hslt_sign.mpr hneg
            simp only [hslt, not_true_eq_false, ↓reduceIte] at pc13
            obtain ⟨s14, r14, pc14, hdout_14, reg14⟩ := run_sub regs (r0_mem roleA (r0 + 20) (.SUB c.doutReg .x0 c.doutReg) (by simp [r0Part, r0, c])) pc13 (by omega) hdnz
            obtain ⟨s15, r15, pc15, reg15⟩ := run_jal0 regs (r0_mem roleA (r0 + 21) (.JAL .x0 (off21 (r0 + 21) c.idxAlt)) (by simp [r0Part, r0, c])) pc14 (by omega) halt_lt
            have hinv' : LoopInv (!roleA) false v' u outBase s15 := by
              refine ⟨by rw [pc15]; cases roleA <;> rfl,
                by rw [reg15, reg14 _ hd_a1.2.2.1, reg13]; exact hs12_a1,
                by rw [reg15]; cases roleA <;> (rw [reg14 _ (by decide), reg13]; exact hs12_v),
                by rw [reg15]; cases roleA <;> (rw [reg14 _ (by decide), reg13]; exact hs12_u),
                by rw [reg15]; cases roleA <;> (rw [reg14 _ (by decide), reg13]; exact hs12_nv),
                by rw [reg15]; cases roleA <;> (rw [reg14 _ (by decide), reg13]; exact hs12_nu), ?_⟩
              rw [reg15]
              have hreg_eq : (stateCfg (!roleA) false).dinReg = c.doutReg := by cases roleA <;> rfl
              have hs_eq : (stateCfg (!roleA) false).sgn = -1 := by cases roleA <;> rfl
              rw [hreg_eq, hs_eq, hdout_14, show s13.getReg .x0 = 0#64 from rfl, reg13, hs12_dout, ofInt_neg, hcomm]
              congr 1; ring
            exact finish_loop 2 false 15 s15 (-1) (((r013.thenDo r14).thenDo r15).weaken (by omega) (by omega))
              hinv' hv'_lt hd2'_abs
              (by rw [show (stateCfg (!roleA) false).sgn = -1 by cases roleA <;> rfl, hcomm]; linarith)
              (Or.inr rfl) (by rw [abs_of_neg hneg]; ring)
              (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    · -- q0 = 1 (r0 + 4 .. r0 + 10)
      have hle3 : 2 * u.dot v ≤ 3 * u.norm := by omega
      have hnot : ¬ (s3.getReg c.nuReg).slt (s3.getReg c.doutReg) = true := by rw [hslt_ge2]; omega
      simp only [hnot, ↓reduceIte] at pc4
      obtain ⟨s5, r5, pc5, hx29_5, reg5⟩ := run_add regs (r0_mem roleA (r0 + 4) (.ADD .x29 c.doutReg c.nuReg) (by simp [r0Part, r0, c])) pc4 (by omega) (by decide)
      obtain ⟨s6, r6, pc6, hnv_6, reg6⟩ := run_sub regs (r0_mem roleA (r0 + 5) (.SUB c.nvReg c.nvReg .x29) (by simp [r0Part, r0, c])) pc5 (by omega) hnvnz
      obtain ⟨s7, r7, pc7, reg7⟩ := run_bgeu regs (r0_mem roleA (r0 + 6) (.BGEU c.nvReg c.nuReg (off13 (r0 + 6) c.idxExitU)) (by simp [r0Part, r0, c])) pc6 (by omega) hexu_lt
      set v' := v.subMul 1 u
      have hd2'_eq : 2 * u.dot v' = 2 * u.dot v - 2 * u.norm := by dsimp only [v']; rw [d2_subMul]; ring
      have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by rw [hd2'_eq, abs_le]; constructor <;> linarith
      have hnv'_eq : v'.norm = v.norm - (2 * u.dot v - u.norm) := by dsimp only [v']; rw [Vec2.norm_subMul]; ring
      have hv29_5 : s5.getReg .x29 = BitVec.ofInt 64 (2 * u.dot v - u.norm) := by
        rw [hx29_5, reg4, reg4, hvdout_3, hs3_nu, ofInt_add]; congr 1; ring
      have hvnv_6 : s6.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
        rw [hnv_6, reg5 _ hd_nv.2.1, reg4, reg3 _ hd_nv.2.2, reg2 _ hd_nv.1, reg1, hnv, hv29_5, ofInt_sub, hnv'_eq]
      have hs6_nu : s6.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg6 _ hd_nu.2.2.2, reg5 _ hd_nu.2.1, reg4, hs3_nu]
      have hs6_a1 : s6.getReg .x11 = BitVec.ofNat 64 outBase := by rw [reg6 _ hd_a1.2.2.2, reg5 _ hd_a1.2.1, reg4, reg3 _ hd_a1.2.2.1, reg2 _ hd_a1.1, reg1, ha1]
      have hs6_u : s6.getReg c.uReg = BitVec.ofInt 64 (pack u) := by rw [reg6 _ hd_u.2.2.2, reg5 _ hd_u.2.1, reg4, reg3 _ hd_u.2.2.1, reg2 _ hd_u.1, reg1, hu]
      have hs6_v : s6.getReg c.vReg = BitVec.ofInt 64 (pack v) := by rw [reg6 _ hd_v.2.2.2, reg5 _ hd_v.2.1, reg4, reg3 _ hd_v.2.2.1, reg2 _ hd_v.1, reg1, hv]
      have hs6_dout : s6.getReg c.doutReg = BitVec.ofInt 64 (2 * u.dot v') := by
        rw [reg6 _ hd_dout.2.2, reg5 _ hd_dout.2.1, reg4, hvdout_3, hd2'_eq]
      have r07 : GuardedRunsLE regs image s s7 7 7 :=
        (((r04.thenDo r5).thenDo r6).thenDo r7).weaken (by omega) (by omega)
      have hult_iff : (s6.getReg c.nvReg).ult (s6.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
        rw [hvnv_6, hs6_nu]; exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
      by_cases hdone : u.norm ≤ v'.norm
      · have hnot : ¬ (s6.getReg c.nvReg).ult (s6.getReg c.nuReg) = true := by rw [hult_iff]; omega
        simp only [hnot, ↓reduceIte] at pc7
        refine ⟨roleA, u, v', 7, s7, r07, by omega, ?_, by linarith, hu_lat,
          by rw [Vec2.det_subMul]; exact hdet_uv, hdone, hd2'_abs⟩
        exact ⟨by rw [pc7]; cases roleA <;> rfl, by rw [reg7]; exact hs6_a1, by rw [reg7]; cases roleA <;> exact hs6_u⟩
      · have hv'_lt : v'.norm < u.norm := by omega
        have hult : (s6.getReg c.nvReg).ult (s6.getReg c.nuReg) = true := hult_iff.mpr hv'_lt
        simp only [hult, not_true_eq_false, ↓reduceIte] at pc7
        obtain ⟨s8, r8, pc8, hv_8, reg8⟩ := run_sub regs (r0_mem roleA (r0 + 7) (.SUB c.vReg c.vReg c.uReg) (by simp [r0Part, r0, c])) pc7 (by omega) hvnz
        obtain ⟨s9, r9, pc9, reg9⟩ := run_bge regs (r0_mem roleA (r0 + 8) (.BGE c.doutReg .x0 (off13 (r0 + 8) c.idxSame)) (by simp [r0Part, r0, c])) pc8 (by omega) hsame_lt
        have hs8_a1 : s8.getReg .x11 = BitVec.ofNat 64 outBase := by rw [reg8 _ (by cases roleA <;> decide), reg7, hs6_a1]
        have hs8_u : s8.getReg c.uReg = BitVec.ofInt 64 (pack u) := by rw [reg8 _ (by cases roleA <;> decide), reg7, hs6_u]
        have hs8_nu : s8.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg8 _ (by cases roleA <;> decide), reg7, hs6_nu]
        have hs8_nv : s8.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by rw [reg8 _ (by cases roleA <;> decide), reg7, hvnv_6]
        have hs8_dout : s8.getReg c.doutReg = BitVec.ofInt 64 (2 * u.dot v') := by rw [reg8 _ (by cases roleA <;> decide), reg7, hs6_dout]
        have hs8_v : s8.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
          rw [hv_8, reg7, reg7, hs6_v, hs6_u]
          simpa using pack_subMul u v 1
        have r09 : GuardedRunsLE regs image s s9 9 9 := ((r07.thenDo r8).thenDo r9).weaken (by omega) (by omega)
        have hslt_sign : (s8.getReg c.doutReg).slt (s8.getReg .x0) = true ↔ 2 * u.dot v' < 0 := by
          rw [hs8_dout, show s8.getReg .x0 = BitVec.ofInt 64 0 from rfl]
          exact ofInt_slt_iff (by linarith) (by linarith) (by norm_num) (by norm_num)
        have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
        by_cases hnn : 0 ≤ 2 * u.dot v'
        · have hnot : ¬ (s8.getReg c.doutReg).slt (s8.getReg .x0) = true := by rw [hslt_sign]; omega
          simp only [hnot, ↓reduceIte] at pc9
          have hinv' : LoopInv (!roleA) true v' u outBase s9 := by
            refine ⟨by rw [pc9]; cases roleA <;> rfl, by rw [reg9]; exact hs8_a1,
              by rw [reg9]; cases roleA <;> exact hs8_v, by rw [reg9]; cases roleA <;> exact hs8_u,
              by rw [reg9]; cases roleA <;> exact hs8_nv, by rw [reg9]; cases roleA <;> exact hs8_nu, ?_⟩
            rw [reg9]
            have hreg_eq : (stateCfg (!roleA) true).dinReg = c.doutReg := by cases roleA <;> rfl
            have hs_eq : (stateCfg (!roleA) true).sgn = 1 := by cases roleA <;> rfl
            rw [hreg_eq, hs_eq, one_mul, hcomm]; exact hs8_dout
          exact finish_loop 1 true 9 s9 1 r09 hinv' hv'_lt hd2'_abs
            (by rw [show (stateCfg (!roleA) true).sgn = 1 by cases roleA <;> rfl, one_mul, hcomm]; exact hnn)
            (Or.inl rfl) (by rw [one_mul, abs_of_nonneg hnn])
            (Or.inl ⟨rfl, rfl, rfl⟩)
        · -- `q0 = 1, d2' < 0` => `-(2*u·v') ≤ v'.norm` => v' is ALREADY Gauss-reduced, exits in 11 + 5 = 16 cycles!
          have hneg : 2 * u.dot v' < 0 := by omega
          have hslt : (s8.getReg c.doutReg).slt (s8.getReg .x0) = true := hslt_sign.mpr hneg
          simp only [hslt, not_true_eq_false, ↓reduceIte] at pc9
          obtain ⟨s10, r10, pc10, hdout_10, reg10⟩ := run_sub regs (r0_mem roleA (r0 + 9) (.SUB c.doutReg .x0 c.doutReg) (by simp [r0Part, r0, c])) pc9 (by omega) hdnz
          obtain ⟨s11, r11, pc11, reg11⟩ := run_jal0 regs (r0_mem roleA (r0 + 10) (.JAL .x0 (off21 (r0 + 10) c.idxAlt)) (by simp [r0Part, r0, c])) pc10 (by omega) halt_lt
          have hinv' : LoopInv (!roleA) false v' u outBase s11 := by
            refine ⟨by rw [pc11]; cases roleA <;> rfl,
              by rw [reg11, reg10 _ hd_a1.2.2.1, reg9]; exact hs8_a1,
              by rw [reg11]; cases roleA <;> (rw [reg10 _ (by decide), reg9]; exact hs8_v),
              by rw [reg11]; cases roleA <;> (rw [reg10 _ (by decide), reg9]; exact hs8_u),
              by rw [reg11]; cases roleA <;> (rw [reg10 _ (by decide), reg9]; exact hs8_nv),
              by rw [reg11]; cases roleA <;> (rw [reg10 _ (by decide), reg9]; exact hs8_nu), ?_⟩
            rw [reg11]
            have hreg_eq : (stateCfg (!roleA) false).dinReg = c.doutReg := by cases roleA <;> rfl
            have hs_eq : (stateCfg (!roleA) false).sgn = -1 := by cases roleA <;> rfl
            rw [hreg_eq, hs_eq, hdout_10, show s9.getReg .x0 = 0#64 from rfl, reg9, hs8_dout, ofInt_neg, hcomm]
            congr 1; ring
          have hdet_v' : |v'.det u| = |basis.det| := by rw [det_swap_subMul, hdet_uv]
          have hv'_pos : 1 ≤ v'.norm := norm_pos_of_det_ne_zero (by
            intro h0; rw [h0, abs_zero] at hdet_v'; exact hdet (abs_eq_zero.mp hdet_v'.symm))
          have hred_v' : -(2 * v'.dot u) ≤ v'.norm := by rw [hcomm, hd2'_eq, hnv'_eq]; linarith
          have hs_neg : (stateCfg (!roleA) false).sgn = -1 := by cases roleA <;> rfl
          have hstep1 := step_loop_one (regs := regs) hinv' hv'_pos hv'_lt (by linarith)
            (by rw [hs_neg, hcomm]; linarith)
            (by rw [hs_neg, hcomm]; linarith)
          have hnd_le3 : (stateCfg (!roleA) false).sgn * (2 * v'.dot u) ≤ 3 * v'.norm := by
            rw [hs_neg]; linarith
          rcases hstep1 with ⟨s12, r12, hex, _⟩ | ⟨_, _, _, _, _, _, _, hbad⟩ | ⟨_, _, _, _, _, _, hbad, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hbad⟩
          · refine ⟨!roleA, v', u, 16, s12,
              (((r09.thenDo r10).thenDo r11).thenDo r12).weaken (by omega) (by omega),
              by omega, hex, by linarith, inLattice_subMul 1 hu_lat hv_lat, hdet_v', le_of_lt hv'_lt, ?_⟩
            rw [abs_of_neg (by rw [hcomm]; exact hneg)]; exact hred_v'
          · rcases hbad with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨hq6, _, h1⟩
            · nlinarith only [hnd_le3, hv'_pos, h1]
            · nlinarith only [hnd_le3, hv'_pos, h1]
            · nlinarith only [hnd_le3, hv'_pos, h1]
            · nlinarith only [hnd_le3, hv'_pos, h1]
            · nlinarith only [hnd_le3, hv'_pos, h1, hq6]
          · omega
          · exfalso
            rename_i q_b _ _ _ _ _ _ habs_b _
            have hq2 : 2 ≤ q_b := by
              rcases hbad with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
                ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hq6, _, _⟩ | ⟨hq6, _, _⟩ <;> omega
            rw [hs_neg, d2_subMul] at habs_b
            have hge := (abs_le.mp habs_b).2
            nlinarith only [hge, hq2, hv'_pos, hred_v']

/-! ### Exit unpack (`exit_A` idx 90..97, `exit_B` idx 121..128) & `exit_k1` (idx 129..133) -/

private def exitPackPart (isA : Bool) : List (Nat × Instr) :=
  let e := if isA then 90 else 121
  let wReg := if isA then Reg.x8 else Reg.x9
  [ (e + 0, .ADDIW .x28 wReg 0),
    (e + 1, .SUB   .x18 wReg .x28),
    (e + 2, .SRAI  .x18 .x18 32),
    (e + 3, .SD    .x11 .x28 0),
    (e + 4, .SD    .x11 .x18 8),
    (e + 5, .ADDI  .x5  .x0  1),
    (e + 6, .ADDI  .x10 .x0  0),
    (e + 7, .ECALL) ]

private theorem check_exitPack (isA : Bool) : checkList (exitPackPart isA) = true := by
  cases isA <;> decide

private lemma exitPack_mem (isA : Bool) (idx : Nat) (ins : Instr) (hm : (idx, ins) ∈ exitPackPart isA) :
    instrMatches idx ins = true :=
  instrMatches_of_mem (check_exitPack isA) hm

theorem step_exit_pack {regs : MemoryRegions} {isA : Bool} {w : Vec2} {outBase : Nat} {s : State}
    (hex : ExitInv isA w outBase s)
    (hw_lt : w.norm < 2^35)
    (halign : outBase % 8 = 0) (hhi : outBase + 16 ≤ MEMORY_BYTES)
    (hp0 : regs.permits image (word outBase).toNat 8 true = true)
    (hp1 : regs.permits image (word (outBase + 8)).toNat 8 true = true) :
    ∃ fin, GuardedRunsLE regs image s fin 7 7 ∧
      fetch image fin = some (.base .ECALL) ∧
      fin.getReg .x5 = 1#64 ∧ fin.getReg .x10 = 0#64 ∧
      fin.getMem (word outBase) = BitVec.ofInt 64 w.x ∧
      fin.getMem (word (outBase + 8)) = BitVec.ofInt 64 w.y := by
  set e := if isA then 90 else 121
  set wReg := if isA then Reg.x8 else Reg.x9
  have he_lt : e < 450 := by cases isA <;> decide
  have hbound : outBase + 8 < 2^64 := by unfold MEMORY_BYTES at hhi; omega
  have ⟨hx_b, hy_b⟩ := coords_bound_of_norm_lt hw_lt
  let s1 := execInstrBr s  (.ADDIW .x28 wReg 0)
  let s2 := execInstrBr s1 (.SUB   .x18 wReg .x28)
  let s3 := execInstrBr s2 (.SRAI  .x18 .x18 32)
  let s4 := execInstrBr s3 (.SD    .x11 .x28 0)
  let s5 := execInstrBr s4 (.SD    .x11 .x18 8)
  let s6 := execInstrBr s5 (.ADDI  .x5  .x0  1)
  let s7 := execInstrBr s6 (.ADDI  .x10 .x0  0)
  have pc1 : s1.pc = pcOf (e + 1) := by change s.pc + 4#64 = _; rw [hex.pc, pcOf_add4 e (by omega)]
  have pc2 : s2.pc = pcOf (e + 2) := by change s1.pc + 4#64 = _; rw [pc1, pcOf_add4 (e + 1) (by omega)]
  have pc3 : s3.pc = pcOf (e + 3) := by change s2.pc + 4#64 = _; rw [pc2, pcOf_add4 (e + 2) (by omega)]
  have pc4 : s4.pc = pcOf (e + 4) := by change s3.pc + 4#64 = _; rw [pc3, pcOf_add4 (e + 3) (by omega)]
  have pc5 : s5.pc = pcOf (e + 5) := by change s4.pc + 4#64 = _; rw [pc4, pcOf_add4 (e + 4) (by omega)]
  have pc6 : s6.pc = pcOf (e + 6) := by change s5.pc + 4#64 = _; rw [pc5, pcOf_add4 (e + 5) (by omega)]
  have pc7 : s7.pc = pcOf (e + 7) := by change s6.pc + 4#64 = _; rw [pc6, pcOf_add4 (e + 6) (by omega)]
  have ha1_3 : s3.getReg .x11 = word outBase := hex.a1
  have ha1_4 : s4.getReg .x11 = word outBase := hex.a1
  have haddr0 : s3.getReg .x11 + 0#64 = word outBase := by rw [ha1_3]; simp
  have haddr1 : s4.getReg .x11 + 8#64 = word (outBase + 8) := by
    rw [ha1_4]; apply BitVec.eq_of_toNat_eq
    simp [word, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hav0 : accessValid (word outBase) 8 = true := accessValid_of_nat (by omega) halign
  have hav1 : accessValid (word (outBase + 8)) 8 = true := accessValid_of_nat (by omega) (by omega)
  have r07 : GuardedRunsLE regs image s s7 7 7 :=
    (GuardedRunsLE.ordinary (fetch_of_instrMatches (exitPack_mem isA (e + 0) (.ADDIW .x28 wReg 0) (by simp [exitPackPart, e, wReg])) hex.pc (by omega)) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_instrMatches (exitPack_mem isA (e + 1) (.SUB .x18 wReg .x28) (by simp [exitPackPart, e, wReg])) pc1 (by omega)) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_instrMatches (exitPack_mem isA (e + 2) (.SRAI .x18 .x18 32) (by simp [exitPackPart, e, wReg])) pc2 (by omega)) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_instrMatches (exitPack_mem isA (e + 3) (.SD .x11 .x28 0) (by simp [exitPackPart, e, wReg])) pc3 (by omega))
        (by change regs.permits image (s3.getReg .x11 + 0#64).toNat 8 true = true; rw [haddr0]; exact hp0)
        (by change (if accessValid (s3.getReg .x11 + 0#64) 8 then some s4 else none) = some s4; rw [haddr0, hav0]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_instrMatches (exitPack_mem isA (e + 4) (.SD .x11 .x18 8) (by simp [exitPackPart, e, wReg])) pc4 (by omega))
        (by change regs.permits image (s4.getReg .x11 + 8#64).toNat 8 true = true; rw [haddr1]; exact hp1)
        (by change (if accessValid (s4.getReg .x11 + 8#64) 8 then some s5 else none) = some s5; rw [haddr1, hav1]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_instrMatches (exitPack_mem isA (e + 5) (.ADDI .x5 .x0 1) (by simp [exitPackPart, e, wReg])) pc5 (by omega)) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_instrMatches (exitPack_mem isA (e + 6) (.ADDI .x10 .x0 0) (by simp [exitPackPart, e, wReg])) pc6 (by omega)) rfl rfl)
  have hx28_1 : s1.getReg .x28 = BitVec.ofInt 64 w.x := by
    change (((s.getReg wReg).truncate 32) + ((signExtend12 0#12).truncate 32)).signExtend 64 = _
    rw [hex.wp]; exact ofInt_addiw0 hx_b.1 hx_b.2
  have hw_1 : s1.getReg wReg = BitVec.ofInt 64 (pack w) := by
    cases isA <;> exact hex.wp
  have hx18_2 : s2.getReg .x18 = BitVec.ofInt 64 (w.y * (2^32 : Nat)) := by
    change s1.getReg wReg - s1.getReg .x28 = _
    rw [hw_1, hx28_1, ofInt_sub]; unfold pack; congr 1; ring
  have hx18_3 : s3.getReg .x18 = BitVec.ofInt 64 w.y := by
    change (s2.getReg .x18).sshiftRight (32#6).toNat = _
    rw [hx18_2]; exact ofInt_srai32 hy_b.1 hy_b.2
  have hx28_3 : s3.getReg .x28 = BitVec.ofInt 64 w.x := hx28_1
  have hx18_4 : s4.getReg .x18 = BitVec.ofInt 64 w.y := hx18_3
  have hne : word (outBase + 8) ≠ word outBase := by
    intro h
    have := congrArg BitVec.toNat h
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound,
      Nat.mod_eq_of_lt (by omega : outBase < 2^64)] at this
    omega
  refine ⟨s7, r07, fetch_of_instrMatches (exitPack_mem isA (e + 7) .ECALL (by simp [exitPackPart, e, wReg])) pc7 (by omega),
    rfl, rfl, ?_, ?_⟩
  · change (s4.setMem (s4.getReg .x11 + 8#64) (s4.getReg .x18)).getMem (word outBase) = _
    rw [haddr1]
    simp only [MachineState.getMem, MachineState.setMem, beq_iff_eq, hne.symm, ↓reduceIte]
    change (s3.setMem (s3.getReg .x11 + 0#64) (s3.getReg .x28)).getMem (word outBase) = _
    rw [haddr0]
    simp only [MachineState.getMem, MachineState.setMem, beq_self_eq_true, ↓reduceIte, hx28_3]
  · change (s4.setMem (s4.getReg .x11 + 8#64) (s4.getReg .x18)).getMem (word (outBase + 8)) = _
    rw [haddr1]
    simp only [MachineState.getMem, MachineState.setMem, beq_self_eq_true, ↓reduceIte, hx18_4]

/-! ### Entry instructions (`0..22` and `45` = `R0_B_sll`, plus `exit_k1` `129..133`) -/

private def entryPart : List (Nat × Instr) :=
  [ (0,  .LD   .x8  .x10 8),
    (1,  .BEQ  .x12 .x13 (off13 1 129)),
    (2,  .LD   .x9  .x10 16),
    (3,  .LD   .x18 .x10 24),
    (4,  .LD   .x19 .x10 32),
    (5,  .MUL  .x6  .x8  .x8),
    (6,  .MUL  .x7  .x18 .x18),
    (7,  .ADD  .x20 .x6  .x7),
    (8,  .MUL  .x6  .x9  .x9),
    (9,  .MUL  .x7  .x19 .x19),
    (10, .ADD  .x21 .x6  .x7),
    (11, .MUL  .x6  .x8  .x9),
    (12, .MUL  .x7  .x18 .x19),
    (13, .ADD  .x6  .x6  .x7),
    (14, .SLLI .x18 .x18 32),
    (15, .ADD  .x8  .x8  .x18),
    (16, .SLLI .x19 .x19 32),
    (17, .ADD  .x9  .x9  .x19),
    (18, .BGE  .x6  .x0  (off13 18 21)),
    (19, .SUB  .x6  .x0  .x6),
    (20, .SUB  .x9  .x0  .x9),
    (21, .BLTU .x21 .x20 (off13 21 45)),
    (22, .SLLI .x6  .x6  1),
    (45, .SLLI .x7  .x6  1) ]

private def exitK1Part : List (Nat × Instr) :=
  [ (129, .SD   .x11 .x8  0),
    (130, .SD   .x11 .x18 8),
    (131, .ADDI .x5  .x0  1),
    (132, .ADDI .x10 .x0  0),
    (133, .ECALL) ]

private theorem check_entry : checkList entryPart = true := by decide
private theorem check_exitK1 : checkList exitK1Part = true := by decide

private lemma entry_mem (idx : Nat) (ins : Instr) (hm : (idx, ins) ∈ entryPart) :
    instrMatches idx ins = true :=
  instrMatches_of_mem check_entry hm

private lemma exitK1_mem (idx : Nat) (ins : Instr) (hm : (idx, ins) ∈ exitK1Part) :
    instrMatches idx ins = true :=
  instrMatches_of_mem check_exitK1 hm

/-- `k = 1`, `p ∈ {1, 2}` certificate run (`7 ≤ 234` cycles, `S = 13760` bits). -/
theorem run_k1 {p : Nat} (hp : 1 ≤ p ∧ p ≤ 2) (basis : Basis 1)
    (input : RiscvDimensionInput p basis) :
    let W := 234
    let S := 13760
    let result := execute image W (riscvDimensionInitial p image basis S 87967528 81863009)
      (some (dimensionRegions p 1 image S 87967528 81863009))
    result.exit = .success ∧
      HermiteShortVector 87967528 81863009 basis (riscvDimensionOutput p 1 87967528 81863009 result.state) ∧
      result.cycles ≤ W := by
  intro W S
  obtain ⟨hdet, hfit⟩ := input
  have iw : inputLimbs p = 1 := by rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  have ow : outputLimbs p 87967528 81863009 = 1 := by rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  have hout : riscvDimensionOutputBase p 1 = 0x200010 := by
    rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  have hbits : riscvDimensionEntryBits p ≤ 17 := by
    rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  have himg_sz : image.byteSize = 1400 := by
    unfold Image.byteSize; rw [image_code_length]; rfl
  set s0 := riscvDimensionInitial p image basis S 87967528 81863009
  set regs := dimensionRegions p 1 image S 87967528 81863009
  have hregs : regs = { input := (0x200000, 16), output := (0x200010, 8), scratch := (0x200018, 32) } := by
    change dimensionRegions p 1 image S 87967528 81863009 = _
    rcases hp with ⟨h1, h2⟩
    interval_cases p <;>
      simp [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, fixedSpaceBits,
        himg_sz, DIMENSION_INPUT_BASE, WORD_BITS, S, iw, ow]
  let s1 := execInstrBr s0 (.LD .x8 .x10 8)
  let s2 := execInstrBr s1 (.BEQ .x12 .x13 (off13 1 129))
  let s3 := execInstrBr s2 (.SD .x11 .x8 0)
  let s4 := execInstrBr s3 (.SD .x11 .x18 8)
  let s5 := execInstrBr s4 (.ADDI .x5 .x0 1)
  let s6 := execInstrBr s5 (.ADDI .x10 .x0 0)
  have hld0 : regs.permits image (word (DIMENSION_INPUT_BASE + 8)).toNat 8 false = true := by
    rw [hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide))
  have hst0 : regs.permits image (word 0x200010).toNat 8 true = true := by
    rw [hregs]; exact permits_of_in _ _ true (by norm_num) (Or.inr (Or.inl (by decide)))
  have hst1 : regs.permits image (word (0x200010 + 8)).toNat 8 true = true := by
    rw [hregs]; exact permits_of_in _ _ true (by norm_num) (Or.inr (Or.inr (by decide)))
  have ha0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE := rfl
  have hs1_12 : s1.getReg .x12 = 1#64 := rfl
  have hs1_13 : s1.getReg .x13 = 1#64 := by change BitVec.ofNat 64 (inputLimbs p) = 1#64; rw [iw]
  have ⟨hbeq_pc, hbeq_reg, _⟩ := execInstrBr_beq s1 .x12 .x13 (off13 1 129)
  have pc1 : s1.pc = pcOf 1 := rfl
  have pc2 : s2.pc = pcOf 129 := by
    change (execInstrBr s1 (.BEQ .x12 .x13 (off13 1 129))).pc = pcOf 129
    rw [hbeq_pc, hs1_12, hs1_13, pc1]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact pcOf_add_off13 1 129 (by omega) (by omega)
  have pc3 : s3.pc = pcOf 130 := by change s2.pc + 4#64 = _; rw [pc2]; rfl
  have pc4 : s4.pc = pcOf 131 := by change s3.pc + 4#64 = _; rw [pc3]; rfl
  have pc5 : s5.pc = pcOf 132 := by change s4.pc + 4#64 = _; rw [pc4]; rfl
  have pc6 : s6.pc = pcOf 133 := by change s5.pc + 4#64 = _; rw [pc5]; rfl
  have hs2_reg : ∀ r, s2.getReg r = s1.getReg r := hbeq_reg
  have ha1_2 : s2.getReg .x11 = word 0x200010 := by
    rw [hs2_reg]; change BitVec.ofNat 64 (riscvDimensionOutputBase p 1) = _; rw [hout]
  have ha1_3 : s3.getReg .x11 = word 0x200010 := ha1_2
  have haddr0 : s2.getReg .x11 + 0#64 = word 0x200010 := by rw [ha1_2]; simp
  have haddr1 : s3.getReg .x11 + 8#64 = word (0x200010 + 8) := by rw [ha1_3]; rfl
  have hav0 : accessValid (word 0x200010) 8 = true := accessValid_of_nat (by norm_num [MEMORY_BYTES]) (by decide)
  have hav1 : accessValid (word (0x200010 + 8)) 8 = true := accessValid_of_nat (by norm_num [MEMORY_BYTES]) (by decide)
  have r06 : GuardedRunsLE regs image s0 s6 6 6 :=
    (GuardedRunsLE.ordinary (fetch_of_instrMatches (entry_mem 0 (.LD .x8 .x10 8) (by simp [entryPart])) rfl (by omega))
      (by change regs.permits image (s0.getReg .x10 + 8#64).toNat 8 false = true; rw [ha0]; exact hld0)
      (by change (if accessValid (s0.getReg .x10 + 8#64) 8 then some s1 else none) = _
          rw [ha0, show word DIMENSION_INPUT_BASE + 8#64 = word (DIMENSION_INPUT_BASE + 8) from rfl,
            accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE])]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_instrMatches (entry_mem 1 (.BEQ .x12 .x13 (off13 1 129)) (by simp [entryPart])) pc1 (by omega)) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_instrMatches (exitK1_mem 129 (.SD .x11 .x8 0) (by simp [exitK1Part])) pc2 (by omega))
      (by change regs.permits image (s2.getReg .x11 + 0#64).toNat 8 true = true; rw [haddr0]; exact hst0)
      (by change (if accessValid (s2.getReg .x11 + 0#64) 8 then some s3 else none) = _; rw [haddr0, hav0]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_instrMatches (exitK1_mem 130 (.SD .x11 .x18 8) (by simp [exitK1Part])) pc3 (by omega))
      (by change regs.permits image (s3.getReg .x11 + 8#64).toNat 8 true = true; rw [haddr1]; exact hst1)
      (by change (if accessValid (s3.getReg .x11 + 8#64) 8 then some s4 else none) = _; rw [haddr1, hav1]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_instrMatches (exitK1_mem 131 (.ADDI .x5 .x0 1) (by simp [exitK1Part])) pc4 (by omega)) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_instrMatches (exitK1_mem 132 (.ADDI .x10 .x0 0) (by simp [exitK1Part])) pc5 (by omega)) rfl rfl)
  obtain ⟨hexit, hstate, hcyc⟩ := r06.halt_success (fuel := W)
    (fetch_of_instrMatches (exitK1_mem 133 .ECALL (by simp [exitK1Part])) pc6 (by omega)) rfl rfl (by omega)
  refine ⟨hexit, ?_, by omega⟩
  have hx8_2 : s2.getReg .x8 = BitVec.ofInt 64 (basis 0 0) := by
    rw [hs2_reg]; exact initial_entry_k1 hp image basis S 87967528 81863009
  have hne : word (0x200010 + 8) ≠ word 0x200010 := by decide
  have fm0 : s6.getMem (word 0x200010) = BitVec.ofInt 64 (basis 0 0) := by
    change (s3.setMem (s3.getReg .x11 + 8#64) (s3.getReg .x18)).getMem (word 0x200010) = _
    rw [haddr1]
    simp only [MachineState.getMem, MachineState.setMem, beq_iff_eq, hne.symm, ↓reduceIte]
    change (s2.setMem (s2.getReg .x11 + 0#64) (s2.getReg .x8)).getMem (word 0x200010) = _
    rw [haddr0]
    simp only [MachineState.getMem, MachineState.setMem, beq_self_eq_true, ↓reduceIte, hx8_2]
  have hdec : riscvDimensionOutput p 1 87967528 81863009 (execute image W s0 (some regs)).state =
      fun _ => basis 0 0 := by
    funext i; fin_cases i
    simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, Nat.mul_zero,
      hout, hstate]
    rw [fm0]
    have h0 := hfit 0 0
    have h17 : (2 ^ riscvDimensionEntryBits p : Nat) ≤ 2^17 := Nat.pow_le_pow_right (by omega) hbits
    exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  rw [hdec]
  have hnz : basis 0 0 ≠ 0 := by simpa [Matrix.det_fin_one] using hdet
  refine ⟨fun h => hnz (congrFun h 0), ⟨fun _ => 1, fun i => by fin_cases i; simp⟩, ?_⟩
  unfold HermiteLengthBound
  have hsq : squaredNorm (fun _ : Fin 1 => basis 0 0) = (basis 0 0)^2 := by simp [squaredNorm]
  rw [hsq, show ((1 : Nat) : ℝ) = 1 by norm_num, inv_one, Real.rpow_one, Matrix.det_fin_one,
    Int.cast_pow, Real.sqrt_sq_eq_abs, ← Int.cast_abs]
  have habs_nn : (0 : ℝ) ≤ ((|basis 0 0| : Int) : ℝ) := by exact_mod_cast abs_nonneg (basis 0 0)
  have hratio : (1 : ℝ) ≤ (87967528 : ℝ) / (81863009 : ℝ) := by norm_num
  norm_num only [Nat.cast_ofNat]
  nlinarith

/-- Entry arithmetic + packing + sign/norm normalization (insns 5..22 + 45), costing ≤ 24 cycles
from state `s5` (after the 5-cycle load+beq prefix, so total entry ≤ 29 cycles!). -/
private theorem step_entry_arith {regs : MemoryRegions} {basis : Basis 2}
    {u0 v0 : Vec2} {outBase : Nat} {s5 : State}
    (hdet : basis.det ≠ 0)
    (hpc : s5.pc = pcOf 5)
    (ha1 : s5.getReg .x11 = BitVec.ofNat 64 outBase)
    (hx8 : s5.getReg .x8 = BitVec.ofInt 64 u0.x)
    (hx9 : s5.getReg .x9 = BitVec.ofInt 64 v0.x)
    (hx18 : s5.getReg .x18 = BitVec.ofInt 64 u0.y)
    (hx19 : s5.getReg .x19 = BitVec.ofInt 64 v0.y)
    (hu_lat : InLattice basis (vecToFin2 u0)) (hv_lat : InLattice basis (vecToFin2 v0))
    (hdet_uv : |u0.det v0| = |basis.det|)
    (hnu_lim : u0.norm ≤ 2 * 131071^2) (hnv_lim : v0.norm ≤ 2 * 131071^2) :
    ∃ (roleA : Bool) (u v : Vec2) (ce : Nat) (se : State),
      GuardedRunsLE regs image s5 se ce ce ∧ ce ≤ 24 ∧
      se.pc = pcOf (if roleA then 23 else 46) ∧
      se.getReg .x11 = BitVec.ofNat 64 outBase ∧
      se.getReg (stateCfg roleA true).uReg = BitVec.ofInt 64 (pack u) ∧
      se.getReg (stateCfg roleA true).vReg = BitVec.ofInt 64 (pack v) ∧
      se.getReg (stateCfg roleA true).nuReg = BitVec.ofInt 64 u.norm ∧
      se.getReg (stateCfg roleA true).nvReg = BitVec.ofInt 64 v.norm ∧
      se.getReg (stateCfg roleA true).dinReg = BitVec.ofInt 64 (2 * u.dot v) ∧
      InLattice basis (vecToFin2 u) ∧ InLattice basis (vecToFin2 v) ∧
      |u.det v| = |basis.det| ∧
      1 ≤ u.norm ∧ u.norm ≤ v.norm ∧ v.norm ≤ 2 * 131071^2 ∧ 0 ≤ 2 * u.dot v := by
  -- Insns 5..17: nu, nv, dot, pack up, pack vp (19 cycles!)
  obtain ⟨s6, r6, pc6, hx6_6, reg6⟩ := run_mul regs (entry_mem 5 (.MUL .x6 .x8 .x8) (by simp [entryPart])) hpc (by omega) (by decide)
  obtain ⟨s7, r7, pc7, hx7_7, reg7⟩ := run_mul regs (entry_mem 6 (.MUL .x7 .x18 .x18) (by simp [entryPart])) pc6 (by omega) (by decide)
  obtain ⟨s8, r8, pc8, hx20_8, reg8⟩ := run_add regs (entry_mem 7 (.ADD .x20 .x6 .x7) (by simp [entryPart])) pc7 (by omega) (by decide)
  obtain ⟨s9, r9, pc9, hx6_9, reg9⟩ := run_mul regs (entry_mem 8 (.MUL .x6 .x9 .x9) (by simp [entryPart])) pc8 (by omega) (by decide)
  obtain ⟨s10, r10, pc10, hx7_10, reg10⟩ := run_mul regs (entry_mem 9 (.MUL .x7 .x19 .x19) (by simp [entryPart])) pc9 (by omega) (by decide)
  obtain ⟨s11, r11, pc11, hx21_11, reg11⟩ := run_add regs (entry_mem 10 (.ADD .x21 .x6 .x7) (by simp [entryPart])) pc10 (by omega) (by decide)
  obtain ⟨s12, r12, pc12, hx6_12, reg12⟩ := run_mul regs (entry_mem 11 (.MUL .x6 .x8 .x9) (by simp [entryPart])) pc11 (by omega) (by decide)
  obtain ⟨s13, r13, pc13, hx7_13, reg13⟩ := run_mul regs (entry_mem 12 (.MUL .x7 .x18 .x19) (by simp [entryPart])) pc12 (by omega) (by decide)
  obtain ⟨s14, r14, pc14, hx6_14, reg14⟩ := run_add regs (entry_mem 13 (.ADD .x6 .x6 .x7) (by simp [entryPart])) pc13 (by omega) (by decide)
  obtain ⟨s15, r15, pc15, hx18_15, reg15⟩ := run_slli regs (entry_mem 14 (.SLLI .x18 .x18 32) (by simp [entryPart])) pc14 (by omega) (by decide)
  obtain ⟨s16, r16, pc16, hx8_16, reg16⟩ := run_add regs (entry_mem 15 (.ADD .x8 .x8 .x18) (by simp [entryPart])) pc15 (by omega) (by decide)
  obtain ⟨s17, r17, pc17, hx19_17, reg17⟩ := run_slli regs (entry_mem 16 (.SLLI .x19 .x19 32) (by simp [entryPart])) pc16 (by omega) (by decide)
  obtain ⟨s18, r18, pc18, hx9_18, reg18⟩ := run_add regs (entry_mem 17 (.ADD .x9 .x9 .x19) (by simp [entryPart])) pc17 (by omega) (by decide)
  have r5_18 : GuardedRunsLE regs image s5 s18 19 19 :=
    ((((((((((((r6.thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo
      r13).thenDo r14).thenDo r15).thenDo r16).thenDo r17).thenDo r18).weaken (by omega) (by omega)
  have hv20_8 : s8.getReg .x20 = BitVec.ofInt 64 u0.norm := by
    rw [hx20_8, reg7 _ (by decide), hx6_6, hx7_7, reg6 _ (by decide), hx8, hx18, ofInt_mul, ofInt_mul, ofInt_add]
    unfold Vec2.norm; congr 1; ring
  have hv21_11 : s11.getReg .x21 = BitVec.ofInt 64 v0.norm := by
    rw [hx21_11, reg10 _ (by decide), hx6_9, reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx9,
      hx7_10, reg9 _ (by decide), reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx19,
      ofInt_mul, ofInt_mul, ofInt_add]
    unfold Vec2.norm; congr 1; ring
  have hv6_14 : s14.getReg .x6 = BitVec.ofInt 64 (u0.dot v0) := by
    rw [hx6_14, reg13 _ (by decide), hx6_12,
      reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx8,
      reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx9,
      hx7_13, reg12 _ (by decide), reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx18,
      reg12 _ (by decide), reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx19,
      ofInt_mul, ofInt_mul, ofInt_add]
    rfl
  have hv8_16 : s16.getReg .x8 = BitVec.ofInt 64 (pack u0) := by
    rw [hx8_16, reg15 _ (by decide), reg14 _ (by decide), reg13 _ (by decide), reg12 _ (by decide),
      reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx8,
      hx18_15, reg14 _ (by decide), reg13 _ (by decide), reg12 _ (by decide), reg11 _ (by decide),
      reg10 _ (by decide), reg9 _ (by decide), reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx18,
      ofInt_slli, ofInt_add]
    unfold pack; congr 1
  have hv9_18 : s18.getReg .x9 = BitVec.ofInt 64 (pack v0) := by
    rw [hx9_18, reg17 _ (by decide), reg16 _ (by decide), reg15 _ (by decide), reg14 _ (by decide),
      reg13 _ (by decide), reg12 _ (by decide), reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide),
      reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx9,
      hx19_17, reg16 _ (by decide), reg15 _ (by decide), reg14 _ (by decide), reg13 _ (by decide),
      reg12 _ (by decide), reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8 _ (by decide),
      reg7 _ (by decide), reg6 _ (by decide), hx19, ofInt_slli, ofInt_add]
    unfold pack; congr 1
  have hs18_a1 : s18.getReg .x11 = BitVec.ofNat 64 outBase := by
    rw [reg18 _ (by decide), reg17 _ (by decide), reg16 _ (by decide), reg15 _ (by decide), reg14 _ (by decide),
      reg13 _ (by decide), reg12 _ (by decide), reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide),
      reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), ha1]
  have hs18_x8 : s18.getReg .x8 = BitVec.ofInt 64 (pack u0) := by
    rw [reg18 _ (by decide), reg17 _ (by decide), hv8_16]
  have hs18_x20 : s18.getReg .x20 = BitVec.ofInt 64 u0.norm := by
    rw [reg18 _ (by decide), reg17 _ (by decide), reg16 _ (by decide), reg15 _ (by decide), reg14 _ (by decide),
      reg13 _ (by decide), reg12 _ (by decide), reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), hv20_8]
  have hs18_x21 : s18.getReg .x21 = BitVec.ofInt 64 v0.norm := by
    rw [reg18 _ (by decide), reg17 _ (by decide), reg16 _ (by decide), reg15 _ (by decide), reg14 _ (by decide),
      reg13 _ (by decide), reg12 _ (by decide), hv21_11]
  have hs18_x6 : s18.getReg .x6 = BitVec.ofInt 64 (u0.dot v0) := by
    rw [reg18 _ (by decide), reg17 _ (by decide), reg16 _ (by decide), reg15 _ (by decide), hv6_14]
  -- Normalize dot >= 0 (insns 18..20, costing 1 or 3 cycles -> total ≤ 22 cycles at pc = 21!)
  have hdot_abs : |u0.dot v0| ≤ 2 * 131071^2 := by
    have hcs := vec_cauchy_schwarz u0 v0
    have hsq : (u0.dot v0)^2 ≤ (2 * 131071^2)^2 := by nlinarith [u0.norm_nonneg, v0.norm_nonneg]
    nlinarith [sq_abs (u0.dot v0), abs_nonneg (u0.dot v0)]
  have h63 : (2 * 131071^2 : Int) < 2^63 := by norm_num
  have h64 : (2 * 131071^2 : Int) < 2^64 := by norm_num
  have hstep_sign : ∃ (v1 : Vec2) (cs : Nat) (s21 : State),
      GuardedRunsLE regs image s18 s21 cs cs ∧ cs ≤ 3 ∧ s21.pc = pcOf 21 ∧
      s21.getReg .x11 = BitVec.ofNat 64 outBase ∧
      s21.getReg .x8 = BitVec.ofInt 64 (pack u0) ∧
      s21.getReg .x9 = BitVec.ofInt 64 (pack v1) ∧
      s21.getReg .x20 = BitVec.ofInt 64 u0.norm ∧
      s21.getReg .x21 = BitVec.ofInt 64 v1.norm ∧
      s21.getReg .x6 = BitVec.ofInt 64 (u0.dot v1) ∧
      InLattice basis (vecToFin2 v1) ∧ |u0.det v1| = |basis.det| ∧
      v1.norm = v0.norm ∧ 0 ≤ u0.dot v1 := by
    obtain ⟨s19, r19, pc19, reg19⟩ := run_bge regs (entry_mem 18 (.BGE .x6 .x0 (off13 18 21)) (by simp [entryPart])) pc18 (by omega) (by omega)
    have hslt_dot : (s18.getReg .x6).slt (s18.getReg .x0) = true ↔ u0.dot v0 < 0 := by
      rw [hs18_x6, show s18.getReg .x0 = BitVec.ofInt 64 0 from rfl]
      exact ofInt_slt_iff (by linarith [(abs_le.mp hdot_abs).1]) (by linarith [(abs_le.mp hdot_abs).2]) (by norm_num) (by norm_num)
    by_cases hnn : 0 ≤ u0.dot v0
    · have hnot : ¬ (s18.getReg .x6).slt (s18.getReg .x0) = true := by rw [hslt_dot]; omega
      simp only [hnot, ↓reduceIte] at pc19
      exact ⟨v0, 1, s19, r19, by omega, pc19, by rw [reg19]; exact hs18_a1,
        by rw [reg19]; exact hs18_x8, by rw [reg19]; exact hv9_18,
        by rw [reg19]; exact hs18_x20, by rw [reg19]; exact hs18_x21,
        by rw [reg19]; exact hs18_x6, hv_lat, hdet_uv, rfl, hnn⟩
    · have hneg : u0.dot v0 < 0 := by omega
      have hslt : (s18.getReg .x6).slt (s18.getReg .x0) = true := hslt_dot.mpr hneg
      simp only [hslt, not_true_eq_false, ↓reduceIte] at pc19
      obtain ⟨s20, r20, pc20, hx6_20, reg20⟩ := run_sub regs (entry_mem 19 (.SUB .x6 .x0 .x6) (by simp [entryPart])) pc19 (by omega) (by decide)
      obtain ⟨s21, r21, pc21, hx9_21, reg21⟩ := run_sub regs (entry_mem 20 (.SUB .x9 .x0 .x9) (by simp [entryPart])) pc20 (by omega) (by decide)
      let v1 : Vec2 := ⟨-v0.x, -v0.y⟩
      have hnv1 : v1.norm = v0.norm := by unfold v1 Vec2.norm; ring
      have hdot1 : u0.dot v1 = -(u0.dot v0) := by unfold v1 Vec2.dot; ring
      have hdet1 : |u0.det v1| = |basis.det| := by
        rw [show u0.det v1 = -(u0.det v0) by unfold v1 Vec2.det; ring, abs_neg, hdet_uv]
      have hpack1 : pack v1 = -(pack v0) := by unfold v1 pack; ring
      refine ⟨v1, 3, s21, ((r19.thenDo r20).thenDo r21).weaken (by omega) (by omega), by omega, pc21,
        by rw [reg21 _ (by decide), reg20 _ (by decide), reg19]; exact hs18_a1,
        by rw [reg21 _ (by decide), reg20 _ (by decide), reg19]; exact hs18_x8,
        by rw [hx9_21, show s20.getReg .x0 = 0#64 from rfl, reg20 _ (by decide), reg19, hv9_18, ofInt_neg, ← hpack1],
        by rw [reg21 _ (by decide), reg20 _ (by decide), reg19]; exact hs18_x20,
        by rw [reg21 _ (by decide), reg20 _ (by decide), reg19, hnv1]; exact hs18_x21,
        by rw [reg21 _ (by decide), hx6_20, show s19.getReg .x0 = 0#64 from rfl, reg19, hs18_x6, ofInt_neg, ← hdot1],
        inLattice_neg hv_lat, hdet1, hnv1, by linarith⟩
  obtain ⟨v1, cs, s21, rs, hcs, pc21, ha1_21, hx8_21, hx9_21, hx20_21, hx21_21, hx6_21, hv1_lat, hdet1, hnv1_eq, hdot1_nn⟩ := hstep_sign
  -- Sort by norm (insn 21 + insn 22 or 45: 2 cycles -> total ≤ 24 cycles!)
  obtain ⟨s22, r22, pc22, reg22⟩ := run_bltu regs (entry_mem 21 (.BLTU .x21 .x20 (off13 21 45)) (by simp [entryPart])) pc21 (by omega) (by omega)
  have hult_nv : (s21.getReg .x21).ult (s21.getReg .x20) = true ↔ v1.norm < u0.norm := by
    rw [hx21_21, hx20_21]
    exact ofInt_ult_iff v1.norm_nonneg (by linarith) u0.norm_nonneg (by linarith)
  have hnu0_pos : 1 ≤ u0.norm := norm_pos_of_det_ne_zero (by
    intro h0; rw [h0, abs_zero] at hdet1; exact hdet (abs_eq_zero.mp hdet1.symm))
  have hnv1_pos : 1 ≤ v1.norm := norm_pos_of_det_ne_zero (by
    intro h0; have : u0.det v1 = 0 := by
      have : v1.det u0 = 0 := h0; unfold Vec2.det at this ⊢; linarith
    rw [this, abs_zero] at hdet1; exact hdet (abs_eq_zero.mp hdet1.symm))
  by_cases hlt : v1.norm < u0.norm
  · -- Branch to 45 (`R0_B_sll`): SLLI x7, x6, 1 -> pc = 46 (`R0_B`), roleA = false!
    have hbr : (s21.getReg .x21).ult (s21.getReg .x20) = true := hult_nv.mpr hlt
    simp only [hbr, ↓reduceIte] at pc22
    obtain ⟨s23, r23, pc23, hx7_23, reg23⟩ := run_slli regs (entry_mem 45 (.SLLI .x7 .x6 1) (by simp [entryPart])) pc22 (by omega) (by decide)
    refine ⟨false, v1, u0, 19 + cs + 2, s23,
      (((r5_18.thenDo rs).thenDo r22).thenDo r23).weaken (by omega) (by omega), by omega, pc23,
      by rw [reg23 _ (by decide), reg22]; exact ha1_21,
      by rw [reg23 _ (by decide), reg22]; exact hx9_21,
      by rw [reg23 _ (by decide), reg22]; exact hx8_21,
      by rw [reg23 _ (by decide), reg22]; exact hx21_21,
      by rw [reg23 _ (by decide), reg22]; exact hx20_21, ?_,
      hv1_lat, hu_lat, by rw [show v1.det u0 = -(u0.det v1) by unfold Vec2.det; ring, abs_neg, hdet1],
      hnv1_pos, le_of_lt hlt, hnu_lim, by rw [Vec2.dot_comm]; linarith⟩
    change s23.getReg .x7 = BitVec.ofInt 64 (2 * v1.dot u0)
    rw [hx7_23, reg22, hx6_21, ofInt_slli, Vec2.dot_comm]; congr 1; norm_num; ring
  · -- Fall through to 22: SLLI x6, x6, 1 -> pc = 23 (`R0_A`), roleA = true!
    have hle : u0.norm ≤ v1.norm := by omega
    have hnot : ¬ (s21.getReg .x21).ult (s21.getReg .x20) = true := by rw [hult_nv]; omega
    simp only [hnot, ↓reduceIte] at pc22
    obtain ⟨s23, r23, pc23, hx6_23, reg23⟩ := run_slli regs (entry_mem 22 (.SLLI .x6 .x6 1) (by simp [entryPart])) pc22 (by omega) (by decide)
    refine ⟨true, u0, v1, 19 + cs + 2, s23,
      (((r5_18.thenDo rs).thenDo r22).thenDo r23).weaken (by omega) (by omega), by omega, pc23,
      by rw [reg23 _ (by decide), reg22]; exact ha1_21,
      by rw [reg23 _ (by decide), reg22]; exact hx8_21,
      by rw [reg23 _ (by decide), reg22]; exact hx9_21,
      by rw [reg23 _ (by decide), reg22]; exact hx20_21,
      by rw [reg23 _ (by decide), reg22]; exact hx21_21, ?_,
      hu_lat, hv1_lat, hdet1, hnu0_pos, hle, by linarith, by linarith⟩
    change s23.getReg .x6 = BitVec.ofInt 64 (2 * u0.dot v1)
    rw [hx6_23, reg22, hx6_21, ofInt_slli]; congr 1; norm_num; ring

/-- `k = 2`, `p = 2` certificate run (`W = 234` cycles, `S = 13760` bits)! -/
theorem run_k2 (basis : Basis 2) (input : RiscvDimensionInput 2 basis) :
    let W := 234
    let S := 13760
    let result := execute image W (riscvDimensionInitial 2 image basis S 87967528 81863009)
      (some (dimensionRegions 2 2 image S 87967528 81863009))
    result.exit = .success ∧
      HermiteShortVector 87967528 81863009 basis (riscvDimensionOutput 2 2 87967528 81863009 result.state) ∧
      result.cycles ≤ W := by
  intro W S
  obtain ⟨hdet, hfit⟩ := input
  have iw : inputLimbs 2 = 1 := by decide
  have ow : outputLimbs 2 87967528 81863009 = 1 := by decide
  have hbits : riscvDimensionEntryBits 2 = 17 := by decide
  rw [hbits] at hfit
  have himg_sz : image.byteSize = 1400 := by
    unfold Image.byteSize; rw [image_code_length]; rfl
  have hregs : dimensionRegions 2 2 image S 87967528 81863009 =
      { input := (0x200000, 40), output := (0x200028, 16), scratch := (0x200038, 0) } := by
    simp [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, fixedSpaceBits,
      himg_sz, DIMENSION_INPUT_BASE, WORD_BITS, S, iw, ow]
  have hout : riscvDimensionOutputBase 2 2 = 0x200028 := by decide
  set s0 := riscvDimensionInitial 2 image basis S 87967528 81863009
  set regs := dimensionRegions 2 2 image S 87967528 81863009
  have hld0 : regs.permits image (word (DIMENSION_INPUT_BASE + 8)).toNat 8 false = true := by
    rw [show regs = _ from hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide))
  have hld1 : regs.permits image (word (DIMENSION_INPUT_BASE + 16)).toNat 8 false = true := by
    rw [show regs = _ from hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide))
  have hld2 : regs.permits image (word (DIMENSION_INPUT_BASE + 24)).toNat 8 false = true := by
    rw [show regs = _ from hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide))
  have hld3 : regs.permits image (word (DIMENSION_INPUT_BASE + 32)).toNat 8 false = true := by
    rw [show regs = _ from hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide))
  have hst0 : regs.permits image (word 0x200028).toNat 8 true = true := by
    rw [show regs = _ from hregs]; exact permits_of_in _ _ true (by norm_num) (Or.inr (Or.inl (by decide)))
  have hst1 : regs.permits image (word (0x200028 + 8)).toNat 8 true = true := by
    rw [show regs = _ from hregs]; exact permits_of_in _ _ true (by norm_num) (Or.inr (Or.inl (by decide)))
  -- First 5 instructions: LD x8, BEQ (not taken), LD x9, LD x18, LD x19 (5 cycles, opaque!)
  have ha0_0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE := rfl
  have ha1_0 : s0.getReg .x11 = word 0x200028 := by
    change BitVec.ofNat 64 (riscvDimensionOutputBase 2 2) = _; rw [hout]
  have hx12_0 : s0.getReg .x12 = 2#64 := rfl
  have hx13_0 : s0.getReg .x13 = 1#64 := by change BitVec.ofNat 64 (inputLimbs 2) = 1#64; rw [iw]
  have hpc0 : s0.pc = pcOf 0 := rfl
  obtain ⟨s1, r1, pc1, hx8_1, reg1, mem1⟩ := run_ld regs (entry_mem 0 (.LD .x8 .x10 8) (by simp [entryPart])) hpc0
    (by omega) (by decide) (by rw [ha0_0]; rfl) hld0 (accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE]))
  obtain ⟨s2, r2, pc2, reg2, mem2⟩ := run_beq regs (entry_mem 1 (.BEQ .x12 .x13 (off13 1 129)) (by simp [entryPart])) pc1 (by omega) (by omega)
  have hneq12 : (s1.getReg .x12 == s1.getReg .x13) = false := by
    rw [reg1 .x12 (by decide), reg1 .x13 (by decide), hx12_0, hx13_0]; decide
  simp only [hneq12, Bool.false_eq_true, ↓reduceIte] at pc2
  have ha0_2 : s2.getReg .x10 = word DIMENSION_INPUT_BASE := by rw [reg2, reg1 .x10 (by decide), ha0_0]
  obtain ⟨s3, r3, pc3, hx9_3, reg3, mem3⟩ := run_ld regs (entry_mem 2 (.LD .x9 .x10 16) (by simp [entryPart])) pc2
    (by omega) (by decide) (by rw [ha0_2]; rfl) hld1 (accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE]))
  have ha0_3 : s3.getReg .x10 = word DIMENSION_INPUT_BASE := by rw [reg3 .x10 (by decide), ha0_2]
  obtain ⟨s4, r4, pc4, hx18_4, reg4, mem4⟩ := run_ld regs (entry_mem 3 (.LD .x18 .x10 24) (by simp [entryPart])) pc3
    (by omega) (by decide) (by rw [ha0_3]; rfl) hld2 (accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE]))
  have ha0_4 : s4.getReg .x10 = word DIMENSION_INPUT_BASE := by rw [reg4 .x10 (by decide), ha0_3]
  obtain ⟨s5, r5, pc5, hx19_5_raw, reg5, _⟩ := run_ld regs (entry_mem 4 (.LD .x19 .x10 32) (by simp [entryPart])) pc4
    (by omega) (by decide) (by rw [ha0_4]; rfl) hld3 (accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE]))
  have r05 : GuardedRunsLE regs image s0 s5 5 5 :=
    ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).weaken (by omega) (by omega)
  let u0 : Vec2 := ⟨basis 0 0, basis 1 0⟩
  let v0 : Vec2 := ⟨basis 0 1, basis 1 1⟩
  have hmem0 : s0.getMem (word (DIMENSION_INPUT_BASE + 8)) = BitVec.ofInt 64 (basis 0 0) :=
    initial_entry_k2 image basis S 87967528 81863009 0 0
  have hmem1 : s0.getMem (word (DIMENSION_INPUT_BASE + 16)) = BitVec.ofInt 64 (basis 0 1) :=
    initial_entry_k2 image basis S 87967528 81863009 0 1
  have hmem2 : s0.getMem (word (DIMENSION_INPUT_BASE + 24)) = BitVec.ofInt 64 (basis 1 0) :=
    initial_entry_k2 image basis S 87967528 81863009 1 0
  have hmem3 : s0.getMem (word (DIMENSION_INPUT_BASE + 32)) = BitVec.ofInt 64 (basis 1 1) :=
    initial_entry_k2 image basis S 87967528 81863009 1 1
  have ha1_5 : s5.getReg .x11 = BitVec.ofNat 64 0x200028 := by
    rw [reg5 _ (by decide), reg4 _ (by decide), reg3 _ (by decide), reg2, reg1 _ (by decide), ha1_0]
  have hx8_5 : s5.getReg .x8 = BitVec.ofInt 64 u0.x := by
    rw [reg5 _ (by decide), reg4 _ (by decide), reg3 _ (by decide), reg2, hx8_1]; exact hmem0
  have hx9_5 : s5.getReg .x9 = BitVec.ofInt 64 v0.x := by
    rw [reg5 _ (by decide), reg4 _ (by decide), hx9_3, mem2, mem1]; exact hmem1
  have hx18_5 : s5.getReg .x18 = BitVec.ofInt 64 u0.y := by
    rw [reg5 _ (by decide), hx18_4, mem3, mem2, mem1]; exact hmem2
  have hx19_5 : s5.getReg .x19 = BitVec.ofInt 64 v0.y := by
    rw [hx19_5_raw, mem4, mem3, mem2, mem1]; exact hmem3
  have hu0_lat : InLattice basis (vecToFin2 u0) :=
    ⟨fun j => match j with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0, fun i => by fin_cases i <;> simp [vecToFin2, u0]⟩
  have hv0_lat : InLattice basis (vecToFin2 v0) :=
    ⟨fun j => match j with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1, fun i => by fin_cases i <;> simp [vecToFin2, v0]⟩
  have hdet0 : |u0.det v0| = |basis.det| :=
    congrArg abs (show u0.det v0 = basis.det by simp only [u0, v0, Vec2.det, Matrix.det_fin_two]; ring)
  have hnorm_lim : ∀ j : Fin 2, (basis 0 j)^2 + (basis 1 j)^2 ≤ 2 * 131071^2 := fun j => by
    have h0 := hfit 0 j; have h1 := hfit 1 j
    have ha0 : |basis 0 j| ≤ 131071 := by rw [← Int.natCast_natAbs]; omega
    have ha1 : |basis 1 j| ≤ 131071 := by rw [← Int.natCast_natAbs]; omega
    have hs0 : (basis 0 j)^2 ≤ 131071^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha0 2
    have hs1 : (basis 1 j)^2 ≤ 131071^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha1 2
    linarith only [hs0, hs1]
  obtain ⟨roleA, u, v, ce, se, rentry, hce, pce, ha1e, hue, hve, hnue, hnve, hd2e,
      hu_lat, hv_lat, hdet_uv, hnu1, hle_uv, hnv_lim, hd2_nn⟩ :=
    step_entry_arith hdet pc5 ha1_5 hx8_5 hx9_5 hx18_5 hx19_5 hu0_lat hv0_lat hdet0 (hnorm_lim 0) (hnorm_lim 1)
  obtain ⟨isA, w, w', crun, sex, rrun, hcrun, hex, hw_lt, hw_lat, hw_det, hw_le, hw_red⟩ :=
    step_R0_and_loop hdet pce ha1e hue hve hnue hnve hd2e hu_lat hv_lat hdet_uv hnu1 hle_uv hnv_lim hd2_nn
  obtain ⟨fin, rexit, fecall, fx5, fx10, fm0, fm1⟩ :=
    step_exit_pack hex hw_lt (by decide) (by norm_num [MEMORY_BYTES]) hst0 hst1
  have htot := (((r05.thenDo rentry).thenDo rrun).thenDo rexit).weaken (by omega : 5 + ce + crun + 7 ≤ 233) (by omega : 5 + ce + crun + 7 ≤ 233)
  obtain ⟨hexit, hstate, hcyc⟩ := htot.halt_success (fuel := W) fecall fx5 fx10 (by omega)
  refine ⟨hexit, ?_, by omega⟩
  have ⟨hx_b, hy_b⟩ := coords_bound_of_norm_lt hw_lt
  have hdec : riscvDimensionOutput 2 2 87967528 81863009 (execute image W s0 (some regs)).state =
      vecToFin2 w := by
    funext i; fin_cases i
    · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, Nat.mul_zero,
        hout, hstate, vecToFin2]
      rw [fm0]; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
    · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero,
        hout, hstate, vecToFin2]
      rw [fm1]; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  rw [hdec]
  exact reduced_short basis w w' hw_det hdet hw_lat hw_le hw_red

end HermiteSVP.Fast244
