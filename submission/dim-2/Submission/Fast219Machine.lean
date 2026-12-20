import Submission.Fast219Step

namespace HermiteSVP.Fast219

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
    (hlt : idx < 700) (hnz : rd ≠ .x0)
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
    (h1 : idx < 700) (h2 : tgt < 700) :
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

private lemma norm_pos_of_det_ne_zero {u v : Vec2} (h : u.det v ≠ 0) : 1 ≤ u.norm := by
  unfold Vec2.norm
  by_contra hlt
  have h0 : u.x ^ 2 + u.y ^ 2 ≤ 0 := by omega
  have hx : u.x = 0 := by nlinarith [sq_nonneg u.x, sq_nonneg u.y]
  have hy : u.y = 0 := by nlinarith [sq_nonneg u.x, sq_nonneg u.y]
  apply h; unfold Vec2.det; rw [hx, hy]; ring

private lemma det_swap_subMul (u v : Vec2) (q : Int) :
    |(v.subMul q u).det u| = |u.det v| := by
  have h1 : (v.subMul q u).det u = -(u.det (v.subMul q u)) := by unfold Vec2.det; ring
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

/-! ### Strong induction for the main 4-state SWAR Gauss loop with 3-bucket `LoopBudget` -/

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
      ⟨s', r12, hex, hv'_lt, hd2_gt3, hd2'_le0⟩ |
      ⟨q, np, tc, s', rtc, hinv', hv'_lt, hd2'_abs, hsign, hq2p, hq2b, hq3b, hq4b, hcases⟩
    · -- Case 1: early exit (5 cyc)
      obtain ⟨v', hdv', hle', hred'⟩ := early_exit_reduced u v hnu1 hlt_uv hd2_abs_nv hd2_le3
      refine ⟨roleA, u, v', 5, s', r5, hex, Or.inl ⟨rfl, hd2_le3⟩,
        by linarith, hu_lat, by rw [hdv']; exact hdet_uv, hle', hred'⟩
    · -- Case 2: exitU after q ≥ 2 with nv' ≥ nu
      set v' := v.subMul (c.sgn * q) u
      have hnv'_eq : v'.norm = v.norm - q * (|2 * u.dot v| - q * u.norm) := by
        dsimp only [v']; rw [Vec2.norm_subMul, habs_d2]
        rcases hsgn with h | h <;> rw [h] <;> ring
      have hbud : LoopBudget tc u v := by
        rw [hnv'_eq] at hge_u
        rcases hcases with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ |
          ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨hq10, rfl, h1⟩
        · exact Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; exact h1, hge_u⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; exact h1, hge_u⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; exact h1, hge_u⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; exact h1, hge_u⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; exact h1, hge_u⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; exact h1, hge_u⟩)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; exact h1, hge_u⟩))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; exact h1, hge_u⟩)))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [habs_d2]; exact h1, hge_u⟩))))))))))
        · have hv91 : 91 * u.norm ≤ v.norm := by
            have hd : (2 * q - 1) * u.norm ≤ |2 * u.dot v| := by rw [habs_d2]; exact h1
            have h1' : q * (q - 1) * u.norm ≤ q * (|2 * u.dot v| - q * u.norm) := by nlinarith
            have h2' : 90 ≤ q * (q - 1) := by nlinarith
            nlinarith
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hv91⟩)))))))))))
      refine ⟨roleA, u, v', tc, s', rtc, hex, hbud, by linarith, hu_lat,
        by rw [Vec2.det_subMul]; exact hdet_uv, hge_u, hd2'_abs⟩
    · -- Case 3: q = 2 sign-preservation exitV (12 cyc)
      set v' := v.subMul (c.sgn * 2) u
      have hdet_v' : |v'.det u| = |basis.det| := by rw [det_swap_subMul, hdet_uv]
      have hv'_pos : 1 ≤ v'.norm := norm_pos_of_det_ne_zero (by
        intro h0; rw [h0, abs_zero] at hdet_v'; exact hdet (abs_eq_zero.mp hdet_v'.symm))
      have hred_v' : |2 * v'.dot u| ≤ v'.norm := by
        rw [Vec2.dot_comm]; exact q2_sign_exit u v c.sgn hsgn hd2_abs_nv hd2_gt3 hd2'_le0
      have hnu2 : 2 ≤ u.norm := by omega
      refine ⟨!roleA, v', u, 12, s', r12, hex,
        Or.inr (Or.inr (Or.inl ⟨rfl, hnu2, by rw [habs_d2]; exact hd2_gt3⟩)),
        by linarith, inLattice_subMul _ hu_lat hv_lat, hdet_v', le_of_lt hv'_lt, hred_v'⟩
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
      have hnv'_eq : v'.norm = v.norm - q * (|2 * u.dot v| - q * u.norm) := by
        dsimp only [v']; rw [Vec2.norm_subMul, habs_d2]; rcases hsgn with h | h <;> rw [h] <;> ring
      have hnb_cur : NontermBucket u v := by
        unfold NontermBucket
        by_cases hq2 : q = 2
        · subst hq2; left
          have hb := hq2b rfl
          rw [habs_d2]; exact ⟨hb.1, hb.2, by rw [hnv'_eq, habs_d2] at hv'_lt; linarith⟩
        · by_cases hq3 : q = 3
          · subst hq3; right; left
            have hb := hq3b rfl
            rw [habs_d2]; exact ⟨hb.1, hb.2, by rw [hnv'_eq, habs_d2] at hv'_lt; linarith⟩
          · right; right
            have hq4 : 4 ≤ q := by
              rcases hcases with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
                ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
                ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hq10, _, _⟩ | ⟨hq10, _, _⟩ <;> omega
            rw [habs_d2]; exact hq4b hq4
      have hd2_bucket :
          (q = 2 → |2 * u.dot v| < 5 * u.norm) ∧
          (q = 3 → 5 * u.norm ≤ |2 * u.dot v| ∧ |2 * u.dot v| < 7 * u.norm) ∧
          (4 ≤ q → 7 * u.norm ≤ |2 * u.dot v|) := by
        rw [habs_d2]; exact ⟨fun h => (hq2b h).2, hq3b, hq4b⟩
      have hq2_dpos : q = 2 → 1 ≤ |2 * u.dot v'| := fun h => by
        have hp := hq2p h
        have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
        rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul],
          abs_of_nonneg (by linarith)]
        exact hp
      have hbud_tot : LoopBudget (tc + crest) u v := by
        by_cases heq : np = isPos
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte] at hsign
          have hsign_eq : c.sgn * (2 * u.dot v') = 1 * |2 * u.dot v'| := by
            have h1 : |c.sgn| = 1 := by cases roleA <;> cases np <;> decide
            rw [one_mul, show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul],
              abs_of_nonneg hsign]
          have hmc : MainCond q 1 tc := by
            rcases hcases with ⟨rfl, _, rfl⟩ | ⟨rfl, hbad, _⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, hbad, _⟩ |
              ⟨rfl, _, rfl⟩ | ⟨rfl, hbad, _⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, hbad, _⟩ |
              ⟨rfl, hbad, _⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, hbad, _⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, hbad, _⟩ |
              ⟨rfl, _, rfl⟩ | ⟨hq10, hbad, _⟩ | ⟨hq10, _, rfl⟩
            · exact Or.inl ⟨rfl, rfl, rfl⟩
            · cases np <;> contradiction
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
            · cases np <;> contradiction
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
            · cases np <;> contradiction
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))
            · cases np <;> contradiction
            · cases np <;> contradiction
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))
            · cases np <;> contradiction
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))))
            · cases np <;> contradiction
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))))))
            · cases np <;> contradiction
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq10, rfl, rfl⟩)))))))))))))))
          exact step_loop_budget hsgn hnu1 hv'_pos hv'_lt hd2'_abs 1 (Or.inl rfl) hsign_eq hq2_dpos hmc hd2_bucket hnb_cur hbud_rest
        · have hne : np = !isPos := by cases np <;> cases isPos <;> first | rfl | exact absurd rfl heq
          subst hne
          have hbeq : ((!isPos) == isPos) = false := by cases isPos <;> decide
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hsign
          have hsign_eq : c.sgn * (2 * u.dot v') = (-1) * |2 * u.dot v'| := by
            have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
            rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul],
              abs_of_neg hsign]; ring
          have hmc : MainCond q (-1) tc := by
            rcases hcases with ⟨rfl, hbad, _⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, hbad, _⟩ | ⟨rfl, _, rfl⟩ |
              ⟨rfl, hbad, _⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, hbad, _⟩ | ⟨rfl, hbad, _⟩ | ⟨rfl, _, rfl⟩ |
              ⟨rfl, _, rfl⟩ | ⟨rfl, hbad, _⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, hbad, _⟩ | ⟨rfl, _, rfl⟩ |
              ⟨rfl, hbad, _⟩ | ⟨hq10, _, rfl⟩ | ⟨hq10, hbad, _⟩
            · cases isPos <;> contradiction
            · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
            · cases isPos <;> contradiction
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
            · cases isPos <;> contradiction
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
            · cases isPos <;> contradiction
            · cases isPos <;> contradiction
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))
            · cases isPos <;> contradiction
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))))
            · cases isPos <;> contradiction
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))))))
            · cases isPos <;> contradiction
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq10, rfl, rfl⟩)))))))))))))))
            · cases isPos <;> contradiction
          exact step_loop_budget hsgn hnu1 hv'_pos hv'_lt hd2'_abs (-1) (Or.inr rfl) hsign_eq hq2_dpos hmc hd2_bucket hnb_cur hbud_rest
      exact ⟨isA, w, w', tc + crest, sex, (rtc.thenDo rrest).weaken (by omega) (by omega),
        hex, hbud_tot, hw_lt, hw_lat, hw_det, hw_le, hw_red⟩

/-! ### 4-branch Round 0 (`R0_A_neg` 22, `R0_B_neg` 45, `R0_A_pos` 69, `R0_B_pos` 92) -/

def r0Start (roleA isPos : Bool) : Nat :=
  match roleA, isPos with
  | true,  false => 22
  | false, false => 45
  | true,  true  => 69
  | false, true  => 92

private def r0Part (roleA isPos : Bool) : List (Nat × Instr) :=
  let c := stateCfg roleA isPos
  let r0 := r0Start roleA isPos
  let ge2 := r0 + 9
  let rg3 := r0 + 20
  [ (r0 + 0,  .SLLI .x28 c.nuReg 1),
    (r0 + 1,  .SUB  c.doutReg c.dinReg .x28),
    (r0 + 2,  .BLT  c.nuReg c.doutReg (off13 (r0 + 2) ge2)),
    (r0 + 3,  .ADD  .x29 c.doutReg c.nuReg),
    (r0 + 4,  .SUB  c.nvReg c.nvReg .x29),
    (r0 + 5,  .BGEU c.nvReg c.nuReg (off13 (r0 + 5) c.idxExitU)),
    (r0 + 6,  c.vop c.vReg c.vReg c.uReg),
    (r0 + 7,  .BLT  .x0 c.doutReg (off13 (r0 + 7) c.idxSame)),
    (r0 + 8,  .JAL  .x0 (off21 (r0 + 8) c.idxExitV)),
    (r0 + 9,  .SUB  c.doutReg c.doutReg .x28),
    (r0 + 10, .BGE  c.doutReg c.nuReg (off13 (r0 + 10) rg3)),
    (r0 + 11, .ADD  .x29 c.dinReg c.doutReg),
    (r0 + 12, .SUB  c.nvReg c.nvReg .x29),
    (r0 + 13, .BGEU c.nvReg c.nuReg (off13 (r0 + 13) c.idxExitU)),
    (r0 + 14, .SLLI .x29 c.uReg 1),
    (r0 + 15, c.vop c.vReg c.vReg .x29),
    (r0 + 16, .SUB  c.doutReg .x0 c.doutReg),
    (r0 + 17, .BLT  .x0 c.doutReg (off13 (r0 + 17) c.idxAlt)),
    (r0 + 18, .SUB  c.doutReg .x0 c.doutReg),
    (r0 + 19, .JAL  .x0 (off21 (r0 + 19) c.idxSame)),
    (r0 + 20, .SLLI .x28 .x28 1),
    (r0 + 21, .JAL  .x0 (off21 (r0 + 21) c.idxG3)) ]

private theorem check_r0 (roleA isPos : Bool) : checkList (r0Part roleA isPos) = true := by
  cases roleA <;> cases isPos <;> decide

private lemma r0_mem (roleA isPos : Bool) (idx : Nat) (ins : Instr) (hm : (idx, ins) ∈ r0Part roleA isPos) :
    instrMatches idx ins = true :=
  instrMatches_of_mem (check_r0 roleA isPos) hm

private lemma r0Cond_of_g3_same {q : Int} {isPos : Bool} {tc : Nat}
    (hcases :
      (q = 3 ∧ isPos = !isPos ∧ tc = 11) ∨ (q = 3 ∧ isPos = isPos ∧ tc = 14) ∨
      (q = 4 ∧ isPos = !isPos ∧ tc = 16) ∨ (q = 4 ∧ isPos = isPos ∧ tc = 18) ∨
      (q = 5 ∧ isPos = !isPos ∧ tc = 18) ∨ (q = 5 ∧ isPos = isPos ∧ tc = 20) ∨
      (q = 6 ∧ isPos = isPos ∧ tc = 19) ∨ (q = 6 ∧ isPos = !isPos ∧ tc = 21) ∨
      (q = 7 ∧ isPos = !isPos ∧ tc = 22) ∨ (q = 7 ∧ isPos = isPos ∧ tc = 24) ∨
      (q = 8 ∧ isPos = !isPos ∧ tc = 21) ∨ (q = 8 ∧ isPos = isPos ∧ tc = 23) ∨
      (q = 9 ∧ isPos = !isPos ∧ tc = 23) ∨ (q = 9 ∧ isPos = isPos ∧ tc = 25) ∨
      (10 ≤ q ∧ isPos = !isPos ∧ tc = 28) ∨ (10 ≤ q ∧ isPos = isPos ∧ tc = 30)) :
    R0Cond q 1 (7 + tc) := by
  have hne : isPos ≠ !isPos := by cases isPos <;> decide
  rcases hcases with ⟨rfl, h, _⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, h, _⟩ | ⟨rfl, _, rfl⟩ |
    ⟨rfl, h, _⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩ |
    ⟨rfl, _, rfl⟩ | ⟨rfl, h, _⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, h, _⟩ | ⟨rfl, _, rfl⟩ |
    ⟨hq10, h, _⟩ | ⟨hq10, _, rfl⟩
  · exact absurd h hne
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
  · exact absurd h hne
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))
  · exact absurd h hne
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))
  · exact absurd h hne
  · exact absurd h hne
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))))
  · exact absurd h hne
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))))))
  · exact absurd h hne
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))))))))
  · exact absurd h hne
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq10, rfl, rfl⟩)))))))))))))))))

private lemma r0Cond_of_g3_alt {q : Int} {isPos : Bool} {tc : Nat}
    (hcases :
      (q = 3 ∧ (!isPos) = !isPos ∧ tc = 11) ∨ (q = 3 ∧ (!isPos) = isPos ∧ tc = 14) ∨
      (q = 4 ∧ (!isPos) = !isPos ∧ tc = 16) ∨ (q = 4 ∧ (!isPos) = isPos ∧ tc = 18) ∨
      (q = 5 ∧ (!isPos) = !isPos ∧ tc = 18) ∨ (q = 5 ∧ (!isPos) = isPos ∧ tc = 20) ∨
      (q = 6 ∧ (!isPos) = isPos ∧ tc = 19) ∨ (q = 6 ∧ (!isPos) = !isPos ∧ tc = 21) ∨
      (q = 7 ∧ (!isPos) = !isPos ∧ tc = 22) ∨ (q = 7 ∧ (!isPos) = isPos ∧ tc = 24) ∨
      (q = 8 ∧ (!isPos) = !isPos ∧ tc = 21) ∨ (q = 8 ∧ (!isPos) = isPos ∧ tc = 23) ∨
      (q = 9 ∧ (!isPos) = !isPos ∧ tc = 23) ∨ (q = 9 ∧ (!isPos) = isPos ∧ tc = 25) ∨
      (10 ≤ q ∧ (!isPos) = !isPos ∧ tc = 28) ∨ (10 ≤ q ∧ (!isPos) = isPos ∧ tc = 30)) :
    R0Cond q (-1) (7 + tc) := by
  have hne : (!isPos) ≠ isPos := by cases isPos <;> decide
  rcases hcases with ⟨rfl, _, rfl⟩ | ⟨rfl, h, _⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, h, _⟩ |
    ⟨rfl, _, rfl⟩ | ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ |
    ⟨rfl, h, _⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, h, _⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, h, _⟩ |
    ⟨hq10, _, rfl⟩ | ⟨hq10, h, _⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  · exact absurd h hne
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
  · exact absurd h hne
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))
  · exact absurd h hne
  · exact absurd h hne
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))))
  · exact absurd h hne
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))))))
  · exact absurd h hne
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))))))))
  · exact absurd h hne
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq10, rfl, rfl⟩)))))))))))))))))
  · exact absurd h hne

private theorem r0_finish_loop {regs : MemoryRegions} {basis : Basis 2} {roleA isPos : Bool}
    {u v : Vec2} {outBase : Nat} {s : State}
    (hdet : basis.det ≠ 0)
    (hu_lat : InLattice basis (vecToFin2 u)) (hv_lat : InLattice basis (vecToFin2 v))
    (hdet_uv : |u.det v| = |basis.det|)
    (hnu1 : 1 ≤ u.norm) (hle_uv : u.norm ≤ v.norm) (hnv_lim : v.norm ≤ 2 * 131071^2)
    (q : Int) (nextPos : Bool) (c0 : Nat) (s_mid : State) (ssame : Int)
    (r0m : GuardedRunsLE regs image s s_mid c0 c0)
    (hinv' : LoopInv (!roleA) nextPos (v.subMul ((stateCfg roleA isPos).sgn * q) u) u outBase s_mid)
    (hv'_lt : (v.subMul ((stateCfg roleA isPos).sgn * q) u).norm < u.norm)
    (hd2'_abs : |2 * u.dot (v.subMul ((stateCfg roleA isPos).sgn * q) u)| ≤ u.norm)
    (hd2'_nn : 0 ≤ (stateCfg (!roleA) nextPos).sgn * (2 * (v.subMul ((stateCfg roleA isPos).sgn * q) u).dot u))
    (hd2'_sign : (stateCfg roleA isPos).sgn * (2 * u.dot (v.subMul ((stateCfg roleA isPos).sgn * q) u)) =
      ssame * |2 * u.dot (v.subMul ((stateCfg roleA isPos).sgn * q) u)|)
    (hr0c : R0Cond q ssame c0) :
    ∃ (isA : Bool) (w w' : Vec2) (tot : Nat) (s_exit : State),
      GuardedRunsLE regs image s s_exit tot tot ∧ tot ≤ 183 ∧
      ExitInv isA w outBase s_exit ∧ w.norm < 2^35 ∧
      InLattice basis (vecToFin2 w) ∧ |w.det w'| = |basis.det| ∧
      w.norm ≤ w'.norm ∧ |2 * w.dot w'| ≤ w.norm := by
  set c := stateCfg roleA isPos
  set v' := v.subMul (c.sgn * q) u
  have hsgn : c.sgn = 1 ∨ c.sgn = -1 := by cases roleA <;> cases isPos <;> decide
  have hnv_lt : v.norm < 2^35 := by
    have : (2 * 131071^2 : Int) < 2^35 := by norm_num
    linarith
  have hdet_v' : |v'.det u| = |basis.det| := by rw [det_swap_subMul, hdet_uv]
  have hv'_pos : 1 ≤ v'.norm := norm_pos_of_det_ne_zero (by
    intro h0; rw [h0, abs_zero] at hdet_v'; exact hdet (abs_eq_zero.mp hdet_v'.symm))
  have hd2'_le : (stateCfg (!roleA) nextPos).sgn * (2 * v'.dot u) ≤ u.norm := by
    have h1 : |(stateCfg (!roleA) nextPos).sgn| = 1 := by cases roleA <;> cases nextPos <;> decide
    have h2 : |(stateCfg (!roleA) nextPos).sgn * (2 * v'.dot u)| = |2 * u.dot v'| := by
      rw [abs_mul, h1, one_mul, Vec2.dot_comm]
    rw [← abs_of_nonneg hd2'_nn, h2]; exact hd2'_abs
  obtain ⟨isA, w, w', crest, sex, rrest, hex, hbud_rest, hw_lt, hw_lat, hw_det, hw_le, hw_red⟩ :=
    loop_run hdet hinv' (inLattice_subMul _ hu_lat hv_lat) hu_lat hdet_v'
      hv'_pos hv'_lt (by linarith) hd2'_nn hd2'_le
  have htot183 : c0 + crest ≤ 183 :=
    r0_total_le_183 hsgn hnu1 hnv_lim hd2'_abs ssame hd2'_sign hr0c hbud_rest
  exact ⟨isA, w, w', c0 + crest, sex, (r0m.thenDo rrest).weaken (by omega) (by omega),
    htot183, hex, hw_lt, hw_lat, hw_det, hw_le, hw_red⟩

/-- Execute Round 0 + the entire main loop, proving total cycles ≤ 183!! -/
theorem step_R0_and_loop {regs : MemoryRegions} {basis : Basis 2} {roleA isPos : Bool}
    {u v : Vec2} {outBase : Nat} {s : State}
    (hdet : basis.det ≠ 0)
    (hpc : s.pc = pcOf (r0Start roleA isPos))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hd2 : s.getReg (stateCfg roleA isPos).dinReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v)))
    (hu_lat : InLattice basis (vecToFin2 u)) (hv_lat : InLattice basis (vecToFin2 v))
    (hdet_uv : |u.det v| = |basis.det|)
    (hnu1 : 1 ≤ u.norm) (hle_uv : u.norm ≤ v.norm) (hnv_lim : v.norm ≤ 2 * 131071^2)
    (hd2_nn : 0 ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v)) :
    ∃ (isA : Bool) (w w' : Vec2) (c : Nat) (s_exit : State),
      GuardedRunsLE regs image s s_exit c c ∧ c ≤ 183 ∧
      ExitInv isA w outBase s_exit ∧
      w.norm < 2^35 ∧
      InLattice basis (vecToFin2 w) ∧
      |w.det w'| = |basis.det| ∧
      w.norm ≤ w'.norm ∧
      |2 * w.dot w'| ≤ w.norm := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set r0 := r0Start roleA isPos
  have hsgn : c.sgn = 1 ∨ c.sgn = -1 := by cases roleA <;> cases isPos <;> decide
  have hr0_lt : r0 < 150 := by cases roleA <;> cases isPos <;> decide
  have hexu_lt : c.idxExitU < 700 := by cases roleA <;> cases isPos <;> decide
  have hexv_lt : c.idxExitV < 700 := by cases roleA <;> cases isPos <;> decide
  have hsame_lt : c.idxSame < 700 := by cases roleA <;> cases isPos <;> decide
  have halt_lt : c.idxAlt < 700 := by cases roleA <;> cases isPos <;> decide
  have hg3_lt : c.idxG3 < 700 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnv_lt : v.norm < 2^35 := by
    have : (2 * 131071^2 : Int) < 2^35 := by norm_num
    linarith
  have hd2_le2nv : d2 ≤ 2 * v.norm := by
    have hcs := vec_cauchy_schwarz u v
    have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
    have hsq : d2^2 ≤ (2 * v.norm)^2 := by
      have : d2^2 = 4 * (u.dot v)^2 := by dsimp only [d2]; rcases hsgn with h | h <;> rw [h] <;> ring
      nlinarith
    nlinarith
  have h63 : (2^36 : Int) + 4 * 2^35 < 2^63 := by norm_num
  have h64 : (2^36 : Int) < 2^64 := by norm_num
  have hd_u : c.uReg ≠ .x28 ∧ c.uReg ≠ .x29 ∧ c.uReg ≠ c.doutReg ∧ c.uReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_v : c.vReg ≠ .x28 ∧ c.vReg ≠ .x29 ∧ c.vReg ≠ c.doutReg ∧ c.vReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nu : c.nuReg ≠ .x28 ∧ c.nuReg ≠ .x29 ∧ c.nuReg ≠ c.doutReg ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nv : c.nvReg ≠ .x28 ∧ c.nvReg ≠ .x29 ∧ c.nvReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hd_din : c.dinReg ≠ .x28 ∧ c.dinReg ≠ .x29 ∧ c.dinReg ≠ c.doutReg ∧ c.dinReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_dout : c.doutReg ≠ .x28 ∧ c.doutReg ≠ .x29 ∧ c.doutReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_a1 : Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ Reg.x29 ∧ Reg.x11 ≠ c.doutReg ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  -- Universal helper: call standalone `r0_finish_loop`!
  have finish_loop := @r0_finish_loop regs basis roleA isPos u v outBase s hdet hu_lat hv_lat hdet_uv hnu1 hle_uv hnv_lim
  -- Execute r0 + 0..2: SLLI x28, nu, 1; SUB dout, din, x28; BLT nu, dout, ge2
  obtain ⟨s1, r1, pc1, hx28_1, reg1⟩ := run_slli regs (r0_mem roleA isPos (r0 + 0) (.SLLI .x28 c.nuReg 1) (by simp [r0Part, r0, c])) hpc (by omega) (by decide)
  obtain ⟨s2, r2, pc2, hdout_2, reg2⟩ := run_sub regs (r0_mem roleA isPos (r0 + 1) (.SUB c.doutReg c.dinReg .x28) (by simp [r0Part, r0, c])) pc1 (by omega) hdnz
  obtain ⟨s3, r3, pc3, reg3⟩ := run_blt regs (r0_mem roleA isPos (r0 + 2) (.BLT c.nuReg c.doutReg (off13 (r0 + 2) (r0 + 9))) (by simp [r0Part, r0, c])) pc2 (by omega) (by omega)
  have hv28_1 : s1.getReg .x28 = BitVec.ofInt 64 (2 * u.norm) := by
    rw [hx28_1, hnu, ofInt_slli]; congr 1; norm_num; ring
  have hvdout_2 : s2.getReg c.doutReg = BitVec.ofInt 64 (d2 - 2 * u.norm) := by
    rw [hdout_2, reg1 _ hd_din.1, hd2, hv28_1, ofInt_sub]
  have hs2_nu : s2.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg2 _ hd_nu.2.2.1, reg1 _ hd_nu.1, hnu]
  have hslt_ge2 : (s2.getReg c.nuReg).slt (s2.getReg c.doutReg) = true ↔ 3 * u.norm < d2 := by
    rw [hs2_nu, hvdout_2, ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]; omega
  have r03 : GuardedRunsLE regs image s s3 3 3 := ((r1.thenDo r2).thenDo r3).weaken (by omega) (by omega)
  by_cases hgt3 : 3 * u.norm < d2
  · -- Branch to r0 + 9 (ge2): q0 ≥ 2
    have hbr : (s2.getReg c.nuReg).slt (s2.getReg c.doutReg) = true := hslt_ge2.mpr hgt3
    simp only [hbr, ↓reduceIte] at pc3
    obtain ⟨s4, r4, pc4, hdout_4, reg4⟩ := run_sub regs (r0_mem roleA isPos (r0 + 9) (.SUB c.doutReg c.doutReg .x28) (by simp [r0Part, r0, c])) pc3 (by omega) hdnz
    obtain ⟨s5, r5, pc5, reg5⟩ := run_bge regs (r0_mem roleA isPos (r0 + 10) (.BGE c.doutReg c.nuReg (off13 (r0 + 10) (r0 + 20))) (by simp [r0Part, r0, c])) pc4 (by omega) (by omega)
    have hvdout_4 : s4.getReg c.doutReg = BitVec.ofInt 64 (d2 - 4 * u.norm) := by
      rw [hdout_4, reg3, reg3, hvdout_2, reg2 _ hd_dout.1.symm, hv28_1, ofInt_sub]; congr 1; ring
    have hs4_nu : s4.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg4 _ hd_nu.2.2.1, reg3, hs2_nu]
    have hs4_a1 : s4.getReg .x11 = BitVec.ofNat 64 outBase := by rw [reg4 _ hd_a1.2.2.1, reg3, reg2 _ hd_a1.2.2.1, reg1 _ hd_a1.1, ha1]
    have hs4_u : s4.getReg c.uReg = BitVec.ofInt 64 (pack u) := by rw [reg4 _ hd_u.2.2.1, reg3, reg2 _ hd_u.2.2.1, reg1 _ hd_u.1, hu]
    have hs4_v : s4.getReg c.vReg = BitVec.ofInt 64 (pack v) := by rw [reg4 _ hd_v.2.2.1, reg3, reg2 _ hd_v.2.2.1, reg1 _ hd_v.1, hv]
    have hs4_nv : s4.getReg c.nvReg = BitVec.ofInt 64 v.norm := by rw [reg4 _ hd_nv.2.2, reg3, reg2 _ hd_nv.2.2, reg1 _ hd_nv.1, hnv]
    have hs4_din : s4.getReg c.dinReg = BitVec.ofInt 64 d2 := by rw [reg4 _ hd_din.2.2.1, reg3, reg2 _ hd_din.2.2.1, reg1 _ hd_din.1, hd2]
    have r05 : GuardedRunsLE regs image s s5 5 5 := ((r03.thenDo r4).thenDo r5).weaken (by omega) (by omega)
    have hslt_g3 : (s4.getReg c.doutReg).slt (s4.getReg c.nuReg) = true ↔ d2 < 5 * u.norm := by
      rw [hvdout_4, hs4_nu, ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]; omega
    by_cases hge5 : 5 * u.norm ≤ d2
    · -- Jump to `r0 + 20` (`SLLI x28, x28, 1; JAL idxG3` -> 7 cyc -> `step_g3_all`!)
      have hnot : ¬ (s4.getReg c.doutReg).slt (s4.getReg c.nuReg) = true := by rw [hslt_g3]; omega
      simp only [hnot, not_false_eq_true, ↓reduceIte] at pc5
      obtain ⟨s6, r6, pc6, hx28_6, reg6⟩ := run_slli regs (r0_mem roleA isPos (r0 + 20) (.SLLI .x28 .x28 1) (by simp [r0Part, r0, c])) pc5 (by omega) (by decide)
      obtain ⟨s7, r7, pc7, reg7⟩ := run_jal0 regs (r0_mem roleA isPos (r0 + 21) (.JAL .x0 (off21 (r0 + 21) c.idxG3)) (by simp [r0Part, r0, c])) pc6 (by omega) hg3_lt
      have hv28_6 : s6.getReg .x28 = BitVec.ofInt 64 (4 * u.norm) := by
        rw [hx28_6, reg5, reg4 _ hd_dout.1.symm, reg3, reg2 _ hd_dout.1.symm, hv28_1, ofInt_slli]; congr 1; norm_num; ring
      have r07 : GuardedRunsLE regs image s s7 7 7 := ((r05.thenDo r6).thenDo r7).weaken (by omega) (by omega)
      have hg3 := step_g3_all (regs := regs) (roleA := roleA) (isPos := isPos) (u := u) (v := v) (outBase := outBase)
        pc7
        (by rw [reg7, reg6 _ hd_a1.1, reg5]; exact hs4_a1)
        (by rw [reg7, reg6 _ hd_u.1, reg5]; exact hs4_u)
        (by rw [reg7, reg6 _ hd_v.1, reg5]; exact hs4_v)
        (by rw [reg7, reg6 _ hd_nu.1, reg5]; exact hs4_nu)
        (by rw [reg7, reg6 _ hd_nv.1, reg5]; exact hs4_nv)
        (by rw [reg7, reg6 _ hd_din.1, reg5]; exact hs4_din)
        (by rw [reg7]; exact hv28_6)
        (by rw [reg7, reg6 _ hd_dout.1, reg5]; exact hvdout_4)
        hnu1 (by linarith) hnv_lt hge5 (by linarith)
      rcases hg3 with ⟨q, tc, s', rg3, hex, hge, habs, hcases⟩ | ⟨q, np, tc, s', rg3, hinv', hv'_lt, habs, hsign, _, _, hcases⟩
      · have htc_le : tc ≤ 23 := by
          rcases hcases with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ |
            ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
        refine ⟨roleA, u, v.subMul (c.sgn * q) u, 7 + tc, s', (r07.thenDo rg3).weaken (by omega) (by omega),
          by omega, hex, by linarith, hu_lat, by rw [Vec2.det_subMul]; exact hdet_uv, hge, habs⟩
      · have hcomm : (v.subMul (c.sgn * q) u).dot u = u.dot (v.subMul (c.sgn * q) u) := Vec2.dot_comm _ _
        have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
        by_cases heq : np = isPos
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte] at hsign
          have hsign_eq : c.sgn * (2 * u.dot (v.subMul (c.sgn * q) u)) = 1 * |2 * u.dot (v.subMul (c.sgn * q) u)| := by
            rw [one_mul, show |2 * u.dot (v.subMul (c.sgn * q) u)| = |c.sgn * (2 * u.dot (v.subMul (c.sgn * q) u))|
              by rw [abs_mul c.sgn, h1, one_mul], abs_of_nonneg hsign]
          have hd2'_nn : 0 ≤ (stateCfg (!roleA) np).sgn * (2 * (v.subMul (c.sgn * q) u).dot u) := by
            rw [hcomm, show (stateCfg (!roleA) np).sgn = c.sgn by cases roleA <;> cases np <;> rfl]; exact hsign
          exact finish_loop q np (7 + tc) s' 1 ((r07.thenDo rg3).weaken (by omega) (by omega)) hinv' hv'_lt habs hd2'_nn hsign_eq (r0Cond_of_g3_same hcases)
        · have hne : np = !isPos := by cases np <;> cases isPos <;> first | rfl | exact absurd rfl heq
          subst hne
          have hbeq : ((!isPos) == isPos) = false := by cases isPos <;> decide
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hsign
          have hsign_eq : c.sgn * (2 * u.dot (v.subMul (c.sgn * q) u)) = (-1) * |2 * u.dot (v.subMul (c.sgn * q) u)| := by
            rw [show |2 * u.dot (v.subMul (c.sgn * q) u)| = |c.sgn * (2 * u.dot (v.subMul (c.sgn * q) u))|
              by rw [abs_mul c.sgn, h1, one_mul], abs_of_neg hsign]; ring
          have hd2'_nn : 0 ≤ (stateCfg (!roleA) (!isPos)).sgn * (2 * (v.subMul (c.sgn * q) u).dot u) := by
            rw [hcomm, show (stateCfg (!roleA) (!isPos)).sgn = -c.sgn by cases roleA <;> cases isPos <;> decide]; linarith
          exact finish_loop q (!isPos) (7 + tc) s' (-1) ((r07.thenDo rg3).weaken (by omega) (by omega)) hinv' hv'_lt habs hd2'_nn hsign_eq (r0Cond_of_g3_alt hcases)
    · -- q0 = 2 (r0 + 11 .. r0 + 19): 12 cyc alt / 14 cyc same!!
      have hlt5 : d2 < 5 * u.norm := by omega
      have hslt5 : (s4.getReg c.doutReg).slt (s4.getReg c.nuReg) = true := hslt_g3.mpr hlt5
      simp only [hslt5, not_true_eq_false, ↓reduceIte] at pc5
      obtain ⟨s6, r6, pc6, hx29_6, reg6⟩ := run_add regs (r0_mem roleA isPos (r0 + 11) (.ADD .x29 c.dinReg c.doutReg) (by simp [r0Part, r0, c])) pc5 (by omega) (by decide)
      obtain ⟨s7, r7, pc7, hnv_7, reg7⟩ := run_sub regs (r0_mem roleA isPos (r0 + 12) (.SUB c.nvReg c.nvReg .x29) (by simp [r0Part, r0, c])) pc6 (by omega) hnvnz
      obtain ⟨s8, r8, pc8, reg8⟩ := run_bgeu regs (r0_mem roleA isPos (r0 + 13) (.BGEU c.nvReg c.nuReg (off13 (r0 + 13) c.idxExitU)) (by simp [r0Part, r0, c])) pc7 (by omega) hexu_lt
      set v' := v.subMul (c.sgn * 2) u
      have hd2'_eq : c.sgn * (2 * u.dot v') = d2 - 4 * u.norm := by
        dsimp only [v', d2]; rw [d2_subMul]; rcases hsgn with h | h <;> rw [h] <;> ring
      have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by
        have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
        rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul], hd2'_eq, abs_le]
        constructor <;> linarith
      have hnv'_eq : v'.norm = v.norm - 2 * (d2 - 2 * u.norm) := by
        dsimp only [v', d2]; rw [Vec2.norm_subMul]; rcases hsgn with h | h <;> rw [h] <;> ring
      have hv29_6 : s6.getReg .x29 = BitVec.ofInt 64 (2 * (d2 - 2 * u.norm)) := by
        rw [hx29_6, reg5, reg5, hs4_din, hvdout_4, ofInt_add]; congr 1; ring
      have hvnv_7 : s7.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
        rw [hnv_7, reg6 _ hd_nv.2.1, reg5, hs4_nv, hv29_6, ofInt_sub, hnv'_eq]
      have hs7_nu : s7.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg7 _ hd_nu.2.2.2, reg6 _ hd_nu.2.1, reg5, hs4_nu]
      have hs7_a1 : s7.getReg .x11 = BitVec.ofNat 64 outBase := by rw [reg7 _ hd_a1.2.2.2, reg6 _ hd_a1.2.1, reg5, hs4_a1]
      have hs7_u : s7.getReg c.uReg = BitVec.ofInt 64 (pack u) := by rw [reg7 _ hd_u.2.2.2, reg6 _ hd_u.2.1, reg5, hs4_u]
      have hs7_v : s7.getReg c.vReg = BitVec.ofInt 64 (pack v) := by rw [reg7 _ hd_v.2.2.2, reg6 _ hd_v.2.1, reg5, hs4_v]
      have hs7_dout : s7.getReg c.doutReg = BitVec.ofInt 64 (c.sgn * (2 * u.dot v')) := by
        rw [reg7 _ hd_dout.2.2, reg6 _ hd_dout.2.1, reg5, hvdout_4, hd2'_eq]
      have r08 : GuardedRunsLE regs image s s8 8 8 := (((r05.thenDo r6).thenDo r7).thenDo r8).weaken (by omega) (by omega)
      have hult_iff : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
        rw [hvnv_7, hs7_nu]; exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
      by_cases hdone : u.norm ≤ v'.norm
      · have hnot : ¬ (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := by rw [hult_iff]; omega
        simp only [hnot, not_false_eq_true, ↓reduceIte] at pc8
        refine ⟨roleA, u, v', 8, s8, r08, by omega, ?_, by linarith, hu_lat,
          by rw [Vec2.det_subMul]; exact hdet_uv, hdone, hd2'_abs⟩
        exact ⟨by rw [pc8]; cases roleA <;> cases isPos <;> rfl, by rw [reg8]; exact hs7_a1, by rw [reg8]; cases roleA <;> cases isPos <;> exact hs7_u⟩
      · have hv'_lt : v'.norm < u.norm := by omega
        have hult : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := hult_iff.mpr hv'_lt
        simp only [hult, not_true_eq_false, ↓reduceIte] at pc8
        obtain ⟨s9, r9, pc9, hx29_9, reg9⟩ := run_slli regs (r0_mem roleA isPos (r0 + 14) (.SLLI .x29 c.uReg 1) (by simp [r0Part, r0, c])) pc8 (by omega) (by decide)
        obtain ⟨s10, r10, pc10, hv_10, reg10⟩ := run_vop regs (r0_mem roleA isPos (r0 + 15) (c.vop c.vReg c.vReg .x29) (by simp [r0Part, r0, c])) pc9 (by omega) hvnz
        obtain ⟨s11, r11, pc11, hdout_11, reg11⟩ := run_sub regs (r0_mem roleA isPos (r0 + 16) (.SUB c.doutReg .x0 c.doutReg) (by simp [r0Part, r0, c])) pc10 (by omega) hdnz
        have hs11_a1 : s11.getReg .x11 = BitVec.ofNat 64 outBase := by
          rw [reg11 _ hd_a1.2.2.1, reg10 _ (by cases roleA <;> cases isPos <;> decide), reg9 _ hd_a1.2.1, reg8, hs7_a1]
        have hs11_u : s11.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
          rw [reg11 _ hd_u.2.2.1, reg10 _ (by cases roleA <;> cases isPos <;> decide), reg9 _ hd_u.2.1, reg8, hs7_u]
        have hs11_nu : s11.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
          rw [reg11 _ hd_nu.2.2.1, reg10 _ (by cases roleA <;> cases isPos <;> decide), reg9 _ hd_nu.2.1, reg8, hs7_nu]
        have hs11_nv : s11.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
          rw [reg11 _ hd_nv.2.2, reg10 _ (by cases roleA <;> cases isPos <;> decide), reg9 _ hd_nv.2.1, reg8, hvnv_7]
        have hs11_v : s11.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
          rw [reg11 _ hd_v.2.2.1, hv_10, reg9 _ hd_v.2.1, reg8, hs7_v, hx29_9, reg8, hs7_u, ofInt_slli,
            show ((2 ^ (1 : BitVec 6).toNat : Nat) : Int) = 2 by decide, mul_comm (pack u) 2]
          exact vop_pack c u v 2
        have hs11_dout : s11.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
          rw [hdout_11, show s10.getReg .x0 = 0#64 from rfl, reg10 _ (by cases roleA <;> cases isPos <;> decide),
            reg9 _ hd_dout.2.1, reg8, hs7_dout, ofInt_neg]
        have r011 : GuardedRunsLE regs image s s11 11 11 :=
          (((r08.thenDo r9).thenDo r10).thenDo r11).weaken (by omega) (by omega)
        have h62 : (2^35 : Int) < 2^62 := by norm_num
        obtain ⟨halt, hsame⟩ := finish_sign_tail (regs := regs) (roleA := roleA) (isPos := isPos) (q := 2) (by omega)
          (r0_mem roleA isPos (r0 + 17) (.BLT .x0 c.doutReg (off13 (r0 + 17) c.idxAlt)) (by simp [r0Part, r0, c]))
          (r0_mem roleA isPos (r0 + 18) (.SUB c.doutReg .x0 c.doutReg) (by simp [r0Part, r0, c]))
          (r0_mem roleA isPos (r0 + 19) (.JAL .x0 (off21 (r0 + 19) c.idxSame)) (by simp [r0Part, r0, c]))
          pc11 hs11_a1 hs11_u hs11_v hs11_nu hs11_nv hs11_dout (by linarith)
        have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
        have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
        by_cases hneg : 0 < -(c.sgn * (2 * u.dot v'))
        · obtain ⟨s12, r12, hinv'⟩ := halt hneg
          have hsign_eq : c.sgn * (2 * u.dot v') = (-1) * |2 * u.dot v'| := by
            rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul],
              abs_of_neg (by linarith)]; ring
          have hd2'_nn : 0 ≤ (stateCfg (!roleA) (!isPos)).sgn * (2 * v'.dot u) := by
            rw [hcomm, show (stateCfg (!roleA) (!isPos)).sgn = -c.sgn by cases roleA <;> cases isPos <;> decide]; linarith
          have r012 : GuardedRunsLE regs image s s12 12 12 := r011.thenDo r12
          exact finish_loop 2 (!isPos) 12 s12 (-1) r012 hinv' hv'_lt hd2'_abs hd2'_nn hsign_eq
            (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        · obtain ⟨s12, r12, hinv'⟩ := hsame hneg
          have hsign_eq : c.sgn * (2 * u.dot v') = 1 * |2 * u.dot v'| := by
            rw [one_mul, show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul],
              abs_of_nonneg (by linarith)]
          have hd2'_nn : 0 ≤ (stateCfg (!roleA) isPos).sgn * (2 * v'.dot u) := by
            rw [hcomm, show (stateCfg (!roleA) isPos).sgn = c.sgn by cases roleA <;> cases isPos <;> rfl]; linarith
          have r014 : GuardedRunsLE regs image s s12 14 14 := r011.thenDo r12
          exact finish_loop 2 isPos 14 s12 1 r014 hinv' hv'_lt hd2'_abs hd2'_nn hsign_eq
            (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  · -- q0 ≤ 1 (r0 + 3 .. r0 + 8): algebraic elimination of `d2 ≤ nu` + immediate exit on `d2' ≤ 0` (8 cyc continuing!)
    have hle3 : d2 ≤ 3 * u.norm := by omega
    have hnot : ¬ (s2.getReg c.nuReg).slt (s2.getReg c.doutReg) = true := by rw [hslt_ge2]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc3
    obtain ⟨s4, r4, pc4, hx29_4, reg4⟩ := run_add regs (r0_mem roleA isPos (r0 + 3) (.ADD .x29 c.doutReg c.nuReg) (by simp [r0Part, r0, c])) pc3 (by omega) (by decide)
    obtain ⟨s5, r5, pc5, hnv_5, reg5⟩ := run_sub regs (r0_mem roleA isPos (r0 + 4) (.SUB c.nvReg c.nvReg .x29) (by simp [r0Part, r0, c])) pc4 (by omega) hnvnz
    obtain ⟨s6, r6, pc6, reg6⟩ := run_bgeu regs (r0_mem roleA isPos (r0 + 5) (.BGEU c.nvReg c.nuReg (off13 (r0 + 5) c.idxExitU)) (by simp [r0Part, r0, c])) pc5 (by omega) hexu_lt
    set v' := v.subMul (c.sgn * 1) u
    have hd2'_eq : c.sgn * (2 * u.dot v') = d2 - 2 * u.norm := by
      dsimp only [v', d2]; rw [d2_subMul]; rcases hsgn with h | h <;> rw [h] <;> ring
    have hnv'_eq : v'.norm = v.norm - (d2 - u.norm) := by
      dsimp only [v', d2]; rw [Vec2.norm_subMul]; rcases hsgn with h | h <;> rw [h] <;> ring
    have hv29_4 : s4.getReg .x29 = BitVec.ofInt 64 (d2 - u.norm) := by
      rw [hx29_4, reg3, reg3, hvdout_2, hs2_nu, ofInt_add]; congr 1; ring
    have hvnv_5 : s5.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [hnv_5, reg4 _ hd_nv.2.1, reg3, reg2 _ hd_nv.2.2, reg1 _ hd_nv.1, hnv, hv29_4, ofInt_sub, hnv'_eq]
    have hs5_nu : s5.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg5 _ hd_nu.2.2.2, reg4 _ hd_nu.2.1, reg3, hs2_nu]
    have hs5_a1 : s5.getReg .x11 = BitVec.ofNat 64 outBase := by rw [reg5 _ hd_a1.2.2.2, reg4 _ hd_a1.2.1, reg3, reg2 _ hd_a1.2.2.1, reg1 _ hd_a1.1, ha1]
    have hs5_u : s5.getReg c.uReg = BitVec.ofInt 64 (pack u) := by rw [reg5 _ hd_u.2.2.2, reg4 _ hd_u.2.1, reg3, reg2 _ hd_u.2.2.1, reg1 _ hd_u.1, hu]
    have hs5_v : s5.getReg c.vReg = BitVec.ofInt 64 (pack v) := by rw [reg5 _ hd_v.2.2.2, reg4 _ hd_v.2.1, reg3, reg2 _ hd_v.2.2.1, reg1 _ hd_v.1, hv]
    have hs5_dout : s5.getReg c.doutReg = BitVec.ofInt 64 (c.sgn * (2 * u.dot v')) := by
      rw [reg5 _ hd_dout.2.2, reg4 _ hd_dout.2.1, reg3, hvdout_2, hd2'_eq]
    have r06 : GuardedRunsLE regs image s s6 6 6 := (((r03.thenDo r4).thenDo r5).thenDo r6).weaken (by omega) (by omega)
    have hult_iff : (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
      rw [hvnv_5, hs5_nu]
      have hnv'_hi : v'.norm < 2^64 := by linarith
      exact ofInt_ult_iff v'.norm_nonneg hnv'_hi (by omega) (by linarith)
    by_cases hdone : u.norm ≤ v'.norm
    · have hnot : ¬ (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true := by rw [hult_iff]; omega
      simp only [hnot, not_false_eq_true, ↓reduceIte] at pc6
      have hex_u : ExitInv roleA u outBase s6 :=
        ⟨by rw [pc6]; cases roleA <;> cases isPos <;> rfl, by rw [reg6]; exact hs5_a1, by rw [reg6]; cases roleA <;> cases isPos <;> exact hs5_u⟩
      by_cases hle_nu : d2 ≤ u.norm
      · -- Already Gauss-reduced with partner `v`!
        have habs_le : |2 * u.dot v| ≤ u.norm := by
          have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
          rw [show |2 * u.dot v| = |d2| by dsimp only [d2]; rw [abs_mul c.sgn, h1, one_mul], abs_of_nonneg hd2_nn]
          exact hle_nu
        exact ⟨roleA, u, v, 6, s6, r06, by omega, hex_u, by linarith, hu_lat, hdet_uv, hle_uv, habs_le⟩
      · -- Reduced with partner `v'`!
        have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by
          have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
          rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul], hd2'_eq, abs_le]
          constructor <;> linarith
        exact ⟨roleA, u, v', 6, s6, r06, by omega, hex_u, by linarith, hu_lat,
          by rw [Vec2.det_subMul]; exact hdet_uv, hdone, hd2'_abs⟩
    · have hv'_lt : v'.norm < u.norm := by omega
      have hgt_nu : u.norm < d2 := by omega
      have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by
        have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
        rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul], hd2'_eq, abs_le]
        constructor <;> linarith
      have hult : (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true := hult_iff.mpr hv'_lt
      simp only [hult, not_true_eq_false, ↓reduceIte] at pc6
      obtain ⟨s7, r7, pc7, hv_7, reg7⟩ := run_vop regs (r0_mem roleA isPos (r0 + 6) (c.vop c.vReg c.vReg c.uReg) (by simp [r0Part, r0, c])) pc6 (by omega) hvnz
      obtain ⟨s8, r8, pc8, reg8⟩ := run_blt regs (r0_mem roleA isPos (r0 + 7) (.BLT .x0 c.doutReg (off13 (r0 + 7) c.idxSame)) (by simp [r0Part, r0, c])) pc7 (by omega) hsame_lt
      have hs7_a1 : s7.getReg .x11 = BitVec.ofNat 64 outBase := by rw [reg7 _ (by cases roleA <;> cases isPos <;> decide), reg6, hs5_a1]
      have hs7_u : s7.getReg c.uReg = BitVec.ofInt 64 (pack u) := by rw [reg7 _ (by cases roleA <;> cases isPos <;> decide), reg6, hs5_u]
      have hs7_nu : s7.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg7 _ (by cases roleA <;> cases isPos <;> decide), reg6, hs5_nu]
      have hs7_nv : s7.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by rw [reg7 _ (by cases roleA <;> cases isPos <;> decide), reg6, hvnv_5]
      have hs7_dout : s7.getReg c.doutReg = BitVec.ofInt 64 (c.sgn * (2 * u.dot v')) := by rw [reg7 _ (by cases roleA <;> cases isPos <;> decide), reg6, hs5_dout]
      have hs7_v : s7.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
        rw [hv_7, reg6, reg6, hs5_v, hs5_u]
        have hv1 := vop_pack c u v 1
        rw [one_mul] at hv1
        exact hv1
      have r08 : GuardedRunsLE regs image s s8 8 8 := ((r06.thenDo r7).thenDo r8).weaken (by omega) (by omega)
      have hslt_pos : (s7.getReg .x0).slt (s7.getReg c.doutReg) = true ↔ 0 < c.sgn * (2 * u.dot v') := by
        rw [show s7.getReg .x0 = BitVec.ofInt 64 0 from rfl, hs7_dout]
        exact ofInt_slt_iff (by norm_num) (by norm_num) (by linarith) (by linarith)
      have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
      by_cases hpos : 0 < c.sgn * (2 * u.dot v')
      · have hbr : (s7.getReg .x0).slt (s7.getReg c.doutReg) = true := hslt_pos.mpr hpos
        simp only [hbr, ↓reduceIte] at pc8
        have hinv' : LoopInv (!roleA) isPos v' u outBase s8 := by
          refine ⟨by rw [pc8]; cases roleA <;> cases isPos <;> rfl, by rw [reg8]; exact hs7_a1,
            by rw [reg8]; cases roleA <;> cases isPos <;> exact hs7_v, by rw [reg8]; cases roleA <;> cases isPos <;> exact hs7_u,
            by rw [reg8]; cases roleA <;> cases isPos <;> exact hs7_nv, by rw [reg8]; cases roleA <;> cases isPos <;> exact hs7_nu, ?_⟩
          rw [reg8]
          have hreg_eq : (stateCfg (!roleA) isPos).dinReg = c.doutReg := by cases roleA <;> cases isPos <;> rfl
          have hs_eq : (stateCfg (!roleA) isPos).sgn = c.sgn := by cases roleA <;> cases isPos <;> rfl
          rw [hreg_eq, hs_eq, hcomm]; exact hs7_dout
        have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
        have hsign_eq : c.sgn * (2 * u.dot v') = 1 * |2 * u.dot v'| := by
          rw [one_mul, show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul],
            abs_of_nonneg (by linarith)]
        have hd2'_nn : 0 ≤ (stateCfg (!roleA) isPos).sgn * (2 * v'.dot u) := by
          rw [hcomm, show (stateCfg (!roleA) isPos).sgn = c.sgn by cases roleA <;> cases isPos <;> rfl]; linarith
        exact finish_loop 1 isPos 8 s8 1 r08 hinv' hv'_lt hd2'_abs hd2'_nn hsign_eq (Or.inl ⟨rfl, rfl, rfl⟩)
      · -- `d2' ≤ 0` => `v'` is ALREADY Gauss-reduced (`r0_q1_sign_exit`), exits in 9 cycles!!
        have hle0 : c.sgn * (2 * u.dot v') ≤ 0 := by omega
        have hbr : ¬ (s7.getReg .x0).slt (s7.getReg c.doutReg) = true := by rw [hslt_pos]; omega
        simp only [hbr, ↓reduceIte] at pc8
        obtain ⟨s9, r9, pc9, reg9⟩ := run_jal0 regs (r0_mem roleA isPos (r0 + 8) (.JAL .x0 (off21 (r0 + 8) c.idxExitV)) (by simp [r0Part, r0, c])) pc8 (by omega) hexv_lt
        have hred_v' : |2 * v'.dot u| ≤ v'.norm := by
          rw [hcomm]
          dsimp only [v']
          rw [mul_one]
          exact r0_q1_sign_exit u v c.sgn hsgn hle_uv hgt_nu (by dsimp only [v'] at hle0; rwa [mul_one] at hle0)
        refine ⟨!roleA, v', u, 9, s9, (r08.thenDo r9).weaken (by omega) (by omega), by omega, ?_,
          by linarith, inLattice_subMul _ hu_lat hv_lat, by rw [det_swap_subMul, hdet_uv], le_of_lt hv'_lt, hred_v'⟩
        exact ⟨by rw [pc9]; cases roleA <;> cases isPos <;> rfl, by rw [reg9, reg8]; exact hs7_a1,
          by rw [reg9, reg8]; cases roleA <;> cases isPos <;> exact hs7_v⟩

/-! ### Exit unpack (`exit_A` 206..213, `exit_B` 214..221) & `exit_k1` (222..226) -/

private def exitPackPart (isA : Bool) : List (Nat × Instr) :=
  let e := if isA then 206 else 214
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
  set e := if isA then 206 else 214
  set wReg := if isA then Reg.x8 else Reg.x9
  have he_lt : e < 650 := by cases isA <;> decide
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
  have hw_1 : s1.getReg wReg = BitVec.ofInt 64 (pack w) := by cases isA <;> exact hex.wp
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

/-! ### Entry (`0..21`, `44`, `67..68`, `91`) and `exit_k1` (`222..226`) -/

private def entryPart : List (Nat × Instr) :=
  [ (0,  .LD   .x8  .x10 8),
    (1,  .BEQ  .x12 .x13 (off13 1 222)),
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
    (18, .BGE  .x6  .x0  (off13 18 67)),
    (19, .SUB  .x6  .x0  .x6),
    (20, .BLTU .x21 .x20 (off13 20 44)),
    (21, .SLLI .x6  .x6  1),
    (44, .SLLI .x7  .x6  1),
    (67, .BLTU .x21 .x20 (off13 67 91)),
    (68, .SLLI .x6  .x6  1),
    (91, .SLLI .x7  .x6  1) ]

private def exitK1Part : List (Nat × Instr) :=
  [ (222, .SD   .x11 .x8  0),
    (223, .SD   .x11 .x18 8),
    (224, .ADDI .x5  .x0  1),
    (225, .ADDI .x10 .x0  0),
    (226, .ECALL) ]

private theorem check_entry : checkList entryPart = true := by decide
private theorem check_exitK1 : checkList exitK1Part = true := by decide

private lemma entry_mem (idx : Nat) (ins : Instr) (hm : (idx, ins) ∈ entryPart) :
    instrMatches idx ins = true :=
  instrMatches_of_mem check_entry hm

private lemma exitK1_mem (idx : Nat) (ins : Instr) (hm : (idx, ins) ∈ exitK1Part) :
    instrMatches idx ins = true :=
  instrMatches_of_mem check_exitK1 hm

/-- `k = 1`, `p ∈ {1, 2}` certificate run (`7 ≤ 219` cycles, `S = 23392` bits). -/
theorem run_k1 {p : Nat} (hp : 1 ≤ p ∧ p ≤ 2) (basis : Basis 1)
    (input : RiscvDimensionInput p basis) :
    let W := 219
    let S := 23392
    let result := execute image W (riscvDimensionInitial p image basis S 87967528 81863009)
      (some (dimensionRegions p 1 image S 87967528 81863009))
    result.exit = .success ∧
      HermiteShortVector 87967528 81863009 basis (riscvDimensionOutput p 1 87967528 81863009 result.state) ∧
      result.cycles ≤ W := by
  intro W S
  obtain ⟨hdet, hfit⟩ := input
  have iw : inputLimbs p = 1 := by rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  have ow : outputLimbs p 87967528 81863009 = 1 := by rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  have hout : riscvDimensionOutputBase p 1 = 0x200010 := by rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  have hbits : riscvDimensionEntryBits p ≤ 17 := by rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  have himg_sz : image.byteSize = 2604 := by unfold Image.byteSize; rw [image_code_length]; rfl
  set s0 := riscvDimensionInitial p image basis S 87967528 81863009
  set regs := dimensionRegions p 1 image S 87967528 81863009
  have hregs : regs = { input := (0x200000, 16), output := (0x200010, 8), scratch := (0x200018, 32) } := by
    change dimensionRegions p 1 image S 87967528 81863009 = _
    rcases hp with ⟨h1, h2⟩
    interval_cases p <;>
      simp [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, fixedSpaceBits,
        himg_sz, DIMENSION_INPUT_BASE, WORD_BITS, S, iw, ow]
  let s1 := execInstrBr s0 (.LD .x8 .x10 8)
  let s2 := execInstrBr s1 (.BEQ .x12 .x13 (off13 1 222))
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
  have ⟨hbeq_pc, hbeq_reg, _⟩ := execInstrBr_beq s1 .x12 .x13 (off13 1 222)
  have pc1 : s1.pc = pcOf 1 := rfl
  have pc2 : s2.pc = pcOf 222 := by
    change (execInstrBr s1 (.BEQ .x12 .x13 (off13 1 222))).pc = pcOf 222
    rw [hbeq_pc, hs1_12, hs1_13, pc1]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact pcOf_add_off13 1 222 (by omega) (by omega)
  have pc3 : s3.pc = pcOf 223 := by change s2.pc + 4#64 = _; rw [pc2]; rfl
  have pc4 : s4.pc = pcOf 224 := by change s3.pc + 4#64 = _; rw [pc3]; rfl
  have pc5 : s5.pc = pcOf 225 := by change s4.pc + 4#64 = _; rw [pc4]; rfl
  have pc6 : s6.pc = pcOf 226 := by change s5.pc + 4#64 = _; rw [pc5]; rfl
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
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_instrMatches (entry_mem 1 (.BEQ .x12 .x13 (off13 1 222)) (by simp [entryPart])) pc1 (by omega)) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_instrMatches (exitK1_mem 222 (.SD .x11 .x8 0) (by simp [exitK1Part])) pc2 (by omega))
      (by change regs.permits image (s2.getReg .x11 + 0#64).toNat 8 true = true; rw [haddr0]; exact hst0)
      (by change (if accessValid (s2.getReg .x11 + 0#64) 8 then some s3 else none) = _; rw [haddr0, hav0]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_instrMatches (exitK1_mem 223 (.SD .x11 .x18 8) (by simp [exitK1Part])) pc3 (by omega))
      (by change regs.permits image (s3.getReg .x11 + 8#64).toNat 8 true = true; rw [haddr1]; exact hst1)
      (by change (if accessValid (s3.getReg .x11 + 8#64) 8 then some s4 else none) = _; rw [haddr1, hav1]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_instrMatches (exitK1_mem 224 (.ADDI .x5 .x0 1) (by simp [exitK1Part])) pc4 (by omega)) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_instrMatches (exitK1_mem 225 (.ADDI .x10 .x0 0) (by simp [exitK1Part])) pc5 (by omega)) rfl rfl)
  obtain ⟨hexit, hstate, hcyc⟩ := r06.halt_success (fuel := W)
    (fetch_of_instrMatches (exitK1_mem 226 .ECALL (by simp [exitK1Part])) pc6 (by omega)) rfl rfl (by omega)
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

/-- Entry arithmetic + packing + 4-branch sign/norm dispatch (`insns 5..21, 44, 67..68, 91`), costing ≤ 23 cycles
from `s5` (so total entry ≤ 5 + 23 = 28 cycles!!). -/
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
    ∃ (roleA isPos : Bool) (u v : Vec2) (ce : Nat) (se : State),
      GuardedRunsLE regs image s5 se ce ce ∧ ce ≤ 23 ∧
      se.pc = pcOf (r0Start roleA isPos) ∧
      se.getReg .x11 = BitVec.ofNat 64 outBase ∧
      se.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u) ∧
      se.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v) ∧
      se.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm ∧
      se.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm ∧
      se.getReg (stateCfg roleA isPos).dinReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v)) ∧
      InLattice basis (vecToFin2 u) ∧ InLattice basis (vecToFin2 v) ∧
      |u.det v| = |basis.det| ∧
      1 ≤ u.norm ∧ u.norm ≤ v.norm ∧ v.norm ≤ 2 * 131071^2 ∧
      0 ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v) := by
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
  have hdot_abs : |u0.dot v0| ≤ 2 * 131071^2 := by
    have hcs := vec_cauchy_schwarz u0 v0
    have hsq : (u0.dot v0)^2 ≤ (2 * 131071^2)^2 := by nlinarith [u0.norm_nonneg, v0.norm_nonneg]
    nlinarith [sq_abs (u0.dot v0), abs_nonneg (u0.dot v0)]
  have h63 : (2 * 131071^2 : Int) < 2^63 := by norm_num
  have h64 : (2 * 131071^2 : Int) < 2^64 := by norm_num
  have hnu0_pos : 1 ≤ u0.norm := norm_pos_of_det_ne_zero (by
    intro h0; rw [h0, abs_zero] at hdet_uv; exact hdet (abs_eq_zero.mp hdet_uv.symm))
  have hnv0_pos : 1 ≤ v0.norm := norm_pos_of_det_ne_zero (by
    intro h0; have : u0.det v0 = 0 := by
      have : v0.det u0 = 0 := h0; unfold Vec2.det at this ⊢; linarith
    rw [this, abs_zero] at hdet_uv; exact hdet (abs_eq_zero.mp hdet_uv.symm))
  obtain ⟨s19, r19, pc19, reg19⟩ := run_bge regs (entry_mem 18 (.BGE .x6 .x0 (off13 18 67)) (by simp [entryPart])) pc18 (by omega) (by omega)
  have hslt_dot : (s18.getReg .x6).slt (s18.getReg .x0) = true ↔ u0.dot v0 < 0 := by
    rw [hs18_x6, show s18.getReg .x0 = BitVec.ofInt 64 0 from rfl]
    exact ofInt_slt_iff (by linarith [(abs_le.mp hdot_abs).1]) (by linarith [(abs_le.mp hdot_abs).2]) (by norm_num) (by norm_num)
  by_cases hnn : 0 ≤ u0.dot v0
  · -- dot ≥ 0 -> pc = 67 (`entry_pos`), 22 cycles total from s5!
    have hnot : ¬ (s18.getReg .x6).slt (s18.getReg .x0) = true := by rw [hslt_dot]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc19
    obtain ⟨s20, r20, pc20, reg20⟩ := run_bltu regs (entry_mem 67 (.BLTU .x21 .x20 (off13 67 91)) (by simp [entryPart])) pc19 (by omega) (by omega)
    have hult_nv : (s19.getReg .x21).ult (s19.getReg .x20) = true ↔ v0.norm < u0.norm := by
      rw [reg19, reg19, hs18_x21, hs18_x20]
      exact ofInt_ult_iff v0.norm_nonneg (by linarith) u0.norm_nonneg (by linarith)
    by_cases hlt : v0.norm < u0.norm
    · have hbr : (s19.getReg .x21).ult (s19.getReg .x20) = true := hult_nv.mpr hlt
      simp only [hbr, ↓reduceIte] at pc20
      obtain ⟨s21, r21, pc21, hx7_21, reg21⟩ := run_slli regs (entry_mem 91 (.SLLI .x7 .x6 1) (by simp [entryPart])) pc20 (by omega) (by decide)
      refine ⟨false, true, v0, u0, 22, s21, (((r5_18.thenDo r19).thenDo r20).thenDo r21).weaken (by omega) (by omega),
        by omega, pc21, by rw [reg21 _ (by decide), reg20, reg19]; exact hs18_a1,
        by rw [reg21 _ (by decide), reg20, reg19]; exact hv9_18,
        by rw [reg21 _ (by decide), reg20, reg19]; exact hs18_x8,
        by rw [reg21 _ (by decide), reg20, reg19]; exact hs18_x21,
        by rw [reg21 _ (by decide), reg20, reg19]; exact hs18_x20, ?_,
        hv_lat, hu_lat, by rw [show v0.det u0 = -(u0.det v0) by unfold Vec2.det; ring, abs_neg, hdet_uv],
        hnv0_pos, le_of_lt hlt, hnu_lim, by rw [Vec2.dot_comm]; change 0 ≤ 1 * (2 * u0.dot v0); linarith⟩
      change s21.getReg .x7 = BitVec.ofInt 64 (1 * (2 * v0.dot u0))
      rw [hx7_21, reg20, reg19, hs18_x6, ofInt_slli, Vec2.dot_comm]; congr 1; norm_num; ring
    · have hnot2 : ¬ (s19.getReg .x21).ult (s19.getReg .x20) = true := by rw [hult_nv]; omega
      simp only [hnot2, not_false_eq_true, ↓reduceIte] at pc20
      obtain ⟨s21, r21, pc21, hx6_21, reg21⟩ := run_slli regs (entry_mem 68 (.SLLI .x6 .x6 1) (by simp [entryPart])) pc20 (by omega) (by decide)
      refine ⟨true, true, u0, v0, 22, s21, (((r5_18.thenDo r19).thenDo r20).thenDo r21).weaken (by omega) (by omega),
        by omega, pc21, by rw [reg21 _ (by decide), reg20, reg19]; exact hs18_a1,
        by rw [reg21 _ (by decide), reg20, reg19]; exact hs18_x8,
        by rw [reg21 _ (by decide), reg20, reg19]; exact hv9_18,
        by rw [reg21 _ (by decide), reg20, reg19]; exact hs18_x20,
        by rw [reg21 _ (by decide), reg20, reg19]; exact hs18_x21, ?_,
        hu_lat, hv_lat, hdet_uv, hnu0_pos, by omega, hnv_lim, by change 0 ≤ 1 * (2 * u0.dot v0); linarith⟩
      change s21.getReg .x6 = BitVec.ofInt 64 (1 * (2 * u0.dot v0))
      rw [hx6_21, reg20, reg19, hs18_x6, ofInt_slli]; congr 1; norm_num; ring
  · -- dot < 0 -> pc = 19: SUB x6, x0, x6; BLTU x21, x20, 44; SLLI (23 cycles total from s5!)
    have hneg : u0.dot v0 < 0 := by omega
    have hslt : (s18.getReg .x6).slt (s18.getReg .x0) = true := hslt_dot.mpr hneg
    simp only [hslt, not_true_eq_false, ↓reduceIte] at pc19
    obtain ⟨s20, r20, pc20, hx6_20, reg20⟩ := run_sub regs (entry_mem 19 (.SUB .x6 .x0 .x6) (by simp [entryPart])) pc19 (by omega) (by decide)
    obtain ⟨s21, r21, pc21, reg21⟩ := run_bltu regs (entry_mem 20 (.BLTU .x21 .x20 (off13 20 44)) (by simp [entryPart])) pc20 (by omega) (by omega)
    have hv6_20 : s20.getReg .x6 = BitVec.ofInt 64 (-(u0.dot v0)) := by
      rw [hx6_20, show s19.getReg .x0 = 0#64 from rfl, reg19, hs18_x6, ofInt_neg]
    have hult_nv : (s20.getReg .x21).ult (s20.getReg .x20) = true ↔ v0.norm < u0.norm := by
      rw [reg20 _ (by decide), reg20 _ (by decide), reg19, reg19, hs18_x21, hs18_x20]
      exact ofInt_ult_iff v0.norm_nonneg (by linarith) u0.norm_nonneg (by linarith)
    by_cases hlt : v0.norm < u0.norm
    · have hbr : (s20.getReg .x21).ult (s20.getReg .x20) = true := hult_nv.mpr hlt
      simp only [hbr, ↓reduceIte] at pc21
      obtain ⟨s22, r22, pc22, hx7_22, reg22⟩ := run_slli regs (entry_mem 44 (.SLLI .x7 .x6 1) (by simp [entryPart])) pc21 (by omega) (by decide)
      refine ⟨false, false, v0, u0, 23, s22, ((((r5_18.thenDo r19).thenDo r20).thenDo r21).thenDo r22).weaken (by omega) (by omega),
        by omega, pc22, by rw [reg22 _ (by decide), reg21, reg20 _ (by decide), reg19]; exact hs18_a1,
        by rw [reg22 _ (by decide), reg21, reg20 _ (by decide), reg19]; exact hv9_18,
        by rw [reg22 _ (by decide), reg21, reg20 _ (by decide), reg19]; exact hs18_x8,
        by rw [reg22 _ (by decide), reg21, reg20 _ (by decide), reg19]; exact hs18_x21,
        by rw [reg22 _ (by decide), reg21, reg20 _ (by decide), reg19]; exact hs18_x20, ?_,
        hv_lat, hu_lat, by rw [show v0.det u0 = -(u0.det v0) by unfold Vec2.det; ring, abs_neg, hdet_uv],
        hnv0_pos, le_of_lt hlt, hnu_lim, by rw [Vec2.dot_comm]; change 0 ≤ (-1) * (2 * u0.dot v0); linarith⟩
      change s22.getReg .x7 = BitVec.ofInt 64 ((-1) * (2 * v0.dot u0))
      rw [hx7_22, reg21, hv6_20, ofInt_slli, Vec2.dot_comm]; congr 1; norm_num; ring
    · have hnot2 : ¬ (s20.getReg .x21).ult (s20.getReg .x20) = true := by rw [hult_nv]; omega
      simp only [hnot2, not_false_eq_true, ↓reduceIte] at pc21
      obtain ⟨s22, r22, pc22, hx6_22, reg22⟩ := run_slli regs (entry_mem 21 (.SLLI .x6 .x6 1) (by simp [entryPart])) pc21 (by omega) (by decide)
      refine ⟨true, false, u0, v0, 23, s22, ((((r5_18.thenDo r19).thenDo r20).thenDo r21).thenDo r22).weaken (by omega) (by omega),
        by omega, pc22, by rw [reg22 _ (by decide), reg21, reg20 _ (by decide), reg19]; exact hs18_a1,
        by rw [reg22 _ (by decide), reg21, reg20 _ (by decide), reg19]; exact hs18_x8,
        by rw [reg22 _ (by decide), reg21, reg20 _ (by decide), reg19]; exact hv9_18,
        by rw [reg22 _ (by decide), reg21, reg20 _ (by decide), reg19]; exact hs18_x20,
        by rw [reg22 _ (by decide), reg21, reg20 _ (by decide), reg19]; exact hs18_x21, ?_,
        hu_lat, hv_lat, hdet_uv, hnu0_pos, by omega, hnv_lim, by change 0 ≤ (-1) * (2 * u0.dot v0); linarith⟩
      change s22.getReg .x6 = BitVec.ofInt 64 ((-1) * (2 * u0.dot v0))
      rw [hx6_22, reg21, hv6_20, ofInt_slli]; congr 1; norm_num; ring

/-- `k = 2`, `p = 2` certificate run (`W = 219` cycles, `S = 23392` bits)!! -/
theorem run_k2 (basis : Basis 2) (input : RiscvDimensionInput 2 basis) :
    let W := 219
    let S := 23392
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
  have himg_sz : image.byteSize = 2604 := by unfold Image.byteSize; rw [image_code_length]; rfl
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
  have ha0_0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE := rfl
  have ha1_0 : s0.getReg .x11 = word 0x200028 := by change BitVec.ofNat 64 (riscvDimensionOutputBase 2 2) = _; rw [hout]
  have hx12_0 : s0.getReg .x12 = 2#64 := rfl
  have hx13_0 : s0.getReg .x13 = 1#64 := by change BitVec.ofNat 64 (inputLimbs 2) = 1#64; rw [iw]
  have hpc0 : s0.pc = pcOf 0 := rfl
  obtain ⟨s1, r1, pc1, hx8_1, reg1, mem1⟩ := run_ld regs (entry_mem 0 (.LD .x8 .x10 8) (by simp [entryPart])) hpc0
    (by omega) (by decide) (by rw [ha0_0]; rfl) hld0 (accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE]))
  obtain ⟨s2, r2, pc2, reg2, mem2⟩ := run_beq regs (entry_mem 1 (.BEQ .x12 .x13 (off13 1 222)) (by simp [entryPart])) pc1 (by omega) (by omega)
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
  obtain ⟨roleA, isPos, u, v, ce, se, rentry, hce, pce, ha1e, hue, hve, hnue, hnve, hd2e,
      hu_lat, hv_lat, hdet_uv, hnu1, hle_uv, hnv_lim, hd2_nn⟩ :=
    step_entry_arith hdet pc5 ha1_5 hx8_5 hx9_5 hx18_5 hx19_5 hu0_lat hv0_lat hdet0 (hnorm_lim 0) (hnorm_lim 1)
  obtain ⟨isA, w, w', crun, sex, rrun, hcrun, hex, hw_lt, hw_lat, hw_det, hw_le, hw_red⟩ :=
    step_R0_and_loop hdet pce ha1e hue hve hnue hnve hd2e hu_lat hv_lat hdet_uv hnu1 hle_uv hnv_lim hd2_nn
  obtain ⟨fin, rexit, fecall, fx5, fx10, fm0, fm1⟩ :=
    step_exit_pack hex hw_lt (by decide) (by norm_num [MEMORY_BYTES]) hst0 hst1
  have htot := (((r05.thenDo rentry).thenDo rrun).thenDo rexit).weaken
    (by omega : 5 + ce + crun + 7 ≤ 218) (by omega : 5 + ce + crun + 7 ≤ 218)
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

end HermiteSVP.Fast219
