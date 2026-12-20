import Submission.Mid2SStep

namespace HermiteSVP.Mid2S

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
    (hlt : idx < 300) (hnz : rd ≠ .x0)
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
    (h1 : idx < 300) (h2 : tgt < 300) :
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

private lemma inLattice_vecNeg {basis : Basis 2} {v : Vec2}
    (hv : InLattice basis (vecToFin2 v)) :
    InLattice basis (vecToFin2 (vecNeg v)) := by
  obtain ⟨cv, hcv⟩ := hv
  refine ⟨fun j => -cv j, fun i => ?_⟩
  have h2 := hcv i
  fin_cases i <;> (simp only [vecToFin2, vecNeg, Fin.sum_univ_two] at h2 ⊢; rw [h2]; ring)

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

private theorem reduced_short (basis : Basis 2) (u v : Vec2)
    (hdet_eq : |u.det v| = |basis.det|) (hdet : basis.det ≠ 0)
    (hu_lat : InLattice basis (vecToFin2 u))
    (hle : u.norm ≤ v.norm) (hred : |2 * u.dot v| ≤ u.norm) :
    HermiteShortVector 87967528 81863009 basis (vecToFin2 u) := by
  have hdet_uv : u.det v ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hdet_eq
    exact hdet (abs_eq_zero.mp hdet_eq.symm)
  have hnu : 1 ≤ u.norm := norm_pos_of_det_ne_zero hdet_uv
  have hsq_u : squaredNorm (vecToFin2 u) = u.norm := by
    simp only [squaredNorm, vecToFin2, Vec2.norm, Fin.sum_univ_two]
  have hne : vecToFin2 u ≠ 0 := by
    intro h0
    have hx : u.x = 0 := congrFun h0 0
    have hy : u.y = 0 := congrFun h0 1
    unfold Vec2.norm at hnu; rw [hx, hy] at hnu; omega
  refine ⟨hne, hu_lat, ?_⟩
  have h34 : 3 * u.norm ^ 2 ≤ 4 * (u.det v) ^ 2 := by
    have hid : (u.det v)^2 + (u.dot v)^2 = u.norm * v.norm := by
      unfold Vec2.det Vec2.dot Vec2.norm; ring
    have hd2 : 4 * (u.dot v)^2 ≤ u.norm^2 := by
      have : (2 * u.dot v)^2 ≤ u.norm^2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hred 2
      linarith
    nlinarith
  have hdet_sq : (u.det v)^2 = basis.det^2 := by
    rw [← sq_abs (u.det v), ← sq_abs basis.det, hdet_eq]
  rw [hdet_sq] at h34
  unfold HermiteLengthBound
  rw [hsq_u]
  have hnu_pos : (0 : ℝ) < (u.norm : ℝ) := by exact_mod_cast (show 0 < u.norm by omega)
  have hdet_pos : (0 : ℝ) < (|basis.det| : ℝ) := by
    exact_mod_cast (abs_pos.mpr hdet)
  have h34r : 3 * (u.norm : ℝ)^2 ≤ 4 * ((|basis.det| : Int) : ℝ)^2 := by
    have : (|basis.det|)^2 = basis.det^2 := sq_abs _
    rw [← this] at h34; exact_mod_cast h34
  have hgamma : (4 : ℝ) / 3 ≤ ((87967528 : ℝ) / 81863009)^4 := by norm_num
  have hpow4 : (Real.sqrt (u.norm : ℝ))^4 = (u.norm : ℝ)^2 := by
    rw [show (4 : Nat) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (le_of_lt hnu_pos)]
  have hdet_rpow : (|((basis.det : Int) : ℝ)| ^ ((2 : Nat) : ℝ)⁻¹)^4 = ((|basis.det| : Int) : ℝ)^2 := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (le_of_lt hdet_pos), ← Int.cast_abs]
    norm_num
  have hlhs_nn : 0 ≤ Real.sqrt (u.norm : ℝ) := Real.sqrt_nonneg _
  have hrhs_nn : 0 ≤ ((87967528 : ℝ) / 81863009) * (|((basis.det : Int) : ℝ)| ^ ((2 : Nat) : ℝ)⁻¹) := by
    apply mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _)
  have h4le : (Real.sqrt (u.norm : ℝ))^4 ≤ (((87967528 : ℝ) / 81863009) * (|((basis.det : Int) : ℝ)| ^ ((2 : Nat) : ℝ)⁻¹))^4 := by
    rw [mul_pow, hpow4, hdet_rpow]
    nlinarith
  exact le_of_pow_le_pow_left₀ (by norm_num : (4 : Nat) ≠ 0) hrhs_nn h4le

/-! ### Strong induction on `u.norm` for the entire main loop! -/

theorem run_loop {regs : MemoryRegions} {basis : Basis 2}
    (hdet : basis.det ≠ 0) (outBase : Nat) :
    ∀ (m : Nat) (roleA : Bool) (u v : Vec2) (s : State),
      u.norm.toNat ≤ m →
      LoopInv roleA u v outBase s →
      InLattice basis (vecToFin2 u) →
      InLattice basis (vecToFin2 v) →
      |u.det v| = |basis.det| →
      1 ≤ u.norm → u.norm < v.norm → v.norm < 2^35 →
      0 ≤ 2 * u.dot v → |2 * u.dot v| ≤ v.norm →
      ∃ (isA : Bool) (w w' : Vec2) (c : Nat) (s_exit : State),
        GuardedRunsLE regs image s s_exit c c ∧
        ExitInv isA w outBase s_exit ∧
        w.norm < 2^35 ∧
        InLattice basis (vecToFin2 w) ∧
        |w.det w'| = |basis.det| ∧
        w.norm ≤ w'.norm ∧
        |2 * w.dot w'| ≤ w.norm ∧
        LoopBudget c u v := by
  intro m
  induction m with
  | zero =>
    intro roleA u v s hm _ _ _ _ hnu1 _ _ _ _
    omega
  | succ m ih =>
    intro roleA u v s hm hinv hu_lat hv_lat hdet_uv hnu1 hlt hnv_lt hd2_nn hd2_nv
    have hdet_nz : u.det v ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hdet_uv; exact hdet (abs_eq_zero.mp hdet_uv.symm)
    cases step_main regs hinv hdet_nz hnu1 hlt hnv_lt hd2_nn hd2_nv with
    | exitU c s' hrun hex hred hbud =>
      obtain ⟨v', hdv', hle', hred'⟩ := hred
      exact ⟨roleA, u, v', c, s', hrun, hex, by omega, hu_lat, by rw [hdv']; exact hdet_uv, hle', hred', hbud⟩
    | exitV c v' s' hrun hex hv' hv'_lt hred' hbud =>
      subst hv'
      exact ⟨!roleA, v.subMul 2 u, u, c, s', hrun, hex, by omega,
        inLattice_subMul 2 hu_lat hv_lat, by rw [det_swap_subMul, hdet_uv], le_of_lt hv'_lt, hred', hbud⟩
    | cont q ssame c vnext s' hrun hinv' hvnext hv'_lt hd2'_le hd2'_nn hd2'_sign hq2_dpos hbucket hmc =>
      set v' := v.subMul q u
      have hdet_v' : |v'.det u| = |basis.det| := by rw [det_swap_subMul, hdet_uv]
      have hdet_vnext : |vnext.det u| = |basis.det| := by
        rcases hvnext with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hdet_v'
        · rw [vecNeg_det_left, abs_neg]; exact hdet_v'
      have hvnext_norm : vnext.norm = v'.norm := by
        rcases hvnext with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · rfl
        · exact vecNeg_norm v'
      have hv'_pos : 1 ≤ v'.norm := norm_pos_of_det_ne_zero (by
        intro h0; rw [h0, abs_zero] at hdet_v'; exact hdet (abs_eq_zero.mp hdet_v'.symm))
      have hvnext_lat : InLattice basis (vecToFin2 vnext) := by
        rcases hvnext with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact inLattice_subMul q hu_lat hv_lat
        · exact inLattice_vecNeg (inLattice_subMul q hu_lat hv_lat)
      have hvnext_hd2 : |2 * vnext.dot u| ≤ u.norm := by
        rcases hvnext with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · rw [Vec2.dot_comm]; exact hd2'_le
        · rw [vecNeg_dot_left, show 2 * -(v'.dot u) = -(2 * v'.dot u) by ring, abs_neg, Vec2.dot_comm]; exact hd2'_le
      obtain ⟨isA, w, w', crest, sex, rrest, hex, hw_lt, hw_lat, hw_det, hw_le, hw_red, hbud_r⟩ :=
        ih (!roleA) vnext u s' (by omega) hinv' hvnext_lat hu_lat hdet_vnext
          (by omega) (by omega) (by omega) hd2'_nn hvnext_hd2
      have hbud_v' : LoopBudget crest v' u := by
        rcases hvnext with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hbud_r
        · exact loopBudget_vecNeg_left hbud_r
      exact ⟨isA, w, w', c + crest, sex, (hrun.thenDo rrest).weaken (by omega) (by omega),
        hex, hw_lt, hw_lat, hw_det, hw_le, hw_red,
        loop_step_budget hnu1 hlt hv'_pos hv'_lt hd2'_le hd2'_sign hq2_dpos hbucket hmc hbud_v'⟩

/-! ### Round 0 (`R0_A = 23`, `R0_B = 134`) + Main Loop ≤ 193 cycles! -/

def r0Start (roleA : Bool) : Nat := if roleA then 23 else 134

private def r0Part (roleA : Bool) : List (Nat × Instr) :=
  let c := stateCfg roleA
  let r := r0Start roleA
  [ (r + 0,  .SLLI .x28 c.nuReg 1),
    (r + 1,  .SUB  c.doutReg c.dinReg .x28),
    (r + 2,  .BLT  c.nuReg c.doutReg (off13 (r + 2) (r + 9))),
    (r + 3,  .ADD  .x29 c.doutReg c.nuReg),
    (r + 4,  .SUB  c.nvReg c.nvReg .x29),
    (r + 5,  .BGEU c.nvReg c.nuReg (off13 (r + 5) c.idxExitU)),
    (r + 6,  .SUB  c.vReg c.vReg c.uReg),
    (r + 7,  .BLT  .x0 c.doutReg (off13 (r + 7) c.idxNext)),
    (r + 8,  .JAL  .x0 (off21 (r + 8) c.idxExitV)),
    (r + 9,  .SUB  c.doutReg c.doutReg .x28),
    (r + 10, .BGE  c.doutReg c.nuReg (off13 (r + 10) (r + 18))),
    (r + 11, .ADD  .x29 c.dinReg c.doutReg),
    (r + 12, .SUB  c.nvReg c.nvReg .x29),
    (r + 13, .BGEU c.nvReg c.nuReg (off13 (r + 13) c.idxExitU)),
    (r + 14, .SLLI .x29 c.uReg 1),
    (r + 15, .BLT  c.doutReg .x0 (off13 (r + 15) (r + 22))),
    (r + 16, .SUB  c.vReg c.vReg .x29),
    (r + 17, .JAL  .x0 (off21 (r + 17) c.idxNext)),
    (r + 18, .SLLI .x28 .x28 1),
    (r + 19, .SUB  .x29 c.doutReg c.nuReg),
    (r + 20, .BLT  .x29 c.nuReg (off13 (r + 20) c.idxQ3a)),
    (r + 21, .JAL  .x0 (off21 (r + 21) c.idxGe6)),
    (r + 22, .SUB  c.doutReg .x0 c.doutReg),
    (r + 23, .SUB  c.vReg .x29 c.vReg) ]

private theorem check_r0 (roleA : Bool) : checkList (r0Part roleA) = true := by
  cases roleA <;> decide

private lemma r0_mem (roleA : Bool) (idx : Nat) (ins : Instr) (hm : (idx, ins) ∈ r0Part roleA) :
    instrMatches idx ins = true :=
  instr_of_mem (check_r0 roleA) idx ins hm

private lemma r0_finish_loop {regs : MemoryRegions} {basis : Basis 2} {roleA : Bool}
    {u v : Vec2} {outBase : Nat} {s : State}
    (hdet : basis.det ≠ 0)
    (hu_lat : InLattice basis (vecToFin2 u)) (hv_lat : InLattice basis (vecToFin2 v))
    (hdet_uv : |u.det v| = |basis.det|)
    (hnu1 : 1 ≤ u.norm) (hle_uv : u.norm ≤ v.norm) (hnv_lim : v.norm ≤ 2 * 131071^2)
    (q ssame : Int) (c0 : Nat) (vnext : Vec2) (s' : State)
    (hsame_eq : ssame = 1 ∨ ssame = -1)
    (r0 : GuardedRunsLE regs image s s' c0 c0)
    (hinv' : LoopInv (!roleA) vnext u outBase s')
    (hvnext : (ssame = 1 ∧ vnext = v.subMul q u) ∨ (ssame = -1 ∧ vnext = vecNeg (v.subMul q u)))
    (hv'_lt : (v.subMul q u).norm < u.norm)
    (hd2'_le : |2 * u.dot (v.subMul q u)| ≤ u.norm)
    (hd2'_nn : 0 ≤ 2 * vnext.dot u)
    (hd2'_sign : 2 * u.dot (v.subMul q u) = ssame * |2 * u.dot (v.subMul q u)|)
    (hcond : R0Cond q ssame c0) :
    ∃ (isA : Bool) (w w' : Vec2) (c : Nat) (s_exit : State),
      GuardedRunsLE regs image s s_exit c c ∧ c ≤ 193 ∧
      ExitInv isA w outBase s_exit ∧
      w.norm < 2^35 ∧
      InLattice basis (vecToFin2 w) ∧
      |w.det w'| = |basis.det| ∧
      w.norm ≤ w'.norm ∧
      |2 * w.dot w'| ≤ w.norm := by
  set v' := v.subMul q u
  have hnv_lt : v.norm < 2^35 := by
    have : (2 * 131071^2 : Int) < 2^35 := by norm_num
    linarith
  have hdet_v' : |v'.det u| = |basis.det| := by rw [det_swap_subMul, hdet_uv]
  have hdet_vnext : |vnext.det u| = |basis.det| := by
    rcases hvnext with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hdet_v'
    · rw [vecNeg_det_left, abs_neg]; exact hdet_v'
  have hvnext_norm : vnext.norm = v'.norm := by
    rcases hvnext with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rfl
    · exact vecNeg_norm v'
  have hv'_pos : 1 ≤ v'.norm := norm_pos_of_det_ne_zero (by
    intro h0; rw [h0, abs_zero] at hdet_v'; exact hdet (abs_eq_zero.mp hdet_v'.symm))
  have hvnext_lat : InLattice basis (vecToFin2 vnext) := by
    rcases hvnext with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact inLattice_subMul q hu_lat hv_lat
    · exact inLattice_vecNeg (inLattice_subMul q hu_lat hv_lat)
  have hvnext_hd2 : |2 * vnext.dot u| ≤ u.norm := by
    rcases hvnext with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rw [Vec2.dot_comm]; exact hd2'_le
    · rw [vecNeg_dot_left, show 2 * -(v'.dot u) = -(2 * v'.dot u) by ring, abs_neg, Vec2.dot_comm]; exact hd2'_le
  obtain ⟨isA, w, w', crest, sex, rrest, hex, hw_lt, hw_lat, hw_det, hw_le, hw_red, hbud_r⟩ :=
    run_loop (regs := regs) hdet outBase vnext.norm.toNat (!roleA) vnext u s' (le_refl _) hinv'
      hvnext_lat hu_lat hdet_vnext (by omega) (by omega) (by omega) hd2'_nn hvnext_hd2
  have hbud_v' : LoopBudget crest v' u := by
    rcases hvnext with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hbud_r
    · exact loopBudget_vecNeg_left hbud_r
  have hle193 : c0 + crest ≤ 193 :=
    r0_bound_cycles hnu1 hle_uv hnv_lim hv'_pos hv'_lt hd2'_le ssame hsame_eq hd2'_sign hcond hbud_v'
  exact ⟨isA, w, w', c0 + crest, sex, r0.thenDo rrest,
    hle193, hex, hw_lt, hw_lat, hw_det, hw_le, hw_red⟩

private lemma mainCond_to_r0Cond_q3a {q ssame : Int} {csub : Nat}
    (hmc : MainCond q ssame (5 + csub)) (hq3 : q = 3) (hss : ssame = -1) :
    R0Cond q ssame (8 + csub) := by
  subst hq3; subst hss
  rcases hmc with ⟨h, _, _⟩ | ⟨_, _, hc⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
  all_goals try omega
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)))

private lemma mainCond_to_r0Cond_ge6 {q ssame : Int} {csub : Nat}
    (hmc : MainCond q ssame (5 + csub)) (hq3 : 3 ≤ q) (hnot3a : ¬ (q = 3 ∧ ssame = -1)) :
    R0Cond q ssame (9 + csub) := by
  rcases hmc with ⟨rfl, rfl, hc⟩ | ⟨rfl, rfl, hc⟩ | ⟨rfl, rfl, hc⟩ | ⟨rfl, rfl, hc⟩ | ⟨rfl, rfl, hc⟩ |
    ⟨rfl, rfl, hc⟩ | ⟨rfl, rfl, hc⟩ | ⟨rfl, rfl, hc⟩ | ⟨rfl, rfl, hc⟩ | ⟨hq7, rfl, hc⟩ | ⟨hq7, rfl, hc⟩
  · -- q = 2 impossible since hmc comes from ge6? Actually R0Cond has (2,1,12) not 9+csub; handle via hq3 below!
    exfalso; omega
  · exact absurd ⟨rfl, rfl⟩ hnot3a
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq7, rfl, by omega⟩)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq7, rfl, by omega⟩)))))))))))

set_option maxHeartbeats 600000 in
/-- Execute Round 0 + the entire main loop, proving total cycles ≤ 193! -/
theorem step_R0_and_loop {regs : MemoryRegions} {basis : Basis 2} {roleA : Bool}
    {u v : Vec2} {outBase : Nat} {s : State}
    (hdet : basis.det ≠ 0)
    (hpc : s.pc = pcOf (r0Start roleA))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA).nvReg = BitVec.ofInt 64 v.norm)
    (hd2 : s.getReg (stateCfg roleA).dinReg = BitVec.ofInt 64 (2 * u.dot v))
    (hu_lat : InLattice basis (vecToFin2 u)) (hv_lat : InLattice basis (vecToFin2 v))
    (hdet_uv : |u.det v| = |basis.det|)
    (hnu1 : 1 ≤ u.norm) (hle_uv : u.norm ≤ v.norm) (hnv_lim : v.norm ≤ 2 * 131071^2)
    (hd2_nn : 0 ≤ 2 * u.dot v) :
    ∃ (isA : Bool) (w w' : Vec2) (c : Nat) (s_exit : State),
      GuardedRunsLE regs image s s_exit c c ∧ c ≤ 193 ∧
      ExitInv isA w outBase s_exit ∧
      w.norm < 2^35 ∧
      InLattice basis (vecToFin2 w) ∧
      |w.det w'| = |basis.det| ∧
      w.norm ≤ w'.norm ∧
      |2 * w.dot w'| ≤ w.norm := by
  set c := stateCfg roleA
  set d2 := 2 * u.dot v
  set r0 := r0Start roleA
  have hr0_lt : r0 < 150 := by cases roleA <;> decide
  have hexu_lt : c.idxExitU < 300 := by cases roleA <;> decide
  have hexv_lt : c.idxExitV < 300 := by cases roleA <;> decide
  have hnxt_lt : c.idxNext < 300 := by cases roleA <;> decide
  have hq3a_lt : c.idxQ3a < 300 := by cases roleA <;> decide
  have hge6_lt : c.idxGe6 < 300 := by cases roleA <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> decide
  have hnv_lt : v.norm < 2^35 := by
    have : (2 * 131071^2 : Int) < 2^35 := by norm_num
    linarith
  have hd2_le2nv : d2 ≤ 2 * v.norm := by
    have hcs := vec_cauchy_schwarz u v
    have hsq : d2^2 ≤ (2 * v.norm)^2 := by dsimp only [d2]; nlinarith
    nlinarith
  have h63 : (12 : Int) * 2^35 < 2^63 := by norm_num
  have h64 : (2^36 : Int) < 2^64 := by norm_num
  have finish_loop := @r0_finish_loop regs basis roleA u v outBase s hdet hu_lat hv_lat hdet_uv hnu1 hle_uv hnv_lim
  obtain ⟨s1, r1, pc1, hx28_1, reg1⟩ := run_slli regs (r0_mem roleA (r0 + 0) (.SLLI .x28 c.nuReg 1) (by simp [r0Part, r0, c])) hpc (by omega) (by decide)
  obtain ⟨s2, r2, pc2, hdout_2, reg2⟩ := run_sub regs (r0_mem roleA (r0 + 1) (.SUB c.doutReg c.dinReg .x28) (by simp [r0Part, r0, c])) pc1 (by omega) hdnz
  obtain ⟨s3, r3, pc3, reg3⟩ := run_blt regs (r0_mem roleA (r0 + 2) (.BLT c.nuReg c.doutReg (off13 (r0 + 2) (r0 + 9))) (by simp [r0Part, r0, c])) pc2 (by omega) (by omega)
  have hv28_1 : s1.getReg .x28 = BitVec.ofInt 64 (2 * u.norm) := by
    rw [hx28_1, hnu, ofInt_slli]; congr 1; norm_num; ring
  have hvdout_2 : s2.getReg c.doutReg = BitVec.ofInt 64 (d2 - 2 * u.norm) := by
    rw [hdout_2, reg1 _ (by cases roleA <;> decide), hd2, hv28_1, ofInt_sub]
  have hs2_nu : s2.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
    rw [reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hnu]
  have hslt_ge2 : (s2.getReg c.nuReg).slt (s2.getReg c.doutReg) = true ↔ 3 * u.norm < d2 := by
    rw [hs2_nu, hvdout_2, ofInt_slt_iff (by omega) (by omega) (by omega) (by omega)]; omega
  have r03 : GuardedRunsLE regs image s s3 3 3 := ((r1.thenDo r2).thenDo r3).weaken (by omega) (by omega)
  by_cases hgt3 : 3 * u.norm < d2
  · have hbr : (s2.getReg c.nuReg).slt (s2.getReg c.doutReg) = true := hslt_ge2.mpr hgt3
    simp only [hbr, ↓reduceIte] at pc3
    obtain ⟨s4, r4, pc4, hdout_4, reg4⟩ := run_sub regs (r0_mem roleA (r0 + 9) (.SUB c.doutReg c.doutReg .x28) (by simp [r0Part, r0, c])) pc3 (by omega) hdnz
    obtain ⟨s5, r5, pc5, reg5⟩ := run_bge regs (r0_mem roleA (r0 + 10) (.BGE c.doutReg c.nuReg (off13 (r0 + 10) (r0 + 18))) (by simp [r0Part, r0, c])) pc4 (by omega) (by omega)
    have hvdout_4 : s4.getReg c.doutReg = BitVec.ofInt 64 (d2 - 4 * u.norm) := by
      rw [hdout_4, reg3, hvdout_2, reg3, reg2 _ (by cases roleA <;> decide), hv28_1, ofInt_sub]; congr 1; ring
    have hs4_nu : s4.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg4 _ (by cases roleA <;> decide), reg3, hs2_nu]
    have hs4_a1 : s4.getReg .x11 = BitVec.ofNat 64 outBase := by rw [reg4 _ (by cases roleA <;> decide), reg3, reg2 _ (by cases roleA <;> decide), reg1 _ (by decide), ha1]
    have hs4_u : s4.getReg c.uReg = BitVec.ofInt 64 (pack u) := by rw [reg4 _ (by cases roleA <;> decide), reg3, reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hu]
    have hs4_v : s4.getReg c.vReg = BitVec.ofInt 64 (pack v) := by rw [reg4 _ (by cases roleA <;> decide), reg3, reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hv]
    have hs4_nv : s4.getReg c.nvReg = BitVec.ofInt 64 v.norm := by rw [reg4 _ (by cases roleA <;> decide), reg3, reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hnv]
    have hs4_din : s4.getReg c.dinReg = BitVec.ofInt 64 d2 := by rw [reg4 _ (by cases roleA <;> decide), reg3, reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hd2]
    have r05 : GuardedRunsLE regs image s s5 5 5 := ((r03.thenDo r4).thenDo r5).weaken (by omega) (by omega)
    have hslt_5 : (s4.getReg c.doutReg).slt (s4.getReg c.nuReg) = true ↔ d2 < 5 * u.norm := by
      rw [hvdout_4, hs4_nu, ofInt_slt_iff (by omega) (by omega) (by omega) (by omega)]; omega
    by_cases hge5 : 5 * u.norm ≤ d2
    · -- r0 + 18 .. r0 + 21 -> q3a (8 cyc) or ge6 (9 cyc)
      have hnot : ¬ (s4.getReg c.doutReg).slt (s4.getReg c.nuReg) = true := by rw [hslt_5]; omega
      simp only [hnot, not_false_eq_true, ↓reduceIte] at pc5
      obtain ⟨s6, r6, pc6, hx28_6, reg6⟩ := run_slli regs (r0_mem roleA (r0 + 18) (.SLLI .x28 .x28 1) (by simp [r0Part, r0, c])) pc5 (by omega) (by decide)
      obtain ⟨s7, r7, pc7, hx29_7, reg7⟩ := run_sub regs (r0_mem roleA (r0 + 19) (.SUB .x29 c.doutReg c.nuReg) (by simp [r0Part, r0, c])) pc6 (by omega) (by decide)
      obtain ⟨s8, r8, pc8, reg8⟩ := run_blt regs (r0_mem roleA (r0 + 20) (.BLT .x29 c.nuReg (off13 (r0 + 20) c.idxQ3a)) (by simp [r0Part, r0, c])) pc7 (by omega) hq3a_lt
      have hv28_6 : s6.getReg .x28 = BitVec.ofInt 64 (4 * u.norm) := by
        rw [hx28_6, reg5, reg4 _ (by cases roleA <;> decide), reg3, reg2 _ (by cases roleA <;> decide), hv28_1, ofInt_slli]; congr 1; norm_num; ring
      have hv29_7 : s7.getReg .x29 = BitVec.ofInt 64 (d2 - 5 * u.norm) := by
        rw [hx29_7, reg6 _ (by cases roleA <;> decide), reg5, hvdout_4, reg6 _ (by cases roleA <;> decide), reg5, hs4_nu, ofInt_sub]; congr 1; ring
      have hs7_nu : s7.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg7 _ (by cases roleA <;> decide), reg6 _ (by cases roleA <;> decide), reg5, hs4_nu]
      have hs7_a1 : s7.getReg .x11 = BitVec.ofNat 64 outBase := by rw [reg7 _ (by decide), reg6 _ (by decide), reg5, hs4_a1]
      have hs7_u : s7.getReg c.uReg = BitVec.ofInt 64 (pack u) := by rw [reg7 _ (by cases roleA <;> decide), reg6 _ (by cases roleA <;> decide), reg5, hs4_u]
      have hs7_v : s7.getReg c.vReg = BitVec.ofInt 64 (pack v) := by rw [reg7 _ (by cases roleA <;> decide), reg6 _ (by cases roleA <;> decide), reg5, hs4_v]
      have hs7_nv : s7.getReg c.nvReg = BitVec.ofInt 64 v.norm := by rw [reg7 _ (by cases roleA <;> decide), reg6 _ (by cases roleA <;> decide), reg5, hs4_nv]
      have hs7_din : s7.getReg c.dinReg = BitVec.ofInt 64 d2 := by rw [reg7 _ (by cases roleA <;> decide), reg6 _ (by cases roleA <;> decide), reg5, hs4_din]
      have hs7_dout : s7.getReg c.doutReg = BitVec.ofInt 64 (d2 - 4 * u.norm) := by rw [reg7 _ (by cases roleA <;> decide), reg6 _ (by cases roleA <;> decide), reg5, hvdout_4]
      have r08 : GuardedRunsLE regs image s s8 8 8 := (((r05.thenDo r6).thenDo r7).thenDo r8).weaken (by omega) (by omega)
      have hslt_6 : (s7.getReg .x29).slt (s7.getReg c.nuReg) = true ↔ d2 < 6 * u.norm := by
        rw [hv29_7, hs7_nu, ofInt_slt_iff (by omega) (by omega) (by omega) (by omega)]; omega
      by_cases hlt6 : d2 < 6 * u.norm
      · have hbr2 : (s7.getReg .x29).slt (s7.getReg c.nuReg) = true := hslt_6.mpr hlt6
        simp only [hbr2, ↓reduceIte] at pc8
        cases step_q3a regs pc8 (by rw [reg8]; exact hs7_a1) (by rw [reg8]; exact hs7_u)
            (by rw [reg8]; exact hs7_v) (by rw [reg8]; exact hs7_nu) (by rw [reg8]; exact hs7_nv)
            (by rw [reg8]; exact hs7_din) (by rw [reg8]; exact hs7_dout) (by rw [reg8]; exact hv29_7)
            hnu1 hle_uv hnv_lt hge5 hlt6 with
        | exitU csub s' hrun hex hred _ hcsub =>
          obtain ⟨v', hdv', hle', hred'⟩ := hred
          exact ⟨roleA, u, v', 8 + csub, s', (r08.thenDo hrun).weaken (by omega) (by omega), by omega,
            hex, by omega, hu_lat, by rw [hdv']; exact hdet_uv, hle', hred'⟩
        | cont q ssame csub vnext s' hrun hinv' hvnext hv'_lt hd2'_le hd2'_nn hd2'_sign _ hq3a_iff _ hmc =>
          have hss : ssame = 1 ∨ ssame = -1 := by rcases hvnext with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
          have hq3a : q = 3 ∧ ssame = -1 := hq3a_iff.mpr hlt6
          exact finish_loop q ssame (8 + csub) vnext s' hss ((r08.thenDo hrun).weaken (by omega) (by omega))
            hinv' hvnext hv'_lt hd2'_le hd2'_nn hd2'_sign (mainCond_to_r0Cond_q3a hmc hq3a.1 hq3a.2)
      · have hge6 : 6 * u.norm ≤ d2 := by omega
        have hnot2 : ¬ (s7.getReg .x29).slt (s7.getReg c.nuReg) = true := by rw [hslt_6]; omega
        simp only [hnot2, ↓reduceIte] at pc8
        obtain ⟨s9, r9, pc9, reg9⟩ := run_jal0 regs (r0_mem roleA (r0 + 21) (.JAL .x0 (off21 (r0 + 21) c.idxGe6)) (by simp [r0Part, r0, c])) pc8 (by omega) hge6_lt
        have r09 : GuardedRunsLE regs image s s9 9 9 := (r08.thenDo r9).weaken (by omega) (by omega)
        cases step_ge6 regs pc9 (by rw [reg9, reg8]; exact hs7_a1) (by rw [reg9, reg8]; exact hs7_u)
            (by rw [reg9, reg8]; exact hs7_v) (by rw [reg9, reg8]; exact hs7_nu) (by rw [reg9, reg8]; exact hs7_nv)
            (by rw [reg9, reg8]; exact hs7_din) (by rw [reg9, reg8]; exact hs7_dout)
            (by rw [reg9, reg8, reg7 _ (by decide)]; exact hv28_6) (by rw [reg9, reg8]; exact hv29_7)
            hnu1 hle_uv hnv_lt hge6 with
        | exitU csub s' hrun hex hred _ hcsub =>
          obtain ⟨v', hdv', hle', hred'⟩ := hred
          exact ⟨roleA, u, v', 9 + csub, s', (r09.thenDo hrun).weaken (by omega) (by omega), by omega,
            hex, by omega, hu_lat, by rw [hdv']; exact hdet_uv, hle', hred'⟩
        | cont q ssame csub vnext s' hrun hinv' hvnext hv'_lt hd2'_le hd2'_nn hd2'_sign hq3 hq3a_iff _ hmc =>
          have hss : ssame = 1 ∨ ssame = -1 := by rcases hvnext with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
          have hnot3a : ¬ (q = 3 ∧ ssame = -1) := fun h => by have := hq3a_iff.mp h; omega
          exact finish_loop q ssame (9 + csub) vnext s' hss ((r09.thenDo hrun).weaken (by omega) (by omega))
            hinv' hvnext hv'_lt hd2'_le hd2'_nn hd2'_sign (mainCond_to_r0Cond_ge6 hmc hq3 hnot3a)
    · -- R0 q = 2 (r0 + 11 .. r0 + 17 and r0 + 22 .. r0 + 23): 12 cyc same / 12 cyc alt (fallthrough!), 8 cyc exitU
      have hlt5 : d2 < 5 * u.norm := by omega
      have hbr2 : (s4.getReg c.doutReg).slt (s4.getReg c.nuReg) = true := hslt_5.mpr hlt5
      simp only [hbr2, not_true_eq_false, ↓reduceIte] at pc5
      obtain ⟨s6, r6, pc6, hx29_6, reg6⟩ := run_add regs (r0_mem roleA (r0 + 11) (.ADD .x29 c.dinReg c.doutReg) (by simp [r0Part, r0, c])) pc5 (by omega) (by decide)
      obtain ⟨s7, r7, pc7, hnv_7, reg7⟩ := run_sub regs (r0_mem roleA (r0 + 12) (.SUB c.nvReg c.nvReg .x29) (by simp [r0Part, r0, c])) pc6 (by omega) hnvnz
      obtain ⟨s8, r8, pc8, reg8⟩ := run_bgeu regs (r0_mem roleA (r0 + 13) (.BGEU c.nvReg c.nuReg (off13 (r0 + 13) c.idxExitU)) (by simp [r0Part, r0, c])) pc7 (by omega) hexu_lt
      set v' := v.subMul 2 u
      have hd2'_eq : 2 * u.dot v' = d2 - 4 * u.norm := by dsimp only [v', d2]; rw [d2_subMul]; ring
      have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by rw [hd2'_eq, abs_le]; constructor <;> omega
      have hnv'_eq : v'.norm = v.norm - 2 * (d2 - 2 * u.norm) := by dsimp only [v', d2]; exact Vec2.norm_subMul u v 2
      have hv29_6 : s6.getReg .x29 = BitVec.ofInt 64 (2 * (d2 - 2 * u.norm)) := by
        rw [hx29_6, reg5, hs4_din, reg5, hvdout_4, ofInt_add]; congr 1; ring
      have hvnv_7 : s7.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
        rw [hnv_7, reg6 _ (by cases roleA <;> decide), reg5, hs4_nv, hv29_6, ofInt_sub, hnv'_eq]
      have hs7_nu : s7.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg7 _ (by cases roleA <;> decide), reg6 _ (by cases roleA <;> decide), reg5, hs4_nu]
      have hs7_a1 : s7.getReg .x11 = BitVec.ofNat 64 outBase := by rw [reg7 _ (by cases roleA <;> decide), reg6 _ (by decide), reg5, hs4_a1]
      have hs7_u : s7.getReg c.uReg = BitVec.ofInt 64 (pack u) := by rw [reg7 _ (by cases roleA <;> decide), reg6 _ (by cases roleA <;> decide), reg5, hs4_u]
      have hs7_v : s7.getReg c.vReg = BitVec.ofInt 64 (pack v) := by rw [reg7 _ (by cases roleA <;> decide), reg6 _ (by cases roleA <;> decide), reg5, hs4_v]
      have hs7_dout : s7.getReg c.doutReg = BitVec.ofInt 64 (2 * u.dot v') := by
        rw [reg7 _ (by cases roleA <;> decide), reg6 _ (by cases roleA <;> decide), reg5, hvdout_4, hd2'_eq]
      have r08 : GuardedRunsLE regs image s s8 8 8 := (((r05.thenDo r6).thenDo r7).thenDo r8).weaken (by omega) (by omega)
      have hnv'_hi : v'.norm < 2^64 := by omega
      have hult_iff : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
        rw [hvnv_7, hs7_nu]; exact ofInt_ult_iff v'.norm_nonneg hnv'_hi (by omega) (by omega)
      by_cases hdone : u.norm ≤ v'.norm
      · have hnot : ¬ (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := by rw [hult_iff]; omega
        simp only [hnot, not_false_eq_true, ↓reduceIte] at pc8
        exact ⟨roleA, u, v', 8, s8, r08, by omega,
          ⟨by rw [pc8]; cases roleA <;> rfl, by rw [reg8]; exact hs7_a1, by rw [reg8]; cases roleA <;> exact hs7_u⟩,
          by omega, hu_lat, by rw [Vec2.det_subMul]; exact hdet_uv, hdone, hd2'_abs⟩
      · have hv'_lt : v'.norm < u.norm := by omega
        have hult : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := hult_iff.mpr hv'_lt
        simp only [hult, not_true_eq_false, ↓reduceIte] at pc8
        obtain ⟨s9, r9, pc9, hx29_9, reg9⟩ := run_slli regs (r0_mem roleA (r0 + 14) (.SLLI .x29 c.uReg 1) (by simp [r0Part, r0, c])) pc8 (by omega) (by decide)
        obtain ⟨s10, r10, pc10, reg10⟩ := run_blt regs (r0_mem roleA (r0 + 15) (.BLT c.doutReg .x0 (off13 (r0 + 15) (r0 + 22))) (by simp [r0Part, r0, c])) pc9 (by omega) (by omega)
        have hv29_9 : s9.getReg .x29 = BitVec.ofInt 64 (2 * pack u) := by
          rw [hx29_9, reg8, hs7_u, ofInt_slli]; congr 1; norm_num; ring
        have hs9_dout : s9.getReg c.doutReg = BitVec.ofInt 64 (2 * u.dot v') := by rw [reg9 _ (by cases roleA <;> decide), reg8, hs7_dout]
        have hs9_a1 : s9.getReg .x11 = BitVec.ofNat 64 outBase := by rw [reg9 _ (by decide), reg8, hs7_a1]
        have hs9_u : s9.getReg c.uReg = BitVec.ofInt 64 (pack u) := by rw [reg9 _ (by cases roleA <;> decide), reg8, hs7_u]
        have hs9_v : s9.getReg c.vReg = BitVec.ofInt 64 (pack v) := by rw [reg9 _ (by cases roleA <;> decide), reg8, hs7_v]
        have hs9_nu : s9.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg9 _ (by cases roleA <;> decide), reg8, hs7_nu]
        have hs9_nv : s9.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by rw [reg9 _ (by cases roleA <;> decide), reg8, hvnv_7]
        have r010 : GuardedRunsLE regs image s s10 10 10 := ((r08.thenDo r9).thenDo r10).weaken (by omega) (by omega)
        have hslt_0 : (s9.getReg c.doutReg).slt (s9.getReg .x0) = true ↔ 2 * u.dot v' < 0 := by
          rw [hs9_dout, show s9.getReg .x0 = BitVec.ofInt 64 0 from rfl, ofInt_slt_iff (by omega) (by omega) (by norm_num) (by norm_num)]
        have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
        by_cases hneg : 2 * u.dot v' < 0
        · -- R0_q2a (r0 + 22 .. r0 + 23): falls straight through into c.idxNext!! (12 CYC!)
          have hbr3 : (s9.getReg c.doutReg).slt (s9.getReg .x0) = true := hslt_0.mpr hneg
          simp only [hbr3, ↓reduceIte] at pc10
          obtain ⟨s11, r11, pc11, hdout_11, reg11⟩ := run_sub regs (r0_mem roleA (r0 + 22) (.SUB c.doutReg .x0 c.doutReg) (by simp [r0Part, r0, c])) pc10 (by omega) hdnz
          obtain ⟨s12, r12, pc12, hv_12, reg12⟩ := run_sub regs (r0_mem roleA (r0 + 23) (.SUB c.vReg .x29 c.vReg) (by simp [r0Part, r0, c])) pc11 (by omega) hvnz
          have r012 : GuardedRunsLE regs image s s12 12 12 := ((r010.thenDo r11).thenDo r12).weaken (by omega) (by omega)
          have hinv' : LoopInv (!roleA) (vecNeg v') u outBase s12 := by
            refine ⟨by rw [pc12]; cases roleA <;> rfl,
              by rw [reg12 _ (by cases roleA <;> decide), reg11 _ (by cases roleA <;> decide), reg10, hs9_a1],
              ?_, ?_, ?_, ?_, ?_⟩
            · rw [show (stateCfg (!roleA)).uReg = c.vReg by cases roleA <;> rfl,
                hv_12, reg11 _ (by cases roleA <;> decide), reg11 _ (by cases roleA <;> decide), reg10, reg10, hv29_9, hs9_v]; exact pack_subMul_neg u v 2
            · rw [reg12 _ (by cases roleA <;> decide), reg11 _ (by cases roleA <;> decide), reg10,
                show (stateCfg (!roleA)).vReg = c.uReg by cases roleA <;> rfl, hs9_u]
            · rw [reg12 _ (by cases roleA <;> decide), reg11 _ (by cases roleA <;> decide), reg10,
                show (stateCfg (!roleA)).nuReg = c.nvReg by cases roleA <;> rfl, hs9_nv, vecNeg_norm]
            · rw [reg12 _ (by cases roleA <;> decide), reg11 _ (by cases roleA <;> decide), reg10,
                show (stateCfg (!roleA)).nvReg = c.nuReg by cases roleA <;> rfl, hs9_nu]
            · rw [reg12 _ (by cases roleA <;> decide), show (stateCfg (!roleA)).dinReg = c.doutReg by cases roleA <;> rfl,
                hdout_11, show s10.getReg .x0 = 0#64 from rfl, reg10, hs9_dout, ofInt_neg, vecNeg_dot_left, hcomm]; congr 1; ring
          have hnn : 0 ≤ 2 * (vecNeg v').dot u := by rw [vecNeg_dot_left, hcomm]; omega
          exact finish_loop 2 (-1) 12 (vecNeg v') s12 (Or.inr rfl) r012 hinv' (Or.inr ⟨rfl, rfl⟩) hv'_lt hd2'_abs hnn
            (by rw [abs_of_neg hneg]; ring) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        · -- R0_q2s (r0 + 16 .. r0 + 17): 12 CYC!
          have hnn : 0 ≤ 2 * u.dot v' := by omega
          have hnot3 : ¬ (s9.getReg c.doutReg).slt (s9.getReg .x0) = true := by rw [hslt_0]; omega
          simp only [hnot3, ↓reduceIte] at pc10
          obtain ⟨s11, r11, pc11, hv_11, reg11⟩ := run_sub regs (r0_mem roleA (r0 + 16) (.SUB c.vReg c.vReg .x29) (by simp [r0Part, r0, c])) pc10 (by omega) hvnz
          obtain ⟨s12, r12, pc12, reg12⟩ := run_jal0 regs (r0_mem roleA (r0 + 17) (.JAL .x0 (off21 (r0 + 17) c.idxNext)) (by simp [r0Part, r0, c])) pc11 (by omega) hnxt_lt
          have r012 : GuardedRunsLE regs image s s12 12 12 := ((r010.thenDo r11).thenDo r12).weaken (by omega) (by omega)
          have hinv' : LoopInv (!roleA) v' u outBase s12 := by
            refine ⟨by rw [pc12]; cases roleA <;> rfl,
              by rw [reg12, reg11 _ (by cases roleA <;> decide), reg10, hs9_a1],
              ?_, ?_, ?_, ?_, ?_⟩
            · rw [reg12, show (stateCfg (!roleA)).uReg = c.vReg by cases roleA <;> rfl,
                hv_11, reg10, reg10, hs9_v, hv29_9]; exact pack_subMul u v 2
            · rw [reg12, reg11 _ (by cases roleA <;> decide), reg10,
                show (stateCfg (!roleA)).vReg = c.uReg by cases roleA <;> rfl, hs9_u]
            · rw [reg12, reg11 _ (by cases roleA <;> decide), reg10,
                show (stateCfg (!roleA)).nuReg = c.nvReg by cases roleA <;> rfl, hs9_nv]
            · rw [reg12, reg11 _ (by cases roleA <;> decide), reg10,
                show (stateCfg (!roleA)).nvReg = c.nuReg by cases roleA <;> rfl, hs9_nu]
            · rw [reg12, reg11 _ (by cases roleA <;> decide), reg10,
                show (stateCfg (!roleA)).dinReg = c.doutReg by cases roleA <;> rfl, hcomm, hs9_dout]
          exact finish_loop 2 1 12 v' s12 (Or.inl rfl) r012 hinv' (Or.inl ⟨rfl, rfl⟩) hv'_lt hd2'_abs
            (by rw [hcomm]; exact hnn) (by rw [one_mul, abs_of_nonneg hnn]) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  · -- q0 <= 1 (r0 + 3 .. r0 + 8)
    have hle3 : d2 ≤ 3 * u.norm := by omega
    have hnot : ¬ (s2.getReg c.nuReg).slt (s2.getReg c.doutReg) = true := by rw [hslt_ge2]; omega
    simp only [hnot, ↓reduceIte] at pc3
    obtain ⟨s4, r4, pc4, hx29_4, reg4⟩ := run_add regs (r0_mem roleA (r0 + 3) (.ADD .x29 c.doutReg c.nuReg) (by simp [r0Part, r0, c])) pc3 (by omega) (by decide)
    obtain ⟨s5, r5, pc5, hnv_5, reg5⟩ := run_sub regs (r0_mem roleA (r0 + 4) (.SUB c.nvReg c.nvReg .x29) (by simp [r0Part, r0, c])) pc4 (by omega) hnvnz
    obtain ⟨s6, r6, pc6, reg6⟩ := run_bgeu regs (r0_mem roleA (r0 + 5) (.BGEU c.nvReg c.nuReg (off13 (r0 + 5) c.idxExitU)) (by simp [r0Part, r0, c])) pc5 (by omega) hexu_lt
    set v' := v.subMul 1 u
    have hd2'_eq : 2 * u.dot v' = d2 - 2 * u.norm := by dsimp only [v', d2]; rw [d2_subMul]; ring
    have hnv'_eq : v'.norm = v.norm - (d2 - u.norm) := by dsimp only [v', d2]; rw [Vec2.norm_subMul]; ring
    have hv29_4 : s4.getReg .x29 = BitVec.ofInt 64 (d2 - u.norm) := by
      rw [hx29_4, reg3, hvdout_2, reg3, hs2_nu, ofInt_add]; congr 1; ring
    have hvnv_5 : s5.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [hnv_5, reg4 _ (by cases roleA <;> decide), reg3, reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hnv, hv29_4, ofInt_sub, hnv'_eq]
    have hs5_nu : s5.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg5 _ (by cases roleA <;> decide), reg4 _ (by cases roleA <;> decide), reg3, hs2_nu]
    have hs5_a1 : s5.getReg .x11 = BitVec.ofNat 64 outBase := by rw [reg5 _ (by cases roleA <;> decide), reg4 _ (by decide), reg3, reg2 _ (by cases roleA <;> decide), reg1 _ (by decide), ha1]
    have hs5_u : s5.getReg c.uReg = BitVec.ofInt 64 (pack u) := by rw [reg5 _ (by cases roleA <;> decide), reg4 _ (by cases roleA <;> decide), reg3, reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hu]
    have hs5_v : s5.getReg c.vReg = BitVec.ofInt 64 (pack v) := by rw [reg5 _ (by cases roleA <;> decide), reg4 _ (by cases roleA <;> decide), reg3, reg2 _ (by cases roleA <;> decide), reg1 _ (by cases roleA <;> decide), hv]
    have hs5_dout : s5.getReg c.doutReg = BitVec.ofInt 64 (2 * u.dot v') := by
      rw [reg5 _ (by cases roleA <;> decide), reg4 _ (by cases roleA <;> decide), reg3, hvdout_2, hd2'_eq]
    have r06 : GuardedRunsLE regs image s s6 6 6 := (((r03.thenDo r4).thenDo r5).thenDo r6).weaken (by omega) (by omega)
    have hnv'_hi : v'.norm < 2^64 := by omega
    have hult_iff : (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
      rw [hvnv_5, hs5_nu]; exact ofInt_ult_iff v'.norm_nonneg hnv'_hi (by omega) (by omega)
    by_cases hdone : u.norm ≤ v'.norm
    · have hnot2 : ¬ (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true := by rw [hult_iff]; omega
      simp only [hnot2, not_false_eq_true, ↓reduceIte] at pc6
      have hex_u : ExitInv roleA u outBase s6 :=
        ⟨by rw [pc6]; cases roleA <;> rfl, by rw [reg6]; exact hs5_a1, by rw [reg6]; cases roleA <;> exact hs5_u⟩
      by_cases hle_nu : d2 ≤ u.norm
      · exact ⟨roleA, u, v, 6, s6, r06, by omega, hex_u, by omega, hu_lat, hdet_uv, hle_uv,
          by rw [abs_of_nonneg hd2_nn]; exact hle_nu⟩
      · exact ⟨roleA, u, v', 6, s6, r06, by omega, hex_u, by omega, hu_lat,
          by rw [Vec2.det_subMul]; exact hdet_uv, hdone, by rw [hd2'_eq, abs_le]; constructor <;> omega⟩
    · have hv'_lt : v'.norm < u.norm := by omega
      have hgt_nu : u.norm < d2 := by omega
      have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by rw [hd2'_eq, abs_le]; constructor <;> omega
      have hult : (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true := hult_iff.mpr hv'_lt
      simp only [hult, not_true_eq_false, ↓reduceIte] at pc6
      obtain ⟨s7, r7, pc7, hv_7, reg7⟩ := run_sub regs (r0_mem roleA (r0 + 6) (.SUB c.vReg c.vReg c.uReg) (by simp [r0Part, r0, c])) pc6 (by omega) hvnz
      obtain ⟨s8, r8, pc8, reg8⟩ := run_blt regs (r0_mem roleA (r0 + 7) (.BLT .x0 c.doutReg (off13 (r0 + 7) c.idxNext)) (by simp [r0Part, r0, c])) pc7 (by omega) hnxt_lt
      have hs7_a1 : s7.getReg .x11 = BitVec.ofNat 64 outBase := by rw [reg7 _ (by cases roleA <;> decide), reg6, hs5_a1]
      have hs7_u : s7.getReg c.uReg = BitVec.ofInt 64 (pack u) := by rw [reg7 _ (by cases roleA <;> decide), reg6, hs5_u]
      have hs7_nu : s7.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg7 _ (by cases roleA <;> decide), reg6, hs5_nu]
      have hs7_nv : s7.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by rw [reg7 _ (by cases roleA <;> decide), reg6, hvnv_5]
      have hs7_dout : s7.getReg c.doutReg = BitVec.ofInt 64 (2 * u.dot v') := by rw [reg7 _ (by cases roleA <;> decide), reg6, hs5_dout]
      have hs7_v : s7.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
        rw [hv_7, reg6, reg6, hs5_v, hs5_u]; have h := pack_subMul u v 1; rw [one_mul] at h; exact h
      have r08 : GuardedRunsLE regs image s s8 8 8 := ((r06.thenDo r7).thenDo r8).weaken (by omega) (by omega)
      have hslt_pos : (s7.getReg .x0).slt (s7.getReg c.doutReg) = true ↔ 0 < 2 * u.dot v' := by
        rw [show s7.getReg .x0 = BitVec.ofInt 64 0 from rfl, hs7_dout, ofInt_slt_iff (by norm_num) (by norm_num) (by omega) (by omega)]
      have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
      by_cases hpos : 0 < 2 * u.dot v'
      · have hbr2 : (s7.getReg .x0).slt (s7.getReg c.doutReg) = true := hslt_pos.mpr hpos
        simp only [hbr2, ↓reduceIte] at pc8
        have hinv' : LoopInv (!roleA) v' u outBase s8 := by
          refine ⟨by rw [pc8]; cases roleA <;> rfl, by rw [reg8]; exact hs7_a1, ?_, ?_, ?_, ?_, ?_⟩
          · rw [reg8, show (stateCfg (!roleA)).uReg = c.vReg by cases roleA <;> rfl]; exact hs7_v
          · rw [reg8, show (stateCfg (!roleA)).vReg = c.uReg by cases roleA <;> rfl]; exact hs7_u
          · rw [reg8, show (stateCfg (!roleA)).nuReg = c.nvReg by cases roleA <;> rfl]; exact hs7_nv
          · rw [reg8, show (stateCfg (!roleA)).nvReg = c.nuReg by cases roleA <;> rfl]; exact hs7_nu
          · rw [reg8, show (stateCfg (!roleA)).dinReg = c.doutReg by cases roleA <;> rfl, hcomm]; exact hs7_dout
        exact finish_loop 1 1 8 v' s8 (Or.inl rfl) r08 hinv' (Or.inl ⟨rfl, rfl⟩) hv'_lt hd2'_abs
          (by rw [hcomm]; omega) (by rw [one_mul, abs_of_pos hpos]) (Or.inl ⟨rfl, rfl, rfl⟩)
      · have hle0 : 2 * u.dot v' ≤ 0 := by omega
        have hnot2 : ¬ (s7.getReg .x0).slt (s7.getReg c.doutReg) = true := by rw [hslt_pos]; omega
        simp only [hnot2, ↓reduceIte] at pc8
        obtain ⟨s9, r9, pc9, reg9⟩ := run_jal0 regs (r0_mem roleA (r0 + 8) (.JAL .x0 (off21 (r0 + 8) c.idxExitV)) (by simp [r0Part, r0, c])) pc8 (by omega) hexv_lt
        have hred_v' : |2 * v'.dot u| ≤ v'.norm := by
          rw [hcomm]; exact r0_q1_sign_exit u v hle_uv hgt_nu hle0
        exact ⟨!roleA, v', u, 9, s9, (r08.thenDo r9).weaken (by omega) (by omega), by omega,
          ⟨by rw [pc9]; cases roleA <;> rfl, by rw [reg9, reg8]; exact hs7_a1, by rw [reg9, reg8]; cases roleA <;> exact hs7_v⟩,
          by omega, inLattice_subMul 1 hu_lat hv_lat, by rw [det_swap_subMul, hdet_uv], le_of_lt hv'_lt, hred_v'⟩

/-! ### Exit SWAR unpack (`exit_A = 244`, `exit_B = 252`) -/

private def exitPackPart (isA : Bool) : List (Nat × Instr) :=
  let e := if isA then 244 else 252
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
  instr_of_mem (check_exitPack isA) idx ins hm

private theorem step_exit_pack {regs : MemoryRegions} {isA : Bool} {w : Vec2} {outBase : Nat} {s : State}
    (hex : ExitInv isA w outBase s)
    (hw_lt : w.norm < 2^35)
    (halign : outBase % 8 = 0)
    (hhi : outBase + 16 ≤ MEMORY_BYTES)
    (hp0 : regs.permits image (word outBase).toNat 8 true = true)
    (hp1 : regs.permits image (word (outBase + 8)).toNat 8 true = true) :
    ∃ s_fin, GuardedRunsLE regs image s s_fin 7 7 ∧
      fetch image s_fin = some (.base .ECALL) ∧
      s_fin.getReg .x5 = 1#64 ∧
      s_fin.getReg .x10 = 0#64 ∧
      s_fin.getMem (word outBase) = BitVec.ofInt 64 w.x ∧
      s_fin.getMem (word (outBase + 8)) = BitVec.ofInt 64 w.y := by
  set e := if isA then 244 else 252
  set wReg := if isA then Reg.x8 else Reg.x9
  have he_lt : e < 260 := by cases isA <;> decide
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

/-! ### Entry (`0..22`, `133`) and `exit_k1` (`260..261` -> `255..259`) -/

private def entryPart : List (Nat × Instr) :=
  [ (0,   .LD   .x8  .x10 8),
    (1,   .BEQ  .x12 .x13 (off13 1 260)),
    (2,   .LD   .x9  .x10 16),
    (3,   .LD   .x18 .x10 24),
    (4,   .LD   .x19 .x10 32),
    (5,   .MUL  .x6  .x8  .x8),
    (6,   .MUL  .x7  .x18 .x18),
    (7,   .ADD  .x20 .x6  .x7),
    (8,   .MUL  .x6  .x9  .x9),
    (9,   .MUL  .x7  .x19 .x19),
    (10,  .ADD  .x21 .x6  .x7),
    (11,  .MUL  .x6  .x8  .x9),
    (12,  .MUL  .x7  .x18 .x19),
    (13,  .ADD  .x6  .x6  .x7),
    (14,  .SLLI .x18 .x18 32),
    (15,  .ADD  .x8  .x8  .x18),
    (16,  .SLLI .x19 .x19 32),
    (17,  .ADD  .x9  .x9  .x19),
    (18,  .BGE  .x6  .x0  (off13 18 21)),
    (19,  .SUB  .x6  .x0  .x6),
    (20,  .SUB  .x9  .x0  .x9),
    (21,  .BLTU .x21 .x20 (off13 21 133)),
    (22,  .SLLI .x6  .x6  1),
    (133, .SLLI .x7  .x6  1) ]

private def exitK1Part : List (Nat × Instr) :=
  [ (260, .ADDI .x28 .x8 0),
    (261, .JAL  .x0  (off21 261 255)) ]

private theorem check_entry : checkList entryPart = true := by decide
private theorem check_exitK1 : checkList exitK1Part = true := by decide

private lemma entry_mem (idx : Nat) (ins : Instr) (hm : (idx, ins) ∈ entryPart) :
    instrMatches idx ins = true :=
  instr_of_mem check_entry idx ins hm

private lemma exitK1_mem (idx : Nat) (ins : Instr) (hm : (idx, ins) ∈ exitK1Part) :
    instrMatches idx ins = true :=
  instr_of_mem check_exitK1 idx ins hm

/-- `k = 1`, `p ∈ {1, 2}` certificate run (`9 ≤ 230` cycles, `S = 10944` bits). -/
theorem run_k1 {p : Nat} (hp : 1 ≤ p ∧ p ≤ 2) (basis : Basis 1)
    (input : RiscvDimensionInput p basis) :
    let W := 230
    let S := 10944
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
  have himg_sz : image.byteSize = 1048 := image_byteSize
  set s0 := riscvDimensionInitial p image basis S 87967528 81863009
  set regs := dimensionRegions p 1 image S 87967528 81863009
  have hregs : regs = { input := (0x200000, 16), output := (0x200010, 8), scratch := (0x200018, 32) } := by
    change dimensionRegions p 1 image S 87967528 81863009 = _
    rcases hp with ⟨h1, h2⟩
    interval_cases p <;>
      simp [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, fixedSpaceBits,
        himg_sz, DIMENSION_INPUT_BASE, WORD_BITS, S, iw, ow]
  let s1 := execInstrBr s0 (.LD .x8 .x10 8)
  let s2 := execInstrBr s1 (.BEQ .x12 .x13 (off13 1 260))
  let s3 := execInstrBr s2 (.ADDI .x28 .x8 0)
  let s4 := execInstrBr s3 (.JAL .x0 (off21 261 255))
  let s5 := execInstrBr s4 (.SD .x11 .x28 0)
  let s6 := execInstrBr s5 (.SD .x11 .x18 8)
  let s7 := execInstrBr s6 (.ADDI .x5 .x0 1)
  let s8 := execInstrBr s7 (.ADDI .x10 .x0 0)
  have hld0 : regs.permits image (word (DIMENSION_INPUT_BASE + 8)).toNat 8 false = true := by
    rw [hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide))
  have hst0 : regs.permits image (word 0x200010).toNat 8 true = true := by
    rw [hregs]; exact permits_of_in _ _ true (by norm_num) (Or.inr (Or.inl (by decide)))
  have hst1 : regs.permits image (word (0x200010 + 8)).toNat 8 true = true := by
    rw [hregs]; exact permits_of_in _ _ true (by norm_num) (Or.inr (Or.inr (by decide)))
  have ha0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE := rfl
  have hs1_12 : s1.getReg .x12 = 1#64 := rfl
  have hs1_13 : s1.getReg .x13 = 1#64 := by change BitVec.ofNat 64 (inputLimbs p) = 1#64; rw [iw]
  have ⟨hbeq_pc, hbeq_reg, _⟩ := execInstrBr_beq s1 .x12 .x13 (off13 1 260)
  have pc1 : s1.pc = pcOf 1 := rfl
  have pc2 : s2.pc = pcOf 260 := by
    change (execInstrBr s1 (.BEQ .x12 .x13 (off13 1 260))).pc = pcOf 260
    rw [hbeq_pc, hs1_12, hs1_13, pc1]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact pcOf_add_off13 1 260 (by omega) (by omega)
  have pc3 : s3.pc = pcOf 261 := by change s2.pc + 4#64 = _; rw [pc2]; rfl
  have pc4 : s4.pc = pcOf 255 := by
    change s3.pc + signExtend21 (off21 261 255) = pcOf 255
    rw [pc3]; exact pcOf_add_off21 261 255 (by omega) (by omega)
  have pc5 : s5.pc = pcOf 256 := by change s4.pc + 4#64 = _; rw [pc4]; rfl
  have pc6 : s6.pc = pcOf 257 := by change s5.pc + 4#64 = _; rw [pc5]; rfl
  have pc7 : s7.pc = pcOf 258 := by change s6.pc + 4#64 = _; rw [pc6]; rfl
  have pc8 : s8.pc = pcOf 259 := by change s7.pc + 4#64 = _; rw [pc7]; rfl
  have ha1_2 : s2.getReg .x11 = word 0x200010 := by
    rw [hbeq_reg]; change BitVec.ofNat 64 (riscvDimensionOutputBase p 1) = _; rw [hout]
  have ha1_4 : s4.getReg .x11 = word 0x200010 := by
    simpa [s4, s3, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC] using ha1_2
  have ha1_5 : s5.getReg .x11 = word 0x200010 := by
    simpa [s5, execInstrBr, MachineState.getReg, MachineState.setMem, MachineState.setPC] using ha1_4
  have haddr0 : s4.getReg .x11 + 0#64 = word 0x200010 := by rw [ha1_4]; simp
  have haddr1 : s5.getReg .x11 + 8#64 = word (0x200010 + 8) := by rw [ha1_5]; rfl
  have hav0 : accessValid (word 0x200010) 8 = true := accessValid_of_nat (by norm_num [MEMORY_BYTES]) (by decide)
  have hav1 : accessValid (word (0x200010 + 8)) 8 = true := accessValid_of_nat (by norm_num [MEMORY_BYTES]) (by decide)
  have r08 : GuardedRunsLE regs image s0 s8 8 8 :=
    (GuardedRunsLE.ordinary (fetch_of_instrMatches (entry_mem 0 (.LD .x8 .x10 8) (by simp [entryPart])) rfl (by omega))
      (by change regs.permits image (s0.getReg .x10 + 8#64).toNat 8 false = true; rw [ha0]; exact hld0)
      (by change (if accessValid (s0.getReg .x10 + 8#64) 8 then some s1 else none) = _
          rw [ha0, show word DIMENSION_INPUT_BASE + 8#64 = word (DIMENSION_INPUT_BASE + 8) from rfl,
            accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE])]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_instrMatches (entry_mem 1 (.BEQ .x12 .x13 (off13 1 260)) (by simp [entryPart])) pc1 (by omega)) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_instrMatches (exitK1_mem 260 (.ADDI .x28 .x8 0) (by simp [exitK1Part])) pc2 (by omega)) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_instrMatches (exitK1_mem 261 (.JAL .x0 (off21 261 255)) (by simp [exitK1Part])) pc3 (by omega)) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_instrMatches (exitPack_mem false 255 (.SD .x11 .x28 0) (by simp [exitPackPart])) pc4 (by omega))
      (by change regs.permits image (s4.getReg .x11 + 0#64).toNat 8 true = true; rw [haddr0]; exact hst0)
      (by change (if accessValid (s4.getReg .x11 + 0#64) 8 then some s5 else none) = _; rw [haddr0, hav0]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_instrMatches (exitPack_mem false 256 (.SD .x11 .x18 8) (by simp [exitPackPart])) pc5 (by omega))
      (by change regs.permits image (s5.getReg .x11 + 8#64).toNat 8 true = true; rw [haddr1]; exact hst1)
      (by change (if accessValid (s5.getReg .x11 + 8#64) 8 then some s6 else none) = _; rw [haddr1, hav1]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_instrMatches (exitPack_mem false 257 (.ADDI .x5 .x0 1) (by simp [exitPackPart])) pc6 (by omega)) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_instrMatches (exitPack_mem false 258 (.ADDI .x10 .x0 0) (by simp [exitPackPart])) pc7 (by omega)) rfl rfl)
  obtain ⟨hexit, hstate, hcyc⟩ := r08.halt_success (fuel := W)
    (fetch_of_instrMatches (exitPack_mem false 259 .ECALL (by simp [exitPackPart])) pc8 (by omega)) rfl rfl (by omega)
  refine ⟨hexit, ?_, by omega⟩
  have hx28_4 : s4.getReg .x28 = BitVec.ofInt 64 (basis 0 0) := by
    have hs3_28 : s3.getReg .x28 = s2.getReg .x8 + signExtend12 0#12 := by
      simp [s3, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
    have hs4_28 : s4.getReg .x28 = s3.getReg .x28 := by
      simp [s4, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
    rw [hs4_28, hs3_28, hbeq_reg, show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero]
    exact initial_entry_k1 hp image basis S 87967528 81863009
  have hne : word (0x200010 + 8) ≠ word 0x200010 := by decide
  have fm0 : s8.getMem (word 0x200010) = BitVec.ofInt 64 (basis 0 0) := by
    change (s5.setMem (s5.getReg .x11 + 8#64) (s5.getReg .x18)).getMem (word 0x200010) = _
    rw [haddr1]
    simp only [MachineState.getMem, MachineState.setMem, beq_iff_eq, hne.symm, ↓reduceIte]
    change (s4.setMem (s4.getReg .x11 + 0#64) (s4.getReg .x28)).getMem (word 0x200010) = _
    rw [haddr0]
    simp only [MachineState.getMem, MachineState.setMem, beq_self_eq_true, ↓reduceIte, hx28_4]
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
  have h1 : (1 : ℝ) ≤ (87967528 : ℝ) / 81863009 := by norm_num
  nlinarith

/-! ### Entry arithmetic (`5..22`, `133`) -> `R0_A` or `R0_B` in ≤ 24 cycles (+5 loads = 29 cyc)! -/

private theorem step_entry_arith {regs : MemoryRegions} {basis : Basis 2}
    {u0 v0 : Vec2} {outBase : Nat} {s5 : State}
    (hdet : basis.det ≠ 0)
    (pc5 : s5.pc = pcOf 5)
    (ha1 : s5.getReg .x11 = BitVec.ofNat 64 outBase)
    (hx8 : s5.getReg .x8 = BitVec.ofInt 64 u0.x)
    (hx9 : s5.getReg .x9 = BitVec.ofInt 64 v0.x)
    (hx18 : s5.getReg .x18 = BitVec.ofInt 64 u0.y)
    (hx19 : s5.getReg .x19 = BitVec.ofInt 64 v0.y)
    (hu_lat : InLattice basis (vecToFin2 u0)) (hv_lat : InLattice basis (vecToFin2 v0))
    (hdet_uv : |u0.det v0| = |basis.det|)
    (hnu0_lim : u0.norm ≤ 2 * 131071^2) (hnv0_lim : v0.norm ≤ 2 * 131071^2) :
    ∃ (roleA : Bool) (u v : Vec2) (ce : Nat) (se : State),
      GuardedRunsLE regs image s5 se ce ce ∧ ce ≤ 24 ∧
      se.pc = pcOf (r0Start roleA) ∧
      se.getReg .x11 = BitVec.ofNat 64 outBase ∧
      se.getReg (stateCfg roleA).uReg = BitVec.ofInt 64 (pack u) ∧
      se.getReg (stateCfg roleA).vReg = BitVec.ofInt 64 (pack v) ∧
      se.getReg (stateCfg roleA).nuReg = BitVec.ofInt 64 u.norm ∧
      se.getReg (stateCfg roleA).nvReg = BitVec.ofInt 64 v.norm ∧
      se.getReg (stateCfg roleA).dinReg = BitVec.ofInt 64 (2 * u.dot v) ∧
      InLattice basis (vecToFin2 u) ∧ InLattice basis (vecToFin2 v) ∧
      |u.det v| = |basis.det| ∧
      1 ≤ u.norm ∧ u.norm ≤ v.norm ∧ v.norm ≤ 2 * 131071^2 ∧
      0 ≤ 2 * u.dot v := by
  have hdet0 : u0.det v0 ≠ 0 := by intro h0; rw [h0, abs_zero] at hdet_uv; exact hdet (abs_eq_zero.mp hdet_uv.symm)
  have hnu0_pos : 1 ≤ u0.norm := norm_pos_of_det_ne_zero hdet0
  have hnv0_pos : 1 ≤ v0.norm := norm_pos_of_det_ne_zero (v := u0) (by intro h0; apply hdet0; unfold Vec2.det at h0 ⊢; linarith)
  have hdot_abs : |u0.dot v0| ≤ 2 * 131071^2 := by
    have hcs := vec_cauchy_schwarz u0 v0
    have hsq : (|u0.dot v0|)^2 ≤ (2 * 131071^2)^2 := by rw [sq_abs]; nlinarith
    nlinarith [abs_nonneg (u0.dot v0)]
  have h63 : (2 * 131071^2 : Int) < 2^63 := by norm_num
  have h64 : (2 * 131071^2 : Int) < 2^64 := by norm_num
  obtain ⟨s6, r6, pc6, hx6_6, reg6⟩ := run_mul regs (entry_mem 5 (.MUL .x6 .x8 .x8) (by simp [entryPart])) pc5 (by omega) (by decide)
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
  obtain ⟨s19, r19, pc19, reg19⟩ := run_bge regs (entry_mem 18 (.BGE .x6 .x0 (off13 18 21)) (by simp [entryPart])) pc18 (by omega) (by omega)
  have r5_19 : GuardedRunsLE regs image s5 s19 20 20 :=
    (((((((((((((r6.thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15).thenDo r16).thenDo r17).thenDo r18).thenDo r19).weaken (by omega) (by omega)
  have hv20_8 : s8.getReg .x20 = BitVec.ofInt 64 u0.norm := by
    rw [hx20_8, reg7 _ (by decide), hx6_6, hx8, hx7_7, reg6 _ (by decide), hx18, ofInt_mul, ofInt_mul, ofInt_add]
    unfold Vec2.norm; congr 1; ring
  have hv21_11 : s11.getReg .x21 = BitVec.ofInt 64 v0.norm := by
    rw [hx21_11, reg10 _ (by decide), hx6_9, reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx9,
        hx7_10, reg9 _ (by decide), reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx19, ofInt_mul, ofInt_mul, ofInt_add]
    unfold Vec2.norm; congr 1; ring
  have hv6_14 : s14.getReg .x6 = BitVec.ofInt 64 (u0.dot v0) := by
    rw [hx6_14, reg13 _ (by decide), hx6_12, reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx8,
        reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx9,
        hx7_13, reg12 _ (by decide), reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx18,
        reg12 _ (by decide), reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx19,
        ofInt_mul, ofInt_mul, ofInt_add]
    unfold Vec2.dot; congr 1
  have hs18_x8 : s18.getReg .x8 = BitVec.ofInt 64 (pack u0) := by
    rw [reg18 _ (by decide), reg17 _ (by decide), hx8_16,
        reg15 _ (by decide), reg14 _ (by decide), reg13 _ (by decide), reg12 _ (by decide), reg11 _ (by decide),
        reg10 _ (by decide), reg9 _ (by decide), reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx8,
        hx18_15, reg14 _ (by decide), reg13 _ (by decide), reg12 _ (by decide), reg11 _ (by decide),
        reg10 _ (by decide), reg9 _ (by decide), reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx18,
        ofInt_slli, ofInt_add]; unfold pack; congr 1
  have hs18_x9 : s18.getReg .x9 = BitVec.ofInt 64 (pack v0) := by
    rw [hx9_18, reg17 _ (by decide), reg16 _ (by decide), reg15 _ (by decide), reg14 _ (by decide), reg13 _ (by decide), reg12 _ (by decide),
        reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx9,
        hx19_17, reg16 _ (by decide), reg15 _ (by decide), reg14 _ (by decide), reg13 _ (by decide), reg12 _ (by decide),
        reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx19,
        ofInt_slli, ofInt_add]; unfold pack; congr 1
  have hs18_x6 : s18.getReg .x6 = BitVec.ofInt 64 (u0.dot v0) := by
    rw [reg18 _ (by decide), reg17 _ (by decide), reg16 _ (by decide), reg15 _ (by decide), hv6_14]
  have hs18_x20 : s18.getReg .x20 = BitVec.ofInt 64 u0.norm := by
    rw [reg18 _ (by decide), reg17 _ (by decide), reg16 _ (by decide), reg15 _ (by decide), reg14 _ (by decide),
        reg13 _ (by decide), reg12 _ (by decide), reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), hv20_8]
  have hs18_x21 : s18.getReg .x21 = BitVec.ofInt 64 v0.norm := by
    rw [reg18 _ (by decide), reg17 _ (by decide), reg16 _ (by decide), reg15 _ (by decide), reg14 _ (by decide),
        reg13 _ (by decide), reg12 _ (by decide), hv21_11]
  have hs18_a1 : s18.getReg .x11 = BitVec.ofNat 64 outBase := by
    rw [reg18 _ (by decide), reg17 _ (by decide), reg16 _ (by decide), reg15 _ (by decide), reg14 _ (by decide),
        reg13 _ (by decide), reg12 _ (by decide), reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide),
        reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), ha1]
  -- Helper: finish from word 21 (`BLTU .x21 .x20 133; SLLI .x6 .x6 1` / `133: SLLI .x7 .x6 1`) in +2 cycles!
  have finish_21 (v1 : Vec2) (sp : State) (cp : Nat) (rp : GuardedRunsLE regs image s5 sp cp cp) (hcp : cp ≤ 22)
      (pcp : sp.pc = pcOf 21) (ha1p : sp.getReg .x11 = BitVec.ofNat 64 outBase)
      (hx8p : sp.getReg .x8 = BitVec.ofInt 64 (pack u0)) (hx9p : sp.getReg .x9 = BitVec.ofInt 64 (pack v1))
      (hx20p : sp.getReg .x20 = BitVec.ofInt 64 u0.norm) (hx21p : sp.getReg .x21 = BitVec.ofInt 64 v1.norm)
      (hx6p : sp.getReg .x6 = BitVec.ofInt 64 (u0.dot v1))
      (hv1_lat : InLattice basis (vecToFin2 v1)) (hdet1 : |u0.det v1| = |basis.det|)
      (hv1_pos : 1 ≤ v1.norm) (hv1_lim : v1.norm ≤ 2 * 131071^2) (hdot1_nn : 0 ≤ u0.dot v1) :
      ∃ (roleA : Bool) (u v : Vec2) (ce : Nat) (se : State),
        GuardedRunsLE regs image s5 se ce ce ∧ ce ≤ 24 ∧
        se.pc = pcOf (r0Start roleA) ∧
        se.getReg .x11 = BitVec.ofNat 64 outBase ∧
        se.getReg (stateCfg roleA).uReg = BitVec.ofInt 64 (pack u) ∧
        se.getReg (stateCfg roleA).vReg = BitVec.ofInt 64 (pack v) ∧
        se.getReg (stateCfg roleA).nuReg = BitVec.ofInt 64 u.norm ∧
        se.getReg (stateCfg roleA).nvReg = BitVec.ofInt 64 v.norm ∧
        se.getReg (stateCfg roleA).dinReg = BitVec.ofInt 64 (2 * u.dot v) ∧
        InLattice basis (vecToFin2 u) ∧ InLattice basis (vecToFin2 v) ∧
        |u.det v| = |basis.det| ∧
        1 ≤ u.norm ∧ u.norm ≤ v.norm ∧ v.norm ≤ 2 * 131071^2 ∧
        0 ≤ 2 * u.dot v := by
    obtain ⟨sa, ra, pca, rega⟩ := run_bltu regs (entry_mem 21 (.BLTU .x21 .x20 (off13 21 133)) (by simp [entryPart])) pcp (by omega) (by omega)
    have hult : (sp.getReg .x21).ult (sp.getReg .x20) = true ↔ v1.norm < u0.norm := by
      rw [hx21p, hx20p]; exact ofInt_ult_iff (by omega) (by omega) (by omega) (by omega)
    by_cases hswap : v1.norm < u0.norm
    · have hbr : (sp.getReg .x21).ult (sp.getReg .x20) = true := hult.mpr hswap
      simp only [hbr, ↓reduceIte] at pca
      obtain ⟨sb, rb, pcb, hx7_b, regb⟩ := run_slli regs (entry_mem 133 (.SLLI .x7 .x6 1) (by simp [entryPart])) pca (by omega) (by decide)
      refine ⟨false, v1, u0, cp + 2, sb, ((rp.thenDo ra).thenDo rb).weaken (by omega) (by omega), by omega,
        pcb, by rw [regb _ (by decide), rega, ha1p], by rw [regb _ (by decide), rega]; exact hx9p,
        by rw [regb _ (by decide), rega]; exact hx8p, by rw [regb _ (by decide), rega]; exact hx21p,
        by rw [regb _ (by decide), rega]; exact hx20p, ?_,
        hv1_lat, hu_lat, by rw [show v1.det u0 = -(u0.det v1) by unfold Vec2.det; ring, abs_neg]; exact hdet1,
        hv1_pos, le_of_lt hswap, hnu0_lim, by rw [Vec2.dot_comm]; omega⟩
      change sb.getReg .x7 = BitVec.ofInt 64 (2 * v1.dot u0)
      rw [hx7_b, rega, hx6p, ofInt_slli, Vec2.dot_comm]; congr 1; norm_num; ring
    · have hnot : ¬ (sp.getReg .x21).ult (sp.getReg .x20) = true := by rw [hult]; omega
      simp only [hnot, ↓reduceIte] at pca
      obtain ⟨sb, rb, pcb, hx6_b, regb⟩ := run_slli regs (entry_mem 22 (.SLLI .x6 .x6 1) (by simp [entryPart])) pca (by omega) (by decide)
      refine ⟨true, u0, v1, cp + 2, sb, ((rp.thenDo ra).thenDo rb).weaken (by omega) (by omega), by omega,
        pcb, by rw [regb _ (by decide), rega, ha1p], by rw [regb _ (by decide), rega]; exact hx8p,
        by rw [regb _ (by decide), rega]; exact hx9p, by rw [regb _ (by decide), rega]; exact hx20p,
        by rw [regb _ (by decide), rega]; exact hx21p, ?_,
        hu_lat, hv1_lat, hdet1, hnu0_pos, by omega, hv1_lim, by omega⟩
      change sb.getReg .x6 = BitVec.ofInt 64 (2 * u0.dot v1)
      rw [hx6_b, rega, hx6p, ofInt_slli]; congr 1; norm_num; ring
  have hslt_dot : (s18.getReg .x6).slt (s18.getReg .x0) = true ↔ u0.dot v0 < 0 := by
    rw [hs18_x6, show s18.getReg .x0 = BitVec.ofInt 64 0 from rfl,
      ofInt_slt_iff (by rw [abs_le] at hdot_abs; omega) (by rw [abs_le] at hdot_abs; omega) (by norm_num) (by norm_num)]
  by_cases hdot_nn : 0 ≤ u0.dot v0
  · have hnot : ¬ (s18.getReg .x6).slt (s18.getReg .x0) = true := by rw [hslt_dot]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc19
    exact finish_21 v0 s19 20 r5_19 (by omega) pc19 (by rw [reg19]; exact hs18_a1)
      (by rw [reg19]; exact hs18_x8) (by rw [reg19]; exact hs18_x9)
      (by rw [reg19]; exact hs18_x20) (by rw [reg19]; exact hs18_x21)
      (by rw [reg19]; exact hs18_x6) hv_lat hdet_uv hnv0_pos hnv0_lim hdot_nn
  · have hdot_neg : u0.dot v0 < 0 := by omega
    have hbr : (s18.getReg .x6).slt (s18.getReg .x0) = true := hslt_dot.mpr hdot_neg
    simp only [hbr, not_true_eq_false, ↓reduceIte] at pc19
    obtain ⟨s20, r20, pc20, hx6_20, reg20⟩ := run_sub regs (entry_mem 19 (.SUB .x6 .x0 .x6) (by simp [entryPart])) pc19 (by omega) (by decide)
    obtain ⟨s21, r21, pc21, hx9_21, reg21⟩ := run_sub regs (entry_mem 20 (.SUB .x9 .x0 .x9) (by simp [entryPart])) pc20 (by omega) (by decide)
    have r5_21 : GuardedRunsLE regs image s5 s21 22 22 := ((r5_19.thenDo r20).thenDo r21).weaken (by omega) (by omega)
    exact finish_21 (vecNeg v0) s21 22 r5_21 (by omega) pc21
      (by rw [reg21 _ (by decide), reg20 _ (by decide), reg19]; exact hs18_a1)
      (by rw [reg21 _ (by decide), reg20 _ (by decide), reg19]; exact hs18_x8)
      (by rw [hx9_21, show s20.getReg .x0 = 0#64 from rfl, reg20 _ (by decide), reg19, hs18_x9, ofInt_neg, pack_neg])
      (by rw [reg21 _ (by decide), reg20 _ (by decide), reg19]; exact hs18_x20)
      (by rw [reg21 _ (by decide), reg20 _ (by decide), reg19, vecNeg_norm]; exact hs18_x21)
      (by rw [reg21 _ (by decide), hx6_20, show s19.getReg .x0 = 0#64 from rfl, reg19, hs18_x6, ofInt_neg, vecNeg_dot_right])
      (inLattice_vecNeg hv_lat) (by rw [vecNeg_det_right, abs_neg]; exact hdet_uv)
      (by rw [vecNeg_norm]; exact hnv0_pos) (by rw [vecNeg_norm]; exact hnv0_lim)
      (by rw [vecNeg_dot_right]; omega)

/-- `k = 2`, `p = 2` certificate run (`W = 230` cycles, `S = 10944` bits)! -/
theorem run_k2 (basis : Basis 2) (input : RiscvDimensionInput 2 basis) :
    let W := 230
    let S := 10944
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
  have himg_sz : image.byteSize = 1048 := image_byteSize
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
  obtain ⟨s2, r2, pc2, reg2, mem2⟩ := run_beq regs (entry_mem 1 (.BEQ .x12 .x13 (off13 1 260)) (by simp [entryPart])) pc1 (by omega) (by omega)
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
  have htot := (((r05.thenDo rentry).thenDo rrun).thenDo rexit).weaken
    (by omega : 5 + ce + crun + 7 ≤ 229) (by omega : 5 + ce + crun + 7 ≤ 229)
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

end HermiteSVP.Mid2S
