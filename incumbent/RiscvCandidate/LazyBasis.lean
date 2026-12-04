import RiscvCandidate.LazyCodeA

/-!
The lazy basis flush `BF` (image words 4564..4640): at the end of a sweep, the active basis row
`b_k` (eight shadow words) receives all pending terms of the list in slot 270,
`b_k[c] += (-q_r) · b_{j_r}[c]`, accumulated in eight registers. Entered from word 242.
-/
namespace HermiteSVP.RiscvCandidate.Lazy

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDiv Axpy
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def accReg : Nat → Reg
  | 0 => .x3 | 1 => .x4 | 2 => .x5 | 3 => .x6 | 4 => .x7 | 5 => .x8 | 6 => .x9 | _ => .x11

theorem accReg_inj (a b : Nat) (ha : a < 8) (hb : b < 8) (h : a ≠ b) : accReg a ≠ accReg b := by
  interval_cases a <;> interval_cases b <;> first | decide | omega

theorem accReg_ne (a : Nat) (ha : a < 8) :
    accReg a ≠ .x0 ∧ accReg a ≠ .x1 ∧ accReg a ≠ .x10 ∧ accReg a ≠ .x12 ∧ accReg a ≠ .x13 ∧
    accReg a ≠ .x14 ∧ accReg a ≠ .x15 ∧ accReg a ≠ .x16 ∧ accReg a ≠ .x17 ∧ accReg a ≠ .x22 ∧
    ¬ MainRegister (accReg a) := by
  interval_cases a <;> simp [accReg, MainRegister]

/-! ### Single instructions -/

theorem add_fields (st : State) (rd a b : Reg) (h0 : rd ≠ .x0) :
    (execInstrBr st (.ADD rd a b)).pc = st.pc + 4 ∧
    (execInstrBr st (.ADD rd a b)).getReg rd = st.getReg a + st.getReg b ∧
    (∀ reg, reg ≠ rd → (execInstrBr st (.ADD rd a b)).getReg reg = st.getReg reg) ∧
    (∀ x, (execInstrBr st (.ADD rd a b)).getMem x = st.getMem x) := by
  simp only [execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg]
  refine ⟨?_, ?_, ?_, fun _ => ?_⟩
  all_goals try trivial
  · simp [h0]
  · intro reg h; simp [h]; intro e; subst e; rfl

theorem sub_fields (st : State) (rd a b : Reg) (h0 : rd ≠ .x0) :
    (execInstrBr st (.SUB rd a b)).pc = st.pc + 4 ∧
    (execInstrBr st (.SUB rd a b)).getReg rd = st.getReg a - st.getReg b ∧
    (∀ reg, reg ≠ rd → (execInstrBr st (.SUB rd a b)).getReg reg = st.getReg reg) ∧
    (∀ x, (execInstrBr st (.SUB rd a b)).getMem x = st.getMem x) := by
  simp only [execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg]
  refine ⟨?_, ?_, ?_, fun _ => ?_⟩
  all_goals try trivial
  · simp [h0]
  · intro reg h; simp [h]; intro e; subst e; rfl

theorem mul_fields (st : State) (rd a b : Reg) (h0 : rd ≠ .x0) :
    (execInstrBr st (.MUL rd a b)).pc = st.pc + 4 ∧
    (execInstrBr st (.MUL rd a b)).getReg rd = st.getReg a * st.getReg b ∧
    (∀ reg, reg ≠ rd → (execInstrBr st (.MUL rd a b)).getReg reg = st.getReg reg) ∧
    (∀ x, (execInstrBr st (.MUL rd a b)).getMem x = st.getMem x) := by
  simp only [execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg]
  refine ⟨?_, ?_, ?_, fun _ => ?_⟩
  all_goals try trivial
  · simp [h0]
  · intro reg h; simp [h]; intro e; subst e; rfl

theorem run_mul1 (st : State) (idx : Nat) (rd a b : Reg) (hidx : idx < 2 ^ 40)
    (pc : st.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (dec : (fastCode idx).bind decodeInstruction = some (.base (.MUL rd a b))) :
    Runs Program.image st (execInstrBr st (.MUL rd a b)) 1 4 :=
  Runs.ordinary (fetch_fast Program.image st idx _ hidx pc dec) rfl

theorem cell_next (i : Nat) (hi : i < 287) : workSlot i + 4096#64 = workSlot (i + 1) := by
  rw [workSlot_val, workSlot_val]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem cell_addr (r : Reg) (st : State) (i : Nat) (h : st.getReg r = workSlot i) :
    st.getReg r + signExtend12 0 = wordAddress (workSlot i) 0 := by
  rw [h, ext0, BitVec.add_zero, wordAddress_zero]

theorem pcs (i j : Nat) (st : State) (h : st.pc = BitVec.ofNat 64 (4096 + 4 * i)) (e : i + 1 = j) :
    st.pc + 4 = BitVec.ofNat 64 (4096 + 4 * j) := by rw [h, pc_step, e]

/-! ### Decoding of the repeated blocks -/

theorem dec_lAdd (c : Nat) (h1 : 2 ≤ c) (h2 : c < 8) :
    (fastCode (4573 + 2 * c)).bind decodeInstruction = some (.base (.ADD .x14 .x14 .x22)) := by
  interval_cases c <;> rfl
theorem dec_lLd (c : Nat) (h1 : 1 ≤ c) (h2 : c < 8) :
    (fastCode (4574 + 2 * c)).bind decodeInstruction = some (.base (.LD (accReg c) .x14 0)) := by
  interval_cases c <;> rfl
theorem dec_tAdd (c : Nat) (h1 : 1 ≤ c) (h2 : c < 8) :
    (fastCode (4592 + 4 * c)).bind decodeInstruction = some (.base (.ADD .x13 .x13 .x22)) := by
  interval_cases c <;> rfl
theorem dec_tLd (c : Nat) (h2 : c < 8) :
    (fastCode (4593 + 4 * c)).bind decodeInstruction = some (.base (.LD .x15 .x13 0)) := by
  interval_cases c <;> rfl
theorem dec_tMul (c : Nat) (h2 : c < 8) :
    (fastCode (4594 + 4 * c)).bind decodeInstruction = some (.base (.MUL .x15 .x15 .x12)) := by
  interval_cases c <;> rfl
theorem dec_tAcc (c : Nat) (h2 : c < 8) :
    (fastCode (4595 + 4 * c)).bind decodeInstruction =
      some (.base (.ADD (accReg c) (accReg c) .x15)) := by
  interval_cases c <;> rfl
theorem dec_sAdd (c : Nat) (h1 : 1 ≤ c) (h2 : c < 8) :
    (fastCode (4624 + 2 * c)).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x22)) := by
  interval_cases c <;> rfl
theorem dec_sSd (c : Nat) (h2 : c < 8) :
    (fastCode (4625 + 2 * c)).bind decodeInstruction = some (.base (.SD .x10 (accReg c) 0)) := by
  interval_cases c <;> rfl

/-! ### Loading the row into the accumulators (4574..4588) -/

/-- One load pair `ADD x14, x14, x22; LD acc_c, 0(x14)` for `c ≥ 2`. -/
theorem run_loads (k : Nat) (hk : k < 8) :
    ∀ cnt c (st : State), c + cnt = 8 → 0 < cnt → 2 ≤ c →
      st.pc = BitVec.ofNat 64 (4096 + 4 * (4573 + 2 * c)) →
      st.getReg .x14 = workSlot (8 * k + (c - 1)) → st.getReg .x22 = 4096#64 →
      ∃ fin, Runs Program.image st fin (2 * cnt) (2 * cnt) ∧
        fin.pc = BitVec.ofNat 64 (4096 + 4 * 4589) ∧
        (∀ c', c ≤ c' → c' < 8 → fin.getReg (accReg c') = st.getMem (workSlot (8 * k + c'))) ∧
        (∀ reg, reg ≠ .x14 → (∀ c', c ≤ c' → c' < 8 → reg ≠ accReg c') → fin.getReg reg = st.getReg reg) ∧
        (∀ x, fin.getMem x = st.getMem x) := by
  intro cnt
  induction cnt with
  | zero => intro c st h h0; omega
  | succ cnt ih =>
    intro c st total _ h2 pc r14 r22
    have hc : c < 8 := by omega
    obtain ⟨n0, n1, n10, n12, n13, n14, n15, n16, n17, n22, nm⟩ := accReg_ne c hc
    have run1 := run_alu1 st (4573 + 2 * c) (.ADD .x14 .x14 .x22) (by omega) pc (dec_lAdd c h2 hc) rfl rfl
    obtain ⟨p1, x1v, g1, m1⟩ := add_fields st .x14 .x14 .x22 (by decide)
    set s1 := execInstrBr st (.ADD .x14 .x14 .x22)
    have p1' : s1.pc = BitVec.ofNat 64 (4096 + 4 * (4574 + 2 * c)) := by
      rw [p1]; exact pcs _ _ st pc (by omega)
    have x14' : s1.getReg .x14 = workSlot (8 * k + c) := by
      rw [x1v, r14, r22, cell_next _ (by omega)]; congr 1 <;> omega
    have run2 := run_ld1 s1 (4574 + 2 * c) (accReg c) .x14 0 (8 * k + c) 0 (by omega) (by omega)
      (by decide) (by decide) p1' (dec_lLd c (by omega) hc) (cell_addr _ _ _ x14')
    obtain ⟨p2, x2v, g2, m2⟩ := ld_fields s1 (accReg c) .x14 0 n0
    set s2 := execInstrBr s1 (.LD (accReg c) .x14 0)
    have p2' : s2.pc = BitVec.ofNat 64 (4096 + 4 * (4575 + 2 * c)) := by
      rw [p2]; exact pcs _ _ s1 p1' (by omega)
    have acc2 : s2.getReg (accReg c) = st.getMem (workSlot (8 * k + c)) := by
      rw [x2v, x14', ext0, BitVec.add_zero, m1]
    have keep2 : ∀ reg, reg ≠ .x14 → reg ≠ accReg c → s2.getReg reg = st.getReg reg := by
      intro reg a b; rw [g2 reg b, g1 reg a]
    have mem2 : ∀ x, s2.getMem x = st.getMem x := by intro x; rw [m2, m1]
    by_cases last : cnt = 0
    · subst last
      have c7 : c = 7 := by omega
      subst c7
      refine ⟨s2, by simpa using run1.thenDo run2, p2', ?_, ?_, mem2⟩
      · intro c' a b
        have : c' = 7 := by omega
        subst this; exact acc2
      · intro reg a b; exact keep2 reg a (b 7 le_rfl (by decide))
    · obtain ⟨fin, run3, p3, acc3, keep3, mem3⟩ :=
        ih (c + 1) s2 (by omega) (by omega) (by omega) (by rw [p2']; congr 2 <;> omega)
          (by rw [g2 .x14 (Ne.symm n14), x14']; congr 1 <;> omega)
          (by rw [keep2 .x22 (by decide) (Ne.symm n22), r22])
      refine ⟨fin, by rw [show 2 * (cnt + 1) = 1 + 1 + 2 * cnt by ring]; exact (run1.thenDo run2).thenDo run3,
        p3, ?_, ?_, fun x => (mem3 x).trans (mem2 x)⟩
      · intro c' a b
        by_cases e : c' = c
        · subst e
          rw [keep3 _ n14 (fun c'' h1 h2 => accReg_inj _ _ (by omega) (by omega) (by omega)), acc2]
        · rw [acc3 c' (by omega) b, mem2]
      · intro reg a b
        rw [keep3 reg a (fun c' h1 h2 => b c' (by omega) h2), keep2 reg a (b c le_rfl hc)]

/-! ### One term over the eight cells (4592+4c .. 4595+4c for `c ≥ 1`) -/

theorem run_cells (j : Nat) (hj : j < 8) :
    ∀ cnt c (st : State), c + cnt = 8 → 0 < cnt → 1 ≤ c →
      st.pc = BitVec.ofNat 64 (4096 + 4 * (4592 + 4 * c)) →
      st.getReg .x13 = workSlot (8 * j + (c - 1)) → st.getReg .x22 = 4096#64 →
      ∃ fin, Runs Program.image st fin (4 * cnt) (7 * cnt) ∧
        fin.pc = BitVec.ofNat 64 (4096 + 4 * 4624) ∧
        (∀ c', c ≤ c' → c' < 8 → fin.getReg (accReg c') =
          st.getReg (accReg c') + st.getMem (workSlot (8 * j + c')) * st.getReg .x12) ∧
        (∀ reg, reg ≠ .x13 → reg ≠ .x15 → (∀ c', c ≤ c' → c' < 8 → reg ≠ accReg c') →
          fin.getReg reg = st.getReg reg) ∧
        (∀ x, fin.getMem x = st.getMem x) := by
  intro cnt
  induction cnt with
  | zero => intro c st h h0; omega
  | succ cnt ih =>
    intro c st total _ h1 pc r13 r22
    have hc : c < 8 := by omega
    obtain ⟨n0, n1, n10, n12, n13, n14, n15, n16, n17, n22, nm⟩ := accReg_ne c hc
    have run1 := run_alu1 st (4592 + 4 * c) (.ADD .x13 .x13 .x22) (by omega) pc (dec_tAdd c h1 hc) rfl rfl
    obtain ⟨p1, x1v, g1, m1⟩ := add_fields st .x13 .x13 .x22 (by decide)
    set s1 := execInstrBr st (.ADD .x13 .x13 .x22)
    have p1' : s1.pc = BitVec.ofNat 64 (4096 + 4 * (4593 + 4 * c)) := by rw [p1]; exact pcs _ _ st pc (by omega)
    have x13' : s1.getReg .x13 = workSlot (8 * j + c) := by
      rw [x1v, r13, r22, cell_next _ (by omega)]; congr 1 <;> omega
    have run2 := run_ld1 s1 (4593 + 4 * c) .x15 .x13 0 (8 * j + c) 0 (by omega) (by omega)
      (by decide) (by decide) p1' (dec_tLd c hc) (cell_addr _ _ _ x13')
    obtain ⟨p2, x2v, g2, m2⟩ := ld_fields s1 .x15 .x13 0 (by decide)
    set s2 := execInstrBr s1 (.LD .x15 .x13 0)
    have p2' : s2.pc = BitVec.ofNat 64 (4096 + 4 * (4594 + 4 * c)) := by rw [p2]; exact pcs _ _ s1 p1' (by omega)
    have run3 := run_mul1 s2 (4594 + 4 * c) .x15 .x15 .x12 (by omega) p2' (dec_tMul c hc)
    obtain ⟨p3, x3v, g3, m3⟩ := mul_fields s2 .x15 .x15 .x12 (by decide)
    set s3 := execInstrBr s2 (.MUL .x15 .x15 .x12)
    have p3' : s3.pc = BitVec.ofNat 64 (4096 + 4 * (4595 + 4 * c)) := by rw [p3]; exact pcs _ _ s2 p2' (by omega)
    have run4 := run_alu1 s3 (4595 + 4 * c) (.ADD (accReg c) (accReg c) .x15) (by omega) p3'
      (dec_tAcc c hc) rfl rfl
    obtain ⟨p4, x4v, g4, m4⟩ := add_fields s3 (accReg c) (accReg c) .x15 n0
    set s4 := execInstrBr s3 (.ADD (accReg c) (accReg c) .x15)
    have p4' : s4.pc = BitVec.ofNat 64 (4096 + 4 * (4596 + 4 * c)) := by rw [p4]; exact pcs _ _ s3 p3' (by omega)
    have keep4 : ∀ reg, reg ≠ .x13 → reg ≠ .x15 → reg ≠ accReg c → s4.getReg reg = st.getReg reg := by
      intro reg a b d; rw [g4 reg d, g3 reg b, g2 reg b, g1 reg a]
    have acc4 : s4.getReg (accReg c) =
        st.getReg (accReg c) + st.getMem (workSlot (8 * j + c)) * st.getReg .x12 := by
      rw [x4v, x3v, x2v, x13', ext0, BitVec.add_zero, m1,
        g3 _ n15, g2 _ n15, g1 _ n13, g2 .x12 (by decide), g1 .x12 (by decide)]
    have mem4 : ∀ x, s4.getMem x = st.getMem x := by intro x; rw [m4, m3, m2, m1]
    have x13f : s4.getReg .x13 = workSlot (8 * j + c) := by
      rw [g4 _ (Ne.symm n13), g3 _ (by decide), g2 _ (by decide), x13']
    have run4' : Runs Program.image st s4 4 7 := ((run1.thenDo run2).thenDo run3).thenDo run4
    by_cases last : cnt = 0
    · subst last
      have c7 : c = 7 := by omega
      subst c7
      refine ⟨s4, by simpa using run4', p4', ?_, ?_, mem4⟩
      · intro c' a b
        have : c' = 7 := by omega
        subst this; exact acc4
      · intro reg a b d; exact keep4 reg a b (d 7 le_rfl (by decide))
    · obtain ⟨fin, run5, p5, acc5, keep5, mem5⟩ :=
        ih (c + 1) s4 (by omega) (by omega) (by omega) (by rw [p4']; congr 2 <;> omega)
          (by rw [x13f]; congr 1 <;> omega)
          (by rw [keep4 .x22 (by decide) (by decide) (Ne.symm n22), r22])
      have runAll : Runs Program.image st fin (4 * (cnt + 1)) (7 * (cnt + 1)) := by
        rw [show 4 * (cnt + 1) = 4 + 4 * cnt by ring, show 7 * (cnt + 1) = 7 + 7 * cnt by ring]
        exact run4'.thenDo run5
      refine ⟨fin, runAll, p5, ?_, ?_, fun x => (mem5 x).trans (mem4 x)⟩
      · intro c' a b
        by_cases e : c' = c
        · subst e
          rw [keep5 _ n13 n15
            (fun c'' h1 h2 => accReg_inj _ _ (by omega) (by omega) (by omega)), acc4]
        · rw [acc5 c' (by omega) b, mem4, keep4 _ (accReg_ne c' b).2.2.2.2.1
            (accReg_ne c' b).2.2.2.2.2.2.1 (accReg_inj _ _ b hc e),
            keep4 .x12 (by decide) (by decide) (Ne.symm n12)]
      · intro reg a b d
        rw [keep5 reg a b (fun c' h1 h2 => d c' (by omega) h2), keep4 reg a b (d c le_rfl hc)]

/-! ### Storing the accumulators (4625..4639) -/

open Classical in
theorem run_stores (k : Nat) (hk : k < 8) :
    ∀ cnt c (st : State), c + cnt = 8 → 0 < cnt → 1 ≤ c →
      st.pc = BitVec.ofNat 64 (4096 + 4 * (4624 + 2 * c)) →
      st.getReg .x10 = workSlot (8 * k + (c - 1)) → st.getReg .x22 = 4096#64 →
      ∃ fin, Runs Program.image st fin (2 * cnt) (2 * cnt) ∧
        fin.pc = BitVec.ofNat 64 (4096 + 4 * 4640) ∧
        (∀ x, fin.getMem x = if ∃ c', c ≤ c' ∧ c' < 8 ∧ x = workSlot (8 * k + c') then
          (st.getReg (accReg ((x.toNat - 1048576) / 4096 - 8 * k))) else st.getMem x) ∧
        (∀ reg, reg ≠ .x10 → fin.getReg reg = st.getReg reg) := by
  intro cnt
  induction cnt with
  | zero => intro c st h h0; omega
  | succ cnt ih =>
    intro c st total _ h1 pc r10 r22
    have hc : c < 8 := by omega
    obtain ⟨n0, n1, n10, n12, n13, n14, n15, n16, n17, n22, nm⟩ := accReg_ne c hc
    have run1 := run_alu1 st (4624 + 2 * c) (.ADD .x10 .x10 .x22) (by omega) pc (dec_sAdd c h1 hc) rfl rfl
    obtain ⟨p1, x1v, g1, m1⟩ := add_fields st .x10 .x10 .x22 (by decide)
    set s1 := execInstrBr st (.ADD .x10 .x10 .x22)
    have p1' : s1.pc = BitVec.ofNat 64 (4096 + 4 * (4625 + 2 * c)) := by rw [p1]; exact pcs _ _ st pc (by omega)
    have x10' : s1.getReg .x10 = workSlot (8 * k + c) := by
      rw [x1v, r10, r22, cell_next _ (by omega)]; congr 1 <;> omega
    have run2 := run_sd1 s1 (4625 + 2 * c) .x10 (accReg c) 0 (8 * k + c) 0 (by omega) (by omega)
      (by decide) (by decide) p1' (dec_sSd c hc) (cell_addr _ _ _ x10')
    obtain ⟨p2, g2, m2⟩ := sd_fields s1 .x10 (accReg c) 0
    set s2 := execInstrBr s1 (.SD .x10 (accReg c) 0)
    have p2' : s2.pc = BitVec.ofNat 64 (4096 + 4 * (4626 + 2 * c)) := by rw [p2]; exact pcs _ _ s1 p1' (by omega)
    have mem2 : ∀ x, s2.getMem x = if x = workSlot (8 * k + c) then st.getReg (accReg c) else st.getMem x := by
      intro x
      rw [m2, x10', ext0, BitVec.add_zero, g1 _ n10, m1]
    have keep2 : ∀ reg, reg ≠ .x10 → s2.getReg reg = st.getReg reg := by
      intro reg a; rw [g2, g1 reg a]
    have idx : ∀ c', c' < 8 → (workSlot (8 * k + c')).toNat = 1048576 + 4096 * (8 * k + c') := by
      intro c' hc'; rw [workSlot_val, BitVec.toNat_ofNat]; omega
    have decodeIdx : ∀ c', c' < 8 → ((workSlot (8 * k + c')).toNat - 1048576) / 4096 - 8 * k = c' := by
      intro c' hc'; rw [idx c' hc']; omega
    have slotInj : ∀ a b, a < 8 → b < 8 → workSlot (8 * k + a) = workSlot (8 * k + b) → a = b := by
      intro a b ha hb e
      have := congrArg BitVec.toNat e
      rw [idx a ha, idx b hb] at this; omega
    by_cases last : cnt = 0
    · subst last
      have c7 : c = 7 := by omega
      subst c7
      refine ⟨s2, by simpa using run1.thenDo run2, p2', ?_, keep2⟩
      intro x
      rw [mem2]
      by_cases hx : x = workSlot (8 * k + 7)
      · rw [if_pos hx, if_pos ⟨7, le_rfl, by decide, hx⟩, hx, decodeIdx 7 (by decide)]
      · rw [if_neg hx, if_neg]
        rintro ⟨c', a, b, e⟩
        have : c' = 7 := by omega
        subst this; exact hx e
    · obtain ⟨fin, run3, p3, mem3, keep3⟩ :=
        ih (c + 1) s2 (by omega) (by omega) (by omega) (by rw [p2']; congr 2 <;> omega)
          (by rw [g2, x10']; congr 1 <;> omega)
          (by rw [keep2 .x22 (by decide), r22])
      refine ⟨fin, by rw [show 2 * (cnt + 1) = 1 + 1 + 2 * cnt by ring]; exact (run1.thenDo run2).thenDo run3,
        p3, ?_, fun reg a => (keep3 reg a).trans (keep2 reg a)⟩
      intro x
      rw [mem3]
      by_cases hin : ∃ c', c + 1 ≤ c' ∧ c' < 8 ∧ x = workSlot (8 * k + c')
      · obtain ⟨c', a, b, e⟩ := hin
        rw [if_pos ⟨c', a, b, e⟩, if_pos ⟨c', by omega, b, e⟩, e, decodeIdx c' b,
          keep2 _ (accReg_ne c' b).2.2.1]
      · rw [if_neg hin, mem2]
        by_cases hx : x = workSlot (8 * k + c)
        · rw [if_pos hx, if_pos ⟨c, le_rfl, hc, hx⟩, hx, decodeIdx c hc]
        · rw [if_neg hx, if_neg]
          rintro ⟨c', a, b, e⟩
          by_cases e' : c' = c
          · subst e'; exact hx e
          · exact hin ⟨c', by omega, b, e⟩


/-! ### The loop over the pending terms (4589..4624) -/

/-- The accumulator of cell `c` after `r` terms. -/
def bfAcc (M : BitVec 64 → BitVec 64) (k : Nat) (jr : Nat → Nat) (r c : Nat) : BitVec 64 :=
  M (workSlot (8 * k + c)) + ∑ r' ∈ Finset.range r, M (workSlot (8 * jr r' + c)) * M (listAddr (16 + 16 * r'))

theorem listAddr_add16 (p : Nat) : listAddr p + signExtend12 16 = listAddr (p + 16) := by
  unfold listAddr wordAddress
  rw [show signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 16 by decide, BitVec.add_assoc,
    BitVec.ofNat_add_ofNat]

theorem listAddr_off (p : Nat) (off : BitVec 12) (h : signExtend12 off = BitVec.ofNat 64 8) :
    listAddr p + signExtend12 off = wordAddress (workSlot 270) (p + 8) := by
  unfold listAddr wordAddress
  rw [h, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem rowBase (j : Nat) (hj : j < 8) :
    workSlot (64 + 8 * j) - BitVec.signExtend 64 (BitVec.zeroExtend 32 (64 : BitVec 20) <<< 12) =
      workSlot (8 * j + 0) := by
  rw [workSlot_val, workSlot_val, show BitVec.signExtend 64 (BitVec.zeroExtend 32 (64 : BitVec 20) <<< 12) =
    BitVec.ofNat 64 262144 by decide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem run_bfTerms (k R : Nat) (hk : k < 8) (hR : R ≤ 8) (jr : Nat → Nat)
    (hj : ∀ r, r < R → jr r < 8) (M : BitVec 64 → BitVec 64)
    (mj : ∀ r, r < R → M (listAddr (24 + 16 * r)) = workSlot (64 + 8 * jr r)) :
    ∀ cnt r (st : State), r + cnt = R → 0 < cnt →
      st.pc = BitVec.ofNat 64 (4096 + 4 * 4589) →
      st.getReg .x16 = listAddr (16 * r) → st.getReg .x17 = listAddr (16 * R) →
      st.getReg .x22 = 4096#64 →
      st.getReg .x1 = BitVec.signExtend 64 (BitVec.zeroExtend 32 (64 : BitVec 20) <<< 12) →
      (∀ x, st.getMem x = M x) →
      (∀ c, c < 8 → st.getReg (accReg c) = bfAcc M k jr r c) →
      ∃ fin, Runs Program.image st fin (36 * cnt) (60 * cnt) ∧
        fin.pc = BitVec.ofNat 64 (4096 + 4 * 4625) ∧
        (∀ c, c < 8 → fin.getReg (accReg c) = bfAcc M k jr R c) ∧
        (∀ x, fin.getMem x = M x) ∧
        (∀ reg, reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x15 → reg ≠ .x16 → (∀ c, c < 8 → reg ≠ accReg c) →
          fin.getReg reg = st.getReg reg) := by
  intro cnt
  induction cnt with
  | zero => intro r st h h0; omega
  | succ cnt ih =>
    intro r st total _ pc r16 r17 r22 r1 mem acc
    have hr : r < R := by omega
    have jr8 := hj r hr
    -- ADDI x16, x16, 16
    have run1 := run_alu1 st 4589 (.ADDI .x16 .x16 16) (by decide) pc rfl rfl rfl
    obtain ⟨p1, x1v, g1, m1⟩ := addi_fields st .x16 .x16 16 (by decide)
    set s1 := execInstrBr st (.ADDI .x16 .x16 16)
    have p1' : s1.pc = BitVec.ofNat 64 (4096 + 4 * 4590) := by rw [p1]; exact pcs _ _ st pc rfl
    have x16a : s1.getReg .x16 = listAddr (16 + 16 * r) := by
      rw [x1v, r16, listAddr_add16]; congr 1; omega
    -- LD x12, 0(x16)
    have run2 := run_ld1 s1 4590 .x12 .x16 0 270 (16 + 16 * r) (by decide) (by decide) (by omega) (by omega)
      p1' rfl (by rw [x16a, ext0, BitVec.add_zero]; rfl)
    obtain ⟨p2, x2v, g2, m2⟩ := ld_fields s1 .x12 .x16 0 (by decide)
    set s2 := execInstrBr s1 (.LD .x12 .x16 0)
    have p2' : s2.pc = BitVec.ofNat 64 (4096 + 4 * 4591) := by rw [p2]; exact pcs _ _ s1 p1' rfl
    -- LD x13, 8(x16)
    have run3 := run_ld1 s2 4591 .x13 .x16 8 270 (24 + 16 * r) (by decide) (by decide) (by omega) (by omega)
      p2' rfl (by rw [g2 .x16 (by decide), x16a, listAddr_off _ _ ext8, show 16 + 16 * r + 8 = 24 + 16 * r by omega])
    obtain ⟨p3, x3v, g3, m3⟩ := ld_fields s2 .x13 .x16 8 (by decide)
    set s3 := execInstrBr s2 (.LD .x13 .x16 8)
    have p3' : s3.pc = BitVec.ofNat 64 (4096 + 4 * 4592) := by rw [p3]; exact pcs _ _ s2 p2' rfl
    -- SUB x13, x13, x1
    have run4 := run_alu1 s3 4592 (.SUB .x13 .x13 .x1) (by decide) p3' rfl rfl rfl
    obtain ⟨p4, x4v, g4, m4⟩ := sub_fields s3 .x13 .x13 .x1 (by decide)
    set s4 := execInstrBr s3 (.SUB .x13 .x13 .x1)
    have p4' : s4.pc = BitVec.ofNat 64 (4096 + 4 * 4593) := by rw [p4]; exact pcs _ _ s3 p3' rfl
    have mem4 : ∀ x, s4.getMem x = M x := by intro x; rw [m4, m3, m2, m1, mem]
    have q12 : s4.getReg .x12 = M (listAddr (16 + 16 * r)) := by
      rw [g4 _ (by decide), g3 _ (by decide), x2v, x16a, ext0, BitVec.add_zero, m1, mem]
    have ld13 : s3.getReg .x13 = workSlot (64 + 8 * jr r) := by
      rw [x3v, g2 .x16 (by decide), x16a, listAddr_off _ _ ext8, m2, m1, mem,
        show 16 + 16 * r + 8 = 24 + 16 * r by omega]
      exact mj r hr
    have x13a : s4.getReg .x13 = workSlot (8 * jr r + 0) := by
      rw [x4v, ld13, g3 .x1 (by decide), g2 .x1 (by decide), g1 .x1 (by decide), r1, rowBase _ jr8]
    have keep4 : ∀ reg, reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x16 → s4.getReg reg = st.getReg reg := by
      intro reg a b d; rw [g4 reg b, g3 reg b, g2 reg a, g1 reg d]
    -- cell 0: LD x15, 0(x13); MUL x15, x15, x12; ADD x3, x3, x15
    have run5 := run_ld1 s4 4593 .x15 .x13 0 (8 * jr r + 0) 0 (by decide) (by omega) (by decide) (by decide)
      p4' rfl (cell_addr _ _ _ x13a)
    obtain ⟨p5, x5v, g5, m5⟩ := ld_fields s4 .x15 .x13 0 (by decide)
    set s5 := execInstrBr s4 (.LD .x15 .x13 0)
    have p5' : s5.pc = BitVec.ofNat 64 (4096 + 4 * 4594) := by rw [p5]; exact pcs _ _ s4 p4' rfl
    have run6 := run_mul1 s5 4594 .x15 .x15 .x12 (by decide) p5' rfl
    obtain ⟨p6, x6v, g6, m6⟩ := mul_fields s5 .x15 .x15 .x12 (by decide)
    set s6 := execInstrBr s5 (.MUL .x15 .x15 .x12)
    have p6' : s6.pc = BitVec.ofNat 64 (4096 + 4 * 4595) := by rw [p6]; exact pcs _ _ s5 p5' rfl
    have run7 := run_alu1 s6 4595 (.ADD .x3 .x3 .x15) (by decide) p6' rfl rfl rfl
    obtain ⟨p7, x7v, g7, m7⟩ := add_fields s6 .x3 .x3 .x15 (by decide)
    set s7 := execInstrBr s6 (.ADD .x3 .x3 .x15)
    have p7' : s7.pc = BitVec.ofNat 64 (4096 + 4 * (4592 + 4 * 1)) := by rw [p7]; exact pcs _ _ s6 p6' rfl
    have mem7 : ∀ x, s7.getMem x = M x := by intro x; rw [m7, m6, m5, mem4]
    have keep7 : ∀ reg, reg ≠ .x3 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x15 → reg ≠ .x16 →
        s7.getReg reg = st.getReg reg := by
      intro reg a b d e f; rw [g7 reg a, g6 reg e, g5 reg e, keep4 reg b d f]
    have acc7 : s7.getReg .x3 = bfAcc M k jr r 0 + M (workSlot (8 * jr r + 0)) * M (listAddr (16 + 16 * r)) := by
      rw [x7v, x6v, x5v, x13a, ext0, BitVec.add_zero, mem4, g6 .x3 (by decide), g5 .x3 (by decide),
        keep4 .x3 (by decide) (by decide) (by decide), g5 .x12 (by decide), q12]
      have a0 : st.getReg .x3 = bfAcc M k jr r 0 := acc 0 (by decide)
      rw [a0]
    have x13b : s7.getReg .x13 = workSlot (8 * jr r + (1 - 1)) := by
      rw [g7 _ (by decide), g6 _ (by decide), g5 _ (by decide), x13a]
    have x22b : s7.getReg .x22 = 4096#64 := by
      rw [keep7 _ (by decide) (by decide) (by decide) (by decide) (by decide), r22]
    obtain ⟨s8, run8, p8, acc8, keep8, mem8⟩ :=
      run_cells (jr r) jr8 7 1 s7 rfl (by decide) (by decide) p7' x13b x22b
    have q8 : s7.getReg .x12 = M (listAddr (16 + 16 * r)) := by
      rw [g7 _ (by decide), g6 _ (by decide), g5 _ (by decide), q12]
    have accAll : ∀ c, c < 8 → s8.getReg (accReg c) = bfAcc M k jr (r + 1) c := by
      intro c hc
      unfold bfAcc
      rw [Finset.sum_range_succ, ← BitVec.add_assoc]
      rcases Nat.eq_zero_or_pos c with h0 | hpos
      · subst h0
        rw [keep8 _ (by decide) (by decide) (fun c' h1 h2 => accReg_inj _ _ (by decide) h2 (by omega))]
        exact acc7
      · rw [acc8 c hpos hc, mem7, q8, keep7 (accReg c) (accReg_inj c 0 hc (by decide) (by omega))
          (accReg_ne c hc).2.2.2.1 (accReg_ne c hc).2.2.2.2.1 (accReg_ne c hc).2.2.2.2.2.2.1
          (accReg_ne c hc).2.2.2.2.2.2.2.1, acc c hc]
        rfl
    have x16c : s8.getReg .x16 = listAddr (16 + 16 * r) := by
      rw [keep8 _ (by decide) (by decide) (fun c' _ h2 => Ne.symm (accReg_ne c' h2).2.2.2.2.2.2.2.1),
        g7 _ (by decide), g6 _ (by decide), g5 _ (by decide), g4 _ (by decide), g3 _ (by decide),
        g2 _ (by decide), x16a]
    have x17c : s8.getReg .x17 = listAddr (16 * R) := by
      rw [keep8 _ (by decide) (by decide) (fun c' _ h2 => Ne.symm (accReg_ne c' h2).2.2.2.2.2.2.2.2.1),
        keep7 _ (by decide) (by decide) (by decide) (by decide) (by decide), r17]
    have mem8' : ∀ x, s8.getMem x = M x := fun x => (mem8 x).trans (mem7 x)
    have keepT : ∀ reg, reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x15 → reg ≠ .x16 → (∀ c, c < 8 → reg ≠ accReg c) →
        s8.getReg reg = st.getReg reg := by
      intro reg a b d e f
      rw [keep8 reg b d (fun c' _ h2 => f c' h2), keep7 reg (f 0 (by decide)) a b d e]
    have runT : Runs Program.image st s8 35 59 := by
      have := (((((((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5).thenDo run6).thenDo run7).thenDo run8)
      simpa using this
    by_cases last : cnt = 0
    · subst last
      have same : s8.getReg .x16 = s8.getReg .x17 := by
        rw [x16c, x17c]; congr 1; omega
      have run9 := run_bne_fall s8 4624 .x16 .x17 _ p8 (by decide) rfl same
      refine ⟨_, by simpa using runT.thenDo run9, rfl, ?_, ?_, ?_⟩
      · intro c hc; rw [reg_pc, accAll c hc, show r + 1 = R by omega]
      · intro x; rw [mem_pc, mem8']
      · intro reg a b d e f; rw [reg_pc, keepT reg a b d e f]
    · have diff : s8.getReg .x16 ≠ s8.getReg .x17 := by
        rw [x16c, x17c]; exact listAddr_ne _ _ (by omega) (by omega) (by omega)
      have run9 := run_bne_taken s8 4624 .x16 .x17 (BitVec.ofInt 13 (-140)) p8 (by decide) rfl diff
      set s9 := s8.setPC (s8.pc + signExtend13 (BitVec.ofInt 13 (-140)))
      have p9 : s9.pc = BitVec.ofNat 64 (4096 + 4 * 4589) := by
        show s8.pc + _ = _; rw [p8]; decide
      obtain ⟨fin, runR, pR, accR, memR, keepR⟩ :=
        ih (r + 1) s9 (by omega) (by omega) p9
          (by rw [reg_pc, x16c]; congr 1; omega) (by rw [reg_pc, x17c])
          (by rw [reg_pc, keepT _ (by decide) (by decide) (by decide) (by decide)
            (fun c hc => Ne.symm (accReg_ne c hc).2.2.2.2.2.2.2.2.2.1), r22])
          (by rw [reg_pc, keepT _ (by decide) (by decide) (by decide) (by decide)
            (fun c hc => Ne.symm (accReg_ne c hc).2.1), r1])
          (fun x => by rw [mem_pc, mem8'])
          (fun c hc => by rw [reg_pc, accAll c hc])
      refine ⟨fin, ?_, pR, accR, memR, ?_⟩
      · rw [show 36 * (cnt + 1) = 35 + 1 + 36 * cnt by ring, show 60 * (cnt + 1) = 59 + 1 + 60 * cnt by ring]
        exact (runT.thenDo run9).thenDo runR
      · intro reg a b d e f
        rw [keepR reg a b d e f, reg_pc, keepT reg a b d e f]


/-! ### The whole flush: 242 → 4564 → 291 -/

theorem lui_fields (st : State) (rd : Reg) (imm : BitVec 20) (h0 : rd ≠ .x0) :
    (execInstrBr st (.LUI rd imm)).pc = st.pc + 4 ∧
    (execInstrBr st (.LUI rd imm)).getReg rd = BitVec.signExtend 64 (BitVec.zeroExtend 32 imm <<< 12) ∧
    (∀ reg, reg ≠ rd → (execInstrBr st (.LUI rd imm)).getReg reg = st.getReg reg) ∧
    (∀ x, (execInstrBr st (.LUI rd imm)).getMem x = st.getMem x) := by
  simp only [execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg]
  refine ⟨?_, ?_, ?_, fun _ => ?_⟩
  all_goals try trivial
  · simp [h0]
  · intro reg h; simp [h]; intro e; subst e; rfl

def bfSetupInstructions : List Instr :=
  [.SLLI .x17 .x17 4, .ADD .x17 .x17 .x16, .SLLI .x10 .x19 15, .LUI .x15 256, .ADD .x10 .x10 .x15,
   .LUI .x22 1, .LUI .x1 64]

theorem bf_listEnd (R : Nat) (hR : R ≤ 8) :
    (BitVec.ofNat 64 R <<< (4 : BitVec 6).toNat) + workSlot 270 = listAddr (16 * R) := by
  unfold listAddr wordAddress
  rw [workSlot_val]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (4 : BitVec 6).toNat = 4 from rfl, Nat.shiftLeft_eq]
  omega

theorem bf_rowK (k : Nat) (hk : k < 8) :
    (BitVec.ofNat 64 k <<< (15 : BitVec 6).toNat) + BitVec.signExtend 64 (BitVec.zeroExtend 32 (256 : BitVec 20) <<< 12) =
      workSlot (8 * k + 0) := by
  rw [workSlot_val, show BitVec.signExtend 64 (BitVec.zeroExtend 32 (256 : BitVec 20) <<< 12) =
    BitVec.ofNat 64 1048576 by decide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, show (15 : BitVec 6).toNat = 15 from rfl, Nat.shiftLeft_eq]
  omega

theorem bfSetup_fields (st : State) (k R : Nat) (hk : k < 8) (hR : R ≤ 8)
    (pc : st.pc = BitVec.ofNat 64 (4096 + 4 * 4567))
    (r16 : st.getReg .x16 = workSlot 270) (r17 : st.getReg .x17 = BitVec.ofNat 64 R)
    (r19 : st.getReg .x19 = BitVec.ofNat 64 k) :
    (bfSetupInstructions.foldl execInstrBr st).pc = BitVec.ofNat 64 (4096 + 4 * 4574) ∧
    (bfSetupInstructions.foldl execInstrBr st).getReg .x17 = listAddr (16 * R) ∧
    (bfSetupInstructions.foldl execInstrBr st).getReg .x10 = workSlot (8 * k + 0) ∧
    (bfSetupInstructions.foldl execInstrBr st).getReg .x22 = 4096#64 ∧
    (bfSetupInstructions.foldl execInstrBr st).getReg .x1 =
      BitVec.signExtend 64 (BitVec.zeroExtend 32 (64 : BitVec 20) <<< 12) ∧
    (∀ reg, reg ≠ .x1 → reg ≠ .x10 → reg ≠ .x15 → reg ≠ .x17 → reg ≠ .x22 →
      (bfSetupInstructions.foldl execInstrBr st).getReg reg = st.getReg reg) ∧
    (∀ a, (bfSetupInstructions.foldl execInstrBr st).getMem a = st.getMem a) := by
  have e17 := bf_listEnd R hR
  have e10 := bf_rowK k hk
  simp only [bfSetupInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r16, r17, r19,
    reg_zero, e17, e10]
  refine ⟨by bv_omega, trivial, trivial, by decide, trivial, ?_, fun _ => trivial⟩
  intro reg a b c d e; cases reg <;> simp_all [reg_zero]

theorem run_bfSetup (st : State) (pc : st.pc = BitVec.ofNat 64 (4096 + 4 * 4567)) :
    Runs Program.image st (bfSetupInstructions.foldl execInstrBr st) 7 7 := by
  apply run_path bfSetupInstructions [4567,4568,4569,4570,4571,4572,4573] st rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [bfSetupInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem sweepKept_ne {reg : Reg} (h : SweepKept reg) :
    reg ≠ .x1 ∧ reg ≠ .x3 ∧ reg ≠ .x4 ∧ reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x8 ∧ reg ≠ .x9 ∧
    reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x14 ∧ reg ≠ .x15 ∧ reg ≠ .x16 ∧
    reg ≠ .x17 ∧ reg ≠ .x22 := by
  cases reg <;> simp_all [MainRegister]

def flushCost (R : Nat) : Nat := if R = 0 then 5 else 42 + 60 * R

theorem run_basisFlush (st : State) (k R : Nat) (jr : Nat → Nat) (hk : k < 8) (hR : R ≤ 8)
    (pc : st.pc = BitVec.ofNat 64 (4096 + 4 * 242))
    (r19 : st.getReg .x19 = BitVec.ofNat 64 k)
    (mR : st.getMem (workSlot 270) = BitVec.ofNat 64 R)
    (hj : ∀ r, r < R → jr r < 8)
    (mj : ∀ r, r < R → st.getMem (listAddr (24 + 16 * r)) = workSlot (64 + 8 * jr r)) :
    ∃ fin steps cyc, Runs Program.image st fin steps cyc ∧ cyc ≤ flushCost R ∧
      fin.pc = BitVec.ofNat 64 (4096 + 4 * 291) ∧
      (∀ c, c < 8 → fin.getMem (workSlot (8 * k + c)) = bfAcc st.getMem k jr R c) ∧
      (∀ x, (∀ c, c < 8 → x ≠ workSlot (8 * k + c)) → fin.getMem x = st.getMem x) ∧
      (∀ reg, SweepKept reg → fin.getReg reg = st.getReg reg) := by
  -- 242: JAL BF
  have run0 := AddSubWide.run_jal st 242 (17288 : BitVec 21) pc (by decide) rfl
  set s0 := execInstrBr st (.JAL .x0 (17288 : BitVec 21))
  have p0 : s0.pc = BitVec.ofNat 64 (4096 + 4 * 4564) := by rw [AddSubWide.jal_pc, pc]; decide
  have g0 : ∀ reg, s0.getReg reg = st.getReg reg := fun reg => AddSubWide.jal_regs _ _ reg
  have m0 : ∀ a, s0.getMem a = st.getMem a := fun a => AddSubWide.jal_mem _ _ a
  -- 4564: LUI x16, 526 ; 4565: LD x17, 0(x16)
  have run1 := run_alu1 s0 4564 (.LUI .x16 526) (by decide) p0 rfl rfl rfl
  obtain ⟨p1, x1v, g1, m1⟩ := lui_fields s0 .x16 526 (by decide)
  set s1 := execInstrBr s0 (.LUI .x16 526)
  have p1' : s1.pc = BitVec.ofNat 64 (4096 + 4 * 4565) := by rw [p1]; exact pcs _ _ s0 p0 rfl
  have x16a : s1.getReg .x16 = workSlot 270 := by rw [x1v, lui526]
  have run2 := run_ld1 s1 4565 .x17 .x16 0 270 0 (by decide) (by decide) (by decide) (by decide) p1' rfl
    (cell_addr _ _ _ x16a)
  obtain ⟨p2, x2v, g2, m2⟩ := ld_fields s1 .x17 .x16 0 (by decide)
  set s2 := execInstrBr s1 (.LD .x17 .x16 0)
  have p2' : s2.pc = BitVec.ofNat 64 (4096 + 4 * 4566) := by rw [p2]; exact pcs _ _ s1 p1' rfl
  have x17b : s2.getReg .x17 = BitVec.ofNat 64 R := by
    rw [x2v, x16a, ext0, BitVec.add_zero, m1, m0, mR]
  have mem2 : ∀ a, s2.getMem a = st.getMem a := by intro a; rw [m2, m1, m0]
  have keep2 : ∀ reg, reg ≠ .x16 → reg ≠ .x17 → s2.getReg reg = st.getReg reg := by
    intro reg a b; rw [g2 reg b, g1 reg a, g0]
  by_cases hR0 : R = 0
  · -- nothing pending: BEQ taken to 4640, JAL 291
    have same : s2.getReg .x17 = s2.getReg .x0 := by rw [x17b, hR0]; rfl
    have run3 := run_beq_taken s2 4566 .x17 .x0 (BitVec.ofInt 13 296) p2' (by decide) rfl same
    set s3 := s2.setPC (s2.pc + signExtend13 (BitVec.ofInt 13 296))
    have p3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 4640) := by show s2.pc + _ = _; rw [p2']; decide
    have run4 := run_jal0 s3 4640 (BitVec.ofInt 21 (-17396)) p3 (by decide) rfl
    refine ⟨_, _, _, (((run0.thenDo run1).thenDo run2).thenDo run3).thenDo run4,
      by unfold flushCost; rw [if_pos hR0], ?_, ?_, ?_, ?_⟩
    · rw [jal0_pc, p3]; decide
    · intro c hc
      rw [jal0_mem, mem_pc, mem2]
      subst hR0; simp [bfAcc]
    · intro x _; rw [jal0_mem, mem_pc, mem2]
    · intro reg h
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, a16, a17, _⟩ := sweepKept_ne h
      rw [jal0_regs, reg_pc, keep2 reg a16 a17]
  · have diff : s2.getReg .x17 ≠ s2.getReg .x0 := by
      have z : s2.getReg .x0 = 0#64 := rfl
      rw [x17b, z]; intro h
      have := congrArg BitVec.toNat h
      simp at this; omega
    have run3 := run_beq_fall s2 4566 .x17 .x0 _ p2' (by decide) rfl diff
    set s3 := s2.setPC (BitVec.ofNat 64 (4096 + 4 * (4566 + 1)))
    have p3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 4567) := rfl
    -- setup
    have run4 := run_bfSetup s3 p3
    obtain ⟨p4, x17d, x10d, x22d, x1d, g4, m4⟩ := bfSetup_fields s3 k R hk hR p3
      (by rw [reg_pc, g2 .x16 (by decide), x16a])
      (by rw [reg_pc, x17b]) (by rw [reg_pc, keep2 .x19 (by decide) (by decide), r19])
    set s4 := bfSetupInstructions.foldl execInstrBr s3
    have x16d : s4.getReg .x16 = workSlot 270 := by
      rw [g4 _ (by decide) (by decide) (by decide) (by decide) (by decide), reg_pc, g2 .x16 (by decide), x16a]
    have mem4 : ∀ a, s4.getMem a = st.getMem a := by intro a; rw [m4, mem_pc, mem2]
    have keep4 : ∀ reg, SweepKept reg → s4.getReg reg = st.getReg reg := by
      intro reg h
      obtain ⟨a1, _, _, _, _, _, _, _, a10, _, _, _, _, a15, a16, a17, a22⟩ := sweepKept_ne h
      rw [g4 reg a1 a10 a15 a17 a22, reg_pc, keep2 reg a16 a17]
    -- 4574: LD x3, 0(x10)
    have run5 := run_ld1 s4 4574 .x3 .x10 0 (8 * k + 0) 0 (by decide) (by omega) (by decide) (by decide) p4 rfl
      (cell_addr _ _ _ x10d)
    obtain ⟨p5, x5v, g5, m5⟩ := ld_fields s4 .x3 .x10 0 (by decide)
    set s5 := execInstrBr s4 (.LD .x3 .x10 0)
    have p5' : s5.pc = BitVec.ofNat 64 (4096 + 4 * 4575) := by rw [p5]; exact pcs _ _ s4 p4 rfl
    -- 4575: ADD x14, x10, x22 ; 4576: LD x4, 0(x14)
    have run6 := run_alu1 s5 4575 (.ADD .x14 .x10 .x22) (by decide) p5' rfl rfl rfl
    obtain ⟨p6, x6v, g6, m6⟩ := add_fields s5 .x14 .x10 .x22 (by decide)
    set s6 := execInstrBr s5 (.ADD .x14 .x10 .x22)
    have p6' : s6.pc = BitVec.ofNat 64 (4096 + 4 * 4576) := by rw [p6]; exact pcs _ _ s5 p5' rfl
    have x14f : s6.getReg .x14 = workSlot (8 * k + 1) := by
      rw [x6v, g5 _ (by decide), g5 _ (by decide), x10d, x22d, cell_next _ (by omega)]
    have run7 := run_ld1 s6 4576 .x4 .x14 0 (8 * k + 1) 0 (by decide) (by omega) (by decide) (by decide) p6' rfl
      (cell_addr _ _ _ x14f)
    obtain ⟨p7, x7v, g7, m7⟩ := ld_fields s6 .x4 .x14 0 (by decide)
    set s7 := execInstrBr s6 (.LD .x4 .x14 0)
    have p7' : s7.pc = BitVec.ofNat 64 (4096 + 4 * (4573 + 2 * 2)) := by rw [p7]; exact pcs _ _ s6 p6' rfl
    have mem7 : ∀ a, s7.getMem a = st.getMem a := by intro a; rw [m7, m6, m5, mem4]
    have keep7 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x14 → s7.getReg reg = s4.getReg reg := by
      intro reg a b c; rw [g7 reg b, g6 reg c, g5 reg a]
    obtain ⟨s8, run8, p8, acc8, keep8, mem8⟩ :=
      run_loads k hk 6 2 s7 rfl (by decide) (by decide) p7'
        (by rw [g7 _ (by decide), x14f])
        (by rw [keep7 _ (by decide) (by decide) (by decide), x22d])
    have mem8' : ∀ a, s8.getMem a = st.getMem a := fun a => (mem8 a).trans (mem7 a)
    have keep8' : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x14 → (∀ c, c < 8 → reg ≠ accReg c) →
        s8.getReg reg = s4.getReg reg := by
      intro reg a b c d
      rw [keep8 reg c (fun c' _ h2 => d c' h2), keep7 reg a b c]
    have accInit : ∀ c, c < 8 → s8.getReg (accReg c) = bfAcc st.getMem k jr 0 c := by
      intro c hc
      unfold bfAcc
      rw [Finset.range_zero, Finset.sum_empty, add_zero]
      rcases Nat.lt_or_ge c 2 with h | h
      · interval_cases c
        · rw [show accReg 0 = .x3 from rfl, keep8 .x3 (by decide)
            (fun c' h1 h2 => accReg_inj 0 c' (by decide) h2 (by omega))]
          rw [g7 .x3 (by decide), g6 .x3 (by decide), x5v, x10d, ext0, BitVec.add_zero, mem4]
        · rw [show accReg 1 = .x4 from rfl, keep8 .x4 (by decide)
            (fun c' h1 h2 => accReg_inj 1 c' (by decide) h2 (by omega))]
          rw [x7v, x14f, ext0, BitVec.add_zero, m6, m5, mem4]
      · rw [acc8 c h hc, mem7]
    obtain ⟨s9, run9, p9, acc9, mem9, keep9⟩ :=
      run_bfTerms k R hk hR jr hj st.getMem mj R 0 s8 (by omega) (by omega) p8
        (by rw [keep8' _ (by decide) (by decide) (by decide)
          (fun c hc => Ne.symm (accReg_ne c hc).2.2.2.2.2.2.2.1), x16d, Nat.mul_zero, listAddr_zero])
        (by rw [keep8' _ (by decide) (by decide) (by decide)
          (fun c hc => Ne.symm (accReg_ne c hc).2.2.2.2.2.2.2.2.1), x17d])
        (by rw [keep8' _ (by decide) (by decide) (by decide)
          (fun c hc => Ne.symm (accReg_ne c hc).2.2.2.2.2.2.2.2.2.1), x22d])
        (by rw [keep8' _ (by decide) (by decide) (by decide)
          (fun c hc => Ne.symm (accReg_ne c hc).2.1), x1d])
        mem8' accInit
    have x10e : s9.getReg .x10 = workSlot (8 * k + 0) := by
      rw [keep9 _ (by decide) (by decide) (by decide) (by decide)
        (fun c hc => Ne.symm (accReg_ne c hc).2.2.1),
        keep8' _ (by decide) (by decide) (by decide) (fun c hc => Ne.symm (accReg_ne c hc).2.2.1), x10d]
    have x22e : s9.getReg .x22 = 4096#64 := by
      rw [keep9 _ (by decide) (by decide) (by decide) (by decide)
        (fun c hc => Ne.symm (accReg_ne c hc).2.2.2.2.2.2.2.2.2.1),
        keep8' _ (by decide) (by decide) (by decide) (fun c hc => Ne.symm (accReg_ne c hc).2.2.2.2.2.2.2.2.2.1), x22d]
    -- 4625: SD x10, x3, 0
    have run10 := run_sd1 s9 4625 .x10 .x3 0 (8 * k + 0) 0 (by decide) (by omega) (by decide) (by decide) p9 rfl
      (cell_addr _ _ _ x10e)
    obtain ⟨p10, g10, m10⟩ := sd_fields s9 .x10 .x3 0
    set s10 := execInstrBr s9 (.SD .x10 .x3 0)
    have p10' : s10.pc = BitVec.ofNat 64 (4096 + 4 * (4624 + 2 * 1)) := by rw [p10]; exact pcs _ _ s9 p9 rfl
    obtain ⟨s11, run11, p11, mem11, keep11⟩ :=
      run_stores k hk 7 1 s10 rfl (by decide) (by decide) p10' (by rw [g10, x10e])
        (by rw [g10, x22e])
    have run12 := run_jal0 s11 4640 (BitVec.ofInt 21 (-17396)) p11 (by decide) rfl
    have idx : ∀ c', c' < 8 → (workSlot (8 * k + c')).toNat = 1048576 + 4096 * (8 * k + c') := by
      intro c' hc'; rw [workSlot_val, BitVec.toNat_ofNat]; omega
    have slotInj : ∀ a b, a < 8 → b < 8 → workSlot (8 * k + a) = workSlot (8 * k + b) → a = b := by
      intro a b ha hb e
      have := congrArg BitVec.toNat e
      rw [idx a ha, idx b hb] at this; omega
    have mem10 : ∀ x, s10.getMem x = if x = workSlot (8 * k + 0) then bfAcc st.getMem k jr R 0 else st.getMem x := by
      intro x
      rw [m10, x10e, ext0, BitVec.add_zero, mem9]
      have a0 : s9.getReg .x3 = bfAcc st.getMem k jr R 0 := acc9 0 (by decide)
      rw [a0]
    refine ⟨_, _, _, ((((((((((run0.thenDo run1).thenDo run2).thenDo run3).thenDo run4).thenDo run5).thenDo
      run6).thenDo run7).thenDo run8).thenDo run9).thenDo run10).thenDo run11 |>.thenDo run12,
      by unfold flushCost; rw [if_neg hR0]; omega, ?_, ?_, ?_, ?_⟩
    · rw [jal0_pc, p11]; decide
    · intro c hc
      rw [jal0_mem, mem11]
      rcases Nat.eq_zero_or_pos c with h0 | hpos
      · subst h0
        rw [if_neg, mem10, if_pos rfl]
        rintro ⟨c', a, b, e⟩
        have := slotInj _ _ (by decide) b e; omega
      · rw [if_pos ⟨c, hpos, hc, rfl⟩]
        have dec : ((workSlot (8 * k + c)).toNat - 1048576) / 4096 - 8 * k = c := by rw [idx c hc]; omega
        rw [dec, g10, acc9 c hc]
    · intro x hx
      rw [jal0_mem, mem11, if_neg, mem10, if_neg (hx 0 (by decide))]
      rintro ⟨c', _, b, e⟩
      exact hx c' b e
    · intro reg h
      obtain ⟨a1, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a22⟩ := sweepKept_ne h
      have nacc : ∀ c, c < 8 → reg ≠ accReg c := by
        intro c hc; interval_cases c <;> assumption
      rw [jal0_regs, keep11 reg a10, g10, keep9 reg a12 a13 a15 a16 nacc, keep8' reg a3 a4 a14 nacc, keep4 reg h]
end HermiteSVP.RiscvCandidate.Lazy
