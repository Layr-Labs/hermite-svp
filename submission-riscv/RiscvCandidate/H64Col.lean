import RiscvCandidate.H64Loop

/-!
One column of the packed 64-bit column loop (3233..3274), ending at the loop branch 3275.
-/
namespace HermiteSVP.RiscvCandidate.ExactDiv

local notation "W" => (2 ^ 64 : Nat)

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem addi9_fields (state : State) :
    (execInstrBr state (.ADDI .x9 .x9 8)).pc = state.pc + 4 ∧
    (execInstrBr state (.ADDI .x9 .x9 8)).getReg .x9 = state.getReg .x9 + 8#64 ∧
    (∀ address, (execInstrBr state (.ADDI .x9 .x9 8)).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x9 → (execInstrBr state (.ADDI .x9 .x9 8)).getReg reg = state.getReg reg) := by
  simp only [execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq,
    ↓reduceIte, ext8]
  refine ⟨?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  intro reg h9; cases reg <;> simp_all [reg_zero]

theorem run_hcolumn (Dw Rw : ℕ → ℕ) (E2 Q dest c r0 : ℕ) (inv : BitVec 64) (hd : dest < 280)
    (hc : 2 * c + 1 ≤ Q) (hQ : Q ≤ 509) (hE1 : 1 ≤ E2) (hE : E2 ≤ 128)
    (hD : ∀ j, Dw j < W) (hR : ∀ j, Rw j < W) (hDE : ∀ i, E2 ≤ i → Dw i = 0)
    (hinv : Dw 0 * inv.toNat % W = 1) (hr0 : r0 < B)
    (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3233))
    (r7 : state.getReg .x7 = inv) (r10 : state.getReg .x10 = pAddr E2)
    (r9 : state.getReg .x9 = pAddr (min c (E2 - 1) + 1)) (r6 : state.getReg .x6 = qpAddr c)
    (r14 : state.getReg .x14 = qAddr dest (2 * c))
    (r4 : state.getReg .x4 = BitVec.ofNat 64 (colRunW Dw E2 inv.toNat Rw c).2)
    (r15 : state.getReg .x15 = BitVec.ofNat 64 ((colRunW Dw E2 inv.toNat Rw c).2 / W))
    (memQp : ∀ x < c, state.getMem (qpAddr x) = BitVec.ofNat 64 ((colRunW Dw E2 inv.toNat Rw c).1 x))
    (memP : ∀ x < E2, state.getMem (pAddr x) = BitVec.ofNat 64 (Dw x))
    (memLo : state.getMem (qAddr dest (2 * c)) = BitVec.ofNat 64 r0)
    (hRw : Rw c = r0 + (state.getMem (qAddr dest (2 * c + 1))).toNat % B * B) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ 35 + 19 * min c (E2 - 1) ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 3275) ∧
      finish.getReg .x14 = qAddr dest (2 * (c + 1)) ∧
      finish.getReg .x6 = qpAddr (c + 1) ∧
      finish.getReg .x9 = pAddr (min (c + 1) (E2 - 1) + 1) ∧
      finish.getReg .x4 = BitVec.ofNat 64 (colRunW Dw E2 inv.toNat Rw (c + 1)).2 ∧
      finish.getReg .x15 = BitVec.ofNat 64 ((colRunW Dw E2 inv.toNat Rw (c + 1)).2 / W) ∧
      finish.getMem (qpAddr c) = BitVec.ofNat 64 ((colRunW Dw E2 inv.toNat Rw (c + 1)).1 c) ∧
      finish.getMem (qAddr dest (2 * c)) = BitVec.ofNat 64 ((colRunW Dw E2 inv.toNat Rw (c + 1)).1 c % B) ∧
      finish.getMem (qAddr dest (2 * c + 1)) = BitVec.ofNat 64 ((colRunW Dw E2 inv.toNat Rw (c + 1)).1 c / B) ∧
      (∀ address, address ≠ qpAddr c → address ≠ qAddr dest (2 * c) → address ≠ qAddr dest (2 * c + 1) →
        finish.getMem address = state.getMem address) ∧
      (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x11 →
        reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → finish.getReg reg = state.getReg reg) := by
  obtain ⟨digits, _, _, cbound⟩ := colRunW_spec Dw E2 inv.toNat Rw hD hR hDE hE1 hinv c
  set qd := (colRunW Dw E2 inv.toNat Rw c).1 with hqd
  set carry := (colRunW Dw E2 inv.toNat Rw c).2 with hcarry
  set m := min c (E2 - 1) with hmdef
  have hcW : carry < W * W := lt_of_lt_of_le cbound (Nat.mul_le_mul_right _ (by norm_num; omega))
  -- head
  obtain ⟨pc0, x12_0, x5_0, x8_0, mem0, regs0⟩ := hheadEnd_fields state pc
  have run0 := run_hhead state pc
  set s0 := hheadEnd state
  have k0 : ∀ reg, reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x12 → s0.getReg reg = state.getReg reg := regs0
  -- the products: reach 3251 with the column sum
  have prefixRun : ∃ s2 steps2, Runs Program.image state s2 steps2 (5 + 19 * m) ∧
      s2.pc = BitVec.ofNat 64 (4096 + 4 * 3251) ∧
      s2.getReg .x4 = BitVec.ofNat 64 (carry + colTermsW Dw qd c m) ∧
      s2.getReg .x15 = BitVec.ofNat 64 ((carry + colTermsW Dw qd c m) / W) ∧
      s2.getReg .x12 = BitVec.ofNat 64 ((carry + colTermsW Dw qd c m) / W / W) ∧
      (∀ address, s2.getMem address = state.getMem address) ∧
      (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 →
        reg ≠ .x15 → s2.getReg reg = state.getReg reg) := by
    have x9_0 : s0.getReg .x9 = pAddr (m + 1) := by rw [k0 .x9 (by decide) (by decide) (by decide), r9]
    by_cases m0 : m = 0
    · have same : s0.getReg .x8 = s0.getReg .x9 := by rw [x8_0, x9_0, m0]
      have run1 := run_beq_taken s0 3237 .x8 .x9 _ pc0 (by decide) rfl same
      have run01 := run0.thenDo run1
      rw [show 4 + 1 = 5 + 19 * m by rw [m0]] at run01
      refine ⟨_, _, run01, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show s0.pc + signExtend13 56 = _
        rw [pc0]; decide
      · rw [reg_pc, k0 .x4 (by decide) (by decide) (by decide), r4, m0]; simp [colTermsW]
      · rw [reg_pc, k0 .x15 (by decide) (by decide) (by decide), r15, m0]; simp [colTermsW]
      · rw [reg_pc, x12_0, m0]; simp only [colTermsW, Nat.add_zero]
        rw [Nat.div_div_eq_div_mul, Nat.div_eq_of_lt hcW]
      · intro address; rw [mem_pc, mem0]
      · intro reg h3 h4 h5 h8 h11 h12 h13 h15; rw [reg_pc, k0 reg h5 h8 h12]
    · have different : s0.getReg .x8 ≠ s0.getReg .x9 := by
        rw [x8_0, x9_0]; exact pAddr_ne _ _ (by omega) (by omega) (by omega)
      have run1 := run_beq_fall s0 3237 .x8 .x9 _ pc0 (by decide) rfl different
      let s1 := s0.setPC (BitVec.ofNat 64 (4096 + 4 * (3237 + 1)))
      obtain ⟨s2, steps2, run2, p2, y4, y15, y12, mem2, regs2⟩ :=
        run_hinner Dw qd c m carry (by omega) (by omega) (by omega) hD digits m 0 s1 (by omega) (by omega) rfl
          (by
            rw [reg_pc, x5_0, r6, show qpAddr c = qpAddr ((c - 1 - 0) + 1) by congr 1; omega, qpAddr_sub8])
          (by rw [reg_pc, x8_0])
          (by rw [reg_pc, x9_0])
          (by rw [reg_pc, k0 .x4 (by decide) (by decide) (by decide), r4]; simp [colTermsW])
          (by rw [reg_pc, k0 .x15 (by decide) (by decide) (by decide), r15]; simp [colTermsW])
          (by
            rw [reg_pc, x12_0]; simp only [colTermsW, Nat.add_zero]
            rw [Nat.div_div_eq_div_mul, Nat.div_eq_of_lt hcW])
          (by intro x hx; rw [mem_pc, mem0, memQp x hx])
          (by intro x hx; rw [mem_pc, mem0, memP x (by omega)])
      have run := (run0.thenDo run1).thenDo run2
      rw [show 4 + 1 + 19 * m = 5 + 19 * m by ring] at run
      refine ⟨s2, _, run, p2, y4, y15, y12, ?_, ?_⟩
      · intro address; rw [mem2, mem_pc, mem0]
      · intro reg h3 h4 h5 h8 h11 h12 h13 h15
        rw [regs2 reg h3 h4 h5 h8 h11 h12 h13 h15, reg_pc, k0 reg h5 h8 h12]
  obtain ⟨s2, steps2, run2, pc2, x4_2, x15_2, x12_2, mem2, regs2⟩ := prefixRun
  set S := carry + colTermsW Dw qd c m with hS
  -- tail
  have x14_2 : s2.getReg .x14 = qAddr dest (2 * c) := by
    rw [regs2 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), r14]
  have x6_2 : s2.getReg .x6 = qpAddr c := by
    rw [regs2 .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), r6]
  have x7_2 : s2.getReg .x7 = inv := by
    rw [regs2 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), r7]
  have hdest : dest < 288 := by omega
  have n0 : s2.getReg .x6 ≠ pAddr 0 := by rw [x6_2]; exact (pAddr_ne_qp 0 c (by omega) (by omega)).symm
  have n1 : s2.getReg .x14 ≠ pAddr 0 := by
    rw [x14_2]; unfold pAddr; exact slot280_ne_dest dest _ 16 hd (by omega) (by omega)
  have n2 : s2.getReg .x14 + 8#64 ≠ pAddr 0 := by
    rw [x14_2, qAddr_add8]; unfold pAddr; exact slot280_ne_dest dest _ 16 hd (by omega) (by omega)
  obtain ⟨pc3, x4_3, x15_3, x14_3, x6_3, mem3, regs3⟩ := htailEnd_fields s2 pc2 n0 n1 n2
  have run3 := run_htail s2 dest c c hd (by omega) (by omega) pc2 x14_2 x6_2
  set s3 := htailEnd s2
  set q := (Rw c + W - S % W) % W * inv.toNat % W with hqdef
  have hrun : colRunW Dw E2 inv.toNat Rw (c + 1) = (Function.update qd c q, (S + q * Dw 0) / W) := rfl
  have D0mem : s2.getMem (pAddr 0) = BitVec.ofNat 64 (Dw 0) := by rw [mem2, memP 0 (by omega)]
  set G := state.getMem (qAddr dest (2 * c + 1))
  obtain ⟨_, eQ, eLo, eHi, e4, e15⟩ := tail_arith S r0 (Dw 0) G inv hr0 (hD 0) hinv
    (htR s2) (htQ s2) (htH s2 (s2.getMem (pAddr 0))) (Rw c) q
    (by unfold htR; rw [x14_2, mem2, memLo, qAddr_add8, mem2])
    hRw hqdef
    (by unfold htQ; rw [x4_2, x7_2])
    (by unfold htH; rw [x4_2, D0mem])
  have qOut : (colRunW Dw E2 inv.toNat Rw (c + 1)).1 c = q := by rw [hrun]; simp
  have carryOut : (colRunW Dw E2 inv.toNat Rw (c + 1)).2 = (S + q * Dw 0) / W := by rw [hrun]
  -- the loop control
  have x9_3 : s3.getReg .x9 = pAddr (m + 1) := by
    rw [regs3 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      regs2 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), r9]
  have x10_3 : s3.getReg .x10 = pAddr E2 := by
    rw [regs3 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      regs2 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), r10]
  have final : ∀ (s4 : State) (steps4 cycles4 : Nat), Runs Program.image s3 s4 steps4 cycles4 → cycles4 ≤ 2 →
      s4.pc = BitVec.ofNat 64 (4096 + 4 * 3275) →
      s4.getReg .x9 = pAddr (min (c + 1) (E2 - 1) + 1) →
      (∀ address, s4.getMem address = s3.getMem address) →
      (∀ reg, reg ≠ .x9 → s4.getReg reg = s3.getReg reg) →
      ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
        cycles ≤ 35 + 19 * min c (E2 - 1) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 3275) ∧
        finish.getReg .x14 = qAddr dest (2 * (c + 1)) ∧
        finish.getReg .x6 = qpAddr (c + 1) ∧
        finish.getReg .x9 = pAddr (min (c + 1) (E2 - 1) + 1) ∧
        finish.getReg .x4 = BitVec.ofNat 64 (colRunW Dw E2 inv.toNat Rw (c + 1)).2 ∧
        finish.getReg .x15 = BitVec.ofNat 64 ((colRunW Dw E2 inv.toNat Rw (c + 1)).2 / W) ∧
        finish.getMem (qpAddr c) = BitVec.ofNat 64 ((colRunW Dw E2 inv.toNat Rw (c + 1)).1 c) ∧
        finish.getMem (qAddr dest (2 * c)) = BitVec.ofNat 64 ((colRunW Dw E2 inv.toNat Rw (c + 1)).1 c % B) ∧
        finish.getMem (qAddr dest (2 * c + 1)) =
          BitVec.ofNat 64 ((colRunW Dw E2 inv.toNat Rw (c + 1)).1 c / B) ∧
        (∀ address, address ≠ qpAddr c → address ≠ qAddr dest (2 * c) → address ≠ qAddr dest (2 * c + 1) →
          finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x11 →
          reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → finish.getReg reg = state.getReg reg) := by
    intro s4 steps4 cycles4 run4 cb4 pc4 x9_4 mem4 regs4
    have ne1 : qAddr dest (2 * c) + 8#64 ≠ qAddr dest (2 * c) := by
      rw [qAddr_add8]; exact qAddr_ne dest _ _ hdest (by omega) (by omega) (by omega)
    have ne2 : qpAddr c ≠ qAddr dest (2 * c) + 8#64 := by
      rw [qAddr_add8]; unfold qpAddr; exact (slot280_ne_dest dest _ _ hd (by omega) (by omega)).symm
    have ne3 : qpAddr c ≠ qAddr dest (2 * c) := by
      unfold qpAddr; exact (slot280_ne_dest dest _ _ hd (by omega) (by omega)).symm
    refine ⟨s4, _, _, ((run2.thenDo run3).thenDo run4), by omega, pc4, ?_, ?_, x9_4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [regs4 .x14 (by decide), x14_3, x14_2, qAddr_add16]; congr 1
    · rw [regs4 .x6 (by decide), x6_3, x6_2, qpAddr_add8]
    · rw [regs4 .x4 (by decide), x4_3, x15_2, carryOut, e4]
    · rw [regs4 .x15 (by decide), x15_3, x12_2, x15_2, carryOut, e15]
    · rw [mem4, mem3, x14_2, x6_2, if_neg ne2, if_neg ne3, if_pos rfl, qOut, eQ]
    · rw [mem4, mem3, x14_2, x6_2, if_neg (Ne.symm ne1), if_pos rfl, qOut, eLo]
    · rw [mem4, mem3, x14_2, x6_2, qAddr_add8, if_pos rfl, qOut, eHi]
    · intro address h1 h2 h3
      rw [mem4, mem3, x14_2, x6_2, qAddr_add8, if_neg h3, if_neg h2, if_neg h1, mem2]
    · intro reg h3 h4 h5 h6 h8 h9 h11 h12 h13 h14 h15
      rw [regs4 reg h9, regs3 reg h3 h4 h6 h11 h13 h14 h15, regs2 reg h3 h4 h5 h8 h11 h12 h13 h15]
  by_cases full : m + 1 = E2
  · -- the divisor window is complete: x9 stays
    have same : s3.getReg .x9 = s3.getReg .x10 := by rw [x9_3, x10_3, full]
    have run4 := run_beq_taken s3 3273 .x9 .x10 _ pc3 (by decide) rfl same
    exact final _ _ _ run4 (le_refl _ |>.trans (by norm_num)) (by show s3.pc + signExtend13 8 = _; rw [pc3]; decide)
      (by rw [reg_pc, x9_3]; congr 1; omega) (fun _ => by rw [mem_pc]) (fun reg _ => by rw [reg_pc])
  · have different : s3.getReg .x9 ≠ s3.getReg .x10 := by
      rw [x9_3, x10_3]; exact pAddr_ne _ _ (by omega) (by omega) full
    have run4 := run_beq_fall s3 3273 .x9 .x10 _ pc3 (by decide) rfl different
    let s4 := s3.setPC (BitVec.ofNat 64 (4096 + 4 * (3273 + 1)))
    have run5 := run_addi_one s4 3274 .x9 .x9 8 rfl (by decide) rfl
    obtain ⟨pc5, x9_5, mem5, regs5⟩ := addi9_fields s4
    exact final _ _ _ (run4.thenDo run5) (le_refl _)
      (by rw [pc5]; show BitVec.ofNat 64 (4096 + 4 * (3273 + 1)) + 4 = _; decide)
      (by rw [x9_5, reg_pc, x9_3, pAddr_add8]; congr 1; omega)
      (fun a => by rw [mem5, mem_pc]) (fun reg h => by rw [regs5 reg h, reg_pc])

end HermiteSVP.RiscvCandidate.ExactDiv
