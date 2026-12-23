import Submission.Case

namespace HermiteSVP.Unrolled

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

section Run

variable {n mi mo : Nat} {input : Nat → Nat → Word} {regions : MemoryRegions}

/-- Largest `k` for each flat layout. -/
def flatMax (i : Nat) : Nat := [144, 188, 400, 444, 656, 700, 912, 942].getD i 0

theorem flat_facts : ∀ i < 8, 5 + (2 * i + 1) ≤ flatStart i ∧ flatStart i ≤ 1000 ∧
    flatKey i < 1000 ∧ 0 < flatInput i ∧ flatInput i < flatOutput i ∧ flatInput i ≤ 5 ∧
    flatOutput i ≤ 9 := by decide

theorem flat_distinct : ∀ i < 8, ∀ j < i, flatKey j ≠ flatKey i := by decide

theorem flat_miss_big : ∀ j < 8, flatKey j ≠ 16 * 5 + 9 := by decide

theorem flat_cost : ∀ i < 8,
    6 + (2 * i + 2) + (1 + (rowLen (flatInput i) (flatOutput i) + 2) * flatMax i + 2) ≤ 16671 := by
  decide

/-- The prologue: input pointer, row stride and dispatch key. -/
theorem prologue_run {s : State}
    (pc : s.pc = word (4096 + 4 * 0))
    (x10 : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (x12 : s.getReg .x12 = word n) (x13 : s.getReg .x13 = word mi)
    (x14 : s.getReg .x14 = word mo) :
    ∃ p, GuardedRuns regions image s p 5 6 ∧ p.pc = word (4096 + 4 * 5) ∧
      p.getReg .x5 = word (16 * mi + mo) ∧ p.getReg .x6 = word (8 * (n * mi)) ∧
      p.getReg .x10 = word (source n mi 0 0) ∧
      (∀ x, x ≠ .x5 → x ≠ .x6 → x ≠ .x10 → p.getReg x = s.getReg x) ∧
      (∀ a, p.getMem a = s.getMem a) := by
  have f0 : fetch image s = some (.base (.ADDI .x10 .x10 8)) := by
    have := fetch_at code_prologue (t := 0) (by omega) pc
    simpa [prologueInstr] using this
  obtain ⟨s1, run1, w1⟩ := addi_spec (regions := regions) (by decide) f0
  have pc1 : s1.pc = word (4096 + 4 * (0 + 1)) := by
    rw [w1.pc, pc, word_add_four]
  have f1 : fetch image s1 = some (.base (.MUL .x6 .x12 .x13)) := by
    have := fetch_at code_prologue (t := 1) (by omega) pc1
    simpa [prologueInstr] using this
  obtain ⟨s2, run2, w2⟩ := mul_spec (regions := regions) (by decide) f1
  have pc2 : s2.pc = word (4096 + 4 * (0 + 2)) := by
    rw [w2.pc, pc1, word_add_four]
  have f2 : fetch image s2 = some (.base (.SLLI .x6 .x6 3)) := by
    have := fetch_at code_prologue (t := 2) (by omega) pc2
    simpa [prologueInstr] using this
  obtain ⟨s3, run3, w3⟩ := slli_spec (regions := regions) (by decide) f2
  have pc3 : s3.pc = word (4096 + 4 * (0 + 3)) := by
    rw [w3.pc, pc2, word_add_four]
  have f3 : fetch image s3 = some (.base (.SLLI .x5 .x13 4)) := by
    have := fetch_at code_prologue (t := 3) (by omega) pc3
    simpa [prologueInstr] using this
  obtain ⟨s4, run4, w4⟩ := slli_spec (regions := regions) (by decide) f3
  have pc4 : s4.pc = word (4096 + 4 * (0 + 4)) := by
    rw [w4.pc, pc3, word_add_four]
  have f4 : fetch image s4 = some (.base (.ADD .x5 .x5 .x14)) := by
    have := fetch_at code_prologue (t := 4) (by omega) pc4
    simpa [prologueInstr] using this
  obtain ⟨s5, run5, w5⟩ := add_spec (regions := regions) (by decide) f4
  have h8 : signExtend12 8 = word 8 := signExtend12_ofNat 8 (by norm_num)
  have x10s1 : s1.getReg .x10 = word (source n mi 0 0) := by
    rw [w1.dest, x10, h8, word_add_word]
    unfold source; all_goals (congr 1 <;> omega)
  have x6s2 : s2.getReg .x6 = word (n * mi) := by
    rw [w2.dest, w1.other .x12 (by decide), w1.other .x13 (by decide), x12, x13, word_mul]
  have x6s3 : s3.getReg .x6 = word (8 * (n * mi)) := by
    rw [w3.dest, x6s2]; exact word_shl3 _
  have x5s4 : s4.getReg .x5 = word (16 * mi) := by
    rw [w4.dest, w3.other .x13 (by decide), w2.other .x13 (by decide),
      w1.other .x13 (by decide), x13]
    exact word_shl4 _
  have x5s5 : s5.getReg .x5 = word (16 * mi + mo) := by
    rw [w5.dest, x5s4, w4.other .x14 (by decide), w3.other .x14 (by decide),
      w2.other .x14 (by decide), w1.other .x14 (by decide), x14, word_add_word]
  refine ⟨s5, ?_, ?_, x5s5, ?_, ?_, ?_, ?_⟩
  · have h := ((((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5)
    exact h
  · rw [w5.pc, pc4, word_add_four]
  · rw [w5.other .x6 (by decide), w4.other .x6 (by decide), x6s3]
  · rw [w5.other .x10 (by decide), w4.other .x10 (by decide), w3.other .x10 (by decide),
      w2.other .x10 (by decide), x10s1]
  · intro x h5 h6 h10
    rw [w5.other x h5, w4.other x h5, w3.other x h6, w2.other x h6, w1.other x h10]
  · intro a
    rw [w5.mem a, w4.mem a, w3.mem a, w2.mem a, w1.mem a]

/-- Skip the first `i` dispatch entries, none of which has the right key. -/
theorem dispatch_walk {p : State} {key : Nat} (hkey : key < 1000)
    (pc : p.pc = word (4096 + 4 * 5)) (x5 : p.getReg .x5 = word key) :
    ∀ i, i ≤ 8 → (∀ j < i, flatKey j ≠ key) →
      ∃ d, GuardedRuns regions image p d (2 * i) (2 * i) ∧
        d.pc = word (4096 + 4 * (5 + 2 * i)) ∧
        (∀ x, x ≠ .x7 → d.getReg x = p.getReg x) ∧ (∀ a, d.getMem a = p.getMem a) := by
  intro i
  induction i with
  | zero =>
    intro _ _
    exact ⟨p, GuardedRuns.zero _ _ _, by simpa using pc, fun _ _ => rfl, fun _ => rfl⟩
  | succ i ih =>
    intro hi hmiss
    obtain ⟨d, run, pcd, frame, memd⟩ := ih (by omega) (fun j hj => hmiss j (by omega))
    have hi8 : i < 8 := by omega
    have facts := flat_facts i hi8
    have fA : fetch image d = some (.base (.ADDI .x7 .x0 (BitVec.ofNat 12 (flatKey i)))) := by
      have := fetch_at code_dispatch (t := 2 * i) (by omega) pcd
      have e : dispatchInstr (2 * i) =
          .base (.ADDI .x7 .x0 (BitVec.ofNat 12 (flatKey i))) := by
        have h1 : 2 * i % 2 = 0 := by omega
        have h2 : 2 * i / 2 = i := by omega
        simp only [dispatchInstr, if_pos h1, h2]
      rwa [e] at this
    obtain ⟨d1, run1, w1⟩ := addi_spec (by decide) fA
    have pc1 : d1.pc = word (4096 + 4 * (5 + (2 * i + 1))) := by
      rw [w1.pc, pcd, word_add_four]; all_goals (congr 1 <;> omega)
    have fB : fetch image d1 = some (.base (.BEQ .x5 .x7
        (BitVec.ofNat 13 (4 * (flatStart i - (5 + (2 * i + 1))))))) := by
      have := fetch_at code_dispatch (t := 2 * i + 1) (by omega) pc1
      have e : dispatchInstr (2 * i + 1) = .base (.BEQ .x5 .x7
          (BitVec.ofNat 13 (4 * (flatStart i - (5 + (2 * i + 1)))))) := by
        have h1 : ¬ (2 * i + 1) % 2 = 0 := by omega
        have h2 : (2 * i + 1) / 2 = i := by omega
        simp only [dispatchInstr, if_neg h1, h2]
      rwa [e] at this
    obtain ⟨d2, run2, pc2, reg2, mem2⟩ := beq_spec fB
    have x5d1 : d1.getReg .x5 = word key := by
      rw [w1.other .x5 (by decide), frame .x5 (by decide), x5]
    have x7d1 : d1.getReg .x7 = word (flatKey i) := by
      rw [w1.dest, signExtend12_ofNat _ (by omega)]
      show (0 : Word) + word (flatKey i) = _
      simp
    have ne : ¬ d1.getReg .x5 = d1.getReg .x7 := by
      rw [x5d1, x7d1]
      exact encoded_ne (by omega) (by omega) (fun h => hmiss i (by omega) h.symm)
    refine ⟨d2, ?_, ?_, ?_, ?_⟩
    · have h := (run.thenDo run1).thenDo run2
      rwa [show 2 * i + 1 + 1 = 2 * (i + 1) by omega] at h
    · rw [pc2, if_neg ne, pc1, word_add_four]; all_goals (congr 1 <;> omega)
    · intro x hx
      rw [reg2 x, w1.other x hx, frame x hx]
    · intro a
      rw [mem2 a, w1.mem a, memd a]

/-- Dispatch to the flat case `i`. -/
theorem dispatch_hit {p : State} (i : Nat) (hi : i < 8)
    (pc : p.pc = word (4096 + 4 * 5)) (x5 : p.getReg .x5 = word (flatKey i)) :
    ∃ d, GuardedRuns regions image p d (2 * i + 2) (2 * i + 2) ∧
      d.pc = word (4096 + 4 * flatStart i) ∧
      (∀ x, x ≠ .x7 → d.getReg x = p.getReg x) ∧ (∀ a, d.getMem a = p.getMem a) := by
  have facts := flat_facts i hi
  obtain ⟨d, run, pcd, frame, memd⟩ := dispatch_walk (by omega) pc x5 i (by omega)
    (fun j hj => flat_distinct i hi j hj)
  have fA : fetch image d = some (.base (.ADDI .x7 .x0 (BitVec.ofNat 12 (flatKey i)))) := by
    have := fetch_at code_dispatch (t := 2 * i) (by omega) pcd
    have e : dispatchInstr (2 * i) =
        .base (.ADDI .x7 .x0 (BitVec.ofNat 12 (flatKey i))) := by
      have h1 : 2 * i % 2 = 0 := by omega
      have h2 : 2 * i / 2 = i := by omega
      simp only [dispatchInstr, if_pos h1, h2]
    rwa [e] at this
  obtain ⟨d1, run1, w1⟩ := addi_spec (by decide) fA
  have pc1 : d1.pc = word (4096 + 4 * (5 + (2 * i + 1))) := by
    rw [w1.pc, pcd, word_add_four]; all_goals (congr 1 <;> omega)
  have fB : fetch image d1 = some (.base (.BEQ .x5 .x7
      (BitVec.ofNat 13 (4 * (flatStart i - (5 + (2 * i + 1))))))) := by
    have := fetch_at code_dispatch (t := 2 * i + 1) (by omega) pc1
    have e : dispatchInstr (2 * i + 1) = .base (.BEQ .x5 .x7
        (BitVec.ofNat 13 (4 * (flatStart i - (5 + (2 * i + 1)))))) := by
      have h1 : ¬ (2 * i + 1) % 2 = 0 := by omega
      have h2 : (2 * i + 1) / 2 = i := by omega
      simp only [dispatchInstr, if_neg h1, h2]
    rwa [e] at this
  obtain ⟨d2, run2, pc2, reg2, mem2⟩ := beq_spec fB
  have x5d1 : d1.getReg .x5 = word (flatKey i) := by
    rw [w1.other .x5 (by decide), frame .x5 (by decide), x5]
  have x7d1 : d1.getReg .x7 = word (flatKey i) := by
    rw [w1.dest, signExtend12_ofNat _ (by omega)]
    show (0 : Word) + word (flatKey i) = _
    simp
  have eq : d1.getReg .x5 = d1.getReg .x7 := by rw [x5d1, x7d1]
  refine ⟨d2, run.thenDo run1 |>.thenDo run2, ?_, ?_, ?_⟩
  · rw [pc2, if_pos eq, pc1, word_add_signExtend13 _ _ (by omega)]
    all_goals (congr 1 <;> omega)
  · intro x hx
    rw [reg2 x, w1.other x hx, frame x hx]
  · intro a
    rw [mem2 a, w1.mem a, memd a]

end Run

end HermiteSVP.Unrolled
