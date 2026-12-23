import Submission.Norm

/-!
# The scan step (indices 27–62)

Each trip decodes the counter `z < 243` into five base-3 digits `r, s, t, i, j`
(with `i` and `j` shifted into `{-1,0,1}`), skips the step unless `r, s, t < k`
and `s ≠ r` and `t ≠ r`, and otherwise compares `‖b_r + i·b_s + j·b_t‖²` against
`‖b_r‖²`, committing and restarting the scan when it is strictly smaller.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace HermiteSVP.Greedy

open Riscv RiscvCandidate RiscvZkvm.Rv64 HermiteSVP.Starter HermiteSVP.GreedyBits

attribute [local simp] MachineState.getReg_setReg_ne MachineState.getReg_setReg_eq

/-- Registers the scan step keeps across its whole body. -/
def Keep (rg : Reg) : Prop :=
  rg = .x6 ∨ rg = .x7 ∨ rg = .x9 ∨ rg = .x11 ∨ rg = .x12 ∨ rg = .x26 ∨ rg = .x28

theorem word_eq_val (n : Nat) : (word n : BitVec 64) = val (n : Int) := by simp

theorem remu3 {A : Nat} (hA : A < 2 ^ 63) :
    rv64_remu (word A) (word 3) = word (A % 3) := by
  rw [rv64_remu, if_neg (by decide)]
  exact umod_bridge hA (by omega)

theorem divu3 {A : Nat} (hA : A < 2 ^ 63) :
    rv64_divu (word A) (word 3) = word (A / 3) := by
  rw [rv64_divu, if_neg (by decide)]
  exact udiv_bridge hA (by omega)

/-- State at the head of a scan step. -/
structure AtScan (idx k ob : Nat) (M : Nat → Nat → Int) (z : Nat) (st : State) : Prop where
  pc : st.pc = word (4096 + 4 * idx)
  r6 : st.getReg .x6 = word ebase
  r7 : st.getReg .x7 = val (8 * (k : Int))
  r9 : st.getReg .x9 = val (8 : Int)
  r11 : st.getReg .x11 = word ob
  r12 : st.getReg .x12 = val (k : Int)
  r26 : st.getReg .x26 = word z
  r28 : st.getReg .x28 = word 3
  hz : z < 243
  mem : ∀ m c, m < k → c < k → st.getMem (word (entryAddr k m c)) = val (M m c)

/-- Base-3 digits of the counter, least significant first. -/
def digJ (z : Nat) : Nat := z % 3
def digI (z : Nat) : Nat := z / 3 % 3
def digT (z : Nat) : Nat := z / 3 / 3 % 3
def digS (z : Nat) : Nat := z / 3 / 3 / 3 % 3
def digR (z : Nat) : Nat := z / 3 / 3 / 3 / 3 % 3

/-- Indices 27–36: pull the five digits out of `x26`. -/
theorem decode_phase {k ob z : Nat} {regions : MemoryRegions}
    {M : Nat → Nat → Int} {st : State}
    (inv : AtScan 27 k ob M z st) :
    ∃ f : State, GuardedRuns regions image st f 10 37 ∧
      f.pc = word (4096 + 4 * 37) ∧
      (∀ rg, Keep rg → f.getReg rg = st.getReg rg) ∧
      f.getReg .x13 = word (digR z) ∧
      f.getReg .x14 = word (digS z) ∧
      f.getReg .x15 = word (digT z) ∧
      f.getReg .x16 = word (digI z) ∧
      f.getReg .x17 = word (digJ z) ∧
      (∀ a' : BitVec 64, f.getMem a' = st.getMem a') := by
  have hz := inv.hz
  set u1 : State := execInstrBr st (.ADD .x27 .x26 .x0) with hu1
  set u2 : State := execInstrBr u1 (.REMU .x17 .x27 .x28) with hu2
  set u3 : State := execInstrBr u2 (.DIVU .x27 .x27 .x28) with hu3
  set u4 : State := execInstrBr u3 (.REMU .x16 .x27 .x28) with hu4
  set u5 : State := execInstrBr u4 (.DIVU .x27 .x27 .x28) with hu5
  set u6 : State := execInstrBr u5 (.REMU .x15 .x27 .x28) with hu6
  set u7 : State := execInstrBr u6 (.DIVU .x27 .x27 .x28) with hu7
  set u8 : State := execInstrBr u7 (.REMU .x14 .x27 .x28) with hu8
  set u9 : State := execInstrBr u8 (.DIVU .x27 .x27 .x28) with hu9
  set u10 : State := execInstrBr u9 (.REMU .x13 .x27 .x28) with hu10
  have h1 : WroteReg st u1 .x27 (st.getReg .x26 + st.getReg .x0) := hu1
  have h2 : WroteReg u1 u2 .x17 (rv64_remu (u1.getReg .x27) (u1.getReg .x28)) := hu2
  have h3 : WroteReg u2 u3 .x27 (rv64_divu (u2.getReg .x27) (u2.getReg .x28)) := hu3
  have h4 : WroteReg u3 u4 .x16 (rv64_remu (u3.getReg .x27) (u3.getReg .x28)) := hu4
  have h5 : WroteReg u4 u5 .x27 (rv64_divu (u4.getReg .x27) (u4.getReg .x28)) := hu5
  have h6 : WroteReg u5 u6 .x15 (rv64_remu (u5.getReg .x27) (u5.getReg .x28)) := hu6
  have h7 : WroteReg u6 u7 .x27 (rv64_divu (u6.getReg .x27) (u6.getReg .x28)) := hu7
  have h8 : WroteReg u7 u8 .x14 (rv64_remu (u7.getReg .x27) (u7.getReg .x28)) := hu8
  have h9 : WroteReg u8 u9 .x27 (rv64_divu (u8.getReg .x27) (u8.getReg .x28)) := hu9
  have h10 : WroteReg u9 u10 .x13 (rv64_remu (u9.getReg .x27) (u9.getReg .x28)) := hu10
  have p1 : u1.pc = word (4096 + 4 * 28) := by rw [h1.pc, inv.pc]; rfl
  have p2 : u2.pc = word (4096 + 4 * 29) := by rw [h2.pc, p1]; rfl
  have p3 : u3.pc = word (4096 + 4 * 30) := by rw [h3.pc, p2]; rfl
  have p4 : u4.pc = word (4096 + 4 * 31) := by rw [h4.pc, p3]; rfl
  have p5 : u5.pc = word (4096 + 4 * 32) := by rw [h5.pc, p4]; rfl
  have p6 : u6.pc = word (4096 + 4 * 33) := by rw [h6.pc, p5]; rfl
  have p7 : u7.pc = word (4096 + 4 * 34) := by rw [h7.pc, p6]; rfl
  have p8 : u8.pc = word (4096 + 4 * 35) := by rw [h8.pc, p7]; rfl
  have p9 : u9.pc = word (4096 + 4 * 36) := by rw [h9.pc, p8]; rfl
  have p10 : u10.pc = word (4096 + 4 * 37) := by rw [h10.pc, p9]; rfl
  -- the constants survive every write
  have k1 : ∀ rg, Keep rg → u1.getReg rg = st.getReg rg := by
    intro rg hrg
    rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact h1.ne (by decide)
  have k2 : ∀ rg, Keep rg → u2.getReg rg = st.getReg rg := by
    intro rg hrg
    rw [show u2.getReg rg = u1.getReg rg from
      (by rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h2.ne (by decide))]
    exact k1 rg hrg
  have k3 : ∀ rg, Keep rg → u3.getReg rg = st.getReg rg := by
    intro rg hrg
    rw [show u3.getReg rg = u2.getReg rg from
      (by rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h3.ne (by decide))]
    exact k2 rg hrg
  have k4 : ∀ rg, Keep rg → u4.getReg rg = st.getReg rg := by
    intro rg hrg
    rw [show u4.getReg rg = u3.getReg rg from
      (by rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h4.ne (by decide))]
    exact k3 rg hrg
  have k5 : ∀ rg, Keep rg → u5.getReg rg = st.getReg rg := by
    intro rg hrg
    rw [show u5.getReg rg = u4.getReg rg from
      (by rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h5.ne (by decide))]
    exact k4 rg hrg
  have k6 : ∀ rg, Keep rg → u6.getReg rg = st.getReg rg := by
    intro rg hrg
    rw [show u6.getReg rg = u5.getReg rg from
      (by rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h6.ne (by decide))]
    exact k5 rg hrg
  have k7 : ∀ rg, Keep rg → u7.getReg rg = st.getReg rg := by
    intro rg hrg
    rw [show u7.getReg rg = u6.getReg rg from
      (by rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h7.ne (by decide))]
    exact k6 rg hrg
  have k8 : ∀ rg, Keep rg → u8.getReg rg = st.getReg rg := by
    intro rg hrg
    rw [show u8.getReg rg = u7.getReg rg from
      (by rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h8.ne (by decide))]
    exact k7 rg hrg
  have k9 : ∀ rg, Keep rg → u9.getReg rg = st.getReg rg := by
    intro rg hrg
    rw [show u9.getReg rg = u8.getReg rg from
      (by rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h9.ne (by decide))]
    exact k8 rg hrg
  have k10 : ∀ rg, Keep rg → u10.getReg rg = st.getReg rg := by
    intro rg hrg
    rw [show u10.getReg rg = u9.getReg rg from
      (by rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h10.ne (by decide))]
    exact k9 rg hrg
  -- the quotient register
  have q1 : u1.getReg .x27 = word z := by
    rw [h1.eq (by decide), inv.r26, show st.getReg .x0 = 0 from rfl]; simp
  have c28_1 : u1.getReg .x28 = word 3 := (k1 .x28 (by tauto)).trans inv.r28
  have d2 : u2.getReg .x17 = word (digJ z) := by
    rw [h2.eq (by decide), q1, c28_1, remu3 (by omega)]; rfl
  have q2 : u2.getReg .x27 = word z := by rw [h2.ne (by decide), q1]
  have c28_2 : u2.getReg .x28 = word 3 := (k2 .x28 (by tauto)).trans inv.r28
  have q3 : u3.getReg .x27 = word (z / 3) := by
    rw [h3.eq (by decide), q2, c28_2, divu3 (by omega)]
  have c28_3 : u3.getReg .x28 = word 3 := (k3 .x28 (by tauto)).trans inv.r28
  have d4 : u4.getReg .x16 = word (digI z) := by
    rw [h4.eq (by decide), q3, c28_3, remu3 (by omega)]; rfl
  have q4 : u4.getReg .x27 = word (z / 3) := by rw [h4.ne (by decide), q3]
  have c28_4 : u4.getReg .x28 = word 3 := (k4 .x28 (by tauto)).trans inv.r28
  have q5 : u5.getReg .x27 = word (z / 3 / 3) := by
    rw [h5.eq (by decide), q4, c28_4, divu3 (by omega)]
  have c28_5 : u5.getReg .x28 = word 3 := (k5 .x28 (by tauto)).trans inv.r28
  have d6 : u6.getReg .x15 = word (digT z) := by
    rw [h6.eq (by decide), q5, c28_5, remu3 (by omega)]; rfl
  have q6 : u6.getReg .x27 = word (z / 3 / 3) := by rw [h6.ne (by decide), q5]
  have c28_6 : u6.getReg .x28 = word 3 := (k6 .x28 (by tauto)).trans inv.r28
  have q7 : u7.getReg .x27 = word (z / 3 / 3 / 3) := by
    rw [h7.eq (by decide), q6, c28_6, divu3 (by omega)]
  have c28_7 : u7.getReg .x28 = word 3 := (k7 .x28 (by tauto)).trans inv.r28
  have d8 : u8.getReg .x14 = word (digS z) := by
    rw [h8.eq (by decide), q7, c28_7, remu3 (by omega)]; rfl
  have q8 : u8.getReg .x27 = word (z / 3 / 3 / 3) := by rw [h8.ne (by decide), q7]
  have c28_8 : u8.getReg .x28 = word 3 := (k8 .x28 (by tauto)).trans inv.r28
  have q9 : u9.getReg .x27 = word (z / 3 / 3 / 3 / 3) := by
    rw [h9.eq (by decide), q8, c28_8, divu3 (by omega)]
  have c28_9 : u9.getReg .x28 = word 3 := (k9 .x28 (by tauto)).trans inv.r28
  have d10 : u10.getReg .x13 = word (digR z) := by
    rw [h10.eq (by decide), q9, c28_9, remu3 (by omega)]; rfl
  refine ⟨u10, ?_, p10, k10, d10, ?_, ?_, ?_, ?_, ?_⟩
  · have g1 : GuardedRuns regions image st u1 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image st 27 (.base (.ADD .x27 .x26 .x0))
        (by decide) inv.pc rfl) rfl rfl
    have g2 : GuardedRuns regions image u1 u2 1 4 :=
      GuardedRuns.ordinary (fetch_of_code image u1 28 (.base (.REMU .x17 .x27 .x28))
        (by decide) p1 rfl) rfl rfl
    have g3 : GuardedRuns regions image u2 u3 1 4 :=
      GuardedRuns.ordinary (fetch_of_code image u2 29 (.base (.DIVU .x27 .x27 .x28))
        (by decide) p2 rfl) rfl rfl
    have g4 : GuardedRuns regions image u3 u4 1 4 :=
      GuardedRuns.ordinary (fetch_of_code image u3 30 (.base (.REMU .x16 .x27 .x28))
        (by decide) p3 rfl) rfl rfl
    have g5 : GuardedRuns regions image u4 u5 1 4 :=
      GuardedRuns.ordinary (fetch_of_code image u4 31 (.base (.DIVU .x27 .x27 .x28))
        (by decide) p4 rfl) rfl rfl
    have g6 : GuardedRuns regions image u5 u6 1 4 :=
      GuardedRuns.ordinary (fetch_of_code image u5 32 (.base (.REMU .x15 .x27 .x28))
        (by decide) p5 rfl) rfl rfl
    have g7 : GuardedRuns regions image u6 u7 1 4 :=
      GuardedRuns.ordinary (fetch_of_code image u6 33 (.base (.DIVU .x27 .x27 .x28))
        (by decide) p6 rfl) rfl rfl
    have g8 : GuardedRuns regions image u7 u8 1 4 :=
      GuardedRuns.ordinary (fetch_of_code image u7 34 (.base (.REMU .x14 .x27 .x28))
        (by decide) p7 rfl) rfl rfl
    have g9 : GuardedRuns regions image u8 u9 1 4 :=
      GuardedRuns.ordinary (fetch_of_code image u8 35 (.base (.DIVU .x27 .x27 .x28))
        (by decide) p8 rfl) rfl rfl
    have g10 : GuardedRuns regions image u9 u10 1 4 :=
      GuardedRuns.ordinary (fetch_of_code image u9 36 (.base (.REMU .x13 .x27 .x28))
        (by decide) p9 rfl) rfl rfl
    have := g1.thenDo (g2.thenDo (g3.thenDo (g4.thenDo (g5.thenDo
      (g6.thenDo (g7.thenDo (g8.thenDo (g9.thenDo g10))))))))
    simpa using this
  · rw [h10.ne (by decide), h9.ne (by decide), d8]
  · rw [h10.ne (by decide), h9.ne (by decide), h8.ne (by decide), h7.ne (by decide), d6]
  · rw [h10.ne (by decide), h9.ne (by decide), h8.ne (by decide), h7.ne (by decide),
      h6.ne (by decide), h5.ne (by decide), d4]
  · rw [h10.ne (by decide), h9.ne (by decide), h8.ne (by decide), h7.ne (by decide),
      h6.ne (by decide), h5.ne (by decide), h4.ne (by decide), h3.ne (by decide), d2]
  · intro a'
    rw [h10.mem, h9.mem, h8.mem, h7.mem, h6.mem, h5.mem, h4.mem, h3.mem, h2.mem, h1.mem]

theorem pow62 : ((2 : Int) ^ 62) = 4611686018427387904 := by norm_num
theorem pow64 : ((2 : Nat) ^ 64) = 18446744073709551616 := by norm_num

/-- A signed `BGE` between a small natural and a small count. -/
theorem bge_step {regions : MemoryRegions} {st : State} {off : BitVec 13} {ra rb : Reg}
    {A B : Nat} (hA : st.getReg ra = word A) (hB : st.getReg rb = val (B : Int))
    (hA3 : A < 4611686018427387904) (hB3 : B < 4611686018427387904)
    (hfetch : fetch image st = some (.base (.BGE ra rb off))) :
    ∃ f : State, GuardedRuns regions image st f 1 1 ∧
      (∀ rg, f.getReg rg = st.getReg rg) ∧
      (∀ a' : BitVec 64, f.getMem a' = st.getMem a') ∧
      f.pc = (if A < B then st.pc + 4 else st.pc + signExtend13 off) := by
  have hcmp : BitVec.slt (st.getReg ra) (st.getReg rb) = decide ((A : Int) < (B : Int)) := by
    rw [hA, word_eq_val, hB]
    exact slt_bridge (by rw [pow62]; omega) (by rw [pow62]; omega)
      (by rw [pow62]; omega) (by rw [pow62]; omega)
  refine ⟨execInstrBr st (.BGE ra rb off), GuardedRuns.ordinary hfetch rfl rfl, ?_, ?_, ?_⟩
  · intro rg
    by_cases hlt : A < B
    · have ht : BitVec.slt (st.getReg ra) (st.getReg rb) = true := by
        rw [hcmp]; simpa using (by exact_mod_cast hlt : (A : Int) < (B : Int))
      rw [show execInstrBr st (.BGE ra rb off) = st.setPC (st.pc + 4) by
        show (if ¬ BitVec.slt (st.getReg ra) (st.getReg rb) = true then _ else _) = _
        rw [if_neg (by simp [ht])]]
      simp
    · have hf : ¬ (BitVec.slt (st.getReg ra) (st.getReg rb) = true) := by
        rw [hcmp]; simp only [decide_eq_true_eq, not_lt]
        exact_mod_cast (by omega : B ≤ A)
      rw [show execInstrBr st (.BGE ra rb off) = st.setPC (st.pc + signExtend13 off) by
        show (if ¬ BitVec.slt (st.getReg ra) (st.getReg rb) = true then _ else _) = _
        rw [if_pos hf]]
      simp
  · intro a'
    by_cases hlt : A < B
    · have ht : BitVec.slt (st.getReg ra) (st.getReg rb) = true := by
        rw [hcmp]; simpa using (by exact_mod_cast hlt : (A : Int) < (B : Int))
      rw [show execInstrBr st (.BGE ra rb off) = st.setPC (st.pc + 4) by
        show (if ¬ BitVec.slt (st.getReg ra) (st.getReg rb) = true then _ else _) = _
        rw [if_neg (by simp [ht])]]
      simp
    · have hf : ¬ (BitVec.slt (st.getReg ra) (st.getReg rb) = true) := by
        rw [hcmp]; simp only [decide_eq_true_eq, not_lt]
        exact_mod_cast (by omega : B ≤ A)
      rw [show execInstrBr st (.BGE ra rb off) = st.setPC (st.pc + signExtend13 off) by
        show (if ¬ BitVec.slt (st.getReg ra) (st.getReg rb) = true then _ else _) = _
        rw [if_pos hf]]
      simp
  · by_cases hlt : A < B
    · have ht : BitVec.slt (st.getReg ra) (st.getReg rb) = true := by
        rw [hcmp]; simpa using (by exact_mod_cast hlt : (A : Int) < (B : Int))
      rw [show execInstrBr st (.BGE ra rb off) = st.setPC (st.pc + 4) by
        show (if ¬ BitVec.slt (st.getReg ra) (st.getReg rb) = true then _ else _) = _
        rw [if_neg (by simp [ht])], if_pos hlt]
      rfl
    · have hf : ¬ (BitVec.slt (st.getReg ra) (st.getReg rb) = true) := by
        rw [hcmp]; simp only [decide_eq_true_eq, not_lt]
        exact_mod_cast (by omega : B ≤ A)
      rw [show execInstrBr st (.BGE ra rb off) = st.setPC (st.pc + signExtend13 off) by
        show (if ¬ BitVec.slt (st.getReg ra) (st.getReg rb) = true then _ else _) = _
        rw [if_pos hf], if_neg hlt]
      rfl

/-- A `BEQ` between two small naturals. -/
theorem beq_step {regions : MemoryRegions} {st : State} {off : BitVec 13} {ra rb : Reg}
    {A B : Nat} (hA : st.getReg ra = word A) (hB : st.getReg rb = word B)
    (hA3 : A < 4611686018427387904) (hB3 : B < 4611686018427387904)
    (hfetch : fetch image st = some (.base (.BEQ ra rb off))) :
    ∃ f : State, GuardedRuns regions image st f 1 1 ∧
      (∀ rg, f.getReg rg = st.getReg rg) ∧
      (∀ a' : BitVec 64, f.getMem a' = st.getMem a') ∧
      f.pc = (if A = B then st.pc + signExtend13 off else st.pc + 4) := by
  refine ⟨execInstrBr st (.BEQ ra rb off), GuardedRuns.ordinary hfetch rfl rfl, ?_, ?_, ?_⟩
  all_goals {
    by_cases heq : A = B
    · have ht : (st.getReg ra == st.getReg rb) = true := by
        rw [hA, hB, heq]; simp
      rw [show execInstrBr st (.BEQ ra rb off) = st.setPC (st.pc + signExtend13 off) by
        show (if (st.getReg ra == st.getReg rb) = true then _ else _) = _
        rw [if_pos ht]]
      first
        | (rw [if_pos heq]; rfl)
        | (intro x; simp)
    · have hf : ¬ ((st.getReg ra == st.getReg rb) = true) := by
        rw [hA, hB]
        simpa using ofNat_ne_ofNat (by rw [pow64]; omega) (by rw [pow64]; omega) heq
      rw [show execInstrBr st (.BEQ ra rb off) = st.setPC (st.pc + 4) by
        show (if (st.getReg ra == st.getReg rb) = true then _ else _) = _
        rw [if_neg hf]]
      first
        | (rw [if_neg heq]; rfl)
        | (intro x; simp)
  }

theorem digJ_lt (z : Nat) : digJ z < 3 := Nat.mod_lt _ (by omega)
theorem digI_lt (z : Nat) : digI z < 3 := Nat.mod_lt _ (by omega)
theorem digT_lt (z : Nat) : digT z < 3 := Nat.mod_lt _ (by omega)
theorem digS_lt (z : Nat) : digS z < 3 := Nat.mod_lt _ (by omega)
theorem digR_lt (z : Nat) : digR z < 3 := Nat.mod_lt _ (by omega)

theorem addi_minus_one (d : Nat) :
    (word d + signExtend12 (-1) : BitVec 64) = val ((d : Int) - 1) := by
  rw [word_eq_val, show (signExtend12 (-1) : BitVec 64) = val (-1) by decide,
    ← BitVec.ofInt_add]
  congr 1

/-- A scan step does real work only at an admissible digit tuple. -/
def Valid (k z : Nat) : Prop :=
  digR z < k ∧ digS z < k ∧ digT z < k ∧ digS z ≠ digR z ∧ digT z ≠ digR z

instance (k z : Nat) : Decidable (Valid k z) := by unfold Valid; infer_instance

/-- Indices 37–43: shift `i` and `j` into `{-1,0,1}` and apply the five filters. -/
theorem filter_phase {k z : Nat} {regions : MemoryRegions} {st : State}
    (hk : k ≤ 3)
    (hpc : st.pc = word (4096 + 4 * 37))
    (h12 : st.getReg .x12 = val (k : Int))
    (h13 : st.getReg .x13 = word (digR z))
    (h14 : st.getReg .x14 = word (digS z))
    (h15 : st.getReg .x15 = word (digT z))
    (h16 : st.getReg .x16 = word (digI z))
    (h17 : st.getReg .x17 = word (digJ z)) :
    ∃ f : State, RunsWithin regions image st f 7 7 ∧
      (∀ rg, Keep rg → f.getReg rg = st.getReg rg) ∧
      (∀ a' : BitVec 64, f.getMem a' = st.getMem a') ∧
      f.pc = word (4096 + 4 * (if Valid k z then 44 else 63)) ∧
      f.getReg .x12 = val (k : Int) ∧
      f.getReg .x13 = word (digR z) ∧ f.getReg .x14 = word (digS z) ∧
      f.getReg .x15 = word (digT z) ∧ f.getReg .x16 = val ((digI z : Int) - 1) ∧
      f.getReg .x17 = val ((digJ z : Int) - 1) := by
  have bR := digR_lt z
  have bS := digS_lt z
  have bT := digT_lt z
  set e1 : State := execInstrBr st (.ADDI .x16 .x16 (-1)) with he1
  set e2 : State := execInstrBr e1 (.ADDI .x17 .x17 (-1)) with he2
  have c1 : WroteReg st e1 .x16 (st.getReg .x16 + signExtend12 (-1)) := he1
  have c2 : WroteReg e1 e2 .x17 (e1.getReg .x17 + signExtend12 (-1)) := he2
  have o1 : e1.pc = word (4096 + 4 * 38) := by rw [c1.pc, hpc]; rfl
  have o2 : e2.pc = word (4096 + 4 * 39) := by rw [c2.pc, o1]; rfl
  have d16 : e2.getReg .x16 = val ((digI z : Int) - 1) := by
    rw [c2.ne (by decide), c1.eq (by decide), h16, addi_minus_one]
  have d17 : e2.getReg .x17 = val ((digJ z : Int) - 1) := by
    rw [c2.eq (by decide), c1.ne (by decide), h17, addi_minus_one]
  have d12 : e2.getReg .x12 = val (k : Int) := by
    rw [c2.ne (by decide), c1.ne (by decide), h12]
  have d13 : e2.getReg .x13 = word (digR z) := by
    rw [c2.ne (by decide), c1.ne (by decide), h13]
  have d14 : e2.getReg .x14 = word (digS z) := by
    rw [c2.ne (by decide), c1.ne (by decide), h14]
  have d15 : e2.getReg .x15 = word (digT z) := by
    rw [c2.ne (by decide), c1.ne (by decide), h15]
  have dkeep : ∀ rg, Keep rg → e2.getReg rg = st.getReg rg := by
    intro rg hrg
    rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [c2.ne (by decide), c1.ne (by decide)]
  have dmem : ∀ a' : BitVec 64, e2.getMem a' = st.getMem a' := by
    intro a'; rw [c2.mem, c1.mem]
  have gpre : RunsWithin regions image st e2 2 2 := by
    have t1 : GuardedRuns regions image st e1 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image st 37 (.base (.ADDI .x16 .x16 (-1)))
        (by decide) hpc rfl) rfl rfl
    have t2 : GuardedRuns regions image e1 e2 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image e1 38 (.base (.ADDI .x17 .x17 (-1)))
        (by decide) o1 rfl) rfl rfl
    exact RunsWithin.of (t1.thenDo t2) (by omega) (by omega)
  -- filter 1: r < k
  obtain ⟨f1, g1, pr1, pm1, q1⟩ :=
    bge_step (regions := regions) (A := digR z) (B := k) d13 d12
      (by omega) (by omega)
      (fetch_of_code image e2 39 (.base (.BGE .x13 .x12 96)) (by decide) o2 rfl)
  by_cases hr : digR z < k
  · rw [if_pos hr, o2] at q1
    have q1' : f1.pc = word (4096 + 4 * 40) := by rw [q1]; rfl
    have e13 : f1.getReg .x13 = word (digR z) := by rw [pr1, d13]
    have e14 : f1.getReg .x14 = word (digS z) := by rw [pr1, d14]
    have e15 : f1.getReg .x15 = word (digT z) := by rw [pr1, d15]
    have e12 : f1.getReg .x12 = val (k : Int) := by rw [pr1, d12]
    obtain ⟨f2, g2, pr2, pm2, q2⟩ :=
      bge_step (regions := regions) (A := digS z) (B := k) e14 e12
        (by omega) (by omega)
        (fetch_of_code image f1 40 (.base (.BGE .x14 .x12 92)) (by decide) q1' rfl)
    by_cases hs : digS z < k
    · rw [if_pos hs, q1'] at q2
      have q2' : f2.pc = word (4096 + 4 * 41) := by rw [q2]; rfl
      have e13b : f2.getReg .x13 = word (digR z) := by rw [pr2, e13]
      have e15b : f2.getReg .x15 = word (digT z) := by rw [pr2, e15]
      have e12b : f2.getReg .x12 = val (k : Int) := by rw [pr2, e12]
      have e14b : f2.getReg .x14 = word (digS z) := by rw [pr2, e14]
      obtain ⟨f3, g3, pr3, pm3, q3⟩ :=
        bge_step (regions := regions) (A := digT z) (B := k) e15b e12b
          (by omega) (by omega)
          (fetch_of_code image f2 41 (.base (.BGE .x15 .x12 88)) (by decide) q2' rfl)
      by_cases ht : digT z < k
      · rw [if_pos ht, q2'] at q3
        have q3' : f3.pc = word (4096 + 4 * 42) := by rw [q3]; rfl
        have e13c : f3.getReg .x13 = word (digR z) := by rw [pr3, e13b]
        have e14c : f3.getReg .x14 = word (digS z) := by rw [pr3, e14b]
        have e15c : f3.getReg .x15 = word (digT z) := by rw [pr3, e15b]
        have e12c : f3.getReg .x12 = val (k : Int) := by rw [pr3, e12b]
        obtain ⟨f4, g4, pr4, pm4, q4⟩ :=
          beq_step (regions := regions) (A := digS z) (B := digR z) e14c e13c
            (by omega) (by omega)
            (fetch_of_code image f3 42 (.base (.BEQ .x14 .x13 84)) (by decide) q3' rfl)
        by_cases hsr : digS z = digR z
        · rw [if_pos hsr, q3'] at q4
          refine ⟨f4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact ((((gpre.trans (RunsWithin.of g1 le_rfl le_rfl)).trans
              (RunsWithin.of g2 le_rfl le_rfl)).trans
              (RunsWithin.of g3 le_rfl le_rfl)).trans
              (RunsWithin.of g4 le_rfl le_rfl)).mono (by omega) (by omega)
          · intro rg hrg; rw [pr4, pr3, pr2, pr1]; exact dkeep rg hrg
          · intro a'; rw [pm4, pm3, pm2, pm1]; exact dmem a'
          · rw [q4, if_neg (by rintro ⟨-, -, -, h, -⟩; exact h hsr)]; rfl
          · rw [pr4, e12c]
          · rw [pr4, e13c]
          · rw [pr4, e14c]
          · rw [pr4, e15c]
          · rw [pr4, pr3, pr2, pr1, d16]
          · rw [pr4, pr3, pr2, pr1, d17]
        · rw [if_neg hsr, q3'] at q4
          have q4' : f4.pc = word (4096 + 4 * 43) := by rw [q4]; rfl
          have e13d : f4.getReg .x13 = word (digR z) := by rw [pr4, e13c]
          have e14d : f4.getReg .x14 = word (digS z) := by rw [pr4, e14c]
          have e15d : f4.getReg .x15 = word (digT z) := by rw [pr4, e15c]
          have e12d : f4.getReg .x12 = val (k : Int) := by rw [pr4, e12c]
          obtain ⟨f5, g5, pr5, pm5, q5⟩ :=
            beq_step (regions := regions) (A := digT z) (B := digR z) e15d e13d
              (by omega) (by omega)
              (fetch_of_code image f4 43 (.base (.BEQ .x15 .x13 80)) (by decide) q4' rfl)
          have gall : RunsWithin regions image st f5 7 7 :=
            (((((gpre.trans (RunsWithin.of g1 le_rfl le_rfl)).trans
              (RunsWithin.of g2 le_rfl le_rfl)).trans
              (RunsWithin.of g3 le_rfl le_rfl)).trans
              (RunsWithin.of g4 le_rfl le_rfl)).trans
              (RunsWithin.of g5 le_rfl le_rfl)).mono (by omega) (by omega)
          refine ⟨f5, gall, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro rg hrg; rw [pr5, pr4, pr3, pr2, pr1]; exact dkeep rg hrg
          · intro a'; rw [pm5, pm4, pm3, pm2, pm1]; exact dmem a'
          · by_cases htr : digT z = digR z
            · rw [q5, if_pos htr, q4',
                if_neg (by rintro ⟨-, -, -, -, h⟩; exact h htr)]
              rfl
            · rw [q5, if_neg htr, q4', if_pos ⟨hr, hs, ht, hsr, htr⟩]
              rfl
          · rw [pr5, e12d]
          · rw [pr5, e13d]
          · rw [pr5, e14d]
          · rw [pr5, e15d]
          · rw [pr5, pr4, pr3, pr2, pr1, d16]
          · rw [pr5, pr4, pr3, pr2, pr1, d17]
      · rw [if_neg ht, q2'] at q3
        refine ⟨f3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact (((gpre.trans (RunsWithin.of g1 le_rfl le_rfl)).trans
            (RunsWithin.of g2 le_rfl le_rfl)).trans
            (RunsWithin.of g3 le_rfl le_rfl)).mono (by omega) (by omega)
        · intro rg hrg; rw [pr3, pr2, pr1]; exact dkeep rg hrg
        · intro a'; rw [pm3, pm2, pm1]; exact dmem a'
        · rw [q3, if_neg (by rintro ⟨-, -, h, -, -⟩; exact ht h)]; rfl
        · rw [pr3, e12b]
        · rw [pr3, e13b]
        · rw [pr3, e14b]
        · rw [pr3, e15b]
        · rw [pr3, pr2, pr1, d16]
        · rw [pr3, pr2, pr1, d17]
    · rw [if_neg hs, q1'] at q2
      refine ⟨f2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ((gpre.trans (RunsWithin.of g1 le_rfl le_rfl)).trans
          (RunsWithin.of g2 le_rfl le_rfl)).mono (by omega) (by omega)
      · intro rg hrg; rw [pr2, pr1]; exact dkeep rg hrg
      · intro a'; rw [pm2, pm1]; exact dmem a'
      · rw [q2, if_neg (by rintro ⟨-, h, -, -, -⟩; exact hs h)]; rfl
      · rw [pr2, e12]
      · rw [pr2, e13]
      · rw [pr2, e14]
      · rw [pr2, e15]
      · rw [pr2, pr1, d16]
      · rw [pr2, pr1, d17]
  · rw [if_neg hr, o2] at q1
    refine ⟨f1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (gpre.trans (RunsWithin.of g1 le_rfl le_rfl)).mono (by omega) (by omega)
    · intro rg hrg; rw [pr1]; exact dkeep rg hrg
    · intro a'; rw [pm1]; exact dmem a'
    · rw [q1, if_neg (by rintro ⟨h, -, -, -, -⟩; exact hr h)]; rfl
    · rw [pr1, d12]
    · rw [pr1, d13]
    · rw [pr1, d14]
    · rw [pr1, d15]
    · rw [pr1, d16]
    · rw [pr1, d17]

end HermiteSVP.Greedy
