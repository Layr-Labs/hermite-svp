import RiscvCandidate.ExactColCode

/-!
Fast extraction of a shifted limb window (image words 2344..2356).

Both extraction calls of `exact_div` (words 1430 and 1437) now jump to 2344. Every limb
except the last one has both source limbs inside the stored array, so the masked bounds
checks of the generic loop at 1499 are unnecessary there: the loop at 2346..2355 extracts
those limbs in 10 cycles each. The last limb is extracted by one pass of the generic
masked loop at 1499, which also returns through `x5`.
-/
namespace HermiteSVP.RiscvCandidate.ExactDiv

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def fastBodyInstructions : List Instr :=
  [.LD .x8 .x6 0, .LD .x13 .x6 8, .SLLI .x13 .x13 32, .ADD .x8 .x8 .x13, .SRL .x8 .x8 .x4,
   .AND .x8 .x8 .x3, .SD .x9 .x8 0, .ADDI .x6 .x6 8, .ADDI .x9 .x9 8]
def fastBody (state : State) : State := fastBodyInstructions.foldl execInstrBr state

def fastWord (state : State) : BitVec 64 :=
  ((state.getMem (state.getReg .x6) + (state.getMem (state.getReg .x6 + 8#64) <<< (32 : BitVec 6).toNat)) >>>
    ((state.getReg .x4).toNat % 64)) &&& state.getReg .x3

theorem fastBody_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2346)) :
    (fastBody state).pc = BitVec.ofNat 64 (4096 + 4 * 2355) ∧
    (fastBody state).getReg .x6 = state.getReg .x6 + 8#64 ∧
    (fastBody state).getReg .x9 = state.getReg .x9 + 8#64 ∧
    (∀ address, (fastBody state).getMem address =
      if address = state.getReg .x9 then fastWord state else state.getMem address) ∧
    (∀ reg, reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x13 →
      (fastBody state).getReg reg = state.getReg reg) := by
  simp only [fastBody, fastBodyInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero]
  refine ⟨?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | bv_omega)
  intro reg h6 h8 h9 h13; cases reg <;> simp_all [reg_zero]

theorem run_fastBody (state : State) (S T i j : Nat) (hS : S < 288) (hT : T < 288)
    (hi : 16 + 8 * i + 16 ≤ 4096) (hj : 16 + 8 * j + 8 ≤ 4096)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2346))
    (r6 : state.getReg .x6 = wordAddress (workSlot S) (16 + 8 * i))
    (r9 : state.getReg .x9 = wordAddress (workSlot T) (16 + 8 * j)) :
    Runs Program.image state (fastBody state) 9 9 := by
  apply run_path fastBodyInstructions
    [2346,2347,2348,2349,2350,2351,2352,2353,2354] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [fastBodyInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro k; fin_cases k
    · refine load_valid _ _ _ _ S (16 + 8 * i) hS (by omega) (by omega) ?_
      simp [fastBodyInstructions, r6, ext0']
    · refine load_valid _ _ _ _ S (16 + 8 * i + 8) hS (by omega) (by omega) ?_
      simp [fastBodyInstructions, execInstrBr, reg_pc, reg_set, r6, ext8', wordAddress_add]
    all_goals try rfl
    · refine store_valid _ _ _ _ T (16 + 8 * j) hT (by omega) (by omega) ?_
      simp [fastBodyInstructions, execInstrBr, reg_pc, reg_set, r9, ext0']
  · intro i; fin_cases i <;> rfl

theorem fastWord_value (state : State) (S L a t j : Nat) (f : ℕ → ℕ) (hS : S < 288)
    (inside : a + j + 1 < L) (hL : 16 + 8 * L ≤ 4096) (ht : t < 32)
    (digits : ∀ k < L, f k < 2 ^ 32)
    (memory : ∀ k < L, state.getMem (wordAddress (workSlot S) (16 + 8 * k)) = BitVec.ofNat 64 (f k))
    (r3 : state.getReg .x3 = mask32) (r4 : state.getReg .x4 = BitVec.ofNat 64 t)
    (r6 : state.getReg .x6 = wordAddress (workSlot S) (16 + 8 * (a + j))) :
    fastWord state = BitVec.ofNat 64 (shiftedDigit f L a t j) := by
  unfold fastWord shiftedDigit fz
  rw [r6, r4, r3, wordAddress_add, show 16 + 8 * (a + j) + 8 = 16 + 8 * (a + j + 1) by ring,
    memory _ (by omega), memory _ inside, if_pos (by omega), if_pos inside]
  exact extract_value _ _ t (digits _ (by omega)) (digits _ inside) ht

/-- The unmasked loop extracts digits `j .. Q-2` and stops at the jump at 2356. -/
theorem run_fastLoop (S T L a t Q : Nat) (f : ℕ → ℕ) (hS : S < 288) (hT : T < 288) (apart : S ≠ T)
    (hL : 16 + 8 * L ≤ 4096) (haQ : a + Q ≤ L) (hQ : 16 + 8 * Q ≤ 4096) (ht : t < 32)
    (digits : ∀ k < L, f k < 2 ^ 32) :
    ∀ (count j : Nat) (state : State), j + count + 1 = Q → 0 < count →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 2346) →
      (∀ k < L, state.getMem (wordAddress (workSlot S) (16 + 8 * k)) = BitVec.ofNat 64 (f k)) →
      state.getReg .x3 = mask32 → state.getReg .x4 = BitVec.ofNat 64 t →
      state.getReg .x6 = wordAddress (workSlot S) (16 + 8 * (a + j)) →
      state.getReg .x9 = wordAddress (workSlot T) (16 + 8 * j) →
      state.getReg .x15 = wordAddress (workSlot T) (16 + 8 * (Q - 1)) →
      ∃ finish, Runs Program.image state finish (10 * count) (10 * count) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 2356) ∧
        finish.getReg .x6 = wordAddress (workSlot S) (16 + 8 * (a + (Q - 1))) ∧
        finish.getReg .x9 = wordAddress (workSlot T) (16 + 8 * (Q - 1)) ∧
        (∀ i, j ≤ i → i < Q - 1 →
          finish.getMem (wordAddress (workSlot T) (16 + 8 * i)) = BitVec.ofNat 64 (shiftedDigit f L a t i)) ∧
        (∀ address, (∀ i, j ≤ i → i < Q - 1 → address ≠ wordAddress (workSlot T) (16 + 8 * i)) →
          finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x13 →
          finish.getReg reg = state.getReg reg) := by
  intro count
  induction count with
  | zero => intro j state _ h; omega
  | succ count ih =>
    intro j state total _ pc memory r3 r4 r6 r9 r15
    have f1 := fastBody_fields state pc
    have run1 := run_fastBody state S T (a + j) j hS hT (by omega) (by omega) pc r6 r9
    let s1 := fastBody state
    have value := fastWord_value state S L a t j f hS (by omega) hL ht digits memory r3 r4 r6
    have mem1 : ∀ address, s1.getMem address =
        if address = wordAddress (workSlot T) (16 + 8 * j) then BitVec.ofNat 64 (shiftedDigit f L a t j)
        else state.getMem address := by
      intro address; rw [f1.2.2.2.1, r9, value]
    have x9 : s1.getReg .x9 = wordAddress (workSlot T) (16 + 8 * (j + 1)) := by
      rw [f1.2.2.1, r9, wordAddress_add]; congr 1
    have x6 : s1.getReg .x6 = wordAddress (workSlot S) (16 + 8 * (a + (j + 1))) := by
      rw [f1.2.1, r6, wordAddress_add]; congr 1
    have x15 : s1.getReg .x15 = wordAddress (workSlot T) (16 + 8 * (Q - 1)) := by
      rw [f1.2.2.2.2 .x15 (by decide) (by decide) (by decide) (by decide), r15]
    have pc1 := f1.1
    have regs1 := f1.2.2.2.2
    by_cases last : count = 0
    · subst last
      have same : s1.getReg .x9 = s1.getReg .x15 := by rw [x9, x15]; congr 2; omega
      have run2 := run_bne_fall s1 2355 .x9 .x15 _ pc1 (by decide) rfl same
      let s2 := s1.setPC (BitVec.ofNat 64 (4096 + 4 * (2355 + 1)))
      refine ⟨s2, run1.thenDo run2, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, x6]; congr 3; omega
      · rw [reg_pc, x9]; congr 2; omega
      · intro i hi hiQ
        have : i = j := by omega
        subst this
        rw [mem_pc, mem1, if_pos rfl]
      · intro address outside
        rw [mem_pc, mem1, if_neg (outside j (le_refl _) (by omega))]
      · intro reg h6 h8 h9 h13
        exact (reg_pc _ _ _).trans (regs1 reg h6 h8 h9 h13)
    · have different : s1.getReg .x9 ≠ s1.getReg .x15 := by
        rw [x9, x15]; exact wordAddress_ne T _ _ hT (by omega) (by omega) (by omega)
      have run2 := run_bne_taken s1 2355 .x9 .x15 _ pc1 (by decide) rfl different
      let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-36)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 2346) := by
        show (fastBody state).pc + signExtend13 (BitVec.ofInt 13 (-36)) = _
        rw [pc1]; decide
      have mem2 : ∀ k < L, s2.getMem (wordAddress (workSlot S) (16 + 8 * k)) = BitVec.ofNat 64 (f k) := by
        intro k hk
        rw [mem_pc, mem1, if_neg (slots_ne S T _ _ hS hT (by omega) (by omega) apart), memory k hk]
      obtain ⟨finish, run3, p3, x6_3, x9_3, written3, frame3, regs3⟩ := ih (j + 1) s2 (by omega) (by omega) pc2 mem2
        (by rw [reg_pc, regs1 .x3 (by decide) (by decide) (by decide) (by decide), r3])
        (by rw [reg_pc, regs1 .x4 (by decide) (by decide) (by decide) (by decide), r4])
        (by rw [reg_pc, x6]) (by rw [reg_pc, x9]) (by rw [reg_pc, x15])
      have run := (run1.thenDo run2).thenDo run3
      rw [show 9 + 1 + 10 * count = 10 * (count + 1) by ring] at run
      refine ⟨finish, run, p3, x6_3, x9_3, ?_, ?_, ?_⟩
      · intro i hi hiQ
        by_cases hij : i = j
        · subst hij
          rw [frame3 _ (fun i' hi' hiQ' => wordAddress_ne T _ _ hT (by omega) (by omega) (by omega)),
            mem_pc, mem1, if_pos rfl]
        · exact written3 i (by omega) hiQ
      · intro address outside
        rw [frame3 address (fun i hi hiQ => outside i (by omega) hiQ), mem_pc, mem1,
          if_neg (outside j (le_refl _) (by omega))]
      · intro reg h6 h8 h9 h13
        rw [regs3 reg h6 h8 h9 h13, reg_pc, regs1 reg h6 h8 h9 h13]

def fastSetupInstructions : List Instr := [.ADDI .x15 .x11 (BitVec.ofInt 12 (-8))]
def fastSetup (state : State) : State := fastSetupInstructions.foldl execInstrBr state

theorem extM8 : signExtend12 (BitVec.ofInt 12 (-8)) = 0#64 - 8#64 := by decide

theorem fastSetup_fields (state : State) (T Q : Nat) (hQ : 0 < Q)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2344))
    (r11 : state.getReg .x11 = wordAddress (workSlot T) (16 + 8 * Q)) :
    (fastSetup state).pc = BitVec.ofNat 64 (4096 + 4 * 2345) ∧
    (fastSetup state).getReg .x15 = wordAddress (workSlot T) (16 + 8 * (Q - 1)) ∧
    (∀ address, (fastSetup state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x15 → (fastSetup state).getReg reg = state.getReg reg) := by
  simp only [fastSetup, fastSetupInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, extM8, r11]
  refine ⟨?_, ?_, fun _ => by first | rfl | trivial, ?_⟩
  · rfl
  · rw [show 16 + 8 * Q = 16 + 8 * (Q - 1) + 8 by omega, ← wordAddress_add, BitVec.add_assoc,
      show (BitVec.ofNat 64 8 + (0#64 - 8#64)) = 0#64 by decide, BitVec.add_zero]
  · intro reg h; cases reg <;> simp_all [reg_zero]

theorem run_fastSetup (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2344)) :
    Runs Program.image state (fastSetup state) 1 1 := by
  apply run_path fastSetupInstructions [2344] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [fastSetupInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-- The fast extraction call: `Q` shifted digits in `10·Q + 11` cycles, returning through `x5`. -/
theorem run_extractFast (S T L a t Q : Nat) (f : ℕ → ℕ) (hS : S < 288) (hT : T < 288) (apart : S ≠ T)
    (hL : 16 + 8 * L ≤ 4096) (haQ : a + Q ≤ L) (room : 16 + 8 * (a + Q) + 16 ≤ 4096) (hQ : 16 + 8 * Q ≤ 4096)
    (ht : t < 32) (digits : ∀ k < L, f k < 2 ^ 32) (hQpos : 0 < Q) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2344))
    (memory : ∀ k < L, state.getMem (wordAddress (workSlot S) (16 + 8 * k)) = BitVec.ofNat 64 (f k))
    (r3 : state.getReg .x3 = mask32) (r4 : state.getReg .x4 = BitVec.ofNat 64 t)
    (r6 : state.getReg .x6 = wordAddress (workSlot S) (16 + 8 * (a + 0)))
    (r7 : state.getReg .x7 = wordAddress (workSlot S) (16 + 8 * L))
    (r9 : state.getReg .x9 = wordAddress (workSlot T) (16 + 8 * 0))
    (r11 : state.getReg .x11 = wordAddress (workSlot T) (16 + 8 * Q)) :
    ∃ finish, Runs Program.image state finish (10 * Q + 11) (10 * Q + 11) ∧
      finish.pc = state.getReg .x5 &&& ~~~(1#64) ∧
      (∀ i, 0 ≤ i → i < Q →
        finish.getMem (wordAddress (workSlot T) (16 + 8 * i)) = BitVec.ofNat 64 (shiftedDigit f L a t i)) ∧
      (∀ address, (∀ i, 0 ≤ i → i < Q → address ≠ wordAddress (workSlot T) (16 + 8 * i)) →
        finish.getMem address = state.getMem address) ∧
      (∀ reg, reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x13 → reg ≠ .x15 →
        finish.getReg reg = state.getReg reg) := by
  obtain ⟨pc1, x15_1, mem1, regs1⟩ := fastSetup_fields state T Q hQpos pc r11
  have run1 := run_fastSetup state pc
  let s1 := fastSetup state
  -- after the loop (or the skipped loop) we stand at 2356 with the last digit left
  have toLast : ∃ s3 n, Runs Program.image state s3 n n ∧ n = 10 * (Q - 1) + 2 ∧
      s3.pc = BitVec.ofNat 64 (4096 + 4 * 2356) ∧
      s3.getReg .x6 = wordAddress (workSlot S) (16 + 8 * (a + (Q - 1))) ∧
      s3.getReg .x9 = wordAddress (workSlot T) (16 + 8 * (Q - 1)) ∧
      (∀ i, i < Q - 1 →
        s3.getMem (wordAddress (workSlot T) (16 + 8 * i)) = BitVec.ofNat 64 (shiftedDigit f L a t i)) ∧
      (∀ address, (∀ i, i < Q - 1 → address ≠ wordAddress (workSlot T) (16 + 8 * i)) →
        s3.getMem address = state.getMem address) ∧
      (∀ reg, reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x13 → reg ≠ .x15 →
        s3.getReg reg = state.getReg reg) := by
    by_cases one : Q = 1
    · subst one
      have same : s1.getReg .x9 = s1.getReg .x15 := by
        rw [x15_1, regs1 .x9 (by decide), r9]
      have run2 := run_beq_taken s1 2345 .x9 .x15 44 pc1 (by decide) rfl same
      refine ⟨_, _, run1.thenDo run2, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show s1.pc + signExtend13 44 = _; rw [pc1]; decide
      · rw [reg_pc, regs1 .x6 (by decide), r6]
      · rw [reg_pc, regs1 .x9 (by decide), r9]
      · intro i hi; omega
      · intro address _; rw [mem_pc, mem1]
      · intro reg h6 h8 h9 h13 h15; rw [reg_pc, regs1 reg h15]
    · have different : s1.getReg .x9 ≠ s1.getReg .x15 := by
        rw [x15_1, regs1 .x9 (by decide), r9]
        exact wordAddress_ne T _ _ hT (by omega) (by omega) (by omega)
      have run2 := run_beq_fall s1 2345 .x9 .x15 44 pc1 (by decide) rfl different
      let s2 := s1.setPC (BitVec.ofNat 64 (4096 + 4 * (2345 + 1)))
      obtain ⟨s3, run3, pc3, x6_3, x9_3, written3, frame3, regs3⟩ :=
        run_fastLoop S T L a t Q f hS hT apart hL haQ hQ ht digits (Q - 1) 0 s2 (by omega) (by omega) rfl
          (by intro k hk; rw [mem_pc, mem1, memory k hk])
          (by rw [reg_pc, regs1 .x3 (by decide), r3]) (by rw [reg_pc, regs1 .x4 (by decide), r4])
          (by rw [reg_pc, regs1 .x6 (by decide), r6]) (by rw [reg_pc, regs1 .x9 (by decide), r9])
          (by rw [reg_pc, x15_1])
      refine ⟨s3, _, (run1.thenDo run2).thenDo run3, by omega, pc3, x6_3, x9_3,
        fun i hi => written3 i (Nat.zero_le _) hi, ?_, ?_⟩
      · intro address outside
        rw [frame3 address (fun i _ hi => outside i hi), mem_pc, mem1]
      · intro reg h6 h8 h9 h13 h15
        rw [regs3 reg h6 h8 h9 h13, reg_pc, regs1 reg h15]
  obtain ⟨s3, n, run3, hn, pc3, x6_3, x9_3, written3, frame3, regs3⟩ := toLast
  -- jump back to the masked loop for the last digit
  have run4 := run_jal0 s3 2356 (BitVec.ofInt 21 (-3428)) pc3 (by decide) rfl
  let s4 := execInstrBr s3 (.JAL .x0 (BitVec.ofInt 21 (-3428)))
  have pc4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 1499) := by rw [jal0_pc, pc3]; decide
  have keep4 : ∀ reg, reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x13 → reg ≠ .x15 →
      s4.getReg reg = state.getReg reg := fun reg h6 h8 h9 h13 h15 => by
    rw [jal0_regs, regs3 reg h6 h8 h9 h13 h15]
  obtain ⟨s5, run5, pc5, written5, frame5, regs5⟩ :=
    run_extract S T L a t Q f hS hT apart hL room hQ ht digits 1 (Q - 1) s4 (by omega) (by omega) pc4
      (by
        intro k hk
        rw [jal0_mem, frame3 _ (fun i _ => slots_ne S T _ _ hS hT (by omega) (by omega) apart), memory k hk])
      (by rw [keep4 .x3 (by decide) (by decide) (by decide) (by decide) (by decide), r3])
      (by rw [keep4 .x4 (by decide) (by decide) (by decide) (by decide) (by decide), r4])
      (by rw [jal0_regs, x6_3])
      (by rw [keep4 .x7 (by decide) (by decide) (by decide) (by decide) (by decide), r7])
      (by rw [jal0_regs, x9_3])
      (by rw [keep4 .x11 (by decide) (by decide) (by decide) (by decide) (by decide), r11])
  have run := (run3.thenDo run4).thenDo run5
  rw [hn, show 10 * (Q - 1) + 2 + 1 + (17 * 1 + 1) = 10 * Q + 11 by omega] at run
  refine ⟨s5, run, ?_, ?_, ?_, ?_⟩
  · rw [pc5, keep4 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)]
  · intro i _ hi
    by_cases hlast : i = Q - 1
    · exact written5 i (by omega) hi
    · rw [frame5 _ (fun i' hi' hiQ' => wordAddress_ne T _ _ hT (by omega) (by omega) (by omega)), jal0_mem]
      exact written3 i (by omega)
  · intro address outside
    rw [frame5 address (fun i hi hiQ => outside i (Nat.zero_le _) hiQ), jal0_mem,
      frame3 address (fun i hi => outside i (Nat.zero_le _) (by omega))]
  · intro reg h6 h8 h9 h13 h15
    rw [regs5 reg h6 h8 h9 h13 h15, keep4 reg h6 h8 h9 h13 h15]

end HermiteSVP.RiscvCandidate.ExactDiv
