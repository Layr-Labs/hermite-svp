import RiscvCandidate.H64Loop

/-!
The divisor packing of `h64` (`cpk`, image words 3207..3224 and 3283..3290).

The divisor cache of the full division (word 2362) jumps to 3207 with `x13 = 0x21A000` (the top of slot 281),
`x11 = dAddr E` and the 32-bit inverse in `x7`. The block packs the `E` shifted divisor digits two per word
into slot 281 (`pAddr`, offsets 2064..), lifts the inverse to 64 bits with one Newton step, stores it at
offset 4056 and the end of the packed divisor at offset 4048, and continues with the column setup at 1841.
-/
namespace HermiteSVP.RiscvCandidate.ExactDiv

local notation "W" => (2 ^ 64 : Nat)

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-! ### Setup (3207..3210) -/

def cpkInstructions : List Instr :=
  [.LUI .x9 537, .ADDI .x9 .x9 16, .ADDI .x8 .x13 (BitVec.ofInt 12 (-2032)), .ADDI .x12 .x11 0]
def cpkEnd (state : State) : State := cpkInstructions.foldl execInstrBr state

theorem cpkEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3207))
    (r13 : state.getReg .x13 = 0x21A000#64) :
    (cpkEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 3211) ∧
    (cpkEnd state).getReg .x9 = dAddr 0 ∧
    (cpkEnd state).getReg .x8 = pAddr 0 ∧
    (cpkEnd state).getReg .x12 = state.getReg .x11 ∧
    (∀ address, (cpkEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x12 → (cpkEnd state).getReg reg = state.getReg reg) := by
  simp only [cpkEnd, cpkInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, ext16, extN2032,
    lui537, BitVec.add_zero, reg_zero, r13]
  refine ⟨?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  all_goals try (simp only [dAddr, pAddr, wordAddress, slot281]; bv_omega)
  all_goals try (intro reg h8 h9 h12; cases reg <;> simp_all [reg_zero]; done)

theorem run_cpkSetup (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3207)) :
    Runs Program.image state (cpkEnd state) 4 4 := by
  apply run_path cpkInstructions [3207,3208,3209,3210] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [cpkInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-! ### Jump to the Newton step (3223..3224) -/

def cpjInstructions : List Instr := [.LUI .x13 538, .JAL .x0 236]
def cpjEnd (state : State) : State := cpjInstructions.foldl execInstrBr state

theorem cpjEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3223)) :
    (cpjEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 3283) ∧
    (cpjEnd state).getReg .x13 = 0x21A000#64 ∧
    (∀ address, (cpjEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x13 → (cpjEnd state).getReg reg = state.getReg reg) := by
  simp only [cpjEnd, cpjInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, lui538', reg_zero]
  refine ⟨?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  all_goals try (simp [signExtend21]; done)
  all_goals try (intro reg h13; cases reg <;> simp_all [reg_zero]; done)

theorem run_cpj (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3223)) :
    Runs Program.image state (cpjEnd state) 2 2 := by
  apply run_path cpjInstructions [3223,3224] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [cpjInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-! ### Newton step and cache stores (3283..3290) -/

def cpnInstructions : List Instr :=
  [.LD .x5 .x13 (BitVec.ofInt 12 (-2032)), .MUL .x15 .x5 .x7, .SUB .x15 .x0 .x15, .ADDI .x15 .x15 2,
   .MUL .x15 .x7 .x15, .SD .x13 .x15 (BitVec.ofInt 12 (-40)), .SD .x13 .x8 (BitVec.ofInt 12 (-48)),
   .JAL .x0 (BitVec.ofInt 21 (-5796))]
def cpnEnd (state : State) : State := cpnInstructions.foldl execInstrBr state

theorem cpnEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3283))
    (r13 : state.getReg .x13 = 0x21A000#64) :
    (cpnEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1841) ∧
    (∀ address, (cpnEnd state).getMem address =
      if address = pendAddr then state.getReg .x8 else
      if address = inv64Addr then
        state.getReg .x7 * (0#64 - state.getMem (pAddr 0) * state.getReg .x7 + 2#64)
      else state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x15 → (cpnEnd state).getReg reg = state.getReg reg) := by
  have a0 : (0x21A000#64 : BitVec 64) + -2032#64 = pAddr 0 := by
    simp only [pAddr, wordAddress, slot281]; decide
  have a1 : (0x21A000#64 : BitVec 64) + -40#64 = inv64Addr := by
    simp only [inv64Addr, wordAddress, slot281]; decide
  have a2 : (0x21A000#64 : BitVec 64) + -48#64 = pendAddr := by
    simp only [pendAddr, wordAddress, slot281]; decide
  simp only [cpnEnd, cpnInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set, reduceCtorEq, ↓reduceIte,
    pc, extN2032, extN40, extN48, ext2h, reg_zero, r13, a0, a1, a2]
  refine ⟨?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  all_goals try (simp [signExtend21]; done)
  all_goals try (intro reg h5 h15; cases reg <;> simp_all [reg_zero]; done)

theorem run_cpn (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3283))
    (r13 : state.getReg .x13 = 0x21A000#64) :
    Runs Program.image state (cpnEnd state) 8 14 := by
  have h := run_pathPriced cpnInstructions [3283,3284,3285,3286,3287,3288,3289,3290] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [cpnInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · refine load_valid _ _ _ _ 281 2064 (by decide) (by decide) (by decide) ?_
        simp [cpnInstructions, r13, extN2032, wordAddress, slot281]; decide
      · rfl
      · rfl
      · rfl
      · rfl
      · refine store_valid _ _ _ _ 281 4056 (by decide) (by decide) (by decide) ?_
        simp [cpnInstructions, execInstrBr, reg_pc, reg_set, r13, extN40, wordAddress, slot281]; decide
      · refine store_valid _ _ _ _ 281 4048 (by decide) (by decide) (by decide) ?_
        simp [cpnInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, r13, extN48, wordAddress, slot281]
        decide
      · rfl)
  exact h

/-! ### The whole packing -/

theorem pAddr_ne_inv64 (k : Nat) (hk : k ≤ 128) : pAddr k ≠ inv64Addr :=
  wordAddress_ne 281 _ _ (by decide) (by omega) (by decide) (by omega)

theorem pAddr_ne_pend (k : Nat) (hk : k ≤ 128) : pAddr k ≠ pendAddr :=
  wordAddress_ne 281 _ _ (by decide) (by omega) (by decide) (by omega)

theorem inv64_ne_pend : inv64Addr ≠ pendAddr :=
  wordAddress_ne 281 _ _ (by decide) (by decide) (by decide) (by decide)

theorem run_cpk (Df : ℕ → ℕ) (E : ℕ) (inv : BitVec 64) (hE1 : 1 ≤ E) (hE : E ≤ 256) (hD : ∀ j, Df j < B)
    (hDE : ∀ i, E ≤ i → Df i = 0) (hinv : Df 0 * inv.toNat % B = 1)
    (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3207))
    (r13 : state.getReg .x13 = 0x21A000#64) (r11 : state.getReg .x11 = dAddr E)
    (r7 : state.getReg .x7 = inv)
    (memD : ∀ x < E, state.getMem (dAddr x) = BitVec.ofNat 64 (Df x)) :
    ∃ finish steps, Runs Program.image state finish steps (20 + 12 * ((E + 1) / 2)) ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 1841) ∧
      (∀ j < (E + 1) / 2, finish.getMem (pAddr j) = BitVec.ofNat 64 (pairF Df j)) ∧
      pairF Df 0 * (finish.getMem inv64Addr).toNat % W = 1 ∧
      finish.getMem pendAddr = pAddr ((E + 1) / 2) ∧
      (∀ address, (∀ j < (E + 1) / 2, address ≠ pAddr j) → address ≠ inv64Addr → address ≠ pendAddr →
        finish.getMem address = state.getMem address) ∧
      (∀ reg, reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x15 →
        finish.getReg reg = state.getReg reg) := by
  obtain ⟨pc1, x9_1, x8_1, x12_1, mem1, regs1⟩ := cpkEnd_fields state pc r13
  have run1 := run_cpkSetup state pc
  set s1 := cpkEnd state
  obtain ⟨s2, steps2, run2, pc2, x8_2, memP2, frame2, regs2⟩ :=
    run_pack Df E hE hD hDE ((E + 1) / 2) 0 s1 (by omega) (by omega) pc1 x9_1 x8_1
      (by rw [x12_1, r11]) (by intro x hx; rw [mem1, memD x hx]) (by intro j hj; omega)
  obtain ⟨pc3, x13_3, mem3, regs3⟩ := cpjEnd_fields s2 pc2
  have run3 := run_cpj s2 pc2
  set s3 := cpjEnd s2
  obtain ⟨pc4, mem4, regs4⟩ := cpnEnd_fields s3 pc3 x13_3
  have run4 := run_cpn s3 pc3 x13_3
  have hE2 : (E + 1) / 2 ≤ 128 := by omega
  have x7_3 : s3.getReg .x7 = inv := by
    rw [regs3 .x7 (by decide), regs2 .x7 (by decide) (by decide) (by decide) (by decide) (by decide),
      regs1 .x7 (by decide) (by decide) (by decide), r7]
  have P0 : s3.getMem (pAddr 0) = BitVec.ofNat 64 (pairF Df 0) := by
    rw [mem3, memP2 0 (by omega)]
  have hDw : pairF Df 0 < W := pairF_lt Df hD 0
  have run := ((run1.thenDo run2).thenDo run3).thenDo run4
  rw [show 4 + 12 * ((E + 1) / 2) + 2 + 14 = 20 + 12 * ((E + 1) / 2) by omega] at run
  refine ⟨cpnEnd s3, _, run, pc4, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [mem4, if_neg (pAddr_ne_pend j (by omega)), if_neg (pAddr_ne_inv64 j (by omega)), mem3, memP2 j hj]
  · rw [mem4, if_neg inv64_ne_pend, if_pos rfl, P0, x7_3]
    apply newton64 _ _ hDw
    show (Df 0 + Df 1 * B) % B * inv.toNat % B = 1
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hD 0), hinv]
  · rw [mem4, if_pos rfl, regs3 .x8 (by decide), x8_2]
  · intro address hp hi hq
    rw [mem4, if_neg hq, if_neg hi, mem3, frame2 address hp, mem1]
  · intro reg h5 h8 h9 h12 h13 h15
    rw [regs4 reg h5 h15, regs3 reg h13, regs2 reg h5 h8 h9 h13 h15, regs1 reg h8 h9 h12]

end HermiteSVP.RiscvCandidate.ExactDiv
