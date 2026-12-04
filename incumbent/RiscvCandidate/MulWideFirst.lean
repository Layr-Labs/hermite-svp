import RiscvCandidate.MulWideCode
import RiscvCandidate.ProgramFast

/-!
First product row of `mul64` (image indices 2241..2272, entered from word 1651).

Word 1651 jumps here instead of clearing the product words. The block stores the
length, sets up the row pointers (the same seven instructions as 1655..1661),
forms the first multiplier word (as 1662..1672) and runs a store-only inner loop:
row 0 starts from zero product words, so it never reads them. It then continues
with the ordinary row loop at 1662, or jumps to the unpacking code at 1690 when the
left operand has a single word.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem run_jal0' (state : State) (index : Nat) (offset : BitVec 21)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * index)) (bounded : index < 2 ^ 40)
    (decoded : (fastCode (index)).bind decodeInstruction = some (.base (.JAL .x0 offset))) :
    Runs Program.image state (execInstrBr state (.JAL .x0 offset)) 1 1 :=
  Runs.ordinary (fetch_fast Program.image state index _ bounded pc decoded) (by rfl)

theorem jal0_regs' (state : State) (offset : BitVec 21) (reg : Reg) :
    (execInstrBr state (.JAL .x0 offset)).getReg reg = state.getReg reg := by
  cases reg <;> simp [execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getReg]

theorem jal0_mem' (state : State) (offset : BitVec 21) (a : BitVec 64) :
    (execInstrBr state (.JAL .x0 offset)).getMem a = state.getMem a := rfl

theorem jal0_pc' (state : State) (offset : BitVec 21) :
    (execInstrBr state (.JAL .x0 offset)).pc = state.pc + signExtend21 offset := by
  simp [execInstrBr, MachineState.setPC, MachineState.setReg]

/-! ### Word 1650 and the jump at 1651 -/

def endPtr (state : State) : State := execInstrBr state (.ADDI .x8 .x7 0)

theorem endPtr_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1650)) :
    (endPtr state).pc = BitVec.ofNat 64 (4096 + 4 * 1651) ∧
    (endPtr state).getReg .x8 = state.getReg .x7 ∧
    (∀ address, (endPtr state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x8 → (endPtr state).getReg reg = state.getReg reg) := by
  simp only [endPtr, execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg,
    reduceCtorEq, ↓reduceIte, pc, ext0, BitVec.add_zero]
  refine ⟨by bv_omega, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  intro reg h8; cases reg <;> simp_all [reg_zero]

theorem run_endPtr (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1650)) :
    Runs Program.image state (endPtr state) 1 1 :=
  Runs.ordinary (fetch_fast Program.image state 1650 (.base (.ADDI .x8 .x7 0)) (by decide) pc (by rfl))
    (by rfl)

/-! ### Length store and row pointers (2241..2247) -/

theorem prepEnd_fields2 (state : State) (D X : BitVec 64) (L1 L2 : Nat) (hL : L1 < 2 ^ 20)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2241))
    (r10 : state.getReg .x10 = D) (r11 : state.getReg .x11 = X)
    (r13 : state.getReg .x13 = BitVec.ofNat 64 L1) (r14 : state.getReg .x14 = BitVec.ofNat 64 L2) :
    (prepEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 2248) ∧
    (prepEnd state).getReg .x12 = limbA X L1 ∧
    (prepEnd state).getReg .x11 = wordAddress X (16 + 16 * 0) ∧
    (prepEnd state).getReg .x7 = pA D 0 ∧
    (∀ address, (prepEnd state).getMem address =
      if address = D + 8#64 then BitVec.ofNat 64 (L1 + L2) else state.getMem address) ∧
    (∀ reg, reg ≠ .x7 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x14 →
      (prepEnd state).getReg reg = state.getReg reg) := by
  simp only [prepEnd, prepInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, ext16, BitVec.add_zero, reg_zero, r10, r11, r13, r14]
  have l : X + BitVec.ofNat 64 L1 <<< (3 : BitVec 6).toNat + 16#64 = limbA X L1 := by
    rw [show X + BitVec.ofNat 64 L1 <<< (3 : BitVec 6).toNat = BitVec.ofNat 64 L1 <<< (3 : BitVec 6).toNat + X
      by rw [BitVec.add_comm]]
    exact len_addr X L1 hL
  refine ⟨by bv_omega, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | (unfold pA wordAddress; rfl) | (unfold wordAddress; rfl))
  · rw [BitVec.add_comm (BitVec.ofNat 64 L1 <<< _) X] at *; exact l
  · rw [BitVec.ofNat_add_ofNat]
  · intro reg h7 h11 h12 h14; cases reg <;> simp_all [reg_zero]

theorem run_prep2 (state : State) (D : BitVec 64) (sD : SlotSafe D)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2241)) (r10 : state.getReg .x10 = D) :
    Runs Program.image state (prepEnd state) 7 7 := by
  apply run_path prepInstructions [2241,2242,2243,2244,2245,2246,2247] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [prepInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · rfl
    · exact store_ok _ _ _ _ D 8 sD (by decide) (by decide) (by
        simp [prepInstructions, execInstrBr, reg_pc, reg_set, r10, ext8', wordAddress])
    all_goals rfl
  · intro i; fin_cases i <;> rfl

/-! ### First multiplier word (2248..2258) -/

theorem rowHead_fields2 (state : State) (D : BitVec 64) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2248))
    (r10 : state.getReg .x10 = D) :
    (rowHead state).pc = BitVec.ofNat 64 (4096 + 4 * 2259) ∧
    (rowHead state).getReg .x5 = rowWord state ∧
    (rowHead state).getReg .x11 = state.getReg .x11 + 16#64 ∧
    (rowHead state).getReg .x6 = bA D 0 ∧
    (rowHead state).getReg .x9 = 0#64 ∧
    (rowHead state).getReg .x13 = state.getReg .x7 ∧
    (∀ address, (rowHead state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x9 → reg ≠ .x11 → reg ≠ .x13 → reg ≠ .x15 →
      (rowHead state).getReg reg = state.getReg reg) := by
  simp only [rowHead, rowInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, ext8,
    ext16, ext24, extm1, BitVec.add_zero, reg_zero, rowWord, r10]
  refine ⟨by bv_omega, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | decide | (unfold bA wordAddress; rfl))
  intro reg a b c d e f g; cases reg <;> simp_all [reg_zero]

theorem run_rowHead2 (state : State) (X : BitVec 64) (sX : SlotSafe X) (i : Nat) (hi : i < 128)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2248))
    (r11 : state.getReg .x11 = wordAddress X (16 + 16 * i)) :
    Runs Program.image state (rowHead state) 11 11 := by
  apply run_path rowInstructions [2248,2249,2250,2251,2252,2253,2254,2255,2256,2257,2258] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [rowInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro k; fin_cases k
    · exact load_ok _ _ _ _ X (16 + 16 * i) sX (by omega) (by omega) (by simp [rowInstructions, r11, ext0'])
    · exact load_ok _ _ _ _ X (24 + 16 * i) sX (by omega) (by omega) (by
        simp [rowInstructions, execInstrBr, reg_pc, reg_set, r11, ext8', wa_add]; ring_nf)
    all_goals rfl
  · intro i; fin_cases i <;> rfl

/-! ### Store-only inner loop (2259..2268) -/

def inner0Instructions : List Instr :=
  [.LD .x14 .x6 0, .MULHU .x15 .x5 .x14, .MUL .x14 .x5 .x14, .ADD .x14 .x14 .x9,
   .SLTU .x3 .x14 .x9, .ADD .x9 .x15 .x3, .SD .x13 .x14 0, .ADDI .x6 .x6 16, .ADDI .x13 .x13 16]
def inner0Body (state : State) : State := inner0Instructions.foldl execInstrBr state

theorem inner0Body_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2259)) :
    let a := state.getReg .x5
    let b := state.getMem (state.getReg .x6)
    let c := state.getReg .x9
    let s := a * b + c
    (inner0Body state).pc = BitVec.ofNat 64 (4096 + 4 * 2268) ∧
    (inner0Body state).getReg .x9 = rv64_mulhu a b + (if BitVec.ult s c then 1#64 else 0#64) ∧
    (inner0Body state).getReg .x6 = state.getReg .x6 + 16#64 ∧
    (inner0Body state).getReg .x13 = state.getReg .x13 + 16#64 ∧
    (∀ address, (inner0Body state).getMem address =
      if address = state.getReg .x13 then s else state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x6 → reg ≠ .x9 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
      (inner0Body state).getReg reg = state.getReg reg) := by
  intro a b c s
  simp only [inner0Body, inner0Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext16, BitVec.add_zero, reg_zero]
  refine ⟨by bv_omega, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  intro reg h3 h6 h9 h13 h14 h15; cases reg <;> simp_all [reg_zero]

theorem inner0Cycles : pathCycles inner0Instructions = 15 := by decide

theorem run_inner0Body (state : State) (D : BitVec 64) (sD : SlotSafe D) (j : Nat) (hj : j < 200)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2259))
    (r6 : state.getReg .x6 = bA D j) (r13 : state.getReg .x13 = pA D j) :
    Runs Program.image state (inner0Body state) 9 15 := by
  have h := run_pathPriced inner0Instructions
    [2259,2260,2261,2262,2263,2264,2265,2266,2267] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [inner0Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · exact load_ok _ _ _ _ D (24 + 16 * j) sD (by omega) (by omega) (by simp [inner0Instructions, r6, ext0', bA])
      all_goals try rfl
      · exact store_ok _ _ _ _ D (16 + 16 * j) sD (by omega) (by omega) (by
          simp [inner0Instructions, execInstrBr, reg_pc, reg_set, r13, ext0', pA]))
  rwa [inner0Cycles] at h

/-- One store-only multiply step: `a·b + c` split into a stored word and a carry. -/
theorem mul_word (a b c : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64) :
    let s := BitVec.ofNat 64 a * BitVec.ofNat 64 b + BitVec.ofNat 64 c
    s = BitVec.ofNat 64 ((0 + a * b + c) % 2 ^ 64) ∧
      rv64_mulhu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) +
        (if BitVec.ult s (BitVec.ofNat 64 c) then 1#64 else 0#64) =
        BitVec.ofNat 64 ((0 + a * b + c) / 2 ^ 64) := by
  intro s
  obtain ⟨m1, m2⟩ := mac_word a b 0 c ha hb (by norm_num) hc
  have z : ∀ x : BitVec 64, BitVec.ult x 0#64 = false := by
    intro x; simp [BitVec.ult]
  have o : BitVec.ofNat 64 0 = 0#64 := rfl
  simp only [o, BitVec.add_zero, z, Bool.false_eq_true, ite_false] at m1 m2
  exact ⟨m1, m2⟩

theorem run_inner0 (D : BitVec 64) (sD : SlotSafe D) (a : ℕ) (Bf : ℕ → ℕ) (WB : ℕ)
    (ha : a < W) (hB : ∀ x, Bf x < W) (hWB : WB < 200) :
    let Z : ℕ → ℕ := fun _ => 0
    ∀ (count j : Nat) (state : State), j + count = WB → 0 < count →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 2259) →
      state.getReg .x5 = BitVec.ofNat 64 a → state.getReg .x6 = bA D j → state.getReg .x8 = bA D WB →
      state.getReg .x13 = pA D j → state.getReg .x9 = BitVec.ofNat 64 (inner Z a Bf 0 j).2 →
      (∀ x < WB, state.getMem (bA D x) = BitVec.ofNat 64 (Bf x)) →
      (∀ x < j, state.getMem (pA D x) = BitVec.ofNat 64 ((inner Z a Bf 0 j).1 x)) →
      ∃ finish, Runs Program.image state finish (10 * count) (16 * count) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 2269) ∧
        finish.getReg .x13 = pA D WB ∧
        finish.getReg .x9 = BitVec.ofNat 64 (inner Z a Bf 0 WB).2 ∧
        (∀ x < WB, finish.getMem (pA D x) = BitVec.ofNat 64 ((inner Z a Bf 0 WB).1 x)) ∧
        (∀ address, (∀ x, j ≤ x → x < WB → address ≠ pA D x) →
          finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x3 → reg ≠ .x6 → reg ≠ .x9 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
          finish.getReg reg = state.getReg reg) := by
  intro Z count
  have hZ : ∀ x, Z x < W := fun _ => by show 0 < 2 ^ 64; positivity
  induction count with
  | zero => intro j state h0 h; omega
  | succ count ih =>
    intro j state total _ pc r5 r6 r8 r13 r9 bmem pmem
    obtain ⟨_, dI, cI, fI⟩ := inner_spec Z a Bf 0 hZ ha hB j
    have f1 := inner0Body_fields state pc
    have run1 := run_inner0Body state D sD j (by omega) pc r6 r13
    let s1 := inner0Body state
    set r := inner Z a Bf 0 j with hr
    have rj : r.1 (0 + j) = 0 := by rw [fI (0 + j) (Or.inr le_rfl)]
    have step : inner Z a Bf 0 (j + 1) =
        (Function.update r.1 (0 + j) ((r.1 (0 + j) + a * Bf j + r.2) % W),
          (r.1 (0 + j) + a * Bf j + r.2) / W) := rfl
    simp only [Nat.zero_add] at step rj
    have bj : state.getMem (state.getReg .x6) = BitVec.ofNat 64 (Bf j) := by rw [r6, bmem j (by omega)]
    obtain ⟨sum, carry⟩ := mul_word a (Bf j) r.2 ha (hB j) cI
    have keep := f1.2.2.2.2.2
    have x9 : s1.getReg .x9 = BitVec.ofNat 64 (inner Z a Bf 0 (j + 1)).2 := by
      rw [f1.2.1, r5, bj, r9, carry, step, rj]
    have mem1 : ∀ x < j + 1,
        s1.getMem (pA D x) = BitVec.ofNat 64 ((inner Z a Bf 0 (j + 1)).1 x) := by
      intro x h2
      rw [f1.2.2.2.2.1, r13, step]
      dsimp only
      by_cases hx : x = j
      · subst hx
        rw [if_pos rfl, Function.update_self, r5, bj, r9, rj, sum]
      · rw [if_neg (pA_ne sD _ _ (by omega) (by omega) hx), Function.update_of_ne hx,
          pmem x (by omega)]
    have frame1 : ∀ address, address ≠ pA D j → s1.getMem address = state.getMem address := by
      intro address h; rw [f1.2.2.2.2.1, r13, if_neg h]
    have bmem1 : ∀ x < WB, s1.getMem (bA D x) = BitVec.ofNat 64 (Bf x) := by
      intro x hx
      rw [frame1 _ (fun e => pA_bA sD j x (by omega) (by omega) e.symm), bmem x hx]
    have x6 : s1.getReg .x6 = bA D (j + 1) := by rw [f1.2.2.1, r6, bA_succ]
    have x13 : s1.getReg .x13 = pA D (j + 1) := by rw [f1.2.2.2.1, r13, pA_succ]
    have x8 : s1.getReg .x8 = bA D WB := by
      rw [keep .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r8]
    have x5 : s1.getReg .x5 = BitVec.ofNat 64 a := by
      rw [keep .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r5]
    by_cases last : count = 0
    · subst last
      have same : s1.getReg .x6 = s1.getReg .x8 := by rw [x6, x8, show j + 1 = WB by omega]
      have run2 := run_bne_fall s1 2268 .x6 .x8 _ f1.1 (by decide) rfl same
      refine ⟨_, run1.thenDo run2, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, x13, show j + 1 = WB by omega]
      · rw [reg_pc, x9, show j + 1 = WB by omega]
      · intro x h2; rw [mem_pc, ← show j + 1 = WB by omega]; exact mem1 x (by omega)
      · intro address outside; rw [mem_pc, frame1 address (outside _ le_rfl (by omega))]
      · intro reg a b c d e f; rw [reg_pc, keep reg a b c d e f]
    · have different : s1.getReg .x6 ≠ s1.getReg .x8 := by
        rw [x6, x8]; exact bA_ne sD _ _ (by omega) (by omega) (by omega)
      have run2 := run_bne_taken s1 2268 .x6 .x8 _ f1.1 (by decide) rfl different
      let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-36)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 2259) := by
        show (inner0Body state).pc + _ = _; rw [f1.1]; decide
      obtain ⟨finish, run3, p3, x13f, x9f, mem3, frame3, regs3⟩ :=
        ih (j + 1) s2 (by omega) (by omega) pc2 (by rw [reg_pc, x5]) (by rw [reg_pc, x6])
          (by rw [reg_pc, x8]) (by rw [reg_pc, x13]) (by rw [reg_pc, x9])
          (by intro x hx; rw [mem_pc, bmem1 x hx]) (by intro x hx; rw [mem_pc, mem1 x hx])
      have run := (run1.thenDo run2).thenDo run3
      rw [show 9 + 1 + 10 * count = 10 * (count + 1) by ring,
        show 15 + 1 + 16 * count = 16 * (count + 1) by ring] at run
      refine ⟨finish, run, p3, x13f, x9f, mem3, ?_, ?_⟩
      · intro address outside
        rw [frame3 address (fun y h1 h2 => outside y (by omega) h2), mem_pc,
          frame1 address (outside _ le_rfl (by omega))]
      · intro reg a b c d e f
        rw [regs3 reg a b c d e f, reg_pc, keep reg a b c d e f]

/-! ### Row footer (2269, 2270) -/

theorem rowFoot_fields2 (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2269)) :
    (rowFoot state).pc = BitVec.ofNat 64 (4096 + 4 * 2271) ∧
    (rowFoot state).getReg .x7 = state.getReg .x7 + 16#64 ∧
    (∀ address, (rowFoot state).getMem address =
      if address = state.getReg .x13 then state.getReg .x9 else state.getMem address) ∧
    (∀ reg, reg ≠ .x7 → (rowFoot state).getReg reg = state.getReg reg) := by
  simp only [rowFoot, footInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext16, BitVec.add_zero, reg_zero]
  refine ⟨by bv_omega, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  intro reg h7; cases reg <;> simp_all [reg_zero]

theorem run_rowFoot2 (state : State) (D : BitVec 64) (sD : SlotSafe D) (p : Nat) (hp : p < 250)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2269)) (r13 : state.getReg .x13 = pA D p) :
    Runs Program.image state (rowFoot state) 2 2 := by
  apply run_path footInstructions [2269, 2270] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [footInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact store_ok _ _ _ _ D (16 + 16 * p) sD (by omega) (by omega) (by simp [footInstructions, r13, ext0', pA])
    · rfl
  · intro i; fin_cases i <;> rfl

/-! ### All rows, starting with the store-only first row -/

theorem run_rows0 (D X : BitVec 64) (sD : SlotSafe D) (sX : SlotSafe X) (sep : SlotsDisjoint X D)
    (L1 : Nat) (hL1 : L1 ≤ 256) (n1 : 1 ≤ L1) (E : ℕ → ℕ) (hE : ∀ x, E x < B) (Bf : ℕ → ℕ)
    (hB : ∀ x, Bf x < W) (WB : Nat) (hWB : 1 ≤ WB) (room : (L1 + 1) / 2 + WB < 200)
    (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2248)) (r10 : state.getReg .x10 = D)
    (r11 : state.getReg .x11 = wordAddress X (16 + 16 * 0)) (r12 : state.getReg .x12 = limbA X L1)
    (r7 : state.getReg .x7 = pA D 0) (r8 : state.getReg .x8 = bA D WB)
    (xmem : ∀ k < L1, state.getMem (limbA X k) = BitVec.ofNat 64 (E k))
    (bmem : ∀ x < WB, state.getMem (bA D x) = BitVec.ofNat 64 (Bf x)) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles + 4 * WB ≤ (L1 + 1) / 2 * (14 + 20 * WB) + 1 ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 1690) ∧
      finish.getReg .x13 = pA D ((L1 + 1) / 2 - 1 + WB) ∧
      (∀ x < (L1 + 1) / 2 + WB, finish.getMem (pA D x) =
        BitVec.ofNat 64 (rows (fun _ => 0) (pack (fz E L1)) Bf WB ((L1 + 1) / 2) x)) ∧
      (∀ address, (∀ x < (L1 + 1) / 2 + WB, address ≠ pA D x) →
        finish.getMem address = state.getMem address) ∧
      (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x9 → reg ≠ .x11 →
        reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → finish.getReg reg = state.getReg reg) := by
  set A := pack (fz E L1) with hA
  have hAl : ∀ x, A x < W := pack_lt _ (fz_lt E L1 hE)
  let P0 : ℕ → ℕ := fun _ => 0
  have hP0 : ∀ x, P0 x < W := fun _ => by show 0 < 2 ^ 64; positivity
  -- header
  have fH := rowHead_fields2 state D pc r10
  have runH := run_rowHead2 state X sX 0 (by omega) pc r11
  let sH := rowHead state
  have validEq : (if BitVec.ult (state.getReg .x12) (state.getReg .x11 + 16#64) then 1#64 else 0#64) =
      (if decide (2 * 0 + 1 < L1) then 0#64 else 1#64) := by
    rw [r12, r11, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, wa_add, limbA,
      wa_ult sX _ _ (by omega) (by omega)]
    by_cases h : 2 * 0 + 1 < L1
    · rw [if_neg (by simp; omega), if_pos (by simpa using h)]
    · rw [if_pos (by simp; omega), if_neg (by simpa using h)]
  have x5 : sH.getReg .x5 = BitVec.ofNat 64 (A 0) := by
    rw [fH.2.1]; unfold rowWord
    rw [validEq, r11]
    have lo : state.getMem (wordAddress X (16 + 16 * 0)) = BitVec.ofNat 64 (fz E L1 (2 * 0)) := by
      have := xmem (2 * 0) (by omega); unfold limbA at this
      rw [show 16 + 8 * (2 * 0) = 16 + 16 * 0 by ring] at this
      rw [this]; unfold fz; rw [if_pos (by omega)]
    rw [lo, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, wa_add,
      pack_word _ (E (2 * 0 + 1)) _ _ (fz_lt E L1 hE _) (hE _) (by
      intro hv
      have := xmem (2 * 0 + 1) (by simpa using hv); unfold limbA at this
      rw [show 16 + 8 * (2 * 0 + 1) = 16 + 16 * 0 + 8 by ring] at this
      exact this)]
    rw [hA]; unfold pack fz
    by_cases h : 2 * 0 + 1 < L1 <;> simp [h]
  have keepH := fH.2.2.2.2.2.2.2
  -- store-only inner loop
  obtain ⟨sI, runI, pcI, x13I, x9I, memI, frameI, regsI⟩ :=
    run_inner0 D sD (A 0) Bf WB (hAl 0) hB (by omega) WB 0 sH (by omega) (by omega) fH.1 x5 fH.2.2.2.1
      (by rw [keepH .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r8])
      (by rw [fH.2.2.2.2.2.1, r7]) (by rw [fH.2.2.2.2.1]; rfl)
      (by intro x hx; rw [fH.2.2.2.2.2.2.1, bmem x hx])
      (by intro x hx; omega)
  -- footer
  have fF := rowFoot_fields2 sI pcI
  have runF := run_rowFoot2 sI D sD WB (by omega) pcI x13I
  let sF := rowFoot sI
  have regIH : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x9 → reg ≠ .x11 →
      reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → sI.getReg reg = state.getReg reg := by
    intro reg a b c d e f g h k
    rw [regsI reg a d e g h k, keepH reg a c d e f g k]
  have memF : ∀ x < 1 + WB, sF.getMem (pA D x) = BitVec.ofNat 64 (rows P0 A Bf WB 1 x) := by
    intro x hx
    rw [fF.2.2.1, x13I]
    show _ = BitVec.ofNat 64 (rowRes P0 (A 0) Bf 0 WB x)
    unfold rowRes
    rw [Nat.zero_add]
    by_cases h1 : x = WB
    · subst h1; rw [if_pos rfl, Function.update_self, x9I]
    · rw [if_neg (pA_ne sD _ _ (by omega) (by omega) h1), Function.update_of_ne h1]
      exact memI x (by omega)
  have frameF : ∀ address, (∀ x, x ≤ WB → address ≠ pA D x) →
      sF.getMem address = state.getMem address := by
    intro address outside
    rw [fF.2.2.1, x13I, if_neg (outside _ le_rfl),
      frameI address (fun y _ h2 => outside y (by omega)), fH.2.2.2.2.2.2.1]
  have x11F : sF.getReg .x11 = wordAddress X (16 + 16 * 1) := by
    rw [fF.2.2.2 .x11 (by decide), regsI .x11 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), fH.2.2.1, r11,
      show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, wa_add]
  have x12F : sF.getReg .x12 = limbA X L1 := by
    rw [fF.2.2.2 .x12 (by decide), regIH .x12 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), r12]
  have cmp : BitVec.ult (sF.getReg .x11) (sF.getReg .x12) = decide (1 < (L1 + 1) / 2) := by
    rw [x11F, x12F, limbA, wa_ult sX _ _ (by omega) (by omega)]
    by_cases h : 1 < (L1 + 1) / 2
    · rw [decide_eq_true (by omega), decide_eq_true h]
    · rw [decide_eq_false (by omega), decide_eq_false h]
  have regF : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x9 →
      reg ≠ .x11 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → sF.getReg reg = state.getReg reg := by
    intro reg a b c d e f g h k l
    rw [fF.2.2.2 reg e, regIH reg a b c d f g h k l]
  have xmemF : ∀ k < L1, sF.getMem (limbA X k) = BitVec.ofNat 64 (E k) := by
    intro k hk
    rw [frameF _ (fun y _ => limbA_pA_ne sX sD sep k y (by omega) (by omega)), xmem k hk]
  have bmemF : ∀ x < WB, sF.getMem (bA D x) = BitVec.ofNat 64 (Bf x) := by
    intro x hx
    rw [frameF _ (fun y _ e => pA_bA sD y x (by omega) (by omega) e.symm), bmem x hx]
  have run0 := (runH.thenDo runI).thenDo runF
  by_cases last : (L1 + 1) / 2 = 1
  · have run2 := run_bltu_fall sF 2271 .x11 .x12 (BitVec.ofInt 13 (-2436)) fF.1 (by decide) rfl
      (by rw [cmp]; simp; omega)
    let s2 := sF.setPC (BitVec.ofNat 64 (4096 + 4 * (2271 + 1)))
    have run3 := run_jal0' s2 2272 (BitVec.ofInt 21 (-2328)) rfl (by decide) rfl
    have run := (run0.thenDo run2).thenDo run3
    refine ⟨_, _, _, run, by rw [last]; ring_nf; omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [jal0_pc']; show (BitVec.ofNat 64 (4096 + 4 * (2271 + 1))) + _ = _; decide
    · rw [jal0_regs', reg_pc, fF.2.2.2 .x13 (by decide), x13I, last, Nat.sub_self, Nat.zero_add]
    · intro x hx; rw [jal0_mem', mem_pc, last]; exact memF x (by omega)
    · intro address outside
      rw [jal0_mem', mem_pc, frameF address (fun y h2 => outside y (by omega))]
    · intro reg a b c d e f g h k l; rw [jal0_regs', reg_pc, regF reg a b c d e f g h k l]
  · have run2 := run_bltu_taken sF 2271 .x11 .x12 (BitVec.ofInt 13 (-2436)) fF.1 (by decide) rfl
      (by rw [cmp]; simp; omega)
    let s2 := sF.setPC (sF.pc + signExtend13 (BitVec.ofInt 13 (-2436)))
    have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 1662) := by
      show (rowFoot sI).pc + _ = _; rw [fF.1]; decide
    obtain ⟨finish, steps, run3, p3, x13f, mem3, frame3, regs3⟩ :=
      run_rows D X sD sX sep L1 hL1 E hE Bf hB WB hWB room P0 hP0 (fun _ _ => rfl)
        ((L1 + 1) / 2 - 1) 1 s2 (by omega) (by omega) pc2
        (by rw [reg_pc, regF .x10 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide), r10])
        (by rw [reg_pc, x11F]) (by rw [reg_pc, x12F])
        (by rw [reg_pc, fF.2.1, regIH .x7 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide), r7, pA_succ])
        (by rw [reg_pc, regF .x8 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide), r8])
        (by intro k hk; rw [mem_pc, xmemF k hk]) (by intro x hx; rw [mem_pc, bmemF x hx])
        (by intro x hx; rw [mem_pc, memF x (by omega)])
    have run := (run0.thenDo run2).thenDo run3
    refine ⟨finish, _, _, run, ?_, p3, x13f, mem3, ?_, ?_⟩
    · obtain ⟨m, hm⟩ : ∃ m, (L1 + 1) / 2 = m + 1 := ⟨(L1 + 1) / 2 - 1, by omega⟩
      rw [hm, show m + 1 - 1 = m by omega]; ring_nf; omega
    · intro address outside
      rw [frame3 address outside, mem_pc, frameF address (fun y h2 => outside y (by omega))]
    · intro reg a b c d e f g h k l
      rw [regs3 reg a b c d e f g h k l, reg_pc, regF reg a b c d e f g h k l]

end HermiteSVP.RiscvCandidate.MulWide
