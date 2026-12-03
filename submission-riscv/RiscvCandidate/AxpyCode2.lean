import RiscvCandidate.AxpyCode
import RiscvCandidate.ProgramFast

/-!
Machine segments of the second fused-update core at image indices 2052..2131 (entered by the
jump at 1556): unmasked first-pass loops over the common prefix and over the longer operand's
tail, and a second pass that also tracks the end of the last nonzero digit.
-/
namespace HermiteSVP.RiscvCandidate.Axpy

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDiv
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-! ### Setup -/

theorem min_word (a b m : Nat) (ha : a < 2 ^ 20) (hb : b < 2 ^ 20) (hm : m = max a b) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 m + BitVec.ofNat 64 b = BitVec.ofNat 64 (min a b) := by
  subst hm
  by_cases h : a ≤ b
  · rw [max_eq_right h, min_eq_left h]; bv_omega
  · rw [max_eq_left (by omega), min_eq_right (by omega)]; bv_omega

def setup2Instructions : List Instr :=
  [.SLLI .x12 .x12 3, .SLLI .x13 .x13 3, .SUB .x14 .x12 .x13, .SLTU .x15 .x13 .x12, .SUB .x15 .x0 .x15,
   .AND .x14 .x14 .x15, .SUB .x15 .x12 .x14, .ADD .x14 .x14 .x13,
   .ADDI .x6 .x10 16, .ADDI .x7 .x11 16, .ADD .x12 .x12 .x6, .ADD .x13 .x13 .x7,
   .ADD .x14 .x14 .x6, .ADD .x15 .x15 .x6, .ADDI .x4 .x0 0, .ADDI .x3 .x0 (BitVec.ofInt 12 (-1)),
   .SRLI .x3 .x3 32]
def setup2 (state : State) : State := setup2Instructions.foldl execInstrBr state

/-- The shifted-length difference mask: `d = 8·(LT - LS)` when `LS < LT`, else `0`. -/
theorem setup_dmax (a b : Nat) (ha : a ≤ 256) (hb : b ≤ 256) (base : BitVec 64) :
    ((BitVec.ofNat 64 a * 8#64 - BitVec.ofNat 64 b * 8#64) &&&
        (0#64 - if BitVec.ult (BitVec.ofNat 64 b * 8#64) (BitVec.ofNat 64 a * 8#64) then (1 : BitVec 64) else 0)) +
      BitVec.ofNat 64 b * 8#64 + base = BitVec.ofNat 64 (8 * max a b) + base := by
  have e1 : BitVec.ofNat 64 a * 8#64 = BitVec.ofNat 64 (8 * a) := by bv_omega
  have e2 : BitVec.ofNat 64 b * 8#64 = BitVec.ofNat 64 (8 * b) := by bv_omega
  rw [e1, e2, max_word (8 * a) (8 * b) (by omega) (by omega)]
  congr 2; omega

theorem setup_dmin (a b : Nat) (ha : a ≤ 256) (hb : b ≤ 256) (base : BitVec 64) :
    BitVec.ofNat 64 a * 8#64 - ((BitVec.ofNat 64 a * 8#64 - BitVec.ofNat 64 b * 8#64) &&&
        (0#64 - if BitVec.ult (BitVec.ofNat 64 b * 8#64) (BitVec.ofNat 64 a * 8#64) then (1 : BitVec 64) else 0)) +
      base = BitVec.ofNat 64 (8 * min a b) + base := by
  have e1 : BitVec.ofNat 64 a * 8#64 = BitVec.ofNat 64 (8 * a) := by bv_omega
  have e2 : BitVec.ofNat 64 b * 8#64 = BitVec.ofNat 64 (8 * b) := by bv_omega
  have m := max_word (8 * a) (8 * b) (by omega) (by omega)
  rw [e1, e2]
  generalize hd : ((BitVec.ofNat 64 (8 * a) - BitVec.ofNat 64 (8 * b)) &&&
    (0#64 - if BitVec.ult (BitVec.ofNat 64 (8 * b)) (BitVec.ofNat 64 (8 * a)) then (1 : BitVec 64) else 0)) = d at m
  have hmx : d = BitVec.ofNat 64 (max (8 * a) (8 * b)) - BitVec.ofNat 64 (8 * b) := by rw [← m]; bv_omega
  rw [hmx]
  by_cases h : a ≤ b
  · rw [max_eq_right (by omega), min_eq_left h]; bv_omega
  · rw [max_eq_left (by omega), min_eq_right (by omega)]; bv_omega

theorem setup_addr (T L : Nat) : BitVec.ofNat 64 (8 * L) + (workSlot T + 16#64) = tAddr T L := by
  unfold tAddr wordAddress; bv_omega

set_option maxRecDepth 100000 in
theorem setup2_fields (state : State) (T S LT LS : Nat) (hT : LT ≤ 256) (hS : LS ≤ 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2052))
    (r10 : state.getReg .x10 = workSlot T) (r11 : state.getReg .x11 = workSlot S)
    (r12 : state.getReg .x12 = BitVec.ofNat 64 LT) (r13 : state.getReg .x13 = BitVec.ofNat 64 LS) :
    (setup2 state).pc = BitVec.ofNat 64 (4096 + 4 * 2069) ∧
    (setup2 state).getReg .x12 = tAddr T LT ∧
    (setup2 state).getReg .x13 = tAddr S LS ∧
    (setup2 state).getReg .x14 = tAddr T (max LT LS) ∧
    (setup2 state).getReg .x15 = tAddr T (min LT LS) ∧
    (setup2 state).getReg .x6 = tAddr T 0 ∧
    (setup2 state).getReg .x7 = tAddr S 0 ∧
    (setup2 state).getReg .x4 = 0#64 ∧
    (setup2 state).getReg .x3 = mask32 ∧
    (∀ address, (setup2 state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
      reg ≠ .x15 → (setup2 state).getReg reg = state.getReg reg) := by
  simp only [setup2, setup2Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r10, r11, r12, r13,
    ext16, reg_zero, shl3]
  refine ⟨by bv_omega, ?_, ?_, ?_, ?_, ?_, ?_, rfl, by decide, fun _ => trivial, ?_⟩
  · rw [← setup_addr T LT]; bv_omega
  · rw [← setup_addr S LS]; bv_omega
  · rw [← setup_addr T (max LT LS), ← setup_dmax LT LS hT hS]
  · rw [← setup_addr T (min LT LS), ← setup_dmin LT LS hT hS]
  · unfold tAddr wordAddress; rfl
  · unfold tAddr wordAddress; rfl
  · intro reg h3 h4 h6 h7 h12 h13 h14 h15; cases reg <;> simp_all [reg_zero]

theorem run_setup2 (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2052)) :
    Runs Program.image state (setup2 state) 17 17 := by
  apply run_path setup2Instructions [2052,2053,2054,2055,2056,2057,2058,2059,2060,2061,2062,2063,
    2064,2065,2066,2067,2068] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [setup2Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-! ### First pass, cLoop loop -/

def cLoopInstructions : List Instr := [.LD .x8 .x6 0, .LD .x11 .x7 0, .MUL .x11 .x9 .x11, .ADD .x8 .x8 .x11, .ADD .x8 .x8 .x4,
   .AND .x11 .x8 .x3, .SD .x6 .x11 0, .SRAI .x4 .x8 32, .ADDI .x6 .x6 8, .ADDI .x7 .x7 8]
def cLoopBody (state : State) : State := cLoopInstructions.foldl execInstrBr state
def cLoopAcc (state : State) : BitVec 64 := state.getMem (state.getReg .x6) + state.getReg .x9 * state.getMem (state.getReg .x7) + state.getReg .x4

theorem cLoopBody_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2070)) :
    (cLoopBody state).pc = BitVec.ofNat 64 (4096 + 4 * 2080) ∧
    (cLoopBody state).getReg .x4 = BitVec.sshiftRight (cLoopAcc state) 32 ∧
    (cLoopBody state).getReg .x6 = state.getReg .x6 + 8#64 ∧
    (cLoopBody state).getReg .x7 = state.getReg .x7 + 8#64 ∧
    (∀ address, (cLoopBody state).getMem address =
      if address = state.getReg .x6 then cLoopAcc state &&& state.getReg .x3 else state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 →
      (cLoopBody state).getReg reg = state.getReg reg) := by
  simp only [cLoopBody, cLoopInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero, cLoopAcc]
  refine ⟨?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | bv_omega)
  intro reg h4 h6 h7 h8 h11; cases reg <;> simp_all [reg_zero]

theorem run_cLoopBody (state : State) (T S j : Nat) (hT : T < 288) (hS : S < 288) (hj : j < 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2070))
    (r6 : state.getReg .x6 = tAddr T j) (r7 : state.getReg .x7 = tAddr S j) :
    Runs Program.image state (cLoopBody state) 10 13 := by
  have h := run_pathPriced cLoopInstructions [2070,2071,2072,2073,2074,2075,2076,2077,2078,2079] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [cLoopInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      all_goals first
        | rfl
        | (refine load_valid _ _ _ _ T (16 + 8 * j) hT (by omega) (by omega) ?_
           simp [cLoopInstructions, execInstrBr, reg_pc, reg_set, r6, ext0', tAddr]; done)
        | (refine load_valid _ _ _ _ S (16 + 8 * j) hS (by omega) (by omega) ?_
           simp [cLoopInstructions, execInstrBr, reg_pc, reg_set, r7, ext0', tAddr]; done)
        | (refine store_valid _ _ _ _ T (16 + 8 * j) hT (by omega) (by omega) ?_
           simp [cLoopInstructions, execInstrBr, reg_pc, reg_set, r6, ext0', tAddr]; done))
  exact h

/-! ### First pass, tLoop loop -/

def tLoopInstructions : List Instr := [.LD .x8 .x6 0, .ADD .x8 .x8 .x4, .AND .x11 .x8 .x3, .SD .x6 .x11 0, .SRAI .x4 .x8 32,
   .ADDI .x6 .x6 8]
def tLoopBody (state : State) : State := tLoopInstructions.foldl execInstrBr state
def tLoopAcc (state : State) : BitVec 64 := state.getMem (state.getReg .x6) + state.getReg .x4

theorem tLoopBody_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2082)) :
    (tLoopBody state).pc = BitVec.ofNat 64 (4096 + 4 * 2088) ∧
    (tLoopBody state).getReg .x4 = BitVec.sshiftRight (tLoopAcc state) 32 ∧
    (tLoopBody state).getReg .x6 = state.getReg .x6 + 8#64 ∧
    (tLoopBody state).getReg .x7 = state.getReg .x7 ∧
    (∀ address, (tLoopBody state).getMem address =
      if address = state.getReg .x6 then tLoopAcc state &&& state.getReg .x3 else state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 →
      (tLoopBody state).getReg reg = state.getReg reg) := by
  simp only [tLoopBody, tLoopInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero, tLoopAcc]
  refine ⟨?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | bv_omega)
  intro reg h4 h6 h7 h8 h11; cases reg <;> simp_all [reg_zero]

theorem run_tLoopBody (state : State) (T S j : Nat) (hT : T < 288) (hS : S < 288) (hj : j < 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2082))
    (r6 : state.getReg .x6 = tAddr T j) :
    Runs Program.image state (tLoopBody state) 6 6 := by
  have h := run_pathPriced tLoopInstructions [2082,2083,2084,2085,2086,2087] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [tLoopInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      all_goals first
        | rfl
        | (refine load_valid _ _ _ _ T (16 + 8 * j) hT (by omega) (by omega) ?_
           simp [tLoopInstructions, execInstrBr, reg_pc, reg_set, r6, ext0', tAddr]; done)
        | (refine load_valid _ _ _ _ S (16 + 8 * j) hS (by omega) (by omega) ?_
           simp [tLoopInstructions, execInstrBr, reg_pc, reg_set, r7, ext0', tAddr]; done)
        | (refine store_valid _ _ _ _ T (16 + 8 * j) hT (by omega) (by omega) ?_
           simp [tLoopInstructions, execInstrBr, reg_pc, reg_set, r6, ext0', tAddr]; done))
  exact h

/-! ### First pass, sLoop loop -/

def sLoopInstructions : List Instr := [.LD .x11 .x7 0, .MUL .x11 .x9 .x11, .ADD .x8 .x11 .x4, .AND .x11 .x8 .x3, .SD .x6 .x11 0,
   .SRAI .x4 .x8 32, .ADDI .x6 .x6 8, .ADDI .x7 .x7 8]
def sLoopBody (state : State) : State := sLoopInstructions.foldl execInstrBr state
def sLoopAcc (state : State) : BitVec 64 := state.getReg .x9 * state.getMem (state.getReg .x7) + state.getReg .x4

theorem sLoopBody_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2090)) :
    (sLoopBody state).pc = BitVec.ofNat 64 (4096 + 4 * 2098) ∧
    (sLoopBody state).getReg .x4 = BitVec.sshiftRight (sLoopAcc state) 32 ∧
    (sLoopBody state).getReg .x6 = state.getReg .x6 + 8#64 ∧
    (sLoopBody state).getReg .x7 = state.getReg .x7 + 8#64 ∧
    (∀ address, (sLoopBody state).getMem address =
      if address = state.getReg .x6 then sLoopAcc state &&& state.getReg .x3 else state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 →
      (sLoopBody state).getReg reg = state.getReg reg) := by
  simp only [sLoopBody, sLoopInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero, sLoopAcc]
  refine ⟨?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | bv_omega)
  intro reg h4 h6 h7 h8 h11; cases reg <;> simp_all [reg_zero]

theorem run_sLoopBody (state : State) (T S j : Nat) (hT : T < 288) (hS : S < 288) (hj : j < 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2090))
    (r6 : state.getReg .x6 = tAddr T j) (r7 : state.getReg .x7 = tAddr S j) :
    Runs Program.image state (sLoopBody state) 8 11 := by
  have h := run_pathPriced sLoopInstructions [2090,2091,2092,2093,2094,2095,2096,2097] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [sLoopInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      all_goals first
        | rfl
        | (refine load_valid _ _ _ _ T (16 + 8 * j) hT (by omega) (by omega) ?_
           simp [sLoopInstructions, execInstrBr, reg_pc, reg_set, r6, ext0', tAddr]; done)
        | (refine load_valid _ _ _ _ S (16 + 8 * j) hS (by omega) (by omega) ?_
           simp [sLoopInstructions, execInstrBr, reg_pc, reg_set, r7, ext0', tAddr]; done)
        | (refine store_valid _ _ _ _ T (16 + 8 * j) hT (by omega) (by omega) ?_
           simp [sLoopInstructions, execInstrBr, reg_pc, reg_set, r6, ext0', tAddr]; done))
  exact h

open AxpyMath ExactDivMath in
theorem run_cLoop (T S LT LS m : ℕ) (hT : T < 288) (hS : S < 288) (TS : T ≠ S)
    (hLT : LT ≤ 256) (hLS : LS ≤ 256) (hm1 : m ≤ LT) (hm2 : m ≤ LS) (tf sf : ℕ → ℕ) (ht : ∀ x, tf x < B) (hs : ∀ x, sf x < B)
    (e : ℤ) (E : ℕ) (he1 : -(E : ℤ) ≤ e) (he2 : e ≤ E) (hE : E ≤ 2 ^ 30) :
    ∀ (count j : ℕ) (state : State), j + count = m → 0 < count → 
      state.pc = BitVec.ofNat 64 (4096 + 4 * 2070) → state.getReg .x3 = mask32 →
      state.getReg .x9 = BitVec.ofInt 64 e → state.getReg .x15 = tAddr T m →
      state.getReg .x6 = tAddr T j → state.getReg .x7 = tAddr S j →
      state.getReg .x4 = BitVec.ofInt 64 (p1 (fz tf LT) (fz sf LS) e j).2 →
      (∀ x < j, state.getMem (tAddr T x) = BitVec.ofNat 64 ((p1 (fz tf LT) (fz sf LS) e j).1 x)) →
      (∀ x, j ≤ x → x < LT → state.getMem (tAddr T x) = BitVec.ofNat 64 (tf x)) →
      (∀ x < LS, state.getMem (tAddr S x) = BitVec.ofNat 64 (sf x)) →
      ∃ finish steps, Runs Program.image state finish steps (14 * count) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * (2080 + 1)) ∧
        finish.getReg .x4 = BitVec.ofInt 64 (p1 (fz tf LT) (fz sf LS) e m).2 ∧
        finish.getReg .x6 = tAddr T m ∧ finish.getReg .x7 = tAddr S m ∧
        (∀ x < m, finish.getMem (tAddr T x) = BitVec.ofNat 64 ((p1 (fz tf LT) (fz sf LS) e m).1 x)) ∧
        (∀ address, (∀ x < m, address ≠ tAddr T x) → finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 →
          finish.getReg reg = state.getReg reg) := by
  have hF : ∀ x, fz tf LT x < B := by intro x; unfold fz; split <;> [exact ht x; exact B_pos]
  have hG : ∀ x, fz sf LS x < B := by intro x; unfold fz; split <;> [exact hs x; exact B_pos]
  intro count
  induction count with
  | zero => intro j state h0 h; omega
  | succ count ih =>
    intro j state total _  pc r3 r9 rEnd r6 r7 r4 memW memT memS
    have f1 := cLoopBody_fields state pc
    have run1 := run_cLoopBody state T S j hT hS (by omega) pc r6 r7
    let s1 := cLoopBody state
    have regs1 := f1.2.2.2.2.2
    obtain ⟨_, _, c1, c2⟩ := p1_spec (fz tf LT) (fz sf LS) e E hF hG he1 he2 j
    set c := (p1 (fz tf LT) (fz sf LS) e j).2 with hc
    set W := (p1 (fz tf LT) (fz sf LS) e j).1 with hW
    set a : ℤ := (fz tf LT j : ℤ) + e * (fz sf LS j : ℤ) + c with ha
    have acc : cLoopAcc state = BitVec.ofInt 64 a := by
      have e1 : fz tf LT j = tf j := by unfold fz; rw [if_pos (by omega)]
      have e2 : fz sf LS j = sf j := by unfold fz; rw [if_pos (by omega)]
      unfold cLoopAcc
      rw [r6, r7, memT j le_rfl (by omega), memS j (by omega), r9, r4, acc_word, ← e1, ← e2]
    have bounds : -2^63 ≤ a ∧ a < 2^63 := by
      have hft := hF j; have hgs := hG j
      rw [B_eq] at hft hgs
      have : e * (fz sf LS j : ℤ) ≤ E * 4294967295 := by
        have : (fz sf LS j : ℤ) ≤ 4294967295 := by omega
        have : (0 : ℤ) ≤ fz sf LS j := by positivity
        nlinarith
      have : -(E * 4294967295 : ℤ) ≤ e * (fz sf LS j : ℤ) := by
        have : (fz sf LS j : ℤ) ≤ 4294967295 := by omega
        have : (0 : ℤ) ≤ fz sf LS j := by positivity
        nlinarith
      constructor <;> omega
    have step : p1 (fz tf LT) (fz sf LS) e (j + 1) =
        (Function.update W j (a % 4294967296).toNat, a / 4294967296) := rfl
    have newCarry : s1.getReg .x4 = BitVec.ofInt 64 (p1 (fz tf LT) (fz sf LS) e (j + 1)).2 := by
      rw [f1.2.1, acc, sra_ofInt a bounds.1 bounds.2, step]
    have digit : cLoopAcc state &&& state.getReg .x3 = BitVec.ofNat 64 ((a % 4294967296).toNat) := by
      rw [acc, r3, mask_ofInt]
    have mem1 : ∀ x < j + 1, s1.getMem (tAddr T x) =
        BitVec.ofNat 64 ((p1 (fz tf LT) (fz sf LS) e (j + 1)).1 x) := by
      intro x hx
      rw [f1.2.2.2.2.1, step]
      dsimp only
      by_cases hxj : x = j
      · subst hxj; rw [if_pos r6.symm, digit, Function.update_self]
      · rw [if_neg (by rw [r6]; exact tAddr_ne T x j hT (by omega) (by omega) hxj),
          Function.update_of_ne hxj, memW x (by omega)]
    have frame1 : ∀ address, address ≠ tAddr T j → s1.getMem address = state.getMem address := by
      intro address h; rw [f1.2.2.2.2.1, r6, if_neg h]
    have memT1 : ∀ x, j + 1 ≤ x → x < LT → s1.getMem (tAddr T x) = BitVec.ofNat 64 (tf x) := by
      intro x h1 h2
      rw [frame1 _ (tAddr_ne T x j hT (by omega) (by omega) (by omega)), memT x (by omega) h2]
    have memS1 : ∀ x < LS, s1.getMem (tAddr S x) = BitVec.ofNat 64 (sf x) := by
      intro x hx
      rw [frame1 _ (tAddr_cross T S j x hT hS (by omega) (by omega) TS).symm, memS x hx]
    have x6 : s1.getReg .x6 = tAddr T (j + 1) := by rw [f1.2.2.1, r6, tAddr_succ]
    have x7 : s1.getReg .x7 = tAddr S (j + 1) := by rw [f1.2.2.2.1, r7, tAddr_succ]
    have keep : ∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 →
        s1.getReg reg = state.getReg reg := regs1
    have xEnd : s1.getReg .x15 = tAddr T m := by
      rw [keep .x15 (by decide) (by decide) (by decide) (by decide) (by decide), rEnd]
    by_cases last : count = 0
    · subst last
      have same : s1.getReg .x6 = s1.getReg .x15 := by
        rw [x6, xEnd, show j + 1 = m by omega]
      have run2 := run_bne_fall s1 2080 .x6 .x15 _ f1.1 (by decide) rfl same
      refine ⟨_, _, run1.thenDo run2, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, newCarry, show j + 1 = m by omega]
      · rw [reg_pc, x6, show j + 1 = m by omega]
      · rw [reg_pc, x7]; rw [show j + 1 = m by omega]
      · intro x hx
        rw [mem_pc, ← show j + 1 = m by omega]
        exact mem1 x (by omega)
      · intro address outside
        rw [mem_pc, frame1 address (outside _ (by omega))]
      · intro reg h4 h6 h7 h8 h11
        rw [reg_pc, keep reg h4 h6 h7 h8 h11]
    · have different : s1.getReg .x6 ≠ s1.getReg .x15 := by
        rw [x6, xEnd]; exact tAddr_ne T _ _ hT (by omega) (by omega) (by omega)
      have run2 := run_bne_taken s1 2080 .x6 .x15 _ f1.1 (by decide) rfl different
      let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-40)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 2070) := by
        show (cLoopBody state).pc + signExtend13 (BitVec.ofInt 13 (-40)) = _
        rw [f1.1]; decide
      have k : ∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 →
          s2.getReg reg = state.getReg reg := by
        intro reg a b c d e; rw [reg_pc]; exact keep reg a b c d e
      obtain ⟨finish, steps, run3, p3, c3, f6, f7, mem3, frame3, regs3⟩ :=
        ih (j + 1) s2 (by omega) (by omega)  pc2
        (by rw [k .x3 (by decide) (by decide) (by decide) (by decide) (by decide), r3])
        (by rw [k .x9 (by decide) (by decide) (by decide) (by decide) (by decide), r9])
        (by rw [reg_pc, xEnd]) (by rw [reg_pc, x6]) (by rw [reg_pc, x7]) (by rw [reg_pc, newCarry])
        (by intro x hx; rw [mem_pc, mem1 x hx]) (by intro x h1 h2; rw [mem_pc, memT1 x h1 h2])
        (by intro x hx; rw [mem_pc, memS1 x hx])
      have run := (run1.thenDo run2).thenDo run3
      rw [show 13 + 1 + 14 * count = 14 * (count + 1) by ring] at run
      refine ⟨finish, _, run, p3, c3, f6, f7, mem3, ?_, ?_⟩
      · intro address outside
        rw [frame3 address outside, mem_pc, frame1 address (outside _ (by omega))]
      · intro reg h4 h6 h7 h8 h11
        rw [regs3 reg h4 h6 h7 h8 h11, k reg h4 h6 h7 h8 h11]

open AxpyMath ExactDivMath in
theorem run_tLoop (T S LT LS m : ℕ) (hT : T < 288) (hS : S < 288) (TS : T ≠ S)
    (hLT : LT ≤ 256) (hLS : LS ≤ 256) (hm : m = LT) (tf sf : ℕ → ℕ) (ht : ∀ x, tf x < B) (hs : ∀ x, sf x < B)
    (e : ℤ) (E : ℕ) (he1 : -(E : ℤ) ≤ e) (he2 : e ≤ E) (hE : E ≤ 2 ^ 30) :
    ∀ (count j : ℕ) (state : State), j + count = m → 0 < count → LS ≤ j →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 2082) → state.getReg .x3 = mask32 →
      state.getReg .x9 = BitVec.ofInt 64 e → state.getReg .x12 = tAddr T m →
      state.getReg .x6 = tAddr T j → state.getReg .x7 = tAddr S LS →
      state.getReg .x4 = BitVec.ofInt 64 (p1 (fz tf LT) (fz sf LS) e j).2 →
      (∀ x < j, state.getMem (tAddr T x) = BitVec.ofNat 64 ((p1 (fz tf LT) (fz sf LS) e j).1 x)) →
      (∀ x, j ≤ x → x < LT → state.getMem (tAddr T x) = BitVec.ofNat 64 (tf x)) →
      (∀ x < LS, state.getMem (tAddr S x) = BitVec.ofNat 64 (sf x)) →
      ∃ finish steps, Runs Program.image state finish steps (7 * count) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * (2088 + 1)) ∧
        finish.getReg .x4 = BitVec.ofInt 64 (p1 (fz tf LT) (fz sf LS) e m).2 ∧
        finish.getReg .x6 = tAddr T m ∧ finish.getReg .x7 = tAddr S LS ∧
        (∀ x < m, finish.getMem (tAddr T x) = BitVec.ofNat 64 ((p1 (fz tf LT) (fz sf LS) e m).1 x)) ∧
        (∀ address, (∀ x < m, address ≠ tAddr T x) → finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 →
          finish.getReg reg = state.getReg reg) := by
  have hF : ∀ x, fz tf LT x < B := by intro x; unfold fz; split <;> [exact ht x; exact B_pos]
  have hG : ∀ x, fz sf LS x < B := by intro x; unfold fz; split <;> [exact hs x; exact B_pos]
  intro count
  induction count with
  | zero => intro j state h0 h; omega
  | succ count ih =>
    intro j state total _ hj0 pc r3 r9 rEnd r6 r7 r4 memW memT memS
    have f1 := tLoopBody_fields state pc
    have run1 := run_tLoopBody state T S j hT hS (by omega) pc r6
    let s1 := tLoopBody state
    have regs1 := f1.2.2.2.2.2
    obtain ⟨_, _, c1, c2⟩ := p1_spec (fz tf LT) (fz sf LS) e E hF hG he1 he2 j
    set c := (p1 (fz tf LT) (fz sf LS) e j).2 with hc
    set W := (p1 (fz tf LT) (fz sf LS) e j).1 with hW
    set a : ℤ := (fz tf LT j : ℤ) + e * (fz sf LS j : ℤ) + c with ha
    have acc : tLoopAcc state = BitVec.ofInt 64 a := by
      have e1 : fz tf LT j = tf j := by unfold fz; rw [if_pos (by omega)]
      have e2 : fz sf LS j = 0 := by unfold fz; rw [if_neg (by omega)]
      unfold tLoopAcc
      rw [r6, memT j le_rfl (by omega), r4, ha, e1, e2]
      push_cast
      rw [mul_zero, add_zero, BitVec.ofInt_add, BitVec.ofInt_natCast]
    have bounds : -2^63 ≤ a ∧ a < 2^63 := by
      have hft := hF j; have hgs := hG j
      rw [B_eq] at hft hgs
      have : e * (fz sf LS j : ℤ) ≤ E * 4294967295 := by
        have : (fz sf LS j : ℤ) ≤ 4294967295 := by omega
        have : (0 : ℤ) ≤ fz sf LS j := by positivity
        nlinarith
      have : -(E * 4294967295 : ℤ) ≤ e * (fz sf LS j : ℤ) := by
        have : (fz sf LS j : ℤ) ≤ 4294967295 := by omega
        have : (0 : ℤ) ≤ fz sf LS j := by positivity
        nlinarith
      constructor <;> omega
    have step : p1 (fz tf LT) (fz sf LS) e (j + 1) =
        (Function.update W j (a % 4294967296).toNat, a / 4294967296) := rfl
    have newCarry : s1.getReg .x4 = BitVec.ofInt 64 (p1 (fz tf LT) (fz sf LS) e (j + 1)).2 := by
      rw [f1.2.1, acc, sra_ofInt a bounds.1 bounds.2, step]
    have digit : tLoopAcc state &&& state.getReg .x3 = BitVec.ofNat 64 ((a % 4294967296).toNat) := by
      rw [acc, r3, mask_ofInt]
    have mem1 : ∀ x < j + 1, s1.getMem (tAddr T x) =
        BitVec.ofNat 64 ((p1 (fz tf LT) (fz sf LS) e (j + 1)).1 x) := by
      intro x hx
      rw [f1.2.2.2.2.1, step]
      dsimp only
      by_cases hxj : x = j
      · subst hxj; rw [if_pos r6.symm, digit, Function.update_self]
      · rw [if_neg (by rw [r6]; exact tAddr_ne T x j hT (by omega) (by omega) hxj),
          Function.update_of_ne hxj, memW x (by omega)]
    have frame1 : ∀ address, address ≠ tAddr T j → s1.getMem address = state.getMem address := by
      intro address h; rw [f1.2.2.2.2.1, r6, if_neg h]
    have memT1 : ∀ x, j + 1 ≤ x → x < LT → s1.getMem (tAddr T x) = BitVec.ofNat 64 (tf x) := by
      intro x h1 h2
      rw [frame1 _ (tAddr_ne T x j hT (by omega) (by omega) (by omega)), memT x (by omega) h2]
    have memS1 : ∀ x < LS, s1.getMem (tAddr S x) = BitVec.ofNat 64 (sf x) := by
      intro x hx
      rw [frame1 _ (tAddr_cross T S j x hT hS (by omega) (by omega) TS).symm, memS x hx]
    have x6 : s1.getReg .x6 = tAddr T (j + 1) := by rw [f1.2.2.1, r6, tAddr_succ]
    have x7 : s1.getReg .x7 = tAddr S LS := by rw [f1.2.2.2.1, r7]
    have keep : ∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 →
        s1.getReg reg = state.getReg reg := regs1
    have xEnd : s1.getReg .x12 = tAddr T m := by
      rw [keep .x12 (by decide) (by decide) (by decide) (by decide) (by decide), rEnd]
    by_cases last : count = 0
    · subst last
      have same : s1.getReg .x6 = s1.getReg .x12 := by
        rw [x6, xEnd, show j + 1 = m by omega]
      have run2 := run_bne_fall s1 2088 .x6 .x12 _ f1.1 (by decide) rfl same
      refine ⟨_, _, run1.thenDo run2, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, newCarry, show j + 1 = m by omega]
      · rw [reg_pc, x6, show j + 1 = m by omega]
      · rw [reg_pc, x7]; 
      · intro x hx
        rw [mem_pc, ← show j + 1 = m by omega]
        exact mem1 x (by omega)
      · intro address outside
        rw [mem_pc, frame1 address (outside _ (by omega))]
      · intro reg h4 h6 h7 h8 h11
        rw [reg_pc, keep reg h4 h6 h7 h8 h11]
    · have different : s1.getReg .x6 ≠ s1.getReg .x12 := by
        rw [x6, xEnd]; exact tAddr_ne T _ _ hT (by omega) (by omega) (by omega)
      have run2 := run_bne_taken s1 2088 .x6 .x12 _ f1.1 (by decide) rfl different
      let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-24)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 2082) := by
        show (tLoopBody state).pc + signExtend13 (BitVec.ofInt 13 (-24)) = _
        rw [f1.1]; decide
      have k : ∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 →
          s2.getReg reg = state.getReg reg := by
        intro reg a b c d e; rw [reg_pc]; exact keep reg a b c d e
      obtain ⟨finish, steps, run3, p3, c3, f6, f7, mem3, frame3, regs3⟩ :=
        ih (j + 1) s2 (by omega) (by omega) (by omega) pc2
        (by rw [k .x3 (by decide) (by decide) (by decide) (by decide) (by decide), r3])
        (by rw [k .x9 (by decide) (by decide) (by decide) (by decide) (by decide), r9])
        (by rw [reg_pc, xEnd]) (by rw [reg_pc, x6]) (by rw [reg_pc, x7]) (by rw [reg_pc, newCarry])
        (by intro x hx; rw [mem_pc, mem1 x hx]) (by intro x h1 h2; rw [mem_pc, memT1 x h1 h2])
        (by intro x hx; rw [mem_pc, memS1 x hx])
      have run := (run1.thenDo run2).thenDo run3
      rw [show 6 + 1 + 7 * count = 7 * (count + 1) by ring] at run
      refine ⟨finish, _, run, p3, c3, f6, f7, mem3, ?_, ?_⟩
      · intro address outside
        rw [frame3 address outside, mem_pc, frame1 address (outside _ (by omega))]
      · intro reg h4 h6 h7 h8 h11
        rw [regs3 reg h4 h6 h7 h8 h11, k reg h4 h6 h7 h8 h11]

open AxpyMath ExactDivMath in
theorem run_sLoop (T S LT LS m : ℕ) (hT : T < 288) (hS : S < 288) (TS : T ≠ S)
    (hLT : LT ≤ 256) (hLS : LS ≤ 256) (hm : m = LS) (tf sf : ℕ → ℕ) (ht : ∀ x, tf x < B) (hs : ∀ x, sf x < B)
    (e : ℤ) (E : ℕ) (he1 : -(E : ℤ) ≤ e) (he2 : e ≤ E) (hE : E ≤ 2 ^ 30) :
    ∀ (count j : ℕ) (state : State), j + count = m → 0 < count → LT ≤ j →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 2090) → state.getReg .x3 = mask32 →
      state.getReg .x9 = BitVec.ofInt 64 e → state.getReg .x13 = tAddr S m →
      state.getReg .x6 = tAddr T j → state.getReg .x7 = tAddr S j →
      state.getReg .x4 = BitVec.ofInt 64 (p1 (fz tf LT) (fz sf LS) e j).2 →
      (∀ x < j, state.getMem (tAddr T x) = BitVec.ofNat 64 ((p1 (fz tf LT) (fz sf LS) e j).1 x)) →
      (∀ x, j ≤ x → x < LT → state.getMem (tAddr T x) = BitVec.ofNat 64 (tf x)) →
      (∀ x < LS, state.getMem (tAddr S x) = BitVec.ofNat 64 (sf x)) →
      ∃ finish steps, Runs Program.image state finish steps (12 * count) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * (2098 + 1)) ∧
        finish.getReg .x4 = BitVec.ofInt 64 (p1 (fz tf LT) (fz sf LS) e m).2 ∧
        finish.getReg .x6 = tAddr T m ∧ finish.getReg .x7 = tAddr S m ∧
        (∀ x < m, finish.getMem (tAddr T x) = BitVec.ofNat 64 ((p1 (fz tf LT) (fz sf LS) e m).1 x)) ∧
        (∀ address, (∀ x < m, address ≠ tAddr T x) → finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 →
          finish.getReg reg = state.getReg reg) := by
  have hF : ∀ x, fz tf LT x < B := by intro x; unfold fz; split <;> [exact ht x; exact B_pos]
  have hG : ∀ x, fz sf LS x < B := by intro x; unfold fz; split <;> [exact hs x; exact B_pos]
  intro count
  induction count with
  | zero => intro j state h0 h; omega
  | succ count ih =>
    intro j state total _ hj0 pc r3 r9 rEnd r6 r7 r4 memW memT memS
    have f1 := sLoopBody_fields state pc
    have run1 := run_sLoopBody state T S j hT hS (by omega) pc r6 r7
    let s1 := sLoopBody state
    have regs1 := f1.2.2.2.2.2
    obtain ⟨_, _, c1, c2⟩ := p1_spec (fz tf LT) (fz sf LS) e E hF hG he1 he2 j
    set c := (p1 (fz tf LT) (fz sf LS) e j).2 with hc
    set W := (p1 (fz tf LT) (fz sf LS) e j).1 with hW
    set a : ℤ := (fz tf LT j : ℤ) + e * (fz sf LS j : ℤ) + c with ha
    have acc : sLoopAcc state = BitVec.ofInt 64 a := by
      have e1 : fz tf LT j = 0 := by unfold fz; rw [if_neg (by omega)]
      have e2 : fz sf LS j = sf j := by unfold fz; rw [if_pos (by omega)]
      unfold sLoopAcc
      rw [r7, memS j (by omega), r9, r4, ha, e1, e2]
      push_cast
      rw [zero_add, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_natCast]
    have bounds : -2^63 ≤ a ∧ a < 2^63 := by
      have hft := hF j; have hgs := hG j
      rw [B_eq] at hft hgs
      have : e * (fz sf LS j : ℤ) ≤ E * 4294967295 := by
        have : (fz sf LS j : ℤ) ≤ 4294967295 := by omega
        have : (0 : ℤ) ≤ fz sf LS j := by positivity
        nlinarith
      have : -(E * 4294967295 : ℤ) ≤ e * (fz sf LS j : ℤ) := by
        have : (fz sf LS j : ℤ) ≤ 4294967295 := by omega
        have : (0 : ℤ) ≤ fz sf LS j := by positivity
        nlinarith
      constructor <;> omega
    have step : p1 (fz tf LT) (fz sf LS) e (j + 1) =
        (Function.update W j (a % 4294967296).toNat, a / 4294967296) := rfl
    have newCarry : s1.getReg .x4 = BitVec.ofInt 64 (p1 (fz tf LT) (fz sf LS) e (j + 1)).2 := by
      rw [f1.2.1, acc, sra_ofInt a bounds.1 bounds.2, step]
    have digit : sLoopAcc state &&& state.getReg .x3 = BitVec.ofNat 64 ((a % 4294967296).toNat) := by
      rw [acc, r3, mask_ofInt]
    have mem1 : ∀ x < j + 1, s1.getMem (tAddr T x) =
        BitVec.ofNat 64 ((p1 (fz tf LT) (fz sf LS) e (j + 1)).1 x) := by
      intro x hx
      rw [f1.2.2.2.2.1, step]
      dsimp only
      by_cases hxj : x = j
      · subst hxj; rw [if_pos r6.symm, digit, Function.update_self]
      · rw [if_neg (by rw [r6]; exact tAddr_ne T x j hT (by omega) (by omega) hxj),
          Function.update_of_ne hxj, memW x (by omega)]
    have frame1 : ∀ address, address ≠ tAddr T j → s1.getMem address = state.getMem address := by
      intro address h; rw [f1.2.2.2.2.1, r6, if_neg h]
    have memT1 : ∀ x, j + 1 ≤ x → x < LT → s1.getMem (tAddr T x) = BitVec.ofNat 64 (tf x) := by
      intro x h1 h2
      rw [frame1 _ (tAddr_ne T x j hT (by omega) (by omega) (by omega)), memT x (by omega) h2]
    have memS1 : ∀ x < LS, s1.getMem (tAddr S x) = BitVec.ofNat 64 (sf x) := by
      intro x hx
      rw [frame1 _ (tAddr_cross T S j x hT hS (by omega) (by omega) TS).symm, memS x hx]
    have x6 : s1.getReg .x6 = tAddr T (j + 1) := by rw [f1.2.2.1, r6, tAddr_succ]
    have x7 : s1.getReg .x7 = tAddr S (j + 1) := by rw [f1.2.2.2.1, r7, tAddr_succ]
    have keep : ∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 →
        s1.getReg reg = state.getReg reg := regs1
    have xEnd : s1.getReg .x13 = tAddr S m := by
      rw [keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide), rEnd]
    by_cases last : count = 0
    · subst last
      have same : s1.getReg .x7 = s1.getReg .x13 := by
        rw [x7, xEnd, show j + 1 = m by omega]
      have run2 := run_bne_fall s1 2098 .x7 .x13 _ f1.1 (by decide) rfl same
      refine ⟨_, _, run1.thenDo run2, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, newCarry, show j + 1 = m by omega]
      · rw [reg_pc, x6, show j + 1 = m by omega]
      · rw [reg_pc, x7]; rw [show j + 1 = m by omega]
      · intro x hx
        rw [mem_pc, ← show j + 1 = m by omega]
        exact mem1 x (by omega)
      · intro address outside
        rw [mem_pc, frame1 address (outside _ (by omega))]
      · intro reg h4 h6 h7 h8 h11
        rw [reg_pc, keep reg h4 h6 h7 h8 h11]
    · have different : s1.getReg .x7 ≠ s1.getReg .x13 := by
        rw [x7, xEnd]; exact tAddr_ne S _ _ hS (by omega) (by omega) (by omega)
      have run2 := run_bne_taken s1 2098 .x7 .x13 _ f1.1 (by decide) rfl different
      let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-32)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 2090) := by
        show (sLoopBody state).pc + signExtend13 (BitVec.ofInt 13 (-32)) = _
        rw [f1.1]; decide
      have k : ∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 →
          s2.getReg reg = state.getReg reg := by
        intro reg a b c d e; rw [reg_pc]; exact keep reg a b c d e
      obtain ⟨finish, steps, run3, p3, c3, f6, f7, mem3, frame3, regs3⟩ :=
        ih (j + 1) s2 (by omega) (by omega) (by omega) pc2
        (by rw [k .x3 (by decide) (by decide) (by decide) (by decide) (by decide), r3])
        (by rw [k .x9 (by decide) (by decide) (by decide) (by decide) (by decide), r9])
        (by rw [reg_pc, xEnd]) (by rw [reg_pc, x6]) (by rw [reg_pc, x7]) (by rw [reg_pc, newCarry])
        (by intro x hx; rw [mem_pc, mem1 x hx]) (by intro x h1 h2; rw [mem_pc, memT1 x h1 h2])
        (by intro x hx; rw [mem_pc, memS1 x hx])
      have run := (run1.thenDo run2).thenDo run3
      rw [show 11 + 1 + 12 * count = 12 * (count + 1) by ring] at run
      refine ⟨finish, _, run, p3, c3, f6, f7, mem3, ?_, ?_⟩
      · intro address outside
        rw [frame3 address outside, mem_pc, frame1 address (outside _ (by omega))]
      · intro reg h4 h6 h7 h8 h11
        rw [regs3 reg h4 h6 h7 h8 h11, k reg h4 h6 h7 h8 h11]

/-! ### Between the passes -/

def mid2Instructions : List Instr :=
  [.SRAI .x15 .x4 63, .XOR .x4 .x4 .x15, .SUB .x4 .x4 .x15, .ADDI .x6 .x10 16, .ADDI .x8 .x0 0,
   .ADDI .x12 .x14 0, .ADDI .x14 .x10 16]
def mid2End (state : State) : State := mid2Instructions.foldl execInstrBr state

theorem mid2End_fields (state : State) (T : Nat) (c : ℤ) (hc1 : -2^62 ≤ c) (hc2 : c < 2^62)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2099))
    (r4 : state.getReg .x4 = BitVec.ofInt 64 c) (r10 : state.getReg .x10 = workSlot T) :
    (mid2End state).pc = BitVec.ofNat 64 (4096 + 4 * 2106) ∧
    (mid2End state).getReg .x15 = BitVec.ofInt 64 (signMask c) ∧
    (mid2End state).getReg .x4 = BitVec.ofInt 64 |c| ∧
    (mid2End state).getReg .x6 = tAddr T 0 ∧
    (mid2End state).getReg .x8 = BitVec.ofInt 64 0 ∧
    (mid2End state).getReg .x12 = state.getReg .x14 ∧
    (mid2End state).getReg .x14 = tAddr T 0 ∧
    (∀ address, (mid2End state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x12 → reg ≠ .x14 → reg ≠ .x15 →
      (mid2End state).getReg reg = state.getReg reg) := by
  have sm : BitVec.sshiftRight (BitVec.ofInt 64 c) (63 : BitVec 6).toNat = BitVec.ofInt 64 (signMask c) :=
    sra63_ofInt c (by omega) (by omega)
  simp only [mid2End, mid2Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r4, r10, reg_zero, ext16, sm,
    BitVec.add_zero, ext0]
  refine ⟨by bv_omega, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | exact abs_word c | decide | (unfold tAddr wordAddress; rfl))
  intro reg h4 h6 h8 h12 h14 h15; cases reg <;> simp_all [reg_zero]

theorem run_mid2 (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2099)) :
    Runs Program.image state (mid2End state) 7 7 := by
  apply run_path mid2Instructions [2099,2100,2101,2102,2103,2104,2105] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [mid2Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-! ### End of the last nonzero digit -/

def lastNZ (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if g j = 0 then lastNZ g j else j + 1

theorem lastNZ_le (g : ℕ → ℕ) : ∀ j, lastNZ g j ≤ j
  | 0 => le_rfl
  | j + 1 => by
    unfold lastNZ; split
    · have := lastNZ_le g j; omega
    · exact le_rfl

theorem lastNZ_zero (g : ℕ → ℕ) : ∀ j x, lastNZ g j ≤ x → x < j → g x = 0
  | 0, x, _, h => by omega
  | j + 1, x, h1, h2 => by
    unfold lastNZ at h1; split at h1
    · rename_i hj
      by_cases hx : x = j
      · subst hx; exact hj
      · exact lastNZ_zero g j x h1 (by omega)
    · omega

theorem lastNZ_last (g : ℕ → ℕ) : ∀ j, lastNZ g j = 0 ∨ g (lastNZ g j - 1) ≠ 0
  | 0 => Or.inl rfl
  | j + 1 => by
    unfold lastNZ; split
    · exact lastNZ_last g j
    · rename_i hj; right; simpa using hj

theorem lastNZ_congr (g h : ℕ → ℕ) : ∀ j, (∀ x < j, g x = h x) → lastNZ g j = lastNZ h j
  | 0, _ => rfl
  | j + 1, e => by
    unfold lastNZ
    rw [e j (by omega), lastNZ_congr g h j (fun x hx => e x (by omega))]

open AxpyMath in
theorem p2_stable (W : ℕ → ℕ) (neg : Bool) (j : ℕ) : ∀ k x, x < j → (p2 W neg (j + k)).1 x = (p2 W neg j).1 x
  | 0, _, _ => rfl
  | k + 1, x, hx => by
    show Function.update (p2 W neg (j + k)).1 (j + k) _ x = _
    rw [Function.update_of_ne (by omega), p2_stable W neg j k x hx]

/-! ### Second pass with tracking of the last nonzero digit -/

theorem p2t_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2107)) :
    (pass2Body state).pc = BitVec.ofNat 64 (4096 + 4 * 2115) ∧
    (pass2Body state).getReg .x8 = BitVec.sshiftRight (pass2Acc state) 32 ∧
    (pass2Body state).getReg .x6 = state.getReg .x6 + 8#64 ∧
    (pass2Body state).getReg .x13 = pass2Acc state &&& state.getReg .x3 ∧
    (∀ address, (pass2Body state).getMem address =
      if address = state.getReg .x6 then pass2Acc state &&& state.getReg .x3 else state.getMem address) ∧
    (∀ reg, reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x13 →
      (pass2Body state).getReg reg = state.getReg reg) := by
  simp only [pass2Body, pass2Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero, pass2Acc]
  refine ⟨?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | bv_omega)
  intro reg h6 h8 h11 h13; cases reg <;> simp_all [reg_zero]

theorem run_p2tBody (state : State) (T j : Nat) (hT : T < 288) (hj : j < 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2107)) (r6 : state.getReg .x6 = tAddr T j) :
    Runs Program.image state (pass2Body state) 8 8 := by
  have h := run_pathPriced pass2Instructions
    [2107,2108,2109,2110,2111,2112,2113,2114] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [pass2Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · refine load_valid _ _ _ _ T (16 + 8 * j) hT (by omega) (by omega) ?_
        simp [pass2Instructions, r6, ext0', tAddr]
      all_goals try rfl
      · refine store_valid _ _ _ _ T (16 + 8 * j) hT (by omega) (by omega) ?_
        simp [pass2Instructions, execInstrBr, reg_pc, reg_set, r6, ext0', tAddr])
  exact h

theorem track_fields (state : State) :
    (execInstrBr state (.ADDI .x14 .x6 0)).pc = state.pc + 4 ∧
    (execInstrBr state (.ADDI .x14 .x6 0)).getReg .x14 = state.getReg .x6 ∧
    (∀ address, (execInstrBr state (.ADDI .x14 .x6 0)).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x14 → (execInstrBr state (.ADDI .x14 .x6 0)).getReg reg = state.getReg reg) := by
  simp only [execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq,
    ↓reduceIte, signExtend12, BitVec.add_zero]
  refine ⟨?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  · simp
  · intro reg ne; cases reg <;> simp_all [reg_zero]

theorem digit_word_zero (d : ℕ) (hd : d < 2 ^ 32) : BitVec.ofNat 64 d = 0#64 ↔ d = 0 := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · intro h; subst h; rfl

open AxpyMath ExactDivMath in
theorem run_p2t (T n : ℕ) (hT : T < 288) (hn : n ≤ 256) (W : ℕ → ℕ) (hw : ∀ x, W x < B) (neg : Bool) :
    ∀ (count j : ℕ) (state : State), j + count = n → 0 < count →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 2107) → state.getReg .x3 = mask32 →
      state.getReg .x15 = BitVec.ofInt 64 (if neg then -1 else 0) →
      state.getReg .x12 = tAddr T n → state.getReg .x6 = tAddr T j →
      state.getReg .x8 = BitVec.ofInt 64 (p2 W neg j).2 →
      state.getReg .x14 = tAddr T (lastNZ (p2 W neg n).1 j) →
      (∀ x < j, state.getMem (tAddr T x) = BitVec.ofNat 64 ((p2 W neg j).1 x)) →
      (∀ x, j ≤ x → x < n → state.getMem (tAddr T x) = BitVec.ofNat 64 (W x)) →
      ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ 11 * count ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 2118) ∧
        finish.getReg .x8 = BitVec.ofInt 64 (p2 W neg n).2 ∧
        finish.getReg .x14 = tAddr T (lastNZ (p2 W neg n).1 n) ∧
        (∀ x < n, finish.getMem (tAddr T x) = BitVec.ofNat 64 ((p2 W neg n).1 x)) ∧
        (∀ address, (∀ x < n, address ≠ tAddr T x) → finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x13 → reg ≠ .x14 →
          finish.getReg reg = state.getReg reg) := by
  intro count
  induction count with
  | zero => intro j state h0 h; omega
  | succ count ih =>
    intro j state total _ pc r3 r15 r12 r6 r8 r14 memV memW
    have f1 := p2t_fields state pc
    have run1 := run_p2tBody state T j hT (by omega) pc r6
    let s1 := pass2Body state
    have keep := f1.2.2.2.2.2
    obtain ⟨_, _, c1, c2⟩ := p2_spec W neg hw j
    set c := (p2 W neg j).2 with hc
    set V := (p2 W neg j).1 with hV
    set a : ℤ := (if neg then -(W j : ℤ) else (W j : ℤ)) + c with ha
    have acc : pass2Acc state = BitVec.ofInt 64 a := by
      unfold pass2Acc
      rw [r6, memW j le_rfl (by omega), r15, sign_word, r8, ← BitVec.ofInt_add]
    have wj := hw j
    rw [B_eq] at wj
    have bounds : -2^63 ≤ a ∧ a < 2^63 := by
      constructor <;> cases neg <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;> omega
    have step : p2 W neg (j + 1) = (Function.update V j (a % 4294967296).toNat, a / 4294967296) := rfl
    have newCarry : s1.getReg .x8 = BitVec.ofInt 64 (p2 W neg (j + 1)).2 := by
      rw [f1.2.1, acc, sra_ofInt a bounds.1 bounds.2, step]
    have digit : pass2Acc state &&& state.getReg .x3 = BitVec.ofNat 64 ((a % 4294967296).toNat) := by
      rw [acc, r3, mask_ofInt]
    set d := (a % 4294967296).toNat with hd
    have dlt : d < 2 ^ 32 := by have := emod_toNat_lt a; rw [B_eq] at this; exact this
    have dfinal : (p2 W neg n).1 j = d := by
      have := p2_stable W neg (j + 1) (n - (j + 1)) j (by omega)
      rw [show j + 1 + (n - (j + 1)) = n by omega] at this
      rw [this, step]; exact Function.update_self ..
    have mem1 : ∀ x < j + 1, s1.getMem (tAddr T x) = BitVec.ofNat 64 ((p2 W neg (j + 1)).1 x) := by
      intro x hx
      rw [f1.2.2.2.2.1, step]
      dsimp only
      by_cases hxj : x = j
      · subst hxj; rw [if_pos r6.symm, digit, Function.update_self]
      · rw [if_neg (by rw [r6]; exact tAddr_ne T x j hT (by omega) (by omega) hxj),
          Function.update_of_ne hxj, memV x (by omega)]
    have frame1 : ∀ address, address ≠ tAddr T j → s1.getMem address = state.getMem address := by
      intro address h; rw [f1.2.2.2.2.1, r6, if_neg h]
    have memW1 : ∀ x, j + 1 ≤ x → x < n → s1.getMem (tAddr T x) = BitVec.ofNat 64 (W x) := by
      intro x h1 h2
      rw [frame1 _ (tAddr_ne T x j hT (by omega) (by omega) (by omega)), memW x (by omega) h2]
    have x6 : s1.getReg .x6 = tAddr T (j + 1) := by rw [f1.2.2.1, r6, tAddr_succ]
    have x13 : s1.getReg .x13 = BitVec.ofNat 64 d := by rw [f1.2.2.2.1, digit]
    -- the tracking branch
    have trackStep : ∃ s1' st cyc, Runs Program.image s1 s1' st cyc ∧ cyc ≤ 2 ∧
        s1'.pc = BitVec.ofNat 64 (4096 + 4 * 2117) ∧
        s1'.getReg .x14 = tAddr T (lastNZ (p2 W neg n).1 (j + 1)) ∧
        (∀ address, s1'.getMem address = s1.getMem address) ∧
        (∀ reg, reg ≠ .x14 → s1'.getReg reg = s1.getReg reg) := by
      have lnz : lastNZ (p2 W neg n).1 (j + 1) =
          if d = 0 then lastNZ (p2 W neg n).1 j else j + 1 := by
        show (if (p2 W neg n).1 j = 0 then _ else _) = _
        rw [dfinal]
      by_cases dz : d = 0
      · have same : s1.getReg .x13 = s1.getReg .x0 := by
          rw [x13, dz]; rfl
        have r := run_beq_taken s1 2115 .x13 .x0 8 f1.1 (by decide) rfl same
        refine ⟨_, 1, 1, r, by omega, ?_, ?_, fun a => mem_pc _ _ a, fun reg _ => reg_pc _ _ reg⟩
        · show s1.pc + signExtend13 8 = _
          rw [f1.1]; decide
        · rw [reg_pc, lnz, if_pos dz, keep .x14 (by decide) (by decide) (by decide) (by decide), r14]
      · have ne : s1.getReg .x13 ≠ s1.getReg .x0 := by
          rw [x13]; intro h; exact dz ((digit_word_zero d dlt).mp h)
        have r := run_beq_fall s1 2115 .x13 .x0 8 f1.1 (by decide) rfl ne
        let s1a := s1.setPC (BitVec.ofNat 64 (4096 + 4 * (2115 + 1)))
        have ra : Runs Program.image s1a (execInstrBr s1a (.ADDI .x14 .x6 0)) 1 1 :=
          Runs.ordinary (fetch_fast Program.image s1a 2116 _ (by decide) rfl rfl) (by rfl)
        obtain ⟨tp, t14, tm, tr⟩ := track_fields s1a
        refine ⟨_, _, _, r.thenDo ra, by omega, ?_, ?_, ?_, ?_⟩
        · rw [tp]; show BitVec.ofNat 64 (4096 + 4 * (2115 + 1)) + 4 = _; decide
        · rw [t14, reg_pc, x6, lnz, if_neg dz]
        · intro address; rw [tm, mem_pc]
        · intro reg ne; rw [tr reg ne, reg_pc]
    obtain ⟨s1', st1, cyc1, run1', cycEq, pc1', x14', mem1', regs1'⟩ := trackStep
    have keep' : ∀ reg, reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x13 → reg ≠ .x14 →
        s1'.getReg reg = state.getReg reg := by
      intro reg a b c d e; rw [regs1' reg e, keep reg a b c d]
    have x6' : s1'.getReg .x6 = tAddr T (j + 1) := by rw [regs1' .x6 (by decide), x6]
    have x12' : s1'.getReg .x12 = tAddr T n := by
      rw [keep' .x12 (by decide) (by decide) (by decide) (by decide) (by decide), r12]
    by_cases last : count = 0
    · subst last
      have same : s1'.getReg .x6 = s1'.getReg .x12 := by rw [x6', x12', show j + 1 = n by omega]
      have run2 := run_bne_fall s1' 2117 .x6 .x12 _ pc1' (by decide) rfl same
      refine ⟨_, _, _, (run1.thenDo run1').thenDo run2, by omega, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, regs1' .x8 (by decide), newCarry, show j + 1 = n by omega]
      · rw [reg_pc, x14', show j + 1 = n by omega]
      · intro x hx
        rw [mem_pc, mem1', ← show j + 1 = n by omega]
        exact mem1 x (by omega)
      · intro address outside
        rw [mem_pc, mem1', frame1 address (outside _ (by omega))]
      · intro reg h6 h8 h11 h13 h14
        rw [reg_pc, keep' reg h6 h8 h11 h13 h14]
    · have different : s1'.getReg .x6 ≠ s1'.getReg .x12 := by
        rw [x6', x12']; exact tAddr_ne T _ _ hT (by omega) (by omega) (by omega)
      have run2 := run_bne_taken s1' 2117 .x6 .x12 _ pc1' (by decide) rfl different
      let s2 := s1'.setPC (s1'.pc + signExtend13 (BitVec.ofInt 13 (-40)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 2107) := by
        show s1'.pc + signExtend13 (BitVec.ofInt 13 (-40)) = _
        rw [pc1']; decide
      have k : ∀ reg, reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x13 → reg ≠ .x14 →
          s2.getReg reg = state.getReg reg := by
        intro reg a b c d e; rw [reg_pc]; exact keep' reg a b c d e
      obtain ⟨finish, steps, cycles, run3, cost3, p3, c3, t3, mem3, frame3, regs3⟩ :=
        ih (j + 1) s2 (by omega) (by omega) pc2
        (by rw [k .x3 (by decide) (by decide) (by decide) (by decide) (by decide), r3])
        (by rw [k .x15 (by decide) (by decide) (by decide) (by decide) (by decide), r15])
        (by rw [reg_pc, x12']) (by rw [reg_pc, x6'])
        (by rw [reg_pc, regs1' .x8 (by decide), newCarry]) (by rw [reg_pc, x14'])
        (by intro x hx; rw [mem_pc, mem1', mem1 x hx])
        (by intro x h1 h2; rw [mem_pc, mem1', memW1 x h1 h2])
      refine ⟨finish, _, _, ((run1.thenDo run1').thenDo run2).thenDo run3,
        by omega, p3, c3, t3, mem3, ?_, ?_⟩
      · intro address outside
        rw [frame3 address outside, mem_pc, mem1', frame1 address (outside _ (by omega))]
      · intro reg h6 h8 h11 h13 h14
        rw [regs3 reg h6 h8 h11 h13 h14, k reg h6 h8 h11 h13 h14]

/-! ### Top digit, length, sign, and return -/

def post2Instructions : List Instr := [.ADD .x4 .x4 .x8, .SD .x12 .x4 0]
def post2End (state : State) : State := post2Instructions.foldl execInstrBr state

theorem post2End_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2118)) :
    (post2End state).pc = BitVec.ofNat 64 (4096 + 4 * 2120) ∧
    (post2End state).getReg .x4 = state.getReg .x4 + state.getReg .x8 ∧
    (∀ address, (post2End state).getMem address =
      if address = state.getReg .x12 then state.getReg .x4 + state.getReg .x8 else state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → (post2End state).getReg reg = state.getReg reg) := by
  simp only [post2End, post2Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, BitVec.add_zero, reg_zero]
  refine ⟨by bv_omega, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  intro reg h4; cases reg <;> simp_all [reg_zero]

theorem run_post2 (state : State) (T n : Nat) (hT : T < 288) (hn : n ≤ 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2118)) (r12 : state.getReg .x12 = tAddr T n) :
    Runs Program.image state (post2End state) 2 2 := by
  apply run_path post2Instructions [2118,2119] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [post2Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · rfl
    · refine store_valid _ _ _ _ T (16 + 8 * n) hT (by omega) (by omega) ?_
      simp [post2Instructions, execInstrBr, reg_pc, reg_set, r12, ext0', tAddr]
  · intro i; fin_cases i <;> rfl

def top2Instruction : Instr := .ADDI .x14 .x12 8

theorem top2_fields (state : State) :
    (execInstrBr state top2Instruction).pc = state.pc + 4 ∧
    (execInstrBr state top2Instruction).getReg .x14 = state.getReg .x12 + 8#64 ∧
    (∀ address, (execInstrBr state top2Instruction).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x14 → (execInstrBr state top2Instruction).getReg reg = state.getReg reg) := by
  simp only [top2Instruction, execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg,
    reduceCtorEq, ↓reduceIte, ext8]
  refine ⟨?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  · intro reg ne; cases reg <;> simp_all [reg_zero]

def len2Instructions : List Instr :=
  [.ADDI .x12 .x10 16, .SUB .x13 .x14 .x12, .SRLI .x13 .x13 3, .SD .x10 .x13 8, .SRLI .x15 .x15 63,
   .XOR .x5 .x5 .x15, .SLTU .x13 .x0 .x13, .AND .x5 .x5 .x13, .SD .x10 .x5 0, .JALR .x0 .x1 0]
def len2End (state : State) : State := len2Instructions.foldl execInstrBr state

theorem len2End_fields (state : State) (T L : Nat) (sigma : Bool) (c : ℤ) (hL : L ≤ 400)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2122))
    (r10 : state.getReg .x10 = workSlot T)
    (r14 : state.getReg .x14 = tAddr T L) (r5 : state.getReg .x5 = bitWord sigma)
    (r15 : state.getReg .x15 = BitVec.ofInt 64 (signMask c)) :
    (len2End state).pc = state.getReg .x1 &&& ~~~(1#64) ∧
    (∀ address, (len2End state).getMem address =
      if address = workSlot T then bitWord ((sigma ^^ decide (c < 0)) && decide (L ≠ 0))
      else if address = workSlot T + 8#64 then BitVec.ofNat 64 L else state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x15 → (len2End state).getReg reg = state.getReg reg) := by
  have z : workSlot T + signExtend12 16 = tAddr T 0 := by unfold tAddr wordAddress; rfl
  simp only [len2End, len2Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero, r10, z, r14, r5, r15,
    len_word T L hL, sign_bit, nonzero_bit L hL, bit_logic]
  refine ⟨?_, ?_, ?_⟩
  · first | rfl | trivial
  · intro address
    by_cases h0 : address = workSlot T
    · simp [h0]
    · simp [h0]
  · intro reg h5 h12 h13 h15; cases reg <;> simp_all [reg_zero]

theorem run_len2 (state : State) (T : Nat) (hT : T < 288)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2122)) (r10 : state.getReg .x10 = workSlot T) :
    Runs Program.image state (len2End state) 10 10 := by
  apply run_path len2Instructions [2122,2123,2124,2125,2126,2127,2128,2129,2130,2131] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [len2Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro k; fin_cases k
    all_goals try rfl
    · refine store_valid _ _ _ _ T 8 hT (by decide) (by decide) ?_
      simp [len2Instructions, execInstrBr, reg_pc, reg_set, r10, ext8', wordAddress]
    · refine store_valid _ _ _ _ T 0 hT (by decide) (by decide) ?_
      simp [len2Instructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext0', wordAddress]
  · intro i; fin_cases i <;> rfl

/-! ### The whole first pass -/

open AxpyMath ExactDivMath in
theorem pass1_all (T S LT LS : ℕ) (hT : T < 288) (hS : S < 288) (TS : T ≠ S)
    (hLT : LT ≤ 255) (hLS : LS ≤ 255) (tf sf : ℕ → ℕ) (ht : ∀ x, tf x < B) (hs : ∀ x, sf x < B)
    (e : ℤ) (E : ℕ) (he1 : -(E : ℤ) ≤ e) (he2 : e ≤ E) (hE : E ≤ 2 ^ 30) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2069)) (r3 : state.getReg .x3 = mask32)
    (r9 : state.getReg .x9 = BitVec.ofInt 64 e)
    (r12 : state.getReg .x12 = tAddr T LT) (r13 : state.getReg .x13 = tAddr S LS)
    (r15 : state.getReg .x15 = tAddr T (min LT LS))
    (r6 : state.getReg .x6 = tAddr T 0) (r7 : state.getReg .x7 = tAddr S 0) (r4 : state.getReg .x4 = 0#64)
    (memT : ∀ x < LT, state.getMem (tAddr T x) = BitVec.ofNat 64 (tf x))
    (memS : ∀ x < LS, state.getMem (tAddr S x) = BitVec.ofNat 64 (sf x)) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ 3 + 14 * max LT LS ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 2099) ∧
      finish.getReg .x4 = BitVec.ofInt 64 (p1 (fz tf LT) (fz sf LS) e (max LT LS)).2 ∧
      (∀ x < max LT LS, finish.getMem (tAddr T x) =
        BitVec.ofNat 64 ((p1 (fz tf LT) (fz sf LS) e (max LT LS)).1 x)) ∧
      (∀ address, (∀ x < max LT LS, address ≠ tAddr T x) → finish.getMem address = state.getMem address) ∧
      (∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 →
        finish.getReg reg = state.getReg reg) := by
  set m := min LT LS with hm
  set n := max LT LS with hn
  set P := p1 (fz tf LT) (fz sf LS) e with hP
  have p0 : P 0 = (fun _ => 0, 0) := rfl
  -- stage C: common prefix
  have stageC : ∃ sc st cy, Runs Program.image state sc st cy ∧ cy ≤ 1 + 14 * m ∧
      sc.pc = BitVec.ofNat 64 (4096 + 4 * 2081) ∧
      sc.getReg .x4 = BitVec.ofInt 64 (P m).2 ∧ sc.getReg .x6 = tAddr T m ∧ sc.getReg .x7 = tAddr S m ∧
      (∀ x < m, sc.getMem (tAddr T x) = BitVec.ofNat 64 ((P m).1 x)) ∧
      (∀ address, (∀ x < m, address ≠ tAddr T x) → sc.getMem address = state.getMem address) ∧
      (∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 →
        sc.getReg reg = state.getReg reg) := by
    by_cases m0 : m = 0
    · have same : state.getReg .x6 = state.getReg .x15 := by rw [r6, r15, m0]
      have r := run_beq_taken state 2069 .x6 .x15 48 pc (by decide) rfl same
      refine ⟨_, 1, 1, r, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show state.pc + signExtend13 48 = _; rw [pc]; decide
      · rw [reg_pc, r4, m0, p0]; rfl
      · rw [reg_pc, r6, m0]
      · rw [reg_pc, r7, m0]
      · intro x hx; omega
      · intro address _; exact mem_pc _ _ _
      · intro reg _ _ _ _ _; exact reg_pc _ _ _
    · have ne : state.getReg .x6 ≠ state.getReg .x15 := by
        rw [r6, r15]; exact tAddr_ne T _ _ hT (by omega) (by omega) (by omega)
      have r := run_beq_fall state 2069 .x6 .x15 48 pc (by decide) rfl ne
      let s0 := state.setPC (BitVec.ofNat 64 (4096 + 4 * (2069 + 1)))
      obtain ⟨fin, st, run, p3, c3, f6, f7, mem3, frame3, regs3⟩ :=
        run_cLoop T S LT LS m hT hS TS (by omega) (by omega) (by omega) (by omega) tf sf ht hs e E he1 he2 hE
          m 0 s0 (by omega) (by omega) rfl (by rw [reg_pc, r3]) (by rw [reg_pc, r9]) (by rw [reg_pc, r15])
          (by rw [reg_pc, r6]) (by rw [reg_pc, r7]) (by rw [reg_pc, r4]; rfl) (by intro x hx; omega)
          (by intro x _ hx; rw [mem_pc, memT x hx])
          (by intro x hx; rw [mem_pc, memS x hx])
      refine ⟨fin, _, _, r.thenDo run, by omega, p3, c3, f6, f7, mem3, ?_, ?_⟩
      · intro address outside; rw [frame3 address outside, mem_pc]
      · intro reg a b c d f; rw [regs3 reg a b c d f, reg_pc]
  obtain ⟨sc, stc, cyc, runC, costC, pcC, x4C, x6C, x7C, memC, frameC, regsC⟩ := stageC
  have kC : ∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 →
      sc.getReg reg = state.getReg reg := regsC
  have memTC : ∀ x, m ≤ x → x < LT → sc.getMem (tAddr T x) = BitVec.ofNat 64 (tf x) := by
    intro x h1 h2
    rw [frameC _ (fun y hy => tAddr_ne T x y hT (by omega) (by omega) (by omega)), memT x h2]
  have memSC : ∀ x < LS, sc.getMem (tAddr S x) = BitVec.ofNat 64 (sf x) := by
    intro x hx
    rw [frameC _ (fun y hy => (tAddr_cross T S y x hT hS (by omega) (by omega) TS).symm), memS x hx]
  -- stage T: rest of the target
  have stageT : ∃ st' stt cyt, Runs Program.image sc st' stt cyt ∧ cyt ≤ 1 + 7 * (LT - m) ∧
      st'.pc = BitVec.ofNat 64 (4096 + 4 * 2089) ∧
      st'.getReg .x4 = BitVec.ofInt 64 (P LT).2 ∧ st'.getReg .x6 = tAddr T LT ∧ st'.getReg .x7 = tAddr S m ∧
      (∀ x < LT, st'.getMem (tAddr T x) = BitVec.ofNat 64 ((P LT).1 x)) ∧
      (∀ address, (∀ x < LT, address ≠ tAddr T x) → st'.getMem address = sc.getMem address) ∧
      (∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 →
        st'.getReg reg = sc.getReg reg) := by
    have x12C : sc.getReg .x12 = tAddr T LT := by
      rw [kC .x12 (by decide) (by decide) (by decide) (by decide) (by decide), r12]
    by_cases mT : m = LT
    · have same : sc.getReg .x6 = sc.getReg .x12 := by rw [x6C, x12C, mT]
      have r := run_beq_taken sc 2081 .x6 .x12 32 pcC (by decide) rfl same
      refine ⟨_, 1, 1, r, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show sc.pc + signExtend13 32 = _; rw [pcC]; decide
      · rw [reg_pc, x4C, mT]
      · rw [reg_pc, x6C, mT]
      · rw [reg_pc, x7C]
      · intro x hx; rw [mem_pc, ← mT] at *; exact memC x (by omega)
      · intro address _; exact mem_pc _ _ _
      · intro reg _ _ _ _ _; exact reg_pc _ _ _
    · have ne : sc.getReg .x6 ≠ sc.getReg .x12 := by
        rw [x6C, x12C]; exact tAddr_ne T _ _ hT (by omega) (by omega) mT
      have r := run_beq_fall sc 2081 .x6 .x12 32 pcC (by decide) rfl ne
      let s0 := sc.setPC (BitVec.ofNat 64 (4096 + 4 * (2081 + 1)))
      have mLS : m = LS := by omega
      obtain ⟨fin, st, run, p3, c3, f6, f7, mem3, frame3, regs3⟩ :=
        run_tLoop T S LT LS LT hT hS TS (by omega) (by omega) rfl tf sf ht hs e E he1 he2 hE
          (LT - m) m s0 (by omega) (by omega) (by omega) rfl
          (by rw [reg_pc, kC .x3 (by decide) (by decide) (by decide) (by decide) (by decide), r3])
          (by rw [reg_pc, kC .x9 (by decide) (by decide) (by decide) (by decide) (by decide), r9])
          (by rw [reg_pc, x12C]) (by rw [reg_pc, x6C]) (by rw [reg_pc, x7C, mLS]) (by rw [reg_pc, x4C])
          (by intro x hx; rw [mem_pc, memC x hx]) (by intro x h1 h2; rw [mem_pc, memTC x h1 h2])
          (by intro x hx; rw [mem_pc, memSC x hx])
      refine ⟨fin, _, _, r.thenDo run, by omega, p3, c3, f6, by rw [f7, mLS], mem3, ?_, ?_⟩
      · intro address outside; rw [frame3 address outside, mem_pc]
      · intro reg a b c d f; rw [regs3 reg a b c d f, reg_pc]
  obtain ⟨st', stt, cyt, runT, costT, pcT, x4T, x6T, x7T, memT', frameT, regsT⟩ := stageT
  have kT : ∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 →
      st'.getReg reg = state.getReg reg := by
    intro reg a b c d f; rw [regsT reg a b c d f, kC reg a b c d f]
  have memST : ∀ x < LS, st'.getMem (tAddr S x) = BitVec.ofNat 64 (sf x) := by
    intro x hx
    rw [frameT _ (fun y hy => (tAddr_cross T S y x hT hS (by omega) (by omega) TS).symm), memSC x hx]
  -- stage S: rest of the source
  have stageS : ∃ ss sts cys, Runs Program.image st' ss sts cys ∧ cys ≤ 1 + 12 * (LS - m) ∧
      ss.pc = BitVec.ofNat 64 (4096 + 4 * 2099) ∧
      ss.getReg .x4 = BitVec.ofInt 64 (P n).2 ∧
      (∀ x < n, ss.getMem (tAddr T x) = BitVec.ofNat 64 ((P n).1 x)) ∧
      (∀ address, (∀ x < n, address ≠ tAddr T x) → ss.getMem address = st'.getMem address) ∧
      (∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 →
        ss.getReg reg = st'.getReg reg) := by
    have x13T : st'.getReg .x13 = tAddr S LS := by
      rw [kT .x13 (by decide) (by decide) (by decide) (by decide) (by decide), r13]
    by_cases mS : m = LS
    · have nT : n = LT := by omega
      have same : st'.getReg .x7 = st'.getReg .x13 := by rw [x7T, x13T, mS]
      have r := run_beq_taken st' 2089 .x7 .x13 40 pcT (by decide) rfl same
      refine ⟨_, 1, 1, r, by omega, ?_, ?_, ?_, ?_, ?_⟩
      · show st'.pc + signExtend13 40 = _; rw [pcT]; decide
      · rw [reg_pc, x4T, nT]
      · intro x hx; rw [mem_pc]; rw [nT] at hx ⊢; exact memT' x hx
      · intro address _; exact mem_pc _ _ _
      · intro reg _ _ _ _ _; exact reg_pc _ _ _
    · have ne : st'.getReg .x7 ≠ st'.getReg .x13 := by
        rw [x7T, x13T]; exact tAddr_ne S _ _ hS (by omega) (by omega) mS
      have r := run_beq_fall st' 2089 .x7 .x13 40 pcT (by decide) rfl ne
      let s0 := st'.setPC (BitVec.ofNat 64 (4096 + 4 * (2089 + 1)))
      have mLT : m = LT := by omega
      have nS : n = LS := by omega
      obtain ⟨fin, st, run, p3, c3, f6, f7, mem3, frame3, regs3⟩ :=
        run_sLoop T S LT LS LS hT hS TS (by omega) (by omega) rfl tf sf ht hs e E he1 he2 hE
          (LS - LT) LT s0 (by omega) (by omega) (by omega) rfl
          (by rw [reg_pc, kT .x3 (by decide) (by decide) (by decide) (by decide) (by decide), r3])
          (by rw [reg_pc, kT .x9 (by decide) (by decide) (by decide) (by decide) (by decide), r9])
          (by rw [reg_pc, x13T]) (by rw [reg_pc, x6T]) (by rw [reg_pc, x7T, mLT]) (by rw [reg_pc, x4T])
          (by intro x hx; rw [mem_pc, memT' x hx]) (by intro x h1 h2; omega)
          (by intro x hx; rw [mem_pc, memST x hx])
      refine ⟨fin, _, _, r.thenDo run, by omega, p3, by rw [nS]; exact c3, by rw [nS]; exact mem3, ?_, ?_⟩
      · intro address outside; rw [frame3 address (by rw [← nS]; exact outside), mem_pc]
      · intro reg a b c d f; rw [regs3 reg a b c d f, reg_pc]
  obtain ⟨ss, sts, cys, runS, costS, pcS, x4S, memS', frameS, regsS⟩ := stageS
  refine ⟨ss, _, _, (runC.thenDo runT).thenDo runS, ?_, pcS, x4S, memS', ?_, ?_⟩
  · have : 14 * m + 7 * (LT - m) + 12 * (LS - m) ≤ 14 * n := by omega
    omega
  · intro address outside
    rw [frameS address outside, frameT address (fun x hx => outside x (by omega)),
      frameC address (fun x hx => outside x (by omega))]
  · intro reg a b c d f; rw [regsS reg a b c d f, kT reg a b c d f]

end HermiteSVP.RiscvCandidate.Axpy
