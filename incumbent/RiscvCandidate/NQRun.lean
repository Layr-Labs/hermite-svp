import RiscvCandidate.MulWideBase
import RiscvCandidate.NQCode

/-!
Nearest-quotient block, continued: the normalized `DIVU` estimate, the
multiply-compare borrow chain over the divisor limbs, the correction and the
store of the rounded quotient.
-/
namespace HermiteSVP.RiscvCandidate.ExactDiv

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem ext32 : signExtend12 (32 : BitVec 12) = 32#64 := by decide
theorem extm1 : signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 := by decide

theorem divu_ofNat (N Dt : Nat) (hN : N < 2 ^ 64) (hD : 0 < Dt) (hD' : Dt < 2 ^ 64) :
    rv64_divu (BitVec.ofNat 64 N) (BitVec.ofNat 64 Dt) = BitVec.ofNat 64 (N / Dt) := by
  unfold rv64_divu
  have hne : (BitVec.ofNat 64 Dt == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hD'] at this
    simp at this; omega
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN,
    Nat.mod_eq_of_lt hD', Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hN)]

theorem sub32 (s : Nat) (hs : s < 32) :
    0#64 + 32#64 - BitVec.ofNat 64 s = BitVec.ofNat 64 (32 - s) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]

  omega

theorem toNat_mod64 (s : Nat) (hs : s < 64) : (BitVec.ofNat 64 s).toNat % 64 = s := by
  rw [BitVec.toNat_ofNat]; omega

theorem mask_ofNat : (0 : BitVec 64) + BitVec.allOnes 64 >>> 32 = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide

/-! ### Normalization, estimate and loop setup -/

def nqTInstructions : List Instr :=
  [.ADDI .x13 .x0 32, .SUB .x13 .x13 .x5, .SRL .x9 .x9 .x13, .ADD .x8 .x8 .x9, .SLL .x12 .x12 .x5,
   .SRL .x14 .x14 .x13, .ADD .x12 .x12 .x14, .DIVU .x12 .x12 .x8, .LD .x15 .x10 0, .ADDI .x5 .x15 0,
   .ADDI .x6 .x10 16, .ADDI .x7 .x11 16, .SLLI .x9 .x4 3, .ADD .x9 .x9 .x6, .ADDI .x13 .x0 0,
   .ADDI .x1 .x0 (BitVec.ofInt 12 (-1)), .SRLI .x1 .x1 32]
def nqTEnd (state : State) : State := nqTInstructions.foldl execInstrBr state

set_option maxRecDepth 100000 in
theorem nqTEnd_fields (state : State) (index L V s d W a n : Nat) (hi : index ≤ 8) (hL : 8 * L + 16 ≤ 4096)
    (hV : 2 ^ 30 ≤ V) (hV' : V < 2 ^ 32) (hs : s < 32) (hd : d < 2 ^ 32) (ha : a < 2 ^ 32)
    (hW : W * 2 ^ s < 2 ^ 64) (hN : W * 2 ^ s + a / 2 ^ (32 - s) < 2 ^ 64)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1937))
    (r8 : state.getReg .x8 = BitVec.ofNat 64 V) (r5 : state.getReg .x5 = BitVec.ofNat 64 s)
    (r9 : state.getReg .x9 = BitVec.ofNat 64 d) (r12 : state.getReg .x12 = BitVec.ofNat 64 W)
    (r14 : state.getReg .x14 = BitVec.ofNat 64 a) (r4 : state.getReg .x4 = BitVec.ofNat 64 L)
    (r10 : state.getReg .x10 = workSlot 256) (r11 : state.getReg .x11 = workSlot (192 + index))
    (mn : state.getMem (workSlot 256) = BitVec.ofNat 64 n) :
    (nqTEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1954) ∧
    (nqTEnd state).getReg .x12 =
      BitVec.ofNat 64 ((W * 2 ^ s + a / 2 ^ (32 - s)) / (V + d / 2 ^ (32 - s))) ∧
    (nqTEnd state).getReg .x15 = BitVec.ofNat 64 n ∧
    (nqTEnd state).getReg .x5 = BitVec.ofNat 64 n ∧
    (nqTEnd state).getReg .x6 = wordAddress (workSlot 256) (16 + 8 * 0) ∧
    (nqTEnd state).getReg .x7 = wordAddress (workSlot (192 + index)) (16 + 8 * 0) ∧
    (nqTEnd state).getReg .x9 = wordAddress (workSlot 256) (16 + 8 * L) ∧
    (nqTEnd state).getReg .x13 = BitVec.ofNat 64 0 ∧
    (nqTEnd state).getReg .x1 = BitVec.ofNat 64 (2 ^ 32 - 1) ∧
    (∀ address, (nqTEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x12 →
      reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → (nqTEnd state).getReg reg = state.getReg reg) := by
  simp only [nqTEnd, nqTInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, ext16, ext32, extm1,
    reg_zero, shl3, r4, r5, r8, r9, r10, r11, r12, r14, BitVec.add_zero, sub32 s hs, toNat_mod64 s (by omega),
    toNat_mod64 (32 - s) (by omega), mask_ofNat, mn]
  try simp only [sub32 s hs, toNat_mod64 (32 - s) (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  · rfl
  · rw [ushr_ofNat _ _ (by omega), ushr_ofNat _ _ (by omega), shl_ofNat _ _ hW, BitVec.ofNat_add_ofNat,
      BitVec.ofNat_add_ofNat]
    have h1 : d / 2 ^ (32 - s) ≤ d := Nat.div_le_self _ _
    have p0 : V ≤ V + d / 2 ^ (32 - s) := Nat.le_add_right _ _
    have p1 : 0 < V + d / 2 ^ (32 - s) := by omega
    have p2 : V + d / 2 ^ (32 - s) < 2 ^ 64 := by omega
    exact divu_ofNat _ _ hN p1 p2
  · first | trivial | rfl
  · first | trivial | rfl
  · first | trivial | rfl
  · first | trivial | rfl
  · unfold wordAddress
    generalize workSlot 256 = X
    bv_omega
  · first | trivial | rfl
  · first | trivial | rfl
  · first | trivial | rfl
  · intro reg h1 h5 h6 h7 h8 h9 h12 h13 h14 h15; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem run_nqT (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1937))
    (r10 : state.getReg .x10 = workSlot 256) :
    Runs Program.image state (nqTEnd state) 17 20 := by
  have h := run_pathPriced nqTInstructions
    [1937,1938,1939,1940,1941,1942,1943,1944,1945,1946,1947,1948,1949,1950,1951,1952,1953] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [nqTInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · refine load_valid _ _ _ _ 256 0 (by decide) (by decide) (by decide) ?_
        simp only [nqTInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, ext0', r10, List.getElem_cons_succ,
          List.getElem_cons_zero, Fin.isValue]
        decide
      all_goals rfl)
  exact h

/-! ### The borrow chain -/

theorem sltu_ofNat (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if BitVec.ult (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) then (1 : BitVec 64) else 0) =
      BitVec.ofNat 64 (if x < y then 1 else 0) := by
  rw [ult_ofNat64 _ _ hx hy]
  by_cases h : x < y
  · simp only [h, decide_true, ↓reduceIte]; rfl
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl

theorem mask_eq : BitVec.ofNat 64 (2 ^ 32 - 1) = 0xFFFFFFFF#64 := rfl

def nqBodyInstructions : List Instr :=
  [.LD .x14 .x7 0, .MUL .x14 .x14 .x12, .ADD .x14 .x14 .x13, .SRLI .x13 .x14 32, .AND .x14 .x14 .x1,
   .ADD .x14 .x14 .x15, .LD .x8 .x6 0, .SLTU .x15 .x8 .x14, .ADDI .x6 .x6 8, .ADDI .x7 .x7 8]
def nqBodyEnd (state : State) : State := nqBodyInstructions.foldl execInstrBr state

set_option maxRecDepth 100000 in
theorem nqBodyEnd_fields (state : State) (index i qh c b Ai Di : Nat) (hDi : Di < 2 ^ 32)
    (hAi : Ai < 2 ^ 32) (hb : b ≤ 1) (ht : qh * Di + c < 2 ^ 64) (hqh : qh < 2 ^ 64)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1954))
    (r6 : state.getReg .x6 = wordAddress (workSlot 256) (16 + 8 * i))
    (r7 : state.getReg .x7 = wordAddress (workSlot (192 + index)) (16 + 8 * i))
    (r12 : state.getReg .x12 = BitVec.ofNat 64 qh) (r13 : state.getReg .x13 = BitVec.ofNat 64 c)
    (r15 : state.getReg .x15 = BitVec.ofNat 64 b) (r1 : state.getReg .x1 = BitVec.ofNat 64 (2 ^ 32 - 1))
    (mD : state.getMem (wordAddress (workSlot (192 + index)) (16 + 8 * i)) = BitVec.ofNat 64 Di)
    (mA : state.getMem (wordAddress (workSlot 256) (16 + 8 * i)) = BitVec.ofNat 64 Ai) :
    (nqBodyEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1964) ∧
    (nqBodyEnd state).getReg .x13 = BitVec.ofNat 64 ((qh * Di + c) / 2 ^ 32) ∧
    (nqBodyEnd state).getReg .x15 = BitVec.ofNat 64 (if Ai < (qh * Di + c) % 2 ^ 32 + b then 1 else 0) ∧
    (nqBodyEnd state).getReg .x6 = wordAddress (workSlot 256) (16 + 8 * (i + 1)) ∧
    (nqBodyEnd state).getReg .x7 = wordAddress (workSlot (192 + index)) (16 + 8 * (i + 1)) ∧
    (∀ address, (nqBodyEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
      (nqBodyEnd state).getReg reg = state.getReg reg) := by
  have prod : BitVec.ofNat 64 Di * BitVec.ofNat 64 qh + BitVec.ofNat 64 c = BitVec.ofNat 64 (qh * Di + c) := by
    rw [← BitVec.ofNat_mul, BitVec.ofNat_add_ofNat, Nat.mul_comm]
  have a6 : wordAddress (workSlot 256) (16 + 8 * i) + 8#64 = wordAddress (workSlot 256) (16 + 8 * (i + 1)) := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, wordAddress_add]; congr 1
  have a7 : wordAddress (workSlot (192 + index)) (16 + 8 * i) + 8#64 =
      wordAddress (workSlot (192 + index)) (16 + 8 * (i + 1)) := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, wordAddress_add]; congr 1
  simp only [nqBodyEnd, nqBodyInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero,
    r1, r6, r7, r12, r13, r15, mD, mA, prod, a6, a7, mask_eq, and_mask32]
  have tmod : (BitVec.ofNat 64 (qh * Di + c)).toNat % 2 ^ 32 = (qh * Di + c) % 2 ^ 32 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  · rfl
  · rw [ushr_ofNat _ _ ht]; rfl
  · rw [tmod, BitVec.ofNat_add_ofNat, sltu_ofNat _ _ (by omega) (by omega)]
  · first | trivial | rfl
  · first | trivial | rfl
  · first | trivial | rfl
  · intro reg h6 h7 h8 h13 h14 h15; cases reg <;> simp_all [reg_zero]

theorem run_nqBody (state : State) (index i : Nat) (hi : index ≤ 8) (hL : 16 + 8 * i + 8 ≤ 4096)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1954))
    (r6 : state.getReg .x6 = wordAddress (workSlot 256) (16 + 8 * i))
    (r7 : state.getReg .x7 = wordAddress (workSlot (192 + index)) (16 + 8 * i)) :
    Runs Program.image state (nqBodyEnd state) 10 13 := by
  have h := run_pathPriced nqBodyInstructions [1954,1955,1956,1957,1958,1959,1960,1961,1962,1963] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [nqBodyInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · refine load_valid _ _ _ _ (192 + index) (16 + 8 * i) (by omega) (by omega) hL ?_
        simp [nqBodyInstructions, r7, ext0']
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · refine load_valid _ _ _ _ 256 (16 + 8 * i) (by omega) (by omega) hL ?_
        simp [nqBodyInstructions, execInstrBr, reg_pc, reg_set, r6, ext0']
      all_goals rfl)
  exact h

open ExactDivMath in
theorem chain_bounds (qh n : ℕ) (hn : n ≤ 1) (Df Af : ℕ → ℕ) (hD : ∀ j, Df j < B) :
    ∀ i, (NQMath.chain qh Df Af n i).1 ≤ qh ∧ (NQMath.chain qh Df Af n i).2 ≤ 1
  | 0 => by simp [NQMath.chain]; exact hn
  | i + 1 => by
    obtain ⟨c, _⟩ := chain_bounds qh n hn Df Af hD i
    have e : NQMath.chain qh Df Af n (i + 1) = ((qh * Df i + (NQMath.chain qh Df Af n i).1) / B,
        if Af i < (qh * Df i + (NQMath.chain qh Df Af n i).1) % B + (NQMath.chain qh Df Af n i).2
        then 1 else 0) := rfl
    rw [e]
    refine ⟨?_, by split <;> omega⟩
    apply Nat.div_le_of_le_mul
    have h1 : qh * Df i ≤ qh * (B - 1) := Nat.mul_le_mul_left _ (by have := hD i; omega)
    have h2 : qh * (B - 1) + qh = B * qh := by
      rw [B_eq]; rw [Nat.mul_comm 4294967296]; rw [Nat.mul_sub_one]; have : qh ≤ qh * 4294967296 := by omega
      omega
    omega

theorem qh_prod (qh x c : ℕ) (hqh : qh < 2 ^ 32) (hx : x < 2 ^ 32) (hc : c ≤ qh) : qh * x + c < 2 ^ 64 := by
  have h1 : qh * x ≤ qh * (2 ^ 32 - 1) := Nat.mul_le_mul_left _ (by omega)
  have h3 : qh * (2 ^ 32 - 1) + qh = qh * 2 ^ 32 := by
    rw [Nat.mul_sub_one]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (by norm_num))
  have h4 : qh * 2 ^ 32 < 2 ^ 64 := by
    calc qh * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hqh (by norm_num)
      _ = 2 ^ 64 := by norm_num
  omega

open ExactDivMath in
theorem run_nqLoop (Df Af : ℕ → ℕ) (index L qh n : ℕ) (hi : index ≤ 8) (hL : 8 * L + 16 ≤ 4096)
    (hqh : qh < 2 ^ 32) (hn : n ≤ 1) (hD : ∀ j, Df j < B) (hA : ∀ j, Af j < B) :
    ∀ (count i : ℕ) (state : State), i + count = L → 0 < count →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 1954) →
      state.getReg .x6 = wordAddress (workSlot 256) (16 + 8 * i) →
      state.getReg .x7 = wordAddress (workSlot (192 + index)) (16 + 8 * i) →
      state.getReg .x9 = wordAddress (workSlot 256) (16 + 8 * L) →
      state.getReg .x12 = BitVec.ofNat 64 qh →
      state.getReg .x1 = BitVec.ofNat 64 (2 ^ 32 - 1) →
      state.getReg .x13 = BitVec.ofNat 64 (NQMath.chain qh Df Af n i).1 →
      state.getReg .x15 = BitVec.ofNat 64 (NQMath.chain qh Df Af n i).2 →
      (∀ j < L, state.getMem (wordAddress (workSlot (192 + index)) (16 + 8 * j)) = BitVec.ofNat 64 (Df j)) →
      (∀ j < L, state.getMem (wordAddress (workSlot 256) (16 + 8 * j)) = BitVec.ofNat 64 (Af j)) →
      ∃ finish steps, Runs Program.image state finish steps (14 * count) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 1965) ∧
        finish.getReg .x13 = BitVec.ofNat 64 (NQMath.chain qh Df Af n L).1 ∧
        finish.getReg .x15 = BitVec.ofNat 64 (NQMath.chain qh Df Af n L).2 ∧
        finish.getReg .x6 = wordAddress (workSlot 256) (16 + 8 * L) ∧
        (∀ address, finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
          finish.getReg reg = state.getReg reg) := by
  intro count
  induction count with
  | zero => intro i state _ h; omega
  | succ count ih =>
    intro i state total _ pc r6 r7 r9 r12 r1 r13 r15 memD memA
    obtain ⟨cb, bb⟩ := chain_bounds qh n hn Df Af hD i
    have hB : B = 2 ^ 32 := rfl
    have ht := qh_prod qh (Df i) _ hqh (by rw [← hB]; exact hD i) cb
    have f1 := nqBodyEnd_fields state index i qh (NQMath.chain qh Df Af n i).1 (NQMath.chain qh Df Af n i).2
      (Af i) (Df i) (by rw [← hB]; exact hD i) (by rw [← hB]; exact hA i) bb ht (by omega) pc r6 r7 r12 r13 r15 r1
      (memD i (by omega)) (memA i (by omega))
    have run1 := run_nqBody state index i hi (by omega) pc r6 r7
    let s1 := nqBodyEnd state
    obtain ⟨pc1, x13, x15, x6, x7, mem1, regs1⟩ := f1
    have e : NQMath.chain qh Df Af n (i + 1) = ((qh * Df i + (NQMath.chain qh Df Af n i).1) / 2 ^ 32,
        if Af i < (qh * Df i + (NQMath.chain qh Df Af n i).1) % 2 ^ 32 + (NQMath.chain qh Df Af n i).2
        then 1 else 0) := rfl
    have x13' : s1.getReg .x13 = BitVec.ofNat 64 (NQMath.chain qh Df Af n (i + 1)).1 := by rw [e]; exact x13
    have x15' : s1.getReg .x15 = BitVec.ofNat 64 (NQMath.chain qh Df Af n (i + 1)).2 := by rw [e]; exact x15
    have x9 : s1.getReg .x9 = wordAddress (workSlot 256) (16 + 8 * L) := by
      rw [regs1 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r9]
    by_cases last : count = 0
    · subst last
      have same : s1.getReg .x6 = s1.getReg .x9 := by rw [x6, x9, show i + 1 = L by omega]
      have run2 := run_bne_fall s1 1964 .x6 .x9 _ pc1 (by decide) rfl same
      refine ⟨_, _, run1.thenDo run2, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, x13', show i + 1 = L by omega]
      · rw [reg_pc, x15', show i + 1 = L by omega]
      · rw [reg_pc, x6, show i + 1 = L by omega]
      · intro address; rw [mem_pc, mem1]
      · intro reg h6 h7 h8 h13 h14 h15
        rw [reg_pc, regs1 reg h6 h7 h8 h13 h14 h15]
    · have different : s1.getReg .x6 ≠ s1.getReg .x9 := by
        rw [x6, x9]; exact wordAddress_ne 256 _ _ (by omega) (by omega) (by omega) (by omega)
      have run2 := run_bne_taken s1 1964 .x6 .x9 _ pc1 (by decide) rfl different
      let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-40)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 1954) := by
        show (nqBodyEnd state).pc + signExtend13 (BitVec.ofInt 13 (-40)) = _
        rw [pc1]; decide
      obtain ⟨finish, steps, run3, p3, y13, y15, y6, mem3, regs3⟩ :=
        ih (i + 1) s2 (by omega) (by omega) pc2 (by rw [reg_pc, x6]) (by rw [reg_pc, x7])
          (by rw [reg_pc, x9])
          (by rw [reg_pc, regs1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r12])
          (by rw [reg_pc, regs1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r1])
          (by rw [reg_pc, x13']) (by rw [reg_pc, x15'])
          (by intro j hj; rw [mem_pc, mem1, memD j hj])
          (by intro j hj; rw [mem_pc, mem1, memA j hj])
      have run := (run1.thenDo run2).thenDo run3
      rw [show 13 + 1 + 14 * count = 14 * (count + 1) by ring] at run
      refine ⟨finish, _, run, p3, y13, y15, y6, ?_, ?_⟩
      · intro address; rw [mem3, mem_pc, mem1]
      · intro reg h6 h7 h8 h13 h14 h15
        rw [regs3 reg h6 h7 h8 h13 h14 h15, reg_pc, regs1 reg h6 h7 h8 h13 h14 h15]

/-! ### Correction, rounding and store -/

theorem ext1' : signExtend12 (1 : BitVec 12) = 1#64 := by decide

theorem sub_ofNat (x y : Nat) (hx : x < 2 ^ 64) (h : y ≤ x) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show y < 2 ^ 64 by omega), Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (show x - y < 2 ^ 64 by omega)]
  omega

theorem and_bit (n z : Nat) (hn : n ≤ 1) (hz : z ≤ 1) :
    BitVec.ofNat 64 n &&& BitVec.ofNat 64 z = BitVec.ofNat 64 (if z = 1 then n else 0) := by
  interval_cases n <;> interval_cases z <;> decide

def nqTailInstructions : List Instr :=
  [.LD .x8 .x6 0, .AND .x8 .x8 .x3, .ADD .x14 .x13 .x15, .SLTU .x14 .x8 .x14, .SUB .x12 .x12 .x14,
   .ADDI .x7 .x12 1, .SRLI .x12 .x7 1, .SLTU .x14 .x0 .x12, .AND .x5 .x5 .x14, .LUI .x10 528,
   .SD .x10 .x5 0, .SD .x10 .x14 8, .SD .x10 .x12 16, .JAL .x0 (BitVec.ofInt 21 (-7060))]
def nqTailEnd (state : State) : State := nqTailInstructions.foldl execInstrBr state

set_option maxRecDepth 100000 in
theorem nqTailEnd_fields (state : State) (L AL c b qh n : Nat) (hAL : AL < 2 ^ 32) (hc : c < 2 ^ 32)
    (hb : b ≤ 1) (hqh : qh < 2 ^ 32) (hn : n ≤ 1) (hk : (if AL < c + b then 1 else 0) ≤ qh)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1965))
    (r6 : state.getReg .x6 = wordAddress (workSlot 256) (16 + 8 * L))
    (mAL : state.getMem (wordAddress (workSlot 256) (16 + 8 * L)) &&& state.getReg .x3 = BitVec.ofNat 64 AL)
    (r13 : state.getReg .x13 = BitVec.ofNat 64 c) (r15 : state.getReg .x15 = BitVec.ofNat 64 b)
    (r12 : state.getReg .x12 = BitVec.ofNat 64 qh) (r5 : state.getReg .x5 = BitVec.ofNat 64 n) :
    let m := (qh - (if AL < c + b then 1 else 0) + 1) / 2
    (nqTailEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 213) ∧
    (nqTailEnd state).getReg .x12 = BitVec.ofNat 64 m ∧
    (nqTailEnd state).getReg .x7 = BitVec.ofNat 64 (qh - (if AL < c + b then 1 else 0) + 1) ∧
    (nqTailEnd state).getMem (0x210000#64 + 0#64) = BitVec.ofNat 64 (if (if 0 < m then 1 else 0) = 1 then n else 0) ∧
    (nqTailEnd state).getMem (0x210000#64 + 8#64) = BitVec.ofNat 64 (if 0 < m then 1 else 0) ∧
    (nqTailEnd state).getMem (0x210000#64 + 16#64) = BitVec.ofNat 64 m ∧
    (∀ address, address ≠ 0x210000#64 + 0#64 → address ≠ 0x210000#64 + 8#64 → address ≠ 0x210000#64 + 16#64 →
      (nqTailEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x10 → reg ≠ .x12 → reg ≠ .x14 →
      (nqTailEnd state).getReg reg = state.getReg reg) := by
  intro m
  have k1 : (if AL < c + b then 1 else 0) ≤ 1 := by split <;> omega
  have s1 := sltu_ofNat AL (c + b) (by omega) (by omega)
  have s2 := sub_ofNat qh (if AL < c + b then 1 else 0) (by omega) hk
  have s3 : BitVec.ofNat 64 (qh - (if AL < c + b then 1 else 0)) + 1#64 =
      BitVec.ofNat 64 (qh - (if AL < c + b then 1 else 0) + 1) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]
  have s4 : BitVec.ofNat 64 (qh - (if AL < c + b then 1 else 0) + 1) >>> (1 : BitVec 6).toNat =
      BitVec.ofNat 64 m := by
    rw [ushr_ofNat _ _ (by omega)]; rfl
  have s5 : (if BitVec.ult (0 : BitVec 64) (BitVec.ofNat 64 m) then (1 : BitVec 64) else 0) =
      BitVec.ofNat 64 (if 0 < m then 1 else 0) := sltu_ofNat 0 m (by norm_num) (by omega)
  have s5' : (if BitVec.ult (0#64) (BitVec.ofNat 64 m) then (1 : BitVec 64) else 0) =
      BitVec.ofNat 64 (if 0 < m then 1 else 0) := sltu_ofNat 0 m (by norm_num) (by omega)
  have s6 := and_bit n (if 0 < m then 1 else 0) hn (by split <;> omega)
  simp only [nqTailEnd, nqTailInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, reduceCtorEq, ↓reduceIte, pc, ext0, ext8, ext16, ext1', BitVec.add_zero,
    r6, r12, r13, r15, r5, mAL, BitVec.ofNat_add_ofNat, s1, s2, s3, s4, lui528, reg_zero, reg_setMem, mem_set, pc_setMem, MachineState.getMem_setReg]
  try simp only [s5, s5', s6]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · first | trivial | rfl
  · first | trivial | rfl
  · rw [if_neg (by decide), if_neg (by decide)]
  · rw [if_neg (by decide)]
  · first | trivial | rfl
  · intro address h0 h8 h16; rw [if_neg h16, if_neg h8, if_neg h0]
  · intro reg h5 h7 h8 h10 h12 h14; cases reg <;> simp_all [reg_zero]

theorem run_nqTail (state : State) (L : Nat) (hL : 16 + 8 * L + 8 ≤ 4096)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1965))
    (r6 : state.getReg .x6 = wordAddress (workSlot 256) (16 + 8 * L)) :
    Runs Program.image state (nqTailEnd state) 14 14 := by
  have h := run_pathPriced nqTailInstructions
    [1965,1966,1967,1968,1969,1970,1971,1972,1973,1974,1975,1976,1977,1978] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [nqTailInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · refine load_valid _ _ _ _ 256 (16 + 8 * L) (by omega) (by omega) hL ?_
        simp [nqTailInstructions, r6, ext0']
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · refine store_valid _ _ _ _ 272 0 (by decide) (by decide) (by decide) ?_
        simp only [nqTailInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, lui528, MachineState.getMem_setReg]
        decide
      · refine store_valid _ _ _ _ 272 8 (by decide) (by decide) (by decide) ?_
        simp only [nqTailInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, lui528, reg_setMem]
        decide
      · refine store_valid _ _ _ _ 272 16 (by decide) (by decide) (by decide) ?_
        simp only [nqTailInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, lui528, reg_setMem]
        decide
      all_goals rfl)
  exact h

def nqZeroInstructions : List Instr :=
  [.ADDI .x12 .x0 0, .JAL .x0 (BitVec.ofInt 21 (-7068))]
def nqZeroEnd (state : State) : State := nqZeroInstructions.foldl execInstrBr state

theorem nqZeroEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1979)) :
    (nqZeroEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 213) ∧
    (nqZeroEnd state).getReg .x12 = BitVec.ofNat 64 0 ∧
    (∀ address, (nqZeroEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x12 → (nqZeroEnd state).getReg reg = state.getReg reg) := by
  simp only [nqZeroEnd, nqZeroInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, reduceCtorEq, ↓reduceIte, pc, ext0, BitVec.add_zero, reg_zero,
    MachineState.getMem_setReg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · first | rfl | trivial | decide
  · intro address; first | rfl | trivial
  · intro reg h12; cases reg <;> simp_all [reg_zero]

theorem run_nqZero (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1979)) :
    Runs Program.image state (nqZeroEnd state) 2 2 := by
  have h := run_pathPriced nqZeroInstructions [1979,1980] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [nqZeroInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · rfl
      · rfl)
  exact h

/-! ### Arithmetic glue -/

open ExactDivMath in
theorem nq_bigA (A D n : ℕ) (L : ℕ) (hD : 0 < D) (hDhi : D < B ^ L) (hn : n ≤ 1) (hnA : n ≤ A)
    (hQ : (A - n) / D ≤ 2 ^ 29) : A < B ^ (L + 1) ∧ (A - n) < ((A - n) / D + 1) * D := by
  have h1 : A - n < ((A - n) / D + 1) * D := (Nat.div_lt_iff_lt_mul hD).1 (Nat.lt_succ_self _)
  refine ⟨?_, h1⟩
  have h2 : ((A - n) / D + 1) * D ≤ (2 ^ 29 + 1) * D := Nat.mul_le_mul_right _ (by omega)
  have h3 : B ^ (L + 1) = 4294967296 * B ^ L := by rw [pow_succ, B_eq]; ring
  omega

open ExactDivMath in
theorem nq_W (A L : ℕ) (hL : 1 ≤ L) (hA : A < B ^ (L + 1)) :
    A / B ^ L % B * 2 ^ 32 + A / B ^ (L - 1) % B = A / B ^ (L - 1) := by
  have hBL : 0 < B ^ L := pow_pos B_pos L
  have e : A / B ^ (L - 1) / B = A / B ^ L := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ, Nat.sub_add_cancel hL]
  have lt : A / B ^ L < B := by
    rw [Nat.div_lt_iff_lt_mul hBL, ← pow_succ']; exact hA
  rw [Nat.mod_eq_of_lt lt, ← e, show (2 : ℕ) ^ 32 = B from rfl, Nat.mul_comm]
  exact Nat.div_add_mod _ _

open ExactDivMath in
theorem nq_shift (V L s : ℕ) (hL : 1 ≤ L) (hs : s < 32) :
    V * 2 ^ s / B ^ (L - 1) =
      V / B ^ (L - 1) * 2 ^ s + (if 2 ≤ L then V / B ^ (L - 2) % B else 0) / 2 ^ (32 - s) := by
  by_cases h : 2 ≤ L
  · rw [if_pos h, NQMath.top_shift V (L - 1) s hs (by omega), show L - 1 - 1 = L - 2 by omega]
  · rw [if_neg h, show L - 1 = 0 by omega]; simp

open ExactDivMath in
theorem nq_estimate (A D n L s : ℕ) (hL : 1 ≤ L) (hn : n ≤ 1) (hnA : n ≤ A) (hD : 0 < D)
    (hDhi : D < B ^ L) (hQ : (A - n) / D ≤ 2 ^ 29) (hs : s < 32)
    (hV : 2 ^ 30 ≤ D / B ^ (L - 1) * 2 ^ s) (hV' : D / B ^ (L - 1) * 2 ^ s < 2 ^ 32) :
    let d1 := if 2 ≤ L then D / B ^ (L - 2) % B else 0
    let a2 := if 2 ≤ L then A / B ^ (L - 2) % B else 0
    let W := A / B ^ L % B * 2 ^ 32 + A / B ^ (L - 1) % B
    let Dt := D / B ^ (L - 1) * 2 ^ s + d1 / 2 ^ (32 - s)
    let Nt := W * 2 ^ s + a2 / 2 ^ (32 - s)
    W * 2 ^ s < 2 ^ 64 ∧ Nt < 2 ^ 64 ∧ (A - n) / D ≤ Nt / Dt ∧ Nt / Dt ≤ (A - n) / D + 1 ∧
      A < B ^ (L + 1) ∧ d1 < 2 ^ 32 ∧ a2 < 2 ^ 32 := by
  intro d1 a2 W Dt Nt
  obtain ⟨bigA, _⟩ := nq_bigA A D n L hD hDhi hn hnA hQ
  have hB : B = 2 ^ 32 := rfl
  have hd1 : d1 < 2 ^ 32 := by
    show (if 2 ≤ L then D / B ^ (L - 2) % B else 0) < 2 ^ 32
    split
    · exact Nat.mod_lt _ B_pos
    · norm_num
  have ha2 : a2 < 2 ^ 32 := by
    show (if 2 ≤ L then A / B ^ (L - 2) % B else 0) < 2 ^ 32
    split
    · exact Nat.mod_lt _ B_pos
    · norm_num
  have eW : W = A / B ^ (L - 1) := nq_W A L hL bigA
  have eDt : Dt = D * 2 ^ s / B ^ (L - 1) := (nq_shift D L s hL hs).symm
  have eNt : Nt = A * 2 ^ s / B ^ (L - 1) := by
    show W * 2 ^ s + a2 / 2 ^ (32 - s) = _
    rw [eW, nq_shift A L s hL hs]
  have est := NQMath.estimate A D n s Dt Nt (B ^ (L - 1)) ((A - n) / D) (pow_pos B_pos _) hD hn hnA rfl eDt eNt
    (by have : D / B ^ (L - 1) * 2 ^ s ≤ Dt := Nat.le_add_right _ _
        omega)
  -- Dt < 2^32
  have hs2 : (2 : ℕ) ^ 32 = 2 ^ (32 - s) * 2 ^ s := by rw [← pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ s := by positivity
  have top : D / B ^ (L - 1) < 2 ^ (32 - s) := by
    rw [hs2] at hV'; exact Nat.lt_of_mul_lt_mul_right hV'
  have top' : (D / B ^ (L - 1) + 1) * 2 ^ s ≤ 2 ^ 32 := by
    rw [hs2]; exact Nat.mul_le_mul_right _ top
  have low : d1 / 2 ^ (32 - s) < 2 ^ s := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), Nat.mul_comm, ← hs2]; exact hd1
  have dt32 : Dt < 2 ^ 32 := by
    show D / B ^ (L - 1) * 2 ^ s + d1 / 2 ^ (32 - s) < 2 ^ 32
    have : (D / B ^ (L - 1) + 1) * 2 ^ s = D / B ^ (L - 1) * 2 ^ s + 2 ^ s := by ring
    omega
  have nt64 : Nt < 2 ^ 64 := by
    have h1 := est.2.2
    have h2 : ((A - n) / D + 1) * (Dt + 1) ≤ (2 ^ 29 + 1) * 2 ^ 32 :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  refine ⟨?_, nt64, est.1, est.2.1, bigA, hd1, ha2⟩
  have : W * 2 ^ s ≤ Nt := Nat.le_add_right _ _
  omega

theorem nq_correct (A D n qh : ℕ) (hn : n ≤ 1) (hnA : n ≤ A) (hD : 0 < D)
    (h1 : (A - n) / D ≤ qh) (h2 : qh ≤ (A - n) / D + 1) :
    (if A < qh * D + n then 1 else 0) ≤ qh ∧ qh - (if A < qh * D + n then 1 else 0) = (A - n) / D := by
  have lo : (A - n) / D * D ≤ A - n := Nat.div_mul_le_self _ _
  have hi : A - n < ((A - n) / D + 1) * D := (Nat.div_lt_iff_lt_mul hD).1 (Nat.lt_succ_self _)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (A - n) / D := ⟨_, rfl⟩
  rw [← hQ] at lo hi h1 h2 ⊢
  have hm : (Q + 1) * D = Q * D + D := by ring
  rcases Nat.eq_or_lt_of_le h2 with e | e
  · subst e
    have c : A < (Q + 1) * D + n := by omega
    rw [if_pos c]; omega
  · have q : qh = Q := by omega
    subst q
    have c : ¬ A < qh * D + n := by omega
    rw [if_neg c]; omega

/-! ### The main path from 1894 to 214 -/

theorem main_ne (reg : Reg) (h : MainRegister reg) :
    reg ≠ .x1 ∧ reg ≠ .x3 ∧ reg ≠ .x4 ∧ reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x8 ∧ reg ≠ .x9 ∧
      reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x14 ∧ reg ≠ .x15 := by
  unfold MainRegister at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> decide

open ExactDivMath in
set_option maxRecDepth 100000 in
theorem run_nqMain (state : State) (index L La A D n : ℕ) (hi : index ≤ 8) (hL : 1 ≤ L) (hL9 : L ≤ 9)
    (hLa : L ≤ La) (hLa9 : La ≤ 512) (hn : n ≤ 1) (hnA : n ≤ A) (hDlo : B ^ (L - 1) ≤ D) (hDhi : D < B ^ L)
    (hAhi : A < B ^ La) (hQ : (A - n) / D ≤ 2 ^ 29)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1894))
    (r3 : state.getReg .x3 = BitVec.ofNat 64 La) (r4 : state.getReg .x4 = BitVec.ofNat 64 L)
    (r10 : state.getReg .x10 = workSlot 256) (r11 : state.getReg .x11 = workSlot (192 + index))
    (memD : ∀ j < L, state.getMem (wordAddress (workSlot (192 + index)) (16 + 8 * j)) =
      BitVec.ofNat 64 (D / B ^ j % B))
    (memA : ∀ j < La, state.getMem (wordAddress (workSlot 256) (16 + 8 * j)) =
      BitVec.ofNat 64 (A / B ^ j % B))
    (mn : state.getMem (workSlot 256) = BitVec.ofNat 64 n) :
    ∃ finish steps, Runs Program.image state finish steps (73 + 14 * L) ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 213) ∧
      finish.getReg .x12 = BitVec.ofNat 64 (((A - n) / D + 1) / 2) ∧
      finish.getReg .x7 = BitVec.ofNat 64 ((A - n) / D + 1) ∧
      finish.getReg .x1 = BitVec.ofNat 64 (2 ^ 32 - 1) ∧
      finish.getReg .x4 = BitVec.ofNat 64 L ∧ finish.getReg .x11 = workSlot (192 + index) ∧
      finish.getMem (0x210000#64 + 0#64) = BitVec.ofNat 64
        (if (if 0 < ((A - n) / D + 1) / 2 then 1 else 0) = 1 then n else 0) ∧
      finish.getMem (0x210000#64 + 8#64) = BitVec.ofNat 64 (if 0 < ((A - n) / D + 1) / 2 then 1 else 0) ∧
      finish.getMem (0x210000#64 + 16#64) = BitVec.ofNat 64 (((A - n) / D + 1) / 2) ∧
      (∀ address, address ≠ 0x210000#64 + 0#64 → address ≠ 0x210000#64 + 8#64 →
        address ≠ 0x210000#64 + 16#64 → finish.getMem address = state.getMem address) ∧
      (∀ reg, MainRegister reg → finish.getReg reg = state.getReg reg) := by
  have hB : B = 2 ^ 32 := rfl
  have hBpos : 0 < B := B_pos
  have hD : 0 < D := lt_of_lt_of_le (pow_pos hBpos _) hDlo
  -- digits
  have topD : D / B ^ (L - 1) < B := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hBpos _), ← pow_succ', Nat.sub_add_cancel hL]; exact hDhi
  have topD1 : 1 ≤ D / B ^ (L - 1) := (Nat.le_div_iff_mul_le (pow_pos hBpos _)).2 (by simpa using hDlo)
  have mdtop : state.getMem (wordAddress (workSlot (192 + index)) (8 * L + 8)) =
      BitVec.ofNat 64 (D / B ^ (L - 1)) := by
    rw [show 8 * L + 8 = 16 + 8 * (L - 1) by omega, memD (L - 1) (by omega), Nat.mod_eq_of_lt topD]
  have md1 : 2 ≤ L → state.getMem (wordAddress (workSlot (192 + index)) (8 * L + 0)) =
      BitVec.ofNat 64 (D / B ^ (L - 2) % B) := by
    intro h; rw [show 8 * L + 0 = 16 + 8 * (L - 2) by omega, memD (L - 2) (by omega)]
  have maL : L < La → state.getMem (wordAddress (workSlot 256) (8 * L + 16)) =
      BitVec.ofNat 64 (A / B ^ L % B) := by
    intro h; rw [show 8 * L + 16 = 16 + 8 * L by omega, memA L h]
  have ma1 : state.getMem (wordAddress (workSlot 256) (8 * L + 8)) = BitVec.ofNat 64 (A / B ^ (L - 1) % B) := by
    rw [show 8 * L + 8 = 16 + 8 * (L - 1) by omega, memA (L - 1) (by omega)]
  have ma2 : 2 ≤ L → state.getMem (wordAddress (workSlot 256) (8 * L + 0)) =
      BitVec.ofNat 64 (A / B ^ (L - 2) % B) := by
    intro h; rw [show 8 * L + 0 = 16 + 8 * (L - 2) by omega, memA (L - 2) (by omega)]
  have aLz : ¬ L < La → A / B ^ L % B = 0 := by
    intro h
    have : A / B ^ L = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hAhi (Nat.pow_le_pow_right hBpos (by omega)))
    rw [this, Nat.zero_mod]
  have aLeq : (if L < La then A / B ^ L % B else 0) = A / B ^ L % B := by
    split
    · rfl
    · rename_i h; rw [aLz h]
  -- header
  obtain ⟨pc1, h8, h9, h14, h12, h3, h5, hmem1, hregs1⟩ :=
    nqHeadEnd_fields state index L La (D / B ^ (L - 1)) (D / B ^ (L - 2) % B) (A / B ^ L % B)
      (A / B ^ (L - 1) % B) (A / B ^ (L - 2) % B) hi (by omega) (by omega) (Nat.mod_lt _ hBpos)
      (Nat.mod_lt _ hBpos) (Nat.mod_lt _ hBpos) (Nat.mod_lt _ hBpos) pc r3 r4 r10 r11 mdtop md1 maL ma1 ma2
  have run1 := run_nqHead state index L hi (by omega) pc r4 r10 r11
  set s1 := nqHeadEnd state
  rw [aLeq] at h12
  -- clz
  obtain ⟨cz1, cz2, cz3, cz4⟩ := NQMath.clzAll_spec (D / B ^ (L - 1)) topD1 topD
  obtain ⟨g8, g5, pc2, hmem2, hregs2⟩ := nqStages_fields s1 (D / B ^ (L - 1)) topD pc1 h8 h5
  have run2 := run_nqStages s1 pc1
  set s2 := nqStagesEnd s1
  set s := (NQMath.clzAll (D / B ^ (L - 1))).2
  rw [cz1] at g8 cz2 cz3
  -- estimate
  obtain ⟨eW, eN, eLo, eHi, bigA, hd1, ha2⟩ := nq_estimate A D n L s hL hn hnA hD hDhi hQ cz4 cz2 cz3
  have k2 := fun reg (a : reg ≠ .x5) (b : reg ≠ .x8) (c : reg ≠ .x13) => hregs2 reg a b c
  obtain ⟨pc3, t12, t15, t5, t6, t7, t9, t13, t1, hmem3, hregs3⟩ :=
    nqTEnd_fields s2 index L (D / B ^ (L - 1) * 2 ^ s) s (if 2 ≤ L then D / B ^ (L - 2) % B else 0)
      (A / B ^ L % B * 2 ^ 32 + A / B ^ (L - 1) % B) (if 2 ≤ L then A / B ^ (L - 2) % B else 0) n hi (by omega)
      cz2 cz3 cz4 hd1 ha2 eW eN pc2 g8 g5
      (by rw [k2 .x9 (by decide) (by decide) (by decide), h9])
      (by rw [k2 .x12 (by decide) (by decide) (by decide), h12])
      (by rw [k2 .x14 (by decide) (by decide) (by decide), h14])
      (by rw [k2 .x4 (by decide) (by decide) (by decide), hregs1 .x4 (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r4])
      (by rw [k2 .x10 (by decide) (by decide) (by decide), hregs1 .x10 (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r10])
      (by rw [k2 .x11 (by decide) (by decide) (by decide), hregs1 .x11 (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r11])
      (by rw [hmem2, hmem1, mn])
  have run3 := run_nqT s2 pc2 (by
      rw [k2 .x10 (by decide) (by decide) (by decide), hregs1 .x10 (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r10])
  set s3 := nqTEnd s2
  set qh := ((A / B ^ L % B * 2 ^ 32 + A / B ^ (L - 1) % B) * 2 ^ s +
      (if 2 ≤ L then A / B ^ (L - 2) % B else 0) / 2 ^ (32 - s)) /
    (D / B ^ (L - 1) * 2 ^ s + (if 2 ≤ L then D / B ^ (L - 2) % B else 0) / 2 ^ (32 - s)) with hqh
  have qh32 : qh < 2 ^ 32 := by omega
  -- loop
  have hDf : ∀ j, D / B ^ j % B < B := fun j => Nat.mod_lt _ hBpos
  have hAf : ∀ j, A / B ^ j % B < B := fun j => Nat.mod_lt _ hBpos
  obtain ⟨s4, steps4, run4, pc4, l13, l15, l6, hmem4, hregs4⟩ :=
    run_nqLoop (fun j => D / B ^ j % B) (fun j => A / B ^ j % B) index L qh n hi (by omega) qh32 hn hDf hAf
      L 0 s3 (by omega) (by omega) pc3 t6 t7 t9 t12 t1 (by rw [t13]; rfl) (by rw [t15]; rfl)
      (by intro j hj; rw [hmem3, hmem2, hmem1, memD j hj])
      (by intro j hj; rw [hmem3, hmem2, hmem1, memA j (by omega)])
  -- tail
  obtain ⟨cb, bb⟩ := chain_bounds qh n hn (fun j => D / B ^ j % B) (fun j => A / B ^ j % B) hDf L
  have fin := NQMath.chain_final qh D A n L hn (fun j => D / B ^ j % B) (fun j => A / B ^ j % B)
    (fun _ => rfl) (fun _ => rfl) hDhi
  set c := (NQMath.chain qh (fun j => D / B ^ j % B) (fun j => A / B ^ j % B) n L).1
  set b := (NQMath.chain qh (fun j => D / B ^ j % B) (fun j => A / B ^ j % B) n L).2
  have ALlt : A / B ^ L < B := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hBpos _), ← pow_succ']; exact bigA
  have kEq : (if A / B ^ L < c + b then 1 else 0) = (if A < qh * D + n then 1 else 0) := by
    by_cases h : A < qh * D + n
    · rw [if_pos h, if_pos (fin.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (fin.2 h'))]
  obtain ⟨kle, keq⟩ := nq_correct A D n qh hn hnA hD eLo eHi
  rw [← kEq] at kle keq
  have x3eq : s4.getReg .x3 = if L < La then BitVec.allOnes 64 else 0#64 := by
    rw [hregs4 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hregs3 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide),
      k2 .x3 (by decide) (by decide) (by decide), h3]
  have mAL : s4.getMem (wordAddress (workSlot 256) (16 + 8 * L)) &&& s4.getReg .x3 =
      BitVec.ofNat 64 (A / B ^ L) := by
    rw [x3eq, hmem4, hmem3, hmem2, hmem1]
    by_cases h : L < La
    · rw [if_pos h, memA L h, Nat.mod_eq_of_lt ALlt]; exact BitVec.and_allOnes
    · rw [if_neg h, BitVec.and_zero]
      have : A / B ^ L = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hAhi (Nat.pow_le_pow_right hBpos (by omega)))
      rw [this]
  have x5eq : s4.getReg .x5 = BitVec.ofNat 64 n := by
    rw [hregs4 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), t5]
  have x12eq : s4.getReg .x12 = BitVec.ofNat 64 qh := by
    rw [hregs4 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), t12]
  obtain ⟨pc5, x12F, x7F, w0, w8, w16, hmem5, hregs5⟩ :=
    nqTailEnd_fields s4 L (A / B ^ L) c b qh n ALlt (by omega) bb qh32 hn kle pc4 l6 mAL l13 l15 x12eq x5eq
  have run5 := run_nqTail s4 L (by omega) pc4 l6
  rw [keq] at w0 w8 w16 x12F x7F
  have x1F : (nqTailEnd s4).getReg .x1 = BitVec.ofNat 64 (2 ^ 32 - 1) := by
    rw [hregs5 .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hregs4 .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), t1]
  have x4F : (nqTailEnd s4).getReg .x4 = BitVec.ofNat 64 L := by
    rw [hregs5 .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hregs4 .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hregs3 .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide),
      k2 .x4 (by decide) (by decide) (by decide), hregs1 .x4 (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r4]
  have x11F : (nqTailEnd s4).getReg .x11 = workSlot (192 + index) := by
    rw [hregs5 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hregs4 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hregs3 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide),
      k2 .x11 (by decide) (by decide) (by decide), hregs1 .x11 (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r11]
  have run := (((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5
  rw [show 18 + 21 + 20 + 14 * L + 14 = 73 + 14 * L by ring] at run
  refine ⟨_, _, run, pc5, x12F, x7F, x1F, x4F, x11F, w0, w8, w16, ?_, ?_⟩
  · intro address a0 a8 a16
    rw [hmem5 address a0 a8 a16, hmem4, hmem3, hmem2, hmem1]
  · intro reg main
    obtain ⟨n1, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := main_ne reg main
    rw [hregs5 reg n5 n7 n8 n10 n12 n14, hregs4 reg n6 n7 n8 n13 n14 n15,
      hregs3 reg n1 n5 n6 n7 n8 n9 n12 n13 n14 n15, k2 reg n5 n8 n13,
      hregs1 reg n3 n5 n6 n7 n8 n9 n12 n13 n14 n15]

/-! ### The whole block, from the jump at 196 -/

open ExactDivMath in
theorem stores_digit {st : State} {addr : BitVec 64} {ng : Bool} {ds : List Nat} (h : Stores st addr ng ds)
    (j : Nat) (hj : j < ds.length) :
    st.getMem (wordAddress addr (16 + 8 * j)) = BitVec.ofNat 64 (limbValue ds / B ^ j % B) := by
  obtain ⟨_, _, _, valid, _, _, limbs⟩ := h
  rw [limbValue_digit ds valid j, List.getD_eq_getElem _ _ hj]
  exact limbs ⟨j, hj⟩

theorem stores_result (st : State) (neg : Bool) (m : Nat) (hm : m < 2 ^ 32)
    (w0 : st.getMem (0x210000#64 + 0#64) =
      BitVec.ofNat 64 (if (if 0 < m then 1 else 0) = 1 then (if neg then 1 else 0) else 0))
    (w8 : st.getMem (0x210000#64 + 8#64) = BitVec.ofNat 64 (if 0 < m then 1 else 0))
    (w16 : st.getMem (0x210000#64 + 16#64) = BitVec.ofNat 64 m) :
    Stores st (workSlot 272) (neg && decide (0 < m)) (if 0 < m then [m] else []) := by
  have a0 : workSlot 272 = 0x210000#64 + 0#64 := by decide
  have a8 : workSlot 272 + 8 = 0x210000#64 + 8#64 := by decide
  have a16 : limbAddress (workSlot 272) 0 = 0x210000#64 + 16#64 := by decide
  by_cases h : 0 < m
  · rw [if_pos h] at w0 w8 ⊢
    rw [if_pos rfl] at w0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [a0, w0]; cases neg <;> simp [h] <;> try rfl
    · rw [a8, w8]; rfl
    · simp [Program.limbCapacity]
    · intro x hx; simp at hx; subst hx; exact hm
    · intro e; cases e
    · intro _; simp; omega
    · intro ⟨i, hi⟩
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_one_iff] at hi
      subst hi
      show st.getMem (limbAddress (workSlot 272) 0) = BitVec.ofNat 64 m
      rw [a16, w16]
  · rw [if_neg h] at w0 w8 ⊢
    rw [if_neg (by decide)] at w0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [a0, w0]; simp [h] <;> try rfl
    · rw [a8, w8]; rfl
    · simp
    · intro x hx; simp at hx
    · intro _; simp [h]
    · intro e; exact absurd rfl e
    · intro i; exact i.elim0

open ExactDivMath in
set_option maxRecDepth 100000 in
theorem run_nqBlock (state : State) (index : Nat) (neg : Bool) (ad dd : List Nat) (hi : index ≤ 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1893))
    (r3 : state.getReg .x3 = state.getMem (workSlot 256 + 8))
    (r4 : state.getReg .x4 = state.getMem (workSlot (192 + index) + 8))
    (r10 : state.getReg .x10 = workSlot 256) (r11 : state.getReg .x11 = workSlot (192 + index))
    (sA : Stores state (workSlot 256) neg ad) (sD : Stores state (workSlot (192 + index)) false dd)
    (hdd : dd ≠ []) (hlen : dd.length ≤ 9)
    (hQ : (limbValue ad - (if neg then 1 else 0)) / limbValue dd ≤ 2 ^ 29) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ 74 + 14 * dd.length ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 213) ∧
      finish.getReg .x12 = BitVec.ofNat 64 (((limbValue ad - (if neg then 1 else 0)) / limbValue dd + 1) / 2) ∧
      (0 < ((limbValue ad - (if neg then 1 else 0)) / limbValue dd + 1) / 2 → Stores finish (workSlot 272)
        (neg && decide (0 < ((limbValue ad - (if neg then 1 else 0)) / limbValue dd + 1) / 2))
        (if 0 < ((limbValue ad - (if neg then 1 else 0)) / limbValue dd + 1) / 2 then
          [((limbValue ad - (if neg then 1 else 0)) / limbValue dd + 1) / 2] else [])) ∧
      (0 < ((limbValue ad - (if neg then 1 else 0)) / limbValue dd + 1) / 2 →
        finish.getReg .x7 = BitVec.ofNat 64 ((limbValue ad - (if neg then 1 else 0)) / limbValue dd + 1) ∧
        finish.getReg .x1 = BitVec.ofNat 64 (2 ^ 32 - 1) ∧
        finish.getReg .x4 = BitVec.ofNat 64 dd.length ∧ finish.getReg .x11 = workSlot (192 + index)) ∧
      (∀ address, (∀ off < 4096, address ≠ wordAddress (workSlot 272) off) →
        finish.getMem address = state.getMem address) ∧
      MainPreserved state finish := by
  have hBpos : 0 < B := B_pos
  have sA' := sA
  have sD' := sD
  obtain ⟨sa0, sa8, saCap, saValid, saEmpty, saLast, _⟩ := sA'
  obtain ⟨_, sd8, _, sdValid, _, sdLast, _⟩ := sD'
  have hDlo : B ^ (dd.length - 1) ≤ limbValue dd := limbValue_last_lower' dd hdd (sdLast hdd)
  have hDhi : limbValue dd < B ^ dd.length := limbValue_lt_pow dd sdValid
  have hAhi : limbValue ad < B ^ ad.length := limbValue_lt_pow ad saValid
  have hD : 0 < limbValue dd := lt_of_lt_of_le (pow_pos hBpos _) hDlo
  have hL : 1 ≤ dd.length := by
    rcases dd with _ | ⟨x, xs⟩
    · exact absurd rfl hdd
    · simp
  have hn : (if neg then 1 else 0) ≤ 1 := by split <;> omega
  have hnA : (if neg then 1 else 0) ≤ limbValue ad := by
    cases neg
    · simp
    · have ne : ad ≠ [] := fun e => by have := saEmpty e; simp at this
      have := limbValue_last_lower' ad ne (saLast ne)
      have : 0 < B ^ (ad.length - 1) := pow_pos hBpos _
      simp; omega
  have mn : state.getMem (workSlot 256) = BitVec.ofNat 64 (if neg then 1 else 0) := by
    rw [sa0]; cases neg <;> rfl
  -- jump
  have run0 : Runs Program.image state state 0 0 := Runs.zero _ _
  have run1 : Runs Program.image state state 0 0 := Runs.zero _ _
  let s1 := state
  have pc1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 1893) := pc
  have e10 : s1.getReg .x10 = workSlot 256 := r10
  have e11 : s1.getReg .x11 = workSlot (192 + index) := r11
  have x3 : s1.getReg .x3 = BitVec.ofNat 64 ad.length := by rw [r3]; exact sa8
  have x4 : s1.getReg .x4 = BitVec.ofNat 64 dd.length := by rw [r4]; exact sd8
  have mem1 : ∀ a, s1.getMem a = state.getMem a := fun _ => rfl
  have regs1 : ∀ r, MainRegister r → s1.getReg r = state.getReg r := fun _ _ => rfl
  have capA : ad.length ≤ 256 := saCap
  by_cases hlt : ad.length < dd.length
  · -- zero path
    have ult : BitVec.ult (s1.getReg .x3) (s1.getReg .x4) = true := by
      rw [x3, x4, ult_ofNat64 _ _ (by omega) (by omega)]; simp [hlt]
    have run2 := MulWide.run_bltu_taken s1 1893 .x3 .x4 344 pc1 (by decide) rfl ult
    set s2 := s1.setPC (s1.pc + signExtend13 344)
    have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 1979) := by
      show s1.pc + signExtend13 344 = _
      rw [pc1]; decide
    have mem2 : ∀ a, s2.getMem a = state.getMem a := fun a => (mem_pc s1 _ a).trans (mem1 a)
    have regs2 : ∀ r, s2.getReg r = s1.getReg r := fun r => reg_pc s1 _ r
    obtain ⟨zpc, z12, zmem, zregs⟩ := nqZeroEnd_fields s2 pc2
    have run3 := run_nqZero s2 pc2
    have small : limbValue ad < limbValue dd :=
      lt_of_lt_of_le hAhi (le_trans (Nat.pow_le_pow_right hBpos (by omega)) hDlo)
    have q0 : (limbValue ad - (if neg then 1 else 0)) / limbValue dd = 0 := Nat.div_eq_of_lt (by omega)
    rw [q0]
    refine ⟨_, _, _, (run0.thenDo run1).thenDo (run2.thenDo run3), by omega, zpc, z12,
      fun h => absurd h (by decide), fun h => absurd h (by decide), ?_, ?_⟩
    · intro address _
      rw [zmem address]
      exact mem2 address
    · intro r h
      rw [zregs r (main_ne r h).2.2.2.2.2.2.2.2.2.2.1, regs2]
  · -- main path
    have ult : BitVec.ult (s1.getReg .x3) (s1.getReg .x4) = false := by
      rw [x3, x4, ult_ofNat64 _ _ (by omega) (by omega)]; simp [hlt]
    have run2 := MulWide.run_bltu_fall s1 1893 .x3 .x4 344 pc1 (by decide) rfl ult
    set s2 := s1.setPC (BitVec.ofNat 64 (4096 + 4 * (1893 + 1)))
    have regs2 : ∀ r, s2.getReg r = s1.getReg r := fun r => reg_pc s1 _ r
    have mem2 : ∀ a, s2.getMem a = state.getMem a := fun a => (mem_pc s1 _ a).trans (mem1 a)
    obtain ⟨fin, steps, run3, pcF, x12F, x7F, x1F, x4F, x11F, w0, w8, w16, memF, regsF⟩ :=
      run_nqMain s2 index dd.length ad.length (limbValue ad) (limbValue dd) (if neg then 1 else 0) hi hL hlen
        (by omega) (by omega) hn hnA hDlo hDhi hAhi hQ rfl (by rw [regs2, x3]) (by rw [regs2, x4])
        (by rw [regs2, e10]) (by rw [regs2, e11])
        (by intro j hj; rw [mem2]; exact stores_digit sD j hj)
        (by intro j hj; rw [mem2]; exact stores_digit sA j hj)
        (by rw [mem2, mn])
    have mlt : ((limbValue ad - (if neg then 1 else 0)) / limbValue dd + 1) / 2 < 2 ^ 32 := by omega
    refine ⟨fin, _, _, (run0.thenDo run1).thenDo (run2.thenDo run3), by omega, pcF, x12F,
      fun _ => stores_result fin neg _ mlt w0 w8 w16, fun _ => ⟨x7F, x1F, x4F, x11F⟩, ?_, ?_⟩
    · intro address out
      rw [memF address
        (by rw [show (0x210000#64 + 0#64 : BitVec 64) = wordAddress (workSlot 272) 0 by decide]; exact out 0 (by decide))
        (by rw [show (0x210000#64 + 8#64 : BitVec 64) = wordAddress (workSlot 272) 8 by decide]; exact out 8 (by decide))
        (by rw [show (0x210000#64 + 16#64 : BitVec 64) = wordAddress (workSlot 272) 16 by decide]; exact out 16 (by decide)),
        mem2]
    · intro r h
      rw [regsF r h, regs2]

end HermiteSVP.RiscvCandidate.ExactDiv
