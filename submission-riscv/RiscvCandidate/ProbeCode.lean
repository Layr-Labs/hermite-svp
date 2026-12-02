import RiscvCandidate.LcmpCode
import RiscvCandidate.ExactDivWork
import RiscvCandidate.AddSubWideRun
import RiscvCandidate.MainLovaszBlocks

/-!
Inline size-reduction probe at image indices 2194..2240 (entered by the jump at 177): store
`2a` digit by digit (shift by one bit, carrying the top bit), then decide `d < 2|a|` from the
canonical lengths and, for equal lengths, a top-down limb comparison with early exit.
-/
namespace HermiteSVP.RiscvCandidate.Probe

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDiv
  ExactDivMath AxpyMath Axpy
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-! ### Doubling arithmetic -/

def topAt (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => a i / 2 ^ 31

def dw (a : ℕ → ℕ) (i : ℕ) : ℕ := (2 * a i) % B + topAt a i

theorem topAt_le (a : ℕ → ℕ) (ha : ∀ x, a x < B) (i : ℕ) : topAt a i ≤ 1 := by
  cases i with
  | zero => simp [topAt]
  | succ i => have := ha i; rw [B_eq] at this; simp only [topAt]; omega

theorem dw_lt (a : ℕ → ℕ) (ha : ∀ x, a x < B) (i : ℕ) : dw a i < B := by
  have := topAt_le a ha i
  have h := ha i
  unfold dw; rw [B_eq] at *; omega

theorem dbl_value (a : ℕ → ℕ) (ha : ∀ x, a x < B) :
    ∀ m, arrVal (dw a) m + topAt a m * B ^ m = 2 * arrVal a m := by
  intro m
  induction m with
  | zero => simp [arrVal, topAt]
  | succ m ih =>
    simp only [arrVal, pow_succ]
    have h := ha m
    have e : (2 * a m) % B + B * (a m / 2 ^ 31) = 2 * a m := by rw [B_eq] at *; omega
    have t : topAt a (m + 1) = a m / 2 ^ 31 := rfl
    have dm : dw a m = (2 * a m) % B + topAt a m := rfl
    rw [t, dm]
    calc _ = (arrVal (dw a) m + topAt a m * B ^ m) + ((2 * a m) % B + B * (a m / 2 ^ 31)) * B ^ m := by ring
      _ = _ := by rw [ih, e]; ring

theorem dbl_word (x t : ℕ) (hx : x < B) (ht : t ≤ 1) :
    ((BitVec.ofNat 64 x <<< (1 : BitVec 6).toNat) &&& mask32) ||| BitVec.ofNat 64 t =
      BitVec.ofNat 64 ((2 * x) % B + t) := by
  rw [B_eq] at hx ⊢
  apply BitVec.eq_of_toNat_eq
  have hm : (mask32).toNat = 2 ^ 32 - 1 := by decide
  simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_shiftLeft, hm, BitVec.toNat_ofNat]
  rw [Nat.and_two_pow_sub_one_eq_mod, show (1 : BitVec 6).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (show x < 2^64 by omega), Nat.mod_eq_of_lt (show t < 2^64 by omega), Nat.shiftLeft_eq]
  have k : x * 2 ^ 1 % 2 ^ 64 % 2 ^ 32 = (x % 2 ^ 31) <<< 1 := by rw [Nat.shiftLeft_eq]; omega
  rw [k, ← Nat.shiftLeft_add_eq_or_of_lt (show t < 2^1 by omega), Nat.shiftLeft_eq]
  omega

theorem top_word (x : ℕ) (hx : x < B) :
    BitVec.ofNat 64 x >>> (31 : BitVec 6).toNat = BitVec.ofNat 64 (x / 2 ^ 31) := by
  apply BitVec.eq_of_toNat_eq
  rw [B_eq] at hx
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-! ### Top-down comparison -/

theorem cmp_top (f g : ℕ → ℕ) (hf : ∀ x, f x < B) (L i : ℕ) (hi : i < L)
    (same : ∀ x, i < x → x < L → f x = g x) (lt : f i < g i) : arrVal f L < arrVal g L := by
  have sF := arrVal_split f (i + 1) (L - (i + 1))
  have sG := arrVal_split g (i + 1) (L - (i + 1))
  rw [Nat.add_sub_cancel' (by omega)] at sF sG
  have w : winVal f (i + 1) (L - (i + 1)) = winVal g (i + 1) (L - (i + 1)) :=
    winVal_congr f g _ _ (fun j hj => same _ (by omega) (by omega))
  have a1 : arrVal f (i + 1) < arrVal g (i + 1) := by
    simp only [arrVal]
    have := arrVal_lt f i (fun j _ => hf j)
    have : (f i + 1) * B ^ i ≤ g i * B ^ i := Nat.mul_le_mul_right _ lt
    nlinarith
  rw [sF, sG, w]; omega


/-! ### Doubling loop -/

def dInstructions : List Instr :=
  [.LD .x5 .x6 0, .SLLI .x8 .x5 1, .AND .x8 .x8 .x3, .OR .x8 .x8 .x4, .SD .x7 .x8 0,
   .SRLI .x4 .x5 31, .ADDI .x6 .x6 8, .ADDI .x7 .x7 8]
def dBody (state : State) : State := dInstructions.foldl execInstrBr state
def dWord (state : State) : BitVec 64 :=
  ((state.getMem (state.getReg .x6) <<< (1 : BitVec 6).toNat) &&& state.getReg .x3) ||| state.getReg .x4

theorem dBody_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2214)) :
    (dBody state).pc = BitVec.ofNat 64 (4096 + 4 * 2222) ∧
    (dBody state).getReg .x4 = state.getMem (state.getReg .x6) >>> (31 : BitVec 6).toNat ∧
    (dBody state).getReg .x6 = state.getReg .x6 + 8#64 ∧
    (dBody state).getReg .x7 = state.getReg .x7 + 8#64 ∧
    (∀ address, (dBody state).getMem address =
      if address = state.getReg .x7 then dWord state else state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 →
      (dBody state).getReg reg = state.getReg reg) := by
  simp only [dBody, dInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero, dWord]
  refine ⟨?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | bv_omega)
  intro reg h4 h5 h6 h7 h8; cases reg <;> simp_all [reg_zero]

theorem run_dBody (state : State) (T j : Nat) (hT : T < 288) (hj : j < 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2214))
    (r6 : state.getReg .x6 = tAddr T j) (r7 : state.getReg .x7 = tAddr 256 j) :
    Runs Program.image state (dBody state) 8 8 := by
  have h := run_pathPriced dInstructions [2214,2215,2216,2217,2218,2219,2220,2221] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [dInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      all_goals first
        | rfl
        | (refine load_valid _ _ _ _ T (16 + 8 * j) hT (by omega) (by omega) ?_
           simp [dInstructions, execInstrBr, reg_pc, reg_set, r6, ext0', tAddr]; done)
        | (refine store_valid _ _ _ _ 256 (16 + 8 * j) (by norm_num) (by omega) (by omega) ?_
           simp [dInstructions, execInstrBr, reg_pc, reg_set, r7, ext0', tAddr]; done))
  exact h

theorem run_dLoop (T La : ℕ) (hT : T < 256) (hLa : La ≤ 255) (a : ℕ → ℕ) (ha : ∀ x, a x < B) :
    ∀ (count j : ℕ) (state : State), j + count = La → 0 < count →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 2214) → state.getReg .x3 = mask32 →
      state.getReg .x14 = tAddr T La →
      state.getReg .x6 = tAddr T j → state.getReg .x7 = tAddr 256 j →
      state.getReg .x4 = BitVec.ofNat 64 (topAt a j) →
      (∀ x < j, state.getMem (tAddr 256 x) = BitVec.ofNat 64 (dw a x)) →
      (∀ x < La, state.getMem (tAddr T x) = BitVec.ofNat 64 (a x)) →
      ∃ finish steps, Runs Program.image state finish steps (9 * count) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * (2222 + 1)) ∧
        finish.getReg .x4 = BitVec.ofNat 64 (topAt a La) ∧
        finish.getReg .x6 = tAddr T La ∧ finish.getReg .x7 = tAddr 256 La ∧
        (∀ x < La, finish.getMem (tAddr 256 x) = BitVec.ofNat 64 (dw a x)) ∧
        (∀ address, (∀ x < La, address ≠ tAddr 256 x) → finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 →
          finish.getReg reg = state.getReg reg) := by
  intro count
  induction count with
  | zero => intro j state h0 h; omega
  | succ count ih =>
    intro j state total _ pc r3 rEnd r6 r7 r4 memW memA
    have f1 := dBody_fields state pc
    have run1 := run_dBody state T j (by omega) (by omega) pc r6 r7
    let s1 := dBody state
    have regs1 := f1.2.2.2.2.2
    have digit : dWord state = BitVec.ofNat 64 (dw a j) := by
      unfold dWord dw
      rw [r6, memA j (by omega), r3, r4, dbl_word _ _ (ha j) (topAt_le a ha j)]
    have newTop : s1.getReg .x4 = BitVec.ofNat 64 (topAt a (j + 1)) := by
      rw [f1.2.1, r6, memA j (by omega), top_word _ (ha j)]; rfl
    have mem1 : ∀ x < j + 1, s1.getMem (tAddr 256 x) = BitVec.ofNat 64 (dw a x) := by
      intro x hx
      rw [f1.2.2.2.2.1]
      by_cases hxj : x = j
      · subst hxj; rw [if_pos r7.symm, digit]
      · rw [if_neg (by rw [r7]; exact tAddr_ne 256 x j (by norm_num) (by omega) (by omega) hxj),
          memW x (by omega)]
    have frame1 : ∀ address, address ≠ tAddr 256 j → s1.getMem address = state.getMem address := by
      intro address h; rw [f1.2.2.2.2.1, r7, if_neg h]
    have memA1 : ∀ x < La, s1.getMem (tAddr T x) = BitVec.ofNat 64 (a x) := by
      intro x hx
      rw [frame1 _ (tAddr_cross T 256 x j (by omega) (by norm_num) (by omega) (by omega) (by omega)),
        memA x hx]
    have x6 : s1.getReg .x6 = tAddr T (j + 1) := by rw [f1.2.2.1, r6, tAddr_succ]
    have x7 : s1.getReg .x7 = tAddr 256 (j + 1) := by rw [f1.2.2.2.1, r7, tAddr_succ]
    have keep : ∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 →
        s1.getReg reg = state.getReg reg := regs1
    have xEnd : s1.getReg .x14 = tAddr T La := by
      rw [keep .x14 (by decide) (by decide) (by decide) (by decide) (by decide), rEnd]
    by_cases last : count = 0
    · subst last
      have same : s1.getReg .x6 = s1.getReg .x14 := by
        rw [x6, xEnd, show j + 1 = La by omega]
      have run2 := run_bne_fall s1 2222 .x6 .x14 _ f1.1 (by decide) rfl same
      refine ⟨_, _, run1.thenDo run2, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, newTop, show j + 1 = La by omega]
      · rw [reg_pc, x6, show j + 1 = La by omega]
      · rw [reg_pc, x7, show j + 1 = La by omega]
      · intro x hx
        rw [mem_pc]
        exact mem1 x (by omega)
      · intro address outside
        rw [mem_pc, frame1 address (outside _ (by omega))]
      · intro reg h4 h5 h6 h7 h8
        rw [reg_pc, keep reg h4 h5 h6 h7 h8]
    · have different : s1.getReg .x6 ≠ s1.getReg .x14 := by
        rw [x6, xEnd]; exact tAddr_ne T _ _ (by omega) (by omega) (by omega) (by omega)
      have run2 := run_bne_taken s1 2222 .x6 .x14 _ f1.1 (by decide) rfl different
      let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-32)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 2214) := by
        show (dBody state).pc + signExtend13 (BitVec.ofInt 13 (-32)) = _
        rw [f1.1]; decide
      have k : ∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 →
          s2.getReg reg = state.getReg reg := by
        intro reg a b c d e; rw [reg_pc]; exact keep reg a b c d e
      obtain ⟨finish, steps, run3, p3, c3, f6, f7, mem3, frame3, regs3⟩ :=
        ih (j + 1) s2 (by omega) (by omega) pc2
        (by rw [k .x3 (by decide) (by decide) (by decide) (by decide) (by decide), r3])
        (by rw [reg_pc, xEnd]) (by rw [reg_pc, x6]) (by rw [reg_pc, x7]) (by rw [reg_pc, newTop])
        (by intro x hx; rw [mem_pc, mem1 x hx]) (by intro x hx; rw [mem_pc, memA1 x hx])
      have run := (run1.thenDo run2).thenDo run3
      rw [show 8 + 1 + 9 * count = 9 * (count + 1) by ring] at run
      refine ⟨finish, _, run, p3, c3, f6, f7, mem3, ?_, ?_⟩
      · intro address outside
        rw [frame3 address outside, mem_pc, frame1 address (outside _ (by omega))]
      · intro reg h4 h5 h6 h7 h8
        rw [regs3 reg h4 h5 h6 h7 h8, k reg h4 h5 h6 h7 h8]

/-! ### Top-down comparison loop -/

def cmpInstructions : List Instr :=
  [.ADDI .x6 .x6 (BitVec.ofInt 12 (-8)), .ADDI .x7 .x7 (BitVec.ofInt 12 (-8)), .LD .x5 .x6 16, .LD .x8 .x7 16]
def cmpSeg (state : State) : State := cmpInstructions.foldl execInstrBr state

theorem ext16b : signExtend12 (16 : BitVec 12) = 16#64 := by decide

theorem cmpSeg_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2233)) :
    (cmpSeg state).pc = BitVec.ofNat 64 (4096 + 4 * 2237) ∧
    (cmpSeg state).getReg .x6 = state.getReg .x6 + -8#64 ∧
    (cmpSeg state).getReg .x7 = state.getReg .x7 + -8#64 ∧
    (cmpSeg state).getReg .x5 = state.getMem (state.getReg .x6 + -8#64 + 16#64) ∧
    (cmpSeg state).getReg .x8 = state.getMem (state.getReg .x7 + -8#64 + 16#64) ∧
    (∀ address, (cmpSeg state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 →
      (cmpSeg state).getReg reg = state.getReg reg) := by
  simp only [cmpSeg, cmpInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg,
    reduceCtorEq, ↓reduceIte, pc, extm8, ext16b, reg_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | bv_omega)
  intro reg h5 h6 h7 h8; cases reg <;> simp_all [reg_zero]

theorem ptr_dec (S i : Nat) : wordAddress (workSlot S) (8 * (i + 1)) + -8#64 = wordAddress (workSlot S) (8 * i) := by
  unfold wordAddress
  rw [show 8 * (i + 1) = 8 * i + 8 by ring, ← BitVec.ofNat_add_ofNat, BitVec.add_assoc, BitVec.add_assoc]
  have : BitVec.ofNat 64 8 + -8#64 = 0#64 := by decide
  rw [this, BitVec.add_zero]

theorem ptr_limb (S i : Nat) : wordAddress (workSlot S) (8 * i) + 16#64 = tAddr S i := by
  unfold tAddr
  rw [show (16#64) = BitVec.ofNat 64 16 from rfl, wordAddress_add]; congr 1; ring

theorem run_cmpSeg (state : State) (S D i : Nat) (hS : S < 288) (hD : D < 288) (hi : i < 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2233))
    (r6 : state.getReg .x6 = wordAddress (workSlot S) (8 * (i + 1)))
    (r7 : state.getReg .x7 = wordAddress (workSlot D) (8 * (i + 1))) :
    Runs Program.image state (cmpSeg state) 4 4 := by
  have a6 : state.getReg .x6 + -8#64 = wordAddress (workSlot S) (8 * i) := by rw [r6, ptr_dec]
  have a7 : state.getReg .x7 + -8#64 = wordAddress (workSlot D) (8 * i) := by rw [r7, ptr_dec]
  have h := run_pathPriced cmpInstructions [2233,2234,2235,2236] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [cmpInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · rfl
      · rfl
      · refine load_valid _ _ _ _ S (16 + 8 * i) hS (by omega) (by omega) ?_
        simp only [cmpInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, extm8, ext16b]
        rw [a6, ← tAddr, ← ptr_limb]
      · refine load_valid _ _ _ _ D (16 + 8 * i) hD (by omega) (by omega) ?_
        simp only [cmpInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, extm8, ext16b]
        rw [a7, ← tAddr, ← ptr_limb])
  exact h

/-! ### Exits -/

def Exit (state finish : State) (target : Nat) : Prop :=
  finish.pc = BitVec.ofNat 64 (4096 + 4 * target) ∧
  (∀ address, finish.getMem address = state.getMem address) ∧
  (∀ reg, finish.getReg reg = state.getReg reg)

theorem exit_skip (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2239)) :
    ∃ finish, Runs Program.image state finish 1 1 ∧ Exit state finish 288 := by
  refine ⟨_, run_jal0 state 2239 (BitVec.ofInt 21 (-7804)) pc (by decide) rfl, ?_,
    fun a => jal0_mem state _ a, fun reg => jal0_regs state _ reg⟩
  simp [execInstrBr, pc_set, pc, signExtend21]

theorem exit_reduce (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2240)) :
    ∃ finish, Runs Program.image state finish 1 1 ∧ Exit state finish 196 := by
  refine ⟨_, run_jal0 state 2240 (BitVec.ofInt 21 (-8176)) pc (by decide) rfl, ?_,
    fun a => jal0_mem state _ a, fun reg => jal0_regs state _ reg⟩
  simp [execInstrBr, pc_set, pc, signExtend21]

/-- An unsigned branch: one cycle, then either target. -/
theorem run_bltu (state : State) (index : Nat) (rs1 rs2 : Reg) (off : BitVec 13) (x y : Nat)
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * index)) (bounded : index < 2 ^ 40)
    (decoded : (Program.image.code[index]?).bind decodeInstruction = some (.base (.BLTU rs1 rs2 off)))
    (r1 : state.getReg rs1 = BitVec.ofNat 64 x) (r2 : state.getReg rs2 = BitVec.ofNat 64 y) :
    Runs Program.image state (execInstrBr state (.BLTU rs1 rs2 off)) 1 1 ∧
      (execInstrBr state (.BLTU rs1 rs2 off)).pc =
        (if x < y then state.pc + signExtend13 off else state.pc + 4) ∧
      (∀ a, (execInstrBr state (.BLTU rs1 rs2 off)).getMem a = state.getMem a) ∧
      (∀ reg, (execInstrBr state (.BLTU rs1 rs2 off)).getReg reg = state.getReg reg) := by
  refine ⟨Runs.ordinary (fetch_of_code Program.image state index _ bounded pc decoded) (by rfl), ?_, ?_, ?_⟩
  · simp only [execInstrBr, r1, r2, AddSubWide.ult_ofNat x y hx hy]
    by_cases h : x < y <;> simp [h, pc_set]
  · intro a; simp only [execInstrBr]; split <;> rfl
  · intro reg; simp only [execInstrBr]; split <;> rfl

/-! ### Comparison loop -/

theorem run_cmpLoop (D L : ℕ) (hD : D < 288) (hD256 : D ≠ 256) (hL : L ≤ 255) (w dd : ℕ → ℕ)
    (hw : ∀ x, w x < B) (hd : ∀ x, dd x < B) :
    ∀ (i : ℕ) (state : State), i ≤ L →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 2232) → state.getReg .x12 = workSlot 256 →
      state.getReg .x6 = wordAddress (workSlot 256) (8 * i) →
      state.getReg .x7 = wordAddress (workSlot D) (8 * i) →
      (∀ x, i ≤ x → x < L → w x = dd x) →
      (∀ x < L, state.getMem (tAddr 256 x) = BitVec.ofNat 64 (w x)) →
      (∀ x < L, state.getMem (tAddr D x) = BitVec.ofNat 64 (dd x)) →
      ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ 6 * i + 3 ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * (if arrVal dd L < arrVal w L then 196 else 288)) ∧
        (∀ address, finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → finish.getReg reg = state.getReg reg) := by
  intro i
  induction i with
  | zero =>
    intro state _ pc r12 r6 r7 same memW memD
    have eq : state.getReg .x6 = state.getReg .x12 := by rw [r6, r12]; simp [wordAddress]
    have run1 := run_beq_taken state 2232 .x6 .x12 _ pc (by decide) rfl eq
    obtain ⟨fin, run2, p2, m2, g2⟩ := exit_skip (state.setPC (state.pc + signExtend13 28))
      (by rw [pc_set, pc]; decide)
    have vals : arrVal dd L = arrVal w L := arrVal_congr _ _ _ (fun x hx => (same x (by omega) hx).symm)
    refine ⟨fin, _, _, run1.thenDo run2, by omega, ?_, ?_, ?_⟩
    · rw [p2, if_neg (by omega)]
    · intro a; rw [m2, mem_pc]
    · intro reg _ _ _ _; rw [g2, reg_pc]
  | succ i ih =>
    intro state hi pc r12 r6 r7 same memW memD
    have ne : state.getReg .x6 ≠ state.getReg .x12 := by
      rw [r6, r12, ← wordAddress_zero (workSlot 256)]
      exact wordAddress_ne 256 _ _ (by norm_num) (by omega) (by omega) (by omega)
    have run1 := run_beq_fall state 2232 .x6 .x12 _ pc (by decide) rfl ne
    set s1 := state.setPC (BitVec.ofNat 64 (4096 + 4 * (2232 + 1)))
    have run2 := run_cmpSeg s1 256 D i (by norm_num) hD (by omega) rfl (by rw [reg_pc, r6]) (by rw [reg_pc, r7])
    have f2 := cmpSeg_fields s1 rfl
    set s2 := cmpSeg s1
    obtain ⟨p2, x6, x7, x5, x8, m2, g2⟩ := f2
    have x6' : s2.getReg .x6 = wordAddress (workSlot 256) (8 * i) := by rw [x6, reg_pc, r6, ptr_dec]
    have x7' : s2.getReg .x7 = wordAddress (workSlot D) (8 * i) := by rw [x7, reg_pc, r7, ptr_dec]
    have x5' : s2.getReg .x5 = BitVec.ofNat 64 (w i) := by
      rw [x5, reg_pc, r6, ptr_dec, ptr_limb, mem_pc, memW i (by omega)]
    have x8' : s2.getReg .x8 = BitVec.ofNat 64 (dd i) := by
      rw [x8, reg_pc, r7, ptr_dec, ptr_limb, mem_pc, memD i (by omega)]
    have mem2 : ∀ a, s2.getMem a = state.getMem a := by intro a; rw [m2, mem_pc]
    have keep2 : ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → s2.getReg reg = state.getReg reg := by
      intro reg a b c d; rw [g2 reg a b c d, reg_pc]
    have hwi := hw i; have hdi := hd i
    rw [B_eq] at hwi hdi
    by_cases eqd : w i = dd i
    · have same3 : s2.getReg .x5 = s2.getReg .x8 := by rw [x5', x8', eqd]
      have run3 := run_beq_taken s2 2237 .x5 .x8 _ p2 (by decide) rfl same3
      obtain ⟨fin, steps, cyc, run4, cost4, p4, m4, g4⟩ :=
        ih (s2.setPC (s2.pc + signExtend13 (BitVec.ofInt 13 (-20)))) (by omega)
          (by rw [pc_set, p2]; decide)
          (by rw [reg_pc, keep2 .x12 (by decide) (by decide) (by decide) (by decide), r12])
          (by rw [reg_pc, x6']) (by rw [reg_pc, x7'])
          (fun x h1 h2 => by
            rcases Nat.eq_or_lt_of_le h1 with h | h
            · subst h; exact eqd
            · exact same x (by omega) h2)
          (fun x hx => by rw [mem_pc, mem2, memW x hx]) (fun x hx => by rw [mem_pc, mem2, memD x hx])
      refine ⟨fin, _, _, ((run1.thenDo run2).thenDo run3).thenDo run4, by omega, p4, ?_, ?_⟩
      · intro a; rw [m4, mem_pc, mem2]
      · intro reg a b c d; rw [g4 reg a b c d, reg_pc, keep2 reg a b c d]
    · have diff3 : s2.getReg .x5 ≠ s2.getReg .x8 := by
        rw [x5', x8']; intro h
        apply eqd
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      have run3 := run_beq_fall s2 2237 .x5 .x8 _ p2 (by decide) rfl diff3
      set s3 := s2.setPC (BitVec.ofNat 64 (4096 + 4 * (2237 + 1)))
      obtain ⟨run4, p4, m4, g4⟩ := run_bltu s3 2238 .x8 .x5 8 (dd i) (w i) (by omega) (by omega) rfl
        (by decide) rfl (by rw [reg_pc, x8']) (by rw [reg_pc, x5'])
      set s4 := execInstrBr s3 (.BLTU .x8 .x5 8)
      have frame4 : ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → s4.getReg reg = state.getReg reg := by
        intro reg a b c d; rw [g4, reg_pc, keep2 reg a b c d]
      have mem4 : ∀ a, s4.getMem a = state.getMem a := by intro a; rw [m4, mem_pc, mem2]
      have upper : ∀ x, i < x → x < L → w x = dd x := fun x h1 h2 => same x (by omega) h2
      by_cases lt : dd i < w i
      · obtain ⟨fin, run5, p5, m5, g5⟩ := exit_reduce s4 (by rw [p4, if_pos lt, pc_set]; decide)
        have v : arrVal dd L < arrVal w L := cmp_top dd w hd L i (by omega) (fun x a b => (upper x a b).symm) lt
        refine ⟨fin, _, _, (((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5, by omega, ?_, ?_, ?_⟩
        · rw [p5, if_pos v]
        · intro a; rw [m5, mem4]
        · intro reg a b c d; rw [g5, frame4 reg a b c d]
      · obtain ⟨fin, run5, p5, m5, g5⟩ := exit_skip s4 (by rw [p4, if_neg lt, pc_set]; decide)
        have v : arrVal w L < arrVal dd L := cmp_top w dd hw L i (by omega) upper (by omega)
        refine ⟨fin, _, _, (((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5, by omega, ?_, ?_, ?_⟩
        · rw [p5, if_neg (by omega)]
        · intro a; rw [m5, mem4]
        · intro reg a b c d; rw [g5, frame4 reg a b c d]

/-! ### Setup -/

def setupInstructions : List Instr :=
  [.SLLI .x10 .x19 3, .ADD .x10 .x10 .x20, .SLLI .x10 .x10 12, .LUI .x15 320, .ADD .x10 .x10 .x15,
   .SLLI .x11 .x24 12, .LUI .x15 448, .ADD .x11 .x11 .x15, .LUI .x12 512,
   .LD .x5 .x10 0, .SD .x12 .x5 0, .LD .x13 .x10 8, .ADDI .x6 .x10 16, .ADDI .x7 .x12 16,
   .SLLI .x14 .x13 3, .ADD .x14 .x14 .x6, .ADDI .x4 .x0 0, .ADDI .x3 .x0 (BitVec.ofInt 12 (-1)),
   .SRLI .x3 .x3 32]
def setup (state : State) : State := setupInstructions.foldl execInstrBr state

theorem lui320 : BitVec.signExtend 64 (BitVec.zeroExtend 32 (320 : BitVec 20) <<< 12) = 1310720#64 := by decide
theorem lui448 : BitVec.signExtend 64 (BitVec.zeroExtend 32 (448 : BitVec 20) <<< 12) = 1835008#64 := by decide

set_option maxRecDepth 100000 in
theorem setup_fields (state : State) (k j La : Nat) (hLa : La ≤ 256) (hT : 64 + 8 * k + j < 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2194))
    (r19 : state.getReg .x19 = BitVec.ofNat 64 k) (r20 : state.getReg .x20 = BitVec.ofNat 64 j)
    (r24 : state.getReg .x24 = BitVec.ofNat 64 (j + 1))
    (la : state.getMem (workSlot (64 + 8 * k + j) + 8#64) = BitVec.ofNat 64 La) :
    (setup state).pc = BitVec.ofNat 64 (4096 + 4 * 2213) ∧
    (setup state).getReg .x11 = workSlot (192 + (j + 1)) ∧
    (setup state).getReg .x12 = workSlot 256 ∧
    (setup state).getReg .x13 = BitVec.ofNat 64 La ∧
    (setup state).getReg .x6 = tAddr (64 + 8 * k + j) 0 ∧
    (setup state).getReg .x7 = tAddr 256 0 ∧
    (setup state).getReg .x14 = tAddr (64 + 8 * k + j) La ∧
    (setup state).getReg .x4 = 0#64 ∧
    (setup state).getReg .x3 = mask32 ∧
    (∀ address, (setup state).getMem address =
      if address = workSlot 256 then state.getMem (workSlot (64 + 8 * k + j)) else state.getMem address) ∧
    (∀ reg, MainRegister reg → (setup state).getReg reg = state.getReg reg) := by
  have cslot : (((BitVec.ofNat 64 k <<< (3 : BitVec 6).toNat) + BitVec.ofNat 64 j) <<< (12 : BitVec 6).toNat) +
      1310720#64 = workSlot (64 + 8 * k + j) := MainLovasz.coefficient_calc k j
  have dslot : (BitVec.ofNat 64 (j + 1) <<< (12 : BitVec 6).toNat) + 1835008#64 = workSlot (192 + (j + 1)) :=
    MainLovasz.determinant_calc (j + 1)
  have ne8 : workSlot (64 + 8 * k + j) + 8#64 ≠ workSlot 256 := by
    have := slots_ne (64 + 8 * k + j) 256 8 0 (by omega) (by norm_num) (by omega) (by omega) (by omega)
    simpa [wordAddress] using this
  simp only [setup, setupInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set, reduceCtorEq, ↓reduceIte,
    pc, r19, r20, r24, ext16, ext8, ext0, reg_zero, lui320, lui448, Lcmp.lui512, cslot, dslot, BitVec.add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try exact True.intro
  any_goals (intro reg main)
  any_goals (rcases main with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> simp)
  · bv_omega
  · rw [if_neg ne8, la]
  · unfold tAddr wordAddress; rfl
  · unfold tAddr wordAddress; rfl
  · rw [if_neg ne8, la, shl3]; unfold tAddr wordAddress; bv_omega
  · decide
  · intro _; trivial

set_option maxRecDepth 100000 in
theorem run_setup (state : State) (k j : Nat) (hT : 64 + 8 * k + j < 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2194))
    (r19 : state.getReg .x19 = BitVec.ofNat 64 k) (r20 : state.getReg .x20 = BitVec.ofNat 64 j) :
    Runs Program.image state (setup state) 19 19 := by
  have cslot : (((BitVec.ofNat 64 k <<< (3 : BitVec 6).toNat) + BitVec.ofNat 64 j) <<< (12 : BitVec 6).toNat) +
      1310720#64 = workSlot (64 + 8 * k + j) := MainLovasz.coefficient_calc k j
  have h := run_pathPriced setupInstructions [2194,2195,2196,2197,2198,2199,2200,2201,2202,2203,2204,2205,
    2206,2207,2208,2209,2210,2211,2212] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [setupInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro i; fin_cases i
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · refine load_valid _ _ _ _ (64 + 8 * k + j) 0 (by omega) (by omega) (by omega) ?_
        simp [setupInstructions, execInstrBr, reg_pc, reg_set, r19, r20, lui320, cslot, ext0', wordAddress]
        exact MainLovasz.coefficient_calc_flat k j
      · refine store_valid _ _ _ _ 256 0 (by norm_num) (by omega) (by omega) ?_
        simp only [setupInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, ext0, ext0', Lcmp.lui512, wordAddress, BitVec.add_zero]
      · refine load_valid _ _ _ _ (64 + 8 * k + j) 8 (by omega) (by omega) (by omega) ?_
        simp only [setupInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reg_setMem, pc_setMem, reduceCtorEq, ↓reduceIte, r19, r20, lui320, cslot, ext8, ext8', wordAddress]
      all_goals rfl)
  exact h

def tailInstructions : List Instr :=
  [.SD .x7 .x4 0, .ADD .x13 .x13 .x4, .SD .x12 .x13 8, .LD .x9 .x11 8]
def tailSeg (state : State) : State := tailInstructions.foldl execInstrBr state

theorem tailSeg_fields (state : State) (La Dn : Nat) (hLa : La ≤ 255) (hDn : Dn < 288) (hD : Dn ≠ 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2223))
    (r7 : state.getReg .x7 = tAddr 256 La) (r12 : state.getReg .x12 = workSlot 256)
    (r11 : state.getReg .x11 = workSlot Dn) :
    (tailSeg state).pc = BitVec.ofNat 64 (4096 + 4 * 2227) ∧
    (tailSeg state).getReg .x13 = state.getReg .x13 + state.getReg .x4 ∧
    (tailSeg state).getReg .x9 = state.getMem (workSlot Dn + 8#64) ∧
    (∀ address, (tailSeg state).getMem address =
      if address = workSlot 256 + 8#64 then state.getReg .x13 + state.getReg .x4 else
      if address = tAddr 256 La then state.getReg .x4 else state.getMem address) ∧
    (∀ reg, reg ≠ .x9 → reg ≠ .x13 → (tailSeg state).getReg reg = state.getReg reg) := by
  have n1 : workSlot Dn + 8#64 ≠ workSlot 256 + 8#64 := by
    have := slots_ne Dn 256 8 8 hDn (by norm_num) (by omega) (by omega) hD
    simpa [wordAddress] using this
  have n2 : workSlot Dn + 8#64 ≠ tAddr 256 La := by
    have := slots_ne Dn 256 8 (16 + 8 * La) hDn (by norm_num) (by omega) (by omega) hD
    simpa [wordAddress, tAddr] using this
  simp only [tailSeg, tailInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, ext0', ext8', BitVec.add_zero, reg_zero, r7, r11, r12, if_neg n1, if_neg n2]
  refine ⟨?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | exact True.intro | rfl | bv_omega)
  intro reg h9 h13; cases reg <;> simp_all [reg_zero]

theorem run_tailSeg (state : State) (La Dn : Nat) (hLa : La ≤ 255) (hDn : Dn < 288)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2223))
    (r7 : state.getReg .x7 = tAddr 256 La) (r12 : state.getReg .x12 = workSlot 256)
    (r11 : state.getReg .x11 = workSlot Dn) :
    Runs Program.image state (tailSeg state) 4 4 := by
  have h := run_pathPriced tailInstructions [2223,2224,2225,2226] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [tailInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro i; fin_cases i
      · refine store_valid _ _ _ _ 256 (16 + 8 * La) (by norm_num) (by omega) (by omega) ?_
        simp [tailInstructions, r7, ext0', tAddr]
      · rfl
      · refine store_valid _ _ _ _ 256 8 (by norm_num) (by omega) (by omega) ?_
        simp [tailInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, pc_setMem, r12, ext8', wordAddress]
      · refine load_valid _ _ _ _ Dn 8 hDn (by omega) (by omega) ?_
        simp [tailInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, pc_setMem, r11, ext8', wordAddress])
  exact h

def preInstructions : List Instr := [.SLLI .x14 .x13 3, .ADD .x6 .x12 .x14, .ADD .x7 .x11 .x14]
def preSeg (state : State) : State := preInstructions.foldl execInstrBr state

theorem preSeg_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2229)) (L : Nat)
    (r13 : state.getReg .x13 = BitVec.ofNat 64 L) :
    (preSeg state).pc = BitVec.ofNat 64 (4096 + 4 * 2232) ∧
    (preSeg state).getReg .x6 = wordAddress (state.getReg .x12) (8 * L) ∧
    (preSeg state).getReg .x7 = wordAddress (state.getReg .x11) (8 * L) ∧
    (∀ address, (preSeg state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x14 → (preSeg state).getReg reg = state.getReg reg) := by
  simp only [preSeg, preInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg,
    reduceCtorEq, ↓reduceIte, pc, reg_zero, r13, shl3]
  refine ⟨?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | (unfold wordAddress; bv_omega) | bv_omega)
  intro reg h6 h7 h14; cases reg <;> simp_all [reg_zero]

theorem run_preSeg (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2229)) :
    Runs Program.image state (preSeg state) 3 3 := by
  apply run_path preInstructions [2229,2230,2231] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [preInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-! ### Doubling phase -/

theorem phaseDbl (T La : ℕ) (hT : T < 256) (hLa : La ≤ 255) (a : ℕ → ℕ) (ha : ∀ x, a x < B)
    (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2213)) (r3 : state.getReg .x3 = mask32)
    (r14 : state.getReg .x14 = tAddr T La) (r6 : state.getReg .x6 = tAddr T 0)
    (r7 : state.getReg .x7 = tAddr 256 0) (r4 : state.getReg .x4 = 0#64)
    (memA : ∀ x < La, state.getMem (tAddr T x) = BitVec.ofNat 64 (a x)) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ 1 + 9 * La ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 2223) ∧
      finish.getReg .x4 = BitVec.ofNat 64 (topAt a La) ∧ finish.getReg .x7 = tAddr 256 La ∧
      (∀ x < La, finish.getMem (tAddr 256 x) = BitVec.ofNat 64 (dw a x)) ∧
      (∀ address, (∀ x < La, address ≠ tAddr 256 x) → finish.getMem address = state.getMem address) ∧
      (∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 →
        finish.getReg reg = state.getReg reg) := by
  by_cases z : La = 0
  · subst z
    have same : state.getReg .x6 = state.getReg .x14 := by rw [r6, r14]
    have run := run_beq_taken state 2213 .x6 .x14 _ pc (by decide) rfl same
    refine ⟨_, _, _, run, by omega, by rw [pc_set, pc]; decide, by rw [reg_pc, r4]; rfl,
      by rw [reg_pc, r7], fun x hx => by omega, fun a _ => mem_pc _ _ a, fun reg _ _ _ _ _ => reg_pc _ _ reg⟩
  · have diff : state.getReg .x6 ≠ state.getReg .x14 := by
      rw [r6, r14]; exact tAddr_ne T _ _ (by omega) (by omega) (by omega) (by omega)
    have run1 := run_beq_fall state 2213 .x6 .x14 _ pc (by decide) rfl diff
    obtain ⟨fin, steps, run2, p2, x4, x6, x7, mem2, frame2, regs2⟩ :=
      run_dLoop T La hT hLa a ha La 0 (state.setPC (BitVec.ofNat 64 (4096 + 4 * (2213 + 1)))) (by omega)
        (by omega) rfl (by rw [reg_pc, r3]) (by rw [reg_pc, r14]) (by rw [reg_pc, r6]) (by rw [reg_pc, r7])
        (by rw [reg_pc, r4]; rfl) (fun x hx => by omega) (fun x hx => by rw [mem_pc, memA x hx])
    refine ⟨fin, _, _, run1.thenDo run2, by omega, p2, x4, x7, mem2, ?_, ?_⟩
    · intro address o; rw [frame2 address o, mem_pc]
    · intro reg a b c d e; rw [regs2 reg a b c d e, reg_pc]

/-! ### Whole block -/

theorem run_pb (state : State) (k j : Nat) (sA sD : Bool) (dA dD : List Nat)
    (hT : 64 + 8 * k + j < 256) (hj : j < 8) (hLa : dA.length ≤ 254)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 177))
    (r19 : state.getReg .x19 = BitVec.ofNat 64 k) (r20 : state.getReg .x20 = BitVec.ofNat 64 j)
    (r24 : state.getReg .x24 = BitVec.ofNat 64 (j + 1))
    (aSt : Stores state (workSlot (64 + 8 * k + j)) sA dA)
    (dSt : Stores state (workSlot (192 + (j + 1))) sD dD) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ 39 + 15 * dA.length ∧
      (∃ wl, Stores finish (workSlot 256) sA wl ∧ limbValue wl = 2 * limbValue dA) ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 *
        (if limbValue dD < 2 * limbValue dA then 196 else 288)) ∧
      (∀ address, (∀ offset < 4096, address ≠ wordAddress (workSlot 256) offset) →
        finish.getMem address = state.getMem address) ∧
      (∀ reg, MainRegister reg → finish.getReg reg = state.getReg reg) := by
  set T := 64 + 8 * k + j with hTdef
  set Dn := 192 + (j + 1) with hDn
  set La := dA.length with hLadef
  set Ld := dD.length with hLddef
  set a : ℕ → ℕ := AddSubWide.dig dA with ha
  set dd : ℕ → ℕ := AddSubWide.dig dD with hdd
  have aLt : ∀ x, a x < B := AddSubWide.dig_lt dA aSt.2.2.2.1
  have dLt : ∀ x, dd x < B := AddSubWide.dig_lt dD dSt.2.2.2.1
  have hLd : Ld ≤ 256 := dSt.2.2.1
  -- jump
  have runJ := run_jal0 state 177 (8068 : BitVec 21) pc (by decide) rfl
  set sJ := execInstrBr state (.JAL .x0 (8068 : BitVec 21))
  have pJ : sJ.pc = BitVec.ofNat 64 (4096 + 4 * 2194) := by simp [sJ, execInstrBr, pc_set, pc, signExtend21]
  have gJ : ∀ reg, sJ.getReg reg = state.getReg reg := jal0_regs state _
  have mJ : ∀ x, sJ.getMem x = state.getMem x := jal0_mem state _
  -- setup
  have f0 := setup_fields sJ k j La (by omega) hT pJ (by rw [gJ, r19]) (by rw [gJ, r20]) (by rw [gJ, r24])
    (by rw [mJ]; exact aSt.2.1)
  have run0 := run_setup sJ k j hT pJ (by rw [gJ, r19]) (by rw [gJ, r20])
  set s0 := setup sJ
  obtain ⟨p0, x11, x12, x13, x6, x7, x14, x4, x3, m0, g0⟩ := f0
  have tNe : ∀ x, x ≤ 300 → tAddr T x ≠ workSlot 256 := by
    intro x hx
    have := slots_ne T 256 (16 + 8 * x) 0 (by omega) (by norm_num) (by omega) (by omega) (by omega)
    simpa [wordAddress, tAddr] using this
  have memA0 : ∀ x < La, s0.getMem (tAddr T x) = BitVec.ofNat 64 (a x) := by
    intro x hx
    rw [m0, if_neg (tNe x (by omega)), mJ]
    exact stores_digits aSt x hx
  -- doubling
  obtain ⟨s2, t2, c2, run2, cost2, p2, x4D, x7D, memD, frameD, regsD⟩ :=
    phaseDbl T La (by omega) (by omega) a aLt s0 p0 x3 x14 x6 x7 x4 memA0
  have k2 : ∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 →
      s2.getReg reg = s0.getReg reg := regsD
  have x12' : s2.getReg .x12 = workSlot 256 := by
    rw [k2 .x12 (by decide) (by decide) (by decide) (by decide) (by decide), x12]
  have x11' : s2.getReg .x11 = workSlot Dn := by
    rw [k2 .x11 (by decide) (by decide) (by decide) (by decide) (by decide), x11]
  have x13' : s2.getReg .x13 = BitVec.ofNat 64 La := by
    rw [k2 .x13 (by decide) (by decide) (by decide) (by decide) (by decide), x13]
  -- tail
  have run3 := run_tailSeg s2 La Dn (by omega) (by omega) p2 x7D x12' x11'
  obtain ⟨p3, x13T, x9T, m3, g3⟩ := tailSeg_fields s2 La Dn (by omega) (by omega) (by omega) p2 x7D x12' x11'
  set s3 := tailSeg s2
  set t := topAt a La with ht
  have tle : t ≤ 1 := topAt_le a aLt La
  set LW := La + t with hLW
  have x13W : s3.getReg .x13 = BitVec.ofNat 64 LW := by
    rw [x13T, x13', x4D, BitVec.ofNat_add_ofNat]
  have dNe : ∀ off, off < 4096 → wordAddress (workSlot Dn) off ≠ wordAddress (workSlot 256) 0 ∧
      ∀ x, x ≤ 300 → wordAddress (workSlot Dn) off ≠ tAddr 256 x := by
    intro off ho
    exact ⟨slots_ne Dn 256 off 0 (by omega) (by norm_num) ho (by omega) (by omega),
      fun x hx => slots_ne Dn 256 off (16 + 8 * x) (by omega) (by norm_num) ho (by omega) (by omega)⟩
  have x9D : s3.getReg .x9 = BitVec.ofNat 64 Ld := by
    rw [x9T]
    have e : workSlot Dn + 8#64 = wordAddress (workSlot Dn) 8 := rfl
    rw [frameD _ (fun x hx => by rw [e]; exact (dNe 8 (by omega)).2 x (by omega)), m0,
      if_neg (by rw [e, ← wordAddress_zero (workSlot 256)]; exact (dNe 8 (by omega)).1), mJ]
    exact dSt.2.1
  -- the doubled value
  have aVal : arrVal a La = limbValue dA := AddSubWide.arrVal_dig dA aSt.2.2.2.1 La le_rfl
  have dVal : arrVal dd Ld = limbValue dD := AddSubWide.arrVal_dig dD dSt.2.2.2.1 Ld le_rfl
  have dv := dbl_value a aLt La
  rw [aVal] at dv
  have aTop : a La = 0 := AddSubWide.dig_zero dA La le_rfl
  rw [← ht] at dv
  have dwTop : dw a La = t := by unfold dw; rw [aTop, ← ht]; simp
  have valW : arrVal (dw a) LW = 2 * limbValue dA := by
    rcases (show t = 0 ∨ t = 1 by omega) with h | h
    · rw [hLW, h, Nat.add_zero]; rw [h] at dv; simpa using dv
    · rw [hLW, h, arrVal, dwTop]; exact dv
  have lowW : 1 ≤ LW → B ^ (LW - 1) ≤ 2 * limbValue dA := by
    intro h1
    rcases (show t = 0 ∨ t = 1 by omega) with h | h
    · have lo := AddSubWide.stores_lower aSt (by omega)
      rw [show LW - 1 = La - 1 by omega]
      rw [← hLadef] at lo; omega
    · rw [show LW - 1 = La by omega, ← dv, h, one_mul]; omega
  obtain ⟨valid, value, last, len⟩ := AddSubWide.canon_digits (dw a) (dw_lt a aLt) LW
    (AddSubWide.top_of_lower (dw a) (dw_lt a aLt) LW _ valW lowW)
  -- memory of the doubled slot after the tail
  have wNe : ∀ p q, p ≤ 4096 → q ≤ 4096 → p ≠ q →
      wordAddress (workSlot 256) p ≠ wordAddress (workSlot 256) q :=
    fun p q hp hq h => wordAddress_ne 256 p q (by norm_num) hp hq h
  have ws8 : workSlot 256 + 8#64 = wordAddress (workSlot 256) 8 := rfl
  have ws0 : workSlot 256 = wordAddress (workSlot 256) 0 := (wordAddress_zero _).symm
  have limbW : ∀ x, tAddr 256 x = wordAddress (workSlot 256) (16 + 8 * x) := fun _ => rfl
  have memW3 : ∀ x < LW, s3.getMem (tAddr 256 x) = BitVec.ofNat 64 (dw a x) := by
    intro x hx
    have n8 : tAddr 256 x ≠ workSlot 256 + 8#64 := by
      rw [ws8, limbW x]; exact wNe _ _ (by omega) (by omega) (by omega)
    rw [m3, if_neg n8]
    by_cases hxL : x = La
    · rw [if_pos (by rw [hxL]), x4D, hxL, dwTop]
    · rw [if_neg (tAddr_ne' 256 x La (by norm_num) (by omega) (by omega) hxL), memD x (by omega)]
  have stW : Stores s3 (workSlot 256) sA (MulWide.digitList (dw a) 0 LW) := by
    refine ⟨?_, ?_, ?_, valid, ?_, last, ?_⟩
    · have n1 : workSlot 256 ≠ workSlot 256 + 8#64 := by
        rw [ws8]; conv => lhs; rw [ws0]
        exact wNe _ _ (by omega) (by omega) (by omega)
      have n2 : workSlot 256 ≠ tAddr 256 La := by
        rw [limbW]; conv => lhs; rw [ws0]
        exact wNe _ _ (by omega) (by omega) (by omega)
      have n3 : ∀ x < La, workSlot 256 ≠ tAddr 256 x := by
        intro x hx; rw [limbW]; conv => lhs; rw [ws0]
        exact wNe _ _ (by omega) (by omega) (by omega)
      rw [m3, if_neg n1, if_neg n2, frameD _ n3, m0, if_pos rfl, mJ]
      exact aSt.1
    · rw [m3, if_pos (show workSlot 256 + 8 = workSlot 256 + 8#64 from rfl), x13', x4D, BitVec.ofNat_add_ofNat, len]
    · rw [len]; unfold Program.limbCapacity; omega
    · intro e
      have : LW = 0 := by rw [← len, e]; rfl
      exact aSt.2.2.2.2.1 (List.eq_nil_of_length_eq_zero (by omega))
    · rintro ⟨i, hi⟩
      rw [len] at hi
      rw [MulWide.digitList_getElem, Nat.zero_add]
      exact memW3 i hi
  -- frame facts for s3
  have frame3 : ∀ address, (∀ offset < 4096, address ≠ wordAddress (workSlot 256) offset) →
      s3.getMem address = state.getMem address := by
    intro address o
    rw [m3, if_neg (by rw [ws8]; exact o 8 (by omega)), if_neg (by rw [limbW]; exact o _ (by omega)),
      frameD _ (fun x hx => by rw [limbW]; exact o _ (by omega)), m0,
      if_neg (by rw [ws0]; exact o 0 (by omega)), mJ]
  have regs3 : ∀ reg, MainRegister reg → s3.getReg reg = state.getReg reg := by
    intro reg main
    have n9 : reg ≠ .x9 := by rintro rfl; simp [MainRegister] at main
    have n13 : reg ≠ .x13 := by rintro rfl; simp [MainRegister] at main
    have n4 : reg ≠ .x4 := by rintro rfl; simp [MainRegister] at main
    have n5 : reg ≠ .x5 := by rintro rfl; simp [MainRegister] at main
    have n6 : reg ≠ .x6 := by rintro rfl; simp [MainRegister] at main
    have n7 : reg ≠ .x7 := by rintro rfl; simp [MainRegister] at main
    have n8 : reg ≠ .x8 := by rintro rfl; simp [MainRegister] at main
    rw [g3 reg n9 n13, regsD reg n4 n5 n6 n7 n8, g0 reg main, gJ]
  have sn : ∀ p q, p < 4096 → q < 4096 → wordAddress (workSlot Dn) p ≠ wordAddress (workSlot 256) q :=
    fun p q hp hq => slots_ne Dn 256 p q (by omega) (by norm_num) hp hq (by omega)
  have memD3 : ∀ x < Ld, s3.getMem (tAddr Dn x) = BitVec.ofNat 64 (dd x) := by
    intro x hx
    rw [show tAddr Dn x = wordAddress (workSlot Dn) (16 + 8 * x) from rfl,
      frame3 _ (fun off ho => sn (16 + 8 * x) off (by omega) ho)]
    exact stores_digits dSt x hx
  have runA := (runJ.thenDo run0).thenDo (run2.thenDo run3)
  have stF : ∀ fin : State, (∀ x, fin.getMem x = s3.getMem x) →
      ∃ wl, Stores fin (workSlot 256) sA wl ∧ limbValue wl = 2 * limbValue dA :=
    fun fin h => ⟨_, MulWide.stores_congr h _ _ _ stW, by rw [value, valW]⟩
  have Bpos : 0 < B := by rw [B_eq]; omega
  have dUp : limbValue dD < B ^ Ld := limbValue_lt_pow dD dSt.2.2.2.1
  have wUp : 2 * limbValue dA < B ^ LW := by
    rw [← valW]; exact ExactDivMath.arrVal_lt _ _ (fun x _ => dw_lt a aLt x)
  -- first length test
  obtain ⟨rB1, pB1, mB1, gB1⟩ := run_bltu s3 2227 .x9 .x13 52 Ld LW (by omega) (by omega) p3 (by decide) rfl
    x9D x13W
  set s4 := execInstrBr s3 (.BLTU .x9 .x13 52)
  by_cases c1 : Ld < LW
  · have p4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 2240) := by rw [pB1, if_pos c1, p3]; decide
    obtain ⟨fin, runE, pE, mE, gE⟩ := exit_reduce s4 p4
    have lt : limbValue dD < 2 * limbValue dA :=
      lt_of_lt_of_le dUp (le_trans (Nat.pow_le_pow_right Bpos (show Ld ≤ LW - 1 by omega)) (lowW (by omega)))
    refine ⟨fin, _, _, runA.thenDo (rB1.thenDo runE), by omega, stF fin (fun x => by rw [mE, mB1]), ?_, ?_, ?_⟩
    · rw [if_pos lt]; exact pE
    · intro address o; rw [mE, mB1, frame3 address o]
    · intro reg main; rw [gE, gB1, regs3 reg main]
  have p4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 2228) := by rw [pB1, if_neg c1, p3]; decide
  obtain ⟨rB2, pB2, mB2, gB2⟩ := run_bltu s4 2228 .x13 .x9 44 LW Ld (by omega) (by omega) p4 (by decide) rfl
    (by rw [gB1, x13W]) (by rw [gB1, x9D])
  set s5 := execInstrBr s4 (.BLTU .x13 .x9 44)
  by_cases c2 : LW < Ld
  · have p5 : s5.pc = BitVec.ofNat 64 (4096 + 4 * 2239) := by rw [pB2, if_pos c2, p4]; decide
    obtain ⟨fin, runE, pE, mE, gE⟩ := exit_skip s5 p5
    have nlt : ¬ limbValue dD < 2 * limbValue dA := by
      have lo := AddSubWide.stores_lower dSt (by omega)
      rw [← hLddef] at lo
      have := Nat.pow_le_pow_right Bpos (show LW ≤ Ld - 1 by omega)
      omega
    refine ⟨fin, _, _, runA.thenDo (rB1.thenDo (rB2.thenDo runE)), by omega,
      stF fin (fun x => by rw [mE, mB2, mB1]), ?_, ?_, ?_⟩
    · rw [if_neg nlt]; exact pE
    · intro address o; rw [mE, mB2, mB1, frame3 address o]
    · intro reg main; rw [gE, gB2, gB1, regs3 reg main]
  have eq : LW = Ld := by omega
  have p5 : s5.pc = BitVec.ofNat 64 (4096 + 4 * 2229) := by rw [pB2, if_neg c2, p4]; decide
  have run6 := run_preSeg s5 p5
  have x13_5 : s5.getReg .x13 = BitVec.ofNat 64 LW := by rw [gB2, gB1, x13W]
  obtain ⟨p6, x6_6, x7_6, m6, g6⟩ := preSeg_fields s5 p5 LW x13_5
  have x12_5 : s5.getReg .x12 = workSlot 256 := by
    rw [gB2, gB1, g3 .x12 (by decide) (by decide), x12']
  have x11_5 : s5.getReg .x11 = workSlot Dn := by
    rw [gB2, gB1, g3 .x11 (by decide) (by decide), x11']
  have mem6 : ∀ x, (preSeg s5).getMem x = s3.getMem x := fun x => by rw [m6, mB2, mB1]
  obtain ⟨fin, st7, c7, run7, cost7, p7, m7, g7⟩ :=
    run_cmpLoop Dn LW (by omega) (by omega) (by omega) (dw a) dd (dw_lt a aLt) dLt LW (preSeg s5) le_rfl p6
      (by rw [g6 .x12 (by decide) (by decide) (by decide), x12_5])
      (by rw [x6_6, x12_5]) (by rw [x7_6, x11_5]) (fun x h1 h2 => by omega)
      (fun x hx => by rw [mem6]; exact memW3 x hx) (fun x hx => by rw [mem6]; exact memD3 x (by omega))
  refine ⟨fin, _, _, runA.thenDo (rB1.thenDo (rB2.thenDo (run6.thenDo run7))), by omega,
    stF fin (fun x => by rw [m7, mem6]), ?_, ?_, ?_⟩
  · rw [p7, valW, show arrVal dd LW = limbValue dD by rw [eq]; exact dVal]
  · intro address o; rw [m7, mem6, frame3 address o]
  · intro reg main
    have n5 : reg ≠ .x5 := by rintro rfl; simp [MainRegister] at main
    have n6 : reg ≠ .x6 := by rintro rfl; simp [MainRegister] at main
    have n7 : reg ≠ .x7 := by rintro rfl; simp [MainRegister] at main
    have n8 : reg ≠ .x8 := by rintro rfl; simp [MainRegister] at main
    have n14 : reg ≠ .x14 := by rintro rfl; simp [MainRegister] at main
    rw [g7 reg n5 n6 n7 n8, g6 reg n6 n7 n14, gB2, gB1, regs3 reg main]
end HermiteSVP.RiscvCandidate.Probe
