import RiscvCandidate.AxpyRunBase
import RiscvCandidate.ProgramFast

/-!
Fused Lovász test at image indices 2132..2193 (entered by the jump at 320): the sign of
`96·N - p_k·d_k²` is the final signed carry of one digit pass over the stored operands
`N` (slot 278) and the cached `d_k²` (slot 210+k, addressed by `x12` on entry); no product
is materialized.
-/
namespace HermiteSVP.RiscvCandidate.Lcmp

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDiv
  ExactDivMath AxpyMath Axpy
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- Signed carry of the digit pass computing `96·x - p·y`. -/
def lcc (x y : ℕ → ℕ) (p : ℤ) : ℕ → ℤ
  | 0 => 0
  | m + 1 => (96 * (x m : ℤ) - p * (y m : ℤ) + lcc x y p m) / 4294967296

theorem lcc_spec (x y : ℕ → ℕ) (p : ℤ) (hx : ∀ i, x i < B) (hy : ∀ i, y i < B)
    (hp0 : 0 ≤ p) (hp : p ≤ 255) :
    ∀ m, (∃ r : ℤ, 0 ≤ r ∧ r < (B : ℤ) ^ m ∧
        r + lcc x y p m * (B : ℤ) ^ m = 96 * (arrVal x m : ℤ) - p * (arrVal y m : ℤ)) ∧
      -512 ≤ lcc x y p m ∧ lcc x y p m ≤ 128 := by
  intro m
  induction m with
  | zero => exact ⟨⟨0, le_rfl, by simp, by simp [lcc, arrVal]⟩, by simp [lcc], by simp [lcc]⟩
  | succ m ih =>
    obtain ⟨⟨r, r0, r1, rv⟩, c0, c1⟩ := ih
    have hxm := hx m; have hym := hy m
    rw [B_eq] at hxm hym
    have hB : ((B : ℕ) : ℤ) = 4294967296 := B_int
    set c := lcc x y p m
    set a : ℤ := 96 * (x m : ℤ) - p * (y m : ℤ) + c with ha
    have e : lcc x y p (m + 1) = a / 4294967296 := rfl
    have py0 : 0 ≤ p * (y m : ℤ) := by positivity
    have py1 : p * (y m : ℤ) ≤ 255 * 4294967295 := by
      have : (y m : ℤ) ≤ 4294967295 := by omega
      nlinarith
    have hxm' : (x m : ℤ) ≤ 4294967295 := by omega
    refine ⟨⟨r + (a % 4294967296) * (B : ℤ) ^ m, ?_, ?_, ?_⟩, ?_, ?_⟩
    · have := Int.emod_nonneg a (show (4294967296 : ℤ) ≠ 0 by norm_num)
      positivity
    · have h1 := Int.emod_lt_of_pos a (show (0 : ℤ) < 4294967296 by norm_num)
      rw [hB] at r1 ⊢
      rw [pow_succ]
      have hp : (0 : ℤ) < 4294967296 ^ m := by positivity
      have h2 : a % 4294967296 ≤ 4294967295 := by omega
      nlinarith
    · rw [e, arrVal, arrVal]
      push_cast
      have split := Int.emod_add_mul_ediv a 4294967296
      rw [hB] at rv ⊢
      rw [pow_succ]
      linear_combination rv + (4294967296 : ℤ) ^ m * split
    · rw [e]; omega
    · rw [e]; omega

theorem lcc_sign (x y : ℕ → ℕ) (p : ℤ) (hx : ∀ i, x i < B) (hy : ∀ i, y i < B)
    (hp0 : 0 ≤ p) (hp : p ≤ 255) (m : ℕ) :
    lcc x y p m < 0 ↔ 96 * (arrVal x m : ℤ) < p * (arrVal y m : ℤ) := by
  obtain ⟨⟨r, r0, r1, rv⟩, _, _⟩ := lcc_spec x y p hx hy hp0 hp m
  have hp' : (0 : ℤ) < (B : ℤ) ^ m := by have := B_pos; positivity
  constructor
  · intro h
    have : lcc x y p m * (B : ℤ) ^ m ≤ -((B : ℤ) ^ m) := by nlinarith
    linarith
  · intro h
    by_contra h'
    push_neg at h'
    have : 0 ≤ lcc x y p m * (B : ℤ) ^ m := by positivity
    linarith

theorem step_word (x y p : ℕ) (c : ℤ) :
    (BitVec.ofNat 64 x <<< (5 : BitVec 6).toNat) + (BitVec.ofNat 64 x <<< (6 : BitVec 6).toNat) -
        BitVec.ofNat 64 y * BitVec.ofNat 64 p + BitVec.ofInt 64 c =
      BitVec.ofInt 64 (96 * (x : ℤ) - p * (y : ℤ) + c) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofInt_add, Int.sub_eq_add_neg,
    BitVec.ofInt_add, BitVec.ofInt_neg,
    BitVec.ofInt_mul, BitVec.ofInt_mul, BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofInt_natCast]
  have h5 : BitVec.twoPow 64 (5 : BitVec 6).toNat = 32 := by decide
  have h6 : BitVec.twoPow 64 (6 : BitVec 6).toNat = 64 := by decide
  have h96 : BitVec.ofInt 64 96 = 96 := by decide
  rw [h5, h6, h96]
  ring
theorem stepX_word (x p : ℕ) (c : ℤ) :
    (BitVec.ofNat 64 x <<< (5 : BitVec 6).toNat) + (BitVec.ofNat 64 x <<< (6 : BitVec 6).toNat) +
        BitVec.ofInt 64 c =
      BitVec.ofInt 64 (96 * (x : ℤ) - (p : ℤ) * ((0:ℕ) : ℤ) + c) := by
  have := step_word x 0 0 c
  simpa using this
theorem stepY_word (y p : ℕ) (c : ℤ) :
    BitVec.ofInt 64 c - BitVec.ofNat 64 y * BitVec.ofNat 64 p =
      BitVec.ofInt 64 (96 * ((0:ℕ) : ℤ) - p * (y : ℤ) + c) := by
  rw [BitVec.ofInt_add, Int.sub_eq_add_neg,
    BitVec.ofInt_add, BitVec.ofInt_neg,
    BitVec.ofInt_mul, BitVec.ofInt_mul, BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofInt_natCast]
  simp; ring

def lovaszPacked : BitVec 64 := 0x323F43494E545900#64

theorem packed_numerator (k : Nat) (h1 : 0 < k) (h2 : k < 8) :
    (lovaszPacked >>> ((BitVec.ofNat 64 k <<< (3 : BitVec 6).toNat).toNat % 64)) &&& 255#64 =
      BitVec.ofNat 64 (lovaszNumerator k) := by
  interval_cases k <;> decide

theorem min_word2 (a b : Nat) (ha : a < 2 ^ 20) (hb : b < 2 ^ 20) :
    ((BitVec.ofNat 64 a - BitVec.ofNat 64 b) &&&
        (0#64 - if BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true then 1 else 0)) +
      BitVec.ofNat 64 b = BitVec.ofNat 64 (min a b) := by
  by_cases h : a < b
  · have : BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true := by
      simp [BitVec.ult]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact h
    rw [this, if_pos rfl, min_eq_left (by omega)]
    have : (0#64 - (1 : BitVec 64)) = BitVec.allOnes 64 := by decide
    rw [this, BitVec.and_allOnes]; bv_omega
  · have : BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
      simp [BitVec.ult]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [this, min_eq_right (by omega)]
    simp

def setupInstructions : List Instr :=
  [.SLLI .x5 .x19 3, .LUI .x9 205812, .ADDI .x9 .x9 841, .SLLI .x9 .x9 32, .LUI .x6 320838,
   .ADDI .x6 .x6 (BitVec.ofInt 12 (-1792)), .ADD .x9 .x9 .x6, .SRL .x9 .x9 .x5, .ANDI .x9 .x9 255,
   .LUI .x10 534, .ADDI .x0 .x0 0, .LD .x13 .x10 8, .LD .x14 .x12 8,
   .SUB .x7 .x13 .x14, .SLTU .x15 .x13 .x14, .SUB .x15 .x0 .x15, .AND .x7 .x7 .x15, .ADD .x7 .x7 .x14,
   .SLLI .x13 .x13 3, .ADD .x13 .x13 .x10, .ADDI .x13 .x13 16,
   .SLLI .x14 .x14 3, .ADD .x14 .x14 .x12, .ADDI .x14 .x14 16,
   .SLLI .x7 .x7 3, .ADD .x7 .x7 .x10, .ADDI .x7 .x7 16,
   .ADDI .x10 .x10 16, .ADDI .x12 .x12 16, .ADDI .x4 .x0 0]
def setup (state : State) : State := setupInstructions.foldl execInstrBr state

theorem lui534 : BitVec.signExtend 64 (BitVec.zeroExtend 32 (534 : BitVec 20) <<< 12) = workSlot 278 := by decide
theorem lui512 : BitVec.signExtend 64 (BitVec.zeroExtend 32 (512 : BitVec 20) <<< 12) = workSlot 256 := by decide
theorem packed_word : (BitVec.signExtend 64 (BitVec.zeroExtend 32 (205812 : BitVec 20) <<< 12) + signExtend12 841) <<<
    (32 : BitVec 6).toNat + (BitVec.signExtend 64 (BitVec.zeroExtend 32 (320838 : BitVec 20) <<< 12) +
      signExtend12 (BitVec.ofInt 12 (-1792))) = lovaszPacked := by decide
theorem ext255 : signExtend12 (255 : BitVec 12) = 255#64 := by decide

set_option maxRecDepth 100000 in
theorem setup_fields (state : State) (k LX LY Y : Nat) (h1 : 0 < k) (h2 : k < 8)
    (hX : LX ≤ 256) (hY : LY ≤ 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2132))
    (r19 : state.getReg .x19 = BitVec.ofNat 64 k) (r12 : state.getReg .x12 = workSlot Y)
    (lx : state.getMem (workSlot 278 + 8#64) = BitVec.ofNat 64 LX)
    (ly : state.getMem (workSlot Y + 8#64) = BitVec.ofNat 64 LY) :
    (setup state).pc = BitVec.ofNat 64 (4096 + 4 * 2162) ∧
    (setup state).getReg .x9 = BitVec.ofNat 64 (lovaszNumerator k) ∧
    (setup state).getReg .x10 = tAddr 278 0 ∧
    (setup state).getReg .x12 = tAddr Y 0 ∧
    (setup state).getReg .x13 = tAddr 278 LX ∧
    (setup state).getReg .x14 = tAddr Y LY ∧
    (setup state).getReg .x7 = tAddr 278 (min LX LY) ∧
    (setup state).getReg .x4 = 0#64 ∧
    (∀ address, (setup state).getMem address = state.getMem address) ∧
    (∀ reg, MainRegister reg → (setup state).getReg reg = state.getReg reg) := by
  simp only [setup, setupInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r19, ext16, ext8, reg_zero,
    lui534, r12, packed_word, ext255, lx, ly, ext0]
  refine ⟨?_, packed_numerator k h1 h2, ?_, ?_, ?_, ?_, ?_, by simp, fun _ => trivial, ?_⟩
  · bv_omega
  · unfold tAddr wordAddress; rfl
  · unfold tAddr wordAddress; rfl
  · rw [shl3]; unfold tAddr wordAddress; bv_omega
  · rw [shl3]; unfold tAddr wordAddress; bv_omega
  · rw [min_word2 LX LY (by omega) (by omega), shl3]; unfold tAddr wordAddress; bv_omega
  · intro reg main
    rcases main with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> simp

theorem run_setup (state : State) (Y : Nat) (hY : Y < 288) (r12 : state.getReg .x12 = workSlot Y)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2132)) :
    Runs Program.image state (setup state) 30 30 := by
  have h := run_pathPriced setupInstructions [2132,2133,2134,2135,2136,2137,2138,2139,2140,2141,2142,
    2143,2144,2145,2146,2147,2148,2149,2150,2151,2152,2153,2154,2155,2156,2157,2158,2159,2160,2161] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [setupInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      all_goals first
        | rfl
        | (refine load_valid _ _ _ _ 278 8 (by norm_num) (by omega) (by omega) ?_
           simp [setupInstructions, execInstrBr, reg_pc, reg_set, ext8', lui534, wordAddress] <;> decide)
        | (refine load_valid _ _ _ _ Y 8 hY (by omega) (by omega) ?_
           simp [setupInstructions, execInstrBr, reg_pc, reg_set, ext8', r12, wordAddress]))
  exact h

/-! ### Common loop -/

def cInstructions : List Instr :=
  [.LD .x5 .x10 0, .LD .x6 .x12 0, .SLLI .x8 .x5 6, .SLLI .x5 .x5 5, .ADD .x5 .x5 .x8,
   .MUL .x6 .x6 .x9, .SUB .x5 .x5 .x6, .ADD .x5 .x5 .x4, .SRAI .x4 .x5 32, .ADDI .x10 .x10 8,
   .ADDI .x12 .x12 8]
def cBody (state : State) : State := cInstructions.foldl execInstrBr state
def cAcc (state : State) : BitVec 64 :=
  (state.getMem (state.getReg .x10) <<< (5 : BitVec 6).toNat) +
    (state.getMem (state.getReg .x10) <<< (6 : BitVec 6).toNat) -
    state.getMem (state.getReg .x12) * state.getReg .x9 + state.getReg .x4

theorem cBody_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2163)) :
    (cBody state).pc = BitVec.ofNat 64 (4096 + 4 * 2174) ∧
    (cBody state).getReg .x4 = BitVec.sshiftRight (cAcc state) 32 ∧
    (cBody state).getReg .x10 = state.getReg .x10 + 8#64 ∧
    (cBody state).getReg .x12 = state.getReg .x12 + 8#64 ∧
    (∀ address, (cBody state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x10 → reg ≠ .x12 →
      (cBody state).getReg reg = state.getReg reg) := by
  simp only [cBody, cInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero, cAcc]
  refine ⟨?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | bv_omega)
  intro reg h4 h5 h6 h8 h10 h12; cases reg <;> simp_all [reg_zero]

theorem run_cBody (state : State) (j Y : Nat) (hj : j < 256) (hY : Y < 288)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2163))
    (r10 : state.getReg .x10 = tAddr 278 j) (r12 : state.getReg .x12 = tAddr Y j) :
    Runs Program.image state (cBody state) 11 14 := by
  have h := run_pathPriced cInstructions [2163,2164,2165,2166,2167,2168,2169,2170,2171,2172,2173] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [cInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      all_goals first
        | rfl
        | (refine load_valid _ _ _ _ 278 (16 + 8 * j) (by norm_num) (by omega) (by omega) ?_
           simp [cInstructions, execInstrBr, reg_pc, reg_set, r10, ext0', tAddr]; done)
        | (refine load_valid _ _ _ _ Y (16 + 8 * j) hY (by omega) (by omega) ?_
           simp [cInstructions, execInstrBr, reg_pc, reg_set, r12, ext0', tAddr]; done))
  exact h

/-- Loop context: digit functions of the two stored operands. -/
structure Ctx where
  xd : ℕ → ℕ
  yd : ℕ → ℕ
  LX : ℕ
  LY : ℕ
  p : ℕ
  hx : ∀ i, xd i < B
  hy : ∀ i, yd i < B
  hLX : LX ≤ 256
  hLY : LY ≤ 256
  hp : p ≤ 255
  Y : ℕ
  hY : Y < 288

def Ctx.fx (c : Ctx) : ℕ → ℕ := fz c.xd c.LX
def Ctx.fy (c : Ctx) : ℕ → ℕ := fz c.yd c.LY
def Ctx.carry (c : Ctx) (j : ℕ) : ℤ := lcc c.fx c.fy c.p j

theorem Ctx.carry_bounds (c : Ctx) (j : ℕ) : -512 ≤ c.carry j ∧ c.carry j ≤ 128 := by
  have := lcc_spec c.fx c.fy c.p (fz_lt _ _ c.hx) (fz_lt _ _ c.hy) (by positivity)
    (by have := c.hp; omega) j
  exact this.2

def Ctx.Mem (c : Ctx) (state : State) : Prop :=
  (∀ i < c.LX, state.getMem (tAddr 278 i) = BitVec.ofNat 64 (c.xd i)) ∧
  (∀ i < c.LY, state.getMem (tAddr c.Y i) = BitVec.ofNat 64 (c.yd i))

theorem Ctx.step_bounds (c : Ctx) (j : ℕ) :
    -2^63 ≤ 96 * (c.fx j : ℤ) - (c.p : ℤ) * (c.fy j : ℤ) + c.carry j ∧
      96 * (c.fx j : ℤ) - (c.p : ℤ) * (c.fy j : ℤ) + c.carry j < 2^63 := by
  have b := c.carry_bounds j
  have hx := fz_lt _ c.LX c.hx j
  have hy := fz_lt _ c.LY c.hy j
  rw [B_eq] at hx hy
  have hp := c.hp
  have : (c.p : ℤ) * (c.fy j : ℤ) ≤ 255 * 4294967296 := by
    have : (c.fy j : ℤ) ≤ 4294967296 := by unfold Ctx.fy; omega
    have : (c.p : ℤ) ≤ 255 := by omega
    have : (0 : ℤ) ≤ c.fy j := by positivity
    nlinarith
  have : (0 : ℤ) ≤ (c.p : ℤ) * (c.fy j : ℤ) := by positivity
  have : (c.fx j : ℤ) ≤ 4294967296 := by unfold Ctx.fx; omega
  have : (0 : ℤ) ≤ c.fx j := by positivity
  constructor <;> omega

theorem Ctx.carry_succ (c : Ctx) (j : ℕ) :
    BitVec.sshiftRight (BitVec.ofInt 64 (96 * (c.fx j : ℤ) - (c.p : ℤ) * (c.fy j : ℤ) + c.carry j)) 32 =
      BitVec.ofInt 64 (c.carry (j + 1)) := by
  have b := c.step_bounds j
  rw [sra_ofInt _ b.1 b.2]; rfl

theorem run_cLoop (c : Ctx) (m : ℕ) (hm1 : m ≤ c.LX) (hm2 : m ≤ c.LY) :
    ∀ (count j : ℕ) (state : State), j + count = m → 0 < count →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 2163) → state.getReg .x9 = BitVec.ofNat 64 c.p →
      state.getReg .x7 = tAddr 278 m →
      state.getReg .x10 = tAddr 278 j → state.getReg .x12 = tAddr c.Y j →
      state.getReg .x4 = BitVec.ofInt 64 (c.carry j) → c.Mem state →
      ∃ finish steps, Runs Program.image state finish steps (15 * count) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 2175) ∧
        finish.getReg .x4 = BitVec.ofInt 64 (c.carry m) ∧
        finish.getReg .x10 = tAddr 278 m ∧ finish.getReg .x12 = tAddr c.Y m ∧
        (∀ address, finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x10 → reg ≠ .x12 →
          finish.getReg reg = state.getReg reg) := by
  intro count
  induction count with
  | zero => intro j state h0 h; omega
  | succ count ih =>
    intro j state total _ pc r9 rEnd r10 r12 r4 mem
    have f1 := cBody_fields state pc
    have run1 := run_cBody state j c.Y (by have := c.hLX; omega) c.hY pc r10 r12
    let s1 := cBody state
    have acc : cAcc state = BitVec.ofInt 64 (96 * (c.fx j : ℤ) - (c.p : ℤ) * (c.fy j : ℤ) + c.carry j) := by
      have e1 : c.fx j = c.xd j := by unfold Ctx.fx fz; rw [if_pos (by omega)]
      have e2 : c.fy j = c.yd j := by unfold Ctx.fy fz; rw [if_pos (by omega)]
      unfold cAcc
      rw [r10, r12, mem.1 j (by omega), mem.2 j (by omega), r9, r4, step_word, e1, e2]
    have newCarry : s1.getReg .x4 = BitVec.ofInt 64 (c.carry (j + 1)) := by
      rw [f1.2.1, acc, c.carry_succ]
    have keep := f1.2.2.2.2.2
    have x10 : s1.getReg .x10 = tAddr 278 (j + 1) := by rw [f1.2.2.1, r10, tAddr_succ]
    have x12 : s1.getReg .x12 = tAddr c.Y (j + 1) := by rw [f1.2.2.2.1, r12, tAddr_succ]
    have xEnd : s1.getReg .x7 = tAddr 278 m := by
      rw [keep .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), rEnd]
    by_cases last : count = 0
    · subst last
      have same : s1.getReg .x10 = s1.getReg .x7 := by
        rw [x10, xEnd, show j + 1 = m by omega]
      have run2 := run_bne_fall s1 2174 .x10 .x7 _ f1.1 (by decide) rfl same
      refine ⟨_, _, run1.thenDo run2, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, newCarry, show j + 1 = m by omega]
      · rw [reg_pc, x10, show j + 1 = m by omega]
      · rw [reg_pc, x12, show j + 1 = m by omega]
      · intro address; rw [mem_pc, f1.2.2.2.2.1]
      · intro reg h4 h5 h6 h8 h10 h12
        rw [reg_pc, keep reg h4 h5 h6 h8 h10 h12]
    · have different : s1.getReg .x10 ≠ s1.getReg .x7 := by
        have := c.hLX
        rw [x10, xEnd]; exact tAddr_ne 278 _ _ (by norm_num) (by omega) (by omega) (by omega)
      have run2 := run_bne_taken s1 2174 .x10 .x7 _ f1.1 (by decide) rfl different
      let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-44)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 2163) := by
        show (cBody state).pc + signExtend13 (BitVec.ofInt 13 (-44)) = _
        rw [f1.1]; decide
      have k : ∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x10 → reg ≠ .x12 →
          s2.getReg reg = state.getReg reg := by
        intro reg a b c d e f; rw [reg_pc]; exact keep reg a b c d e f
      have m2 : ∀ address, s2.getMem address = state.getMem address := by
        intro address; rw [mem_pc, f1.2.2.2.2.1]
      obtain ⟨finish, steps, run3, p3, c3, f10, f12, mem3, regs3⟩ :=
        ih (j + 1) s2 (by omega) (by omega) pc2
        (by rw [k .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r9])
        (by rw [reg_pc, xEnd]) (by rw [reg_pc, x10]) (by rw [reg_pc, x12]) (by rw [reg_pc, newCarry])
        ⟨fun i hi => by rw [m2, mem.1 i hi], fun i hi => by rw [m2, mem.2 i hi]⟩
      have run := (run1.thenDo run2).thenDo run3
      rw [show 14 + 1 + 15 * count = 15 * (count + 1) by ring] at run
      refine ⟨finish, _, run, p3, c3, f10, f12, ?_, ?_⟩
      · intro address; rw [mem3, m2]
      · intro reg a b c d e f
        rw [regs3 reg a b c d e f, k reg a b c d e f]
/-! ### N-only tail loop -/

def xInstructions : List Instr :=
  [.LD .x5 .x10 0, .SLLI .x8 .x5 6, .SLLI .x5 .x5 5, .ADD .x5 .x5 .x8,
   .ADD .x5 .x5 .x4, .SRAI .x4 .x5 32, .ADDI .x10 .x10 8]
def xBody (state : State) : State := xInstructions.foldl execInstrBr state
def xAcc (state : State) : BitVec 64 :=
  (state.getMem (state.getReg .x10) <<< (5 : BitVec 6).toNat) +
    (state.getMem (state.getReg .x10) <<< (6 : BitVec 6).toNat) + state.getReg .x4

theorem xBody_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2176)) :
    (xBody state).pc = BitVec.ofNat 64 (4096 + 4 * 2183) ∧
    (xBody state).getReg .x4 = BitVec.sshiftRight (xAcc state) 32 ∧
    (xBody state).getReg .x10 = state.getReg .x10 + 8#64 ∧
    (∀ address, (xBody state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x10 →
      (xBody state).getReg reg = state.getReg reg) := by
  simp only [xBody, xInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero, xAcc]
  refine ⟨?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | bv_omega)
  intro reg h4 h5 h8 h10; cases reg <;> simp_all [reg_zero]

theorem run_xBody (state : State) (j : Nat) (hj : j < 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2176))
    (r10 : state.getReg .x10 = tAddr 278 j) :
    Runs Program.image state (xBody state) 7 7 := by
  have h := run_pathPriced xInstructions [2176,2177,2178,2179,2180,2181,2182] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [xInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      all_goals first
        | rfl
        | (refine load_valid _ _ _ _ 278 (16 + 8 * j) (by norm_num) (by omega) (by omega) ?_
           simp [xInstructions, execInstrBr, reg_pc, reg_set, r10, ext0', tAddr]; done))
  exact h

theorem run_xLoop (c : Ctx) (m : ℕ) (hm1 : m = c.LX) :
    ∀ (count j : ℕ) (state : State), j + count = m → 0 < count → c.LY ≤ j →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 2176) →
      state.getReg .x13 = tAddr 278 m →
      state.getReg .x10 = tAddr 278 j →
      state.getReg .x4 = BitVec.ofInt 64 (c.carry j) → c.Mem state →
      ∃ finish steps, Runs Program.image state finish steps (8 * count) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 2184) ∧
        finish.getReg .x4 = BitVec.ofInt 64 (c.carry m) ∧
        finish.getReg .x10 = tAddr 278 m ∧
        (∀ address, finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x10 →
          finish.getReg reg = state.getReg reg) := by
  intro count
  induction count with
  | zero => intro j state h0 h; omega
  | succ count ih =>
    intro j state total _ hj0 pc rEnd r10 r4 mem
    have f1 := xBody_fields state pc
    have run1 := run_xBody state j (by have := c.hLX; omega) pc r10
    let s1 := xBody state
    have acc : xAcc state = BitVec.ofInt 64 (96 * (c.fx j : ℤ) - (c.p : ℤ) * (c.fy j : ℤ) + c.carry j) := by
      have e1 : c.fx j = c.xd j := by unfold Ctx.fx fz; rw [if_pos (by omega)]
      have e2 : c.fy j = 0 := by unfold Ctx.fy fz; rw [if_neg (by omega)]
      unfold xAcc
      rw [r10, mem.1 j (by omega), r4, stepX_word _ c.p, e1, e2]
    have newCarry : s1.getReg .x4 = BitVec.ofInt 64 (c.carry (j + 1)) := by
      rw [f1.2.1, acc, c.carry_succ]
    have keep := f1.2.2.2.2
    have x10 : s1.getReg .x10 = tAddr 278 (j + 1) := by rw [f1.2.2.1, r10, tAddr_succ]
    have xEnd : s1.getReg .x13 = tAddr 278 m := by
      rw [keep .x13 (by decide) (by decide) (by decide) (by decide), rEnd]
    by_cases last : count = 0
    · subst last
      have same : s1.getReg .x10 = s1.getReg .x13 := by
        rw [x10, xEnd, show j + 1 = m by omega]
      have run2 := run_bne_fall s1 2183 .x10 .x13 _ f1.1 (by decide) rfl same
      refine ⟨_, _, run1.thenDo run2, rfl, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, newCarry, show j + 1 = m by omega]
      · rw [reg_pc, x10, show j + 1 = m by omega]
      · intro address; rw [mem_pc, f1.2.2.2.1]
      · intro reg h4 h5 h8 h10
        rw [reg_pc, keep reg h4 h5 h8 h10]
    · have different : s1.getReg .x10 ≠ s1.getReg .x13 := by
        have := c.hLX
        subst hm1
        rw [x10, xEnd]; exact tAddr_ne 278 _ _ (by norm_num) (by omega) (by omega) (by omega)
      have run2 := run_bne_taken s1 2183 .x10 .x13 _ f1.1 (by decide) rfl different
      let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-28)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 2176) := by
        show (xBody state).pc + signExtend13 (BitVec.ofInt 13 (-28)) = _
        rw [f1.1]; decide
      have k : ∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x10 →
          s2.getReg reg = state.getReg reg := by
        intro reg a b c d; rw [reg_pc]; exact keep reg a b c d
      have m2 : ∀ address, s2.getMem address = state.getMem address := by
        intro address; rw [mem_pc, f1.2.2.2.1]
      obtain ⟨finish, steps, run3, p3, c3, f10, mem3, regs3⟩ :=
        ih (j + 1) s2 (by omega) (by omega) (by omega) pc2
        (by rw [reg_pc, xEnd]) (by rw [reg_pc, x10]) (by rw [reg_pc, newCarry])
        ⟨fun i hi => by rw [m2, mem.1 i hi], fun i hi => by rw [m2, mem.2 i hi]⟩
      have run := (run1.thenDo run2).thenDo run3
      rw [show 7 + 1 + 8 * count = 8 * (count + 1) by ring] at run
      refine ⟨finish, _, run, p3, c3, f10, ?_, ?_⟩
      · intro address; rw [mem3, m2]
      · intro reg a b c d
        rw [regs3 reg a b c d, k reg a b c d]
/-! ### d²-only tail loop -/

def yInstructions : List Instr :=
  [.LD .x6 .x12 0, .MUL .x6 .x6 .x9, .SUB .x5 .x4 .x6, .SRAI .x4 .x5 32, .ADDI .x12 .x12 8]
def yBody (state : State) : State := yInstructions.foldl execInstrBr state
def yAcc (state : State) : BitVec 64 :=
  state.getReg .x4 - state.getMem (state.getReg .x12) * state.getReg .x9

theorem yBody_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2185)) :
    (yBody state).pc = BitVec.ofNat 64 (4096 + 4 * 2190) ∧
    (yBody state).getReg .x4 = BitVec.sshiftRight (yAcc state) 32 ∧
    (yBody state).getReg .x12 = state.getReg .x12 + 8#64 ∧
    (∀ address, (yBody state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x12 →
      (yBody state).getReg reg = state.getReg reg) := by
  simp only [yBody, yInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero, yAcc]
  refine ⟨?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | bv_omega)
  intro reg h4 h5 h6 h12; cases reg <;> simp_all [reg_zero]

theorem run_yBody (state : State) (j Y : Nat) (hj : j < 256) (hY : Y < 288)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2185))
    (r12 : state.getReg .x12 = tAddr Y j) :
    Runs Program.image state (yBody state) 5 8 := by
  have h := run_pathPriced yInstructions [2185,2186,2187,2188,2189] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [yInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      all_goals first
        | rfl
        | (refine load_valid _ _ _ _ Y (16 + 8 * j) hY (by omega) (by omega) ?_
           simp [yInstructions, execInstrBr, reg_pc, reg_set, r12, ext0', tAddr]; done))
  exact h

theorem run_yLoop (c : Ctx) (m : ℕ) (hm1 : m = c.LY) :
    ∀ (count j : ℕ) (state : State), j + count = m → 0 < count → c.LX ≤ j →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 2185) → state.getReg .x9 = BitVec.ofNat 64 c.p →
      state.getReg .x14 = tAddr c.Y m →
      state.getReg .x12 = tAddr c.Y j →
      state.getReg .x4 = BitVec.ofInt 64 (c.carry j) → c.Mem state →
      ∃ finish steps, Runs Program.image state finish steps (9 * count) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 2191) ∧
        finish.getReg .x4 = BitVec.ofInt 64 (c.carry m) ∧
        finish.getReg .x12 = tAddr c.Y m ∧
        (∀ address, finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x12 →
          finish.getReg reg = state.getReg reg) := by
  intro count
  induction count with
  | zero => intro j state h0 h; omega
  | succ count ih =>
    intro j state total _ hj0 pc r9 rEnd r12 r4 mem
    have f1 := yBody_fields state pc
    have run1 := run_yBody state j c.Y (by have := c.hLY; omega) c.hY pc r12
    let s1 := yBody state
    have acc : yAcc state = BitVec.ofInt 64 (96 * (c.fx j : ℤ) - (c.p : ℤ) * (c.fy j : ℤ) + c.carry j) := by
      have e1 : c.fx j = 0 := by unfold Ctx.fx fz; rw [if_neg (by omega)]
      have e2 : c.fy j = c.yd j := by unfold Ctx.fy fz; rw [if_pos (by omega)]
      unfold yAcc
      rw [r12, mem.2 j (by omega), r4, r9, stepY_word, e1, e2]
    have newCarry : s1.getReg .x4 = BitVec.ofInt 64 (c.carry (j + 1)) := by
      rw [f1.2.1, acc, c.carry_succ]
    have keep := f1.2.2.2.2
    have x12 : s1.getReg .x12 = tAddr c.Y (j + 1) := by rw [f1.2.2.1, r12, tAddr_succ]
    have yEnd : s1.getReg .x14 = tAddr c.Y m := by
      rw [keep .x14 (by decide) (by decide) (by decide) (by decide), rEnd]
    by_cases last : count = 0
    · subst last
      have same : s1.getReg .x12 = s1.getReg .x14 := by
        rw [x12, yEnd, show j + 1 = m by omega]
      have run2 := run_bne_fall s1 2190 .x12 .x14 _ f1.1 (by decide) rfl same
      refine ⟨_, _, run1.thenDo run2, rfl, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, newCarry, show j + 1 = m by omega]
      · rw [reg_pc, x12, show j + 1 = m by omega]
      · intro address; rw [mem_pc, f1.2.2.2.1]
      · intro reg h4 h5 h6 h12
        rw [reg_pc, keep reg h4 h5 h6 h12]
    · have different : s1.getReg .x12 ≠ s1.getReg .x14 := by
        have := c.hLY
        subst hm1
        rw [x12, yEnd]; exact tAddr_ne c.Y _ _ c.hY (by omega) (by omega) (by omega)
      have run2 := run_bne_taken s1 2190 .x12 .x14 _ f1.1 (by decide) rfl different
      let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-20)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 2185) := by
        show (yBody state).pc + signExtend13 (BitVec.ofInt 13 (-20)) = _
        rw [f1.1]; decide
      have k : ∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x12 →
          s2.getReg reg = state.getReg reg := by
        intro reg a b c d; rw [reg_pc]; exact keep reg a b c d
      have m2 : ∀ address, s2.getMem address = state.getMem address := by
        intro address; rw [mem_pc, f1.2.2.2.1]
      obtain ⟨finish, steps, run3, p3, c3, f10, mem3, regs3⟩ :=
        ih (j + 1) s2 (by omega) (by omega) (by omega) pc2
        (by rw [k .x9 (by decide) (by decide) (by decide) (by decide), r9])
        (by rw [reg_pc, yEnd]) (by rw [reg_pc, x12]) (by rw [reg_pc, newCarry])
        ⟨fun i hi => by rw [m2, mem.1 i hi], fun i hi => by rw [m2, mem.2 i hi]⟩
      have run := (run1.thenDo run2).thenDo run3
      rw [show 8 + 1 + 9 * count = 9 * (count + 1) by ring] at run
      refine ⟨finish, _, run, p3, c3, f10, ?_, ?_⟩
      · intro address; rw [mem3, m2]
      · intro reg a b c d
        rw [regs3 reg a b c d, k reg a b c d]

/-! ### Phases -/

def Frame6 (a b : State) : Prop :=
  ∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x10 → reg ≠ .x12 → b.getReg reg = a.getReg reg

theorem phaseC (c : Ctx) (state : State) (m : ℕ) (hm : m = min c.LX c.LY)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2162)) (r9 : state.getReg .x9 = BitVec.ofNat 64 c.p)
    (r7 : state.getReg .x7 = tAddr 278 m) (r10 : state.getReg .x10 = tAddr 278 0)
    (r12 : state.getReg .x12 = tAddr c.Y 0) (r4 : state.getReg .x4 = 0#64) (mem : c.Mem state) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ 1 + 15 * m ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 2175) ∧
      finish.getReg .x4 = BitVec.ofInt 64 (c.carry m) ∧
      finish.getReg .x10 = tAddr 278 m ∧ finish.getReg .x12 = tAddr c.Y m ∧
      (∀ address, finish.getMem address = state.getMem address) ∧ Frame6 state finish := by
  have hLX := c.hLX
  by_cases m0 : m = 0
  · subst m0
    have same : state.getReg .x10 = state.getReg .x7 := by rw [r10, r7]
    have run := run_beq_taken state 2162 .x10 .x7 _ pc (by decide) rfl same
    refine ⟨_, _, _, run, by omega, ?_, ?_, ?_, ?_, fun a => mem_pc _ _ a, fun reg _ _ _ _ _ _ => reg_pc _ _ reg⟩
    · rw [pc_set, pc]; decide
    · rw [reg_pc, r4]; rfl
    · rw [reg_pc, r10]
    · rw [reg_pc, r12]
  · have different : state.getReg .x10 ≠ state.getReg .x7 := by
      rw [r10, r7]; exact tAddr_ne 278 _ _ (by norm_num) (by omega) (by omega) (by omega)
    have run1 := run_beq_fall state 2162 .x10 .x7 _ pc (by decide) rfl different
    obtain ⟨finish, steps, run2, p2, c2, f10, f12, mem2, regs2⟩ :=
      run_cLoop c m (by omega) (by omega) m 0 (state.setPC (BitVec.ofNat 64 (4096 + 4 * (2162 + 1)))) (by omega) (by omega) rfl (by rw [reg_pc, r9])
        (by rw [reg_pc, r7]) (by rw [reg_pc, r10]) (by rw [reg_pc, r12]) (by rw [reg_pc, r4]; rfl)
        ⟨fun i hi => by rw [mem_pc, mem.1 i hi], fun i hi => by rw [mem_pc, mem.2 i hi]⟩
    refine ⟨finish, _, _, run1.thenDo run2, by omega, p2, c2, f10, f12, ?_, ?_⟩
    · intro a; rw [mem2, mem_pc]
    · intro reg a b c d e f; rw [regs2 reg a b c d e f, reg_pc]

theorem phaseX (c : Ctx) (state : State) (m : ℕ) (hm : m = min c.LX c.LY)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2175))
    (r13 : state.getReg .x13 = tAddr 278 c.LX) (r10 : state.getReg .x10 = tAddr 278 m)
    (r4 : state.getReg .x4 = BitVec.ofInt 64 (c.carry m)) (mem : c.Mem state) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ 1 + 8 * (c.LX - m) ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 2184) ∧
      finish.getReg .x4 = BitVec.ofInt 64 (c.carry c.LX) ∧ finish.getReg .x12 = state.getReg .x12 ∧
      (∀ address, finish.getMem address = state.getMem address) ∧ Frame6 state finish := by
  have hLX := c.hLX
  by_cases m0 : m = c.LX
  · have same : state.getReg .x10 = state.getReg .x13 := by rw [r10, r13, m0]
    have run := run_beq_taken state 2175 .x10 .x13 _ pc (by decide) rfl same
    refine ⟨_, _, _, run, by omega, ?_, ?_, reg_pc _ _ _, fun a => mem_pc _ _ a,
      fun reg _ _ _ _ _ _ => reg_pc _ _ reg⟩
    · rw [pc_set, pc]; decide
    · rw [reg_pc, r4, m0]
  · have different : state.getReg .x10 ≠ state.getReg .x13 := by
      rw [r10, r13]; exact tAddr_ne 278 _ _ (by norm_num) (by omega) (by omega) m0
    have run1 := run_beq_fall state 2175 .x10 .x13 _ pc (by decide) rfl different
    obtain ⟨finish, steps, run2, p2, c2, f10, mem2, regs2⟩ :=
      run_xLoop c c.LX rfl (c.LX - m) m (state.setPC (BitVec.ofNat 64 (4096 + 4 * (2175 + 1)))) (by omega) (by omega) (by omega) rfl
        (by rw [reg_pc, r13]) (by rw [reg_pc, r10]) (by rw [reg_pc, r4])
        ⟨fun i hi => by rw [mem_pc, mem.1 i hi], fun i hi => by rw [mem_pc, mem.2 i hi]⟩
    refine ⟨finish, _, _, run1.thenDo run2, by omega, p2, c2, ?_, ?_, ?_⟩
    · rw [regs2 .x12 (by decide) (by decide) (by decide) (by decide), reg_pc]
    · intro a; rw [mem2, mem_pc]
    · intro reg a b c d e f; rw [regs2 reg a b d e, reg_pc]

theorem phaseY (c : Ctx) (state : State) (m : ℕ) (hm : m = min c.LX c.LY)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2184)) (r9 : state.getReg .x9 = BitVec.ofNat 64 c.p)
    (r14 : state.getReg .x14 = tAddr c.Y c.LY) (r12 : state.getReg .x12 = tAddr c.Y m)
    (r4 : state.getReg .x4 = BitVec.ofInt 64 (c.carry c.LX)) (mem : c.Mem state) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ 1 + 9 * (c.LY - m) ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 2191) ∧
      finish.getReg .x4 = BitVec.ofInt 64 (c.carry (max c.LX c.LY)) ∧
      (∀ address, finish.getMem address = state.getMem address) ∧ Frame6 state finish := by
  have hLY := c.hLY
  by_cases m0 : m = c.LY
  · have same : state.getReg .x12 = state.getReg .x14 := by rw [r12, r14, m0]
    have run := run_beq_taken state 2184 .x12 .x14 _ pc (by decide) rfl same
    refine ⟨_, _, _, run, by omega, ?_, ?_, fun a => mem_pc _ _ a, fun reg _ _ _ _ _ _ => reg_pc _ _ reg⟩
    · rw [pc_set, pc]; decide
    · rw [reg_pc, r4, max_eq_left (by omega)]
  · have different : state.getReg .x12 ≠ state.getReg .x14 := by
      rw [r12, r14]; exact tAddr_ne c.Y _ _ c.hY (by omega) (by omega) m0
    have mX : m = c.LX := by omega
    have run1 := run_beq_fall state 2184 .x12 .x14 _ pc (by decide) rfl different
    obtain ⟨finish, steps, run2, p2, c2, f12, mem2, regs2⟩ :=
      run_yLoop c c.LY rfl (c.LY - m) m (state.setPC (BitVec.ofNat 64 (4096 + 4 * (2184 + 1)))) (by omega) (by omega) (by omega) rfl (by rw [reg_pc, r9])
        (by rw [reg_pc, r14]) (by rw [reg_pc, r12]) (by rw [reg_pc, r4, mX])
        ⟨fun i hi => by rw [mem_pc, mem.1 i hi], fun i hi => by rw [mem_pc, mem.2 i hi]⟩
    refine ⟨finish, _, _, run1.thenDo run2, by omega, p2, ?_, ?_, ?_⟩
    · rw [c2, max_eq_right (by omega)]
    · intro a; rw [mem2, mem_pc]
    · intro reg a b c d e f; rw [regs2 reg a b c f, reg_pc]

theorem slt_ofInt (c : ℤ) (h1 : -2^63 ≤ c) (h2 : c < 2^63) :
    BitVec.slt (BitVec.ofInt 64 c) 0#64 = decide (c < 0) := by
  simp only [BitVec.slt, BitVec.toInt_ofInt, bm64 c h1 h2]
  rfl

theorem phaseEnd (state : State) (c : ℤ) (h1 : -2^63 ≤ c) (h2 : c < 2^63)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2191)) (r4 : state.getReg .x4 = BitVec.ofInt 64 c) :
    ∃ finish steps, Runs Program.image state finish steps 2 ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * if c < 0 then 339 else 337) ∧
      (∀ address, finish.getMem address = state.getMem address) ∧
      (∀ reg, finish.getReg reg = state.getReg reg) := by
  have run1 := Runs.ordinary (fetch_fast Program.image state 2191 (.base (.BLT .x4 .x0 8))
    (by decide) pc (by rfl)) (by rfl)
  set s1 := execInstrBr state (.BLT .x4 .x0 8)
  have p1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * if c < 0 then 2193 else 2192) := by
    by_cases neg : c < 0
    · simp [s1, execInstrBr, pc_set, reg_zero, r4, pc, signExtend13, slt_ofInt c h1 h2, neg]
    · simp [s1, execInstrBr, pc_set, reg_zero, r4, pc, signExtend13, slt_ofInt c h1 h2, neg]
  have g1 : ∀ reg, s1.getReg reg = state.getReg reg := by
    intro reg; simp only [s1, execInstrBr]; split <;> rfl
  have m1 : ∀ a, s1.getMem a = state.getMem a := by
    intro a; simp only [s1, execInstrBr]; split <;> rfl
  by_cases neg : c < 0
  · rw [if_pos neg] at p1
    have run2 := run_jalZ s1 2193 (BitVec.ofInt 21 (-7416)) p1 (by decide) rfl
    refine ⟨_, _, run1.thenDo run2, ?_, ?_, ?_⟩
    · rw [if_pos neg]; simp [execInstrBr, pc_set, p1, signExtend21]
    · intro a; rw [jalZ_mem, m1]
    · intro reg; rw [jalZ_regs, g1]
  · rw [if_neg neg] at p1
    have run2 := run_jalZ s1 2192 (BitVec.ofInt 21 (-7420)) p1 (by decide) rfl
    refine ⟨_, _, run1.thenDo run2, ?_, ?_, ?_⟩
    · rw [if_neg neg]; simp [execInstrBr, pc_set, p1, signExtend21]
    · intro a; rw [jalZ_mem, m1]
    · intro reg; rw [jalZ_regs, g1]

/-! ### Whole block -/

theorem lui466 : BitVec.signExtend 64 (BitVec.zeroExtend 32 (466 : BitVec 20) <<< 12) = 1908736#64 := by decide

theorem cache_calc (k : Nat) :
    (BitVec.ofNat 64 k <<< (12 : BitVec 6).toNat) + 1908736#64 = workSlot (210+k) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 k * BitVec.ofNat 64 4096 + BitVec.ofNat 64 1908736 = _
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  unfold workSlot indexedSlot Program.basisBase
  congr 1
  ring

/-- Words 317..319 point `x12` at the cached square `d_k²` (slot 210+k). -/
def preInstructions : List Instr := [.SLLI .x12 .x19 12, .LUI .x15 466, .ADD .x12 .x12 .x15]
def pre (state : State) : State := preInstructions.foldl execInstrBr state

theorem pre_fields (state : State) (k : Nat) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 317))
    (r19 : state.getReg .x19 = BitVec.ofNat 64 k) :
    (pre state).pc = BitVec.ofNat 64 (4096 + 4 * 320) ∧
    (pre state).getReg .x12 = workSlot (210+k) ∧
    (∀ address, (pre state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x12 → reg ≠ .x15 → (pre state).getReg reg = state.getReg reg) := by
  have cslot : (BitVec.ofNat 64 k <<< (12 : BitVec 6).toNat) + 1908736#64 = workSlot (210 + k) := cache_calc k
  simp only [pre, preInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r19, lui466, cslot]
  refine ⟨?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  intro reg h12 h15; cases reg <;> simp_all [reg_zero]

theorem run_pre (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 317)) :
    Runs Program.image state (pre state) 3 3 := by
  apply ProgramNormalize.run_path preInstructions [317, 318, 319] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [preInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem run_lcmp (state : State) (k : Nat) (sX sY : Bool) (dX dY : List Nat) (h1 : 0 < k) (h2 : k < 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 317))
    (r19 : state.getReg .x19 = BitVec.ofNat 64 k)
    (xs : Stores state (workSlot 278) sX dX) (ys : Stores state (workSlot (210+k)) sY dY) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ 39 + 15 * max dX.length dY.length ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 *
        if 96 * (limbValue dX : ℤ) < (lovaszNumerator k : ℤ) * (limbValue dY : ℤ) then 339 else 337) ∧
      (∀ address, finish.getMem address = state.getMem address) ∧
      (∀ reg, MainRegister reg → finish.getReg reg = state.getReg reg) := by
  have runP := run_pre state pc
  obtain ⟨pP, x12P, mP, gP⟩ := pre_fields state k pc r19
  set sP := pre state
  -- jump into the block
  have runJ := run_jalZ sP 320 (7248 : BitVec 21) pP (by decide) rfl
  set sJ := execInstrBr sP (.JAL .x0 (7248 : BitVec 21))
  have pJ : sJ.pc = BitVec.ofNat 64 (4096 + 4 * 2132) := by
    simp [sJ, execInstrBr, pc_set, pP, signExtend21]
  have gJ : ∀ reg, reg ≠ .x12 → reg ≠ .x15 → sJ.getReg reg = state.getReg reg := by
    intro reg a b; rw [jalZ_regs, gP reg a b]
  have x12J : sJ.getReg .x12 = workSlot (210+k) := by rw [jalZ_regs, x12P]
  have mJ : ∀ a, sJ.getMem a = state.getMem a := by intro a; rw [jalZ_mem, mP]
  -- context
  have capX : dX.length ≤ 256 := xs.2.2.1
  have capY : dY.length ≤ 256 := ys.2.2.1
  let c : Ctx := ⟨fun i => dX.getD i 0, fun i => dY.getD i 0, dX.length, dY.length, lovaszNumerator k,
    getD_lt dX xs.2.2.2.1, getD_lt dY ys.2.2.2.1, capX, capY,
    by have := lovaszNumerator_le k; omega, 210+k, by omega⟩
  have memS : c.Mem state :=
    ⟨fun i hi => storesZ_digits xs i hi, fun i hi => storesZ_digits ys i hi⟩
  -- setup
  have f0 := setup_fields sJ k dX.length dY.length (210+k) h1 h2 capX capY pJ
    (by rw [gJ .x19 (by decide) (by decide), r19]) x12J
    (by rw [mJ]; exact xs.2.1) (by rw [mJ]; exact ys.2.1)
  have run0 := run_setup sJ (210+k) (by omega) x12J pJ
  set s0 := setup sJ
  obtain ⟨p0, x9, x10, x12, x13, x14, x7, x4, m0, g0⟩ := f0
  have mem0 : c.Mem s0 := ⟨fun i hi => by rw [m0, mJ, memS.1 i hi], fun i hi => by rw [m0, mJ, memS.2 i hi]⟩
  set m := min dX.length dY.length with hm
  obtain ⟨sC, tC, cC, runC, costC, pC, x4C, x10C, x12C, memC, fC⟩ :=
    phaseC c s0 m rfl p0 x9 x7 x10 x12 x4 mem0
  have memC' : c.Mem sC := ⟨fun i hi => by rw [memC, mem0.1 i hi], fun i hi => by rw [memC, mem0.2 i hi]⟩
  obtain ⟨sX, tX, cX, runX, costX, pX, x4X, x12X, memX, fX⟩ :=
    phaseX c sC m rfl pC (by rw [fC .x13 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), x13]) x10C x4C memC'
  have memX' : c.Mem sX := ⟨fun i hi => by rw [memX, memC'.1 i hi], fun i hi => by rw [memX, memC'.2 i hi]⟩
  have keepCX : ∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x10 → reg ≠ .x12 →
      sX.getReg reg = s0.getReg reg := by
    intro reg a b c d e f; rw [fX reg a b c d e f, fC reg a b c d e f]
  obtain ⟨sY, tY, cY, runY, costY, pY, x4Y, memY, fY⟩ :=
    phaseY c sX m rfl pX
      (by rw [keepCX .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x9])
      (by rw [keepCX .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x14])
      (by rw [x12X, x12C])
      x4X memX'
  have memY' : c.Mem sY := ⟨fun i hi => by rw [memY, memX'.1 i hi], fun i hi => by rw [memY, memX'.2 i hi]⟩
  have cb := c.carry_bounds (max c.LX c.LY)
  obtain ⟨sE, tE, runE, pE, memE, gE⟩ := phaseEnd sY (c.carry (max c.LX c.LY)) (by omega) (by omega) pY x4Y
  have sign : c.carry (max c.LX c.LY) < 0 ↔
      96 * (limbValue dX : ℤ) < (lovaszNumerator k : ℤ) * (limbValue dY : ℤ) := by
    have h := lcc_sign c.fx c.fy c.p (fz_lt _ _ c.hx) (fz_lt _ _ c.hy) (by positivity)
      (by have := c.hp; omega) (max c.LX c.LY)
    unfold Ctx.carry
    rw [h]
    have ex : arrVal c.fx (max c.LX c.LY) = limbValue dX :=
      arrVal_stored dX xs.2.2.2.1 _ (le_max_left _ _)
    have ey : arrVal c.fy (max c.LX c.LY) = limbValue dY :=
      arrVal_stored dY ys.2.2.2.1 _ (le_max_right _ _)
    rw [ex, ey]
  refine ⟨sE, _, _, ((((((runP.thenDo runJ).thenDo run0).thenDo runC).thenDo runX).thenDo runY).thenDo runE), ?_, ?_, ?_, ?_⟩
  · have : m ≤ max dX.length dY.length := by omega
    change _ ≤ 39 + 15 * max dX.length dY.length
    have e1 : dX.length - m + (dY.length - m) = max dX.length dY.length - m := by omega
    have : 15 * m + 8 * (dX.length - m) + 9 * (dY.length - m) ≤ 15 * max dX.length dY.length := by
      have : 8 * (dX.length - m) + 9 * (dY.length - m) ≤ 15 * (max dX.length dY.length - m) := by omega
      have : 15 * m + 15 * (max dX.length dY.length - m) = 15 * max dX.length dY.length := by omega
      omega
    change _ ≤ 1 + 15 * m at costC
    change _ ≤ 1 + 8 * (dX.length - m) at costX
    change _ ≤ 1 + 9 * (dY.length - m) at costY
    omega
  · rw [pE]
    by_cases h : c.carry (max c.LX c.LY) < 0
    · rw [if_pos h, if_pos (sign.1 h)]
    · rw [if_neg h, if_neg (fun q => h (sign.2 q))]
  · intro a; rw [memE, memY, memX, memC, m0, mJ]
  · intro reg main
    have n4 : reg ≠ .x4 := by rintro rfl; simp [MainRegister] at main
    have n5 : reg ≠ .x5 := by rintro rfl; simp [MainRegister] at main
    have n6 : reg ≠ .x6 := by rintro rfl; simp [MainRegister] at main
    have n8 : reg ≠ .x8 := by rintro rfl; simp [MainRegister] at main
    have n10 : reg ≠ .x10 := by rintro rfl; simp [MainRegister] at main
    have n12 : reg ≠ .x12 := by rintro rfl; simp [MainRegister] at main
    have n15 : reg ≠ .x15 := by rintro rfl; simp [MainRegister] at main
    rw [gE, fY reg n4 n5 n6 n8 n10 n12, fX reg n4 n5 n6 n8 n10 n12, fC reg n4 n5 n6 n8 n10 n12,
      g0 reg main, gJ reg n12 n15]
end HermiteSVP.RiscvCandidate.Lcmp
