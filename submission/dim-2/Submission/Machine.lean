import Submission.Input
import Submission.Image
import Submission.Gauss

set_option linter.unusedSimpArgs false

namespace HermiteSVP.GaussMachine
open Riscv RiscvZkvm.Rv64 RiscvCandidate Starter Gauss

abbrev word := BitVec.ofInt 64

/-- Linear 64-bit vector packing `P(u) = u.x + 2^32 * u.y (mod 2^64)`. -/
def pack (u : Vec) : Word := word (u.x + 2 ^ 32 * u.y)

/-- Loop-entry register invariant at `pc = 0x1048` (start of `REDUCE`):
    `x8 = pack u`, `x18 = pack v`, `x5 = norm u`, `x7 = dot u v`. -/
structure Registers (pair : Pair) (state : State) : Prop where
  pu : state.getReg .x8 = pack pair.u
  pv : state.getReg .x18 = pack pair.v
  nu : state.getReg .x5 = word (norm pair.u)
  dt : state.getReg .x7 = word (dot pair.u pair.v)

structure Preserved (before after : State) : Prop where
  memory : after.getMem = before.getMem
  output : after.getReg .x11 = before.getReg .x11

theorem Preserved.refl (state : State) : Preserved state state := ⟨rfl, rfl⟩
theorem Preserved.trans {a b c : State} (ab : Preserved a b) (bc : Preserved b c) :
    Preserved a c := ⟨bc.memory.trans ab.memory, bc.output.trans ab.output⟩

private theorem reg_write (s : State) (rd r : Reg) (v : Word) :
    (s.setReg rd v).getReg r = if r = .x0 then 0 else if rd = r then v else s.getReg r := by
  cases rd <;> cases r <;> rfl
attribute [local simp] reg_write

private theorem zero_reg (s : State) : s.getReg .x0 = 0 := rfl
attribute [local simp] zero_reg

private theorem word_add (a b : Int) : word a + word b = word (a + b) := (BitVec.ofInt_add ..).symm
private theorem word_mul (a b : Int) : word a * word b = word (a * b) := (BitVec.ofInt_mul ..).symm
private theorem word_neg (a : Int) : -word a = word (-a) := BitVec.ofInt_neg.symm
private theorem word_sub (a b : Int) : word a - word b = word (a - b) := by
  rw [BitVec.sub_eq_add_neg, word_neg, word_add, sub_eq_add_neg]
attribute [local simp] word_add word_mul word_neg word_sub

private theorem word_shl32 (y : Int) : word y <<< 32 = word (2 ^ 32 * y) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word y * word (2 ^ 32) = word (2 ^ 32 * y)
  rw [word_mul, mul_comm]

private theorem word_addiw0_pack (x y : Int) (hx : |x| < 2 ^ 18) :
    ((pack ⟨x, y⟩).truncate 32 + (signExtend12 0#12).truncate 32).signExtend 64 = word x := by
  have hx' := abs_lt.mp hx
  have hzero : (signExtend12 0#12).truncate 32 = 0#32 := by decide
  rw [hzero, BitVec.add_zero]
  have htrunc : (pack ⟨x, y⟩).truncate 32 = BitVec.ofInt 32 x := by
    apply BitVec.eq_of_toNat_eq
    unfold pack word
    change ((BitVec.ofInt 64 (x + 2 ^ 32 * y)).setWidth 32).toNat = (BitVec.ofInt 32 x).toNat
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    have hmod1 : ((x + 2 ^ 32 * y) % (2 ^ 64 : Nat)).toNat % 2 ^ 32 =
        ((x + 2 ^ 32 * y) % (2 ^ 32 : Nat)).toNat := by
      have hnonneg1 : 0 ≤ (x + 2 ^ 32 * y) % (2 ^ 64 : Nat) := Int.emod_nonneg _ (by decide)
      have hnonneg2 : 0 ≤ (x + 2 ^ 32 * y) % (2 ^ 32 : Nat) := Int.emod_nonneg _ (by decide)
      apply Int.ofNat_inj.mp
      rw [Int.natCast_emod, Int.toNat_of_nonneg hnonneg1, Int.toNat_of_nonneg hnonneg2]
      change ((x + 2 ^ 32 * y) % ((2 ^ 32 : Int) * 2 ^ 32)) % 2 ^ 32 = (x + 2 ^ 32 * y) % 2 ^ 32
      exact Int.emod_emod_of_dvd _ (dvd_mul_right _ _)
    rw [hmod1]
    congr 1
    change (x + 2 ^ 32 * y) % (2 ^ 32 : Int) = x % (2 ^ 32 : Int)
    rw [Int.add_mul_emod_self_left]
  rw [htrunc]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]

private theorem word_mulh_shift32 (y : Int) (hy : |y| < 2 ^ 18) :
    rv64_mulh (word (2 ^ 32 * y)) (word (2 ^ 32 * y)) = word (y ^ 2) := by
  have hy' := abs_lt.mp hy
  have hse : (word (2 ^ 32 * y)).signExtend 128 = BitVec.ofInt 128 (2 ^ 32 * y) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by decide)]
    rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
    rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  unfold rv64_mulh
  dsimp only
  rw [hse, ← BitVec.ofInt_mul]
  have hmul_eq : (2 ^ 32 * y) * (2 ^ 32 * y) = 2 ^ 64 * y ^ 2 := by ring
  rw [hmul_eq]
  have hy2_nonneg : 0 ≤ y ^ 2 := sq_nonneg y
  have hy2_lt : y ^ 2 < 2 ^ 36 := by nlinarith
  apply BitVec.eq_of_toNat_eq
  apply Int.ofNat_inj.mp
  change (((BitVec.ofInt 128 (2 ^ 64 * y ^ 2) >>> 64).setWidth 64).toNat : Int) =
    ((word (y ^ 2)).toNat : Int)
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofInt]
  have h128 : (2 ^ 64 * y ^ 2) % (2 ^ 128 : Nat) = 2 ^ 64 * y ^ 2 :=
    Int.emod_eq_of_lt (by positivity) (by omega)
  have h64 : y ^ 2 % (2 ^ 64 : Nat) = y ^ 2 :=
    Int.emod_eq_of_lt hy2_nonneg (by omega)
  rw [h128, h64]
  have hdiv : (2 ^ 64 * y ^ 2).toNat / 2 ^ 64 = (y ^ 2).toNat := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_ediv, Int.toNat_of_nonneg (by positivity), Int.toNat_of_nonneg hy2_nonneg]
    push_cast
    exact Int.mul_ediv_cancel_left _ (by decide)
  rw [hdiv]
  have hlt64 : (y ^ 2).toNat < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt64]

private theorem word_srai_shift32 (y : Int) (hy : |y| < 2 ^ 18) :
    BitVec.sshiftRight (word (2 ^ 32 * y)) 32 = word y := by
  have hy' := abs_lt.mp hy
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight]
  rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  rw [Int.shiftRight_eq_div_pow]
  exact Int.mul_ediv_cancel_left y (by decide)

private theorem word_half (x : Int) (lo : 0 ≤ x) (hi : x < 2 ^ 36) :
    word x >>> 1 = word (x / 2) := by
  have halfLo : 0 ≤ x / 2 := by omega
  have halfHi : x / 2 < 2 ^ 36 := by omega
  have a := unsigned_word_exact x lo hi
  have b := unsigned_word_exact (x / 2) halfLo halfHi
  apply BitVec.eq_of_toNat_eq
  apply Int.ofNat_inj.mp
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  norm_num only [pow_one, Int.natCast_ediv, Int.cast_ofNat_Int]
  rw [a, b]

private theorem word_sdiv (x y : Int) (lo : -(2 ^ 36) < x) (hi : x < 2 ^ 36)
    (pos : 0 < y) (upper : y < 2 ^ 36) :
    rv64_div (word x) (word y) = word (x.tdiv y) := by
  have nonzero : word y ≠ 0#64 := by
    intro eq
    have := congrArg BitVec.toNat eq
    have hy := unsigned_word_exact y pos.le upper
    change (word y).toNat = 0 at this
    dsimp only [word] at *
    omega
  simp only [rv64_div, beq_iff_eq, nonzero, ↓reduceIte]
  have hqx : (word x).toInt = x := signed_word_exact x (by omega) (by omega)
  have hqy : (word y).toInt = y := signed_word_exact y (by omega) (by omega)
  have htdiv_lo : -(2 ^ 36) < x.tdiv y := by
    by_cases hx : 0 ≤ x
    · have := Int.tdiv_nonneg hx pos.le; omega
    · have h1 : x.tdiv y = -((-x).tdiv y) := by
        rw [← Int.neg_tdiv, neg_neg]
      have h2 : (-x).tdiv y = (-x) / y := Int.tdiv_eq_ediv_of_nonneg (by omega)
      have h3 : (-x) / y ≤ -x := Int.ediv_le_self y (by omega)
      omega
  have htdiv_hi : x.tdiv y < 2 ^ 36 := by
    by_cases hx : 0 ≤ x
    · have h1 : x.tdiv y = x / y := Int.tdiv_eq_ediv_of_nonneg hx
      have h2 : x / y ≤ x := Int.ediv_le_self y hx
      omega
    · have h1 : x.tdiv y = -((-x).tdiv y) := by
        rw [← Int.neg_tdiv, neg_neg]
      have h2 : 0 ≤ (-x).tdiv y := Int.tdiv_nonneg (by omega) pos.le
      omega
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sdiv, hqx, hqy]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  exact (signed_word_exact (x.tdiv y) (by omega) (by omega)).symm

private theorem tdiv_eq_squot (u v : Vec) (pos : 0 < norm u) :
    (if 0 ≤ dot u v then dot u v + norm u / 2 else dot u v - norm u / 2).tdiv (norm u) =
      squot u v := by
  unfold squot
  dsimp only
  split
  · rename_i hge
    exact Int.tdiv_eq_ediv_of_nonneg (by omega)
  · rename_i hlt
    have heq : dot u v - norm u / 2 = -(-dot u v + norm u / 2) := by ring
    rw [heq, Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by omega)]

private theorem ult_words (x y : Int) (hx : 0 ≤ x) (hx' : x < 2 ^ 36)
    (hy : 0 ≤ y) (hy' : y < 2 ^ 36) :
    (word x).ult (word y) = decide (x < y) := by
  rw [BitVec.ult_eq_decide]
  have a := unsigned_word_exact x hx hx'
  have b := unsigned_word_exact y hy hy'
  have eqv : (word x).toNat < (word y).toNat ↔ x < y := by
    dsimp only [word] at *
    omega
  exact decide_eq_decide.mpr eqv

private theorem slt_word_zero (x : Int) (hx : -(2 ^ 36) < x) (hx' : x < 2 ^ 36) :
    (word x).slt 0#64 = decide (x < 0) := by
  simp [BitVec.slt, signed_word_exact x (by omega) (by omega)]

private theorem bltu_reg (s : State) (r a b : Reg) (offset : BitVec 13) :
    (execInstrBr s (.BLTU a b offset)).getReg r = s.getReg r := by
  dsimp [execInstrBr]; split <;> simp
private theorem signed_branch_reg (s : State) (r a b : Reg) (offset : BitVec 13) :
    (execInstrBr s (.BGE a b offset)).getReg r = s.getReg r := by
  dsimp [execInstrBr]; split <;> simp
private theorem bltu_mem (s : State) (a b : Reg) (offset : BitVec 13) (address : Word) :
    (execInstrBr s (.BLTU a b offset)).getMem address = s.getMem address := by
  dsimp [execInstrBr]; split <;> simp
private theorem signed_branch_mem (s : State) (a b : Reg) (offset : BitVec 13) (address : Word) :
    (execInstrBr s (.BGE a b offset)).getMem address = s.getMem address := by
  dsimp [execInstrBr]; split <;> simp
attribute [local simp] bltu_reg signed_branch_reg bltu_mem signed_branch_mem

/-! ## Individual instruction steps (insns 5..35) -/

private theorem step_5 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1014) :
    GuardedRuns regions image s (execInstrBr s (.MUL .x7 .x9 .x18)) 1 2 :=
  GuardedRuns.ordinary (fetch_of_code image s 5 (.base (.MUL .x7 .x9 .x18)) (by decide) pc rfl) rfl rfl
private theorem step_6 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1018) :
    GuardedRuns regions image s (execInstrBr s (.MUL .x28 .x8 .x19)) 1 2 :=
  GuardedRuns.ordinary (fetch_of_code image s 6 (.base (.MUL .x28 .x8 .x19)) (by decide) pc rfl) rfl rfl
private theorem step_7 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x101c) :
    GuardedRuns regions image s (execInstrBr s (.ADD .x7 .x7 .x28)) 1 1 :=
  GuardedRuns.ordinary (fetch_of_code image s 7 (.base (.ADD .x7 .x7 .x28)) (by decide) pc rfl) rfl rfl
private theorem step_8 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1020) :
    GuardedRuns regions image s (execInstrBr s (.SLLI .x8 .x8 32)) 1 1 :=
  GuardedRuns.ordinary (fetch_of_code image s 8 (.base (.SLLI .x8 .x8 32)) (by decide) pc rfl) rfl rfl
private theorem step_9 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1024) :
    GuardedRuns regions image s (execInstrBr s (.ADD .x8 .x8 .x9)) 1 1 :=
  GuardedRuns.ordinary (fetch_of_code image s 9 (.base (.ADD .x8 .x8 .x9)) (by decide) pc rfl) rfl rfl
private theorem step_10 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1028) :
    GuardedRuns regions image s (execInstrBr s (.SLLI .x19 .x19 32)) 1 1 :=
  GuardedRuns.ordinary (fetch_of_code image s 10 (.base (.SLLI .x19 .x19 32)) (by decide) pc rfl) rfl rfl
private theorem step_11 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x102c) :
    GuardedRuns regions image s (execInstrBr s (.ADD .x18 .x18 .x19)) 1 1 :=
  GuardedRuns.ordinary (fetch_of_code image s 11 (.base (.ADD .x18 .x18 .x19)) (by decide) pc rfl) rfl rfl
private theorem step_12 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1030) :
    GuardedRuns regions image s (execInstrBr s (.ADDI .x5 .x0 (-1))) 1 1 :=
  GuardedRuns.ordinary (fetch_of_code image s 12 (.base (.ADDI .x5 .x0 (-1))) (by decide) pc rfl) rfl rfl
private theorem step_13 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1034) :
    GuardedRuns regions image s (execInstrBr s (.JAL .x0 56)) 1 1 :=
  GuardedRuns.ordinary (fetch_of_code image s 13 (.base (.JAL .x0 56)) (by decide) pc rfl) rfl rfl

private theorem step_14 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1038) :
    GuardedRuns regions image s (execInstrBr s (.ADDI .x29 .x8 0)) 1 1 :=
  GuardedRuns.ordinary (fetch_of_code image s 14 (.base (.ADDI .x29 .x8 0)) (by decide) pc rfl) rfl rfl
private theorem step_15 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x103c) :
    GuardedRuns regions image s (execInstrBr s (.ADDI .x8 .x18 0)) 1 1 :=
  GuardedRuns.ordinary (fetch_of_code image s 15 (.base (.ADDI .x8 .x18 0)) (by decide) pc rfl) rfl rfl
private theorem step_16 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1040) :
    GuardedRuns regions image s (execInstrBr s (.ADDI .x18 .x29 0)) 1 1 :=
  GuardedRuns.ordinary (fetch_of_code image s 16 (.base (.ADDI .x18 .x29 0)) (by decide) pc rfl) rfl rfl
private theorem step_17 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1044) :
    GuardedRuns regions image s (execInstrBr s (.ADDI .x5 .x6 0)) 1 1 :=
  GuardedRuns.ordinary (fetch_of_code image s 17 (.base (.ADDI .x5 .x6 0)) (by decide) pc rfl) rfl rfl

private theorem step_18 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1048) :
    GuardedRuns regions image s (execInstrBr s (.SRLI .x28 .x5 1)) 1 1 :=
  GuardedRuns.ordinary (fetch_of_code image s 18 (.base (.SRLI .x28 .x5 1)) (by decide) pc rfl) rfl rfl
private theorem step_19 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x104c) :
    GuardedRuns regions image s (execInstrBr s (.BGE .x7 .x0 8)) 1 1 :=
  GuardedRuns.ordinary (fetch_of_code image s 19 (.base (.BGE .x7 .x0 8)) (by decide) pc rfl) rfl rfl
private theorem step_20 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1050) :
    GuardedRuns regions image s (execInstrBr s (.SUB .x28 .x0 .x28)) 1 1 :=
  GuardedRuns.ordinary (fetch_of_code image s 20 (.base (.SUB .x28 .x0 .x28)) (by decide) pc rfl) rfl rfl
private theorem step_21 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1054) :
    GuardedRuns regions image s (execInstrBr s (.ADD .x28 .x7 .x28)) 1 1 :=
  GuardedRuns.ordinary (fetch_of_code image s 21 (.base (.ADD .x28 .x7 .x28)) (by decide) pc rfl) rfl rfl
private theorem step_22 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1058) :
    GuardedRuns regions image s (execInstrBr s (.DIV .x28 .x28 .x5)) 1 4 :=
  GuardedRuns.ordinary (fetch_of_code image s 22 (.base (.DIV .x28 .x28 .x5)) (by decide) pc rfl) rfl rfl
private theorem step_23 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x105c) :
    GuardedRuns regions image s (execInstrBr s (.MUL .x29 .x28 .x8)) 1 2 :=
  GuardedRuns.ordinary (fetch_of_code image s 23 (.base (.MUL .x29 .x28 .x8)) (by decide) pc rfl) rfl rfl
private theorem step_24 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1060) :
    GuardedRuns regions image s (execInstrBr s (.SUB .x18 .x18 .x29)) 1 1 :=
  GuardedRuns.ordinary (fetch_of_code image s 24 (.base (.SUB .x18 .x18 .x29)) (by decide) pc rfl) rfl rfl
private theorem step_25 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1064) :
    GuardedRuns regions image s (execInstrBr s (.MUL .x29 .x28 .x5)) 1 2 :=
  GuardedRuns.ordinary (fetch_of_code image s 25 (.base (.MUL .x29 .x28 .x5)) (by decide) pc rfl) rfl rfl
private theorem step_26 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1068) :
    GuardedRuns regions image s (execInstrBr s (.SUB .x7 .x7 .x29)) 1 1 :=
  GuardedRuns.ordinary (fetch_of_code image s 26 (.base (.SUB .x7 .x7 .x29)) (by decide) pc rfl) rfl rfl

private theorem step_27 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x106c) :
    GuardedRuns regions image s (execInstrBr s (.ADDIW .x28 .x18 0)) 1 1 :=
  GuardedRuns.ordinary (fetch_of_code image s 27 (.base (.ADDIW .x28 .x18 0)) (by decide) pc rfl) rfl rfl
private theorem step_28 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1070) :
    GuardedRuns regions image s (execInstrBr s (.SUB .x29 .x18 .x28)) 1 1 :=
  GuardedRuns.ordinary (fetch_of_code image s 28 (.base (.SUB .x29 .x18 .x28)) (by decide) pc rfl) rfl rfl
private theorem step_29 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1074) :
    GuardedRuns regions image s (execInstrBr s (.MUL .x6 .x28 .x28)) 1 2 :=
  GuardedRuns.ordinary (fetch_of_code image s 29 (.base (.MUL .x6 .x28 .x28)) (by decide) pc rfl) rfl rfl
private theorem step_30 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1078) :
    GuardedRuns regions image s (execInstrBr s (.MULH .x29 .x29 .x29)) 1 2 :=
  GuardedRuns.ordinary (fetch_of_code image s 30 (.base (.MULH .x29 .x29 .x29)) (by decide) pc rfl) rfl rfl
private theorem step_31 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x107c) :
    GuardedRuns regions image s (execInstrBr s (.ADD .x6 .x6 .x29)) 1 1 :=
  GuardedRuns.ordinary (fetch_of_code image s 31 (.base (.ADD .x6 .x6 .x29)) (by decide) pc rfl) rfl rfl
private theorem step_32 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1080) :
    GuardedRuns regions image s (execInstrBr s (.BLTU .x6 .x5 (-72))) 1 1 :=
  GuardedRuns.ordinary (fetch_of_code image s 32 (.base (.BLTU .x6 .x5 (-72))) (by decide) pc rfl) rfl rfl

private theorem step_33 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1084) :
    GuardedRuns regions image s (execInstrBr s (.ADDIW .x9 .x8 0)) 1 1 :=
  GuardedRuns.ordinary (fetch_of_code image s 33 (.base (.ADDIW .x9 .x8 0)) (by decide) pc rfl) rfl rfl
private theorem step_34 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1088) :
    GuardedRuns regions image s (execInstrBr s (.SUB .x8 .x8 .x9)) 1 1 :=
  GuardedRuns.ordinary (fetch_of_code image s 34 (.base (.SUB .x8 .x8 .x9)) (by decide) pc rfl) rfl rfl
private theorem step_35 (s : State) (regions : MemoryRegions) (pc : s.pc = 0x108c) :
    GuardedRuns regions image s (execInstrBr s (.SRAI .x8 .x8 32)) 1 1 :=
  GuardedRuns.ordinary (fetch_of_code image s 35 (.base (.SRAI .x8 .x8 32)) (by decide) pc rfl) rfl rfl

/-! ## Composite blocks -/

/-- Entry prep block (insns 5..13): computes `d = u · v`, packs `u` and `v`, sets `x5 = -1`,
    and jumps once to `NV_CHECK` at `0x106c`. -/
def prepExec (s : State) : State :=
  let s := execInstrBr s (.MUL .x7 .x9 .x18)
  let s := execInstrBr s (.MUL .x28 .x8 .x19)
  let s := execInstrBr s (.ADD .x7 .x7 .x28)
  let s := execInstrBr s (.SLLI .x8 .x8 32)
  let s := execInstrBr s (.ADD .x8 .x8 .x9)
  let s := execInstrBr s (.SLLI .x19 .x19 32)
  let s := execInstrBr s (.ADD .x18 .x18 .x19)
  let s := execInstrBr s (.ADDI .x5 .x0 (-1))
  let s := execInstrBr s (.JAL .x0 56)
  s

theorem prepRuns (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1014) :
    GuardedRuns regions image s (prepExec s) 9 11 := by
  let s1 := execInstrBr s (.MUL .x7 .x9 .x18)
  have h1 := step_5 s regions pc
  have pc1 : s1.pc = 0x1018 := by change s.pc + 4 = _; rw [pc]; rfl
  let s2 := execInstrBr s1 (.MUL .x28 .x8 .x19)
  have h2 := step_6 s1 regions pc1
  have pc2 : s2.pc = 0x101c := by change s1.pc + 4 = _; rw [pc1]; rfl
  let s3 := execInstrBr s2 (.ADD .x7 .x7 .x28)
  have h3 := step_7 s2 regions pc2
  have pc3 : s3.pc = 0x1020 := by change s2.pc + 4 = _; rw [pc2]; rfl
  let s4 := execInstrBr s3 (.SLLI .x8 .x8 32)
  have h4 := step_8 s3 regions pc3
  have pc4 : s4.pc = 0x1024 := by change s3.pc + 4 = _; rw [pc3]; rfl
  let s5 := execInstrBr s4 (.ADD .x8 .x8 .x9)
  have h5 := step_9 s4 regions pc4
  have pc5 : s5.pc = 0x1028 := by change s4.pc + 4 = _; rw [pc4]; rfl
  let s6 := execInstrBr s5 (.SLLI .x19 .x19 32)
  have h6 := step_10 s5 regions pc5
  have pc6 : s6.pc = 0x102c := by change s5.pc + 4 = _; rw [pc5]; rfl
  let s7 := execInstrBr s6 (.ADD .x18 .x18 .x19)
  have h7 := step_11 s6 regions pc6
  have pc7 : s7.pc = 0x1030 := by change s6.pc + 4 = _; rw [pc6]; rfl
  let s8 := execInstrBr s7 (.ADDI .x5 .x0 (-1))
  have h8 := step_12 s7 regions pc7
  have pc8 : s8.pc = 0x1034 := by change s7.pc + 4 = _; rw [pc7]; rfl
  have h9 := step_13 s8 regions pc8
  exact (((((((h1.thenDo h2).thenDo h3).thenDo h4).thenDo h5).thenDo h6).thenDo h7).thenDo h8).thenDo h9

theorem prepPreserved (s : State) : Preserved s (prepExec s) := by
  constructor
  · funext address; simp [prepExec, execInstrBr]
  · simp [prepExec, execInstrBr]

theorem prepPC (s : State) (pc : s.pc = 0x1014) : (prepExec s).pc = 0x106c := by
  simp [prepExec, execInstrBr, MachineState.setPC, pc]; rfl

private def normVExec (s : State) : State :=
  let s := execInstrBr s (.ADDIW .x28 .x18 0)
  let s := execInstrBr s (.SUB .x29 .x18 .x28)
  let s := execInstrBr s (.MUL .x6 .x28 .x28)
  let s := execInstrBr s (.MULH .x29 .x29 .x29)
  let s := execInstrBr s (.ADD .x6 .x6 .x29)
  s

private theorem normVRuns (s : State) (regions : MemoryRegions) (pc : s.pc = 0x106c) :
    GuardedRuns regions image s (normVExec s) 5 7 := by
  let s1 := execInstrBr s (.ADDIW .x28 .x18 0)
  have h1 := step_27 s regions pc
  have pc1 : s1.pc = 0x1070 := by change s.pc + 4 = _; rw [pc]; rfl
  let s2 := execInstrBr s1 (.SUB .x29 .x18 .x28)
  have h2 := step_28 s1 regions pc1
  have pc2 : s2.pc = 0x1074 := by change s1.pc + 4 = _; rw [pc1]; rfl
  let s3 := execInstrBr s2 (.MUL .x6 .x28 .x28)
  have h3 := step_29 s2 regions pc2
  have pc3 : s3.pc = 0x1078 := by change s2.pc + 4 = _; rw [pc2]; rfl
  let s4 := execInstrBr s3 (.MULH .x29 .x29 .x29)
  have h4 := step_30 s3 regions pc3
  have pc4 : s4.pc = 0x107c := by change s3.pc + 4 = _; rw [pc3]; rfl
  have h5 := step_31 s4 regions pc4
  exact (((h1.thenDo h2).thenDo h3).thenDo h4).thenDo h5

private theorem normVPreserved (s : State) : Preserved s (normVExec s) := by
  constructor
  · funext address; simp [normVExec, execInstrBr]
  · simp [normVExec, execInstrBr]

private theorem normVPC (s : State) (pc : s.pc = 0x106c) : (normVExec s).pc = 0x1080 := by
  simp [normVExec, execInstrBr, MachineState.setPC, pc]

private theorem normV_x6 (s : State) (v : Vec)
    (hv : s.getReg .x18 = pack v) (hvx : |v.x| < 2 ^ 18) (hvy : |v.y| < 2 ^ 18) :
    (normVExec s).getReg .x6 = word (norm v) := by
  have hx := word_addiw0_pack v.x v.y hvx
  have hsub : pack v - word v.x = word (2 ^ 32 * v.y) := by
    unfold pack; simp only [word_sub]; congr 1; ring
  have hmulh : rv64_mulh (word (4294967296 * v.y)) (word (4294967296 * v.y)) = word (v.y ^ 2) :=
    word_mulh_shift32 v.y hvy
  simp [normVExec, execInstrBr, hv, hx, hsub, hmulh, Gauss.norm, pow_two]

private def swapExec (s : State) : State :=
  let s := execInstrBr s (.ADDI .x29 .x8 0)
  let s := execInstrBr s (.ADDI .x8 .x18 0)
  let s := execInstrBr s (.ADDI .x18 .x29 0)
  let s := execInstrBr s (.ADDI .x5 .x6 0)
  s

private theorem swapRuns (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1038) :
    GuardedRuns regions image s (swapExec s) 4 4 := by
  let s1 := execInstrBr s (.ADDI .x29 .x8 0)
  have h1 := step_14 s regions pc
  have pc1 : s1.pc = 0x103c := by change s.pc + 4 = _; rw [pc]; rfl
  let s2 := execInstrBr s1 (.ADDI .x8 .x18 0)
  have h2 := step_15 s1 regions pc1
  have pc2 : s2.pc = 0x1040 := by change s1.pc + 4 = _; rw [pc1]; rfl
  let s3 := execInstrBr s2 (.ADDI .x18 .x29 0)
  have h3 := step_16 s2 regions pc2
  have pc3 : s3.pc = 0x1044 := by change s2.pc + 4 = _; rw [pc2]; rfl
  have h4 := step_17 s3 regions pc3
  exact ((h1.thenDo h2).thenDo h3).thenDo h4

private theorem swapPreserved (s : State) : Preserved s (swapExec s) := by
  constructor
  · funext address; simp [swapExec, execInstrBr]
  · simp [swapExec, execInstrBr, signExtend12]

private theorem swapPC (s : State) (pc : s.pc = 0x1038) : (swapExec s).pc = 0x1048 := by
  simp [swapExec, execInstrBr, MachineState.setPC, pc]

/-- First entry pass (`5..13` + `27..32` + `14..17`):
    packs `u, v`, computes `d`, sets sentinel `x5 = -1`, computes `norm v`, branches to
    `SWAP` (`nv < 2^64 - 1`), swaps `(u, v) -> (v, u)`, and lands at `0x1048`. -/
theorem initSwapBlock (s : State) (regions : MemoryRegions) (pair : Pair)
    (pc : s.pc = 0x1014) (bounded : Bounded pair)
    (ux : s.getReg .x9 = word pair.u.x) (uy : s.getReg .x8 = word pair.u.y)
    (vx : s.getReg .x18 = word pair.v.x) (vy : s.getReg .x19 = word pair.v.y) :
    ∃ t, GuardedRuns regions image s t 19 23 ∧ t.pc = 0x1048 ∧
      Registers (swap pair) t ∧ Preserved s t := by
  let p := prepExec s
  have pRun := prepRuns s regions pc
  have pPC : p.pc = 0x106c := prepPC s pc
  have pPres := prepPreserved s
  have p_x8 : p.getReg .x8 = pack pair.u := by
    simp [p, prepExec, execInstrBr, ux, uy, word_shl32, pack, add_comm]
  have p_x18 : p.getReg .x18 = pack pair.v := by
    simp [p, prepExec, execInstrBr, vx, vy, word_shl32, pack]
  have p_x7 : p.getReg .x7 = word (dot pair.u pair.v) := by
    simp [p, prepExec, execInstrBr, ux, uy, vx, vy, Gauss.dot]
  have p_x5 : p.getReg .x5 = BitVec.allOnes 64 := by
    simp [p, prepExec, execInstrBr, signExtend12]
  let a := normVExec p
  have aRun := normVRuns p regions pPC
  have aPC : a.pc = 0x1080 := normVPC p pPC
  have aPres := normVPreserved p
  have coords := coordinate_bounds pair bounded
  have norms := norm_bounds pair bounded
  have a_x6 : a.getReg .x6 = word (norm pair.v) :=
    normV_x6 p pair.v p_x18 coords.2.2.1 coords.2.2.2
  have a_x8 : a.getReg .x8 = pack pair.u := by simp [a, normVExec, execInstrBr, p_x8]
  have a_x18 : a.getReg .x18 = pack pair.v := by simp [a, normVExec, execInstrBr, p_x18]
  have a_x7 : a.getReg .x7 = word (dot pair.u pair.v) := by simp [a, normVExec, execInstrBr, p_x7]
  have a_x5 : a.getReg .x5 = BitVec.allOnes 64 := by simp [a, normVExec, execInstrBr, p_x5]
  have hult : BitVec.ult (a.getReg .x6) (a.getReg .x5) = true := by
    rw [a_x6, a_x5, BitVec.ult_eq_decide]
    have hv := unsigned_word_exact (norm pair.v) norms.2.2.1 norms.2.2.2
    have hall : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := by decide
    rw [hall]
    dsimp only [word] at *
    exact decide_eq_true (by omega)
  let b := execInstrBr a (.BLTU .x6 .x5 (-72))
  have bRun := step_32 a regions aPC
  have bPC : b.pc = 0x1038 := by simp [b, execInstrBr, hult, aPC, MachineState.setPC]; rfl
  have bPres : Preserved a b := by
    constructor
    · funext address; simp [b]
    · simp [b]
  have b_x8 : b.getReg .x8 = pack pair.u := by simp [b, a_x8]
  have b_x18 : b.getReg .x18 = pack pair.v := by simp [b, a_x18]
  have b_x6 : b.getReg .x6 = word (norm pair.v) := by simp [b, a_x6]
  have b_x7 : b.getReg .x7 = word (dot pair.u pair.v) := by simp [b, a_x7]
  let c := swapExec b
  have cRun := swapRuns b regions bPC
  have cPC : c.pc = 0x1048 := swapPC b bPC
  have cPres := swapPreserved b
  refine ⟨c, ((pRun.thenDo aRun).thenDo bRun).thenDo cRun, cPC, ?_,
    ((pPres.trans aPres).trans bPres).trans cPres⟩
  constructor
  · simp [c, swapExec, execInstrBr, signExtend12, b_x18, swap]
  · simp [c, swapExec, execInstrBr, signExtend12, b_x8, swap]
  · simp [c, swapExec, execInstrBr, signExtend12, b_x6, swap]
  · simp [c, swapExec, execInstrBr, signExtend12, b_x7, dot_swap]

private def reduceTailExec (s : State) : State :=
  let s := execInstrBr s (.ADD .x28 .x7 .x28)
  let s := execInstrBr s (.DIV .x28 .x28 .x5)
  let s := execInstrBr s (.MUL .x29 .x28 .x8)
  let s := execInstrBr s (.SUB .x18 .x18 .x29)
  let s := execInstrBr s (.MUL .x29 .x28 .x5)
  let s := execInstrBr s (.SUB .x7 .x7 .x29)
  s

private theorem reduceTailRuns (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1054) :
    GuardedRuns regions image s (reduceTailExec s) 6 11 := by
  let s1 := execInstrBr s (.ADD .x28 .x7 .x28)
  have h1 := step_21 s regions pc
  have pc1 : s1.pc = 0x1058 := by change s.pc + 4 = _; rw [pc]; rfl
  let s2 := execInstrBr s1 (.DIV .x28 .x28 .x5)
  have h2 := step_22 s1 regions pc1
  have pc2 : s2.pc = 0x105c := by change s1.pc + 4 = _; rw [pc1]; rfl
  let s3 := execInstrBr s2 (.MUL .x29 .x28 .x8)
  have h3 := step_23 s2 regions pc2
  have pc3 : s3.pc = 0x1060 := by change s2.pc + 4 = _; rw [pc2]; rfl
  let s4 := execInstrBr s3 (.SUB .x18 .x18 .x29)
  have h4 := step_24 s3 regions pc3
  have pc4 : s4.pc = 0x1064 := by change s3.pc + 4 = _; rw [pc3]; rfl
  let s5 := execInstrBr s4 (.MUL .x29 .x28 .x5)
  have h5 := step_25 s4 regions pc4
  have pc5 : s5.pc = 0x1068 := by change s4.pc + 4 = _; rw [pc4]; rfl
  have h6 := step_26 s5 regions pc5
  exact ((((h1.thenDo h2).thenDo h3).thenDo h4).thenDo h5).thenDo h6

private theorem reduceTailPreserved (s : State) : Preserved s (reduceTailExec s) := by
  constructor
  · funext address; simp [reduceTailExec, execInstrBr]
  · simp [reduceTailExec, execInstrBr]

private theorem reduceTailPC (s : State) (pc : s.pc = 0x1054) :
    (reduceTailExec s).pc = 0x106c := by
  simp [reduceTailExec, execInstrBr, MachineState.setPC, pc]

private theorem reduceBlock (s : State) (regions : MemoryRegions) (pair : Pair)
    (pc : s.pc = 0x1048) (regs : Registers pair s)
    (nonzero : det pair ≠ 0) (bounded : Bounded pair) :
    ∃ t steps cycles, GuardedRuns regions image s t steps cycles ∧
      steps ≤ cycles ∧ cycles ≤ 14 ∧ t.pc = 0x106c ∧
      Registers (reduceSigned pair) t ∧ Preserved s t := by
  have norms := norm_bounds pair bounded
  have pos := norm_pos pair nonzero
  have dbounds := dot_word_bound pair bounded
  have numBounds := signed_num_bound pair bounded
  let s1 := execInstrBr s (.SRLI .x28 .x5 1)
  have h1 := step_18 s regions pc
  have pc1 : s1.pc = 0x104c := by change s.pc + 4 = _; rw [pc]; rfl
  have s1_x28 : s1.getReg .x28 = word (norm pair.u / 2) := by
    simp [s1, execInstrBr, regs.nu, word_half _ norms.1 norms.2.1]
  have s1_x7 : s1.getReg .x7 = word (dot pair.u pair.v) := by simp [s1, execInstrBr, regs.dt]
  have s1_x5 : s1.getReg .x5 = word (norm pair.u) := by simp [s1, execInstrBr, regs.nu]
  have s1_x8 : s1.getReg .x8 = pack pair.u := by simp [s1, execInstrBr, regs.pu]
  have s1_x18 : s1.getReg .x18 = pack pair.v := by simp [s1, execInstrBr, regs.pv]
  have hbranch : BitVec.slt (s1.getReg .x7) 0#64 = decide (dot pair.u pair.v < 0) := by
    rw [s1_x7]; exact slt_word_zero _ dbounds.1 dbounds.2
  let s2 := execInstrBr s1 (.BGE .x7 .x0 8)
  have h2 := step_19 s1 regions pc1
  have p1 : Preserved s s1 := by
    constructor
    · funext address; simp [s1, execInstrBr]
    · simp [s1, execInstrBr]
  have p2 : Preserved s1 s2 := by
    constructor
    · funext address; simp [s2]
    · simp [s2]
  have p12 : Preserved s s2 := p1.trans p2
  have s2_x28 : s2.getReg .x28 = word (norm pair.u / 2) := by simp [s2, s1_x28]
  have s2_x7 : s2.getReg .x7 = word (dot pair.u pair.v) := by simp [s2, s1_x7]
  have s2_x5 : s2.getReg .x5 = word (norm pair.u) := by simp [s2, s1_x5]
  have s2_x8 : s2.getReg .x8 = pack pair.u := by simp [s2, s1_x8]
  have s2_x18 : s2.getReg .x18 = pack pair.v := by simp [s2, s1_x18]
  have hdiv : rv64_div
      (word (if 0 ≤ dot pair.u pair.v then dot pair.u pair.v + norm pair.u / 2
             else dot pair.u pair.v - norm pair.u / 2))
      (word (norm pair.u)) = word (squot pair.u pair.v) := by
    rw [word_sdiv _ _ numBounds.1 numBounds.2 pos norms.2.1, tdiv_eq_squot pair.u pair.v pos]
  have hpack_sub : pack pair.v - word (squot pair.u pair.v) * pack pair.u =
      pack (reduceSigned pair).v := by
    unfold pack reduceSigned
    simp only [word_mul, word_sub]
    congr 1; ring
  by_cases hneg : dot pair.u pair.v < 0
  · have pc2 : s2.pc = 0x1050 := by simp [s2, execInstrBr, hbranch, hneg, pc1, MachineState.setPC]
    let s3 := execInstrBr s2 (.SUB .x28 .x0 .x28)
    have h3 := step_20 s2 regions pc2
    have pc3 : s3.pc = 0x1054 := by change s2.pc + 4 = _; rw [pc2]; rfl
    have p3 : Preserved s2 s3 := by
      constructor
      · funext address; simp [s3, execInstrBr]
      · simp [s3, execInstrBr]
    have s3_x28 : s3.getReg .x28 = -word (norm pair.u / 2) := by
      simp [s3, execInstrBr, s2_x28]
    have s3_x7 : s3.getReg .x7 = word (dot pair.u pair.v) := by simp [s3, execInstrBr, s2_x7]
    have s3_x5 : s3.getReg .x5 = word (norm pair.u) := by simp [s3, execInstrBr, s2_x5]
    have s3_x8 : s3.getReg .x8 = pack pair.u := by simp [s3, execInstrBr, s2_x8]
    have s3_x18 : s3.getReg .x18 = pack pair.v := by simp [s3, execInstrBr, s2_x18]
    let t := reduceTailExec s3
    have htail := reduceTailRuns s3 regions pc3
    refine ⟨t, 9, 14, ((h1.thenDo h2).thenDo h3).thenDo htail, by decide, by decide,
      reduceTailPC s3 pc3, ?_, (p12.trans p3).trans (reduceTailPreserved s3)⟩
    have hnum_eq : word (dot pair.u pair.v + -(norm pair.u / 2)) =
        word (if 0 ≤ dot pair.u pair.v then dot pair.u pair.v + norm pair.u / 2
              else dot pair.u pair.v - norm pair.u / 2) := by
      rw [ite_eq_right (by omega)]
      congr 1
    constructor
    · simp [t, reduceTailExec, execInstrBr, s3_x8, reduceSigned]
    · simp [t, reduceTailExec, execInstrBr, s3_x28, s3_x7, s3_x5, s3_x8, s3_x18,
        hnum_eq, hdiv, hpack_sub]
    · simp [t, reduceTailExec, execInstrBr, s3_x5, reduceSigned]
    · simp [t, reduceTailExec, execInstrBr, s3_x28, s3_x7, s3_x5,
        hnum_eq, hdiv, reduceSigned_dot]
  · have pc2 : s2.pc = 0x1054 := by
      simp [s2, execInstrBr, hbranch, hneg, pc1, MachineState.setPC]; rfl
    let t := reduceTailExec s2
    have htail := reduceTailRuns s2 regions pc2
    refine ⟨t, 8, 13, (h1.thenDo h2).thenDo htail, by decide, by decide,
      reduceTailPC s2 pc2, ?_, p12.trans (reduceTailPreserved s2)⟩
    have hnum_eq : word (dot pair.u pair.v) + word (norm pair.u / 2) =
        word (if 0 ≤ dot pair.u pair.v then dot pair.u pair.v + norm pair.u / 2
              else dot pair.u pair.v - norm pair.u / 2) := by
      rw [ite_eq_left (by omega)]
      simp only [word_add]
    constructor
    · simp [t, reduceTailExec, execInstrBr, s2_x8, reduceSigned]
    · simp [t, reduceTailExec, execInstrBr, s2_x28, s2_x7, s2_x5, s2_x8, s2_x18,
        hnum_eq, hdiv, hpack_sub]
    · simp [t, reduceTailExec, execInstrBr, s2_x5, reduceSigned]
    · simp [t, reduceTailExec, execInstrBr, s2_x28, s2_x7, s2_x5,
        hnum_eq, hdiv, reduceSigned_dot]

/-- Unpack `x8 = pack u` into `x9 = word u.x`, `x8 = word u.y` (insns 33..35, 3 steps, 3 cycles). -/
def unpackExec (s : State) : State :=
  let s := execInstrBr s (.ADDIW .x9 .x8 0)
  let s := execInstrBr s (.SUB .x8 .x8 .x9)
  let s := execInstrBr s (.SRAI .x8 .x8 32)
  s

theorem unpackRuns (s : State) (regions : MemoryRegions) (pc : s.pc = 0x1084) :
    GuardedRuns regions image s (unpackExec s) 3 3 := by
  let s1 := execInstrBr s (.ADDIW .x9 .x8 0)
  have h1 := step_33 s regions pc
  have pc1 : s1.pc = 0x1088 := by change s.pc + 4 = _; rw [pc]; rfl
  let s2 := execInstrBr s1 (.SUB .x8 .x8 .x9)
  have h2 := step_34 s1 regions pc1
  have pc2 : s2.pc = 0x108c := by change s1.pc + 4 = _; rw [pc1]; rfl
  have h3 := step_35 s2 regions pc2
  exact (h1.thenDo h2).thenDo h3

theorem unpackPreserved (s : State) : Preserved s (unpackExec s) := by
  constructor
  · funext address; simp [unpackExec, execInstrBr]
  · simp [unpackExec, execInstrBr]

theorem unpackPC (s : State) (pc : s.pc = 0x1084) : (unpackExec s).pc = 0x1090 := by
  simp [unpackExec, execInstrBr, MachineState.setPC, pc]

theorem unpackRegs (s : State) (u : Vec)
    (hu : s.getReg .x8 = pack u) (hx : |u.x| < 2 ^ 18) (hy : |u.y| < 2 ^ 18) :
    (unpackExec s).getReg .x9 = word u.x ∧ (unpackExec s).getReg .x8 = word u.y := by
  have haddiw := word_addiw0_pack u.x u.y hx
  have hsrai : BitVec.sshiftRight (word (4294967296 * u.y)) 32 = word u.y :=
    word_srai_shift32 u.y hy
  have hsub : pack u - word u.x = word (2 ^ 32 * u.y) := by
    unfold pack; simp only [word_sub]; congr 1; ring
  constructor
  · simp [unpackExec, execInstrBr, hu, haddiw]
  · simp [unpackExec, execInstrBr, hu, haddiw, hsub, hsrai]

/-- Full loop refinement (rotated bottom-tested loop, zero in-loop `JAL`):
    each nonterminal iteration costs at most 26 cycles, and the terminal iteration costs
    at most 22 cycles (falls through directly to `EXIT` at `0x1084`), giving
    `cycles + 4 ≤ 26 * iters fuel pair`. -/
theorem loop (fuel : Nat) (pair : Pair) (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1048) (regs : Registers pair s)
    (nonzero : det pair ≠ 0) (bounded : Bounded pair) (enough : measure pair ≤ fuel) :
    ∃ t steps cycles, GuardedRuns regions image s t steps cycles ∧
      steps ≤ cycles ∧ cycles + 4 ≤ 26 * iters fuel pair ∧
      t.pc = 0x1084 ∧ Registers (runFuel fuel pair) t ∧ Preserved s t := by
  induction fuel generalizing pair s with
  | zero =>
    have pos := norm_pos pair nonzero
    unfold Gauss.measure at enough
    omega
  | succ fuel ih =>
    let r := reduceSigned pair
    have rnz : det r ≠ 0 := by simpa only [r, reduceSigned_det] using nonzero
    have rbound : Bounded r := reduceSigned_bounded pair nonzero bounded
    obtain ⟨a, astep, acyc, arun, acost, amax, apc, aregs, apres⟩ :=
      reduceBlock s regions pair pc regs nonzero bounded
    let n := normVExec a
    have nrun := normVRuns a regions apc
    have npc : n.pc = 0x1080 := normVPC a apc
    have npres := normVPreserved a
    have rcoords := coordinate_bounds r rbound
    have rnorms := norm_bounds r rbound
    have n_x6 : n.getReg .x6 = word (norm r.v) :=
      normV_x6 a r.v aregs.pv rcoords.2.2.1 rcoords.2.2.2
    have n_regs : Registers r n := by
      constructor <;> simp [n, normVExec, execInstrBr, r, aregs.pu, aregs.pv, aregs.nu, aregs.dt]
    have hult : BitVec.ult (n.getReg .x6) (n.getReg .x5) = decide (norm r.v < norm r.u) := by
      rw [n_x6, n_regs.nu]
      exact ult_words _ _ rnorms.2.2.1 rnorms.2.2.2 rnorms.1 rnorms.2.1
    let b := execInstrBr n (.BLTU .x6 .x5 (-72))
    have brun := step_32 n regions npc
    have bpres : Preserved n b := by
      constructor
      · funext address; simp [b]
      · simp [b]
    have b_regs : Registers r b := by
      constructor <;> simp [b, n_regs.pu, n_regs.pv, n_regs.nu, n_regs.dt]
    have b_x6 : b.getReg .x6 = word (norm r.v) := by simpa [b] using n_x6
    have stepRun := (arun.thenDo nrun).thenDo brun
    have stepPres := (apres.trans npres).trans bpres
    by_cases done : norm pair.u ≤ norm r.v
    · have hcmp : ¬norm r.v < norm r.u := by change ¬norm r.v < norm pair.u; omega
      have bpc : b.pc = 0x1084 := by
        simp [b, execInstrBr, hult, hcmp, npc, MachineState.setPC]
      refine ⟨b, astep + 5 + 1, acyc + 7 + 1, stepRun, by omega, ?_, bpc, ?_, stepPres⟩
      · simpa only [iters, show reduceSigned pair = r from rfl, ite_eq_left done] using
          (show acyc + 7 + 1 + 4 ≤ 26 * 1 by omega)
      · simpa only [runFuel, show reduceSigned pair = r from rfl, ite_eq_left done] using b_regs
    · have hcmp : norm r.v < norm r.u := by change norm r.v < norm pair.u; omega
      have bpc : b.pc = 0x1038 := by
        simp [b, execInstrBr, hult, hcmp, npc, MachineState.setPC]; rfl
      let c := swapExec b
      have crun := swapRuns b regions bpc
      have cpc : c.pc = 0x1048 := swapPC b bpc
      have cpres := swapPreserved b
      have cregs : Registers (swap r) c := by
        constructor
        · simp [c, swapExec, execInstrBr, signExtend12, b_regs.pv, swap]
        · simp [c, swapExec, execInstrBr, signExtend12, b_regs.pu, swap]
        · simp [c, swapExec, execInstrBr, signExtend12, b_x6, swap]
        · simp [c, swapExec, execInstrBr, signExtend12, b_regs.dt, dot_swap]
      have snz : det (swap r) ≠ 0 := by rw [det_swap]; omega
      have sbound : Bounded (swap r) := swap_bounded r rbound
      have spos : 0 < norm (swap r).u := norm_pos (swap r) snz
      have hmeas : measure (swap r) ≤ fuel := by
        unfold Gauss.measure at enough ⊢
        change (norm r.v).toNat ≤ fuel
        have : 0 < norm r.v := spos
        omega
      obtain ⟨t, tstep, tcyc, trun, tcost, tmax, tpc, tregs, tpres⟩ :=
        ih (swap r) c cpc cregs snz sbound hmeas
      refine ⟨t, ((astep + 5 + 1) + 4) + tstep, ((acyc + 7 + 1) + 4) + tcyc,
        (stepRun.thenDo crun).thenDo trun, by omega, ?_, tpc, ?_,
        (stepPres.trans cpres).trans tpres⟩
      · simp only [iters, show reduceSigned pair = r from rfl, ite_eq_right done]
        omega
      · simpa only [runFuel, show reduceSigned pair = r from rfl, ite_eq_right done] using tregs

end HermiteSVP.GaussMachine
