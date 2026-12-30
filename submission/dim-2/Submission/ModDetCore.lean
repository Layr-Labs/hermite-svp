import DeterministicCertificate
import InputLayout
import RiscvCandidate.Execution
import Submission.ModDetMath

/-!
# `ModDetCore` — RV64IM image, bitvec helpers, shared 20-cycle SWAR Gauss loop, and Branch 1 (`D > 287`)

Adapts `pnguyen2026`'s 2×-unrolled SWAR Gauss loop (20 cycles/pass) with a determinant
computation and 3-instruction range test (`|det| ≤ 287`) at entry that splits into:
- Branch 1 (`|det| > 287`, PCs `12..24`): `14 + 19 + 240 + 6 + 1 = 280` cycles (`k = 10`).
- Branch 2 (`1 ≤ |det| ≤ 287`, PCs `61..134`): proved in `Submission.ModDetSmallD`
  (`14 + 265 + 1 = 280` cycles).
- Both output paths unpack the packed register directly (`B` at PCs `53..59`, `A` at PCs
  `135..141`) and include the final `ecall`.
-/

namespace HermiteSVP.ModDet2
set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Riscv RiscvCandidate RiscvZkvm.Rv64

def spaceBound : Nat := 7104
def gammaNum : Nat := 151232273264067
def gammaDen : Nat := 140737488355328

def image : Image := ⟨[
  0x00100293,  --   0: addi (5, 0, 1)
  0x00853983,  --   1: ld (19, 10, 8)
  0x0c560e63,  --   2: beq (12, 5, 220)
  0x01853903,  --   3: ld (18, 10, 24)
  0x01053a03,  --   4: ld (20, 10, 16)
  0x02053a83,  --   5: ld (21, 10, 32)
  0x03598e33,  --   6: mul (28, 19, 21)
  0x032a0eb3,  --   7: mul (29, 20, 18)
  0x41de0e33,  --   8: sub (28, 28, 29)
  0x11fe0e93,  --   9: addi (29, 28, 287)
  0x23febf13,  --  10: sltiu (30, 29, 575)
  0x0c0f1463,  --  11: bne (30, 0, 200)
  0x03398b33,  --  12: mul (22, 19, 19)
  0x03290bb3,  --  13: mul (23, 18, 18)
  0x017b0b33,  --  14: add (22, 22, 23)
  0x034a0bb3,  --  15: mul (23, 20, 20)
  0x035a8c33,  --  16: mul (24, 21, 21)
  0x018b8bb3,  --  17: add (23, 23, 24)
  0x03498c33,  --  18: mul (24, 19, 20)
  0x03590cb3,  --  19: mul (25, 18, 21)
  0x019c0c33,  --  20: add (24, 24, 25)
  0x02091913,  --  21: slli (18, 18, 32)
  0x01390933,  --  22: add (18, 18, 19)
  0x020a9a93,  --  23: slli (21, 21, 32)
  0x015a0a33,  --  24: add (20, 20, 21)
  0x000c5663,  --  25: bge (24, 0, 12)  [bodyA]
  0x41800c33,  --  26: sub (24, 0, 24)
  0x41400a33,  --  27: sub (20, 0, 20)
  0x001b5d13,  --  28: srli (26, 22, 1)  [bodyA_pos]
  0x01ac0d33,  --  29: add (26, 24, 26)
  0x036d5d33,  --  30: divu (26, 26, 22)
  0x036d0db3,  --  31: mul (27, 26, 22)
  0x41bc0cb3,  --  32: sub (25, 24, 27)
  0x019c0db3,  --  33: add (27, 24, 25)
  0x03bd0db3,  --  34: mul (27, 26, 27)
  0x41bb8bb3,  --  35: sub (23, 23, 27)
  0x196bd663,  --  36: bge (23, 22, 396)
  0x032d0db3,  --  37: mul (27, 26, 18)
  0x41ba0a33,  --  38: sub (20, 20, 27)
  0x000cd663,  --  39: bge (25, 0, 12)  [bodyB]
  0x41900cb3,  --  40: sub (25, 0, 25)
  0x41200933,  --  41: sub (18, 0, 18)
  0x001bdd13,  --  42: srli (26, 23, 1)  [bodyB_pos]
  0x01ac8d33,  --  43: add (26, 25, 26)
  0x037d5d33,  --  44: divu (26, 26, 23)
  0x037d0db3,  --  45: mul (27, 26, 23)
  0x41bc8c33,  --  46: sub (24, 25, 27)
  0x018c8db3,  --  47: add (27, 25, 24)
  0x03bd0db3,  --  48: mul (27, 26, 27)
  0x41bb0b33,  --  49: sub (22, 22, 27)
  0x034d0db3,  --  50: mul (27, 26, 20)
  0x41b90933,  --  51: sub (18, 18, 27)
  0xf97b4ae3,  --  52: blt (22, 23, -108)
  0x000a099b,  --  53: addiw (19, 20, 0)  [out_unpackB]
  0x413a0933,  --  54: sub (18, 20, 19)
  0x42095a13,  --  55: srai (20, 18, 32)
  0x0145b423,  --  56: sd (11, 20, 8)  [store_k2]
  0x0135b023,  --  57: sd (11, 19, 0)  [store_k1]
  0x00000513,  --  58: addi (10, 0, 0)
  0x00000073,  --  59: ecall ()
  0x00000073,  --  60: ecall ()  [unreachable]
  0x000e5463,  --  61: bge (28, 0, 8)  [small_D]
  0x41c00e33,  --  62: sub (28, 0, 28)
  0x03c96933,  --  63: rem (18, 18, 28)  [D_pos]
  0x03caeab3,  --  64: rem (21, 21, 28)
  0x03c9e9b3,  --  65: rem (19, 19, 28)
  0x03ca6a33,  --  66: rem (20, 20, 28)
  0x001e5e93,  --  67: srli (29, 28, 1)
  0x00095463,  --  68: bge (18, 0, 8)
  0x01c90933,  --  69: add (18, 18, 28)
  0x012ed663,  --  70: bge (29, 18, 12)  [c_nn]
  0x412e0933,  --  71: sub (18, 28, 18)
  0x413009b3,  --  72: sub (19, 0, 19)
  0x000ad463,  --  73: bge (21, 0, 8)  [c_ok]
  0x01ca8ab3,  --  74: add (21, 21, 28)
  0x015ed663,  --  75: bge (29, 21, 12)  [d_nn]
  0x415e0ab3,  --  76: sub (21, 28, 21)
  0x41400a33,  --  77: sub (20, 0, 20)
  0x032ace63,  --  78: blt (21, 18, 60)  [d_ok]
  0x0c0a8a63,  --  79: beq (21, 0, 212)
  0x06090263,  --  80: beq (18, 0, 100)
  0x00195d13,  --  81: srli (26, 18, 1)  [euc1]
  0x01aa8d33,  --  82: add (26, 21, 26)
  0x032d5d33,  --  83: divu (26, 26, 18)
  0x032d0db3,  --  84: mul (27, 26, 18)
  0x41ba8ab3,  --  85: sub (21, 21, 27)
  0x033d0db3,  --  86: mul (27, 26, 19)
  0x41ba0a33,  --  87: sub (20, 20, 27)
  0x000ad663,  --  88: bge (21, 0, 12)
  0x41500ab3,  --  89: sub (21, 0, 21)
  0x41400a33,  --  90: sub (20, 0, 20)
  0x000a9663,  --  91: bne (21, 0, 12)  [euc1_nn]
  0x03c0006f,  --  92: jal (0, 60)
  0x020a8c63,  --  93: beq (21, 0, 56)  [enter_A2]
  0x001add13,  --  94: srli (26, 21, 1)  [euc2]
  0x01a90d33,  --  95: add (26, 18, 26)
  0x035d5d33,  --  96: divu (26, 26, 21)
  0x035d0db3,  --  97: mul (27, 26, 21)
  0x41b90933,  --  98: sub (18, 18, 27)
  0x034d0db3,  --  99: mul (27, 26, 20)
  0x41b989b3,  -- 100: sub (19, 19, 27)
  0x00095663,  -- 101: bge (18, 0, 12)
  0x41200933,  -- 102: sub (18, 0, 18)
  0x413009b3,  -- 103: sub (19, 0, 19)
  0xfa0912e3,  -- 104: bne (18, 0, -92)  [euc2_nn]
  0x000a0993,  -- 105: addi (19, 20, 0)  [done_euc_in_bd]
  0x000a8913,  -- 106: addi (18, 21, 0)
  0x000f0a63,  -- 107: beq (30, 0, 20)  [done_euc]
  0x00000f13,  -- 108: addi (30, 0, 0)
  0x00000a13,  -- 109: addi (20, 0, 0)
  0x000e0a93,  -- 110: addi (21, 28, 0)
  0xf89ff06f,  -- 111: jal (0, -120)
  0x032e5a33,  -- 112: divu (20, 28, 18)  [hnf_start]
  0x0349e9b3,  -- 113: rem (19, 19, 20)
  0x001a5e93,  -- 114: srli (29, 20, 1)
  0x0009da63,  -- 115: bge (19, 0, 20)
  0x41300d33,  -- 116: sub (26, 0, 19)
  0x01aeda63,  -- 117: bge (29, 26, 20)
  0x014989b3,  -- 118: add (19, 19, 20)
  0x00c0006f,  -- 119: jal (0, 12)
  0x013ed463,  -- 120: bge (29, 19, 8)  [r_pos]
  0x414989b3,  -- 121: sub (19, 19, 20)
  0x03398b33,  -- 122: mul (22, 19, 19)  [r_ok]
  0x03290bb3,  -- 123: mul (23, 18, 18)
  0x017b0b33,  -- 124: add (22, 22, 23)
  0x034a0bb3,  -- 125: mul (23, 20, 20)
  0x03498c33,  -- 126: mul (24, 19, 20)
  0x02091913,  -- 127: slli (18, 18, 32)
  0x01390933,  -- 128: add (18, 18, 19)
  0xe76bd0e3,  -- 129: bge (23, 22, -416)
  0x000c0c93,  -- 130: addi (25, 24, 0)
  0xe91ff06f,  -- 131: jal (0, -368)
  0x00100993,  -- 132: addi (19, 0, 1)  [out_1_0]
  0x00000a13,  -- 133: addi (20, 0, 0)
  0xec9ff06f,  -- 134: jal (0, -312)  [to shared stores at PC 56]
  0x0009099b,  -- 135: addiw (19, 18, 0)  [out_unpackA]
  0x41390a33,  -- 136: sub (20, 18, 19)
  0x420a5a13,  -- 137: srai (20, 20, 32)
  0x0145b423,  -- 138: sd (11, 20, 8)
  0x0135b023,  -- 139: sd (11, 19, 0)
  0x00000513,  -- 140: addi (10, 0, 0)
  0x00000073   -- 141: ecall ()
], []⟩

abbrev word := BitVec.ofInt 64
def pcWord (i : Nat) : Word := BitVec.ofNat 64 (4096 + 4 * i)
def cap : Int := 34359738368
def Fit (x : Int) : Prop := -(2 ^ 63 : Int) ≤ x ∧ x < 2 ^ 63

theorem wfit {x : Int} (h : Fit x) : (word x).toInt = x :=
  BitVec.toInt_ofInt_eq_self (by decide) h.1 h.2

@[simp] theorem wadd (a b : Int) : word a + word b = word (a + b) :=
  (BitVec.ofInt_add a b).symm
@[simp] theorem wmul (a b : Int) : word a * word b = word (a * b) :=
  (BitVec.ofInt_mul a b).symm
@[simp] theorem wneg (a : Int) : -word a = word (-a) :=
  BitVec.ofInt_neg.symm
@[simp] theorem wsub (a b : Int) : word a - word b = word (a - b) := by
  rw [BitVec.sub_eq_add_neg, wneg, wadd, sub_eq_add_neg]

theorem wcmp {a b : Int} (ha : Fit a) (hb : Fit b) :
    BitVec.slt (word a) (word b) = decide (a < b) := by
  rw [BitVec.slt_eq_decide, wfit ha, wfit hb]

theorem wnat {a : Int} (h : 0 ≤ a) (h' : a < 2 ^ 64) :
    (word a).toNat = a.toNat := by
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt h (by exact_mod_cast h')]

theorem weq_zero_iff {a : Int} (ha : Fit a) : word a = 0#64 ↔ a = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toInt h
    rw [wfit ha] at this
    simpa using this
  · intro h; subst h; rfl

theorem wdiv {a b : Int} (ha : 0 ≤ a) (hb : 0 < b)
    (ha' : a < 2 ^ 64) (hb' : b < 2 ^ 64) : rv64_divu (word a) (word b) = word (a / b) := by
  have hne : word b ≠ 0 := by
    intro he
    have := congrArg BitVec.toNat he
    rw [wnat hb.le hb'] at this
    change b.toNat = 0 at this
    omega
  simp only [rv64_divu, beq_iff_eq]
  rw [if_neg (show word b ≠ 0#64 from hne)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, wnat ha ha', wnat hb.le hb',
    wnat (Int.ediv_nonneg ha hb.le) (lt_of_le_of_lt (Int.ediv_le_self b ha) ha')]
  apply Int.ofNat.inj
  change ((a.toNat / b.toNat : Nat) : Int) = ((a / b).toNat : Int)
  rw [Int.natCast_ediv, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb.le,
    Int.toNat_of_nonneg (Int.ediv_nonneg ha hb.le)]

theorem wrem {a b : Int} (ha : Fit a) (hb0 : 0 < b) (hb : b < 2 ^ 63) :
    rv64_rem (word a) (word b) = word (a.tmod b) := by
  have hbfit : Fit b := ⟨by omega, hb⟩
  have hne : word b ≠ 0#64 := by
    intro he; have := (weq_zero_iff hbfit).mp he; omega
  simp only [rv64_rem, beq_iff_eq, hne, ↓reduceIte]
  apply BitVec.eq_of_toInt_eq
  have hmod_rng : -b < a.tmod b ∧ a.tmod b < b := by
    rw [Int.tmod_eq_emod]
    have h1 := Int.emod_nonneg a (by omega : b ≠ 0)
    have h2 := Int.emod_lt_of_pos a hb0
    split <;> omega
  have hmod_fit : Fit (a.tmod b) := by unfold Fit; omega
  rw [BitVec.toInt_srem, wfit ha, wfit hbfit, wfit hmod_fit]

theorem wsltiu_det_range {d : Int} (hd : -(2 ^ 40 : Int) ≤ d ∧ d < 2 ^ 40) :
    BitVec.ult (word (d + 287)) (signExtend12 575) = decide (|d| ≤ 287) := by
  have h575 : (signExtend12 575 : Word).toNat = 575 := by decide
  rw [BitVec.ult_eq_decide, h575]
  by_cases h : |d| ≤ 287
  · have hnn : 0 ≤ d + 287 := by have := abs_le.mp h; omega
    have hlt : d + 287 < 575 := by have := abs_le.mp h; omega
    rw [wnat hnn (by omega)]
    have : (d + 287).toNat < 575 := by omega
    simp [h, this]
  · have hcases : d + 287 < 0 ∨ 575 ≤ d + 287 := by
      rcases le_or_gt 0 d with h0 | h0
      · rw [abs_of_nonneg h0] at h; omega
      · rw [abs_of_neg h0] at h; omega
    rcases hcases with hneg | hbig
    · have hnat : (word (d + 287)).toNat = (d + 287 + 2 ^ 64).toNat := by
        rw [BitVec.toNat_ofInt]
        norm_num at hd ⊢
        omega
      rw [hnat]
      have hge : ¬ (d + 287 + 2 ^ 64).toNat < 575 := by norm_num at hd; omega
      simp only [h, hge, decide_false]
    · rw [wnat (by omega) (by omega)]
      have : ¬ (d + 287).toNat < 575 := by omega
      simp [h, this]

theorem wshiftHalf {x : Int} (hx : 0 ≤ x) (hb : x < 2 ^ 64) :
    word x >>> (1 : Nat) = word (x / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, wnat hx hb,
    wnat (by omega : 0 ≤ x / 2) (by omega : x / 2 < 2 ^ 64)]
  apply Int.ofNat.inj
  change ((x.toNat / 2 : Nat) : Int) = ((x / 2).toNat : Int)
  rw [Int.natCast_ediv, Int.toNat_of_nonneg hx, Int.toNat_of_nonneg (by omega : 0 ≤ x / 2)]
  rfl

theorem norm_fit {u : V} (hu : norm u ≤ cap) : Fit (norm u) := by
  have := norm_nonneg u; unfold Fit cap at *; omega

theorem dot_fit {u v : V} (hu : norm u ≤ cap) (hv : norm v ≤ cap) : Fit (dot u v) := by
  have := dot_bound u v
  have h0 := le_abs_self (dot u v)
  have h1 := neg_le_abs (dot u v)
  unfold Fit cap at *; omega

theorem quotient_half {u v : V} (hn : 0 < norm u) (hd : 0 ≤ dot u v) :
    (dot u v + norm u / 2) / norm u = quotient u v := by
  let q := quotient u v
  obtain ⟨_, h1, h2⟩ := quotient_spec hn hd
  change 2 * q * norm u ≤ 2 * dot u v + norm u at h1
  change 2 * dot u v + norm u < 2 * (q + 1) * norm u at h2
  rw [show 2 * q * norm u = 2 * (q * norm u) by ring] at h1
  rw [show 2 * (q + 1) * norm u = 2 * (q * norm u) + 2 * norm u by ring] at h2
  have hlo : q * norm u ≤ dot u v + norm u / 2 := by omega
  have hhi : dot u v + norm u / 2 < q * norm u + norm u := by omega
  apply ((Int.ediv_emod_unique (r := dot u v + norm u / 2 - q * norm u) hn).2 ?_).1
  exact ⟨by ring, by omega, by omega⟩

theorem halfDivWord {u v : V} (hu : norm u ≤ cap) (hv : norm v ≤ cap)
    (hn : 0 < norm u) (hd : 0 ≤ dot u v) :
    rv64_divu (word (dot u v + norm u / 2)) (word (norm u)) = word (quotient u v) := by
  have db := dot_bound u v
  rw [abs_of_nonneg hd] at db
  rw [wdiv (by omega) hn (by unfold cap at *; omega) (by unfold cap at *; omega),
    quotient_half hn hd]

def pack (u : V) : Int := u.1 + 4294967296 * u.2

theorem pack_neg (u : V) : pack (neg u) = -pack u := by
  unfold pack neg; dsimp; ring

theorem pack_red (u v : V) (q : Int) : pack (red u v q) = pack v - q * pack u := by
  unfold pack red; dsimp; ring

theorem wordShiftLeft32 (x : Int) : word x <<< (32 : Nat) = word (4294967296 * x) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 32 = word 4294967296 by decide,
    ← BitVec.ofInt_mul]
  congr 1; ring

theorem fit32_of_square {x : Int} (h : x ^ 2 ≤ cap) : -(2 ^ 31 : Int) ≤ x ∧ x < 2 ^ 31 := by
  unfold cap at h
  constructor
  · by_contra hn
    have hh := mul_nonneg (show 0 ≤ -x - 2147483648 by omega) (show 0 ≤ -x + 2147483648 by omega)
    nlinarith
  · by_contra hn
    have hh := mul_nonneg (show 0 ≤ x - 2147483648 by omega) (show 0 ≤ x + 2147483648 by omega)
    nlinarith

theorem coord_fit32 {u : V} (h : norm u ≤ cap) :
    (-(2 ^ 31 : Int) ≤ u.1 ∧ u.1 < 2 ^ 31) ∧ (-(2 ^ 31 : Int) ≤ u.2 ∧ u.2 < 2 ^ 31) := by
  unfold norm at h
  exact ⟨fit32_of_square (by nlinarith [sq_nonneg u.2]),
    fit32_of_square (by nlinarith [sq_nonneg u.1])⟩

theorem unpackLow (u : V) (h : norm u ≤ cap) :
    ((word (pack u)).truncate 32).signExtend 64 = word u.1 := by
  obtain ⟨hx, _⟩ := coord_fit32 h
  have eq : (word (pack u)).truncate 32 = BitVec.ofInt 32 u.1 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofInt, pack]
    norm_num
    omega
  rw [eq]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt_eq_self (by decide) hx.1 hx.2,
    wfit (by unfold Fit; omega)]

theorem unpackHigh (u : V) (h : norm u ≤ cap) :
    (word (pack u - u.1)).sshiftRight 32 = word u.2 := by
  obtain ⟨_, hy⟩ := coord_fit32 h
  have f : Fit (pack u - u.1) := by unfold Fit pack; omega
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, wfit f, Int.shiftRight_eq_div_pow,
    wfit (by unfold Fit; omega)]
  unfold pack
  norm_num

/-! ## Machine execution infrastructure -/

attribute [simp] MachineState.getReg_setReg_eq MachineState.getReg_setReg_ne

@[simp] theorem getReg_setMem (s : State) (a v : Word) (r : Reg) : (s.setMem a v).getReg r = s.getReg r := rfl
@[simp] theorem zeroReg (s : State) : s.getReg .x0 = 0 := rfl
@[simp] theorem pc_setPC (s : State) (pc : Word) : (s.setPC pc).pc = pc := rfl

def GuardedRuns (regions : MemoryRegions) (img : Image) (start finish : State)
    (steps cycles : Nat) : Prop :=
  ∀ fuel, execute img (steps + fuel) start (some regions) =
    (execute img fuel finish (some regions)).charge cycles

theorem charge_add (r : Execution) (a b : Nat) :
    (r.charge b).charge a = r.charge (a + b) := by
  cases r; simp [Execution.charge, Nat.add_assoc]

theorem GuardedRuns.thenDo {regions : MemoryRegions} {img : Image} {start middle finish : State}
    {s1 c1 s2 c2 : Nat}
    (first : GuardedRuns regions img start middle s1 c1)
    (second : GuardedRuns regions img middle finish s2 c2) :
    GuardedRuns regions img start finish (s1 + s2) (c1 + c2) := by
  intro fuel
  rw [Nat.add_assoc, first, second, charge_add]

theorem execute_allowed_step (regions : MemoryRegions) (img : Image) (instruction : Instruction)
    (state next : State) (fuel : Nat)
    (fetched : fetch img state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) img state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    execute img (fuel + 1) state (some regions) =
      (execute img fuel next (some regions)).charge (instructionCycles instruction) := by
  cases instruction with
  | base instruction => cases instruction <;> simp_all [execute, ordinaryStep]
  | word op rd rs1 rs2 => simp only [execute, fetched, stepped]
  | sraiw rd rs shift => simp only [execute, fetched, stepped]

theorem GuardedRuns.ordinary {regions : MemoryRegions} {img : Image} {instruction : Instruction}
    {state next : State}
    (fetched : fetch img state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) img state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    GuardedRuns regions img state next 1 (instructionCycles instruction) := by
  intro fuel
  rw [Nat.add_comm 1 fuel]
  exact execute_allowed_step regions img instruction state next fuel fetched allowed stepped

theorem execute_guarded_halt_success (regions : MemoryRegions) (img : Image) (state : State) (fuel : Nat)
    (fetched : fetch img state = some (.base .ECALL))
    (halt : state.getReg .x5 = 1) (status : state.getReg .x10 = 0) :
    execute img (fuel + 1) state (some regions) =
      { exit := .success, state := state, cycles := 1 } := by
  simp [execute, fetched, halt, status]

theorem GuardedRuns.halt_success {regions : MemoryRegions} {img : Image} {start finish : State}
    {steps cycles : Nat} (run : GuardedRuns regions img start finish steps cycles)
    (fetched : fetch img finish = some (.base .ECALL))
    (halt : finish.getReg .x5 = 1) (status : finish.getReg .x10 = 0)
    (extra : Nat) :
    execute img (steps + (extra + 1)) start (some regions) =
      { exit := .success, state := finish, cycles := cycles + 1 } := by
  rw [run, execute_guarded_halt_success regions img finish extra fetched halt status]
  rfl

def BRun (regions : MemoryRegions) (img : Image) (s t : State) (budget : Nat) : Prop :=
  ∃ steps cycles : Nat, steps ≤ cycles ∧ cycles ≤ budget ∧ GuardedRuns regions img s t steps cycles

theorem BRun.refl {regions : MemoryRegions} {img : Image} (s : State) :
    BRun regions img s s 0 :=
  ⟨0, 0, le_rfl, le_rfl, fun fuel => by cases h : execute img fuel s (some regions); simp [Execution.charge, h]⟩

theorem BRun.thenDo {regions : MemoryRegions} {img : Image} {s t u : State}
    {a b : Nat} (h : BRun regions img s t a) (h' : BRun regions img t u b) :
    BRun regions img s u (a + b) := by
  obtain ⟨i, c, hi, hc, h⟩ := h
  obtain ⟨j, d, hj, hd, h'⟩ := h'
  exact ⟨i + j, c + d, by omega, by omega, h.thenDo h'⟩

theorem BRun.mono {regions : MemoryRegions} {img : Image} {s t : State}
    {a b : Nat} (h : BRun regions img s t a) (hab : a ≤ b) : BRun regions img s t b := by
  obtain ⟨i, c, hi, hc, h⟩ := h
  exact ⟨i, c, hi, by omega, h⟩

theorem oneStep {regions : MemoryRegions} {s : State} (i : Nat) (op : Instr)
    (pc : s.pc = pcWord i) (dec : (image.code[i]?).bind decodeInstruction = some (.base op))
    (allowed : instructionMemoryAllowed (some regions) image s (.base op) = true)
    (valid : ordinaryStep s (.base op) = some (execInstrBr s op)) :
    BRun regions image s (execInstrBr s op) (instructionCycles (.base op)) := by
  have bound : i < 2 ^ 40 := by
    have h : i < image.code.length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at dec
      contradiction
    change i < 142 at h
    omega
  refine ⟨1, instructionCycles (.base op), ?_, le_rfl, ?_⟩
  · cases op <;> simp [instructionCycles]
  · exact GuardedRuns.ordinary (fetch_of_code image s i (.base op) bound pc dec) allowed valid

theorem loadStep {regions : MemoryRegions} {s : State} (i : Nat) (rd base : Reg)
    (off : BitVec 12) (addr : Word)
    (pc : s.pc = pcWord i)
    (decoded : (image.code[i]?).bind decodeInstruction = some (.base (.LD rd base off)))
    (address : s.getReg base + signExtend12 off = addr)
    (allowed : regions.permits image addr.toNat 8 false = true)
    (valid : accessValid addr 8 = true) :
    BRun regions image s (execInstrBr s (.LD rd base off)) 1 := by
  apply oneStep i (.LD rd base off) pc decoded
  · change regions.permits image (s.getReg base + signExtend12 off).toNat 8 false = true
    rw [address]; exact allowed
  · change (if accessValid (s.getReg base + signExtend12 off) 8 then
        some (execInstrBr s (.LD rd base off)) else none) = _
    rw [address, valid]; rfl

theorem storeStep {regions : MemoryRegions} {s : State} (i : Nat) (base rs : Reg)
    (off : BitVec 12) (addr : Word)
    (pc : s.pc = pcWord i)
    (decoded : (image.code[i]?).bind decodeInstruction = some (.base (.SD base rs off)))
    (address : s.getReg base + signExtend12 off = addr)
    (allowed : regions.permits image addr.toNat 8 true = true)
    (valid : accessValid addr 8 = true) :
    BRun regions image s (execInstrBr s (.SD base rs off)) 1 := by
  apply oneStep i (.SD base rs off) pc decoded
  · change regions.permits image (s.getReg base + signExtend12 off).toNat 8 true = true
    rw [address]; exact allowed
  · change (if accessValid (s.getReg base + signExtend12 off) 8 then
        some (execInstrBr s (.SD base rs off)) else none) = _
    rw [address, valid]; rfl

theorem finishRun {regions : MemoryRegions} {s t : State} {budget W : Nat}
    (run : BRun regions image s t budget) (hw : budget + 1 ≤ W)
    (pc : t.pc = pcWord 59 ∨ t.pc = pcWord 141)
    (halt : t.getReg .x5 = 1) (status : t.getReg .x10 = 0) :
    ∃ c ≤ W, execute image W s (some regions) = ⟨.success, t, c⟩ := by
  obtain ⟨steps, cycles, hs, hc, trace⟩ := run
  rcases pc with hpc | hpc
  · have hh := trace.halt_success (fetch_of_code image t 59 (.base .ECALL) (by decide) hpc rfl)
      halt status (W - steps - 1)
    rw [show steps + (W - steps - 1 + 1) = W by omega] at hh
    exact ⟨cycles + 1, by omega, hh⟩
  · have hh := trace.halt_success (fetch_of_code image t 141 (.base .ECALL) (by decide) hpc rfl)
      halt status (W - steps - 1)
    rw [show steps + (W - steps - 1 + 1) = W by omega] at hh
    exact ⟨cycles + 1, by omega, hh⟩

abbrev regions2 := dimensionRegions 2 2 image spaceBound gammaNum gammaDen
def regions1 (p : Nat) := dimensionRegions p 1 image spaceBound gammaNum gammaDen

/-! ## Shared 20-cycle SWAR Gauss loop (PCs `25..53`) -/

structure AtPair (s : State) (i : Nat) (u v : V) : Prop where
  pc : s.pc = pcWord i
  ux : s.getReg .x18 = word (pack u)
  vx : s.getReg .x20 = word (pack v)
  un : s.getReg .x22 = word (norm u)
  vn : s.getReg .x23 = word (norm v)
  dp : s.getReg .x24 = word (dot u v)
  dst : s.getReg .x11 = 0x200028
  flag : s.getReg .x5 = 1

structure AtPairB (s : State) (i : Nat) (u v : V) : Prop where
  pc : s.pc = pcWord i
  ux : s.getReg .x20 = word (pack u)
  vx : s.getReg .x18 = word (pack v)
  un : s.getReg .x23 = word (norm u)
  vn : s.getReg .x22 = word (norm v)
  dp : s.getReg .x25 = word (dot u v)
  dst : s.getReg .x11 = 0x200028
  flag : s.getReg .x5 = 1

structure AtOutput (s : State) (u : V) : Prop where
  pc : s.pc = pcWord 135
  ux : s.getReg .x18 = word (pack u)
  dst : s.getReg .x11 = 0x200028
  flag : s.getReg .x5 = 1

structure AtOutputB (s : State) (u : V) : Prop where
  pc : s.pc = pcWord 53
  ux : s.getReg .x20 = word (pack u)
  dst : s.getReg .x11 = 0x200028
  flag : s.getReg .x5 = 1

abbrev AtLoop (s : State) (u v : V) : Prop := AtPair s 25 u v ∨ AtPairB s 39 u v
abbrev AtOut (s : State) (u : V) : Prop := AtOutput s u ∨ AtOutputB s u

private theorem orientA {regions : MemoryRegions} {s : State} {u v : V}
    (h : AtPair s 25 u v) (hu : norm u ≤ cap) (hv : norm v ≤ cap) :
    ∃ t, BRun regions image s t 3 ∧ AtPair t 28 u (oriented u v) := by
  let s1 := execInstrBr s (.BGE .x24 .x0 12)
  have run1 : BRun regions image s s1 1 := oneStep 25 (.BGE .x24 .x0 12) h.pc rfl rfl rfl
  have cmp : BitVec.slt (s.getReg .x24) 0 = decide (dot u v < 0) := by
    rw [h.dp, ← show word 0 = 0 from rfl, wcmp (dot_fit hu hv) (by unfold Fit; decide : Fit 0)]
  by_cases negative : dot u v < 0
  · have s1eq : s1 = s.setPC (s.pc + 4) := by
      simp only [s1, execInstrBr, zeroReg, cmp, negative, decide_true, not_true_eq_false, ite_false]
    have pc1 : s1.pc = pcWord 26 := by simp [s1eq, h.pc, pcWord]
    let s2 := execInstrBr s1 (.SUB .x24 .x0 .x24)
    have run2 : BRun regions image s1 s2 1 := oneStep 26 (.SUB .x24 .x0 .x24) pc1 rfl rfl rfl
    have pc2 : s2.pc = pcWord 27 := by simp [s2, execInstrBr, pc1, pcWord]
    let s3 := execInstrBr s2 (.SUB .x20 .x0 .x20)
    have run3 : BRun regions image s2 s3 1 := oneStep 27 (.SUB .x20 .x0 .x20) pc2 rfl rfl rfl
    have pc3 : s3.pc = pcWord 28 := by simp [s3, execInstrBr, pc2, pcWord]
    have e : oriented u v = neg v := if_pos negative
    refine ⟨s3, run1.thenDo run2 |>.thenDo run3, ⟨pc3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    all_goals simp [s3, s2, s1eq, execInstrBr, e, pack_neg, pack, neg, norm, dot, pow_two,
      h.ux, h.vx, h.un, h.vn, h.dp, h.dst, h.flag] <;> try (congr 1 <;> ring)
  · have s1eq : s1 = s.setPC (s.pc + signExtend13 12) := by
      simp only [s1, execInstrBr, zeroReg, cmp, negative, decide_false, not_false_eq_true, ite_true] <;> simp
    have pc1 : s1.pc = pcWord 28 := by simp [s1eq, h.pc, pcWord, signExtend13]
    have e : oriented u v = v := if_neg negative
    refine ⟨s1, run1.mono (by decide), ⟨pc1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    all_goals simp [s1eq, execInstrBr, e, h.ux, h.vx, h.un, h.vn, h.dp, h.dst, h.flag]

set_option maxHeartbeats 1500000 in
private theorem reduceA {regions : MemoryRegions} {s : State} {u v : V}
    (h : AtPair s 28 u v) (hu : norm u ≤ cap) (hv : norm v ≤ cap)
    (hn : 0 < norm u) (hd : 0 ≤ dot u v)
    (hred : norm (red u v (quotient u v)) ≤ cap) :
    ∃ t, if norm (red u v (quotient u v)) < norm u
      then BRun regions image s t 17 ∧ AtPairB t 39 (red u v (quotient u v)) u
      else BRun regions image s t 14 ∧ AtOutput t u := by
  let w := red u v (quotient u v)
  have sh : word (norm u) >>> (1 : Nat) = word (norm u / 2) :=
    wshiftHalf hn.le (by unfold cap at hu; omega)
  have div_eq := halfDivWord hu hv hn hd
  let s1 := execInstrBr s (.SRLI .x26 .x22 1)
  have run1 : BRun regions image s s1 1 := oneStep 28 (.SRLI .x26 .x22 1) h.pc rfl rfl rfl
  have pc1 : s1.pc = pcWord 29 := by simp [s1, execInstrBr, h.pc, pcWord]
  let s2 := execInstrBr s1 (.ADD .x26 .x24 .x26)
  have run2 : BRun regions image s1 s2 1 := oneStep 29 (.ADD .x26 .x24 .x26) pc1 rfl rfl rfl
  have pc2 : s2.pc = pcWord 30 := by simp [s2, execInstrBr, pc1, pcWord]
  let s3 := execInstrBr s2 (.DIVU .x26 .x26 .x22)
  have run3 : BRun regions image s2 s3 4 := oneStep 30 (.DIVU .x26 .x26 .x22) pc2 rfl rfl rfl
  have pc3 : s3.pc = pcWord 31 := by simp [s3, execInstrBr, pc2, pcWord]
  let s4 := execInstrBr s3 (.MUL .x27 .x26 .x22)
  have run4 : BRun regions image s3 s4 2 := oneStep 31 (.MUL .x27 .x26 .x22) pc3 rfl rfl rfl
  have pc4 : s4.pc = pcWord 32 := by simp [s4, execInstrBr, pc3, pcWord]
  let s5 := execInstrBr s4 (.SUB .x25 .x24 .x27)
  have run5 : BRun regions image s4 s5 1 := oneStep 32 (.SUB .x25 .x24 .x27) pc4 rfl rfl rfl
  have pc5 : s5.pc = pcWord 33 := by simp [s5, execInstrBr, pc4, pcWord]
  let s6 := execInstrBr s5 (.ADD .x27 .x24 .x25)
  have run6 : BRun regions image s5 s6 1 := oneStep 33 (.ADD .x27 .x24 .x25) pc5 rfl rfl rfl
  have pc6 : s6.pc = pcWord 34 := by simp [s6, execInstrBr, pc5, pcWord]
  let s7 := execInstrBr s6 (.MUL .x27 .x26 .x27)
  have run7 : BRun regions image s6 s7 2 := oneStep 34 (.MUL .x27 .x26 .x27) pc6 rfl rfl rfl
  have pc7 : s7.pc = pcWord 35 := by simp [s7, execInstrBr, pc6, pcWord]
  let s8 := execInstrBr s7 (.SUB .x23 .x23 .x27)
  have run8 : BRun regions image s7 s8 1 := oneStep 35 (.SUB .x23 .x23 .x27) pc7 rfl rfl rfl
  have pc8 : s8.pc = pcWord 36 := by simp [s8, execInstrBr, pc7, pcWord]
  have qreg : s3.getReg .x26 = word (quotient u v) := by
    simp [s3, s2, s1, execInstrBr, h.un, h.dp, sh, div_eq]
  have dotreg : s8.getReg .x25 = word (dot u w) := by
    have e : dot u v - quotient u v * norm u = dot u w := by simp [w, red_dot]
    simp [s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.dp, h.un, sh, div_eq, e]
  have nwreg : s8.getReg .x23 = word (norm w) := by
    have e : norm v - quotient u v * (dot u v + (dot u v - quotient u v * norm u)) = norm w := by
      simp only [w, red_norm]; ring
    simp [s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.dp, h.un, h.vn, sh, div_eq, e]
  have nureg : s8.getReg .x22 = word (norm u) := by
    simp [s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.un]
  let s9 := execInstrBr s8 (.BGE .x23 .x22 396)
  have run9 : BRun regions image s8 s9 1 := oneStep 36 (.BGE .x23 .x22 396) pc8 rfl rfl rfl
  have runBase := run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5
    |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9
  have cmp : BitVec.slt (s8.getReg .x23) (s8.getReg .x22) = decide (norm w < norm u) := by
    rw [nwreg, nureg, wcmp (norm_fit hred) (norm_fit hu)]
  by_cases shorter : norm w < norm u
  · have s9eq : s9 = s8.setPC (s8.pc + 4) := by
      simp only [s9, execInstrBr, cmp, shorter, decide_true, not_true_eq_false, ite_false]
    have pc9 : s9.pc = pcWord 37 := by simp [s9eq, pc8, pcWord]
    let s10 := execInstrBr s9 (.MUL .x27 .x26 .x18)
    have run10 : BRun regions image s9 s10 2 := oneStep 37 (.MUL .x27 .x26 .x18) pc9 rfl rfl rfl
    have pc10 : s10.pc = pcWord 38 := by simp [s10, execInstrBr, pc9, pcWord]
    let s11 := execInstrBr s10 (.SUB .x20 .x20 .x27)
    have run11 : BRun regions image s10 s11 1 := oneStep 38 (.SUB .x20 .x20 .x27) pc10 rfl rfl rfl
    have pc11 : s11.pc = pcWord 39 := by simp [s11, execInstrBr, pc10, pcWord]
    refine ⟨s11, ?_⟩
    change if norm w < norm u then _ else _
    rw [if_pos shorter]
    refine ⟨runBase |>.thenDo run10 |>.thenDo run11, ⟨pc11, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · have e : pack v - quotient u v * pack u = pack w := (pack_red u v (quotient u v)).symm
      simp [s11, s10, s9eq, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.ux, h.vx, h.un, h.dp, sh, div_eq, e, w]
    · simp [s11, s10, s9eq, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.ux]
    · simp [s11, s10, s9eq, nwreg, execInstrBr, w]
    · simp [s11, s10, s9eq, nureg, execInstrBr]
    · simp [s11, s10, s9eq, dotreg, swap_dot, execInstrBr, w]
    · simp [s11, s10, s9eq, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.dst]
    · simp [s11, s10, s9eq, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.flag]
  · have s9eq : s9 = s8.setPC (s8.pc + signExtend13 396) := by
      simp only [s9, execInstrBr, cmp, shorter, decide_false, not_false_eq_true, ite_true] <;> simp
    have pc9 : s9.pc = pcWord 135 := by simp [s9eq, pc8, pcWord, signExtend13]
    refine ⟨s9, ?_⟩
    change if norm w < norm u then _ else _
    rw [if_neg shorter]
    refine ⟨runBase, ⟨pc9, ?_, ?_, ?_⟩⟩
    all_goals simp [s9eq, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.ux, h.dst, h.flag]

private theorem bodyA {regions : MemoryRegions} {s : State} {u v : V}
    (h : AtPair s 25 u v) (hu : norm u ≤ cap) (hv : norm v ≤ cap) (hn : 0 < norm u) :
    ∃ t, if norm (reduced u v) < norm u
      then BRun regions image s t 20 ∧ AtPairB t 39 (reduced u v) u
      else BRun regions image s t 17 ∧ AtOutput t u := by
  obtain ⟨s1, r1, h1⟩ := orientA h hu hv
  have ho_n : norm (oriented u v) ≤ cap := by rw [orient_norm]; exact hv
  have ho_d : 0 ≤ dot u (oriented u v) := by rw [orient_dot]; positivity
  have hred : norm (red u (oriented u v) (quotient u (oriented u v))) ≤ cap :=
    le_trans (reduced_norm hn) hv
  obtain ⟨s2, r2⟩ := reduceA h1 hu ho_n hn ho_d hred
  change if norm (reduced u v) < norm u then _ else _ at r2
  refine ⟨s2, ?_⟩
  by_cases shorter : norm (reduced u v) < norm u
  · rw [if_pos shorter] at r2 ⊢
    exact ⟨r1.thenDo r2.1, r2.2⟩
  · rw [if_neg shorter] at r2 ⊢
    exact ⟨r1.thenDo r2.1, r2.2⟩

private theorem orientB {regions : MemoryRegions} {s : State} {u v : V}
    (h : AtPairB s 39 u v) (hu : norm u ≤ cap) (hv : norm v ≤ cap) :
    ∃ t, BRun regions image s t 3 ∧ AtPairB t 42 u (oriented u v) := by
  let s1 := execInstrBr s (.BGE .x25 .x0 12)
  have run1 : BRun regions image s s1 1 := oneStep 39 (.BGE .x25 .x0 12) h.pc rfl rfl rfl
  have cmp : BitVec.slt (s.getReg .x25) 0 = decide (dot u v < 0) := by
    rw [h.dp, ← show word 0 = 0 from rfl, wcmp (dot_fit hu hv) (by unfold Fit; decide : Fit 0)]
  by_cases negative : dot u v < 0
  · have s1eq : s1 = s.setPC (s.pc + 4) := by
      simp only [s1, execInstrBr, zeroReg, cmp, negative, decide_true, not_true_eq_false, ite_false]
    have pc1 : s1.pc = pcWord 40 := by simp [s1eq, h.pc, pcWord]
    let s2 := execInstrBr s1 (.SUB .x25 .x0 .x25)
    have run2 : BRun regions image s1 s2 1 := oneStep 40 (.SUB .x25 .x0 .x25) pc1 rfl rfl rfl
    have pc2 : s2.pc = pcWord 41 := by simp [s2, execInstrBr, pc1, pcWord]
    let s3 := execInstrBr s2 (.SUB .x18 .x0 .x18)
    have run3 : BRun regions image s2 s3 1 := oneStep 41 (.SUB .x18 .x0 .x18) pc2 rfl rfl rfl
    have pc3 : s3.pc = pcWord 42 := by simp [s3, execInstrBr, pc2, pcWord]
    have e : oriented u v = neg v := if_pos negative
    refine ⟨s3, run1.thenDo run2 |>.thenDo run3, ⟨pc3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    all_goals simp [s3, s2, s1eq, execInstrBr, e, pack_neg, pack, neg, norm, dot, pow_two,
      h.ux, h.vx, h.un, h.vn, h.dp, h.dst, h.flag] <;> try (congr 1 <;> ring)
  · have s1eq : s1 = s.setPC (s.pc + signExtend13 12) := by
      simp only [s1, execInstrBr, zeroReg, cmp, negative, decide_false, not_false_eq_true, ite_true] <;> simp
    have pc1 : s1.pc = pcWord 42 := by simp [s1eq, h.pc, pcWord, signExtend13]
    have e : oriented u v = v := if_neg negative
    refine ⟨s1, run1.mono (by decide), ⟨pc1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    all_goals simp [s1eq, execInstrBr, e, h.ux, h.vx, h.un, h.vn, h.dp, h.dst, h.flag]

set_option maxHeartbeats 1500000 in
private theorem reduceB {regions : MemoryRegions} {s : State} {u v : V}
    (h : AtPairB s 42 u v) (hu : norm u ≤ cap) (hv : norm v ≤ cap)
    (hn : 0 < norm u) (hd : 0 ≤ dot u v)
    (hred : norm (red u v (quotient u v)) ≤ cap) :
    ∃ t, if norm (red u v (quotient u v)) < norm u
      then BRun regions image s t 17 ∧ AtPair t 25 (red u v (quotient u v)) u
      else BRun regions image s t 17 ∧ AtOutputB t u := by
  let w := red u v (quotient u v)
  have sh : word (norm u) >>> (1 : Nat) = word (norm u / 2) :=
    wshiftHalf hn.le (by unfold cap at hu; omega)
  have div_eq := halfDivWord hu hv hn hd
  let s1 := execInstrBr s (.SRLI .x26 .x23 1)
  have run1 : BRun regions image s s1 1 := oneStep 42 (.SRLI .x26 .x23 1) h.pc rfl rfl rfl
  have pc1 : s1.pc = pcWord 43 := by simp [s1, execInstrBr, h.pc, pcWord]
  let s2 := execInstrBr s1 (.ADD .x26 .x25 .x26)
  have run2 : BRun regions image s1 s2 1 := oneStep 43 (.ADD .x26 .x25 .x26) pc1 rfl rfl rfl
  have pc2 : s2.pc = pcWord 44 := by simp [s2, execInstrBr, pc1, pcWord]
  let s3 := execInstrBr s2 (.DIVU .x26 .x26 .x23)
  have run3 : BRun regions image s2 s3 4 := oneStep 44 (.DIVU .x26 .x26 .x23) pc2 rfl rfl rfl
  have pc3 : s3.pc = pcWord 45 := by simp [s3, execInstrBr, pc2, pcWord]
  let s4 := execInstrBr s3 (.MUL .x27 .x26 .x23)
  have run4 : BRun regions image s3 s4 2 := oneStep 45 (.MUL .x27 .x26 .x23) pc3 rfl rfl rfl
  have pc4 : s4.pc = pcWord 46 := by simp [s4, execInstrBr, pc3, pcWord]
  let s5 := execInstrBr s4 (.SUB .x24 .x25 .x27)
  have run5 : BRun regions image s4 s5 1 := oneStep 46 (.SUB .x24 .x25 .x27) pc4 rfl rfl rfl
  have pc5 : s5.pc = pcWord 47 := by simp [s5, execInstrBr, pc4, pcWord]
  let s6 := execInstrBr s5 (.ADD .x27 .x25 .x24)
  have run6 : BRun regions image s5 s6 1 := oneStep 47 (.ADD .x27 .x25 .x24) pc5 rfl rfl rfl
  have pc6 : s6.pc = pcWord 48 := by simp [s6, execInstrBr, pc5, pcWord]
  let s7 := execInstrBr s6 (.MUL .x27 .x26 .x27)
  have run7 : BRun regions image s6 s7 2 := oneStep 48 (.MUL .x27 .x26 .x27) pc6 rfl rfl rfl
  have pc7 : s7.pc = pcWord 49 := by simp [s7, execInstrBr, pc6, pcWord]
  let s8 := execInstrBr s7 (.SUB .x22 .x22 .x27)
  have run8 : BRun regions image s7 s8 1 := oneStep 49 (.SUB .x22 .x22 .x27) pc7 rfl rfl rfl
  have pc8 : s8.pc = pcWord 50 := by simp [s8, execInstrBr, pc7, pcWord]
  let s9 := execInstrBr s8 (.MUL .x27 .x26 .x20)
  have run9 : BRun regions image s8 s9 2 := oneStep 50 (.MUL .x27 .x26 .x20) pc8 rfl rfl rfl
  have pc9 : s9.pc = pcWord 51 := by simp [s9, execInstrBr, pc8, pcWord]
  let s10 := execInstrBr s9 (.SUB .x18 .x18 .x27)
  have run10 : BRun regions image s9 s10 1 := oneStep 51 (.SUB .x18 .x18 .x27) pc9 rfl rfl rfl
  have pc10 : s10.pc = pcWord 52 := by simp [s10, execInstrBr, pc9, pcWord]
  have qreg : s3.getReg .x26 = word (quotient u v) := by
    simp [s3, s2, s1, execInstrBr, h.un, h.dp, sh, div_eq]
  have dotreg : s10.getReg .x24 = word (dot u w) := by
    have e : dot u v - quotient u v * norm u = dot u w := by simp [w, red_dot]
    simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.dp, h.un, sh, div_eq, e]
  have nwreg : s10.getReg .x22 = word (norm w) := by
    have e : norm v - quotient u v * (dot u v + (dot u v - quotient u v * norm u)) = norm w := by
      simp only [w, red_norm]; ring
    simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.dp, h.un, h.vn, sh, div_eq, e]
  have nureg : s10.getReg .x23 = word (norm u) := by
    simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.un]
  have wpack : s10.getReg .x18 = word (pack w) := by
    have e : pack v - quotient u v * pack u = pack w := (pack_red u v (quotient u v)).symm
    simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.ux, h.vx, h.un, h.dp, sh, div_eq, e]
  let s11 := execInstrBr s10 (.BLT .x22 .x23 (-108))
  have run11 : BRun regions image s10 s11 1 := oneStep 52 (.BLT .x22 .x23 (-108)) pc10 rfl rfl rfl
  have runAll := run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5
    |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9 |>.thenDo run10 |>.thenDo run11
  have cmp : BitVec.slt (s10.getReg .x22) (s10.getReg .x23) = decide (norm w < norm u) := by
    rw [nwreg, nureg, wcmp (norm_fit hred) (norm_fit hu)]
  by_cases shorter : norm w < norm u
  · have s11eq : s11 = s10.setPC (s10.pc + signExtend13 (-108)) := by
      simp only [s11, execInstrBr, cmp, shorter, decide_true, ite_true]
    have pc11 : s11.pc = pcWord 25 := by simp [s11eq, pc10, pcWord, signExtend13]
    refine ⟨s11, ?_⟩
    change if norm w < norm u then _ else _
    rw [if_pos shorter]
    refine ⟨runAll, ⟨pc11, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp [s11eq, wpack, w]
    · simp [s11eq, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.ux]
    · simp [s11eq, nwreg, w]
    · simp [s11eq, nureg]
    · simp [s11eq, dotreg, swap_dot, w]
    · simp [s11eq, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.dst]
    · simp [s11eq, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.flag]
  · have s11eq : s11 = s10.setPC (s10.pc + 4) := by
      simp [s11, execInstrBr, cmp, shorter]
    have pc11 : s11.pc = pcWord 53 := by simp [s11eq, pc10, pcWord]
    refine ⟨s11, ?_⟩
    change if norm w < norm u then _ else _
    rw [if_neg shorter]
    refine ⟨runAll, ⟨pc11, ?_, ?_, ?_⟩⟩
    all_goals simp [s11eq, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.ux, h.dst, h.flag]

private theorem bodyB {regions : MemoryRegions} {s : State} {u v : V}
    (h : AtPairB s 39 u v) (hu : norm u ≤ cap) (hv : norm v ≤ cap) (hn : 0 < norm u) :
    ∃ t, if norm (reduced u v) < norm u
      then BRun regions image s t 20 ∧ AtPair t 25 (reduced u v) u
      else BRun regions image s t 20 ∧ AtOutputB t u := by
  obtain ⟨s1, r1, h1⟩ := orientB h hu hv
  have ho_n : norm (oriented u v) ≤ cap := by rw [orient_norm]; exact hv
  have ho_d : 0 ≤ dot u (oriented u v) := by rw [orient_dot]; positivity
  have hred : norm (red u (oriented u v) (quotient u (oriented u v))) ≤ cap :=
    le_trans (reduced_norm hn) hv
  obtain ⟨s2, r2⟩ := reduceB h1 hu ho_n hn ho_d hred
  change if norm (reduced u v) < norm u then _ else _ at r2
  refine ⟨s2, ?_⟩
  by_cases shorter : norm (reduced u v) < norm u
  · rw [if_pos shorter] at r2 ⊢
    exact ⟨r1.thenDo r2.1, r2.2⟩
  · rw [if_neg shorter] at r2 ⊢
    exact ⟨r1.thenDo r2.1, r2.2⟩

theorem iteration {regions : MemoryRegions} {s : State} {u v : V}
    (h : AtLoop s u v) (hu : norm u ≤ cap) (hv : norm v ≤ cap) (hn : 0 < norm u) :
    ∃ t, if norm (reduced u v) < norm u
      then BRun regions image s t 20 ∧ AtLoop t (reduced u v) u
      else BRun regions image s t 20 ∧ AtOut t u := by
  rcases h with h | h
  · obtain ⟨t, r⟩ := bodyA h hu hv hn
    refine ⟨t, ?_⟩
    by_cases shorter : norm (reduced u v) < norm u
    · rw [if_pos shorter] at r ⊢; exact ⟨r.1.mono (by decide), Or.inr r.2⟩
    · rw [if_neg shorter] at r ⊢; exact ⟨r.1.mono (by decide), Or.inl r.2⟩
  · obtain ⟨t, r⟩ := bodyB h hu hv hn
    refine ⟨t, ?_⟩
    by_cases shorter : norm (reduced u v) < norm u
    · rw [if_pos shorter] at r ⊢; exact ⟨r.1, Or.inl r.2⟩
    · rw [if_neg shorter] at r ⊢; exact ⟨r.1, Or.inr r.2⟩

structure Finished (a b u v : V) : Prop where
  lat : SameLat a b u v
  order : norm u ≤ norm v
  sizeReduced : 2 * |dot u v| ≤ norm u
  normBound : norm u ≤ cap

/-- Determinant-scaled `knownLoop`: uses `53·|det| ≤ 2·potential(u, v)` and `29/5` contraction! -/
theorem knownLoop {regions : MemoryRegions} (a b : V) (hdet : det a b ≠ 0)
    (k : Nat) (s : State) (u v : V) (h : AtLoop s u v)
    (lat : SameLat a b u v) (order : norm u ≤ norm v)
    (prev : 2 * |dot u v| ≤ norm v) (capv : norm v ≤ cap)
    (exp : (5 : Int) ^ k * (2 * potential u v) < 53 * |det a b| * (29 : Int) ^ k) :
    ∃ t x y, BRun regions image s t (20 * k + 20) ∧ AtOut t x ∧ Finished a b x y := by
  induction k generalizing s u v with
  | zero =>
    have hn := norm_pos (lat.nonzero hdet)
    have capu := order.trans capv
    obtain ⟨t, hnext⟩ := iteration h capu capv hn
    let w := reduced u v
    have hd := reduced_dot (v := v) hn
    change 2 * |dot u w| ≤ norm u at hd
    have newlat : SameLat a b u w := lat.updated
    by_cases shorter : norm w < norm u
    · have shr := potential_min_det hn order prev shorter
      rw [lat.det_eq] at shr
      norm_num at exp
      omega
    · change (if norm w < norm u then _ else _) at hnext
      rw [if_neg shorter] at hnext
      obtain ⟨run, hnext⟩ := hnext
      exact ⟨t, u, w, run.mono (by omega), hnext, ⟨newlat, by omega, hd, capu⟩⟩
  | succ k ih =>
    have hn := norm_pos (lat.nonzero hdet)
    have capu := order.trans capv
    obtain ⟨t, hnext⟩ := iteration h capu capv hn
    let w := reduced u v
    have hd := reduced_dot (v := v) hn
    change 2 * |dot u w| ≤ norm u at hd
    have newlat : SameLat a b u w := lat.updated
    have hw := norm_pos (newlat.swapped.nonzero hdet)
    by_cases shorter : norm w < norm u
    · change (if norm w < norm u then _ else _) at hnext
      rw [if_pos shorter] at hnext
      obtain ⟨run, hs⟩ := hnext
      by_cases nextShorter : norm (reduced w u) < norm w
      · have pot := potential_shrink hn order prev shorter hw nextShorter
        change 29 * potential w u ≤ 5 * potential u v at pot
        have mul := mul_le_mul_of_nonneg_left (show 29 * (2 * potential w u) ≤ 5 * (2 * potential u v) by omega)
          (show 0 ≤ (5 : Int) ^ k by positivity)
        rw [pow_succ, pow_succ] at exp
        have en : (5 : Int) ^ k * (2 * potential w u) < 53 * |det a b| * (29 : Int) ^ k := by
          nlinarith only [mul, exp]
        obtain ⟨finish, x, y, rr, hr, quality⟩ := ih t w u hs newlat.swapped
          shorter.le (by rw [swap_dot]; exact hd) capu en
        exact ⟨finish, x, y, (run.thenDo rr).mono (by omega), hr, quality⟩
      · obtain ⟨finish, hr⟩ := iteration hs (shorter.le.trans capu) capu hw
        rw [if_neg nextShorter] at hr
        obtain ⟨rr, hr⟩ := hr
        have d := reduced_dot (v := u) hw
        exact ⟨finish, w, reduced w u, (run.thenDo rr).mono (by omega), hr,
          ⟨newlat.swapped.updated, by omega, d, shorter.le.trans capu⟩⟩
    · change (if norm w < norm u then _ else _) at hnext
      rw [if_neg shorter] at hnext
      obtain ⟨run, hnext⟩ := hnext
      exact ⟨t, u, w, run.mono (by omega), hnext, ⟨newlat, by omega, hd, capu⟩⟩

/-- Branch 1 loop (`|det a b| ≥ 288`): 1 initial pass + `knownLoop 10` = `240` cycles! -/
theorem firstLoop_B1 {regions : MemoryRegions} {a b : V} {s : State}
    (hdet : det a b ≠ 0) (hD : 288 ≤ |det a b|)
    (h : AtLoop s a b) (capu : norm a < cap) (capv : norm b < cap) :
    ∃ t x y, BRun regions image s t 240 ∧ AtOut t x ∧ Finished a b x y := by
  have lat0 : SameLat a b a b := ⟨combo_left a b, combo_right a b, rfl⟩
  have hn := norm_pos hdet
  obtain ⟨t, hnext⟩ := iteration h capu.le capv.le hn
  let w := reduced a b
  have hd := reduced_dot (v := b) hn
  change 2 * |dot a w| ≤ norm a at hd
  have newlat : SameLat a b a w := lat0.updated
  by_cases shorter : norm w < norm a
  · change (if norm w < norm a then _ else _) at hnext
    rw [if_pos shorter] at hnext
    obtain ⟨run, hs⟩ := hnext
    have en := branch1_exp hD capu shorter (by rw [swap_dot]; exact hd)
    obtain ⟨finish, x, y, rr, hr, quality⟩ := knownLoop a b hdet 10 t w a hs newlat.swapped
      shorter.le (by rw [swap_dot]; exact hd) capu.le en
    exact ⟨finish, x, y, (run.thenDo rr).mono (by decide), hr, quality⟩
  · change (if norm w < norm a then _ else _) at hnext
    rw [if_neg shorter] at hnext
    obtain ⟨run, hnext⟩ := hnext
    exact ⟨t, a, w, run.mono (by decide), hnext, ⟨newlat, by omega, hd, capu.le⟩⟩

/-- Branch 2 HNF loop (`1 ≤ |det a b| ≤ 287`): 1 initial pass + `knownLoop 2` = `80` cycles! -/
theorem firstLoop_hnf {regions : MemoryRegions} {a b u v : V} {g r : Int} {s : State}
    (hdet : det a b ≠ 0) (hD1 : 1 ≤ |det a b|) (hD2 : |det a b| ≤ 287)
    (hg1 : 1 ≤ g) (hgd : g ∣ |det a b|) (hr : 2 * |r| ≤ |det a b| / g)
    (huv : (u = (r, g) ∧ v = (|det a b| / g, 0)) ∨ (u = (|det a b| / g, 0) ∧ v = (r, g)))
    (hord : norm u ≤ norm v) (lat : SameLat a b u v) (h : AtLoop s u v) :
    ∃ t x y, BRun regions image s t 80 ∧ AtOut t x ∧ Finished a b x y := by
  have hmin := hnf_min_norm hD1 hg1 hgd hr
  have hu_le : norm u ≤ cap := by
    have : 4 * norm u ≤ |det a b| ^ 2 + 4 := by
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [min_eq_left hord] at hmin; exact hmin
      · rw [min_eq_right hord] at hmin; exact hmin
    unfold cap; nlinarith only [this, hD1, hD2]
  have hv_le : norm v ≤ cap := by
    have hq_le : |det a b| / g ≤ |det a b| := Int.ediv_le_self g (by omega)
    have hq_nn : 0 ≤ |det a b| / g := Int.ediv_nonneg (by omega) (by omega)
    have h1 : norm (|det a b| / g, 0) ≤ cap := by unfold norm cap; dsimp; nlinarith only [hq_le, hq_nn, hD2]
    have h2 : norm (r, g) ≤ cap := by
      have hg_le : g ≤ |det a b| := Int.le_of_dvd (by omega) hgd
      have hr_le : |r| ≤ |det a b| := by omega
      have hr2 : r ^ 2 ≤ |det a b| ^ 2 := by
        have := mul_self_le_mul_self (abs_nonneg r) hr_le
        nlinarith only [this, sq_abs r]
      unfold norm cap; dsimp; nlinarith only [hr2, hg1, hg_le, hD2]
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hn := norm_pos (lat.nonzero hdet)
  obtain ⟨t, hnext⟩ := iteration h hu_le hv_le hn
  let w := reduced u v
  have hd := reduced_dot (v := v) hn
  change 2 * |dot u w| ≤ norm u at hd
  have newlat : SameLat a b u w := lat.updated
  by_cases shorter : norm w < norm u
  · change (if norm w < norm u then _ else _) at hnext
    rw [if_pos shorter] at hnext
    obtain ⟨run, hs⟩ := hnext
    have en := hnf_exp hD1 hD2 hg1 hgd hr huv hord shorter (by rw [swap_dot]; exact hd)
    obtain ⟨finish, x, y, rr, hr', quality⟩ := knownLoop a b hdet 2 t w u hs newlat.swapped
      shorter.le (by rw [swap_dot]; exact hd) hu_le en
    exact ⟨finish, x, y, (run.thenDo rr).mono (by decide), hr', quality⟩
  · change (if norm w < norm u then _ else _) at hnext
    rw [if_neg shorter] at hnext
    obtain ⟨run, hnext⟩ := hnext
    exact ⟨t, u, w, run.mono (by decide), hnext, ⟨newlat, by omega, hd, hu_le⟩⟩

/-! ## Output blocks (`53..60`, `135..141`) and Entry (`0..24`) -/

set_option maxHeartbeats 1000000 in
theorem outputStore2 {s : State} {ux uy : Int} (hpc : s.pc = pcWord 56)
    (h19 : s.getReg .x19 = word ux) (h20 : s.getReg .x20 = word uy)
    (hdst : s.getReg .x11 = 0x200028) (hflag : s.getReg .x5 = 1) :
    ∃ t, BRun regions2 image s t 3 ∧ t.pc = pcWord 59 ∧ t.getReg .x5 = 1 ∧
      t.getReg .x10 = 0 ∧ t.getMem 0x200028 = word ux ∧ t.getMem 0x200030 = word uy := by
  let s1 := execInstrBr s (.SD .x11 .x20 8)
  have run1 : BRun regions2 image s s1 1 := storeStep (regions := regions2) 56 .x11 .x20 8 0x200030 hpc rfl
    (by simp [hdst, signExtend12]) (by decide) (by decide)
  have pc1 : s1.pc = pcWord 57 := by simp [s1, execInstrBr, hpc, pcWord]
  let s2 := execInstrBr s1 (.SD .x11 .x19 0)
  have run2 : BRun regions2 image s1 s2 1 := storeStep (regions := regions2) 57 .x11 .x19 0 0x200028 pc1 rfl
    (by simp [s1, execInstrBr, hdst, signExtend12]) (by decide) (by decide)
  have pc2 : s2.pc = pcWord 58 := by simp [s2, execInstrBr, pc1, pcWord]
  let s3 := execInstrBr s2 (.ADDI .x10 .x0 0)
  have run3 : BRun regions2 image s2 s3 1 := oneStep 58 (.ADDI .x10 .x0 0) pc2 rfl rfl rfl
  have pc3 : s3.pc = pcWord 59 := by simp [s3, execInstrBr, pc2, pcWord]
  refine ⟨s3, run1 |>.thenDo run2 |>.thenDo run3, pc3, ?_, ?_, ?_, ?_⟩
  all_goals simp [s3, s2, s1, execInstrBr, h19, h20, hdst, hflag, signExtend12]

set_option maxHeartbeats 1000000 in
theorem outputCore {s : State} {u : V} (hpc : s.pc = pcWord 135)
    (hux : s.getReg .x18 = word (pack u)) (hdst : s.getReg .x11 = 0x200028)
    (hflag : s.getReg .x5 = 1) (hu : norm u ≤ cap) :
    ∃ t, BRun regions2 image s t 6 ∧ t.pc = pcWord 141 ∧ t.getReg .x5 = 1 ∧
      t.getReg .x10 = 0 ∧ t.getMem 0x200028 = word u.1 ∧ t.getMem 0x200030 = word u.2 := by
  let s1 := execInstrBr s (.ADDIW .x19 .x18 0)
  have run1 : BRun regions2 image s s1 1 := oneStep 135 (.ADDIW .x19 .x18 0) hpc rfl rfl rfl
  have pc1 : s1.pc = pcWord 136 := by simp [s1, execInstrBr, hpc, pcWord]
  let s2 := execInstrBr s1 (.SUB .x20 .x18 .x19)
  have run2 : BRun regions2 image s1 s2 1 := oneStep 136 (.SUB .x20 .x18 .x19) pc1 rfl rfl rfl
  have pc2 : s2.pc = pcWord 137 := by simp [s2, execInstrBr, pc1, pcWord]
  let s3 := execInstrBr s2 (.SRAI .x20 .x20 32)
  have run3 : BRun regions2 image s2 s3 1 := oneStep 137 (.SRAI .x20 .x20 32) pc2 rfl rfl rfl
  have pc3 : s3.pc = pcWord 138 := by simp [s3, execInstrBr, pc2, pcWord]
  have low : s3.getReg .x19 = word u.1 := by
    simp [s3, s2, s1, execInstrBr, hux, signExtend12, unpackLow u hu]
  have high : s3.getReg .x20 = word u.2 := by
    have low1 : s1.getReg .x19 = word u.1 := by
      simp [s1, execInstrBr, hux, signExtend12, unpackLow u hu]
    simp [s3, s2, execInstrBr, low1, s1, hux, signExtend12, unpackLow u hu, unpackHigh u hu]
  let s4 := execInstrBr s3 (.SD .x11 .x20 8)
  have run4 : BRun regions2 image s3 s4 1 := storeStep (regions := regions2) 138 .x11 .x20 8 0x200030 pc3 rfl
    (by simp [s3, s2, s1, execInstrBr, hdst, signExtend12]) (by decide) (by decide)
  have pc4 : s4.pc = pcWord 139 := by simp [s4, execInstrBr, pc3, pcWord]
  let s5 := execInstrBr s4 (.SD .x11 .x19 0)
  have run5 : BRun regions2 image s4 s5 1 := storeStep (regions := regions2) 139 .x11 .x19 0 0x200028 pc4 rfl
    (by simp [s4, s3, s2, s1, execInstrBr, hdst, signExtend12]) (by decide) (by decide)
  have pc5 : s5.pc = pcWord 140 := by simp [s5, execInstrBr, pc4, pcWord]
  let s6 := execInstrBr s5 (.ADDI .x10 .x0 0)
  have run6 : BRun regions2 image s5 s6 1 := oneStep 140 (.ADDI .x10 .x0 0) pc5 rfl rfl rfl
  have pc6 : s6.pc = pcWord 141 := by simp [s6, execInstrBr, pc5, pcWord]
  refine ⟨s6, (run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5 |>.thenDo run6),
    pc6, ?_, ?_, ?_, ?_⟩
  all_goals simp [s6, s5, s4, s3, s2, s1, execInstrBr, low, high, hux, hdst, hflag,
    signExtend12, unpackLow u hu, unpackHigh u hu]

theorem output2 {s : State} {u : V} (h : AtOut s u) (hu : norm u ≤ cap) :
    ∃ t, BRun regions2 image s t 6 ∧ (t.pc = pcWord 59 ∨ t.pc = pcWord 141) ∧
      t.getReg .x5 = 1 ∧ t.getReg .x10 = 0 ∧
      t.getMem 0x200028 = word u.1 ∧ t.getMem 0x200030 = word u.2 := by
  rcases h with h | h
  · obtain ⟨t, r, rest⟩ := outputCore h.pc h.ux h.dst h.flag hu
    exact ⟨t, r, Or.inr rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2⟩
  · let s1 := execInstrBr s (.ADDIW .x19 .x20 0)
    have run1 : BRun regions2 image s s1 1 := oneStep 53 (.ADDIW .x19 .x20 0) h.pc rfl rfl rfl
    have pc1 : s1.pc = pcWord 54 := by simp [s1, execInstrBr, h.pc, pcWord]
    let s2 := execInstrBr s1 (.SUB .x18 .x20 .x19)
    have run2 : BRun regions2 image s1 s2 1 := oneStep 54 (.SUB .x18 .x20 .x19) pc1 rfl rfl rfl
    have pc2 : s2.pc = pcWord 55 := by simp [s2, execInstrBr, pc1, pcWord]
    let s3 := execInstrBr s2 (.SRAI .x20 .x18 32)
    have run3 : BRun regions2 image s2 s3 1 := oneStep 55 (.SRAI .x20 .x18 32) pc2 rfl rfl rfl
    have pc3 : s3.pc = pcWord 56 := by simp [s3, execInstrBr, pc2, pcWord]
    have low : s3.getReg .x19 = word u.1 := by
      simp [s3, s2, s1, execInstrBr, h.ux, signExtend12, unpackLow u hu]
    have high : s3.getReg .x20 = word u.2 := by
      have low1 : s1.getReg .x19 = word u.1 := by
        simp [s1, execInstrBr, h.ux, signExtend12, unpackLow u hu]
      simp [s3, s2, execInstrBr, low1, s1, h.ux, signExtend12, unpackLow u hu, unpackHigh u hu]
    obtain ⟨t, r4, rest⟩ := outputStore2 pc3 low high
      (by simp [s3, s2, s1, execInstrBr, h.dst]) (by simp [s3, s2, s1, execInstrBr, h.flag])
    refine ⟨t, (run1.thenDo run2 |>.thenDo run3).thenDo r4, Or.inl rest.1, ?_⟩
    exact rest.2

theorem entry1 {s : State} (p : Nat) (hp : p = 1 ∨ p = 2) (a : Int)
    (pc : s.pc = pcWord 0) (ptr : s.getReg .x10 = 0x200000)
    (dst : s.getReg .x11 = 0x200010) (dim : s.getReg .x12 = 1)
    (m1 : s.getMem 0x200008 = word a) :
    ∃ t, BRun (regions1 p) image s t 5 ∧ t.pc = pcWord 59 ∧ t.getReg .x5 = 1 ∧
      t.getReg .x10 = 0 ∧ t.getMem 0x200010 = word a := by
  let s1 := execInstrBr s (.ADDI .x5 .x0 1)
  have run1 : BRun (regions1 p) image s s1 1 := oneStep 0 (.ADDI .x5 .x0 1) pc rfl rfl rfl
  have pc1 : s1.pc = pcWord 1 := by simp [s1, execInstrBr, pc, pcWord]
  have al1 : (regions1 p).permits image (0x200008 : Word).toNat 8 false = true := by
    rcases hp with rfl | rfl <;> decide
  let s2 := execInstrBr s1 (.LD .x19 .x10 8)
  have run2 : BRun (regions1 p) image s1 s2 1 := loadStep (regions := regions1 p) 1 .x19 .x10 8 0x200008 pc1 rfl
    (by simp [s1, execInstrBr, ptr, signExtend12]) al1 (by decide)
  have pc2 : s2.pc = pcWord 2 := by simp [s2, execInstrBr, pc1, pcWord]
  let s3 := execInstrBr s2 (.BEQ .x12 .x5 220)
  have run3 : BRun (regions1 p) image s2 s3 1 := oneStep 2 (.BEQ .x12 .x5 220) pc2 rfl rfl rfl
  have s3eq : s3 = s2.setPC (s2.pc + signExtend13 220) := by
    have d : s2.getReg .x12 = 1 := by simp [s2, s1, execInstrBr, dim]
    have f : s2.getReg .x5 = 1 := by simp [s2, s1, execInstrBr, signExtend12]
    simp [s3, execInstrBr, d, f]
  have pc3 : s3.pc = pcWord 57 := by simp [s3eq, pc2, pcWord, signExtend13]
  have al2 : (regions1 p).permits image (0x200010 : Word).toNat 8 true = true := by
    rcases hp with rfl | rfl <;> decide
  let s4 := execInstrBr s3 (.SD .x11 .x19 0)
  have run4 : BRun (regions1 p) image s3 s4 1 := storeStep (regions := regions1 p) 57 .x11 .x19 0 0x200010 pc3 rfl
    (by simp [s3eq, s2, s1, execInstrBr, dst, signExtend12]) al2 (by decide)
  have pc4 : s4.pc = pcWord 58 := by simp [s4, execInstrBr, pc3, pcWord]
  let s5 := execInstrBr s4 (.ADDI .x10 .x0 0)
  have run5 : BRun (regions1 p) image s4 s5 1 := oneStep 58 (.ADDI .x10 .x0 0) pc4 rfl rfl rfl
  have pc5 : s5.pc = pcWord 59 := by simp [s5, execInstrBr, pc4, pcWord]
  refine ⟨s5, run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5, pc5, ?_, ?_, ?_⟩
  all_goals
    change s.getMem 2097160#64 = word a at m1
    simp [s5, s4, s3eq, s2, s1, execInstrBr, ptr, dst, m1, signExtend12]

/-- State right after the 14-cycle common entry + det check (either at PC `12` or PC `61`). -/
structure AfterDet (s : State) (i : Nat) (a b : V) : Prop where
  pc : s.pc = pcWord i
  ax : s.getReg .x19 = word a.1
  ay : s.getReg .x18 = word a.2
  bx : s.getReg .x20 = word b.1
  by_ : s.getReg .x21 = word b.2
  det_ : s.getReg .x28 = word (det a b)
  r30 : s.getReg .x30 = if |det a b| ≤ 287 then 1#64 else 0#64
  dst : s.getReg .x11 = 0x200028
  flag : s.getReg .x5 = 1

set_option maxHeartbeats 1500000 in
theorem entry_common {s : State} {a b : V}
    (pc : s.pc = pcWord 0) (ptr : s.getReg .x10 = 0x200000)
    (dst : s.getReg .x11 = 0x200028) (dim : s.getReg .x12 = 2)
    (m1 : s.getMem 0x200008 = word a.1) (m2 : s.getMem 0x200010 = word b.1)
    (m3 : s.getMem 0x200018 = word a.2) (m4 : s.getMem 0x200020 = word b.2)
    (hdet_bnd : -(2 ^ 40 : Int) ≤ det a b ∧ det a b < 2 ^ 40) :
    ∃ t, BRun regions2 image s t 14 ∧
      if |det a b| ≤ 287 then AfterDet t 61 a b else AfterDet t 12 a b := by
  let s1 := execInstrBr s (.ADDI .x5 .x0 1)
  have run1 : BRun regions2 image s s1 1 := oneStep 0 (.ADDI .x5 .x0 1) pc rfl rfl rfl
  have pc1 : s1.pc = pcWord 1 := by simp [s1, execInstrBr, pc, pcWord]
  let s2 := execInstrBr s1 (.LD .x19 .x10 8)
  have run2 : BRun regions2 image s1 s2 1 := loadStep (regions := regions2) 1 .x19 .x10 8 0x200008 pc1 rfl
    (by simp [s1, execInstrBr, ptr, signExtend12]) (by decide) (by decide)
  have pc2 : s2.pc = pcWord 2 := by simp [s2, execInstrBr, pc1, pcWord]
  let s3 := execInstrBr s2 (.BEQ .x12 .x5 220)
  have run3 : BRun regions2 image s2 s3 1 := oneStep 2 (.BEQ .x12 .x5 220) pc2 rfl rfl rfl
  have s3eq : s3 = s2.setPC (s2.pc + 4) := by
    have d : s2.getReg .x12 = 2 := by simp [s2, s1, execInstrBr, dim]
    have f : s2.getReg .x5 = 1 := by simp [s2, s1, execInstrBr, signExtend12]
    simp [s3, execInstrBr, d, f]
  have pc3 : s3.pc = pcWord 3 := by simp [s3eq, pc2, pcWord]
  let s4 := execInstrBr s3 (.LD .x18 .x10 24)
  have run4 : BRun regions2 image s3 s4 1 := loadStep (regions := regions2) 3 .x18 .x10 24 0x200018 pc3 rfl
    (by simp [s3eq, s2, s1, execInstrBr, ptr, signExtend12]) (by decide) (by decide)
  have pc4 : s4.pc = pcWord 4 := by simp [s4, execInstrBr, pc3, pcWord]
  let s5 := execInstrBr s4 (.LD .x20 .x10 16)
  have run5 : BRun regions2 image s4 s5 1 := loadStep (regions := regions2) 4 .x20 .x10 16 0x200010 pc4 rfl
    (by simp [s4, s3eq, s2, s1, execInstrBr, ptr, signExtend12]) (by decide) (by decide)
  have pc5 : s5.pc = pcWord 5 := by simp [s5, execInstrBr, pc4, pcWord]
  let s6 := execInstrBr s5 (.LD .x21 .x10 32)
  have run6 : BRun regions2 image s5 s6 1 := loadStep (regions := regions2) 5 .x21 .x10 32 0x200020 pc5 rfl
    (by simp [s5, s4, s3eq, s2, s1, execInstrBr, ptr, signExtend12]) (by decide) (by decide)
  have pc6 : s6.pc = pcWord 6 := by simp [s6, execInstrBr, pc5, pcWord]
  let s7 := execInstrBr s6 (.MUL .x28 .x19 .x21)
  have run7 : BRun regions2 image s6 s7 2 := oneStep 6 (.MUL .x28 .x19 .x21) pc6 rfl rfl rfl
  have pc7 : s7.pc = pcWord 7 := by simp [s7, execInstrBr, pc6, pcWord]
  let s8 := execInstrBr s7 (.MUL .x29 .x20 .x18)
  have run8 : BRun regions2 image s7 s8 2 := oneStep 7 (.MUL .x29 .x20 .x18) pc7 rfl rfl rfl
  have pc8 : s8.pc = pcWord 8 := by simp [s8, execInstrBr, pc7, pcWord]
  let s9 := execInstrBr s8 (.SUB .x28 .x28 .x29)
  have run9 : BRun regions2 image s8 s9 1 := oneStep 8 (.SUB .x28 .x28 .x29) pc8 rfl rfl rfl
  have pc9 : s9.pc = pcWord 9 := by simp [s9, execInstrBr, pc8, pcWord]
  let s10 := execInstrBr s9 (.ADDI .x29 .x28 287)
  have run10 : BRun regions2 image s9 s10 1 := oneStep 9 (.ADDI .x29 .x28 287) pc9 rfl rfl rfl
  have pc10 : s10.pc = pcWord 10 := by simp [s10, execInstrBr, pc9, pcWord]
  let s11 := execInstrBr s10 (.SLTIU .x30 .x29 575)
  have run11 : BRun regions2 image s10 s11 1 := oneStep 10 (.SLTIU .x30 .x29 575) pc10 rfl rfl rfl
  have pc11 : s11.pc = pcWord 11 := by simp [s11, execInstrBr, pc10, pcWord]
  let s12 := execInstrBr s11 (.BNE .x30 .x0 200)
  have run12 : BRun regions2 image s11 s12 1 := oneStep 11 (.BNE .x30 .x0 200) pc11 rfl rfl rfl
  have runAll := run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5
    |>.thenDo run6 |>.thenDo run7 |>.thenDo run8 |>.thenDo run9 |>.thenDo run10
    |>.thenDo run11 |>.thenDo run12
  have hdet_r : s9.getReg .x28 = word (det a b) := by
    change s.getMem 2097160#64 = word a.1 at m1
    change s.getMem 2097168#64 = word b.1 at m2
    change s.getMem 2097176#64 = word a.2 at m3
    change s.getMem 2097184#64 = word b.2 at m4
    simp [s9, s8, s7, s6, s5, s4, s3eq, s2, s1, execInstrBr, ptr, m1, m2, m3, m4, signExtend12, det]
    congr 1; ring
  have hs10 : s10.getReg .x29 = word (det a b + 287) := by
    simp [s10, execInstrBr, hdet_r, signExtend12]
    rw [show (287#64 : Word) = word 287 from rfl, wadd]
  have hs11 : s11.getReg .x30 = if |det a b| ≤ 287 then 1#64 else 0#64 := by
    have hult : BitVec.ult (word (det a b + 287)) (signExtend12 575#12) = decide (|det a b| ≤ 287) :=
      wsltiu_det_range hdet_bnd
    by_cases h : |det a b| ≤ 287 <;> simp [s11, execInstrBr, hs10, hult, h]
  have hregs : s11.getReg .x19 = word a.1 ∧ s11.getReg .x18 = word a.2 ∧
      s11.getReg .x20 = word b.1 ∧ s11.getReg .x21 = word b.2 ∧
      s11.getReg .x28 = word (det a b) ∧ s11.getReg .x11 = 0x200028 ∧
      s11.getReg .x5 = 1 := by
    change s.getMem 2097160#64 = word a.1 at m1
    change s.getMem 2097168#64 = word b.1 at m2
    change s.getMem 2097176#64 = word a.2 at m3
    change s.getMem 2097184#64 = word b.2 at m4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [s11, s10, s9, s8, s7, s6, s5, s4, s3eq, s2, s1, execInstrBr, ptr, m1, signExtend12]
    · simp [s11, s10, s9, s8, s7, s6, s5, s4, s3eq, s2, s1, execInstrBr, ptr, m3, signExtend12]
    · simp [s11, s10, s9, s8, s7, s6, s5, s4, s3eq, s2, s1, execInstrBr, ptr, m2, signExtend12]
    · simp [s11, s10, s9, s8, s7, s6, s5, s4, s3eq, s2, s1, execInstrBr, ptr, m4, signExtend12]
    · simp [s11, s10, execInstrBr, hdet_r]
    · simp [s11, s10, s9, s8, s7, s6, s5, s4, s3eq, s2, s1, execInstrBr, dst]
    · simp [s11, s10, s9, s8, s7, s6, s5, s4, s3eq, s2, s1, execInstrBr, signExtend12]
  by_cases hsmall : |det a b| ≤ 287
  · have s12eq : s12 = s11.setPC (s11.pc + signExtend13 200) := by
      simp [s12, execInstrBr, hs11, hsmall]
    have pc12 : s12.pc = pcWord 61 := by simp [s12eq, pc11, pcWord, signExtend13]
    refine ⟨s12, runAll, ?_⟩
    rw [if_pos hsmall]
    exact ⟨pc12, by simpa [s12eq] using hregs.1, by simpa [s12eq] using hregs.2.1,
      by simpa [s12eq] using hregs.2.2.1, by simpa [s12eq] using hregs.2.2.2.1,
      by simpa [s12eq] using hregs.2.2.2.2.1, by simpa [s12eq] using hs11,
      by simpa [s12eq] using hregs.2.2.2.2.2.1, by simpa [s12eq] using hregs.2.2.2.2.2.2⟩
  · have s12eq : s12 = s11.setPC (s11.pc + 4) := by
      simp [s12, execInstrBr, hs11, hsmall]
    have pc12 : s12.pc = pcWord 12 := by simp [s12eq, pc11, pcWord]
    refine ⟨s12, runAll, ?_⟩
    rw [if_neg hsmall]
    exact ⟨pc12, by simpa [s12eq] using hregs.1, by simpa [s12eq] using hregs.2.1,
      by simpa [s12eq] using hregs.2.2.1, by simpa [s12eq] using hregs.2.2.2.1,
      by simpa [s12eq] using hregs.2.2.2.2.1, by simpa [s12eq] using hs11,
      by simpa [s12eq] using hregs.2.2.2.2.2.1, by simpa [s12eq] using hregs.2.2.2.2.2.2⟩

set_option maxHeartbeats 1500000 in
theorem entry_B1_setup {s : State} {a b : V} (h : AfterDet s 12 a b) :
    ∃ t, BRun regions2 image s t 19 ∧ AtPair t 25 a b := by
  let s1 := execInstrBr s (.MUL .x22 .x19 .x19)
  have r1 : BRun regions2 image s s1 2 := oneStep 12 (.MUL .x22 .x19 .x19) h.pc rfl rfl rfl
  have pc1 : s1.pc = pcWord 13 := by simp [s1, execInstrBr, h.pc, pcWord]
  let s2 := execInstrBr s1 (.MUL .x23 .x18 .x18)
  have r2 : BRun regions2 image s1 s2 2 := oneStep 13 (.MUL .x23 .x18 .x18) pc1 rfl rfl rfl
  have pc2 : s2.pc = pcWord 14 := by simp [s2, execInstrBr, pc1, pcWord]
  let s3 := execInstrBr s2 (.ADD .x22 .x22 .x23)
  have r3 : BRun regions2 image s2 s3 1 := oneStep 14 (.ADD .x22 .x22 .x23) pc2 rfl rfl rfl
  have pc3 : s3.pc = pcWord 15 := by simp [s3, execInstrBr, pc2, pcWord]
  let s4 := execInstrBr s3 (.MUL .x23 .x20 .x20)
  have r4 : BRun regions2 image s3 s4 2 := oneStep 15 (.MUL .x23 .x20 .x20) pc3 rfl rfl rfl
  have pc4 : s4.pc = pcWord 16 := by simp [s4, execInstrBr, pc3, pcWord]
  let s5 := execInstrBr s4 (.MUL .x24 .x21 .x21)
  have r5 : BRun regions2 image s4 s5 2 := oneStep 16 (.MUL .x24 .x21 .x21) pc4 rfl rfl rfl
  have pc5 : s5.pc = pcWord 17 := by simp [s5, execInstrBr, pc4, pcWord]
  let s6 := execInstrBr s5 (.ADD .x23 .x23 .x24)
  have r6 : BRun regions2 image s5 s6 1 := oneStep 17 (.ADD .x23 .x23 .x24) pc5 rfl rfl rfl
  have pc6 : s6.pc = pcWord 18 := by simp [s6, execInstrBr, pc5, pcWord]
  let s7 := execInstrBr s6 (.MUL .x24 .x19 .x20)
  have r7 : BRun regions2 image s6 s7 2 := oneStep 18 (.MUL .x24 .x19 .x20) pc6 rfl rfl rfl
  have pc7 : s7.pc = pcWord 19 := by simp [s7, execInstrBr, pc6, pcWord]
  let s8 := execInstrBr s7 (.MUL .x25 .x18 .x21)
  have r8 : BRun regions2 image s7 s8 2 := oneStep 19 (.MUL .x25 .x18 .x21) pc7 rfl rfl rfl
  have pc8 : s8.pc = pcWord 20 := by simp [s8, execInstrBr, pc7, pcWord]
  let s9 := execInstrBr s8 (.ADD .x24 .x24 .x25)
  have r9 : BRun regions2 image s8 s9 1 := oneStep 20 (.ADD .x24 .x24 .x25) pc8 rfl rfl rfl
  have pc9 : s9.pc = pcWord 21 := by simp [s9, execInstrBr, pc8, pcWord]
  let s10 := execInstrBr s9 (.SLLI .x18 .x18 32)
  have r10 : BRun regions2 image s9 s10 1 := oneStep 21 (.SLLI .x18 .x18 32) pc9 rfl rfl rfl
  have pc10 : s10.pc = pcWord 22 := by simp [s10, execInstrBr, pc9, pcWord]
  let s11 := execInstrBr s10 (.ADD .x18 .x18 .x19)
  have r11 : BRun regions2 image s10 s11 1 := oneStep 22 (.ADD .x18 .x18 .x19) pc10 rfl rfl rfl
  have pc11 : s11.pc = pcWord 23 := by simp [s11, execInstrBr, pc10, pcWord]
  let s12 := execInstrBr s11 (.SLLI .x21 .x21 32)
  have r12 : BRun regions2 image s11 s12 1 := oneStep 23 (.SLLI .x21 .x21 32) pc11 rfl rfl rfl
  have pc12 : s12.pc = pcWord 24 := by simp [s12, execInstrBr, pc11, pcWord]
  let s13 := execInstrBr s12 (.ADD .x20 .x20 .x21)
  have r13 : BRun regions2 image s12 s13 1 := oneStep 24 (.ADD .x20 .x20 .x21) pc12 rfl rfl rfl
  have pc13 : s13.pc = pcWord 25 := by simp [s13, execInstrBr, pc12, pcWord]
  refine ⟨s13, r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6
    |>.thenDo r7 |>.thenDo r8 |>.thenDo r9 |>.thenDo r10 |>.thenDo r11 |>.thenDo r12
    |>.thenDo r13, ⟨pc13, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr,
    h.ax, h.ay, h.bx, h.by_, h.dst, h.flag, norm, dot, pow_two, wordShiftLeft32, pack]
  exact congrArg word (add_comm (4294967296 * a.2) a.1)

end HermiteSVP.ModDet2
