import Submission.Step0.GenFPLLLBridge
import Submission.Step0.Step1Export
import Submission.Step0.Step1TrialSub

/-!
# Locked Step 1 Superlattice Trial Driver (`Step1Trial`)

Implements the exact locked `Step1Trial(a0=k, a1=m, a2=outPtr, a3=sb)` ABI (`#158`–`#160`, `#164`, `#168`, `#169`)
100% relocatably over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(myBase : Nat)`,
zero hardcoded PCs, preserving ALL `IsCalleeSaved`, using save frame `[sb + OFF_S0_STK + 128, sb + OFF_S0_STK + 184)`:
1. Reads `s_p` from `sb + OFF_S_P_SHIFT`, computes `sh2 = 2 * s_p`, runs `fpLLLRangeCode(sb, k, 0, m, sh2, 1)`.
   - On `D[0] < 2^384` early exit (`x10 = 1#64`): returns `x10 = 1#64` (`LLLEarlyInv`, `‖(B_0)_0‖ < 1/8`).
2. Checks `psi[0] == 0` (`4` words at `sb + OFF_PSI_ARR`): if zero, runs `step1DivCheckCodeFixed(sb, k, outPtr)`.
   - If `‖b_0 / p‖^2 ≤ T_sq`: writes exact `b_0 / p` to `outPtr` and returns **`x10 = 2#64`** (early HSVP solution!).
3. Runs `step1RminGateCode(sb, sh2)`:
   - If `D[0] ≤ ((p^2 * (det_sq_fp32 + 1)) * 2^384) / 2^(sh2 + 38)`: returns **`x10 = 1#64`** (`r_min = 1/8` abort).
4. Runs `fpCholExportCode(sb, m)` and returns **`x10 = 0#64`**, certifying:
   - `LLLMathInv` (exact `0.99-LLL` + `PsiInv` + `SameRowLat` + `FPCholeskyInvGen`),
   - Strict `r_min = 1/8` anti-concentration lower bound (`D[0] > thresh`),
   - Full `KleinNDMemValid` for every disjoint `outZPtr`, `MU_BABAI`, `D_BABAI < 2^41`, `d_shift`, `csSq_l < 2^41`!

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 1200000

namespace Submission.Step0

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Klein

-- =====================================================================
-- Section 1: Code-Base Bundle, Relocatable Code & Helper Lemmas
-- =====================================================================

/-- Complete code-base bundle for `step1TrialCode`. -/
structure Step1TrialBases where
  L           : Step0LLLBases
  E           : Step1ExportBases
  bLLL        : Nat
  bDivCheck   : Nat
  bRminGate   : Nat
  bCholExport : Nat

structure Step1TrialBases.SlicesOk (T : Step1TrialBases) (image : Image) : Prop where
  hL          : T.L.SlicesOk image
  hE          : T.E.SlicesOk image
  hLLL        : SliceAt image T.bLLL (fpLLLRangeCode T.bLLL T.L)
  hDivCheck   : SliceAt image T.bDivCheck (step1DivCheckCodeFixed T.bDivCheck T.L.B)
  hRminGate   : SliceAt image T.bRminGate (step1RminGateCode T.bRminGate T.L.B)
  hCholExport : SliceAt image T.bCholExport (fpCholExportCode T.bCholExport T.E)
  hbLLL       : T.bLLL + 89 < 2 ^ 17
  hbDivCheck  : T.bDivCheck + 72 < 2 ^ 17
  hbRminGate  : T.bRminGate + 54 < 2 ^ 17
  hbCholExport : T.bCholExport + 24 < 2 ^ 17

theorem s1t_cs_ne {r : Reg} (h : IsCalleeSaved r) :
    r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem lui_val_0C0_s1t :
    ((BitVec.ofNat 20 0xC0).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_S0_STK := by decide

theorem lui_val_464_s1t :
    ((BitVec.ofNat 20 0x464).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 0x464000 := by decide

theorem lui_val_465_s1t :
    ((BitVec.ofNat 20 0x465).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 0x465000 := by decide

theorem s1t_sp_shift_addr (sb : Nat) :
    BitVec.ofNat 64 (sb + 0x465000) + signExtend12 (BitVec.ofInt 12 (-1920)) =
      BitVec.ofNat 64 (sb + OFF_S_P_SHIFT) := by
  have h1 : signExtend12 (BitVec.ofInt 12 (-1920)) = BitVec.ofNat 64 (2 ^ 64 - 1920) := by decide
  rw [h1, bv64_add]; unfold OFF_S_P_SHIFT
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
  have : sb + 0x465000 + (2 ^ 64 - 1920) = (sb + 0x464880) + 2 ^ 64 := by omega
  rw [this, Nat.add_mod_right]

theorem s1t_pcAt_br (b : Nat) (hb : b + 59 < 2 ^ 17) {idx k : Nat}
    (hi : idx < 59) (hk : idx + k < 59) :
    pcAt (b + idx) + signExtend13 (BitVec.ofNat 13 (4 * k)) = pcAt (b + (idx + k)) := by
  have hk4 : 4 * k < 4096 := by omega
  have hse : signExtend13 (BitVec.ofNat 13 (4 * k)) = BitVec.ofNat 64 (4 * k) := by
    unfold signExtend13; apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend, show min 64 13 = 13 by decide,
        BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        ite_eq_left (by omega), ite_eq_left (by omega),
        Int.bmod_eq_of_le (by omega) (by omega)]
  rw [hse]; unfold pcAt; rw [bv64_add]; exact congrArg (BitVec.ofNat 64) (by omega)

theorem s1t_pcAt_j (b : Nat) (hb : b + 59 < 2 ^ 17) {idx k : Nat}
    (hi : idx < 59) (hk : idx + k < 59) :
    pcAt (b + idx) + signExtend21 (BitVec.ofNat 21 (4 * k)) = pcAt (b + (idx + k)) := by
  have hk4 : 4 * k < 2 ^ 20 := by omega
  have hse : signExtend21 (BitVec.ofNat 21 (4 * k)) = BitVec.ofNat 64 (4 * k) := by
    unfold signExtend21; apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend, show min 64 21 = 21 by decide,
        BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        ite_eq_left (by omega), ite_eq_left (by omega),
        Int.bmod_eq_of_le (by omega) (by omega)]
  rw [hse]; unfold pcAt; rw [bv64_add]; exact congrArg (BitVec.ofNat 64) (by omega)

private theorem bv_or_eq_zero_iff (a b : BitVec 64) : (a ||| b) = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
      rw [BitVec.getLsbD_zero]; exact hi.1
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
      rw [BitVec.getLsbD_zero]; exact hi.2
  · rintro ⟨rfl, rfl⟩; decide

theorem s1t_getU_four_eq_zero_iff_or (s : State) (p : Nat) :
    getU s p 4 = 0 ↔ ((rdW s (p + 8 * 0) ||| rdW s (p + 8 * 1)) ||| rdW s (p + 8 * 2)) ||| rdW s (p + 8 * 3) = 0#64 := by
  rw [getU_eq_zero_iff, bv_or_eq_zero_iff, bv_or_eq_zero_iff, bv_or_eq_zero_iff]
  constructor
  · intro h; exact ⟨⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 2 (by decide)⟩, h 3 (by decide)⟩
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ i hi; interval_cases i <;> assumption

/-- Locked `Step1Trial(a0=k, a1=m, a2=outPtr, a3=sb)` RV64IM routine (`59` instrs, 100% relocatable).
Save frame `[sb + OFF_S0_STK + 128, sb + OFF_S0_STK + 184)` disjoint from all callees.
Preserves ALL `IsCalleeSaved`. Returns `x10 ∈ {0#64, 1#64, 2#64}`. -/
def step1TrialCode (myBase : Nat) (T : Step1TrialBases) : List Instruction :=
  -- Prologue [0..17] (18): save ra, x18..x23 at stk + 128..184; load s_p and compute sh2 = 2 * s_p
  [ .base (.LUI  .x5  (BitVec.ofNat 20 0xC0))                      -- 0:  0xC0000
  , .base (.ADD  .x5  .x13 .x5)                                    -- 1:  stk = sb + OFF_S0_STK
  , .base (.SD   .x5  .x1  (128 : BitVec 12))                      -- 2:  save ra
  , .base (.SD   .x5  .x18 (136 : BitVec 12))                      -- 3:  save x18
  , .base (.SD   .x5  .x19 (144 : BitVec 12))                      -- 4:  save x19
  , .base (.SD   .x5  .x20 (152 : BitVec 12))                      -- 5:  save x20
  , .base (.SD   .x5  .x21 (160 : BitVec 12))                      -- 6:  save x21
  , .base (.SD   .x5  .x22 (168 : BitVec 12))                      -- 7:  save x22
  , .base (.SD   .x5  .x23 (176 : BitVec 12))                      -- 8:  save x23
  , .base (.ADDI .x18 .x5  (0   : BitVec 12))                      -- 9:  x18 = stk
  , .base (.ADDI .x19 .x13 (0   : BitVec 12))                      -- 10: x19 = sb
  , .base (.ADDI .x20 .x10 (0   : BitVec 12))                      -- 11: x20 = k
  , .base (.ADDI .x21 .x11 (0   : BitVec 12))                      -- 12: x21 = m
  , .base (.ADDI .x22 .x12 (0   : BitVec 12))                      -- 13: x22 = outPtr
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x465))                     -- 14: 0x465000
  , .base (.ADD  .x5  .x19 .x5)                                    -- 15: sb + 0x465000
  , .base (.LD   .x23 .x5  (BitVec.ofInt 12 (-1920)))              -- 16: x23 = s_p (OFF_S_P_SHIFT)
  , .base (.ADD  .x23 .x23 .x23)                                   -- 17: x23 = sh2 = 2 * s_p
  -- 1. fpLLLRange(sb, k, 0, m, sh2, 1) [18..25]
  , .base (.ADDI .x10 .x19 (0   : BitVec 12))                      -- 18: sb
  , .base (.ADDI .x11 .x20 (0   : BitVec 12))                      -- 19: k
  , .base (.ADDI .x12 .x0  (0   : BitVec 12))                      -- 20: lo = 0
  , .base (.ADDI .x13 .x21 (0   : BitVec 12))                      -- 21: hi = m
  , .base (.ADDI .x14 .x23 (0   : BitVec 12))                      -- 22: sh2
  , .base (.ADDI .x15 .x0  (1   : BitVec 12))                      -- 23: trackPsi = 1
  , .base (.JAL  .x1  (relJalOff (myBase + 24) T.bLLL))            -- 24: call fpLLLRange
  , .base (.BNE  .x10 .x0  (BitVec.ofNat 13 104))                  -- 25: if x10 != 0 -> epilogue (51)
  -- 2. Check psi[0] == 0 [26..35]
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x464))                     -- 26: 0x464000
  , .base (.ADD  .x5  .x19 .x5)                                    -- 27: sb + 0x464000
  , .base (.LD   .x6  .x5  (32  : BitVec 12))                      -- 28: psi[0][0]
  , .base (.LD   .x7  .x5  (40  : BitVec 12))                      -- 29: psi[0][1]
  , .base (.OR   .x6  .x6  .x7)                                    -- 30: or
  , .base (.LD   .x7  .x5  (48  : BitVec 12))                      -- 31: psi[0][2]
  , .base (.OR   .x6  .x6  .x7)                                    -- 32: or
  , .base (.LD   .x7  .x5  (56  : BitVec 12))                      -- 33: psi[0][3]
  , .base (.OR   .x6  .x6  .x7)                                    -- 34: or
  , .base (.BNE  .x6  .x0  (BitVec.ofNat 13 32))                   -- 35: if psi[0] != 0 -> rminGate (43)
  -- 2b. step1DivCheck(sb, k, outPtr) [36..42]
  , .base (.ADDI .x10 .x19 (0   : BitVec 12))                      -- 36: sb
  , .base (.ADDI .x11 .x20 (0   : BitVec 12))                      -- 37: k
  , .base (.ADDI .x12 .x22 (0   : BitVec 12))                      -- 38: outPtr
  , .base (.JAL  .x1  (relJalOff (myBase + 39) T.bDivCheck))       -- 39: call step1DivCheck
  , .base (.BEQ  .x10 .x0  (BitVec.ofNat 13 12))                   -- 40: if normSq > T_sq -> rminGate (43)
  , .base (.ADDI .x10 .x0  (2   : BitVec 12))                      -- 41: x10 = 2 (early solved!)
  , .base (.JAL  .x0  (BitVec.ofNat 21 36))                        -- 42: -> epilogue (51)
  -- 3. step1RminGate(sb, sh2) [43..46]
  , .base (.ADDI .x10 .x19 (0   : BitVec 12))                      -- 43: sb
  , .base (.ADDI .x11 .x23 (0   : BitVec 12))                      -- 44: sh2
  , .base (.JAL  .x1  (relJalOff (myBase + 45) T.bRminGate))       -- 45: call step1RminGate
  , .base (.BNE  .x10 .x0  (BitVec.ofNat 13 20))                   -- 46: if D[0] <= thresh -> epilogue (51)
  -- 4. fpCholExport(sb, m) [47..50]
  , .base (.ADDI .x10 .x19 (0   : BitVec 12))                      -- 47: sb
  , .base (.ADDI .x11 .x21 (0   : BitVec 12))                      -- 48: m
  , .base (.JAL  .x1  (relJalOff (myBase + 49) T.bCholExport))     -- 49: call fpCholExport
  , .base (.ADDI .x10 .x0  (0   : BitVec 12))                      -- 50: x10 = 0 (ready!)
  -- Epilogue [51..58] (8)
  , .base (.LD   .x1  .x18 (128 : BitVec 12))                      -- 51: restore ra
  , .base (.LD   .x19 .x18 (144 : BitVec 12))                      -- 52: restore x19
  , .base (.LD   .x20 .x18 (152 : BitVec 12))                      -- 53: restore x20
  , .base (.LD   .x21 .x18 (160 : BitVec 12))                      -- 54: restore x21
  , .base (.LD   .x22 .x18 (168 : BitVec 12))                      -- 55: restore x22
  , .base (.LD   .x23 .x18 (176 : BitVec 12))                      -- 56: restore x23
  , .base (.LD   .x18 .x18 (136 : BitVec 12))                      -- 57: restore x18 (last!)
  , .base (.JALR .x0  .x1  (0   : BitVec 12))                      -- 58: ret
  ]

theorem step1TrialCode_length (myBase : Nat) (T : Step1TrialBases) :
    (step1TrialCode myBase T).length = 59 := rfl

theorem step1TrialCode_encodable {myBase : Nat} {T : Step1TrialBases}
    (hmy : myBase + 59 < 2 ^ 17)
    (h1 : T.bLLL < 2 ^ 17) (h2 : T.bDivCheck < 2 ^ 17)
    (h3 : T.bRminGate < 2 ^ 17) (h4 : T.bCholExport < 2 ^ 17) :
    (step1TrialCode myBase T).all isEncodable = true := by
  clear hmy h1 h2 h3 h4
  unfold step1TrialCode
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    isEncodable, encodeInstr?, relBranchOff_even, relJalOff_even]
  repeat (first | exact rfl | constructor)

/-- Complete writable region of `step1TrialCode` (disjoint from `OFF_B_ORIG`, `OFF_P_LIMBS`,
`OFF_T_SQ`, `OFF_QCNT256`, `OFF_M_ACTIVE`, `OFF_S_P_SHIFT`, `OFF_S_TOP_SQ`, `sb + 0..16`, and Regions C/D). -/
def Step1TrialMod (sb k m outPtr a : Nat) : Prop :=
  InRange a (sb + OFF_S0_STK) (sb + OFF_S0_STK + 184) ∨
  LLLRangeMod sb k 0 m 1 a ∨
  Step1ExportMod sb m a ∨
  InRange a (sb + OFF_DIVTMP - 8) (sb + OFF_DIVTMP + 1920) ∨
  InRange a outPtr (outPtr + 8 * k)

/-- Worst-case cycle budget of `step1TrialCode`. -/
def cyStep1Trial (k m maxSwaps : Nat) : Nat :=
  ((2 * maxSwaps + m) * LLL_ITER_CYC + 100) + (50000 * k + 1500) + 3000 + (362000 * m + 160000) + 100

-- =====================================================================
-- Section 2: Clean Cholesky → Exporter Side-Condition Helpers
-- =====================================================================

/-- From `FPCholeskyInvGen` at `i = m` with `G = const` and `hgs_le`, extract `hMU_fit`, `hD_pos`, `hD_lt`. -/
private theorem chol_to_export_bounds {k m sh2 : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {M_sq : ℚ} {G : Nat → ℚ}
    (hm_k : m ≤ k) (hM_le : M_sq ≤ (2 : ℚ) ^ 500)
    (hgs_le : ∀ l (hl : l < k), gsSqQ B l hl ≤ M_sq)
    (hchol : FPCholeskyInvGen B MU D m 384 sh2 (136 / 100) G) :
    (∀ i j, j < i → i < m →
      -(2 ^ 384 : Int) + (2 ^ 258 : Int) ≤ MU i j ∧ MU i j ≤ (2 ^ 384 : Int) - (2 ^ 321 : Int)) ∧
    (∀ j < m, 0 < D j ∧ D j < (2 : Int) ^ 895) := by
  set P : ℚ := (2 : ℚ) ^ 384
  have hP_pos : (0 : ℚ) < P := by positivity
  constructor
  · intro i j hji him
    have hmu := hchol.hmu i j him hji
    have herr := hchol.hMU_err i j him hji
    have hGbig : G k * (8 : ℚ) ^ k * 10000 ≤ P := hchol.hG_big
    have habs : |(MU i j : ℚ) / P| ≤ 6 / 10 := by
      have htri := abs_sub_abs_le_abs_sub ((MU i j : ℚ) / P) (gsMuQ B i j (by omega) (by omega))
      have h1 : G j * (8 : ℚ) ^ j / P ≤ 1 / 1000 := by
        rw [div_le_iff₀ hP_pos]
        have hmul' : G j * (8 : ℚ) ^ j ≤ G k * (8 : ℚ) ^ k :=
          mul_le_mul (hchol.hG_mono j k (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega))
            (by positivity) (by linarith only [hchol.hG_ge1 k])
        have h1000' : G k * (8 : ℚ) ^ k * 1000 ≤ G k * (8 : ℚ) ^ k * 10000 :=
          mul_le_mul_of_nonneg_left (by norm_num) (mul_nonneg (by linarith only [hchol.hG_ge1 k]) (by positivity))
        have h1000 : G j * (8 : ℚ) ^ j * 1000 ≤ P :=
          (mul_le_mul_of_nonneg_right hmul' (by norm_num)).trans (h1000'.trans hGbig)
        have hdiv : (1 / 1000 : ℚ) * P = P / 1000 := by ring
        rw [hdiv, le_div_iff₀ (by norm_num : (0 : ℚ) < 1000)]; exact h1000
      have herr' : |(MU i j : ℚ) / P - gsMuQ B i j (by omega) (by omega)| ≤ 4 * (G j * (8 : ℚ) ^ j / P) := herr
      linarith only [htri, hmu, herr', h1]
    have hq_lo : -(6 / 10 : ℚ) * P ≤ (MU i j : ℚ) := by
      have := (abs_le.mp habs).1; rw [le_div_iff₀ hP_pos] at this; linarith only [this]
    have hq_hi : (MU i j : ℚ) ≤ (6 / 10 : ℚ) * P := by
      have := (abs_le.mp habs).2; rw [div_le_iff₀ hP_pos] at this; linarith only [this]
    have hbound1 : (-(2 ^ 384 : Int) + (2 ^ 258 : Int) : ℚ) ≤ -(6 / 10 : ℚ) * P := by
      push_cast; change -P + (2 : ℚ) ^ 258 ≤ -(6 / 10 : ℚ) * P
      have h1 : (2 : ℚ) ^ 258 ≤ (4 / 10 : ℚ) * P := by
        have hmul' : (2 : ℚ) ^ 258 * (2 : ℚ) ^ 126 = P :=
          (pow_add (2 : ℚ) 258 126).symm.trans (congrArg ((2 : ℚ) ^ ·) (by decide))
        have h2 : (1 : ℚ) ≤ (4 / 10 : ℚ) * (2 : ℚ) ^ 126 := by
          have : (10 : ℚ) ≤ (2 : ℚ) ^ 126 := le_trans (by norm_num : (10 : ℚ) ≤ (2 : ℚ) ^ 4) (pow_le_pow_right₀ (by norm_num) (by decide))
          linarith only [this]
        calc (2 : ℚ) ^ 258 = (2 : ℚ) ^ 258 * 1 := (mul_one _).symm
          _ ≤ (2 : ℚ) ^ 258 * ((4 / 10 : ℚ) * (2 : ℚ) ^ 126) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (4 / 10 : ℚ) * ((2 : ℚ) ^ 258 * (2 : ℚ) ^ 126) := by ring
          _ = (4 / 10 : ℚ) * P := by rw [hmul']
      calc -P + (2 : ℚ) ^ 258 ≤ -P + (4 / 10 : ℚ) * P := add_le_add (le_refl (-P)) h1
        _ = -(6 / 10 : ℚ) * P := by ring
    have hbound2 : (6 / 10 : ℚ) * P ≤ ((2 ^ 384 : Int) - (2 ^ 321 : Int) : ℚ) := by
      push_cast; change (6 / 10 : ℚ) * P ≤ P - (2 : ℚ) ^ 321
      have h1 : (2 : ℚ) ^ 321 ≤ (4 / 10 : ℚ) * P := by
        have hmul' : (2 : ℚ) ^ 321 * (2 : ℚ) ^ 63 = P :=
          (pow_add (2 : ℚ) 321 63).symm.trans (congrArg ((2 : ℚ) ^ ·) (by decide))
        have h2 : (1 : ℚ) ≤ (4 / 10 : ℚ) * (2 : ℚ) ^ 63 := by
          have : (10 : ℚ) ≤ (2 : ℚ) ^ 63 := le_trans (by norm_num : (10 : ℚ) ≤ (2 : ℚ) ^ 4) (pow_le_pow_right₀ (by norm_num) (by decide))
          linarith only [this]
        calc (2 : ℚ) ^ 321 = (2 : ℚ) ^ 321 * 1 := (mul_one _).symm
          _ ≤ (2 : ℚ) ^ 321 * ((4 / 10 : ℚ) * (2 : ℚ) ^ 63) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (4 / 10 : ℚ) * ((2 : ℚ) ^ 321 * (2 : ℚ) ^ 63) := by ring
          _ = (4 / 10 : ℚ) * P := by rw [hmul']
      calc (6 / 10 : ℚ) * P = P - (4 / 10 : ℚ) * P := by ring
        _ ≤ P - (2 : ℚ) ^ 321 := sub_le_sub (le_refl P) h1
    exact ⟨by exact_mod_cast le_trans hbound1 hq_lo, by exact_mod_cast le_trans hq_hi hbound2⟩
  · intro j hj
    have hpos := (fp_gen_D_pos hchol hj).2
    have herr := hchol.hD_err j hj
    have hgs := hgs_le j (by omega)
    have hgsS_le : gsSqS B j (by omega) sh2 ≤ M_sq := by
      unfold gsSqS
      have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ sh2 := one_le_pow₀ (by norm_num)
      exact le_trans (div_le_self (le_of_lt (bStar_props B hchol.hdet j (by omega)).2.1) h1) hgs
    have hDq_lt : (D j : ℚ) < (2 : ℚ) ^ 895 := by
      have hrel : (D j : ℚ) / (2 : ℚ) ^ 384 ≤ 2 * gsSqS B j (by omega) sh2 := by
        have h1 : G j * (8 : ℚ) ^ j / (2 : ℚ) ^ 384 ≤ 1 := by
          rw [div_le_one hP_pos]
          have hmul : G j * (8 : ℚ) ^ j ≤ G k * (8 : ℚ) ^ k :=
            mul_le_mul (hchol.hG_mono j k (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega))
              (by positivity) (by linarith only [hchol.hG_ge1 k])
          have h10000 : G k * (8 : ℚ) ^ k ≤ G k * (8 : ℚ) ^ k * 10000 :=
            le_mul_of_one_le_right (mul_nonneg (by linarith only [hchol.hG_ge1 k]) (by positivity)) (by norm_num)
          exact (hmul.trans h10000).trans hchol.hG_big
        have habs := (abs_le.mp herr).2
        have hgs_pos := gsSqS_pos B hchol.hdet (by omega : j < k) sh2
        have hmul2 : G j * (8 : ℚ) ^ j / (2 : ℚ) ^ 384 * gsSqS B j (by omega) sh2 ≤ gsSqS B j (by omega) sh2 := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hgs_pos.le
        linarith only [habs, hmul2]
      have hD_le : (D j : ℚ) ≤ 2 * M_sq * (2 : ℚ) ^ 384 := by
        rw [div_le_iff₀ hP_pos] at hrel
        exact hrel.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgsS_le (by norm_num)) hP_pos.le)
      have hD_le2 : (D j : ℚ) ≤ 2 * (2 : ℚ) ^ 500 * (2 : ℚ) ^ 384 :=
        hD_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le (by norm_num)) hP_pos.le)
      have hpow : 2 * (2 : ℚ) ^ 500 * (2 : ℚ) ^ 384 < (2 : ℚ) ^ 895 := by
        have h1 : 2 * (2 : ℚ) ^ 500 * (2 : ℚ) ^ 384 = (2 : ℚ) ^ 885 := by
          have ha : (2 : ℚ) * (2 : ℚ) ^ 500 = (2 : ℚ) ^ 501 := by rw [← pow_succ']
          rw [ha]; exact (pow_add (2 : ℚ) 501 384).symm.trans (congrArg ((2 : ℚ) ^ ·) (by decide))
        rw [h1]; exact pow_lt_pow_right₀ (by norm_num) (by decide)
      exact lt_of_le_of_lt hD_le2 hpow
    exact ⟨hpos, by exact_mod_cast hDq_lt⟩

-- =====================================================================
-- Section 3: Master Specification (`step1Trial_spec`)
-- =====================================================================

/-- Epilogue helper: `[51..58]` restores `ra, x19..x23, x18` from `sb + OFF_S0_STK + 128..184`,
preserving `x10` and `mem`, and jumps to `pcAt ret`. -/
theorem step1Trial_epilogue {regions : MemoryRegions} {image : Image}
    {myBase sb ret : Nat} {T : Step1TrialBases} {s0 sE : State}
    (hslice : SliceAt image myBase (step1TrialCode myBase T))
    (hmy : myBase + 59 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : sE.pc = pcAt (myBase + 51))
    (h18 : sE.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK))
    (hsave : ∀ i < 7, rdW sE (sb + OFF_S0_STK + 8 * (16 + i)) =
      match i with
      | 0 => pcAt ret
      | 1 => s0.getReg .x18
      | 2 => s0.getReg .x19
      | 3 => s0.getReg .x20
      | 4 => s0.getReg .x21
      | 5 => s0.getReg .x22
      | _ => s0.getReg .x23)
    (hcs_oth : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 →
      sE.getReg r = s0.getReg r)
    (hra0 : s0.getReg .x1 = pcAt ret) :
    ∃ sf : State, GuardedRuns regions image sE sf 8 8 ∧
      sf.pc = pcAt ret ∧ sf.mem = sE.mem ∧ sf.getReg .x10 = sE.getReg .x10 ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) := by
  have hstk : BufOk regions image (sb + OFF_S0_STK) 23 true :=
    mem.sub_bufOk (by unfold OFF_S0_STK; omega) (by unfold OFF_S0_STK REGION_AB_BYTES; omega)
  have hfl : ∀ t < 59, t < (step1TrialCode myBase T).length := fun t ht => by rw [step1TrialCode_length]; exact ht
  have ha : ∀ off : Nat, off < 2048 →
      BitVec.ofNat 64 (sb + OFF_S0_STK) + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (sb + OFF_S0_STK + off) := fun off ho => by
    rw [sext12_ofNat ho, bv64_add]
  obtain ⟨e1, re1, hp1, hm1, hx1, hr1⟩ := step_ld_buf_ex (regions := regions) (i := 16) (fetch_of_slice hslice (k := 51) (hfl 51 (by decide)) hpc) hpc hstk.toRead (by decide) (by rw [h18]; exact ha 128 (by decide)) (by decide)
  obtain ⟨e2, re2, hp2, hm2, hx19, hr2⟩ := step_ld_buf_ex (regions := regions) (i := 18) (fetch_of_slice hslice (k := 52) (hfl 52 (by decide)) hp1) hp1 hstk.toRead (by decide) (by rw [hr1 .x18 (by decide), h18]; exact ha 144 (by decide)) (by decide)
  obtain ⟨e3, re3, hp3, hm3, hx20, hr3⟩ := step_ld_buf_ex (regions := regions) (i := 19) (fetch_of_slice hslice (k := 53) (hfl 53 (by decide)) hp2) hp2 hstk.toRead (by decide) (by rw [hr2 .x18 (by decide), hr1 .x18 (by decide), h18]; exact ha 152 (by decide)) (by decide)
  obtain ⟨e4, re4, hp4, hm4, hx21, hr4⟩ := step_ld_buf_ex (regions := regions) (i := 20) (fetch_of_slice hslice (k := 54) (hfl 54 (by decide)) hp3) hp3 hstk.toRead (by decide) (by rw [hr3 .x18 (by decide), hr2 .x18 (by decide), hr1 .x18 (by decide), h18]; exact ha 160 (by decide)) (by decide)
  obtain ⟨e5, re5, hp5, hm5, hx22, hr5⟩ := step_ld_buf_ex (regions := regions) (i := 21) (fetch_of_slice hslice (k := 55) (hfl 55 (by decide)) hp4) hp4 hstk.toRead (by decide) (by rw [hr4 .x18 (by decide), hr3 .x18 (by decide), hr2 .x18 (by decide), hr1 .x18 (by decide), h18]; exact ha 168 (by decide)) (by decide)
  obtain ⟨e6, re6, hp6, hm6, hx23, hr6⟩ := step_ld_buf_ex (regions := regions) (i := 22) (fetch_of_slice hslice (k := 56) (hfl 56 (by decide)) hp5) hp5 hstk.toRead (by decide) (by rw [hr5 .x18 (by decide), hr4 .x18 (by decide), hr3 .x18 (by decide), hr2 .x18 (by decide), hr1 .x18 (by decide), h18]; exact ha 176 (by decide)) (by decide)
  obtain ⟨e7, re7, hp7, hm7, hx18, hr7⟩ := step_ld_buf_ex (regions := regions) (i := 17) (fetch_of_slice hslice (k := 57) (hfl 57 (by decide)) hp6) hp6 hstk.toRead (by decide) (by rw [hr6 .x18 (by decide), hr5 .x18 (by decide), hr4 .x18 (by decide), hr3 .x18 (by decide), hr2 .x18 (by decide), hr1 .x18 (by decide), h18]; exact ha 136 (by decide)) (by decide)
  have hx1_e7 : e7.getReg .x1 = pcAt ret := by
    rw [hr7 .x1 (by decide), hr6 .x1 (by decide), hr5 .x1 (by decide), hr4 .x1 (by decide), hr3 .x1 (by decide), hr2 .x1 (by decide), hx1, hsave 0 (by decide)]; rfl
  obtain ⟨sf, rret, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 58) (hfl 58 (by decide)) hp7) hp7 hx1_e7 hret
  refine ⟨sf, ((((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo rret,
    hpcf, hmf.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))),
    (hrf .x10).trans ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans
      ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans (hr1 .x10 (by decide)))))))),
    fun r hr => ?_⟩
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hrf .x1, hx1_e7, hra0]
  · exact (hrf .x8).trans ((hr7 .x8 (by decide)).trans ((hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans
      ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans
        ((hr1 .x8 (by decide)).trans (hcs_oth .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))
  · exact (hrf .x9).trans ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans
      ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans
        ((hr1 .x9 (by decide)).trans (hcs_oth .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))
  · rw [hrf .x18, hx18]; have : ∀ a, rdW e6 a = rdW sE a := fun a => by unfold rdW MachineState.getMem; rw [hm6, hm5, hm4, hm3, hm2, hm1]
    rw [this, hsave 1 (by decide)]; rfl
  · rw [hrf .x19, hr7 .x19 (by decide), hr6 .x19 (by decide), hr5 .x19 (by decide), hr4 .x19 (by decide), hr3 .x19 (by decide), hx19]
    have : ∀ a, rdW e1 a = rdW sE a := fun a => by unfold rdW MachineState.getMem; rw [hm1]
    rw [this, hsave 2 (by decide)]; rfl
  · rw [hrf .x20, hr7 .x20 (by decide), hr6 .x20 (by decide), hr5 .x20 (by decide), hr4 .x20 (by decide), hx20]
    have : ∀ a, rdW e2 a = rdW sE a := fun a => by unfold rdW MachineState.getMem; rw [hm2, hm1]
    rw [this, hsave 3 (by decide)]; rfl
  · rw [hrf .x21, hr7 .x21 (by decide), hr6 .x21 (by decide), hr5 .x21 (by decide), hx21]
    have : ∀ a, rdW e3 a = rdW sE a := fun a => by unfold rdW MachineState.getMem; rw [hm3, hm2, hm1]
    rw [this, hsave 4 (by decide)]; rfl
  · rw [hrf .x22, hr7 .x22 (by decide), hr6 .x22 (by decide), hx22]
    have : ∀ a, rdW e4 a = rdW sE a := fun a => by unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1]
    rw [this, hsave 5 (by decide)]; rfl
  · rw [hrf .x23, hr7 .x23 (by decide), hx23]
    have : ∀ a, rdW e5 a = rdW sE a := fun a => by unfold rdW MachineState.getMem; rw [hm5, hm4, hm3, hm2, hm1]
    rw [this, hsave 6 (by decide)]; rfl
  · exact (hrf .x24).trans ((hr7 .x24 (by decide)).trans ((hr6 .x24 (by decide)).trans ((hr5 .x24 (by decide)).trans
      ((hr4 .x24 (by decide)).trans ((hr3 .x24 (by decide)).trans ((hr2 .x24 (by decide)).trans
        ((hr1 .x24 (by decide)).trans (hcs_oth .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))
  · exact (hrf .x25).trans ((hr7 .x25 (by decide)).trans ((hr6 .x25 (by decide)).trans ((hr5 .x25 (by decide)).trans
      ((hr4 .x25 (by decide)).trans ((hr3 .x25 (by decide)).trans ((hr2 .x25 (by decide)).trans
        ((hr1 .x25 (by decide)).trans (hcs_oth .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))
  · exact (hrf .x26).trans ((hr7 .x26 (by decide)).trans ((hr6 .x26 (by decide)).trans ((hr5 .x26 (by decide)).trans
      ((hr4 .x26 (by decide)).trans ((hr3 .x26 (by decide)).trans ((hr2 .x26 (by decide)).trans
        ((hr1 .x26 (by decide)).trans (hcs_oth .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))
  · exact (hrf .x27).trans ((hr7 .x27 (by decide)).trans ((hr6 .x27 (by decide)).trans ((hr5 .x27 (by decide)).trans
      ((hr4 .x27 (by decide)).trans ((hr3 .x27 (by decide)).trans ((hr2 .x27 (by decide)).trans
        ((hr1 .x27 (by decide)).trans (hcs_oth .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))

/-- Transfer `LLLMathInv` across any memory modification that preserves `OFF_PB0`, `OFF_MU`,
`OFF_D`, `OFF_P_LIMBS`, and `OFF_PSI_ARR`! -/
private theorem nat_lt_two_pow_of_int {a n : Nat} (h : (a : Int) < (2 : Int) ^ n) : a < 2 ^ n := by
  have : ((a : Nat) : Int) < ((2 ^ n : Nat) : Int) := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  exact Int.ofNat_lt.mp this

theorem s1t_int_bounds_of_rat_abs_lt_two_pow {x : Int} {n : Nat} (h : |(x : ℚ)| < (2 : ℚ) ^ n) :
    -(2 ^ n : Int) ≤ x ∧ x < (2 ^ n : Int) := by
  rw [abs_lt] at h
  have h1 : ((-(2 ^ n : Int) : Int) : ℚ) < (x : ℚ) := by simpa only [Int.cast_neg, Int.cast_pow, Int.cast_ofNat] using h.1
  have h2 : (x : ℚ) < (((2 ^ n : Int) : Int) : ℚ) := by simpa only [Int.cast_pow, Int.cast_ofNat] using h.2
  exact ⟨le_of_lt (Int.cast_lt.mp h1), Int.cast_lt.mp h2⟩

private theorem getU_eq_getS_of_pos {s : State} {ptr L : Nat} (h : 0 < getS s ptr L) :
    (getU s ptr L : Int) = getS s ptr L := by
  unfold getS at h ⊢; dsimp only at h ⊢
  split_ifs at h ⊢ with hlt
  · rfl
  · exfalso
    have hlt2 : (getU s ptr L : Int) < (2 : Int) ^ (64 * L) := by exact_mod_cast getU_lt s ptr L
    have hneg : (getU s ptr L : Int) - (2 : Int) ^ (64 * L) < 0 := sub_neg.mpr hlt2
    exact not_lt.mpr (le_of_lt h) hneg

private theorem dBabaiMaxBit_congr (sTop : Nat) {D1 D2 : Nat → Nat} :
    ∀ m, (∀ j < m, D1 j = D2 j) → dBabaiMaxBit sTop D1 m = dBabaiMaxBit sTop D2 m
  | 0, _ => rfl
  | m + 1, h => by
      unfold dBabaiMaxBit
      rw [dBabaiMaxBit_congr sTop m (fun j hj => h j (by omega)), h m (by omega)]

private theorem dBabaiShift_congr (sTop : Nat) {D1 D2 : Nat → Nat} {m : Nat}
    (h : ∀ j < m, D1 j = D2 j) : dBabaiShift sTop D1 m = dBabaiShift sTop D2 m :=
  congrArg (· - 40) (dBabaiMaxBit_congr sTop m h)

theorem s1t_tri_lt_2080 {a b : Nat} (ha : a < 65) (hba : b < a) : a * (a - 1) / 2 + b < 2080 := by
  have := Nat.mul_le_mul (show a ≤ 64 by omega) (show a - 1 ≤ 63 by omega); omega

theorem s1t_rk_lt_4225 {r c k : Nat} (hk : k ≤ 65) (hr : r < 65) (hc : c < k) : r * k + c < 65 * 65 := by
  have := Nat.mul_le_mul (show r + 1 ≤ 65 by omega) hk; rw [Nat.add_mul, Nat.one_mul] at this; omega

private theorem kleinTri_le_2080 {m : Nat} (hm : m ≤ 65) : kleinTriWords m ≤ 2080 := by
  unfold kleinTriWords; have : m * (m - 1) ≤ 65 * 64 := Nat.mul_le_mul hm (by omega); omega

theorem s1t_inRange_sub {a lo1 hi1 lo2 hi2 : Nat} (h : InRange a lo1 hi1) (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) :
    InRange a lo2 hi2 := ⟨Nat.le_trans hlo h.1, Nat.lt_of_lt_of_le h.2 hhi⟩

private theorem s1t_not_export_stk {sb m i : Nat} (hm : m ≤ 65) (hi : i < 7) :
    ¬ Step1ExportMod sb m (sb + OFF_S0_STK + 8 * (16 + i)) := by
  have htri := kleinTri_le_2080 hm
  have hm2 : m * m ≤ 65 * 65 := Nat.mul_le_mul hm hm
  unfold Step1ExportMod InRange OFF_S0_STK OFF_DIVTMP OFF_M_KLEIN OFF_MU_BABAI OFF_D_BABAI OFF_D_BABAI_SHIFT OFF_KLEIN_PARAMS
  omega

private theorem not_step1ExportMod_of_lt {sb m a : Nat} (ha : a < sb + OFF_DIVTMP) :
    ¬ Step1ExportMod sb m a := by
  unfold Step1ExportMod InRange OFF_S0_STK OFF_DIVTMP OFF_M_KLEIN OFF_MU_BABAI OFF_D_BABAI OFF_D_BABAI_SHIFT OFF_KLEIN_PARAMS at *
  omega

private theorem not_step1ExportMod_of_psi_p {sb m a : Nat} (hm : m ≤ 65)
    (hlo : sb + OFF_P_LIMBS ≤ a) (hhi : a < sb + OFF_T_SQ) :
    ¬ Step1ExportMod sb m a := by
  have htri : kleinTriWords m ≤ 2080 := by
    unfold kleinTriWords; have : m * (m - 1) ≤ 65 * 64 := Nat.mul_le_mul hm (by omega); omega
  have hm2 : m * m ≤ 65 * 65 := Nat.mul_le_mul hm hm
  unfold Step1ExportMod InRange OFF_P_LIMBS OFF_T_SQ OFF_S0_STK OFF_DIVTMP OFF_M_KLEIN OFF_MU_BABAI OFF_D_BABAI OFF_D_BABAI_SHIFT OFF_KLEIN_PARAMS at *
  omega

theorem s1t_not_divOutMod_of_in_ab {sb outPtr k a : Nat}
    (hdisj : outPtr + 8 * k ≤ sb ∨ sb + REGION_AB_BYTES ≤ outPtr)
    (hlo : sb ≤ a) (hhi : a < sb + REGION_AB_BYTES)
    (hndiv : ¬ InRange a (sb + OFF_DIVTMP - 8) (sb + OFF_DIVTMP + 920)) :
    ¬ (InRange a (sb + OFF_DIVTMP - 8) (sb + OFF_DIVTMP + 920) ∨ InRange a outPtr (outPtr + 8 * k)) := by
  rintro (h | h)
  · exact hndiv h
  · unfold InRange at h; omega

theorem s1t_lllRangeMod_subset {sb k m a : Nat} (hmk : m ≤ k) (hk65 : k ≤ 65)
    (h : LLLRangeMod sb k 0 m 1 a) :
    (sb + OFF_FP_TB ≤ a ∧ a < sb + OFF_S0_STK + 72) ∨
    (sb + OFF_PSI_ARR ≤ a ∧ a < sb + OFF_T_SQ) := by
  unfold LLLRangeMod LLLBodyMod CholMod LovTestMod at h
  rcases h with h | h | h | ⟨i, _, him, hi⟩
  · left; unfold OFF_FP_TB OFF_S0_STK at *; omega
  · left; unfold OFF_FP_TB OFF_R_ROW OFF_MU OFF_DIVTMP OFF_S0_STK at *; omega
  · left; unfold fpSlotAddr OFF_FP_TB OFF_DIVTMP OFF_S0_STK at *; omega
  · have hi65 : i < 65 := by omega
    have hik : i * k + k ≤ 65 * 65 := by
      have := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
    rcases hi with h | h | ⟨_, h⟩
    · unfold SizeRedMod at h
      rcases h with h | h | h | h | h | ⟨_, h⟩
      · left; unfold OFF_FP_TB OFF_DIVTMP OFF_S0_STK at *; omega
      · left; unfold fpSlotAddr OFF_FP_TB OFF_S0_STK at *; omega
      · left; unfold OFF_FP_TB OFF_BTMP OFF_S0_STK at *; omega
      · left; unfold bEntryAddr OFF_FP_TB OFF_PB0 OFF_S0_STK at *; omega
      · left; unfold OFF_FP_TB OFF_MU_ROW OFF_S0_STK at *; omega
      · right; unfold psiEntryAddr OFF_PSI_ARR OFF_T_SQ at *; omega
    · unfold StoreRowMod at h
      rcases h with h | ⟨j, hji, h⟩ | h
      · left; unfold OFF_FP_TB OFF_DIVTMP OFF_S0_STK at *; omega
      · left
        have htri : i * (i - 1) / 2 + j < 2080 := by have := Nat.mul_le_mul (show i ≤ 64 by omega) (show i - 1 ≤ 63 by omega); omega
        unfold muTriAddr OFF_FP_TB OFF_MU OFF_S0_STK at *; omega
      · left; unfold dEntryAddr OFF_FP_TB OFF_D OFF_S0_STK at *; omega
    · unfold SwapRowsMod at h
      rcases h with h | h | ⟨_, h | h⟩
      · left
        have hprev : (i - 1) * k + k ≤ 65 * 65 := by
          have := Nat.mul_le_mul (show i - 1 + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
        unfold bEntryAddr OFF_FP_TB OFF_PB0 OFF_S0_STK at *; omega
      · left; unfold bEntryAddr OFF_FP_TB OFF_PB0 OFF_S0_STK at *; omega
      · right; unfold psiEntryAddr OFF_PSI_ARR OFF_T_SQ at *; omega
      · right; unfold psiEntryAddr OFF_PSI_ARR OFF_T_SQ at *; omega

theorem s1t_lllMathInv_congr {k sb m lo hi sh2 p : Nat}
    {B_init : Fin k → Fin k → Int} {psi_init : Nat → Nat}
    {M_sq S1 : ℚ} {G : Nat → ℚ} {i : Nat} {s1 s2 : State}
    (hB : ∀ r < m, ∀ c < k, getS s2 (bEntryAddr sb k r c) 4 = getS s1 (bEntryAddr sb k r c) 4)
    (hMU : ∀ a < i, ∀ b < a, getS s2 (muTriAddr sb a b) 7 = getS s1 (muTriAddr sb a b) 7)
    (hD : ∀ a < i, getS s2 (dEntryAddr sb a) 14 = getS s1 (dEntryAddr sb a) 14)
    (hP : getU s2 (sb + OFF_P_LIMBS) 4 = getU s1 (sb + OFF_P_LIMBS) 4)
    (hpsi : ∀ r < m, getU s2 (psiEntryAddr sb r) 4 = getU s1 (psiEntryAddr sb r) 4)
    (hI : LLLMathInv sb m lo hi sh2 1 p B_init psi_init M_sq S1 G i s1) :
    LLLMathInv sb m lo hi sh2 1 p B_init psi_init M_sq S1 G i s2 := by
  have hmat : stateToMat sb m B_init s2 = stateToMat sb m B_init s1 := by
    funext r c; dsimp only [stateToMat]; split_ifs with hr
    · exact hB r.val hr c.val c.isLt
    · rfl
  dsimp only [LLLMathInv] at hI ⊢
  rw [hmat]
  refine ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1, ?_, ?_⟩
  · have hc := hI.2.2.2.2.2.2.1
    exact ⟨hc.hi, hc.hdet, hc.halpha_ge, hc.halpha_le, hc.hG_ge1, hc.hG_mono, hc.hG_big,
      hc.hlow0, hc.hmu, hc.hlov,
      fun j hj => by rw [hD j hj]; exact hc.hD_err j hj,
      fun a b ha hb => by rw [hMU a ha b hb]; exact hc.hMU_err a b ha hb⟩
  · intro hne
    obtain ⟨hp0, hplt, hpU, hp0', hmk, U, hUB, hUpsi⟩ := hI.2.2.2.2.2.2.2 hne
    exact ⟨hp0, hplt, hP.trans hpU, hp0', hmk, U, hUB, fun r hr => by dsimp only; rw [hpsi r hr]; exact hUpsi r hr⟩


/-- Tail of `step1TrialCode` (`[43..58]`): runs `step1RminGate`, aborts with `x10 = 1#64` if `D[0] ≤ thresh`,
else calls `fpCholExport` and returns `x10 = 0#64` with full `KleinNDMemValid` + `Babai.Init` tables. -/
theorem step1Trial_tail {regions : MemoryRegions} {image : Image}
    {myBase sb k m outPtr sp p maxSwaps ret cyc0 : Nat} {T : Step1TrialBases} {s0 sL sR : State}
    {B_init : Fin k → Fin k → Int} {psi_init : Nat → Nat} {M_sq S1 : ℚ}
    (hslice : SliceAt image myBase (step1TrialCode myBase T))
    (hT : T.SlicesOk image) (hmy : myBase + 59 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hm1 : 1 ≤ m) (hm_k : m ≤ k) (hk65 : k ≤ 65) (hm65 : m ≤ 65)
    (hsp_le : sp ≤ 139) (hM_le : M_sq ≤ (2 : ℚ) ^ 500)
    (hp_lt : p < 2 ^ 144) (hp_mem : getU s0 (sb + OFF_P_LIMBS) 4 = p)
    (hdet_lt : getU s0 sb 2 < 2 ^ 105)
    (hsTop_pos : 0 < getU s0 (sb + OFF_S_TOP_SQ) 2)
    (hsTop_lt : getU s0 (sb + OFF_S_TOP_SQ) 2 < 2 ^ 124)
    (hN_post : ∀ s_post : State,
      LLLMathInv sb m 0 m (2 * sp) 1 p B_init psi_init M_sq S1 (fun _ => 1) m s_post →
      ((p * p * (getU s0 sb 2 + 1)) * 2 ^ 384) / 2 ^ (2 * sp + 38) < getU s_post (dEntryAddr sb 0) 14 →
      ∀ j < m,
        let N := ((getU s_post (dEntryAddr sb j) 14 * PI_136) / 2 ^ 384) / getU s0 (sb + OFF_S_TOP_SQ) 2
        2 ^ 76 ≤ N ∧ N < 2 ^ 104)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hra : s0.getReg .x1 = pcAt ret)
    (hInvL : LLLMathInv sb m 0 m (2 * sp) 1 p B_init psi_init M_sq S1 (fun _ => 1) m sL)
    (hmem_sL_s0 : MemExcept s0 sL (fun a => InRange a (sb + OFF_S0_STK + 128) (sb + OFF_S0_STK + 184) ∨ LLLRangeMod sb k 0 m 1 a))
    (h18_sL : sL.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK))
    (h19_sL : sL.getReg .x19 = BitVec.ofNat 64 sb)
    (h21_sL : sL.getReg .x21 = BitVec.ofNat 64 m)
    (h23_sL : sL.getReg .x23 = BitVec.ofNat 64 (2 * sp))
    (hsave_sL : ∀ i < 7, rdW sL (sb + OFF_S0_STK + 8 * (16 + i)) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22
                   | _ => s0.getReg .x23)
    (hcs_oth_sL : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 →
      sL.getReg r = s0.getReg r)
    (hrunR : GuardedRunsLe regions image s0 sR cyc0 cyc0)
    (hcycR : cyc0 ≤ ((2 * maxSwaps + m) * LLL_ITER_CYC + 100) + (50000 * k + 1500) + 45)
    (hpR : sR.pc = pcAt (myBase + 43))
    (hcsR : ∀ r, IsCalleeSaved r → r ≠ .x1 → sR.getReg r = sL.getReg r)
    (hmemR_sL : MemExcept sL sR (fun a => InRange a (sb + OFF_DIVTMP - 8) (sb + OFF_DIVTMP + 920))) :
    let detSq := getU s0 sb 2
    let thresh := ((p * p * (detSq + 1)) * 2 ^ 384) / 2 ^ (2 * sp + 38)
    let sTop := getU s0 (sb + OFF_S_TOP_SQ) 2
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (cyStep1Trial k m maxSwaps) (cyStep1Trial k m maxSwaps) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (Step1TrialMod sb k m outPtr) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      ( (sf.getReg .x10 = 1#64 ∧
          (LLLEarlyInv sb m (2 * sp) p B_init psi_init M_sq sf ∨
           (LLLMathInv sb m 0 m (2 * sp) 1 p B_init psi_init M_sq S1 (fun _ => 1) m sf ∧
            getU sf (dEntryAddr sb 0) 14 ≤ thresh))) ∨
        (sf.getReg .x10 = 0#64 ∧
          LLLMathInv sb m 0 m (2 * sp) 1 p B_init psi_init M_sq S1 (fun _ => 1) m sf ∧
          thresh < getU sf (dEntryAddr sb 0) 14 ∧
          let Dfn : Nat → Nat := fun j => getU sf (dEntryAddr sb j) 14
          let dsh := dBabaiShift sTop Dfn m
          let M_Klein : Nat → Nat → Int := fun i j => (-(getS sf (muTriAddr sb i j) 7) + (2 : Int) ^ 257) / (2 : Int) ^ 258
          let params : Nat → KleinCoordParam := fun j => step1KleinParam (Dfn j) sTop
          (∀ outZPtr, BufOk regions image outZPtr m true →
            (outZPtr + 8 * m ≤ sb + KLEIN_OFF_M ∨ sb + KLEIN_OFF_QCNT + 32 ≤ outZPtr) →
            KleinNDMemValid regions image sf sb outZPtr m M_Klein params) ∧
          (∀ j r, j < m → r < m →
            if r < j then
              (rdW sf (muBabaiAddr sb m j r)).toInt = (getS sf (muTriAddr sb j r) 7 + (2 : Int) ^ 320) / (2 : Int) ^ 321
            else rdW sf (muBabaiAddr sb m j r) = 0#64) ∧
          rdW sf (sb + OFF_D_BABAI_SHIFT) = BitVec.ofNat 64 dsh ∧
          (∀ j < m, rdW sf (dBabaiAddr sb j) = BitVec.ofNat 64 (Dfn j / 2 ^ dsh) ∧ Dfn j / 2 ^ dsh < 2 ^ 41) ∧
          (2 * sTop * 2 ^ 352) / 2 ^ dsh < 2 ^ 41) ) := by
  intro detSq thresh sTop
  have hsb_lt := mem.hsb_lt
  have hfl : ∀ t < 59, t < (step1TrialCode myBase T).length := fun t ht => by rw [step1TrialCode_length]; exact ht
  have hstk : BufOk regions image (sb + OFF_S0_STK) 23 true :=
    mem.sub_bufOk (by unfold OFF_S0_STK; omega) (by unfold OFF_S0_STK REGION_AB_BYTES; omega)
  let savedW : Nat → BitVec 64 := fun i =>
    match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                 | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22
                 | _ => s0.getReg .x23
  -- Call 3: step1RminGate(sb, sh2) [43..45]
  obtain ⟨g1, rg1, hpg1, hmg1, hx10_g1, hrg1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 43) (hfl 43 (by decide)) hpR) hpR (by decide)
  obtain ⟨g2, rg2, hpg2, hmg2, hx11_g2, hrg2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 44) (hfl 44 (by decide)) hpg1) hpg1 (by decide)
  obtain ⟨g3, rg3, hpg3, hmg3, hx1_g3, hrg3⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 45) (hfl 45 (by decide)) hpg2) hpg2
    (pcAt_jl_small (by omega) (by have := hT.hbRminGate; omega)) (by decide)
  have hmg3_R : g3.mem = sR.mem := hmg3.trans (hmg2.trans hmg1)
  have hmem_g3_s0 : MemExcept s0 g3 (fun a => InRange a (sb + OFF_S0_STK + 128) (sb + OFF_S0_STK + 184) ∨
      LLLRangeMod sb k 0 m 1 a ∨ InRange a (sb + OFF_DIVTMP - 8) (sb + OFF_DIVTMP + 920)) := fun a ha hn => by
    have h1 : rdW g3 a = rdW sR a := by unfold rdW MachineState.getMem; rw [hmg3_R]
    rw [h1, hmemR_sL.rdW_eq ha (fun h => hn (Or.inr (Or.inr h))),
        hmem_sL_s0.rdW_eq ha (fun h => h.elim (fun h1 => hn (Or.inl h1)) (fun h2 => hn (Or.inr (Or.inl h2))))]
  have hp_g3 : getU g3 (sb + OFF_P_LIMBS) 4 = p :=
    (getU_congr fun w hw => hmem_g3_s0.rdW_eq (by have := (mem.sub_bufOk (byteOff := OFF_P_LIMBS) (words := 4)
      (by unfold OFF_P_LIMBS; omega) (by unfold OFF_P_LIMBS REGION_AB_BYTES; omega)).lt_pow64; clear * - this hw; omega)
      (by rintro (h | h | h)
          · unfold InRange OFF_P_LIMBS OFF_S0_STK at h; clear * - h hw; omega
          · have := s1t_lllRangeMod_subset hm_k hk65 h; unfold OFF_FP_TB OFF_S0_STK OFF_P_LIMBS OFF_PSI_ARR OFF_T_SQ at this; clear * - this hw; omega
          · unfold InRange OFF_P_LIMBS OFF_DIVTMP at h; clear * - h hw; omega)).trans hp_mem
  have hdet_g3 : getU g3 sb 2 = detSq :=
    getU_congr fun w hw => hmem_g3_s0.rdW_eq (by clear * - hsb_lt hw; unfold REGION_AB_BYTES at hsb_lt; omega)
      (by rintro (h | h | h)
          · unfold InRange OFF_S0_STK at h; clear * - h hw; omega
          · have := s1t_lllRangeMod_subset hm_k hk65 h; unfold OFF_FP_TB OFF_S0_STK OFF_PSI_ARR OFF_T_SQ at this; clear * - this hw; omega
          · unfold InRange OFF_DIVTMP at h; clear * - h hw; omega)
  obtain ⟨sG, rG, hpG, hmemG, hcsG, hx10_G⟩ := step1RminGate_spec (sh2 := 2 * sp) (ret := myBase + 46) hT.hRminGate hT.hL.hB hT.hbRminGate mem
    (by clear * - hsp_le; omega) (by rw [hp_g3]; exact hp_lt) (by rw [hdet_g3]; exact hdet_lt) (ret_lt_pow64_of_small (by omega)) hpg3
    hx1_g3
    (by rw [hrg3 .x10 (by decide), hrg2 .x10 (by decide), hx10_g1, hcsR .x19 (by decide) (by decide), h19_sL])
    (by rw [hrg3 .x11 (by decide), hx11_g2, hrg1 .x23 (by decide), hcsR .x23 (by decide) (by decide), h23_sL])
  have hcs_sG : ∀ r, IsCalleeSaved r → r ≠ .x1 → sG.getReg r = sL.getReg r := fun r hr h1 =>
    (hcsG r hr).trans ((hrg3 r h1).trans ((hrg2 r (s1t_cs_ne hr).2.2.2.2.1).trans ((hrg1 r (s1t_cs_ne hr).2.2.2.1).trans (hcsR r hr h1))))
  have hmem_sG_sL : MemExcept sL sG (fun a => InRange a (sb + OFF_DIVTMP - 8) (sb + OFF_DIVTMP + 920)) := fun a ha hn => by
    rw [hmemG a ha (by unfold InRange at hn; clear * - hn; omega)]
    have : rdW g3 a = rdW sR a := by unfold rdW MachineState.getMem; rw [hmg3_R]
    rw [this, hmemR_sL.rdW_eq ha hn]
  have hInv_sG : LLLMathInv sb m 0 m (2 * sp) 1 p B_init psi_init M_sq S1 (fun _ => 1) m sG :=
    s1t_lllMathInv_congr
      (fun r hr c hc => getS_congr fun w hw => hmem_sG_sL.rdW_eq
        (by have := (mem.bEntry_ok (j := r) (i := c) hk65 (by omega) hc).lt_pow64; clear * - this hw; omega)
        (by have hmul : r * k + c < 65 * 65 := by have := Nat.mul_le_mul (show r + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
            unfold InRange bEntryAddr OFF_PB0 OFF_DIVTMP; clear * - hmul hw; omega))
      (fun a ha b hba => getS_congr fun w hw => hmem_sG_sL.rdW_eq
        (by have := (mem.muTri_ok (i := a) (j := b) (by omega) hba).lt_pow64; clear * - this hw; omega)
        (by have htri : a * (a - 1) / 2 + b < 2080 := by have := Nat.mul_le_mul (show a ≤ 64 by omega) (show a - 1 ≤ 63 by omega); omega
            unfold InRange muTriAddr OFF_MU OFF_DIVTMP; clear * - htri hw; omega))
      (fun a ha => getS_congr fun w hw => hmem_sG_sL.rdW_eq
        (by have := (mem.dEntry_ok (j := a) (by omega)).lt_pow64; clear * - this hw; omega)
        (by unfold InRange dEntryAddr OFF_D OFF_DIVTMP; clear * - ha hm65 hw; omega))
      (getU_congr fun w hw => hmem_sG_sL.rdW_eq
        (by have := (mem.sub_bufOk (byteOff := OFF_P_LIMBS) (words := 4) (by unfold OFF_P_LIMBS; omega) (by unfold OFF_P_LIMBS REGION_AB_BYTES; omega)).lt_pow64; clear * - this hw; omega)
        (by unfold InRange OFF_P_LIMBS OFF_DIVTMP; clear * - hw; omega))
      (fun r hr => getU_congr fun w hw => hmem_sG_sL.rdW_eq
        (by have := (mem.psiEntry_ok (j := r) (by omega)).lt_pow64; clear * - this hw; omega)
        (by unfold InRange psiEntryAddr OFF_PSI_ARR OFF_DIVTMP; clear * - hr hm65 hw; omega))
      hInvL
  have hD0_g3 : getU g3 (dEntryAddr sb 0) 14 = getU sG (dEntryAddr sb 0) 14 :=
    (getU_congr fun w hw => hmemG _ (by have := (mem.dEntry_ok (j := 0) (by decide)).lt_pow64; clear * - this hw; omega)
      (by unfold dEntryAddr OFF_D OFF_DIVTMP; clear * - hw; omega)).symm
  have hsave_sG : ∀ i < 7, rdW sG (sb + OFF_S0_STK + 8 * (16 + i)) = savedW i := fun i hi => by
    rw [hmem_sG_sL.rdW_eq (by have := hstk.lt_pow64; clear * - this hi; omega) (by unfold InRange OFF_S0_STK OFF_DIVTMP; clear * - hi; omega)]
    exact hsave_sL i hi
  have hrun_sG := (hrunR.thenDo (GuardedRunsLe.of_exact ((rg1.thenDo rg2).thenDo rg3))).thenDo rG
  rw [hp_g3, hdet_g3, hD0_g3] at hx10_G
  by_cases hle : getU sG (dEntryAddr sb 0) 14 ≤ thresh
  · -- Abort: x10 = 1#64 -> branch 46 taken to epilogue (51)!
    rw [if_pos hle] at hx10_G
    obtain ⟨j1, rj1, hpj1, hmj1, hrj1⟩ := step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 46) (hfl 46 (by decide)) hpG) hpG
      (by rw [hx10_G, getReg_x0]; decide)
      (by rw [show (BitVec.ofNat 13 20) = BitVec.ofNat 13 (4 * 5) by decide]; exact s1t_pcAt_br myBase hmy (by decide) (by decide))
    obtain ⟨sf, repi, hpcf, hmf, hx10_f, hcsf⟩ := step1Trial_epilogue hslice hmy mem hret hpj1
      ((hrj1 .x18).trans ((hcs_sG .x18 (by decide) (by decide)).trans h18_sL))
      (fun i hi => by unfold rdW MachineState.getMem; rw [hmj1]; exact hsave_sG i hi)
      (fun r hr h1 h18 h19 h20 h21 h22 h23 => (hrj1 r).trans ((hcs_sG r hr h1).trans (hcs_oth_sL r hr h1 h18 h19 h20 h21 h22 h23))) hra
    have hmf_sG : sf.mem = sG.mem := hmf.trans hmj1
    have hInv_sf : LLLMathInv sb m 0 m (2 * sp) 1 p B_init psi_init M_sq S1 (fun _ => 1) m sf :=
      s1t_lllMathInv_congr
        (fun _ _ _ _ => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf_sG])
        (fun _ _ _ _ => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf_sG])
        (fun _ _ => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf_sG])
        (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf_sG])
        (fun _ _ => getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf_sG]) hInv_sG
    have hD0_sf : getU sf (dEntryAddr sb 0) 14 = getU sG (dEntryAddr sb 0) 14 :=
      getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf_sG]
    refine ⟨sf, ((hrun_sG.thenDo (GuardedRunsLe.of_exact rj1)).thenDo (GuardedRunsLe.of_exact repi)).mono
      (by clear * - hcycR; unfold cyStep1Trial; omega) (by clear * - hcycR; unfold cyStep1Trial; omega),
      hpcf,
      fun a ha hn => by
        have : rdW sf a = rdW sG a := by unfold rdW MachineState.getMem; rw [hmf_sG]
        rw [this,
            hmem_sG_sL.rdW_eq ha (fun h => hn (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InRange at h ⊢; clear * - h; omega)))))),
            hmem_sL_s0.rdW_eq ha (fun h => h.elim (fun h1 => hn (Or.inl (by unfold InRange at h1 ⊢; clear * - h1; omega))) (fun h2 => hn (Or.inr (Or.inl h2))))],
      hcsf, Or.inl ⟨hx10_f.trans ((hrj1 .x10).trans hx10_G), Or.inr ⟨hInv_sf, hD0_sf.symm ▸ hle⟩⟩⟩
  · -- Pass r_min gate (`thresh < D[0]`): branch 46 not taken -> call fpCholExport(sb, m) [47..50]
    rw [if_neg hle] at hx10_G
    have hgt : thresh < getU sG (dEntryAddr sb 0) 14 := Nat.lt_of_not_ge hle
    obtain ⟨j0, rj0, hpj0, hmj0, hrj0⟩ := step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 46) (hfl 46 (by decide)) hpG) hpG
      (by rw [hx10_G, getReg_x0])
    obtain ⟨x1', rx1', hpx1', hmx1', hx10_x1, hrx1'⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 47) (hfl 47 (by decide)) hpj0) hpj0 (by decide)
    obtain ⟨x2', rx2', hpx2', hmx2', hx11_x2, hrx2'⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 48) (hfl 48 (by decide)) hpx1') hpx1' (by decide)
    obtain ⟨x3', rx3', hpx3', hmx3', hx1_x3, hrx3'⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 49) (hfl 49 (by decide)) hpx2') hpx2'
      (pcAt_jl_small (by clear * - hmy; omega) (by have := hT.hbCholExport; clear * - this; omega)) (by decide)
    have hmx3_G : x3'.mem = sG.mem := hmx3'.trans (hmx2'.trans (hmx1'.trans hmj0))
    have hchol_bounds := chol_to_export_bounds hm_k hM_le hInv_sG.2.2.2.1 hInv_sG.2.2.2.2.2.2.1
    have hD_x3_eq : ∀ j, getU x3' (dEntryAddr sb j) 14 = getU sG (dEntryAddr sb j) 14 := fun j =>
      getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmx3_G]
    have hD_sG_eq_getS : ∀ j < m, (getU sG (dEntryAddr sb j) 14 : Int) = getS sG (dEntryAddr sb j) 14 := fun j hj =>
      getU_eq_getS_of_pos (hchol_bounds.2 j hj).1
    have hsTop_x3 : getU x3' (sb + OFF_S_TOP_SQ) 2 = sTop :=
      getU_congr fun w hw => by
        have h1 : rdW x3' (sb + OFF_S_TOP_SQ + 8 * w) = rdW sG (sb + OFF_S_TOP_SQ + 8 * w) := by unfold rdW MachineState.getMem; rw [hmx3_G]
        have hlt64 : sb + OFF_S_TOP_SQ + 8 * w < 2 ^ 64 := by
          have := (mem.sub_bufOk (byteOff := OFF_S_TOP_SQ) (words := 2) (by clear * -; unfold OFF_S_TOP_SQ; omega) (by clear * -; unfold OFF_S_TOP_SQ REGION_AB_BYTES; omega)).lt_pow64
          clear * - this hw; omega
        rw [h1, hmem_sG_sL.rdW_eq hlt64 (by unfold InRange OFF_S_TOP_SQ OFF_DIVTMP; clear * - hw; omega),
            hmem_sL_s0.rdW_eq hlt64 (by rintro (h | h)
                                        · unfold InRange OFF_S_TOP_SQ OFF_S0_STK at h; clear * - h hw; omega
                                        · have := s1t_lllRangeMod_subset hm_k hk65 h; unfold OFF_FP_TB OFF_S0_STK OFF_S_TOP_SQ OFF_PSI_ARR OFF_T_SQ at this; clear * - this hw; omega)]
    obtain ⟨sX, rX, hpX, hmemX, hcsX, hKleinX, hMuBX, hShX, hDBX, hCsX⟩ := fpCholExport_spec (ret := myBase + 50)
      hT.hCholExport hT.hE hT.hbCholExport mem hm1 hm65 (ret_lt_pow64_of_small (by clear * - hmy; omega))
      (fun i j hji him => by
        have : getS x3' (muTriAddr sb i j) 7 = getS sG (muTriAddr sb i j) 7 := getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmx3_G]
        rw [this]; exact hchol_bounds.1 i j hji him)
      (by rw [hsTop_x3]; exact hsTop_pos) (by rw [hsTop_x3]; exact hsTop_lt)
      (fun j hj => by rw [hD_x3_eq j]; exact Int.ofNat_lt.mp ((hD_sG_eq_getS j hj).symm ▸ (hchol_bounds.2 j hj).1))
      (fun j hj => by rw [hD_x3_eq j]; exact nat_lt_two_pow_of_int ((hD_sG_eq_getS j hj).symm ▸ (hchol_bounds.2 j hj).2))
      (fun j hj => by rw [hD_x3_eq j, hsTop_x3]; exact hN_post sG hInv_sG hgt j hj)
      hpx3' hx1_x3
      (by rw [hrx3' .x10 (by decide), hrx2' .x10 (by decide), hx10_x1, hrj0 .x19, hcs_sG .x19 (by decide) (by decide), h19_sL])
      (by rw [hrx3' .x11 (by decide), hx11_x2, hrx1' .x21 (by decide), hrj0 .x21, hcs_sG .x21 (by decide) (by decide), h21_sL])
    obtain ⟨z0, rz0, hpz0, hmz0, hx10_z0, hrz0⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 50) (hfl 50 (by decide)) hpX) hpX (by decide)
    have hcs_z0 : ∀ r, IsCalleeSaved r → r ≠ .x1 → z0.getReg r = sL.getReg r := fun r hr h1 =>
      (hrz0 r (s1t_cs_ne hr).2.2.2.1).trans ((hcsX r hr).trans ((hrx3' r h1).trans
        ((hrx2' r (s1t_cs_ne hr).2.2.2.2.1).trans ((hrx1' r (s1t_cs_ne hr).2.2.2.1).trans ((hrj0 r).trans (hcs_sG r hr h1))))))
    have hsave_z0 : ∀ i < 7, rdW z0 (sb + OFF_S0_STK + 8 * (16 + i)) = savedW i := fun i hi => by
      have h1 : rdW z0 (sb + OFF_S0_STK + 8 * (16 + i)) = rdW sX (sb + OFF_S0_STK + 8 * (16 + i)) := by unfold rdW MachineState.getMem; rw [hmz0]
      rw [h1, hmemX.rdW_eq (by have := hstk.lt_pow64; clear * - this hi; omega) (s1t_not_export_stk hm65 hi)]
      have h2 : rdW x3' (sb + OFF_S0_STK + 8 * (16 + i)) = rdW sG (sb + OFF_S0_STK + 8 * (16 + i)) := by unfold rdW MachineState.getMem; rw [hmx3_G]
      rw [h2]; exact hsave_sG i hi
    obtain ⟨sf, repi, hpcf, hmf, hx10_f, hcsf⟩ := step1Trial_epilogue hslice hmy mem hret hpz0
      ((hcs_z0 .x18 (by decide) (by decide)).trans h18_sL) hsave_z0
      (fun r hr h1 h18 h19 h20 h21 h22 h23 => (hcs_z0 r hr h1).trans (hcs_oth_sL r hr h1 h18 h19 h20 h21 h22 h23)) hra
    have hmf_sX : sf.mem = sX.mem := hmf.trans hmz0
    have hmem_sf_sG : MemExcept sG sf (Step1ExportMod sb m) := fun a ha hn => by
      have h1 : rdW sf a = rdW sX a := by unfold rdW MachineState.getMem; rw [hmf_sX]
      have h2 : rdW x3' a = rdW sG a := by unfold rdW MachineState.getMem; rw [hmx3_G]
      rw [h1, hmemX.rdW_eq ha hn, h2]
    have hp_buf := mem.sub_bufOk (byteOff := OFF_P_LIMBS) (words := 4) (by clear * -; unfold OFF_P_LIMBS; omega) (by clear * -; unfold OFF_P_LIMBS REGION_AB_BYTES; omega)
    have hInv_sf : LLLMathInv sb m 0 m (2 * sp) 1 p B_init psi_init M_sq S1 (fun _ => 1) m sf :=
      s1t_lllMathInv_congr
        (fun r hr c hc => getS_congr fun w hw => hmem_sf_sG.rdW_eq
          (by have := (mem.bEntry_ok (j := r) (i := c) hk65 (Nat.lt_of_lt_of_le hr hm_k) hc).lt_pow64; clear * - this hw; omega)
          (not_step1ExportMod_of_lt (by have hmul := s1t_rk_lt_4225 hk65 (Nat.lt_of_lt_of_le hr hm65) hc
                                        unfold bEntryAddr OFF_PB0 OFF_DIVTMP; clear * - hmul hw; omega)))
        (fun a ha b hba => getS_congr fun w hw => hmem_sf_sG.rdW_eq
          (by have := (mem.muTri_ok (i := a) (j := b) (Nat.lt_of_lt_of_le ha hm65) hba).lt_pow64; clear * - this hw; omega)
          (not_step1ExportMod_of_lt (by have htri := s1t_tri_lt_2080 (Nat.lt_of_lt_of_le ha hm65) hba
                                        unfold muTriAddr OFF_MU OFF_DIVTMP; clear * - htri hw; omega)))
        (fun a ha => getS_congr fun w hw => hmem_sf_sG.rdW_eq
          (by have := (mem.dEntry_ok (j := a) (Nat.lt_of_lt_of_le ha hm65)).lt_pow64; clear * - this hw; omega)
          (not_step1ExportMod_of_lt (by unfold dEntryAddr OFF_D OFF_DIVTMP; clear * - ha hm65 hw; omega)))
        (getU_congr fun w hw => hmem_sf_sG.rdW_eq
          (by have := hp_buf.lt_pow64; clear * - this hw; omega)
          (not_step1ExportMod_of_psi_p hm65 (by clear * - hw; omega) (by unfold OFF_P_LIMBS OFF_T_SQ; clear * - hw; omega)))
        (fun r hr => getU_congr fun w hw => hmem_sf_sG.rdW_eq
          (by have := (mem.psiEntry_ok (j := r) (Nat.lt_of_lt_of_le hr hm65)).lt_pow64; clear * - this hw; omega)
          (not_step1ExportMod_of_psi_p hm65 (by unfold psiEntryAddr OFF_PSI_ARR OFF_P_LIMBS; clear * - hw; omega)
            (by unfold psiEntryAddr OFF_PSI_ARR OFF_T_SQ; clear * - hr hm65 hw; omega)))
        hInv_sG
    have hD_sf_x3 : ∀ j < m, getU sf (dEntryAddr sb j) 14 = getU x3' (dEntryAddr sb j) 14 := fun j hj =>
      getU_congr fun w hw => by
        rw [hmem_sf_sG.rdW_eq (by have := (mem.dEntry_ok (j := j) (Nat.lt_of_lt_of_le hj hm65)).lt_pow64; clear * - this hw; omega)
          (not_step1ExportMod_of_lt (by unfold dEntryAddr OFF_D OFF_DIVTMP; clear * - hj hm65 hw; omega))]
        unfold rdW MachineState.getMem; rw [hmx3_G]
    have hMU_sf_x3 : ∀ i < m, ∀ j < i, getS sf (muTriAddr sb i j) 7 = getS x3' (muTriAddr sb i j) 7 := fun i hi j hji =>
      getS_congr fun w hw => by
        rw [hmem_sf_sG.rdW_eq (by have := (mem.muTri_ok (i := i) (j := j) (Nat.lt_of_lt_of_le hi hm65) hji).lt_pow64; clear * - this hw; omega)
          (not_step1ExportMod_of_lt (by have htri := s1t_tri_lt_2080 (Nat.lt_of_lt_of_le hi hm65) hji
                                        unfold muTriAddr OFF_MU OFF_DIVTMP; clear * - htri hw; omega))]
        unfold rdW MachineState.getMem; rw [hmx3_G]
    have hsh_eq : dBabaiShift sTop (fun j => getU sf (dEntryAddr sb j) 14) m =
        dBabaiShift sTop (fun j => getU x3' (dEntryAddr sb j) 14) m := dBabaiShift_congr sTop hD_sf_x3
    have hrun_tot := (((hrun_sG.thenDo (GuardedRunsLe.of_exact (((rj0.thenDo rx1').thenDo rx2').thenDo rx3'))).thenDo rX).thenDo
      (GuardedRunsLe.of_exact rz0)).thenDo (GuardedRunsLe.of_exact repi)
    refine ⟨sf, hrun_tot.mono (by clear * - hcycR; unfold cyStep1Trial; omega) (by clear * - hcycR; unfold cyStep1Trial; omega),
      hpcf,
      fun a ha hn => by
        rw [hmem_sf_sG.rdW_eq ha (fun h => hn (Or.inr (Or.inr (Or.inl h)))),
            hmem_sG_sL.rdW_eq ha (fun h => hn (Or.inr (Or.inr (Or.inr (Or.inl (s1t_inRange_sub h le_rfl (by clear * -; omega))))))),
            hmem_sL_s0.rdW_eq ha (fun h => h.elim (fun h1 => hn (Or.inl (s1t_inRange_sub h1 (by clear * -; omega) le_rfl))) (fun h2 => hn (Or.inr (Or.inl h2))))],
      hcsf, Or.inr ⟨hx10_f.trans (by rw [hx10_z0]; decide), hInv_sf, by rw [hD_sf_x3 0 hm1, hD_x3_eq 0]; exact hgt, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro outZPtr houtZ hdisjZ
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hKleinX outZPtr houtZ hdisjZ
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_⟩
      · intro j i hji him
        have hrw : ∀ a, rdW sf a = rdW sX a := fun a => by unfold rdW MachineState.getMem; rw [hmf_sX]
        have hkm := h9 j i hji him
        dsimp only at hkm ⊢
        rw [hrw, hrw, hMU_sf_x3 i him j hji]; exact hkm
      · intro j hjm
        have hrw : ∀ a, rdW sf a = rdW sX a := fun a => by unfold rdW MachineState.getMem; rw [hmf_sX]
        have hkp := h10 j hjm
        dsimp only at hkp ⊢
        rw [hrw, hrw, hrw, hrw, hD_sf_x3 j hjm, ← hsTop_x3]; exact hkp
    · intro j r hjm hrm
      have h1 : rdW sf (muBabaiAddr sb m j r) = rdW sX (muBabaiAddr sb m j r) := by unfold rdW MachineState.getMem; rw [hmf_sX]
      have h2 := hMuBX j r hjm hrm
      split_ifs at h2 ⊢ with hrj
      · rw [h1, hMU_sf_x3 j hjm r hrj]; exact h2
      · rw [h1]; exact h2
    · have h1 : rdW sf (sb + OFF_D_BABAI_SHIFT) = rdW sX (sb + OFF_D_BABAI_SHIFT) := by unfold rdW MachineState.getMem; rw [hmf_sX]
      rw [h1, hsh_eq, ← hsTop_x3]; exact hShX
    · intro j hjm
      have h1 : rdW sf (dBabaiAddr sb j) = rdW sX (dBabaiAddr sb j) := by unfold rdW MachineState.getMem; rw [hmf_sX]
      have hdb := hDBX j hjm
      dsimp only at hdb ⊢
      rw [h1, hsh_eq, hD_sf_x3 j hjm, ← hsTop_x3]; exact hdb
    · rw [hsh_eq, ← hsTop_x3]; exact hCsX

end Submission.Step0
