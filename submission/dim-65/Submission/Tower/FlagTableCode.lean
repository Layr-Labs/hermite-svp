import Submission.Common.StepLib
import Submission.RandCps
import Submission.Babai.Layout

/-!
# `S12` `GF(2^k)^×` Irreducible Polynomials & Relocatable LFSR Table Builder (`FlagTableCode`)

100% relocatable RV64IM subroutines (zero hardcoded PCs, zero `F_2` Gaussian elimination,
zero retry loops, zero `DIVU`/`REMU`, zero `by simp`, preserves `IsBabaiSaved`):

1. **Exact `S12` Irreducible Polynomial Table (`s12PolyLow`):** All 26 verified polynomials
   `f_k = X^k + low_u32 ∈ F_2[X]` for `40 ≤ k ≤ 65` matching `docs/s12_gf2k_polys.json` (`#116`)
   and `Submission/Math/FlagHom.lean` (`#120`).
2. **Pure Algebraic Reference (`gf2kStep`, `gf2kTable`, `pairVal`, `FlagTableMem`):**
   `T_α[0] = α`, `T_α[i+1] = ((2 * T_α[i]) % 2^k) ^^^ (if bit_{k-1}(T_α[i]) then polyLow else 0)`.
3. **`flagBuildLoopCode` (25 instrs, `≤ 20 * k + 9` cycles):** Deterministic 2-word LFSR table
   builder handling ALL `40 ≤ k ≤ 65` (including `k = 64, 65` with zero shift-by-64 UB!).
4. **`flagSampleTableCode` (45 instrs, `RandCps`, `≤ 20 * k + 28` cycles):** Draws 2 `RAND64`
   words, masks to exact uniform `α ∈ [0, 2^k)`, returns `a0 = 0` if `α = 0` (`Pr = 2^{-k}`),
   else populates `T[0..k-1]` (`2 * k` words) and returns `a0 = 1`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Submission.Tower

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai Submission.Rand

-- =====================================================================
-- Section 1: Exact `S12` Polynomial Table & Pure LFSR Reference
-- =====================================================================

/-- Exact `low_u32` coefficients of the 26 verified irreducible `F_2[X]` polynomials
`f_k = X^k + low_u32` for `40 ≤ k ≤ 65` (from `docs/s12_gf2k_polys.json`). -/
def s12PolyLow : Nat → Nat
  | 40 => 0x00000039
  | 41 => 0x00000009
  | 42 => 0x00000081
  | 43 => 0x00000059
  | 44 => 0x00000021
  | 45 => 0x0000001b
  | 46 => 0x00000003
  | 47 => 0x00000021
  | 48 => 0x0000002d
  | 49 => 0x00000201
  | 50 => 0x0000001d
  | 51 => 0x0000004b
  | 52 => 0x00000009
  | 53 => 0x00000047
  | 54 => 0x00000201
  | 55 => 0x00000081
  | 56 => 0x00000095
  | 57 => 0x00000011
  | 58 => 0x00080001
  | 59 => 0x00000095
  | 60 => 0x00000003
  | 61 => 0x00000027
  | 62 => 0x20000001
  | 63 => 0x00000003
  | 64 => 0x0000001b
  | 65 => 0x00040001
  | _  => 0

theorem s12PolyLow_lt_pow30 : ∀ k : Fin 26, s12PolyLow (40 + k.val) < 2 ^ 30 := by decide

/-- One LFSR multiplication-by-`X` step modulo `f_k = X^k + polyLow` in `F_2[X]`. -/
def gf2kStep (k polyLow x : Nat) : Nat :=
  ((2 * x) % 2 ^ k) ^^^ (if x.testBit (k - 1) then polyLow else 0)

/-- `i`-th column `T_α[i] = α · X^i mod f_k` as a `Nat < 2^k`. -/
def gf2kTable (k polyLow alpha : Nat) : Nat → Nat
  | 0 => alpha
  | i + 1 => gf2kStep k polyLow (gf2kTable k polyLow alpha i)

theorem gf2kStep_lt {k polyLow x : Nat} (hpoly : polyLow < 2 ^ k) :
    gf2kStep k polyLow x < 2 ^ k := by
  unfold gf2kStep
  have h1 : (2 * x) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  have h2 : (if x.testBit (k - 1) then polyLow else 0) < 2 ^ k := by
    split_ifs
    · exact hpoly
    · positivity
  exact Nat.xor_lt_two_pow h1 h2

theorem gf2kTable_lt {k polyLow alpha : Nat} (halpha : alpha < 2 ^ k) (hpoly : polyLow < 2 ^ k)
    (i : Nat) : gf2kTable k polyLow alpha i < 2 ^ k := by
  induction i with
  | zero => exact halpha
  | succ i _ => exact gf2kStep_lt hpoly

/-- 2-word `(lo, hi)` encoding of a `Nat < 2^65`: `val(lo, hi) = lo.toNat + hi.toNat * 2^64`. -/
def pairVal (lo hi : BitVec 64) : Nat := lo.toNat + hi.toNat * 2 ^ 64

/-- Memory predicate: `tPtr[0..k-1]` holds the `2`-word column table `T[i] = gf2kTable k polyLow alpha i`. -/
def FlagTableMem (s : State) (tPtr k polyLow alpha : Nat) : Prop :=
  ∀ i, i < k →
    pairVal (rdW s (tPtr + 16 * i)) (rdW s (tPtr + 16 * i + 8)) = gf2kTable k polyLow alpha i

-- =====================================================================
-- Section 2: 2-Word Mask & LFSR Bit-Algebra Helpers
-- =====================================================================

private theorem pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

/-- Canonical `(maskLo, maskHi)` for `k ∈ [1, 65]`. -/
def kMaskLo (k : Nat) : BitVec 64 :=
  if k < 64 then (1#64 <<< k) + signExtend12 (BitVec.ofInt 12 (-1)) else BitVec.ofInt 64 (-1)

def kMaskHi (k : Nat) : BitVec 64 :=
  if k < 64 then 0#64 else BitVec.ofNat 64 (k - 64)

theorem kMaskLo_toNat {k : Nat} (_hk1 : 1 ≤ k) (_hk65 : k ≤ 65) :
    (kMaskLo k).toNat = if k < 64 then 2 ^ k - 1 else 2 ^ 64 - 1 := by
  unfold kMaskLo
  by_cases h : k < 64
  · simp only [h, ↓reduceIte]
    have hsh : (1#64 <<< k).toNat = 2 ^ k := by
      rw [BitVec.toNat_shiftLeft, show (1#64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)
    have hpos : 0 < 2 ^ k := by positivity
    have hlt64 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
    have h1 : (1#64 <<< k) = BitVec.ofNat 64 (2 ^ k) := BitVec.eq_of_toNat_eq (by rw [hsh, bv64_toNat_eq hlt64])
    rw [h1, bv64_sub_one hpos hlt64, bv64_toNat_eq (by omega)]
  · simp only [h, ↓reduceIte]; decide

theorem kMaskHi_toNat {k : Nat} (hk65 : k ≤ 65) :
    (kMaskHi k).toNat = if k < 64 then 0 else k - 64 := by
  unfold kMaskHi
  by_cases h : k < 64
  · simp only [h, ↓reduceIte]; rfl
  · simp only [h, ↓reduceIte]; exact bv64_toNat_eq (by omega)

theorem kMaskHi_eq_zero_iff {k : Nat} (hk65 : k ≤ 65) :
    kMaskHi k = 0#64 ↔ k < 65 := by
  constructor
  · intro h
    by_contra hge
    have hk65eq : k = 65 := by omega
    subst hk65eq
    have := congrArg BitVec.toNat h
    rw [kMaskHi_toNat (by decide)] at this
    simp only [show ¬(65 < 64) by decide, ↓reduceIte] at this
    rw [show (0#64).toNat = 0 from rfl] at this; omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [kMaskHi_toNat hk65, show (0#64).toNat = 0 from rfl]
    by_cases h64 : k < 64
    · simp only [h64, ↓reduceIte]
    · simp only [h64, ↓reduceIte]; omega

/-- Masking `(r0, r1)` with `(kMaskLo k, kMaskHi k)` computes exact `pairVal r0 r1 % 2^k`! -/
theorem pairVal_mask_eq_mod {k : Nat} (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (r0 r1 : BitVec 64) :
    pairVal (r0 &&& kMaskLo k) (r1 &&& kMaskHi k) = (r0.toNat + r1.toNat * 2 ^ 64) % 2 ^ k := by
  unfold pairVal
  have hr0 := r0.isLt; have hr1 := r1.isLt
  rw [BitVec.toNat_and, BitVec.toNat_and, kMaskLo_toNat hk1 hk65, kMaskHi_toNat hk65]
  by_cases h : k < 64
  · simp only [h, ↓reduceIte, Nat.and_zero, Nat.zero_mul, Nat.add_zero]
    rw [Nat.and_two_pow_sub_one_eq_mod]
    have hdvd : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, show r1.toNat * (2 ^ k * q) = 2 ^ k * (r1.toNat * q) by ring, Nat.add_mul_mod_self_left]
  · simp only [h, ↓reduceIte]
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hr0]
    by_cases h64 : k = 64
    · subst h64; simp only [Nat.sub_self, Nat.and_zero, Nat.zero_mul, Nat.add_zero]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr0]
    · have h65 : k = 65 := by omega
      subst h65
      rw [show 65 - 64 = 1 by decide, Nat.and_one_is_mod, show 2 ^ 65 = 2 ^ 64 * 2 by rfl]
      have hdm := Nat.div_add_mod r1.toNat 2
      have hrem : r0.toNat + r1.toNat % 2 * 2 ^ 64 < 2 ^ 64 * 2 := by omega
      rw [show r0.toNat + r1.toNat * 2 ^ 64 =
          (r0.toNat + r1.toNat % 2 * 2 ^ 64) + (2 ^ 64 * 2) * (r1.toNat / 2) by nlinarith,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem]

theorem pairVal_eq_zero_iff (lo hi : BitVec 64) :
    (lo ||| hi = 0#64) ↔ pairVal lo hi = 0 := by
  have hor0 : lo ||| hi = 0#64 ↔ lo = 0#64 ∧ hi = 0#64 := by
    constructor
    · intro h; constructor
      · apply BitVec.eq_of_getLsbD_eq; intro i _
        have := congrArg (fun x : BitVec 64 => x.getLsbD i) h
        rw [BitVec.getLsbD_or, BitVec.getLsbD_zero] at this
        cases h1 : lo.getLsbD i <;> simp only [h1, Bool.true_or, Bool.false_or] at this ⊢
        · exact BitVec.getLsbD_zero.symm
        · cases this
      · apply BitVec.eq_of_getLsbD_eq; intro i _
        have := congrArg (fun x : BitVec 64 => x.getLsbD i) h
        rw [BitVec.getLsbD_or, BitVec.getLsbD_zero] at this
        cases h2 : hi.getLsbD i <;> simp only [h2, Bool.or_true, Bool.or_false] at this ⊢
        · exact BitVec.getLsbD_zero.symm
        · cases this
    · rintro ⟨rfl, rfl⟩; decide
  rw [hor0]; unfold pairVal
  constructor
  · rintro ⟨rfl, rfl⟩; rfl
  · intro h
    have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
    exact ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩

theorem pairVal_testBit (lo hi : BitVec 64) (j : Nat) :
    (pairVal lo hi).testBit j = if j < 64 then lo.getLsbD j else hi.getLsbD (j - 64) := by
  unfold pairVal
  have hlo := lo.isLt
  by_cases hj : j < 64
  · simp only [hj, ↓reduceIte, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have hd : 2 ^ j ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨q, hq⟩ := hd
    have hq2 : 2 ∣ q := by
      have : 2 ^ (j + 1) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
      rw [Nat.pow_succ, hq] at this
      exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ j)).mp this
    obtain ⟨q', rfl⟩ := hq2
    rw [hq, show lo.toNat + hi.toNat * (2 ^ j * (2 * q')) =
        lo.toNat + (hi.toNat * (2 * q')) * 2 ^ j by ring,
        Nat.add_mul_div_right _ _ (by positivity),
        show lo.toNat / 2 ^ j + hi.toNat * (2 * q') =
        lo.toNat / 2 ^ j + 2 * (hi.toNat * q') by ring,
        Nat.add_mul_mod_self_left]
  · simp only [hj, ↓reduceIte, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    rw [show 2 ^ j = 2 ^ 64 * 2 ^ (j - 64) by rw [← Nat.pow_add, show 64 + (j - 64) = j by omega],
        ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt hlo, Nat.zero_add]

/-- Exact 2-word LFSR arithmetic soundness for ALL `40 ≤ k ≤ 65`! -/
theorem lfsr_step_exact {k polyLow : Nat} (hk40 : 40 ≤ k) (hk65 : k ≤ 65)
    (hpoly : polyLow < 2 ^ 30) {lo hi : BitVec 64} (hval : pairVal lo hi < 2 ^ k) :
    let carry63 := lo >>> (63 : BitVec 6).toNat
    let shLo := (lo <<< (1 : BitVec 6).toNat) &&& kMaskLo k
    let shHi := ((hi <<< (1 : BitVec 6).toNat) ||| carry63) &&& kMaskHi k
    let msb := if k < 65 then (lo >>> ((k - 1) % 64)) &&& 1#64 else hi
    let negMsb := 0#64 - msb
    let lo' := shLo ^^^ (BitVec.ofNat 64 polyLow &&& negMsb)
    pairVal lo' shHi = gf2kStep k polyLow (pairVal lo hi) := by
  dsimp only
  rw [show (1 : BitVec 6).toNat = 1 from rfl, show (63 : BitVec 6).toNat = 63 from rfl]
  unfold pairVal at hval ⊢
  unfold gf2kStep
  have hlo := lo.isLt; have hhi := hi.isLt
  have hsh_eq : ((lo <<< 1) &&& kMaskLo k).toNat +
      (((hi <<< 1) ||| (lo >>> 63)) &&& kMaskHi k).toNat * 2 ^ 64 =
      (2 * (lo.toNat + hi.toNat * 2 ^ 64)) % 2 ^ k := by
    rw [BitVec.toNat_and, BitVec.toNat_and, kMaskLo_toNat (by omega) hk65, kMaskHi_toNat hk65,
        BitVec.toNat_shiftLeft, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
        Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, show 2 ^ 1 = 2 from rfl]
    by_cases h64 : k < 64
    · simp only [h64, ↓reduceIte, Nat.and_zero, Nat.zero_mul, Nat.add_zero]
      have hhi0 : hi.toNat = 0 := by
        have : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h64
        nlinarith
      rw [hhi0, Nat.zero_mul, Nat.add_zero, Nat.and_two_pow_sub_one_eq_mod]
      have hdvd : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
      rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mul_comm]
    · simp only [h64, ↓reduceIte, Nat.and_two_pow_sub_one_eq_mod]
      rw [Nat.mod_mod]
      by_cases hk64 : k = 64
      · subst hk64
        simp only [Nat.sub_self, Nat.and_zero, Nat.zero_mul, Nat.add_zero]
        rw [Nat.mul_add, show 2 * (hi.toNat * 2 ^ 64) = (2 * hi.toNat) * 2 ^ 64 by ring,
            Nat.add_mul_mod_self_right, Nat.mul_comm]
      · have hk65eq : k = 65 := by omega
        subst hk65eq
        rw [show 65 - 64 = 1 by decide, Nat.and_one_is_mod]
        have hhi_le : hi.toNat ≤ 1 := by
          have : 2 ^ 65 = 2 * 2 ^ 64 := by rfl
          nlinarith
        have hdiv_le : lo.toNat / 2 ^ 63 ≤ 1 := by omega
        have hev : (hi.toNat * 2) % 2 ^ 64 = 2 * hi.toNat := by
          rw [Nat.mod_eq_of_lt (by omega)]; ring
        rw [hev]
        have hbit0 : (2 * hi.toNat ||| lo.toNat / 2 ^ 63) % 2 = lo.toNat / 2 ^ 63 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hhi_le with h0 | h0 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdiv_le with d0 | d0 <;>
          rw [h0, d0] <;> decide
        rw [hbit0]
        have hdm := Nat.div_add_mod (lo.toNat * 2) (2 ^ 64)
        have hq : (lo.toNat * 2) / 2 ^ 64 = lo.toNat / 2 ^ 63 := by omega
        have hmod65 : (2 * (lo.toNat + hi.toNat * 2 ^ 64)) % 2 ^ 65 = 2 * lo.toNat := by
          rw [show 2 * (lo.toNat + hi.toNat * 2 ^ 64) = 2 * lo.toNat + hi.toNat * 2 ^ 65 by ring,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod65]; omega
  have hmsb : (if k < 65 then (lo >>> ((k - 1) % 64)) &&& 1#64 else hi) =
      if (lo.toNat + hi.toNat * 2 ^ 64).testBit (k - 1) then 1#64 else 0#64 := by
    apply BitVec.eq_of_toNat_eq
    by_cases h65 : k < 65
    · simp only [h65, ↓reduceIte]
      have hhi0 : hi.toNat = 0 := by
        have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
        nlinarith
      rw [hhi0, Nat.zero_mul, Nat.add_zero, BitVec.toNat_and, BitVec.toNat_ushiftRight,
          show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod, Nat.mod_eq_of_lt (by omega : k - 1 < 64),
          Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
      by_cases hb : (lo.toNat / 2 ^ (k - 1)) % 2 = 1
      · simp only [hb, decide_true, ↓reduceIte]; rfl
      · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
        have : (lo.toNat / 2 ^ (k - 1)) % 2 < 2 := Nat.mod_lt _ (by decide)
        rw [show (0#64).toNat = 0 from rfl]; omega
    · have hk65eq : k = 65 := by omega
      subst hk65eq
      simp only [lt_self_iff_false, ↓reduceIte, show 65 - 1 = 64 by decide]
      have hhi_le : hi.toNat ≤ 1 := by
        have : 2 ^ 65 = 2 * 2 ^ 64 := by rfl
        nlinarith
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : (lo.toNat + hi.toNat * 2 ^ 64) / 2 ^ 64 = hi.toNat := by omega
      rw [hdiv]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hhi_le with h0 | h1
      · rw [h0]; rfl
      · rw [h1]; rfl
  rw [hmsb]
  have hpoly64 : polyLow < 2 ^ 64 := by omega
  by_cases htb : (lo.toNat + hi.toNat * 2 ^ 64).testBit (k - 1) = true
  · simp only [htb, ↓reduceIte]
    have hneg : (0#64 : BitVec 64) - 1#64 = BitVec.allOnes 64 := by decide
    rw [hneg, BitVec.and_allOnes, BitVec.toNat_xor, bv64_toNat_eq hpoly64]
    have hx_split : ∀ (a b : BitVec 64) (c : Nat), c < 2 ^ 64 →
        (a.toNat ^^^ c) + b.toNat * 2 ^ 64 = (a.toNat + b.toNat * 2 ^ 64) ^^^ c := fun a b c hc => by
      apply Nat.eq_of_testBit_eq; intro t
      have ha_c : a.toNat ^^^ c < 2 ^ 64 := Nat.xor_lt_two_pow a.isLt hc
      have hleft := pairVal_testBit (BitVec.ofNat 64 (a.toNat ^^^ c)) b t
      have hright := pairVal_testBit a b t
      unfold pairVal at hleft hright
      rw [bv64_toNat_eq ha_c] at hleft
      rw [hleft, Nat.testBit_xor, hright]
      by_cases ht : t < 64
      · simp only [ht, ↓reduceIte, BitVec.getLsbD, bv64_toNat_eq ha_c, Nat.testBit_xor]
      · simp only [ht, ↓reduceIte]
        have hc0 : c.testBit t = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt ht)))
        rw [hc0, Bool.xor_false]
    rw [hx_split _ _ polyLow hpoly64, hsh_eq]
  · simp only [htb, Bool.false_eq_true, ↓reduceIte]
    have h0 : (0#64 : BitVec 64) - 0#64 = 0#64 := by decide
    rw [h0, BitVec.and_zero, BitVec.xor_zero, Nat.xor_zero]
    exact hsh_eq

theorem isBabaiSaved_ne_flagTemps {r : Reg} (hr : IsBabaiSaved r) :
    r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧
    r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
  unfold IsBabaiSaved at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> decide

-- =====================================================================
-- Section 3: Relocatable `flagBuildLoopCode` & `flagSampleTableCode` (`S12`)
-- =====================================================================

/-- Shared 25-instruction LFSR table builder loop (indices `0..24`), entered with:
`x10 = tPtr`, `x11 = alphaLo`, `x12 = alphaHi`, `x13 = k`, `x14 = polyLow`,
`x15 = kMaskLo k`, `x16 = kMaskHi k`, `x1 = pcAt ret`.
Populates `T[0..k-1]` (`2 * k` words at `tPtr`), sets `a0 = 1#64`, and returns via `JALR x0, x1, 0`. -/
def flagBuildLoopCode : List Instruction :=
  [ .base (.SLLI .x17 .x13 (4 : BitVec 6))           -- 0:  16 * k
  , .base (.ADD  .x17 .x10 .x17)                     -- 1:  tEnd = tPtr + 16 * k
  , .base (.ADDI .x28 .x13 (BitVec.ofInt 12 (-1)))   -- 2:  k_m1 = k - 1
  , .base (.SD   .x10 .x11 (0 : BitVec 12))          -- 3:  tCur[0] = lo
  , .base (.SD   .x10 .x12 (BitVec.ofNat 12 8))      -- 4:  tCur[1] = hi
  , .base (.ADDI .x10 .x10 (BitVec.ofNat 12 16))     -- 5:  tCur += 16
  , .base (.BEQ  .x10 .x17 (relBranchOff 6 23))      -- 6:  if tCur == tEnd goto ok (23)
  , .base (.SRLI .x5  .x11 (63 : BitVec 6))          -- 7:  carry63 = lo >>> 63
  , .base (.SLLI .x6  .x11 (1 : BitVec 6))           -- 8:  lo <<< 1
  , .base (.AND  .x6  .x6  .x15)                     -- 9:  shLo = (lo <<< 1) & maskLo
  , .base (.SLLI .x7  .x12 (1 : BitVec 6))           -- 10: hi <<< 1
  , .base (.OR   .x7  .x7  .x5)                      -- 11: (hi <<< 1) | carry63
  , .base (.AND  .x7  .x7  .x16)                     -- 12: shHi = ... & maskHi
  , .base (.BNE  .x16 .x0  (relBranchOff 13 17))     -- 13: if maskHi != 0 (k=65) goto 17
  , .base (.SRL  .x29 .x11 .x28)                     -- 14: lo >>> (k - 1)
  , .base (.ANDI .x29 .x29 (1 : BitVec 12))          -- 15: msb = (lo >>> (k-1)) & 1
  , .base (.JAL  .x0  (relJalOff 16 18))             -- 16: goto 18
  , .base (.ADDI .x29 .x12 (0 : BitVec 12))          -- 17: k = 65: msb = hi
  , .base (.SUB  .x29 .x0  .x29)                     -- 18: negMsb = 0 - msb
  , .base (.AND  .x29 .x14 .x29)                     -- 19: red = polyLow & negMsb
  , .base (.XOR  .x11 .x6  .x29)                     -- 20: lo' = shLo ^ red
  , .base (.ADDI .x12 .x7  (0 : BitVec 12))          -- 21: hi' = shHi
  , .base (.JAL  .x0  (relJalOff 22 3))              -- 22: goto 3
  , .base (.ADDI .x10 .x0  (1 : BitVec 12))          -- 23: ok: a0 = 1
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 24: ret
  ]

/-- 20-instruction randomized `S12` prefix: computes `(kMaskLo k, kMaskHi k)`, draws 2 `RAND64`s,
masks to `α ∈ [0, 2^k)`, returns `a0 = 0` if `α = 0` (`Pr = 2^{-k}`), else falls through to `20`. -/
def flagSamplePrefixCode : List Instruction :=
  [ .base (.ADDI .x30 .x10 (0 : BitVec 12))          -- 0:  save tPtr in x30
  , .base (.ADDI .x5  .x0  (BitVec.ofNat 12 64))     -- 1:  64
  , .base (.BLTU .x13 .x5  (relBranchOff 2 6))       -- 2:  if k < 64 goto 6
  , .base (.ADDI .x15 .x0  (BitVec.ofInt 12 (-1)))   -- 3:  maskLo = -1
  , .base (.SUB  .x16 .x13 .x5)                      -- 4:  maskHi = k - 64 ∈ {0, 1}
  , .base (.JAL  .x0  (relJalOff 5 10))              -- 5:  goto 10
  , .base (.ADDI .x15 .x0  (1 : BitVec 12))          -- 6:  1
  , .base (.SLL  .x15 .x15 .x13)                     -- 7:  1 << k
  , .base (.ADDI .x15 .x15 (BitVec.ofInt 12 (-1)))   -- 8:  maskLo = (1 << k) - 1
  , .base (.ADDI .x16 .x0  (0 : BitVec 12))          -- 9:  maskHi = 0
  , .base (.ADDI .x5  .x0  (BitVec.ofNat 12 2))      -- 10: RAND64 syscall selector
  , .base (.ECALL)                                   -- 11: x10 = r0 ← RAND64
  , .base (.AND  .x11 .x10 .x15)                     -- 12: alphaLo = r0 & maskLo
  , .base (.ECALL)                                   -- 13: x10 = r1 ← RAND64
  , .base (.AND  .x12 .x10 .x16)                     -- 14: alphaHi = r1 & maskHi
  , .base (.OR   .x6  .x11 .x12)                     -- 15: alphaLo | alphaHi
  , .base (.BNE  .x6  .x0  (relBranchOff 16 19))     -- 16: if alpha != 0 goto 19
  , .base (.ADDI .x10 .x0  (0 : BitVec 12))          -- 17: a0 = 0 (alpha == 0 abort)
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 18: ret
  , .base (.ADDI .x10 .x30 (0 : BitVec 12))          -- 19: restore x10 = tPtr -> fall into 20
  ]

/-- Complete 45-instruction relocatable `S12` flag sampler + LFSR table builder! -/
def flagSampleTableCode : List Instruction := flagSamplePrefixCode ++ flagBuildLoopCode

theorem flagBuildLoopCode_length : flagBuildLoopCode.length = 25 := rfl
theorem flagSamplePrefixCode_length : flagSamplePrefixCode.length = 20 := rfl
theorem flagSampleTableCode_length : flagSampleTableCode.length = 45 := rfl

theorem flagBuildLoopCode_encodable : flagBuildLoopCode.all isEncodable = true := by
  simp only [flagBuildLoopCode, List.all_cons, List.all_nil, Bool.and_true, isEncodable,
    encodeInstr?, relBranchOff_even, relJalOff_even]
  rfl

theorem flagSamplePrefixCode_encodable : flagSamplePrefixCode.all isEncodable = true := by
  simp only [flagSamplePrefixCode, List.all_cons, List.all_nil, Bool.and_true, isEncodable,
    encodeInstr?, relBranchOff_even, relJalOff_even]
  rfl

theorem flagSampleTableCode_encodable : flagSampleTableCode.all isEncodable = true := by
  unfold flagSampleTableCode
  rw [List.all_append, flagSamplePrefixCode_encodable, flagBuildLoopCode_encodable]
  rfl

/-- Helper A: store `(lo, hi)` and advance pointer `[3..6]` (`4` steps) when `i + 1 < k`. -/
private theorem flagBuildLoop_store_cont {regions : MemoryRegions} {image : Image}
    {base tPtr k i : Nat} {lo hi : BitVec 64} {s : State}
    (hslice : SliceAt image base flagBuildLoopCode)
    (hBuf : BufOk regions image tPtr (2 * k) true)
    (htEnd : tPtr + 16 * k < 2 ^ 64) (hi_lt : i + 1 < k)
    (hpc : s.pc = pcAt (base + 3))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 (tPtr + 16 * i))
    (hx11 : s.getReg .x11 = lo) (hx12 : s.getReg .x12 = hi)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 (tPtr + 16 * k)) :
    ∃ s4 : State, GuardedRuns regions image s s4 4 4 ∧
      s4.pc = pcAt (base + 7) ∧
      MemOnlyIn s s4 (tPtr + 16 * i) (tPtr + 16 * (i + 1)) ∧
      rdW s4 (tPtr + 16 * i) = lo ∧ rdW s4 (tPtr + 16 * i + 8) = hi ∧
      s4.getReg .x10 = BitVec.ofNat 64 (tPtr + 16 * (i + 1)) ∧
      (∀ r, r ≠ .x10 → s4.getReg r = s.getReg r) := by
  have haddr0 : s.getReg .x10 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (tPtr + 8 * (2 * i)) := by
    rw [sext12_zero, BitVec.add_zero, hx10, show tPtr + 16 * i = tPtr + 8 * (2 * i) by omega]
  obtain ⟨s1, r1, hpc1, hrd1, hoth1, hr1⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc)
      hpc hBuf (by omega : 2 * i < 2 * k) haddr0
  have haddr1 : s1.getReg .x10 + signExtend12 (BitVec.ofNat 12 8) = BitVec.ofNat 64 (tPtr + 8 * (2 * i + 1)) := by
    rw [hr1 .x10, hx10, bv64_add_sext12_nat (by decide), show tPtr + 16 * i + 8 = tPtr + 8 * (2 * i + 1) by omega]
  obtain ⟨s2, r2, hpc2, hrd2, hoth2, hr2⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc1)
      hpc1 hBuf (by omega : 2 * i + 1 < 2 * k) haddr1
  obtain ⟨s3, r3, hpc3, hm3, hx10_3, hr3⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc2)
      hpc2 (by decide) ((hr2 .x10).trans ((hr1 .x10).trans hx10)) (by decide)
  have hx10_3eq : s3.getReg .x10 = BitVec.ofNat 64 (tPtr + 16 * (i + 1)) := by
    rw [hx10_3, show tPtr + 16 * i + 16 = tPtr + 16 * (i + 1) by omega]
  have hne : s3.getReg .x10 ≠ s3.getReg .x17 := by
    rw [hx10_3eq, hr3 .x17 (by decide), hr2 .x17, hr1 .x17, hx17]
    intro he; have := congrArg BitVec.toNat he
    rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at this; omega
  obtain ⟨s4, r4, hpc4, hm4, hr4⟩ :=
    step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc3) hpc3 hne
  refine ⟨s4, ((r1.thenDo r2).thenDo r3).thenDo r4, hpc4, ?_, ?_, ?_, (hr4 .x10).trans hx10_3eq,
    fun r hr => (hr4 r).trans ((hr3 r hr).trans ((hr2 r).trans (hr1 r)))⟩
  · intro a ha hdisj
    have h42 : rdW s4 a = rdW s2 a := by unfold rdW MachineState.getMem; rw [hm4, hm3]
    rw [h42, hoth2 a ha (by omega), hoth1 a ha (by omega)]
  · have h42 : rdW s4 (tPtr + 16 * i) = rdW s2 (tPtr + 16 * i) := by
      unfold rdW MachineState.getMem; rw [hm4, hm3]
    rw [h42, hoth2 (tPtr + 16 * i) (by omega) (by omega),
        show tPtr + 16 * i = tPtr + 8 * (2 * i) by omega, hrd1, hx11]
  · have h42 : rdW s4 (tPtr + 16 * i + 8) = rdW s2 (tPtr + 16 * i + 8) := by
      unfold rdW MachineState.getMem; rw [hm4, hm3]
    rw [h42, show tPtr + 16 * i + 8 = tPtr + 8 * (2 * i + 1) by omega, hrd2, hr1 .x12, hx12]

/-- Helper B: LFSR advance `[7..22]` (`≤ 16` steps, zero memory writes). -/
private theorem flagBuildLoop_lfsr {regions : MemoryRegions} {image : Image}
    {base k polyLow : Nat} {lo hi : BitVec 64} {s : State}
    (hslice : SliceAt image base flagBuildLoopCode)
    (hk40 : 40 ≤ k) (hk65 : k ≤ 65) (hpoly : polyLow < 2 ^ 30)
    (hval : pairVal lo hi < 2 ^ k)
    (hpc : s.pc = pcAt (base + 7))
    (hx11 : s.getReg .x11 = lo) (hx12 : s.getReg .x12 = hi)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 polyLow)
    (hx15 : s.getReg .x15 = kMaskLo k) (hx16 : s.getReg .x16 = kMaskHi k)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (k - 1)) :
    ∃ sf : State, GuardedRunsLe regions image s sf 16 16 ∧
      sf.pc = pcAt (base + 3) ∧ sf.mem = s.mem ∧
      pairVal (sf.getReg .x11) (sf.getReg .x12) = gf2kStep k polyLow (pairVal lo hi) ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x29 →
        sf.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc) hpc (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ :=
    step_and_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ :=
    step_and_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpc5) hpc5 (by decide)
  have r06 := ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6
  have hmem6 : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
  have hoth6 : ∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 → s6.getReg r = s.getReg r := fun r hr =>
    (hr6 r hr.2.2).trans ((hr5 r hr.2.2).trans ((hr4 r hr.2.2).trans
      ((hr3 r hr.2.1).trans ((hr2 r hr.2.1).trans (hr1 r hr.1)))))
  have hshLo : s6.getReg .x6 = (lo <<< (1 : BitVec 6).toNat) &&& kMaskLo k := by
    rw [hr6 .x6 (by decide), hr5 .x6 (by decide), hr4 .x6 (by decide), hx6_3, hx6_2,
        hr1 .x11 (by decide), hx11, hr2 .x15 (by decide), hr1 .x15 (by decide), hx15]
  have hshHi : s6.getReg .x7 = ((hi <<< (1 : BitVec 6).toNat) ||| (lo >>> (63 : BitVec 6).toNat)) &&& kMaskHi k := by
    rw [hx7_6, hx7_5, hx7_4, hr3 .x12 (by decide), hr2 .x12 (by decide), hr1 .x12 (by decide), hx12,
        hr4 .x5 (by decide), hr3 .x5 (by decide), hr2 .x5 (by decide), hx5_1, hx11,
        hr5 .x16 (by decide), hr4 .x16 (by decide), hr3 .x16 (by decide), hr2 .x16 (by decide),
        hr1 .x16 (by decide), hx16]
  have hmsb_step : ∃ s7 : State, GuardedRunsLe regions image s6 s7 4 4 ∧
      s7.pc = pcAt (base + 18) ∧ s7.mem = s6.mem ∧
      s7.getReg .x29 = (if k < 65 then (lo >>> ((k - 1) % 64)) &&& 1#64 else hi) ∧
      (∀ r, r ≠ .x29 → s7.getReg r = s6.getReg r) := by
    by_cases h65 : k < 65
    · have h0 : s6.getReg .x16 = s6.getReg .x0 := by
        rw [hoth6 .x16 (by decide), hx16, (kMaskHi_eq_zero_iff hk65).mpr h65, getReg_x0]
      obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
        step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpc6) hpc6 h0
      obtain ⟨t2, rt2, hpct2, hmt2, hx29_2, hrt2⟩ :=
        step_srl_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpct1) hpct1 (by decide)
      obtain ⟨t3, rt3, hpct3, hmt3, hx29_3, hrt3⟩ :=
        step_andi_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpct2) hpct2 (by decide)
      obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpct3) hpct3
          (pcAt_jl base (by omega) (by decide) (by decide))
      refine ⟨t4, GuardedRunsLe.of_exact (((rt1.thenDo rt2).thenDo rt3).thenDo rt4), hpct4,
        hmt4.trans (hmt3.trans (hmt2.trans hmt1)), ?_,
        fun r hr => (hrt4 r).trans ((hrt3 r hr).trans ((hrt2 r hr).trans (hrt1 r)))⟩
      simp only [h65, ↓reduceIte]
      rw [hrt4 .x29, hx29_3, hx29_2, hrt1 .x11, hoth6 .x11 (by decide), hx11,
          hrt1 .x28, hoth6 .x28 (by decide), hx28, bv64_toNat_eq (by omega), sext12_one]
    · have hne : s6.getReg .x16 ≠ s6.getReg .x0 := by
        rw [hoth6 .x16 (by decide), hx16, getReg_x0]
        intro h; exact h65 ((kMaskHi_eq_zero_iff hk65).mp h)
      obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
        step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpc6)
          hpc6 hne (pcAt_br base (by omega) (by decide) (by decide))
      obtain ⟨t2, rt2, hpct2, hmt2, hx29_2, hrt2⟩ :=
        step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpct1) hpct1 (by decide)
      refine ⟨t2, (GuardedRunsLe.of_exact (rt1.thenDo rt2)).mono (by decide) (by decide), hpct2,
        hmt2.trans hmt1, ?_, fun r hr => (hrt2 r hr).trans (hrt1 r)⟩
      simp only [h65, ↓reduceIte]
      rw [hx29_2, hrt1 .x12, hoth6 .x12 (by decide), hx12]
  obtain ⟨s7, r7, hpc7, hm7, hx29_7, hr7⟩ := hmsb_step
  obtain ⟨s8, r8, hpc8, hm8, hx29_8, hr8⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpc7) hpc7 (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx29_9, hr9⟩ :=
    step_and_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpc8) hpc8 (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ :=
    step_xor_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpc9) hpc9 (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx12_11, hr11⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpc10) hpc10 (by decide)
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpc11) hpc11
      (pcAt_jl base (by omega) (by decide) (by decide))
  have r8f := (((r8.thenDo r9).thenDo r10).thenDo r11).thenDo rf
  refine ⟨sf, (((GuardedRunsLe.of_exact r06).thenDo r7).thenDo (GuardedRunsLe.of_exact r8f)).mono
      (by decide) (by decide),
    hpcf, hmf.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans hmem6))))), ?_,
    fun r hr => (hrf r).trans ((hr11 r hr.2.2.2.2.1).trans ((hr10 r hr.2.2.2.1).trans
      ((hr9 r hr.2.2.2.2.2).trans ((hr8 r hr.2.2.2.2.2).trans
        ((hr7 r hr.2.2.2.2.2).trans (hoth6 r ⟨hr.1, hr.2.1, hr.2.2.1⟩))))))⟩
  have hlo' : sf.getReg .x11 =
      ((lo <<< (1 : BitVec 6).toNat) &&& kMaskLo k) ^^^
      (BitVec.ofNat 64 polyLow &&& (0#64 - (if k < 65 then (lo >>> ((k - 1) % 64)) &&& 1#64 else hi))) := by
    rw [hrf .x11, hr11 .x11 (by decide), hx11_10, hr9 .x6 (by decide), hr8 .x6 (by decide),
        hr7 .x6 (by decide), hshLo, hx29_9, hr8 .x14 (by decide), hr7 .x14 (by decide),
        hoth6 .x14 (by decide), hx14, hx29_8, getReg_x0, hx29_7]
  have hhi' : sf.getReg .x12 =
      ((hi <<< (1 : BitVec 6).toNat) ||| (lo >>> (63 : BitVec 6).toNat)) &&& kMaskHi k := by
    rw [hrf .x12, hx12_11, hr10 .x7 (by decide), hr9 .x7 (by decide), hr8 .x7 (by decide),
        hr7 .x7 (by decide), hshHi]
  rw [hlo', hhi']
  exact lfsr_step_exact hk40 hk65 hpoly hval

/-- Exact deterministic specification of `flagBuildLoopCode` (`≤ 20 * k + 9` cycles). -/
theorem flagBuildLoop_spec {regions : MemoryRegions} {image : Image}
    {base tPtr k polyLow alpha ret : Nat} {lo hi : BitVec 64} {s : State}
    (hslice : SliceAt image base flagBuildLoopCode)
    (hBuf : BufOk regions image tPtr (2 * k) true)
    (htEnd : tPtr + 16 * k < 2 ^ 64)
    (hk40 : 40 ≤ k) (hk65 : k ≤ 65) (hpoly : polyLow < 2 ^ 30)
    (halpha : alpha < 2 ^ k) (hval : pairVal lo hi = alpha)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 tPtr)
    (hx11 : s.getReg .x11 = lo) (hx12 : s.getReg .x12 = hi)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 k)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 polyLow)
    (hx15 : s.getReg .x15 = kMaskLo k) (hx16 : s.getReg .x16 = kMaskHi k) :
    ∃ sf : State, GuardedRunsLe regions image s sf (20 * k + 9) (20 * k + 9) ∧
      sf.pc = pcAt ret ∧ sf.getReg .x10 = 1#64 ∧
      MemOnlyIn s sf tPtr (tPtr + 16 * k) ∧
      FlagTableMem sf tPtr k polyLow alpha ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) := by
  have hpoly_k : polyLow < 2 ^ k := lt_of_lt_of_le hpoly (Nat.pow_le_pow_right (by decide) (by omega))
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx17_1, hr1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx17_2, hr2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx28_3, hr3⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  have r03 := (r1.thenDo r2).thenDo r3
  have hmem3 : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
  have h16k : BitVec.ofNat 64 k <<< (4 : BitVec 6).toNat = BitVec.ofNat 64 (16 * k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
        show (4 : BitVec 6).toNat = 4 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  have hx17_3 : s3.getReg .x17 = BitVec.ofNat 64 (tPtr + 16 * k) := by
    rw [hr3 .x17 (by decide), hx17_2, hr1 .x10 (by decide), hx10, hx17_1, hx13, h16k, bv64_add]
  have hx28_3eq : s3.getReg .x28 = BitVec.ofNat 64 (k - 1) := by
    rw [hx28_3, hr2 .x13 (by decide), hr1 .x13 (by decide), hx13, bv64_sub_one (by omega) (by omega)]
  have hx10_3 : s3.getReg .x10 = BitVec.ofNat 64 (tPtr + 16 * 0) := by
    rw [Nat.mul_zero, Nat.add_zero]
    exact (hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10))
  have hsav3 : ∀ r, IsBabaiSaved r → s3.getReg r = s.getReg r := fun r hr => by
    have hne := isBabaiSaved_ne_flagTemps hr
    exact (hr3 r hne.2.2.2.2.2.2.2.2.2.2.2.1).trans
      ((hr2 r hne.2.2.2.2.2.2.2.2.2.2.1).trans (hr1 r hne.2.2.2.2.2.2.2.2.2.2.1))
  let Inv : Nat → State → Prop := fun i st =>
    st.pc = pcAt (base + 3) ∧
    MemOnlyIn s st tPtr (tPtr + 16 * i) ∧
    (∀ j, j < i → pairVal (rdW st (tPtr + 16 * j)) (rdW st (tPtr + 16 * j + 8)) = gf2kTable k polyLow alpha j) ∧
    st.getReg .x10 = BitVec.ofNat 64 (tPtr + 16 * i) ∧
    pairVal (st.getReg .x11) (st.getReg .x12) = gf2kTable k polyLow alpha i ∧
    st.getReg .x14 = BitVec.ofNat 64 polyLow ∧
    st.getReg .x15 = kMaskLo k ∧ st.getReg .x16 = kMaskHi k ∧
    st.getReg .x17 = BitVec.ofNat 64 (tPtr + 16 * k) ∧
    st.getReg .x28 = BitVec.ofNat 64 (k - 1) ∧
    (∀ r, IsBabaiSaved r → st.getReg r = s.getReg r)
  obtain ⟨sm, rm, _, hInvm⟩ :=
    GuardedRunsLe.loop_up (regions := regions) (image := image) (Inv := Inv)
      (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
      (stStep := 20) (cyStep := 20) (k - 1) (fun i st hi hI => by
        rcases hI with ⟨hpci, hmoi, hdone, hx10i, hvali, hx14i, hx15i, hx16i, hx17i, hx28i, hsavi⟩
        obtain ⟨t1, rt1, hpct1, hmot1, hrd0, hrd1, hx10_1, hrt1⟩ :=
          flagBuildLoop_store_cont hslice hBuf htEnd (by omega) hpci hx10i rfl rfl hx17i
        have hlt_k : pairVal (st.getReg .x11) (st.getReg .x12) < 2 ^ k := by
          rw [hvali]; exact gf2kTable_lt halpha hpoly_k i
        obtain ⟨t2, rt2, hpct2, hmt2, hval2, hrt2⟩ :=
          flagBuildLoop_lfsr hslice hk40 hk65 hpoly hlt_k hpct1
            (hrt1 .x11 (by decide)) (hrt1 .x12 (by decide))
            ((hrt1 .x14 (by decide)).trans hx14i)
            ((hrt1 .x15 (by decide)).trans hx15i) ((hrt1 .x16 (by decide)).trans hx16i)
            ((hrt1 .x28 (by decide)).trans hx28i)
        rw [hvali] at hval2
        refine ⟨t2, ((GuardedRunsLe.of_exact rt1).thenDo rt2).mono (by decide) (by decide), trivial,
          hpct2, ?_, ?_, (hrt2 .x10 (by decide)).trans hx10_1, hval2,
          (hrt2 .x14 (by decide)).trans ((hrt1 .x14 (by decide)).trans hx14i),
          (hrt2 .x15 (by decide)).trans ((hrt1 .x15 (by decide)).trans hx15i),
          (hrt2 .x16 (by decide)).trans ((hrt1 .x16 (by decide)).trans hx16i),
          (hrt2 .x17 (by decide)).trans ((hrt1 .x17 (by decide)).trans hx17i),
          (hrt2 .x28 (by decide)).trans ((hrt1 .x28 (by decide)).trans hx28i),
          fun r hr => by
            have hne := isBabaiSaved_ne_flagTemps hr
            exact (hrt2 r ⟨hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
              hne.2.2.2.2.2.2.2.2.2.2.2.2.1⟩).trans ((hrt1 r hne.2.2.2.1).trans (hsavi r hr))⟩
        · intro a ha hdisj
          have h21 : rdW t2 a = rdW t1 a := by unfold rdW MachineState.getMem; rw [hmt2]
          exact h21.trans ((hmot1 a ha (by omega)).trans (hmoi a ha (by omega)))
        · intro j hj
          have h21a : rdW t2 (tPtr + 16 * j) = rdW t1 (tPtr + 16 * j) := by
            unfold rdW MachineState.getMem; rw [hmt2]
          have h21b : rdW t2 (tPtr + 16 * j + 8) = rdW t1 (tPtr + 16 * j + 8) := by
            unfold rdW MachineState.getMem; rw [hmt2]
          rw [h21a, h21b]
          by_cases hje : j = i
          · subst hje; rw [hrd0, hrd1]; exact hvali
          · rw [hmot1 (tPtr + 16 * j) (by omega) (by omega),
                hmot1 (tPtr + 16 * j + 8) (by omega) (by omega)]
            exact hdone j (by omega))
      ⟨hpc3, MemOnlyIn.of_mem_eq hmem3 _ _, fun _ hj => absurd hj (Nat.not_lt_zero _),
       hx10_3, by
         rw [hr3 .x11 (by decide), hr2 .x11 (by decide), hr1 .x11 (by decide), hx11,
             hr3 .x12 (by decide), hr2 .x12 (by decide), hr1 .x12 (by decide), hx12]; exact hval,
       (hr3 .x14 (by decide)).trans ((hr2 .x14 (by decide)).trans ((hr1 .x14 (by decide)).trans hx14)),
       (hr3 .x15 (by decide)).trans ((hr2 .x15 (by decide)).trans ((hr1 .x15 (by decide)).trans hx15)),
       (hr3 .x16 (by decide)).trans ((hr2 .x16 (by decide)).trans ((hr1 .x16 (by decide)).trans hx16)),
       hx17_3, hx28_3eq, hsav3⟩
  rcases hInvm with ⟨hpcm, hmom, hdonem, hx10m, hvalm, _, _, _, hx17m, _, hsavm⟩
  have haddr0 : sm.getReg .x10 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (tPtr + 8 * (2 * (k - 1))) := by
    rw [sext12_zero, BitVec.add_zero, hx10m, show tPtr + 16 * (k - 1) = tPtr + 8 * (2 * (k - 1)) by omega]
  obtain ⟨f1, rf1, hpcf1, hrdf1, hothf1, hrf1⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpcm)
      hpcm hBuf (by omega : 2 * (k - 1) < 2 * k) haddr0
  have haddr1 : f1.getReg .x10 + signExtend12 (BitVec.ofNat 12 8) = BitVec.ofNat 64 (tPtr + 8 * (2 * (k - 1) + 1)) := by
    rw [hrf1 .x10, hx10m, bv64_add_sext12_nat (by decide),
        show tPtr + 16 * (k - 1) + 8 = tPtr + 8 * (2 * (k - 1) + 1) by omega]
  obtain ⟨f2, rf2, hpcf2, hrdf2, hothf2, hrf2⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpcf1)
      hpcf1 hBuf (by omega : 2 * (k - 1) + 1 < 2 * k) haddr1
  obtain ⟨f3, rf3, hpcf3, hmf3, hx10_f3, hrf3⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpcf2)
      hpcf2 (by decide) ((hrf2 .x10).trans ((hrf1 .x10).trans hx10m)) (by decide)
  have heq_end : f3.getReg .x10 = f3.getReg .x17 := by
    rw [hx10_f3, hrf3 .x17 (by decide), hrf2 .x17, hrf1 .x17, hx17m,
        show tPtr + 16 * (k - 1) + 16 = tPtr + 16 * k by omega]
  obtain ⟨f4, rf4, hpcf4, hmf4, hrf4⟩ :=
    step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpcf3)
      hpcf3 heq_end (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨f5, rf5, hpcf5, hmf5, hx10_f5, hrf5⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpcf4) hpcf4 (by decide)
  obtain ⟨sf, rsf, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpcf5) hpcf5
      ((hrf5 .x1 (by decide)).trans ((hrf4 .x1).trans ((hrf3 .x1 (by decide)).trans
        ((hrf2 .x1).trans ((hrf1 .x1).trans ((hsavm .x1 (by decide)).trans hra)))))) hret
  have rfin := ((((rf1.thenDo rf2).thenDo rf3).thenDo rf4).thenDo rf5).thenDo rsf
  have hmemf2 : ∀ a, rdW sf a = rdW f2 a := fun a => by
    unfold rdW MachineState.getMem; rw [hmf, hmf5, hmf4, hmf3]
  refine ⟨sf, (((GuardedRunsLe.of_exact r03).thenDo rm).thenDo (GuardedRunsLe.of_exact rfin)).mono
      (by omega) (by omega),
    hpcf, by rw [hrf .x10, hx10_f5, sext12_one], ?_, ?_, fun r hr => ?_⟩
  · intro a ha hdisj
    rw [hmemf2 a, hothf2 a ha (by omega), hothf1 a ha (by omega)]
    exact hmom a ha (by omega)
  · intro j hj
    rw [hmemf2 (tPtr + 16 * j), hmemf2 (tPtr + 16 * j + 8)]
    by_cases hje : j = k - 1
    · subst hje
      rw [hothf2 (tPtr + 16 * (k - 1)) (by omega) (by omega),
          show tPtr + 16 * (k - 1) = tPtr + 8 * (2 * (k - 1)) by omega, hrdf1,
          show tPtr + 8 * (2 * (k - 1)) + 8 = tPtr + 8 * (2 * (k - 1) + 1) by omega, hrdf2, hrf1 .x12]
      exact hvalm
    · rw [hothf2 (tPtr + 16 * j) (by omega) (by omega),
          hothf1 (tPtr + 16 * j) (by omega) (by omega),
          hothf2 (tPtr + 16 * j + 8) (by omega) (by omega),
          hothf1 (tPtr + 16 * j + 8) (by omega) (by omega)]
      exact hdonem j (by omega)
  · have hne := isBabaiSaved_ne_flagTemps hr
    exact (hrf r).trans ((hrf5 r hne.2.2.2.1).trans ((hrf4 r).trans
      ((hrf3 r hne.2.2.2.1).trans ((hrf2 r).trans ((hrf1 r).trans (hsavm r hr))))))

/-- Helper C: deterministic prefix `[0..10]` of `flagSamplePrefixCode` (`≤ 10` steps). -/
private theorem flagSample_mask_setup {regions : MemoryRegions} {image : Image}
    {base tPtr k polyLow : Nat} {s : State}
    (hslice : SliceAt image base flagSamplePrefixCode)
    (hk40 : 40 ≤ k) (hk65 : k ≤ 65)
    (hpc : s.pc = pcAt base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 tPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 k)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 polyLow) :
    ∃ s' : State, GuardedRunsLe regions image s s' 10 10 ∧
      s'.pc = pcAt (base + 11) ∧ s'.mem = s.mem ∧
      s'.getReg .x5 = 2#64 ∧
      s'.getReg .x13 = BitVec.ofNat 64 k ∧
      s'.getReg .x14 = BitVec.ofNat 64 polyLow ∧
      s'.getReg .x15 = kMaskLo k ∧ s'.getReg .x16 = kMaskHi k ∧
      s'.getReg .x30 = BitVec.ofNat 64 tPtr ∧
      (∀ r, IsBabaiSaved r → s'.getReg r = s.getReg r) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx30_1, hr1⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  have hx5_2eq : s2.getReg .x5 = BitVec.ofNat 64 64 := by rw [hx5_2, sext12_ofNat (by decide)]
  have hx13_2 : s2.getReg .x13 = BitVec.ofNat 64 k :=
    (hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13)
  have hmask : ∃ sm : State, GuardedRunsLe regions image s2 sm 5 5 ∧
      sm.pc = pcAt (base + 10) ∧ sm.mem = s2.mem ∧
      sm.getReg .x15 = kMaskLo k ∧ sm.getReg .x16 = kMaskHi k ∧
      (∀ r, r ≠ .x15 ∧ r ≠ .x16 → sm.getReg r = s2.getReg r) := by
    by_cases h64 : k < 64
    · obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
        step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2
          (by rw [hx13_2, hx5_2eq, bv64_toNat_eq (by omega), bv64_toNat_eq (by decide)]; exact h64)
          (pcAt_br base (by omega) (by decide) (by decide))
      obtain ⟨t2, rt2, hpct2, hmt2, hx15_2, hrt2⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct1) hpct1 (by decide)
      obtain ⟨t3, rt3, hpct3, hmt3, hx15_3, hrt3⟩ :=
        step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct2) hpct2 (by decide)
      obtain ⟨t4, rt4, hpct4, hmt4, hx15_4, hrt4⟩ :=
        step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct3) hpct3 (by decide)
      obtain ⟨t5, rt5, hpct5, hmt5, hx16_5, hrt5⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct4) hpct4 (by decide)
      refine ⟨t5, GuardedRunsLe.of_exact ((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5),
        hpct5, hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1))), ?_, ?_,
        fun r hr => (hrt5 r hr.2).trans ((hrt4 r hr.1).trans ((hrt3 r hr.1).trans
          ((hrt2 r hr.1).trans (hrt1 r))))⟩
      · unfold kMaskLo; simp only [h64, ↓reduceIte]
        rw [hrt5 .x15 (by decide), hx15_4, hx15_3, hx15_2, sext12_one,
            hrt2 .x13 (by decide), hrt1 .x13, hx13_2, bv64_toNat_eq (by omega), Nat.mod_eq_of_lt h64]
      · unfold kMaskHi; simp only [h64, ↓reduceIte]; rw [hx16_5, sext12_zero]
    · obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
        step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2
          (by rw [hx13_2, hx5_2eq, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
      obtain ⟨t2, rt2, hpct2, hmt2, hx15_2, hrt2⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct1) hpct1 (by decide)
      obtain ⟨t3, rt3, hpct3, hmt3, hx16_3, hrt3⟩ :=
        step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct2) hpct2 (by decide)
      obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct3) hpct3
          (pcAt_jl base (by omega) (by decide) (by decide))
      refine ⟨t4, (GuardedRunsLe.of_exact (((rt1.thenDo rt2).thenDo rt3).thenDo rt4)).mono (by decide) (by decide),
        hpct4, hmt4.trans (hmt3.trans (hmt2.trans hmt1)), ?_, ?_,
        fun r hr => (hrt4 r).trans ((hrt3 r hr.2).trans ((hrt2 r hr.1).trans (hrt1 r)))⟩
      · unfold kMaskLo; simp only [h64, ↓reduceIte]
        rw [hrt4 .x15, hrt3 .x15 (by decide), hx15_2, sext12_neg1]
      · unfold kMaskHi; simp only [h64, ↓reduceIte]
        rw [hrt4 .x16, hx16_3, hrt2 .x13 (by decide), hrt1 .x13, hx13_2,
            hrt2 .x5 (by decide), hrt1 .x5, hx5_2eq]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
            bv64_toNat_eq (by omega)]
        omega
  obtain ⟨sm, rm, hpcm, hmm, hx15m, hx16m, hothm⟩ := hmask
  obtain ⟨sf, rf, hpcf, hmf, hx5f, hrf⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpcm) hpcm (by decide)
  refine ⟨sf, (((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rm).thenDo (GuardedRunsLe.of_exact rf)).mono
      (by decide) (by decide),
    hpcf, hmf.trans (hmm.trans (hm2.trans hm1)),
    by rw [hx5f, sext12_ofNat (by decide)],
    (hrf .x13 (by decide)).trans ((hothm .x13 (by decide)).trans hx13_2),
    (hrf .x14 (by decide)).trans ((hothm .x14 (by decide)).trans
      ((hr2 .x14 (by decide)).trans ((hr1 .x14 (by decide)).trans hx14))),
    (hrf .x15 (by decide)).trans hx15m, (hrf .x16 (by decide)).trans hx16m,
    (hrf .x30 (by decide)).trans ((hothm .x30 (by decide)).trans ((hr2 .x30 (by decide)).trans (hx30_1.trans hx10))),
    fun r hr => by
      have hne := isBabaiSaved_ne_flagTemps hr
      exact (hrf r hne.1).trans ((hothm r ⟨hne.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.1⟩).trans
        ((hr2 r hne.1).trans (hr1 r hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))⟩

/-- Helper D: deterministic post-`RAND64` branch `[14..44]` (`≤ 20 * k + 15` steps). -/
private theorem flagSample_post {regions : MemoryRegions} {image : Image}
    {base tPtr k polyLow ret : Nat} {r0 r1 : BitVec 64} {s s0 : State}
    (hpre : SliceAt image base flagSamplePrefixCode)
    (hloop : SliceAt image (base + 20) flagBuildLoopCode)
    (hBuf : BufOk regions image tPtr (2 * k) true)
    (htEnd : tPtr + 16 * k < 2 ^ 64)
    (hk40 : 40 ≤ k) (hk65 : k ≤ 65) (hpoly : polyLow < 2 ^ 30)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hra : s.getReg .x1 = pcAt ret)
    (hpc : s0.pc = pcAt (base + 14)) (hm : s0.mem = s.mem)
    (hx10 : s0.getReg .x10 = r1) (hx11 : s0.getReg .x11 = r0 &&& kMaskLo k)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 k)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 polyLow)
    (hx15 : s0.getReg .x15 = kMaskLo k) (hx16 : s0.getReg .x16 = kMaskHi k)
    (hx30 : s0.getReg .x30 = BitVec.ofNat 64 tPtr)
    (hsav : ∀ r, IsBabaiSaved r → s0.getReg r = s.getReg r) :
    ∃ (sf : State) (st cy : Nat), st ≤ 20 * k + 15 ∧ cy ≤ 20 * k + 15 ∧
      GuardedRuns regions image s0 sf st cy ∧
      sf.pc = pcAt ret ∧ MemOnlyIn s sf tPtr (tPtr + 16 * k) ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
      (if (r0.toNat + r1.toNat * 2 ^ 64) % 2 ^ k = 0 then
          sf.getReg .x10 = 0#64 ∧ sf.mem = s.mem
       else sf.getReg .x10 = 1#64 ∧
          FlagTableMem sf tPtr k polyLow ((r0.toNat + r1.toNat * 2 ^ 64) % 2 ^ k)) := by
  obtain ⟨t1, rt1, hpct1, hmt1, hx12_1, hrt1⟩ :=
    step_and_ex (regions := regions) (fetch_of_slice hpre (k := 14) (by decide) hpc) hpc (by decide)
  obtain ⟨t2, rt2, hpct2, hmt2, hx6_2, hrt2⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hpre (k := 15) (by decide) hpct1) hpct1 (by decide)
  have h12_val : t1.getReg .x12 = r1 &&& kMaskHi k := by rw [hx12_1, hx10, hx16]
  have h6_val : t2.getReg .x6 = (r0 &&& kMaskLo k) ||| (r1 &&& kMaskHi k) := by
    rw [hx6_2, hrt1 .x11 (by decide), hx11, h12_val]
  set alpha := (r0.toNat + r1.toNat * 2 ^ 64) % 2 ^ k
  have hpair : pairVal (r0 &&& kMaskLo k) (r1 &&& kMaskHi k) = alpha :=
    pairVal_mask_eq_mod (by omega) hk65 r0 r1
  by_cases hα0 : alpha = 0
  · have hx6_0 : t2.getReg .x6 = t2.getReg .x0 := by
      rw [h6_val, getReg_x0, pairVal_eq_zero_iff, hpair]; exact hα0
    obtain ⟨t3, rt3, hpct3, hmt3, hrt3⟩ :=
      step_bne_nt_ex (regions := regions) (fetch_of_slice hpre (k := 16) (by decide) hpct2) hpct2 hx6_0
    obtain ⟨t4, rt4, hpct4, hmt4, hx10_4, hrt4⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hpre (k := 17) (by decide) hpct3) hpct3 (by decide)
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hpre (k := 18) (by decide) hpct4) hpct4
        ((hrt4 .x1 (by decide)).trans ((hrt3 .x1).trans ((hrt2 .x1 (by decide)).trans
          ((hrt1 .x1 (by decide)).trans ((hsav .x1 (by decide)).trans hra))))) hret
    have hmsf : sf.mem = s.mem := hmf.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hm))))
    refine ⟨sf, 5, 5, by omega, by omega, (((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rf,
      hpcf, MemOnlyIn.of_mem_eq hmsf _ _, fun r hr => ?_, ?_⟩
    · have hne := isBabaiSaved_ne_flagTemps hr
      exact (hrf r).trans ((hrt4 r hne.2.2.2.1).trans ((hrt3 r).trans ((hrt2 r hne.2.1).trans
        ((hrt1 r hne.2.2.2.2.2.1).trans (hsav r hr)))))
    · simp only [hα0, ↓reduceIte]; exact ⟨by rw [hrf .x10, hx10_4, sext12_zero], hmsf⟩
  · have hx6_ne : t2.getReg .x6 ≠ t2.getReg .x0 := by
      rw [h6_val, getReg_x0]; intro h; exact hα0 (hpair.symm.trans ((pairVal_eq_zero_iff _ _).mp h))
    obtain ⟨t3, rt3, hpct3, hmt3, hrt3⟩ :=
      step_bne_taken_ex (regions := regions) (fetch_of_slice hpre (k := 16) (by decide) hpct2)
        hpct2 hx6_ne (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨t4, rt4, hpct4, hmt4, hx10_4, hrt4⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hpre (k := 19) (by decide) hpct3) hpct3 (by decide)
    have hpct4_20 : t4.pc = pcAt (base + 20) := by
      simpa only [show base + 19 + 1 = base + 20 by omega] using hpct4
    have hmt4_s : t4.mem = s.mem := hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hm)))
    have h4_oth : ∀ r, r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x12 → t4.getReg r = s0.getReg r := fun r hr =>
      (hrt4 r hr.2.1).trans ((hrt3 r).trans ((hrt2 r hr.1).trans (hrt1 r hr.2.2)))
    obtain ⟨sf, ⟨stL, cyL, hstL, hcyL, rL⟩, hpcf, hx10f, hmof, htabf, hsavf⟩ :=
      flagBuildLoop_spec hloop hBuf htEnd hk40 hk65 hpoly (Nat.mod_lt _ (by positivity)) hpair hret
        hpct4_20 ((h4_oth .x1 (by decide)).trans ((hsav .x1 (by decide)).trans hra))
        (hx10_4.trans ((hrt3 .x30).trans ((hrt2 .x30 (by decide)).trans ((hrt1 .x30 (by decide)).trans hx30))))
        ((h4_oth .x11 (by decide)).trans hx11)
        ((hrt4 .x12 (by decide)).trans ((hrt3 .x12).trans ((hrt2 .x12 (by decide)).trans h12_val)))
        ((h4_oth .x13 (by decide)).trans hx13) ((h4_oth .x14 (by decide)).trans hx14)
        ((h4_oth .x15 (by decide)).trans hx15) ((h4_oth .x16 (by decide)).trans hx16)
    refine ⟨sf, 4 + stL, 4 + cyL, by omega, by omega,
      (((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rL,
      hpcf, (MemOnlyIn.of_mem_eq hmt4_s _ _).trans hmof, fun r hr => ?_, ?_⟩
    · have hne := isBabaiSaved_ne_flagTemps hr
      exact (hsavf r hr).trans ((h4_oth r ⟨hne.2.1, hne.2.2.2.1, hne.2.2.2.2.2.1⟩).trans (hsav r hr))
    · simp only [hα0, ↓reduceIte]; exact ⟨hx10f, htabf⟩

/-- **Exact `RandCps` Specification of `flagSampleTableCode` (`S12`):**
Draws `(r0, r1) ← ($ᵗ BitVec 64) × ($ᵗ BitVec 64)`, sets `α = (r0 + r1 · 2^64) mod 2^k`
(exact uniform on `[0, 2^k)` for ALL `40 ≤ k ≤ 65`!):
- if `α = 0` (`Pr = 2^{-k}`), returns `a0 = 0#64` with `sf.mem = s.mem` in `≤ 20 * k + 28` cycles,
- if `α ≠ 0`, returns `a0 = 1#64` with `FlagTableMem sf tPtr k polyLow α` and
  `MemOnlyIn s sf tPtr (tPtr + 16 * k)` in `≤ 20 * k + 28` cycles! -/
theorem flagSampleTable_spec {regions : MemoryRegions} {image : Image}
    {base tPtr k polyLow ret : Nat} {s : State}
    (hslice : SliceAt image base flagSampleTableCode)
    (hBuf : BufOk regions image tPtr (2 * k) true)
    (htEnd : tPtr + 16 * k < 2 ^ 64)
    (hk40 : 40 ≤ k) (hk65 : k ≤ 65) (hpoly : polyLow < 2 ^ 30)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 tPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 k)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 polyLow) :
    ∃ (run : BitVec 64 × BitVec 64 → State × Nat × Nat),
      RandCps image (some regions) s
        (run <$> (do let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
                     let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
                     pure (r0, r1)))
        (20 * k + 28) (20 * k + 28) ∧
      ∀ (r0 r1 : BitVec 64),
        let sf := (run (r0, r1)).1
        let alpha := (r0.toNat + r1.toNat * 2 ^ 64) % 2 ^ k
        sf.pc = pcAt ret ∧
        MemOnlyIn s sf tPtr (tPtr + 16 * k) ∧
        (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
        (if alpha = 0 then sf.getReg .x10 = 0#64 ∧ sf.mem = s.mem
         else sf.getReg .x10 = 1#64 ∧ FlagTableMem sf tPtr k polyLow alpha) := by
  have hpre : SliceAt image base flagSamplePrefixCode := hslice.left
  have hloop : SliceAt image (base + 20) flagBuildLoopCode := hslice.right
  obtain ⟨sPre, ⟨stPre, cyPre, hstPre, hcyPre, rPre⟩, hpcPre, hmPre, hx5Pre,
      hx13Pre, hx14Pre, hx15Pre, hx16Pre, hx30Pre, hsavPre⟩ :=
    flagSample_mask_setup (regions := regions) hpre hk40 hk65 hpc hx10 hx13 hx14
  -- Step 12 (`AND x11, x10, x15`) using `step_and_ex` cleanly (zero `whnf` blowup!)
  have hstep12_ex : ∀ r0 : BitVec 64,
      ∃ sAnd : State, GuardedRuns regions image ((sPre.setReg .x10 r0).setPC (pcAt (base + 12))) sAnd 1 1 ∧
        sAnd.pc = pcAt (base + 13) ∧ sAnd.mem = s.mem ∧
        sAnd.getReg .x5 = 2#64 ∧ sAnd.getReg .x11 = r0 &&& kMaskLo k ∧
        sAnd.getReg .x13 = BitVec.ofNat 64 k ∧ sAnd.getReg .x14 = BitVec.ofNat 64 polyLow ∧
        sAnd.getReg .x15 = kMaskLo k ∧ sAnd.getReg .x16 = kMaskHi k ∧
        sAnd.getReg .x30 = BitVec.ofNat 64 tPtr ∧
        (∀ r, IsBabaiSaved r → sAnd.getReg r = s.getReg r) := by
    intro r0
    set sR0 := (sPre.setReg .x10 r0).setPC (pcAt (base + 12))
    have hpcR0 : sR0.pc = pcAt (base + 12) := pc_setPC
    have hR0_x10 : sR0.getReg .x10 = r0 := by
      dsimp only [sR0]; rw [getReg_setPC, getReg_setReg_eq_ne (by decide)]
    have hR0_oth : ∀ r, r ≠ .x10 → sR0.getReg r = sPre.getReg r := fun r hr => by
      dsimp only [sR0]; rw [getReg_setPC, getReg_setReg_other hr]
    obtain ⟨sAnd, rAnd, hpcAnd, hmAnd, hx11And, hrAnd⟩ :=
      step_and_ex (regions := regions) (fetch_of_slice hpre (k := 12) (by decide) hpcR0) hpcR0 (by decide)
    refine ⟨sAnd, rAnd, hpcAnd, hmAnd.trans hmPre,
      (hrAnd .x5 (by decide)).trans ((hR0_oth .x5 (by decide)).trans hx5Pre),
      by rw [hx11And, hR0_x10, hR0_oth .x15 (by decide), hx15Pre],
      (hrAnd .x13 (by decide)).trans ((hR0_oth .x13 (by decide)).trans hx13Pre),
      (hrAnd .x14 (by decide)).trans ((hR0_oth .x14 (by decide)).trans hx14Pre),
      (hrAnd .x15 (by decide)).trans ((hR0_oth .x15 (by decide)).trans hx15Pre),
      (hrAnd .x16 (by decide)).trans ((hR0_oth .x16 (by decide)).trans hx16Pre),
      (hrAnd .x30 (by decide)).trans ((hR0_oth .x30 (by decide)).trans hx30Pre),
      fun r hr => by
        have hne := isBabaiSaved_ne_flagTemps hr
        exact (hrAnd r hne.2.2.2.2.1).trans ((hR0_oth r hne.2.2.2.1).trans (hsavPre r hr))⟩
  obtain ⟨sAndFun, hA_spec⟩ := Classical.axiomOfChoice hstep12_ex
  let sAfterR1 : BitVec 64 → BitVec 64 → State := fun r0 r1 =>
    ((sAndFun r0).setReg .x10 r1).setPC (pcAt (base + 14))
  have hdet_post : ∀ p : BitVec 64 × BitVec 64,
      ∃ res : State × Nat × Nat, res.2.1 ≤ 20 * k + 15 ∧ res.2.2 ≤ 20 * k + 15 ∧
        GuardedRuns regions image (sAfterR1 p.1 p.2) res.1 res.2.1 res.2.2 ∧
        res.1.pc = pcAt ret ∧ MemOnlyIn s res.1 tPtr (tPtr + 16 * k) ∧
        (∀ r, IsBabaiSaved r → res.1.getReg r = s.getReg r) ∧
        (if (p.1.toNat + p.2.toNat * 2 ^ 64) % 2 ^ k = 0 then
            res.1.getReg .x10 = 0#64 ∧ res.1.mem = s.mem
         else res.1.getReg .x10 = 1#64 ∧
            FlagTableMem res.1 tPtr k polyLow ((p.1.toNat + p.2.toNat * 2 ^ 64) % 2 ^ k)) := by
    rintro ⟨r0, r1⟩
    have hA := hA_spec r0
    have hOth : ∀ r, r ≠ .x10 → (sAfterR1 r0 r1).getReg r = (sAndFun r0).getReg r := fun r hr => by
      dsimp only [sAfterR1]; rw [getReg_setPC, getReg_setReg_other hr]
    have hpcR1 : (sAfterR1 r0 r1).pc = pcAt (base + 14) := pc_setPC
    have hx10R1 : (sAfterR1 r0 r1).getReg .x10 = r1 := by
      dsimp only [sAfterR1]; rw [getReg_setPC, getReg_setReg_eq_ne (by decide)]
    have hmR1 : (sAfterR1 r0 r1).mem = s.mem := by
      dsimp only [sAfterR1]; rw [mem_setPC, mem_setReg]; exact hA.2.2.1
    obtain ⟨sf, st, cy, hst, hcy, hr, hpcf, hmof, hsavf, hres⟩ :=
      flagSample_post (regions := regions) (s0 := sAfterR1 r0 r1)
        hpre hloop hBuf htEnd hk40 hk65 hpoly hret hra hpcR1 hmR1 hx10R1
        ((hOth .x11 (by decide)).trans hA.2.2.2.2.1)
        ((hOth .x13 (by decide)).trans hA.2.2.2.2.2.1)
        ((hOth .x14 (by decide)).trans hA.2.2.2.2.2.2.1)
        ((hOth .x15 (by decide)).trans hA.2.2.2.2.2.2.2.1)
        ((hOth .x16 (by decide)).trans hA.2.2.2.2.2.2.2.2.1)
        ((hOth .x30 (by decide)).trans hA.2.2.2.2.2.2.2.2.2.1)
        (fun r hr => (hOth r (isBabaiSaved_ne_flagTemps hr).2.2.2.1).trans (hA.2.2.2.2.2.2.2.2.2.2 r hr))
    exact ⟨(sf, st, cy), hst, hcy, hr, hpcf, hmof, hsavf, hres⟩
  obtain ⟨postFun, hpost_spec⟩ := Classical.axiomOfChoice hdet_post
  have hdec11 : (image.code[base + 11]?).bind decodeInstruction = some (.base .ECALL) :=
    hpre.decoded_at (k := 11) (by decide)
  have hdec13 : (image.code[base + 13]?).bind decodeInstruction = some (.base .ECALL) :=
    hpre.decoded_at (k := 13) (by decide)
  have hR0 : RandCps image (some regions) sPre
      ((fun r0 => ((sPre.setReg .x10 r0).setPC (pcAt (base + 12)), 1, 1)) <$> ($ᵗ BitVec 64 : ProbComp (BitVec 64))) 1 1 :=
    RandCps.of_rand64 (hpre.idx_lt (k := 11) (by decide)) hpcPre hdec11 hx5Pre
  have hAndR1 : ∀ r0 ∈ support ($ᵗ BitVec 64 : ProbComp (BitVec 64)),
      RandCps image (some regions) ((sPre.setReg .x10 r0).setPC (pcAt (base + 12)))
        ((fun r1 => (sAfterR1 r0 r1, 1 + 1, 1 + 1)) <$> ($ᵗ BitVec 64 : ProbComp (BitVec 64))) 2 2 := by
    intro r0 _
    have hA := hA_spec r0
    have hR1 : RandCps image (some regions) (sAndFun r0)
        ((fun r1 => (sAfterR1 r0 r1, 1, 1)) <$> ($ᵗ BitVec 64 : ProbComp (BitVec 64))) 1 1 :=
      RandCps.of_rand64 (hpre.idx_lt (k := 13) (by decide)) hA.2.1 hdec13 hA.2.2.2.1
    exact randCps_det_pre hA.1 hR1
  have hAll := randCps_det_post (randCps_det_pre rPre (randCps_bind_map hR0 hAndR1))
    (post := postFun) (st2 := 20 * k + 15) (cy2 := 20 * k + 15)
    (fun p _ => ⟨(hpost_spec p).2.2.1, (hpost_spec p).1, (hpost_spec p).2.1⟩)
  refine ⟨_, hAll.mono (by omega) (by omega), fun r0 r1 => ?_⟩
  have hs := hpost_spec (r0, r1)
  exact ⟨hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩

end Submission.Tower
