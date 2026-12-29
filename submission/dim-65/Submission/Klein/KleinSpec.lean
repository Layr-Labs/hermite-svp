import Submission.Klein.KleinNDRand
import Submission.Math.Klein1D

/-!
# `dim-65` Relocatable RV64IM GPV Klein Sampler — Public Specification & Math Bridge (`KleinSpec`)

Exports the complete verified interface for `kleinNDCode` (`329` RV64IM instructions, `1,316` B,
zero `.rodata`, zero `CTZ` opcode, reusing `Submission.Common.mac64x128Code` verbatim):
1. **`kleinND_randCps_spec`:** Headline relocatable `RandCps` + `ProbEq` theorem matching the
   locked `#118`/`#119` ABI, `IsCalleeSaved` + `x0, x2, x3, x4` preservation, `MemExcept` framing,
   exact `qcnt256` memory accounting, `|w_j| < 2^{56+shift} ≤ 2^{59} < 2^{62}`, and worst-case
   cycle bound `cy ≤ (28 * kleinTriWords m + 12 * m + 1200) + (q - q') * 28`.
2. **Exact Verified 64-bit / 128-bit Constants (`LN2_FP_eq_floor`, `INV_E_128_eq_floor`):**
   Kernel-verified proofs that `LN2_FP = ⌊(ln 2) · 2^64⌋` and `INV_E_128 = ⌊2^128 / e⌋`.
3. **Exact `B2 + S10 + B6` Arithmetic & Probabilistic Bridge to `Submission.Math.Klein1D`:**
   - `kleinProposalEval_eq_quantExp`: bit-exact identity between `kleinProposalEval` and
     `Submission.Math.Klein1D.quantExp` (with zero underflow via `klein1D_E_fp_nonneg`).
   - `kleinBernKLim_unbiased_and_tail`: proves `k ∣ kleinBernKLim k` (exact zero-bias `1/k`) and
     rejection probability `< 2^{-58} < 1/1024`.
   - Exact `Finset.card` uniform-word probability laws (`ctz24_prob_card`, `w2_proposal_prob_card`,
     `bernE_accept_card`, `bernK_accept_card`, `kleinNDModel_support`).

Zero `sorry`, zero `native_decide`, zero `RiscvArtifact` imports.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

namespace Submission.Klein

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Rand Submission.Math.Klein1D
open OracleComp

-- =====================================================================
-- Section 1: Headline Relocatable Machine-Code Specification
-- =====================================================================

/-- **Headline Verified N-Dimensional GPV Klein Sampler Specification (`kleinND_randCps_spec`):**
Relocatable over arbitrary `(regions, image, base)`, matching the locked `#118`/`#119` ABI:
- `a0 (x10) = sb`, `a1 (x11) = m` (`1 ≤ m ≤ 65`), `a2 (x12) = outZPtr`, `a3 (x13) = shift` (`≤ 3`),
  `ra (x1) = pcAt retIdx`.
- Returns to `pcAt retIdx` with `a0 = 1#64` (success) or `0#64` (abort), preserves `IsCalleeSaved`
  and `x0, x2, x3, x4`, writes ONLY inside `KleinNDWritten sb outZPtr m`, updates `qcnt256` at
  `sb + 0x464850` to `q' ≤ q`, obeys `cycles ≤ (28 * kleinTriWords m + 12 * m + 1200) + (q - q') * 28`,
  stores `w_j = z_j * 2^shift` (`|w_j| < 2^{56+shift} ≤ 2^{59} < 2^{62}`) on success, and matches
  `kleinNDModel m M params shift q` identically in `ProbEq`. -/
theorem kleinND_randCps_spec {regions : MemoryRegions} {image : Image}
    {base sb outZPtr m shift retIdx : Nat}
    {s : State} {M : Nat → Nat → Int} {params : Nat → KleinCoordParam} {q : Nat}
    (hslice : SliceAt image base kleinNDCode)
    (hmem : KleinNDMemValid regions image s sb outZPtr m M params)
    (hsh : shift ≤ 3)
    (hpc : s.pc = pcAt base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 m)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 outZPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 shift)
    (hra : s.getReg .x1 = pcAt retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hq : qcnt256Val (rdW s (sb + KLEIN_OFF_QCNT + 0)) (rdW s (sb + KLEIN_OFF_QCNT + 8))
                     (rdW s (sb + KLEIN_OFF_QCNT + 16)) (rdW s (sb + KLEIN_OFF_QCNT + 24)) = q) :
    ∃ comp : ProbComp (State × Nat × Nat),
      RandCps image (some regions) s comp
        (28 * kleinTriWords m + 12 * m + 1200 + 28 * q)
        (28 * kleinTriWords m + 12 * m + 1200 + 28 * q) ∧
      (∀ res ∈ support comp,
        res.1.pc = pcAt retIdx ∧
        MemExcept s res.1 (KleinNDWritten sb outZPtr m) ∧
        (∀ r, IsCalleeSaved r → res.1.getReg r = s.getReg r) ∧
        (∀ r, KleinNDPreserved r → res.1.getReg r = s.getReg r) ∧
        let q' := qcnt256Val (rdW res.1 (sb + KLEIN_OFF_QCNT + 0)) (rdW res.1 (sb + KLEIN_OFF_QCNT + 8))
                             (rdW res.1 (sb + KLEIN_OFF_QCNT + 16)) (rdW res.1 (sb + KLEIN_OFF_QCNT + 24))
        q' ≤ q ∧ res.2.1 ≤ res.2.2 ∧
        res.2.2 ≤ 28 * kleinTriWords m + 12 * m + 1200 + (q - q') * 28 ∧
        (res.1.getReg .x10 = 1#64 ∨ res.1.getReg .x10 = 0#64) ∧
        (res.1.getReg .x10 = 1#64 →
          ∀ j, j < m →
            -(2 ^ (56 + shift) : Int) ≤ (rdW res.1 (outZPtr + 8 * j)).toInt ∧
            (rdW res.1 (outZPtr + 8 * j)).toInt < (2 ^ (56 + shift) : Int) ∧
            -(2 ^ 62 : Int) < (rdW res.1 (outZPtr + 8 * j)).toInt ∧
            (rdW res.1 (outZPtr + 8 * j)).toInt < (2 ^ 62 : Int))) ∧
      ProbEq ((fun r : State × Nat × Nat => kleinNDExtract outZPtr m sb r.1) <$> comp)
             (kleinNDModel m M params shift q) := by
  have hfix := kleinNDFixedCyc_le_spec hmem.1 hmem.2.1
  obtain ⟨comp, hrc, hsupp, hpeq⟩ :=
    kleinND_randCps (regions := regions) hslice hmem hsh hpc hx10 hx11 hx12 hx13 hra hret hq
  refine ⟨comp, hrc.mono (by omega) (by omega), ?_, hpeq⟩
  intro res hres
  obtain ⟨hpc', hme, hpr, hq', hle, _, hcy_spec, h10, hok⟩ := hsupp res hres
  exact ⟨hpc', hme, fun r hr => hpr r (kleinNDPreserved_of_isCalleeSaved hr), hpr,
    hq', hle, by rw [Nat.mul_comm (q - _) 28]; exact hcy_spec, h10, hok⟩

/-- Code size summary: `kleinNDCode` is `329` encodable RV64IM instructions (`1,316` bytes, zero `.rodata`). -/
theorem kleinNDCode_summary :
    kleinNDCode.length = 329 ∧ 4 * kleinNDCode.length = 1316 ∧ kleinNDCode.all isEncodable = true :=
  ⟨kleinNDCode_length, by rw [kleinNDCode_length], kleinNDCode_encodable⟩

-- =====================================================================
-- Section 2: Pure `kleinNDModel` Support & Range Bounds
-- =====================================================================

theorem kleinNDModel_support {m shift q : Nat} (hsh : shift ≤ 3)
    (M : Nat → Nat → Int) (params : Nat → KleinCoordParam)
    {r : Option (List Int) × Nat} (hr : r ∈ support (kleinNDModel m M params shift q)) :
    r.2 ≤ q ∧
    (∀ ws, r.1 = some ws →
      ws.length = m ∧
      r.2 + 6 * m ≤ q ∧
      ∀ j, j < m →
        -(2 ^ (56 + shift) : Int) ≤ ws.getD j 0 ∧
        ws.getD j 0 < (2 ^ (56 + shift) : Int) ∧
        -(2 ^ 62 : Int) < ws.getD j 0 ∧
        ws.getD j 0 < (2 ^ 62 : Int)) := by
  unfold kleinNDModel at hr
  simp only [support_bind, Set.mem_iUnion] at hr
  rcases hr with ⟨r1, hr1, hr⟩
  obtain ⟨hq1, hok1⟩ := kleinNDCoordLoop_support m M params m [] q r1 hr1
  cases h1 : r1.1 with
  | none =>
    rw [h1] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact ⟨hq1, fun _ h => by cases h⟩
  | some zs =>
    rw [h1] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr
    subst hr
    obtain ⟨hlen, hq_m, hbd⟩ := hok1 zs h1
    simp only [List.length_nil, Nat.add_zero] at hlen
    refine ⟨hq1, fun ws hws => ?_⟩
    cases hws
    refine ⟨by rw [List.length_map, hlen], hq_m, fun j hj => ?_⟩
    have hget : (zs.map (fun z => z * (2 ^ shift : Int))).getD j 0 = zs.getD j 0 * (2 ^ shift : Int) := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_map, hlen]; exact hj),
          List.getElem?_eq_getElem (by rw [hlen]; exact hj), List.getElem_map]
      rfl
    rw [hget]
    obtain ⟨hlo, hhi⟩ := hbd j hj
    have hp : (2 ^ (56 + shift) : Int) = (2 ^ 56 : Int) * (2 ^ shift : Int) := by rw [pow_add]
    have hpos : (0 : Int) < (2 ^ shift : Int) := by positivity
    have h59 : (2 ^ (56 + shift) : Int) ≤ (2 ^ 59 : Int) := by
      have : (2 ^ (56 + shift) : Nat) ≤ 2 ^ 59 := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast this
    refine ⟨by rw [hp]; nlinarith, by rw [hp]; nlinarith, by rw [hp] at h59; nlinarith, by rw [hp] at h59; nlinarith⟩

-- =====================================================================
-- Section 3: Kernel-Verified 64-bit `LN2_FP` & 128-bit `INV_E_128` Constants
-- =====================================================================

/-- Integer numerator of the degree-`(k-1)` Taylor polynomial of `exp(p / q)` scaled by `q^n1 * f`. -/
def expTaylorAux (p q f : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n1 => expTaylorAux p q f k n1 + p ^ k * q ^ (n1 - k) * (f / Nat.factorial k)

private theorem expTaylorAux_eq_sum (p q : Nat) (hq : 0 < q) (n1 : Nat) :
    ∀ k, k ≤ n1 + 1 →
      ((expTaylorAux p q (Nat.factorial n1) k n1 : Nat) : ℝ) /
        ((q : ℝ) ^ n1 * (Nat.factorial n1 : ℝ)) =
      ∑ j ∈ Finset.range k, ((p : ℝ) / (q : ℝ)) ^ j / (Nat.factorial j : ℝ) := by
  intro k
  induction k with
  | zero => intro _; simp only [expTaylorAux, Nat.cast_zero, zero_div, Finset.sum_range_zero]
  | succ k ih =>
    intro hk
    unfold expTaylorAux
    rw [Nat.cast_add, add_div, ih (by omega), Finset.sum_range_succ]
    congr 1
    have hkn : k ≤ n1 := by omega
    have hdvd : Nat.factorial k ∣ Nat.factorial n1 := Nat.factorial_dvd_factorial hkn
    have hq_ne : (q : ℝ) ≠ 0 := by positivity
    have hfk_ne : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    have hfn_ne : (Nat.factorial n1 : ℝ) ≠ 0 := by positivity
    have hdiv_cast : ((Nat.factorial n1 / Nat.factorial k : Nat) : ℝ) =
        (Nat.factorial n1 : ℝ) / (Nat.factorial k : ℝ) :=
      Nat.cast_div hdvd hfk_ne
    have hqpow : (q : ℝ) ^ n1 = (q : ℝ) ^ k * (q : ℝ) ^ (n1 - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    push_cast
    rw [hdiv_cast, div_pow, hqpow]
    field_simp [hq_ne, hfk_ne, hfn_ne]

/-- Exact 64-bit constant verification: `LN2_FP = 0xb17217f7d1cf79ab = ⌊(ln 2) · 2^64⌋`! -/
theorem LN2_FP_eq_floor : LN2_FP = Nat.floor (Real.log 2 * (2 : ℝ) ^ 64) := by
  symm
  rw [Nat.floor_eq_iff (mul_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) (by positivity))]
  have h264_pos : (0 : ℝ) < (2 : ℝ) ^ 64 := by positivity
  -- Upper bound on `exp(LN2_FP / 2^64) < 2`, hence `LN2_FP ≤ ln 2 * 2^64`:
  have hlo : (LN2_FP : ℝ) ≤ Real.log 2 * (2 : ℝ) ^ 64 := by
    rw [← div_le_iff₀ h264_pos, Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)]
    set x : ℝ := (LN2_FP : ℝ) / ((2 ^ 64 : Nat) : ℝ)
    have hx_eq : (LN2_FP : ℝ) / (2 : ℝ) ^ 64 = x := by dsimp only [x]; norm_num
    rw [hx_eq]
    have hx0 : 0 ≤ x := by dsimp only [x]; positivity
    have hx1 : x ≤ 1 := by
      dsimp only [x]; rw [div_le_one (by positivity)]; unfold LN2_FP; norm_num
    have hb := Real.exp_bound' hx0 hx1 (n := 19) (by decide)
    have hsum := expTaylorAux_eq_sum LN2_FP (2 ^ 64) (by decide) 18 19 le_rfl
    have hnat : expTaylorAux LN2_FP (2 ^ 64) (Nat.factorial 18) 19 18 * 2 ^ 64 * 19 * 19 +
        LN2_FP ^ 19 * 20 < 2 * (2 ^ 64) ^ 19 * Nat.factorial 19 * 19 := by decide
    have hreal : ((expTaylorAux LN2_FP (2 ^ 64) (Nat.factorial 18) 19 18 : Nat) : ℝ) *
        ((2 ^ 64 : Nat) : ℝ) * 19 * 19 + (LN2_FP : ℝ) ^ 19 * 20 <
        2 * ((2 ^ 64 : Nat) : ℝ) ^ 19 * (Nat.factorial 19 : ℝ) * 19 := by
      exact_mod_cast hnat
    have hcomb : ∑ j ∈ Finset.range 19, x ^ j / (Nat.factorial j : ℝ) +
        x ^ 19 * ((19 : ℝ) + 1) / ((Nat.factorial 19 : ℝ) * (19 : ℝ)) < 2 := by
      rw [← hsum]; dsimp only [x]
      have hfac19 : (Nat.factorial 19 : ℝ) = 19 * (Nat.factorial 18 : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hpow19 : ((2 ^ 64 : Nat) : ℝ) ^ 19 = ((2 ^ 64 : Nat) : ℝ) ^ 18 * ((2 ^ 64 : Nat) : ℝ) := by
        rw [pow_succ]
      rw [div_pow, show ((19 : ℝ) + 1) = 20 by norm_num]
      have hden_pos : (0 : ℝ) < ((2 ^ 64 : Nat) : ℝ) ^ 19 * (Nat.factorial 19 : ℝ) * 19 := by positivity
      rw [← sub_pos]
      have hrew : 2 - ((expTaylorAux LN2_FP (2 ^ 64) (Nat.factorial 18) 19 18 : ℝ) /
            (((2 ^ 64 : Nat) : ℝ) ^ 18 * (Nat.factorial 18 : ℝ)) +
            (LN2_FP : ℝ) ^ 19 / ((2 ^ 64 : Nat) : ℝ) ^ 19 * 20 / ((Nat.factorial 19 : ℝ) * 19)) =
          (2 * ((2 ^ 64 : Nat) : ℝ) ^ 19 * (Nat.factorial 19 : ℝ) * 19 -
            ((expTaylorAux LN2_FP (2 ^ 64) (Nat.factorial 18) 19 18 : ℝ) * ((2 ^ 64 : Nat) : ℝ) * 19 * 19 +
              (LN2_FP : ℝ) ^ 19 * 20)) /
          (((2 ^ 64 : Nat) : ℝ) ^ 19 * (Nat.factorial 19 : ℝ) * 19) := by
        rw [hfac19, hpow19]; field_simp [(by positivity : ((2 ^ 64 : Nat) : ℝ) ≠ 0),
          (by positivity : (Nat.factorial 18 : ℝ) ≠ 0)]
      rw [hrew]; exact div_pos (by linarith) hden_pos
    exact le_trans hb hcomb.le
  -- Lower bound on `exp((LN2_FP + 1) / 2^64) > 2`, hence `ln 2 * 2^64 < LN2_FP + 1`:
  have hhi : Real.log 2 * (2 : ℝ) ^ 64 < (LN2_FP : ℝ) + 1 := by
    rw [← lt_div_iff₀ h264_pos, Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
    set x : ℝ := ((LN2_FP + 1 : Nat) : ℝ) / ((2 ^ 64 : Nat) : ℝ)
    have hx_eq : ((LN2_FP : ℝ) + 1) / (2 : ℝ) ^ 64 = x := by dsimp only [x]; norm_num
    rw [hx_eq]
    have hs := Real.sum_le_exp_of_nonneg (x := x) (by dsimp only [x]; positivity) 19
    have hsum := expTaylorAux_eq_sum (LN2_FP + 1) (2 ^ 64) (by decide) 18 19 le_rfl
    have hnat : 2 * (2 ^ 64) ^ 18 * Nat.factorial 18 <
        expTaylorAux (LN2_FP + 1) (2 ^ 64) (Nat.factorial 18) 19 18 := by decide
    have hreal : 2 * ((2 ^ 64 : Nat) : ℝ) ^ 18 * (Nat.factorial 18 : ℝ) <
        ((expTaylorAux (LN2_FP + 1) (2 ^ 64) (Nat.factorial 18) 19 18 : Nat) : ℝ) := by
      exact_mod_cast hnat
    have h2lt : (2 : ℝ) < ∑ j ∈ Finset.range 19, x ^ j / (Nat.factorial j : ℝ) := by
      rw [← hsum]
      rw [lt_div_iff₀ (by positivity)]
      linarith
    exact lt_of_lt_of_le h2lt hs
  exact ⟨hlo, hhi⟩

/-- Exact 128-bit constant verification: `INV_E_128 = ⌊2^128 / e⌋`! -/
theorem INV_E_128_eq_floor : INV_E_128 = Nat.floor ((2 : ℝ) ^ 128 / Real.exp 1) := by
  symm
  rw [Nat.floor_eq_iff (div_nonneg (by positivity) (Real.exp_pos 1).le)]
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hsum := expTaylorAux_eq_sum 1 1 (by decide) 34 35 le_rfl
  simp only [Nat.cast_one, one_pow, one_mul, div_one] at hsum
  have hlo : (INV_E_128 : ℝ) ≤ (2 : ℝ) ^ 128 / Real.exp 1 := by
    rw [le_div_iff₀ he_pos]
    have hb := Real.exp_bound' (x := (1 : ℝ)) (by norm_num) (by norm_num) (n := 35) (by decide)
    simp only [one_pow, one_mul] at hb
    rw [← hsum] at hb
    have hnat : INV_E_128 * (expTaylorAux 1 1 (Nat.factorial 34) 35 34 * 35 * 35 + 36) ≤
        2 ^ 128 * Nat.factorial 35 * 35 := by decide
    have hreal : (INV_E_128 : ℝ) * (((expTaylorAux 1 1 (Nat.factorial 34) 35 34 : Nat) : ℝ) * 35 * 35 + 36) ≤
        (2 : ℝ) ^ 128 * (Nat.factorial 35 : ℝ) * 35 := by exact_mod_cast hnat
    have hfac35 : (Nat.factorial 35 : ℝ) = 35 * (Nat.factorial 34 : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hup : (INV_E_128 : ℝ) * (((expTaylorAux 1 1 (Nat.factorial 34) 35 34 : Nat) : ℝ) / (Nat.factorial 34 : ℝ) +
        ((35 : ℝ) + 1) / ((Nat.factorial 35 : ℝ) * (35 : ℝ))) ≤ (2 : ℝ) ^ 128 := by
      have hrew : ((expTaylorAux 1 1 (Nat.factorial 34) 35 34 : Nat) : ℝ) / (Nat.factorial 34 : ℝ) +
          ((35 : ℝ) + 1) / ((Nat.factorial 35 : ℝ) * (35 : ℝ)) =
          (((expTaylorAux 1 1 (Nat.factorial 34) 35 34 : Nat) : ℝ) * 35 * 35 + 36) /
            ((Nat.factorial 35 : ℝ) * 35) := by
        rw [hfac35, show ((35 : ℝ) + 1) = 36 by norm_num]
        field_simp [(by positivity : (Nat.factorial 34 : ℝ) ≠ 0)]
      rw [hrew, mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith [hreal]
    exact le_trans (mul_le_mul_of_nonneg_left hb (by positivity)) hup
  have hhi : (2 : ℝ) ^ 128 / Real.exp 1 < (INV_E_128 : ℝ) + 1 := by
    rw [div_lt_iff₀ he_pos]
    have hs := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 35
    simp only [one_pow] at hs
    rw [← hsum] at hs
    have hnat : 2 ^ 128 * Nat.factorial 34 <
        (INV_E_128 + 1) * expTaylorAux 1 1 (Nat.factorial 34) 35 34 := by decide
    have hreal : (2 : ℝ) ^ 128 * (Nat.factorial 34 : ℝ) <
        ((INV_E_128 : ℝ) + 1) * ((expTaylorAux 1 1 (Nat.factorial 34) 35 34 : Nat) : ℝ) := by
      exact_mod_cast hnat
    have hlt : (2 : ℝ) ^ 128 < ((INV_E_128 : ℝ) + 1) *
        (((expTaylorAux 1 1 (Nat.factorial 34) 35 34 : Nat) : ℝ) / (Nat.factorial 34 : ℝ)) := by
      rw [mul_div_assoc', lt_div_iff₀ (by positivity)]; exact hreal
    exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left hs (by positivity))
  exact ⟨hlo, hhi⟩

-- =====================================================================
-- Section 4: Exact `B2 + S10 + B6` Arithmetic & Probability Bridges
-- =====================================================================

/-- **Exact Arithmetic Identity (`kleinProposalEval` = `Submission.Math.Klein1D.quantExp`):**
Whenever `w0.toNat % 2^24 ≠ 0` (`G ≤ 23`) and `p` holds valid quantized coordinate parameters
with `C_max_fp ≥ ⌈C_max · 2^64⌉ + 2`, the RV64IM proposal evaluator produces the EXACT
signed integer `z_base + pow2GeomIndex p.m_j (sBit, G, r)` and the EXACT fixed-point exponent
`quantExp σ p.m_j p.cMaxFp.toNat c_fp sBit G r` (with ZERO unsigned underflow!). -/
theorem kleinProposalEval_eq_quantExp {σ : ℝ} (hσ : (23 / 10 : ℝ) ≤ σ)
    {p : KleinCoordParam} {c_fp : Nat} (hcfp : c_fp < 2 ^ 46)
    (hinv : p.invSig2 = Nat.floor ((Real.pi / σ ^ 2) * (2 : ℝ) ^ 104))
    (hcMax : Nat.ceil (cMaxOf (alphaOf σ p.m_j) * (2 : ℝ) ^ 64) + 2 ≤ p.cMaxFp.toNat)
    (z_base : Int) (w0 w2 : BitVec 64) (hw0 : w0.toNat % 2 ^ 24 ≠ 0) :
    let prop := kleinProposalEval p c_fp z_base w0 w2
    let rFin : Fin (2 ^ p.m_j) := ⟨(w2.toNat / 2) % 2 ^ p.m_j, Nat.mod_lt _ (by positivity)⟩
    prop.G ≤ 23 ∧
    prop.zCand = z_base + pow2GeomIndex p.m_j (prop.sBit, prop.G, rFin) ∧
    (prop.eInt : ℝ) + (prop.pFrac : ℝ) / (2 : ℝ) ^ 64 =
      quantExp σ p.m_j p.cMaxFp.toNat c_fp prop.sBit prop.G rFin := by
  intro prop rFin
  have hG_lt : prop.G < 24 := ctzNat_lt hw0
  have hG_le : prop.G ≤ 23 := by omega
  have hz : prop.zCand = z_base + pow2GeomIndex p.m_j (prop.sBit, prop.G, rFin) := by
    rw [show (pow2GeomIndex p.m_j) (prop.sBit, prop.G, rFin) =
        encodeSignedInt prop.sBit (prop.G * 2 ^ p.m_j + rFin.val) from rfl]
    dsimp only [prop, kleinProposalEval, rFin, encodeSignedInt]
    by_cases hsb : w2.toNat % 2 = 1
    · simp only [hsb, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; ring
    · simp only [hsb, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; ring
  set term1 : Nat := (prop.dFp * prop.dFp * p.invSig2) / 2 ^ 132
  set sumE : Nat := term1 + p.cMaxFp.toNat
  set gLn2 : Nat := prop.G * LN2_FP
  set eFp : Nat := if sumE < gLn2 then 0 else sumE - gLn2
  have hnn : gLn2 ≤ sumE := by
    dsimp only [gLn2, sumE, term1]
    rw [LN2_FP_eq_floor]
    have h := klein1D_E_fp_nonneg hσ p.hm_j hG_le hcfp hcMax prop.sBit rFin
    dsimp only [prop, kleinProposalEval, rFin] at h ⊢
    rw [hinv]
    cases hsb : decide (w2.toNat % 2 = 1)
    · simp only [hsb, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
    · simp only [hsb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
  have heq_e : (prop.eInt : ℝ) + (prop.pFrac : ℝ) / (2 : ℝ) ^ 64 =
      quantExp σ p.m_j p.cMaxFp.toNat c_fp prop.sBit prop.G rFin := by
    have hsplit : (prop.eInt : ℝ) + (prop.pFrac : ℝ) / (2 : ℝ) ^ 64 = (eFp : ℝ) / (2 : ℝ) ^ 64 := by
      have hdm : prop.eInt * 2 ^ 64 + prop.pFrac = eFp := by
        have h1 : prop.eInt = eFp / 2 ^ 64 := rfl
        have h2 : prop.pFrac = eFp % 2 ^ 64 := rfl
        rw [h1, h2]
        have := Nat.div_add_mod eFp (2 ^ 64)
        rw [Nat.mul_comm] at this; exact this
      have hcast : (prop.eInt : ℝ) * (2 : ℝ) ^ 64 + (prop.pFrac : ℝ) = (eFp : ℝ) := by
        exact_mod_cast hdm
      field_simp [(by positivity : (2 : ℝ) ^ 64 ≠ 0)]; linarith
    rw [hsplit]
    have hefp_eq : (eFp : ℝ) = (term1 : ℝ) - (prop.G : ℝ) * (LN2_FP : ℝ) + (p.cMaxFp.toNat : ℝ) := by
      have henat : eFp = sumE - gLn2 := by
        dsimp only [eFp]
        exact ite_eq_right_iff.mpr (fun hlt => by omega)
      rw [henat, Nat.cast_sub hnn]; dsimp only [sumE, gLn2]; push_cast; ring
    rw [hefp_eq, LN2_FP_eq_floor]
    unfold quantExp
    dsimp only [term1, prop, kleinProposalEval, rFin]
    rw [hinv]
    by_cases hsb : w2.toNat % 2 = 1
    · simp only [hsb, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · simp only [hsb, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨hG_le, hz, heq_e⟩

/-- **`Bern(1/k)` Exact Unbiasedness & Rejection Tail (`3 ≤ k < 64`):**
`kleinBernKLim k` is an exact multiple of `k` (zero modulo bias on `u2 < kleinBernKLim k`), and
the rejection probability `(2^64 - kleinBernKLim k) / 2^64` is `< 2^{-58} < 1/1024`. -/
theorem kleinBernKLim_unbiased_and_tail {k : Nat} (hk3 : 3 ≤ k) (hk64 : k < 64) :
    k ∣ kleinBernKLim k ∧
    2 ^ 64 - kleinBernKLim k ≤ k ∧
    ((2 ^ 64 - kleinBernKLim k : Nat) : ℝ) / (2 : ℝ) ^ 64 < (2 : ℝ) ^ (-58 : ℤ) ∧
    ((2 ^ 64 - kleinBernKLim k : Nat) : ℝ) / (2 : ℝ) ^ 64 < 1 / 1024 := by
  unfold kleinBernKLim
  have hk_pos : 0 < k := by omega
  have hmod_lt : (2 ^ 64 - 1) % k < k := Nat.mod_lt _ hk_pos
  have hmod_le : (2 ^ 64 - 1) % k ≤ 2 ^ 64 - 1 := Nat.mod_le _ _
  have hdvd : k ∣ 2 ^ 64 - 1 - (2 ^ 64 - 1) % k := by
    refine ⟨(2 ^ 64 - 1) / k, ?_⟩
    have := Nat.div_add_mod (2 ^ 64 - 1) k
    omega
  have hrem_le : 2 ^ 64 - (2 ^ 64 - 1 - (2 ^ 64 - 1) % k) ≤ k := by omega
  have hlt64 : ((2 ^ 64 - (2 ^ 64 - 1 - (2 ^ 64 - 1) % k) : Nat) : ℝ) < 64 := by
    exact_mod_cast (by omega : 2 ^ 64 - (2 ^ 64 - 1 - (2 ^ 64 - 1) % k) < 64)
  have h58 : ((2 ^ 64 - (2 ^ 64 - 1 - (2 ^ 64 - 1) % k) : Nat) : ℝ) / (2 : ℝ) ^ 64 < (2 : ℝ) ^ (-58 : ℤ) := by
    calc ((2 ^ 64 - (2 ^ 64 - 1 - (2 ^ 64 - 1) % k) : Nat) : ℝ) / (2 : ℝ) ^ 64
        < 64 / (2 : ℝ) ^ 64 := div_lt_div_of_pos_right hlt64 (by positivity)
      _ = (2 : ℝ) ^ (-58 : ℤ) := by norm_num
  exact ⟨hdvd, hrem_le, h58, lt_trans h58 (by norm_num)⟩

/-- Exact uniform-word count for `ctz24`:
- `w0 % 2^24 = 0` holds for exactly `2^40` out of `2^64` words (`Pr = 2^{-24}`),
- `w0 % 2^24 ≠ 0 ∧ ctz24 w0 = g` (`g < 24`) holds for exactly `2^{63 - g}` words (`Pr = 2^{-(g+1)}`). -/
theorem ctz24_prob_card :
    (Finset.univ.filter (fun w : BitVec 64 => w.toNat % 2 ^ 24 = 0)).card = 2 ^ 40 ∧
    ∀ g, g < 24 →
      (Finset.univ.filter (fun w : BitVec 64 => w.toNat % 2 ^ 24 ≠ 0 ∧ ctz24 w = g)).card =
        2 ^ (63 - g) := by
  constructor
  · have hbij : (Finset.univ.filter (fun w : BitVec 64 => w.toNat % 2 ^ 24 = 0)).card =
        (Finset.range (2 ^ 40)).card := by
      refine Finset.card_bij (fun w _ => w.toNat / 2 ^ 24) ?_ ?_ ?_
      · intro w hw
        have hlt := w.isLt
        rw [Finset.mem_range]; omega
      · intro a ha b hb hab
        have ha0 := (Finset.mem_filter.mp ha).2
        have hb0 := (Finset.mem_filter.mp hb).2
        apply BitVec.eq_of_toNat_eq; omega
      · intro q hq
        rw [Finset.mem_range] at hq
        refine ⟨BitVec.ofNat 64 (q * 2 ^ 24), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [bv64_toNat_eq (by omega), Nat.mul_mod_left]
        · rw [bv64_toNat_eq (by omega), Nat.mul_div_cancel _ (by decide)]
    rw [hbij, Finset.card_range]
  · intro g hg
    have hiff : ∀ w : BitVec 64,
        (w.toNat % 2 ^ 24 ≠ 0 ∧ ctz24 w = g) ↔
        (w.toNat % 2 ^ g = 0 ∧ (w.toNat / 2 ^ g) % 2 = 1) := by
      intro w
      constructor
      · intro ⟨hne, heq⟩
        have hsp := ctzNat_spec hne
        unfold ctz24 at heq
        rw [heq] at hsp
        exact ⟨Nat.mod_eq_zero_of_dvd hsp.1, hsp.2⟩
      · intro ⟨hdiv, hodd⟩
        have hpow_g : 0 < 2 ^ g := by positivity
        have hpow_24 : 2 ^ 24 = 2 ^ g * 2 ^ (24 - g) := by
          rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        have hne : w.toNat % 2 ^ 24 ≠ 0 := by
          intro hz
          obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hz
          have h2 : 2 ∣ 2 ^ (24 - g) := by
            have : 2 ^ (24 - g) = 2 * 2 ^ (23 - g) := by
              rw [show 24 - g = (23 - g) + 1 by omega, Nat.pow_succ']
            exact ⟨2 ^ (23 - g), this⟩
          obtain ⟨m, hm⟩ := h2
          have hdiv' : w.toNat / 2 ^ g = 2 * (m * q) := by
            rw [hq, hpow_24, hm, show 2 ^ g * (2 * m) * q = (2 * (m * q)) * 2 ^ g by ring,
                Nat.mul_div_cancel _ hpow_g]
          rw [hdiv', Nat.mul_mod_right] at hodd; omega
        refine ⟨hne, ?_⟩
        unfold ctz24
        rw [ctzNat_eq_of_div_pow (by omega) hdiv]
        have hsub : 24 - g = (23 - g) + 1 := by omega
        rw [hsub]; unfold ctzNat; simp only [hodd, ↓reduceIte, Nat.add_zero]
    have hbij : (Finset.univ.filter (fun w : BitVec 64 => w.toNat % 2 ^ 24 ≠ 0 ∧ ctz24 w = g)).card =
        (Finset.range (2 ^ (63 - g))).card := by
      have hp64 : 2 ^ 64 = 2 ^ (63 - g) * 2 * 2 ^ g := by
        rw [mul_assoc, ← Nat.pow_succ', ← Nat.pow_add, show 63 - g + (g + 1) = 64 by omega]
      have hpg : 0 < 2 ^ g := by positivity
      refine Finset.card_bij (fun w _ => (w.toNat / 2 ^ g) / 2) ?_ ?_ ?_
      · intro w _
        have hlt := w.isLt
        rw [Finset.mem_range]
        have h1 : w.toNat < 2 ^ (63 - g) * (2 * 2 ^ g) := by rw [← mul_assoc, ← hp64]; exact hlt
        rw [Nat.div_div_eq_div_mul, mul_comm (2 ^ g) 2]
        exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr h1
      · intro a ha b hb hab
        have ⟨ha1, ha2⟩ := (hiff a).mp (Finset.mem_filter.mp ha).2
        have ⟨hb1, hb2⟩ := (hiff b).mp (Finset.mem_filter.mp hb).2
        have ha_q : a.toNat / 2 ^ g = 2 * ((a.toNat / 2 ^ g) / 2) + 1 := by omega
        have hb_q : b.toNat / 2 ^ g = 2 * ((b.toNat / 2 ^ g) / 2) + 1 := by omega
        have ha_eq : a.toNat = (a.toNat / 2 ^ g) * 2 ^ g := by
          have := Nat.div_add_mod a.toNat (2 ^ g); rw [ha1, Nat.add_zero, Nat.mul_comm] at this; omega
        have hb_eq : b.toNat = (b.toNat / 2 ^ g) * 2 ^ g := by
          have := Nat.div_add_mod b.toNat (2 ^ g); rw [hb1, Nat.add_zero, Nat.mul_comm] at this; omega
        apply BitVec.eq_of_toNat_eq
        rw [ha_eq, hb_eq, ha_q, hb_q, hab]
      · intro q hq
        rw [Finset.mem_range] at hq
        have hval_lt : (2 * q + 1) * 2 ^ g < 2 ^ 64 := by
          rw [hp64]
          have : 2 * q + 1 < 2 ^ (63 - g) * 2 := by omega
          exact Nat.mul_lt_mul_of_pos_right this hpg
        refine ⟨BitVec.ofNat 64 ((2 * q + 1) * 2 ^ g), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, (hiff _).mpr ?_⟩
          rw [bv64_toNat_eq hval_lt, Nat.mul_mod_left, Nat.mul_div_cancel _ hpg]
          exact ⟨rfl, by omega⟩
        · rw [bv64_toNat_eq hval_lt, Nat.mul_div_cancel _ hpg]; omega
    rw [hbij, Finset.card_range]

/-- Exact uniform-word count for `w2` (`sBit` + `m_j`-bit `r`, `m_j ≤ 13`):
exactly `2^{63 - m_j}` out of `2^64` words (`Pr = 1 / (2 * 2^{m_j})`). -/
theorem w2_proposal_prob_card {m_j : Nat} (hm : m_j ≤ 13) (sBit : Bool) {r : Nat} (hr : r < 2 ^ m_j) :
    (Finset.univ.filter (fun w2 : BitVec 64 =>
      decide (w2.toNat % 2 = 1) = sBit ∧ (w2.toNat / 2) % 2 ^ m_j = r)).card = 2 ^ (63 - m_j) := by
  have hpm : 0 < 2 ^ m_j := by positivity
  have hp64 : 2 ^ 64 = 2 ^ (63 - m_j) * (2 * 2 ^ m_j) := by
    rw [← Nat.pow_succ', ← Nat.pow_add, show 63 - m_j + (m_j + 1) = 64 by omega]
  set sb : Nat := if sBit then 1 else 0
  have hsb_lt : sb < 2 := by dsimp only [sb]; split_ifs <;> decide
  have hbij : (Finset.univ.filter (fun w2 : BitVec 64 =>
      decide (w2.toNat % 2 = 1) = sBit ∧ (w2.toNat / 2) % 2 ^ m_j = r)).card =
      (Finset.range (2 ^ (63 - m_j))).card := by
    refine Finset.card_bij (fun w2 _ => (w2.toNat / 2) / 2 ^ m_j) ?_ ?_ ?_
    · intro w2 _
      have hlt := w2.isLt
      rw [Finset.mem_range, Nat.div_div_eq_div_mul]
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← hp64]; exact hlt)
    · intro a ha b hb hab
      have ⟨ha1, ha2⟩ := (Finset.mem_filter.mp ha).2
      have ⟨hb1, hb2⟩ := (Finset.mem_filter.mp hb).2
      have hmod_ab : a.toNat % 2 = b.toNat % 2 := by
        cases sBit
        · have : ¬(a.toNat % 2 = 1) := by simpa using ha1
          have : ¬(b.toNat % 2 = 1) := by simpa using hb1
          omega
        · have : a.toNat % 2 = 1 := by simpa using ha1
          have : b.toNat % 2 = 1 := by simpa using hb1
          omega
      have ha_d := Nat.div_add_mod (a.toNat / 2) (2 ^ m_j)
      have hb_d := Nat.div_add_mod (b.toNat / 2) (2 ^ m_j)
      have hdiv_eq : a.toNat / 2 = b.toNat / 2 := by rw [← ha_d, ← hb_d, hab, ha2, hb2]
      apply BitVec.eq_of_toNat_eq; omega
    · intro q hq
      rw [Finset.mem_range] at hq
      set val : Nat := 2 * (q * 2 ^ m_j + r) + sb
      have hval_lt : val < 2 ^ 64 := by
        dsimp only [val]
        have h1 : q * 2 ^ m_j + r < 2 ^ (63 - m_j) * 2 ^ m_j := by
          have : q + 1 ≤ 2 ^ (63 - m_j) := hq
          have : (q + 1) * 2 ^ m_j ≤ 2 ^ (63 - m_j) * 2 ^ m_j := Nat.mul_le_mul_right _ this
          linarith
        rw [hp64]; linarith
      refine ⟨BitVec.ofNat 64 val, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [bv64_toNat_eq hval_lt]; dsimp only [val, sb]
          cases sBit <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · have : (2 * (q * 2 ^ m_j + r) + 0) % 2 = 0 := by omega
            rw [this]; decide
          · have : (2 * (q * 2 ^ m_j + r) + 1) % 2 = 1 := by omega
            rw [this]; decide
        · rw [bv64_toNat_eq hval_lt]
          have hdiv2 : val / 2 = q * 2 ^ m_j + r := by dsimp only [val]; omega
          rw [hdiv2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
      · rw [bv64_toNat_eq hval_lt]
        have hdiv2 : val / 2 = q * 2 ^ m_j + r := by dsimp only [val]; omega
        rw [hdiv2, Nat.mul_comm q (2 ^ m_j), Nat.mul_add_div hpm, Nat.div_eq_of_lt hr, Nat.add_zero]
  rw [hbij, Finset.card_range]

/-- Exact uniform-word count for 128-bit `Bern(1/e)` (`Pr = INV_E_128 / 2^{128}`):
exactly `INV_E_128` pairs `(uLo, uHi) ∈ (BitVec 64)^2` satisfy `uLo + uHi * 2^64 < INV_E_128`. -/
private theorem bernE_accept_card_of_all (s : Finset (BitVec 64 × BitVec 64))
    (hs : ∀ p, p ∈ s) :
    (s.filter (fun p => p.1.toNat + p.2.toNat * 2 ^ 64 < INV_E_128)).card = INV_E_128 := by
  have hbij : (s.filter (fun p =>
      p.1.toNat + p.2.toNat * 2 ^ 64 < INV_E_128)).card = (Finset.range INV_E_128).card := by
    refine Finset.card_bij (fun p _ => p.1.toNat + p.2.toNat * 2 ^ 64) ?_ ?_ ?_
    · intro p hp; exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    · intro a _ b _ hab
      have ha1 := a.1.isLt; have hb1 := b.1.isLt
      have h1 : a.1.toNat = b.1.toNat := by omega
      have h2 : a.2.toNat = b.2.toNat := by omega
      exact Prod.ext (BitVec.eq_of_toNat_eq h1) (BitVec.eq_of_toNat_eq h2)
    · intro n hn
      rw [Finset.mem_range] at hn
      have hlt128 : n < 2 ^ 128 := lt_trans hn (by decide)
      refine ⟨(BitVec.ofNat 64 (n % 2 ^ 64), BitVec.ofNat 64 (n / 2 ^ 64)), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨hs _, ?_⟩
        rw [bv64_toNat_eq (Nat.mod_lt _ (by decide)), bv64_toNat_eq (by omega)]
        have := Nat.div_add_mod n (2 ^ 64); rw [Nat.mul_comm] at this; omega
      · rw [bv64_toNat_eq (Nat.mod_lt _ (by decide)), bv64_toNat_eq (by omega)]
        have := Nat.div_add_mod n (2 ^ 64); rw [Nat.mul_comm] at this; omega
  rw [hbij, Finset.card_range]

theorem bernE_accept_card :
    (Finset.univ.filter (fun p : BitVec 64 × BitVec 64 =>
      p.1.toNat + p.2.toNat * 2 ^ 64 < INV_E_128)).card = INV_E_128 :=
  bernE_accept_card_of_all Finset.univ Finset.mem_univ

/-- Exact uniform-word counts for `Bern(1/k)` (`3 ≤ k < 64`):
out of `kleinBernKLim k` accepted inputs `u2 < kleinBernKLim k`, EXACTLY `kleinBernKLim k / k`
satisfy `u2 % k = 0` (exact conditional probability `1 / k` with zero bias!). -/
theorem bernK_accept_card {k : Nat} (hk3 : 3 ≤ k) (hk64 : k < 64) :
    (Finset.univ.filter (fun u2 : BitVec 64 => u2.toNat < kleinBernKLim k)).card = kleinBernKLim k ∧
    (Finset.univ.filter (fun u2 : BitVec 64 => u2.toNat < kleinBernKLim k ∧ u2.toNat % k = 0)).card =
      kleinBernKLim k / k ∧
    k * (kleinBernKLim k / k) = kleinBernKLim k := by
  have hk_pos : 0 < k := by omega
  have hlim_lt : kleinBernKLim k < 2 ^ 64 := by unfold kleinBernKLim; omega
  have hdvd := (kleinBernKLim_unbiased_and_tail hk3 hk64).1
  have hmul : k * (kleinBernKLim k / k) = kleinBernKLim k := Nat.mul_div_cancel' hdvd
  refine ⟨?_, ?_, hmul⟩
  · have hbij : (Finset.univ.filter (fun u2 : BitVec 64 => u2.toNat < kleinBernKLim k)).card =
        (Finset.range (kleinBernKLim k)).card := by
      refine Finset.card_bij (fun u2 _ => u2.toNat) ?_ ?_ ?_
      · intro u2 hu; exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
      · intro a _ b _ hab; exact BitVec.eq_of_toNat_eq hab
      · intro n hn
        rw [Finset.mem_range] at hn
        exact ⟨BitVec.ofNat 64 n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [bv64_toNat_eq (by omega)]; exact hn⟩,
          bv64_toNat_eq (by omega)⟩
    rw [hbij, Finset.card_range]
  · have hbij : (Finset.univ.filter (fun u2 : BitVec 64 => u2.toNat < kleinBernKLim k ∧ u2.toNat % k = 0)).card =
        (Finset.range (kleinBernKLim k / k)).card := by
      refine Finset.card_bij (fun u2 _ => u2.toNat / k) ?_ ?_ ?_
      · intro u2 hu
        have hlt := (Finset.mem_filter.mp hu).2.1
        rw [Finset.mem_range]
        exact (Nat.div_lt_iff_lt_mul hk_pos).mpr (by rw [mul_comm, hmul]; exact hlt)
      · intro a ha b hb hab
        have ha0 := (Finset.mem_filter.mp ha).2.2
        have hb0 := (Finset.mem_filter.mp hb).2.2
        have ha_d := Nat.div_add_mod a.toNat k
        have hb_d := Nat.div_add_mod b.toNat k
        have hnat_eq : a.toNat = b.toNat := by rw [← ha_d, ← hb_d, hab, ha0, hb0]
        exact BitVec.eq_of_toNat_eq hnat_eq
      · intro q hq
        rw [Finset.mem_range] at hq
        have hqk_lt : q * k < kleinBernKLim k := by
          have := Nat.mul_lt_mul_of_pos_right hq hk_pos
          rwa [Nat.mul_comm (kleinBernKLim k / k) k, hmul] at this
        refine ⟨BitVec.ofNat 64 (q * k), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · rw [bv64_toNat_eq (by omega)]; exact hqk_lt
          · rw [bv64_toNat_eq (by omega), Nat.mul_mod_left]
        · rw [bv64_toNat_eq (by omega), Nat.mul_div_cancel _ hk_pos]
    rw [hbij, Finset.card_range]

end Submission.Klein
