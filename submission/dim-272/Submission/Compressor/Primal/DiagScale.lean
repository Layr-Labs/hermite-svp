import Submission.Compressor.Primal.BigIntDiv
import Submission.Compressor.Primal.CompRoundCore
import Submission.Compressor.Common.BigIntMul

/-!
# Relocatable RV64IM Diagonal Scaling `diagScaleCode` (`d_tilde[i] = round(2^(64*L_res) * H * R_fl[i] / M)`)

100% relocatable over abstract `(image : Image)` and `(base : Nat)` via `SliceAt`:
1. `biShr1Code` (14 instrs): multi-limb unsigned right-shift-by-1 (`getU dst L = getU src L / 2`),
   preserving all `IsNotTemp`.
2. `diagScaleCode` (268 instrs): computes exact rounded fixed-point scaled diagonals
   `d_tilde[i] = (2^(64*L_res) * H * R_fl[i] + M / 2) / M` as signed `L_u0`-limb integers
   directly consumable by `compRoundTriCode`!
3. `diagScale_err_bound`: proves exact half-ULP approximation bound
   `|(d_tilde[i] : ℝ) / 2^(64*L_res) - H * R_fl[i] / M| ≤ 1 / (2 * 2^(64*L_res))`.
-/

namespace Compressor.Primal

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common

-- =====================================================================
-- Section 1: Pure-Math Rounding Error Bound for `diagScale`
-- =====================================================================

/-- Exact integer formula for `d_tilde[i] = round(2^(64*L_res) * H * R_i / M)`. -/
def diagScaleRef (H M L_res R_i : Nat) : Nat :=
  (2 ^ (64 * L_res) * H * R_i + M / 2) / M

theorem diagScaleRef_le {H M L_res R_i : Nat} (hM : 0 < M) (hRM : R_i ≤ M) :
    diagScaleRef H M L_res R_i ≤ 2 ^ (64 * L_res) * H := by
  unfold diagScaleRef
  have h1 : 2 ^ (64 * L_res) * H * R_i ≤ 2 ^ (64 * L_res) * H * M := Nat.mul_le_mul_left _ hRM
  have h2 : (2 ^ (64 * L_res) * H * R_i + M / 2) / M ≤ (2 ^ (64 * L_res) * H * M + M / 2) / M :=
    Nat.div_le_div_right (by omega)
  have h3 : (2 ^ (64 * L_res) * H * M + M / 2) / M = 2 ^ (64 * L_res) * H := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt (by omega : M / 2 < M), Nat.zero_add]
  omega

/-- Exact half-ULP error bound for integer-rounded diagonal scaling. -/
theorem diagScale_err_bound {H M L_res R_i : Nat} (hM : 0 < M) :
    let scale : ℝ := (2 : ℝ) ^ (64 * L_res)
    |((diagScaleRef H M L_res R_i : Nat) : ℝ) / scale - (H : ℝ) * (R_i : ℝ) / (M : ℝ)| ≤
      1 / (2 * scale) := by
  dsimp only; set scale : ℝ := (2 : ℝ) ^ (64 * L_res)
  have hsc : (0 : ℝ) < scale := pow_pos two_pos _
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  set q := diagScaleRef H M L_res R_i
  have hlo_nat : q * M ≤ 2 ^ (64 * L_res) * H * R_i + M / 2 := Nat.div_mul_le_self _ M
  have hhi_nat : 2 ^ (64 * L_res) * H * R_i + M / 2 < (q + 1) * M := by
    rw [Nat.succ_mul q M]
    exact Nat.lt_div_mul_add (a := 2 ^ (64 * L_res) * H * R_i + M / 2) hM
  have hhalf_lo : 2 * (M / 2) ≤ M := by omega
  have hhalf_hi : M ≤ 2 * (M / 2) + 1 := by omega
  have h1 : (2 * q : ℝ) * (M : ℝ) ≤ 2 * scale * (H : ℝ) * (R_i : ℝ) + (M : ℝ) := by
    have : 2 * (q * M) ≤ 2 * (2 ^ (64 * L_res) * H * R_i) + M := by omega
    have hcast : ((2 * (q * M) : Nat) : ℝ) ≤ ((2 * (2 ^ (64 * L_res) * H * R_i) + M : Nat) : ℝ) := by exact_mod_cast this
    push_cast at hcast; linarith
  have h2 : 2 * scale * (H : ℝ) * (R_i : ℝ) ≤ (2 * q : ℝ) * (M : ℝ) + (M : ℝ) := by
    have : 2 * (2 ^ (64 * L_res) * H * R_i) ≤ 2 * (q * M) + M := by
      rw [Nat.succ_mul q M] at hhi_nat
      have : 2 * (2 ^ (64 * L_res) * H * R_i) + 2 * (M / 2) + 2 ≤ 2 * (q * M) + 2 * M := by omega
      omega
    have hcast : ((2 * (2 ^ (64 * L_res) * H * R_i) : Nat) : ℝ) ≤ ((2 * (q * M) + M : Nat) : ℝ) := by exact_mod_cast this
    push_cast at hcast; linarith
  rw [abs_le]; constructor
  · rw [le_sub_iff_add_le, show -(1 / (2 * scale)) + (H : ℝ) * (R_i : ℝ) / (M : ℝ) =
      (2 * scale * (H : ℝ) * (R_i : ℝ) - (M : ℝ)) / (2 * scale * (M : ℝ)) by field_simp [hsc.ne', hMr.ne']; ring]
    rw [div_le_div_iff₀ (by positivity) hsc]; nlinarith
  · rw [sub_le_iff_le_add, show 1 / (2 * scale) + (H : ℝ) * (R_i : ℝ) / (M : ℝ) =
      (2 * scale * (H : ℝ) * (R_i : ℝ) + (M : ℝ)) / (2 * scale * (M : ℝ)) by field_simp [hsc.ne', hMr.ne']; ring]
    rw [div_le_div_iff₀ hsc (by positivity)]; nlinarith

private theorem getU_split (s : State) (p a b : Nat) :
    getU s p (a + b) = getU s p a + getU s (p + 8 * a) b * 2 ^ (64 * a) := by
  induction b with
  | zero => rw [Nat.add_zero, getU_zero, Nat.zero_mul, Nat.add_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, getU_succ, ih, getU_succ, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add,
        show 64 * k + 64 * a = 64 * (a + k) by ring,
        show p + 8 * a + 8 * k = p + 8 * (a + k) by omega, Nat.add_assoc]

-- =====================================================================
-- Section 2: Relocatable `biShr1Code` (14 instrs)
-- =====================================================================

/-- Relocatable `L`-limb unsigned right-shift-by-1 (`x10 = dst`, `x11 = src`, `x12 = L`).
Computes `getU dst L = getU src L / 2`, preserving all `IsNotTemp`. -/
def biShr1Code : List Instruction :=
  [ .base (.ADDI .x5  .x12 (0 : BitVec 12))          -- 0:  k = L
  , .base (.ADDI .x6  .x0  (0 : BitVec 12))          -- 1:  carry = 0
  , .base (.BEQ  .x5  .x0  (relBranchOff 2 13))      -- 2:  if k == 0 goto 13 (ret)
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1)))   -- 3:  k--
  , .base (.SLLI .x7  .x5  (3#6))                    -- 4:  8 * k
  , .base (.ADD  .x28 .x11 .x7)                      -- 5:  src + 8 * k
  , .base (.LD   .x28 .x28 (0 : BitVec 12))          -- 6:  w = src[k]
  , .base (.SRLI .x29 .x28 (1#6))                    -- 7:  w >>> 1
  , .base (.OR   .x29 .x29 .x6)                      -- 8:  (w >>> 1) | carry
  , .base (.ADD  .x7  .x10 .x7)                      -- 9:  dst + 8 * k
  , .base (.SD   .x7  .x29 (0 : BitVec 12))          -- 10: dst[k] = ...
  , .base (.SLLI .x6  .x28 (63#6))                   -- 11: carry' = w << 63
  , .base (.JAL  .x0  (relJalOff 12 2))              -- 12: goto 2
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 13: ret
  ]

theorem biShr1Code_encodable : biShr1Code.all isEncodable = true := by decide
theorem biShr1Code_length : biShr1Code.length = 14 := rfl

private theorem bv64_shr1_or_carry (w : BitVec 64) {c : Nat} (hc : c ≤ 1) :
    ((w >>> (1#6).toNat) ||| BitVec.ofNat 64 (c * 2 ^ 63)).toNat = w.toNat / 2 + c * 2 ^ 63 ∧
    (w <<< (63#6).toNat) = BitVec.ofNat 64 ((w.toNat % 2) * 2 ^ 63) := by
  have hw := w.isLt
  have h1 : (w >>> (1#6).toNat).toNat = w.toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, show (1#6).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    rw [BitVec.toNat_or, Nat.testBit_or, h1, bv64_toNat_eq (by omega)]
    by_cases hi : i < 63
    · have hc0 : (c * 2 ^ 63).testBit i = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        obtain ⟨d, hd⟩ := Nat.pow_dvd_pow 2 (show i + 1 ≤ 63 by omega)
        rw [hd, show c * (2 ^ (i + 1) * d) = 2 * (c * d) * 2 ^ i by rw [Nat.pow_succ]; ring,
            Nat.mul_div_cancel _ (by positivity), Nat.mul_mod_right]; rfl
      rw [hc0, Bool.or_false, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      obtain ⟨d, hd⟩ := Nat.pow_dvd_pow 2 (show i + 1 ≤ 63 by omega)
      rw [hd, show w.toNat / 2 + c * (2 ^ (i + 1) * d) = w.toNat / 2 + (2 * (c * d)) * 2 ^ i by rw [Nat.pow_succ]; ring,
          Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_left]
    · have hdiv0 : (w.toNat / 2) / 2 ^ i = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le (show w.toNat / 2 < 2 ^ 63 by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          hdiv0, Nat.zero_mod, show decide (0 = 1) = false from rfl, Bool.false_or]
      have hpow : 2 ^ i = 2 ^ 63 * 2 ^ (i - 63) := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (show w.toNat / 2 < 2 ^ 63 by omega),
          Nat.zero_add, Nat.mul_div_cancel _ (by positivity)]
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, show (63#6).toNat = 63 from rfl, Nat.shiftLeft_eq,
        bv64_toNat_eq (by omega)]
    have hsplit : w.toNat = 2 * (w.toNat / 2) + w.toNat % 2 := by omega
    conv_lhs => rw [hsplit, Nat.add_mul, show 2 * (w.toNat / 2) * 2 ^ 63 = (w.toNat / 2) * 2 ^ 64 by ring,
      Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : w.toNat % 2 * 2 ^ 63 < 2 ^ 64)]

private theorem biShr1_step {regions : MemoryRegions} {image : Image}
    {base dst src L k : Nat} {s st : State}
    (hslice : SliceAt image base biShr1Code)
    (hdst : BufOk regions image dst L true) (hsrc : BufOk regions image src L false)
    (hdisj : dst = src ∨ dst + 8 * L ≤ src ∨ src + 8 * L ≤ dst)
    (hL : L < 2 ^ 58) (hk : k + 1 ≤ L)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst) (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hpc : st.pc = pcAt (base + 2)) (hx5 : st.getReg .x5 = BitVec.ofNat 64 (k + 1))
    (hx6 : st.getReg .x6 = BitVec.ofNat 64 ((getU s src L / 2 ^ (64 * (k + 1))) % 2 * 2 ^ 63))
    (hreg : ∀ r, IsNotTemp r → st.getReg r = s.getReg r)
    (hsrc_k : ∀ j, j ≤ k → rdW st (src + 8 * j) = rdW s (src + 8 * j))
    (hhi : getU st (dst + 8 * (k + 1)) (L - (k + 1)) = (getU s src L / 2 ^ (64 * (k + 1))) / 2) :
    ∃ st' : State, GuardedRunsLe regions image st st' 11 11 ∧ MemOnlyIn st st' dst (dst + 8 * L) ∧
      k ≤ L ∧ st'.pc = pcAt (base + 2) ∧ st'.getReg .x5 = BitVec.ofNat 64 k ∧
      st'.getReg .x6 = BitVec.ofNat 64 ((getU s src L / 2 ^ (64 * k)) % 2 * 2 ^ 63) ∧
      (∀ r, IsNotTemp r → st'.getReg r = s.getReg r) ∧
      (∀ j, j < k → rdW st' (src + 8 * j) = rdW s (src + 8 * j)) ∧
      getU st' (dst + 8 * k) (L - k) = (getU s src L / 2 ^ (64 * k)) / 2 := by
  have hne0 : st.getReg .x5 ≠ st.getReg .x0 := by
    rw [hx5, getReg_x0]; intro h; have := congrArg BitVec.toNat h
    rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
  obtain ⟨t1, rt1, hp1, hm1, hr1⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc) hpc hne0
  obtain ⟨t2, rt2, hp2, hm2, hx5_2, hr2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hp1) hp1 (by decide)
  have hx5_t2 : t2.getReg .x5 = BitVec.ofNat 64 k := by rw [hx5_2, hr1 .x5, hx5, bv64_sub_one (by omega) (by omega)]; rfl
  obtain ⟨t3, rt3, hp3, hm3, hx7_3, hr3⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hp2) hp2 (by decide)
  obtain ⟨t4, rt4, hp4, hm4, hx28_4, hr4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hp3) hp3 (by decide)
  have hsrc_addr : t4.getReg .x28 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (src + 8 * k) := by
    rw [sext12_zero, BitVec.add_zero, hx28_4, hr3 .x11 (by decide), hr2 .x11 (by decide), hr1 .x11,
        (hreg .x11 (by decide)).trans hx11, hx7_3, hx5_t2, slli3_eq_mul8' (by omega), bv64_add]
  obtain ⟨t5, rt5, hp5, hm5, hx28_5, hr5⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hp4) hp4 hsrc (by omega) hsrc_addr (by decide)
  obtain ⟨t6, rt6, hp6, hm6, hx29_6, hr6⟩ := step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hp5) hp5 (by decide)
  obtain ⟨t7, rt7, hp7, hm7, hx29_7, hr7⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hp6) hp6 (by decide)
  obtain ⟨t8, rt8, hp8, hm8, hx7_8, hr8⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hp7) hp7 (by decide)
  have hdst_addr : t8.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * k) := by
    rw [sext12_zero, BitVec.add_zero, hx7_8, hr7 .x10 (by decide), hr6 .x10 (by decide), hr5 .x10 (by decide),
        hr4 .x10 (by decide), hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10, (hreg .x10 (by decide)).trans hx10,
        hr7 .x7 (by decide), hr6 .x7 (by decide), hr5 .x7 (by decide), hr4 .x7 (by decide), hx7_3, hx5_t2, slli3_eq_mul8' (by omega), bv64_add]
  obtain ⟨t9, rt9, hp9, hrd9_eq, hrd9_ne, hr9⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hp8) hp8 hdst (by omega) hdst_addr
  obtain ⟨t10, rt10, hp10, hm10, hx6_10, hr10⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hp9) hp9 (by decide)
  obtain ⟨t11, rt11, hp11, hm11, hr11⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hp10) hp10 (pcAt_jl base (by omega) (by decide) (by decide))
  have hm_pre : t8.mem = st.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
  have hm_post : t11.mem = t9.mem := hm11.trans hm10
  have hw_eq : t5.getReg .x28 = rdW s (src + 8 * k) := by
    rw [hx28_5]; unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1]; exact hsrc_k k le_rfl
  set Q_hi := getU s src L / 2 ^ (64 * (k + 1))
  have hQ_step : getU s src L / 2 ^ (64 * k) = (rdW s (src + 8 * k)).toNat + Q_hi * 2 ^ 64 := by
    have hsplit : getU s src L = getU s src k + ((rdW s (src + 8 * k)).toNat + Q_hi * 2 ^ 64) * 2 ^ (64 * k) := by
      have h1 : 2 ^ (64 * (k + 1)) * Q_hi + getU s src L % 2 ^ (64 * (k + 1)) = getU s src L :=
        Nat.div_add_mod (getU s src L) (2 ^ (64 * (k + 1)))
      have h2 : getU s src L % 2 ^ (64 * (k + 1)) = getU s src (k + 1) := by
        have hsp := getU_split s src (k + 1) (L - (k + 1))
        rw [show k + 1 + (L - (k + 1)) = L by omega] at hsp
        rw [hsp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (getU_lt s src (k + 1))]
      rw [h2, getU_succ, show 64 * (k + 1) = 64 + 64 * k by omega, Nat.pow_add] at h1
      rw [← h1]; ring
    conv_lhs => rw [hsplit]
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (getU_lt s src k), Nat.zero_add]
  have hsh := bv64_shr1_or_carry (rdW s (src + 8 * k)) (c := Q_hi % 2) (by omega)
  have hwr_eq : (rdW t11 (dst + 8 * k)).toNat = (rdW s (src + 8 * k)).toNat / 2 + Q_hi % 2 * 2 ^ 63 := by
    rw [show rdW t11 (dst + 8 * k) = rdW t9 (dst + 8 * k) by unfold rdW MachineState.getMem; rw [hm_post],
        hrd9_eq, hr8 .x29 (by decide), hx29_7, hx29_6, hw_eq, hr6 .x6 (by decide), hr5 .x6 (by decide),
        hr4 .x6 (by decide), hr3 .x6 (by decide), hr2 .x6 (by decide), hr1 .x6, hx6]; exact hsh.1
  have hcar_eq : t11.getReg .x6 = BitVec.ofNat 64 ((getU s src L / 2 ^ (64 * k)) % 2 * 2 ^ 63) := by
    rw [hr11 .x6, hx6_10, hr9 .x28, hr8 .x28 (by decide), hr7 .x28 (by decide), hr6 .x28 (by decide), hw_eq, hsh.2, hQ_step]
    congr 2; rw [show Q_hi * 2 ^ 64 = (Q_hi * 2 ^ 63) * 2 by ring, Nat.add_mul_mod_self_right]
  have hhi_t11 : getU t11 (dst + 8 * (k + 1)) (L - (k + 1)) = Q_hi / 2 := by
    have heq : getU t11 (dst + 8 * (k + 1)) (L - (k + 1)) = getU st (dst + 8 * (k + 1)) (L - (k + 1)) := getU_congr fun j hj => by
      have hne : dst + 8 * (k + 1) + 8 * j ≠ dst + 8 * k := by omega
      calc rdW t11 (dst + 8 * (k + 1) + 8 * j) = rdW t9 _ := by unfold rdW MachineState.getMem; rw [hm_post]
        _ = rdW t8 _ := hrd9_ne _ (by have := hdst.lt_pow64; omega) hne
        _ = rdW st _ := by unfold rdW MachineState.getMem; rw [hm_pre]
    exact heq.trans hhi
  have hgu_new : getU t11 (dst + 8 * k) (L - k) = (getU s src L / 2 ^ (64 * k)) / 2 := by
    have hsp := getU_split t11 (dst + 8 * k) 1 (L - (k + 1))
    rw [show 1 + (L - (k + 1)) = L - k by omega, show dst + 8 * k + 8 * 1 = dst + 8 * (k + 1) by omega,
        getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mul_one,
        hwr_eq, hhi_t11] at hsp
    rw [hsp, hQ_step, show 64 * 1 = 64 by rfl, show Q_hi * 2 ^ 64 = (Q_hi * 2 ^ 63) * 2 by ring,
        Nat.add_mul_div_right _ _ (by decide)]
    have : Q_hi = 2 * (Q_hi / 2) + Q_hi % 2 := by omega
    have h64 : 2 ^ 64 = 2 * 2 ^ 63 := by decide
    nlinarith
  refine ⟨t11, GuardedRunsLe.of_exact ((((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11),
    fun a ha hdisj' => by
      have hne : a ≠ dst + 8 * k := by omega
      calc rdW t11 a = rdW t9 a := by unfold rdW MachineState.getMem; rw [hm_post]
        _ = rdW t8 a := hrd9_ne a ha hne
        _ = rdW st a := by unfold rdW MachineState.getMem; rw [hm_pre],
    by omega, hp11,
    (hr11 .x5).trans ((hr10 .x5 (by decide)).trans ((hr9 .x5).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans
      ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans hx5_t2)))))))),
    hcar_eq,
    fun r hr => (hr11 r).trans ((hr10 r hr.2.1).trans ((hr9 r).trans ((hr8 r hr.2.2.1).trans ((hr7 r hr.2.2.2.2.1).trans
      ((hr6 r hr.2.2.2.2.1).trans ((hr5 r hr.2.2.2.1).trans ((hr4 r hr.2.2.2.1).trans ((hr3 r hr.2.2.1).trans ((hr2 r hr.1).trans ((hr1 r).trans (hreg r hr))))))))))),
    fun j hj => by
      have hne : src + 8 * j ≠ dst + 8 * k := by rcases hdisj with rfl | h | h <;> omega
      calc rdW t11 (src + 8 * j) = rdW t9 _ := by unfold rdW MachineState.getMem; rw [hm_post]
        _ = rdW t8 _ := hrd9_ne _ (by have := hsrc.lt_pow64; omega) hne
        _ = rdW st _ := by unfold rdW MachineState.getMem; rw [hm_pre]
        _ = rdW s _ := hsrc_k j (by omega),
    hgu_new⟩

theorem biShr1_spec {regions : MemoryRegions} {image : Image}
    {base dst src L ret : Nat} {s : State}
    (hslice : SliceAt image base biShr1Code)
    (hdst : BufOk regions image dst L true) (hsrc : BufOk regions image src L false)
    (hdisj : dst = src ∨ dst + 8 * L ≤ src ∨ src + 8 * L ≤ dst)
    (hL : L < 2 ^ 58) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst) (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L) :
    ∃ s' : State, GuardedRunsLe regions image s s' (4 + 11 * L) (4 + 11 * L) ∧
      s'.pc = pcAt ret ∧ (∀ r, IsNotTemp r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst (dst + 8 * L) ∧ getU s' dst L = getU s src L / 2 := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hp1, hm1, hx5_1, hr1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hp2, hm2, hx6_2, hr2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hp1) hp1 (by decide)
  rw [sext12_zero] at hx6_2
  let Inv : Nat → State → Prop := fun k st =>
    k ≤ L ∧ st.pc = pcAt (base + 2) ∧ st.getReg .x5 = BitVec.ofNat 64 k ∧
    st.getReg .x6 = BitVec.ofNat 64 ((getU s src L / 2 ^ (64 * k)) % 2 * 2 ^ 63) ∧
    (∀ r, IsNotTemp r → st.getReg r = s.getReg r) ∧
    (∀ j, j < k → rdW st (src + 8 * j) = rdW s (src + 8 * j)) ∧
    getU st (dst + 8 * k) (L - k) = (getU s src L / 2 ^ (64 * k)) / 2
  have h0 : Inv L s2 := ⟨le_rfl, hp2, (hr2 .x5 (by decide)).trans (hx5_1.trans hx12),
    by rw [Nat.div_eq_of_lt (getU_lt s src L)]; exact hx6_2,
    fun r hr => (hr2 r hr.2.1).trans (hr1 r hr.1),
    fun j _ => by unfold rdW MachineState.getMem; rw [hm2, hm1],
    by rw [Nat.sub_self, getU_zero, Nat.div_eq_of_lt (getU_lt s src L)]⟩
  obtain ⟨s3, rloop, hmloop, _, hp3, hx5_3, _, hreg3, _, hhi3⟩ :=
    GuardedRunsLe.loop_down (R := fun a b => MemOnlyIn a b dst (dst + 8 * L))
      (fun u => MemOnlyIn.refl u _ _) (fun _ _ _ => MemOnlyIn.trans)
      (fun k st ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
        biShr1_step hslice hdst hsrc hdisj hL h1 hx10 hx11 h2 h3 h4 h5 (fun j hj => h6 j (by omega)) h7)
      L s2 h0
  have h0_5 : s3.getReg .x5 = s3.getReg .x0 := by rw [hx5_3, getReg_x0]
  obtain ⟨e1, re1, hpe1, hme1, hre1⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hp3) hp3 h0_5 (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ := step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpe1) hpe1 ((hre1 .x1).trans ((hreg3 .x1 (by decide)).trans hra)) hret
  rw [Nat.mul_zero, Nat.add_zero, Nat.sub_zero, Nat.pow_zero, Nat.div_one] at hhi3
  exact ⟨sf, (((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rloop).thenDo (GuardedRunsLe.of_exact (re1.thenDo rsf))).mono (by omega) (by omega),
    hpf, fun r hr => (hrf r).trans ((hre1 r).trans (hreg3 r hr)),
    ((MemOnlyIn.of_mem_eq (hm2.trans hm1) _ _).trans hmloop).trans (MemOnlyIn.of_mem_eq (hmf.trans hme1) _ _),
    (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf, hme1]).trans hhi3⟩

-- =====================================================================
-- Section 3: `DiagScaleCfg`, `DiagScaleMem`, and Relocatable `diagScaleCode`
-- =====================================================================

structure DiagScaleCfg where
  k     : Nat
  L_r   : Nat
  L_res : Nat
  L_u0  : Nat
deriving DecidableEq, Repr

def DiagScaleCfg.L_num (c : DiagScaleCfg) : Nat := c.L_res + 2 * c.L_r
def DiagScaleCfg.offProd (_c : DiagScaleCfg) : Nat := 14
def DiagScaleCfg.offHalfM (c : DiagScaleCfg) : Nat := 14 + 2 * c.L_r
def DiagScaleCfg.offNum (c : DiagScaleCfg) : Nat := c.offHalfM + c.L_num
def DiagScaleCfg.offQuot (c : DiagScaleCfg) : Nat := c.offNum + c.L_num
def DiagScaleCfg.offRem (c : DiagScaleCfg) : Nat := c.offQuot + c.L_num
def DiagScaleCfg.scratchWords (c : DiagScaleCfg) : Nat := c.offRem + (c.L_r + 1)

structure DiagScaleCfg.Valid (c : DiagScaleCfg) : Prop where
  hk_pos   : 1 ≤ c.k
  hk_bound : c.k ≤ 65536
  hLr_pos  : 1 ≤ c.L_r
  hLres_pos : 1 ≤ c.L_res
  hLu0_pos : 1 ≤ c.L_u0
  hLu0_le  : c.L_u0 ≤ c.L_num
  hL_bound : c.L_r + c.L_res + c.L_u0 < 2 ^ 20

structure DiagScaleMem where
  desc_ptr    : Nat
  rfl_ptr     : Nat
  h_ptr       : Nat
  m_ptr       : Nat
  d_ptr       : Nat
  scratch_ptr : Nat
deriving DecidableEq, Repr

def DiagScaleMem.rflEntry (c : DiagScaleCfg) (m : DiagScaleMem) (i : Nat) : Nat := m.rfl_ptr + 8 * (i * c.L_r)
def DiagScaleMem.dEntry (c : DiagScaleCfg) (m : DiagScaleMem) (i : Nat) : Nat := m.d_ptr + 8 * (i * c.L_u0)
def DiagScaleMem.prodPtr (c : DiagScaleCfg) (m : DiagScaleMem) : Nat := m.scratch_ptr + 8 * c.offProd
def DiagScaleMem.halfMPtr (c : DiagScaleCfg) (m : DiagScaleMem) : Nat := m.scratch_ptr + 8 * c.offHalfM
def DiagScaleMem.numPtr (c : DiagScaleCfg) (m : DiagScaleMem) : Nat := m.scratch_ptr + 8 * c.offNum
def DiagScaleMem.quotPtr (c : DiagScaleCfg) (m : DiagScaleMem) : Nat := m.scratch_ptr + 8 * c.offQuot
def DiagScaleMem.remPtr (c : DiagScaleCfg) (m : DiagScaleMem) : Nat := m.scratch_ptr + 8 * c.offRem

def DiagScaleMem.ModRange (c : DiagScaleCfg) (m : DiagScaleMem) (a : Nat) : Prop :=
  InRange a m.d_ptr (m.d_ptr + 8 * (c.k * c.L_u0)) ∨
  InRange a m.scratch_ptr (m.scratch_ptr + 8 * c.scratchWords)

def DiagScaleMem.DescMatches (c : DiagScaleCfg) (m : DiagScaleMem) (s : State) : Prop :=
  rdW s (m.desc_ptr + 0)  = BitVec.ofNat 64 c.k ∧
  rdW s (m.desc_ptr + 8)  = BitVec.ofNat 64 c.L_r ∧
  rdW s (m.desc_ptr + 16) = BitVec.ofNat 64 c.L_res ∧
  rdW s (m.desc_ptr + 24) = BitVec.ofNat 64 c.L_u0 ∧
  rdW s (m.desc_ptr + 32) = BitVec.ofNat 64 m.rfl_ptr ∧
  rdW s (m.desc_ptr + 40) = BitVec.ofNat 64 m.h_ptr ∧
  rdW s (m.desc_ptr + 48) = BitVec.ofNat 64 m.m_ptr ∧
  rdW s (m.desc_ptr + 56) = BitVec.ofNat 64 m.d_ptr ∧
  rdW s (m.desc_ptr + 64) = BitVec.ofNat 64 m.scratch_ptr

structure DiagScaleMem.Ok (regions : MemoryRegions) (image : Image) (c : DiagScaleCfg) (m : DiagScaleMem) : Prop where
  hdesc : BufOk regions image m.desc_ptr 9 false
  hrfl  : BufOk regions image m.rfl_ptr (c.k * c.L_r) false
  hh    : BufOk regions image m.h_ptr c.L_r false
  hm    : BufOk regions image m.m_ptr c.L_r false
  hd    : BufOk regions image m.d_ptr (c.k * c.L_u0) true
  hscr  : BufOk regions image m.scratch_ptr c.scratchWords true
  hdisj_ddesc : m.d_ptr + 8 * (c.k * c.L_u0) ≤ m.desc_ptr ∨ m.desc_ptr + 72 ≤ m.d_ptr
  hdisj_drfl  : m.d_ptr + 8 * (c.k * c.L_u0) ≤ m.rfl_ptr ∨ m.rfl_ptr + 8 * (c.k * c.L_r) ≤ m.d_ptr
  hdisj_dh    : m.d_ptr + 8 * (c.k * c.L_u0) ≤ m.h_ptr ∨ m.h_ptr + 8 * c.L_r ≤ m.d_ptr
  hdisj_dm    : m.d_ptr + 8 * (c.k * c.L_u0) ≤ m.m_ptr ∨ m.m_ptr + 8 * c.L_r ≤ m.d_ptr
  hdisj_dscr  : m.d_ptr + 8 * (c.k * c.L_u0) ≤ m.scratch_ptr ∨ m.scratch_ptr + 8 * c.scratchWords ≤ m.d_ptr
  hdisj_sdesc : m.scratch_ptr + 8 * c.scratchWords ≤ m.desc_ptr ∨ m.desc_ptr + 72 ≤ m.scratch_ptr
  hdisj_srfl  : m.scratch_ptr + 8 * c.scratchWords ≤ m.rfl_ptr ∨ m.rfl_ptr + 8 * (c.k * c.L_r) ≤ m.scratch_ptr
  hdisj_sh    : m.scratch_ptr + 8 * c.scratchWords ≤ m.h_ptr ∨ m.h_ptr + 8 * c.L_r ≤ m.scratch_ptr
  hdisj_sm    : m.scratch_ptr + 8 * c.scratchWords ≤ m.m_ptr ∨ m.m_ptr + 8 * c.L_r ≤ m.scratch_ptr

def dsOffZero : Nat := 87
def dsOffCopy : Nat := 95
def dsOffAdd  : Nat := 105
def dsOffShr1 : Nat := 124
def dsOffMulU : Nat := 138
def dsOffDiv  : Nat := 179

/-- Prologue (`0..37`, 38 instrs): save `ra, s0..s7`, load config, cache scratch ptrs, compute `halfM = M/2`. -/
def dsPrologueCode : List Instruction :=
  [ .base (.LD   .x5  .x10 (64 : BitVec 12))             -- 0:  scratch_ptr
  , .base (.SD   .x5  .x1  (0 : BitVec 12))              -- 1:  save ra
  , .base (.SD   .x5  .x8  (8 : BitVec 12))              -- 2:  save s0
  , .base (.SD   .x5  .x9  (16 : BitVec 12))             -- 3:  save s1
  , .base (.SD   .x5  .x18 (24 : BitVec 12))             -- 4:  save s2
  , .base (.SD   .x5  .x19 (32 : BitVec 12))             -- 5:  save s3
  , .base (.SD   .x5  .x20 (40 : BitVec 12))             -- 6:  save s4
  , .base (.SD   .x5  .x21 (48 : BitVec 12))             -- 7:  save s5
  , .base (.SD   .x5  .x22 (56 : BitVec 12))             -- 8:  save s6
  , .base (.SD   .x5  .x23 (64 : BitVec 12))             -- 9:  save s7
  , .base (.ADDI .x8  .x10 (0 : BitVec 12))              -- 10: s0 = desc_ptr
  , .base (.ADDI .x9  .x5  (0 : BitVec 12))              -- 11: s1 = scratch_ptr
  , .base (.LD   .x18 .x8  (0 : BitVec 12))              -- 12: s2 = k
  , .base (.LD   .x19 .x8  (8 : BitVec 12))              -- 13: s3 = L_r
  , .base (.LD   .x20 .x8  (16 : BitVec 12))             -- 14: s4 = L_res
  , .base (.LD   .x21 .x8  (24 : BitVec 12))             -- 15: s5 = L_u0
  , .base (.SLLI .x22 .x19 (1#6))                        -- 16: 2*L_r
  , .base (.ADD  .x22 .x20 .x22)                         -- 17: s6 = L_num = L_res + 2*L_r
  , .base (.ADDI .x5  .x9  (112 : BitVec 12))            -- 18: prodPtr = scratch + 8*14
  , .base (.SD   .x9  .x5  (72 : BitVec 12))             -- 19: scratch[9] = prodPtr
  , .base (.SLLI .x6  .x19 (4#6))                        -- 20: 16*L_r
  , .base (.ADD  .x5  .x5  .x6)                          -- 21: halfMPtr
  , .base (.SD   .x9  .x5  (80 : BitVec 12))             -- 22: scratch[10] = halfMPtr
  , .base (.SLLI .x6  .x22 (3#6))                        -- 23: 8*L_num
  , .base (.ADD  .x5  .x5  .x6)                          -- 24: numPtr
  , .base (.SD   .x9  .x5  (88 : BitVec 12))             -- 25: scratch[11] = numPtr
  , .base (.ADD  .x5  .x5  .x6)                          -- 26: quotPtr
  , .base (.SD   .x9  .x5  (96 : BitVec 12))             -- 27: scratch[12] = quotPtr
  , .base (.ADD  .x5  .x5  .x6)                          -- 28: remPtr
  , .base (.SD   .x9  .x5  (104 : BitVec 12))            -- 29: scratch[13] = remPtr
  , .base (.LD   .x10 .x9  (80 : BitVec 12))             -- 30: halfMPtr
  , .base (.ADDI .x11 .x22 (0 : BitVec 12))              -- 31: L_num
  , .base (.JAL  .x1  (relJalOff 32 dsOffZero))          -- 32: biZero(halfMPtr, L_num)
  , .base (.LD   .x10 .x9  (80 : BitVec 12))             -- 33: halfMPtr
  , .base (.LD   .x11 .x8  (48 : BitVec 12))             -- 34: M_ptr
  , .base (.ADDI .x12 .x19 (0 : BitVec 12))              -- 35: L_r
  , .base (.JAL  .x1  (relJalOff 36 dsOffShr1))          -- 36: biShr1(halfMPtr, M_ptr, L_r)
  , .base (.ADDI .x23 .x0  (0 : BitVec 12))              -- 37: i = 0
  ]

/-- Loop body (`38..76`, 39 instrs): scale `d_tilde[i] = (2^(64*L_res)*H*R_fl[i] + M/2) / M`. -/
def dsBodyCode : List Instruction :=
  [ .base (.BGEU .x23 .x18 (relBranchOff 38 77))         -- 38: if i >= k goto epilogue (77)
  , .base (.LD   .x10 .x9  (72 : BitVec 12))             -- 39: prodPtr
  , .base (.LD   .x11 .x8  (40 : BitVec 12))             -- 40: H_ptr
  , .base (.MUL  .x5  .x23 .x19)                         -- 41: i * L_r
  , .base (.SLLI .x5  .x5  (3#6))                        -- 42: 8 * i * L_r
  , .base (.LD   .x6  .x8  (32 : BitVec 12))             -- 43: rfl_ptr
  , .base (.ADD  .x12 .x6  .x5)                          -- 44: R_fl[i]
  , .base (.ADDI .x13 .x19 (0 : BitVec 12))              -- 45: L_r
  , .base (.JAL  .x1  (relJalOff 46 dsOffMulU))          -- 46: biMulU(prod, H, R_fl[i], L_r)
  , .base (.LD   .x10 .x9  (88 : BitVec 12))             -- 47: numPtr
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))              -- 48: L_res
  , .base (.JAL  .x1  (relJalOff 49 dsOffZero))          -- 49: biZero(numPtr, L_res)
  , .base (.LD   .x5  .x9  (88 : BitVec 12))             -- 50: numPtr
  , .base (.SLLI .x6  .x20 (3#6))                        -- 51: 8 * L_res
  , .base (.ADD  .x10 .x5  .x6)                          -- 52: numPtr + 8 * L_res
  , .base (.LD   .x11 .x9  (72 : BitVec 12))             -- 53: prodPtr
  , .base (.SLLI .x12 .x19 (1#6))                        -- 54: 2 * L_r
  , .base (.JAL  .x1  (relJalOff 55 dsOffCopy))          -- 55: biCopy(num+8*L_res, prod, 2*L_r)
  , .base (.LD   .x10 .x9  (88 : BitVec 12))             -- 56: numPtr
  , .base (.ADDI .x11 .x10 (0 : BitVec 12))              -- 57: numPtr
  , .base (.LD   .x12 .x9  (80 : BitVec 12))             -- 58: halfMPtr
  , .base (.ADDI .x13 .x22 (0 : BitVec 12))              -- 59: L_num
  , .base (.JAL  .x1  (relJalOff 60 dsOffAdd))           -- 60: biAdd(num, num, halfM, L_num)
  , .base (.LD   .x10 .x9  (96 : BitVec 12))             -- 61: quotPtr
  , .base (.LD   .x11 .x9  (104 : BitVec 12))            -- 62: remPtr
  , .base (.LD   .x12 .x9  (88 : BitVec 12))             -- 63: numPtr
  , .base (.LD   .x13 .x8  (48 : BitVec 12))             -- 64: M_ptr
  , .base (.ADDI .x14 .x22 (0 : BitVec 12))              -- 65: L_num
  , .base (.ADDI .x15 .x19 (0 : BitVec 12))              -- 66: L_r
  , .base (.JAL  .x1  (relJalOff 67 dsOffDiv))           -- 67: biDivRemU(quot, rem, num, M, L_num, L_r)
  , .base (.MUL  .x5  .x23 .x21)                         -- 68: i * L_u0
  , .base (.SLLI .x5  .x5  (3#6))                        -- 69: 8 * i * L_u0
  , .base (.LD   .x6  .x8  (56 : BitVec 12))             -- 70: d_ptr
  , .base (.ADD  .x10 .x6  .x5)                          -- 71: d[i]
  , .base (.LD   .x11 .x9  (96 : BitVec 12))             -- 72: quotPtr
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))              -- 73: L_u0
  , .base (.JAL  .x1  (relJalOff 74 dsOffCopy))          -- 74: biCopy(d[i], quot, L_u0)
  , .base (.ADDI .x23 .x23 (1 : BitVec 12))              -- 75: i++
  , .base (.JAL  .x0  (relJalOff 76 38))                 -- 76: goto 38
  ]

/-- Epilogue (`77..86`, 10 instrs): restore `ra, s0..s7` and `ret`. -/
def dsEpilogueCode : List Instruction :=
  [ .base (.LD   .x1  .x9  (0 : BitVec 12))              -- 77
  , .base (.LD   .x8  .x9  (8 : BitVec 12))              -- 78
  , .base (.LD   .x18 .x9  (24 : BitVec 12))             -- 79
  , .base (.LD   .x19 .x9  (32 : BitVec 12))             -- 80
  , .base (.LD   .x20 .x9  (40 : BitVec 12))             -- 81
  , .base (.LD   .x21 .x9  (48 : BitVec 12))             -- 82
  , .base (.LD   .x22 .x9  (56 : BitVec 12))             -- 83
  , .base (.LD   .x23 .x9  (64 : BitVec 12))             -- 84
  , .base (.LD   .x9  .x9  (16 : BitVec 12))             -- 85
  , .base (.JALR .x0  .x1  (0 : BitVec 12))              -- 86: ret
  ]

def diagScaleMainCode : List Instruction := dsPrologueCode ++ dsBodyCode ++ dsEpilogueCode

/-- Self-contained 268-instruction relocatable RV64IM diagonal scaling kernel. -/
def diagScaleCode : List Instruction :=
  diagScaleMainCode ++ biZeroCode ++ biCopyCode ++ biAddCode ++ biShr1Code ++ biMulUCode ++ biDivRemUCode

theorem dsPrologueCode_length : dsPrologueCode.length = 38 := rfl
theorem dsBodyCode_length : dsBodyCode.length = 39 := rfl
theorem dsEpilogueCode_length : dsEpilogueCode.length = 10 := rfl
theorem diagScaleMainCode_length : diagScaleMainCode.length = 87 := rfl
theorem biZeroCode_len' : biZeroCode.length = 8 := rfl
theorem biCopyCode_len' : biCopyCode.length = 10 := rfl
theorem biAddCode_len' : biAddCode.length = 19 := rfl
theorem biMulUCode_len' : biMulUCode.length = 41 := rfl
theorem biDivRemUCode_len' : biDivRemUCode.length = 89 := rfl

theorem diagScaleCode_length : diagScaleCode.length = 268 := by
  unfold diagScaleCode
  simp only [List.length_append, diagScaleMainCode_length, biZeroCode_len', biCopyCode_len',
    biAddCode_len', biShr1Code_length, biMulUCode_len', biDivRemUCode_len']

theorem diagScaleCode_encodable : diagScaleCode.all isEncodable = true := by
  unfold diagScaleCode diagScaleMainCode
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, biZeroCode_encodable⟩, biCopyCode_encodable⟩,
    biAddCode_encodable⟩, biShr1Code_encodable⟩, biMulUCode_encodable⟩, biDivRemUCode_encodable⟩

-- =====================================================================
-- Section 4: Context, Invariant, Cycle Budget & Modular Proofs
-- =====================================================================

def diagScaleStepCyc (c : DiagScaleCfg) : Nat :=
  (6 + 12 * c.L_r + c.L_r * (13 + 21 * c.L_r)) + (3 + 6 * c.L_res) + (3 + 8 * (2 * c.L_r)) +
  (5 + 15 * c.L_num) + (14 + 6 * c.L_num + 6 * c.L_r + 64 * c.L_num * (51 + 36 * c.L_r)) +
  (3 + 8 * c.L_u0) + 45

def diagScaleTotalCyc (c : DiagScaleCfg) : Nat :=
  60 + 6 * c.L_num + 11 * c.L_r + c.k * diagScaleStepCyc c

private structure DSCtx (regions : MemoryRegions) (image : Image) (base : Nat)
    (c : DiagScaleCfg) (m : DiagScaleMem) (s0 : State) : Prop where
  hslice : SliceAt image base diagScaleCode
  hc     : c.Valid
  hm     : m.Ok regions image c
  hdesc  : m.DescMatches c s0
  hbase  : 0x1000 + 4 * (base + 268) < 2 ^ 64

private theorem DSCtx.ret_ok {regions image base c m s0} (ctx : DSCtx regions image base c m s0)
    {k : Nat} (hk : k ≤ 268) : 0x1000 + 4 * (base + k) < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hk base)) 0x1000) ctx.hbase

private theorem DSCtx.sl_pro {regions image base c m s0} (ctx : DSCtx regions image base c m s0) :
    SliceAt image (base + 0) dsPrologueCode := by
  have := ctx.hslice.left.left.left.left.left.left.left.left; rwa [Nat.add_zero]
private theorem DSCtx.sl_body {regions image base c m s0} (ctx : DSCtx regions image base c m s0) :
    SliceAt image (base + 38) dsBodyCode := by
  have := ctx.hslice.left.left.left.left.left.left.left.right; rwa [dsPrologueCode_length] at this
private theorem DSCtx.sl_epi {regions image base c m s0} (ctx : DSCtx regions image base c m s0) :
    SliceAt image (base + 77) dsEpilogueCode := by
  have := ctx.hslice.left.left.left.left.left.left.right
  rwa [List.length_append, dsPrologueCode_length, dsBodyCode_length] at this
private theorem DSCtx.sl_zero {regions image base c m s0} (ctx : DSCtx regions image base c m s0) :
    SliceAt image (base + dsOffZero) biZeroCode := by
  have := ctx.hslice.left.left.left.left.left.right; rwa [diagScaleMainCode_length] at this
private theorem DSCtx.sl_copy {regions image base c m s0} (ctx : DSCtx regions image base c m s0) :
    SliceAt image (base + dsOffCopy) biCopyCode := by
  have := ctx.hslice.left.left.left.left.right; rwa [List.length_append, diagScaleMainCode_length, biZeroCode_len'] at this
private theorem DSCtx.sl_add {regions image base c m s0} (ctx : DSCtx regions image base c m s0) :
    SliceAt image (base + dsOffAdd) biAddCode := by
  have := ctx.hslice.left.left.left.right; rwa [List.length_append, List.length_append, diagScaleMainCode_length, biZeroCode_len', biCopyCode_len'] at this
private theorem DSCtx.sl_shr1 {regions image base c m s0} (ctx : DSCtx regions image base c m s0) :
    SliceAt image (base + dsOffShr1) biShr1Code := by
  have := ctx.hslice.left.left.right; rwa [List.length_append, List.length_append, List.length_append, diagScaleMainCode_length, biZeroCode_len', biCopyCode_len', biAddCode_len'] at this
private theorem DSCtx.sl_mulu {regions image base c m s0} (ctx : DSCtx regions image base c m s0) :
    SliceAt image (base + dsOffMulU) biMulUCode := by
  have := ctx.hslice.left.right; rwa [List.length_append, List.length_append, List.length_append, List.length_append, diagScaleMainCode_length, biZeroCode_len', biCopyCode_len', biAddCode_len', biShr1Code_length] at this
private theorem DSCtx.sl_div {regions image base c m s0} (ctx : DSCtx regions image base c m s0) :
    SliceAt image (base + dsOffDiv) biDivRemUCode := by
  have := ctx.hslice.right; rwa [List.length_append, List.length_append, List.length_append, List.length_append, List.length_append, diagScaleMainCode_length, biZeroCode_len', biCopyCode_len', biAddCode_len', biShr1Code_length, biMulUCode_len'] at this

private abbrev DSReg (r : Reg) : Prop :=
  r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22

private theorem DSReg.toCS {r : Reg} (h : DSReg r) : IsCalleeSaved r ∧ r ≠ .x1 ∧ r ≠ .x23 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private structure DSInv (c : DiagScaleCfg) (m : DiagScaleMem) (s0 st : State) : Prop where
  hs0 : st.getReg .x8  = BitVec.ofNat 64 m.desc_ptr
  hs1 : st.getReg .x9  = BitVec.ofNat 64 m.scratch_ptr
  hs2 : st.getReg .x18 = BitVec.ofNat 64 c.k
  hs3 : st.getReg .x19 = BitVec.ofNat 64 c.L_r
  hs4 : st.getReg .x20 = BitVec.ofNat 64 c.L_res
  hs5 : st.getReg .x21 = BitVec.ofNat 64 c.L_u0
  hs6 : st.getReg .x22 = BitVec.ofNat 64 c.L_num
  hsave_ra : rdW st (m.scratch_ptr + 0)  = s0.getReg .x1
  hsave_s0 : rdW st (m.scratch_ptr + 8)  = s0.getReg .x8
  hsave_s1 : rdW st (m.scratch_ptr + 16) = s0.getReg .x9
  hsave_s2 : rdW st (m.scratch_ptr + 24) = s0.getReg .x18
  hsave_s3 : rdW st (m.scratch_ptr + 32) = s0.getReg .x19
  hsave_s4 : rdW st (m.scratch_ptr + 40) = s0.getReg .x20
  hsave_s5 : rdW st (m.scratch_ptr + 48) = s0.getReg .x21
  hsave_s6 : rdW st (m.scratch_ptr + 56) = s0.getReg .x22
  hsave_s7 : rdW st (m.scratch_ptr + 64) = s0.getReg .x23
  hptr_prod  : rdW st (m.scratch_ptr + 72)  = BitVec.ofNat 64 (m.prodPtr c)
  hptr_halfM : rdW st (m.scratch_ptr + 80)  = BitVec.ofNat 64 (m.halfMPtr c)
  hptr_num   : rdW st (m.scratch_ptr + 88)  = BitVec.ofNat 64 (m.numPtr c)
  hptr_quot  : rdW st (m.scratch_ptr + 96)  = BitVec.ofNat 64 (m.quotPtr c)
  hptr_rem   : rdW st (m.scratch_ptr + 104) = BitVec.ofNat 64 (m.remPtr c)
  hhalfM     : getU st (m.halfMPtr c) c.L_num = getU s0 m.m_ptr c.L_r / 2
  hmod       : MemExcept s0 st (m.ModRange c)
  hcs_hi     : ∀ r, (r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27) → st.getReg r = s0.getReg r

private theorem DSInv.desc_rdW {regions image base c m s0 st} (inv : DSInv c m s0 st)
    (ctx : DSCtx regions image base c m s0) {idx : Nat} (hidx : idx < 9) :
    rdW st (m.desc_ptr + 8 * idx) = rdW s0 (m.desc_ptr + 8 * idx) :=
  inv.hmod.rdW_eq (by have := ctx.hm.hdesc.lt_pow64; omega) (by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases ctx.hm.hdisj_ddesc with h | h <;> omega
    · rcases ctx.hm.hdisj_sdesc with h | h <;> omega)

private theorem DSInv.rfl_getU {regions image base c m s0 st} (inv : DSInv c m s0 st)
    (ctx : DSCtx regions image base c m s0) {i : Nat} (hi : i < c.k) :
    getU st (m.rflEntry c i) c.L_r = getU s0 (m.rflEntry c i) c.L_r :=
  getU_congr fun w hw => inv.hmod.rdW_eq (by
    have h1 : (i + 1) * c.L_r ≤ c.k * c.L_r := Nat.mul_le_mul_right c.L_r hi
    rw [Nat.succ_mul] at h1; have := ctx.hm.hrfl.lt_pow64; unfold DiagScaleMem.rflEntry; omega) (by
    have h1 : (i + 1) * c.L_r ≤ c.k * c.L_r := Nat.mul_le_mul_right c.L_r hi
    rw [Nat.succ_mul] at h1
    rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
    · rcases ctx.hm.hdisj_drfl with h | h <;> unfold DiagScaleMem.rflEntry at * <;> omega
    · rcases ctx.hm.hdisj_srfl with h | h <;> unfold DiagScaleMem.rflEntry at * <;> omega)

private theorem DSInv.h_getU {regions image base c m s0 st} (inv : DSInv c m s0 st)
    (ctx : DSCtx regions image base c m s0) : getU st m.h_ptr c.L_r = getU s0 m.h_ptr c.L_r :=
  getU_congr fun w hw => inv.hmod.rdW_eq (by have := ctx.hm.hh.lt_pow64; omega) (by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases ctx.hm.hdisj_dh with h | h <;> omega
    · rcases ctx.hm.hdisj_sh with h | h <;> omega)

private theorem DSInv.m_getU {regions image base c m s0 st} (inv : DSInv c m s0 st)
    (ctx : DSCtx regions image base c m s0) : getU st m.m_ptr c.L_r = getU s0 m.m_ptr c.L_r :=
  getU_congr fun w hw => inv.hmod.rdW_eq (by have := ctx.hm.hm.lt_pow64; omega) (by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases ctx.hm.hdisj_dm with h | h <;> omega
    · rcases ctx.hm.hdisj_sm with h | h <;> omega)

private theorem DSInv.preserve_mem_eq {c m s0 st st'} (inv : DSInv c m s0 st)
    (hm : st'.mem = st.mem) (hreg : ∀ r, DSReg r → st'.getReg r = st.getReg r)
    (hhi : ∀ r, (r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27) → st'.getReg r = st.getReg r) :
    DSInv c m s0 st' :=
  have hrd : ∀ a, rdW st' a = rdW st a := fun _ => by unfold rdW MachineState.getMem; rw [hm]
  ⟨(hreg .x8 (by decide)).trans inv.hs0, (hreg .x9 (by decide)).trans inv.hs1,
   (hreg .x18 (by decide)).trans inv.hs2, (hreg .x19 (by decide)).trans inv.hs3,
   (hreg .x20 (by decide)).trans inv.hs4, (hreg .x21 (by decide)).trans inv.hs5,
   (hreg .x22 (by decide)).trans inv.hs6,
   (hrd _).trans inv.hsave_ra, (hrd _).trans inv.hsave_s0, (hrd _).trans inv.hsave_s1,
   (hrd _).trans inv.hsave_s2, (hrd _).trans inv.hsave_s3, (hrd _).trans inv.hsave_s4,
   (hrd _).trans inv.hsave_s5, (hrd _).trans inv.hsave_s6, (hrd _).trans inv.hsave_s7,
   (hrd _).trans inv.hptr_prod, (hrd _).trans inv.hptr_halfM, (hrd _).trans inv.hptr_num,
   (hrd _).trans inv.hptr_quot, (hrd _).trans inv.hptr_rem,
   (getU_congr fun _ _ => hrd _).trans inv.hhalfM, inv.hmod.trans (MemExcept.of_mem_eq hm _),
   fun r hr => (hhi r hr).trans (inv.hcs_hi r hr)⟩

private theorem DSInv.preserve {regions image base c m s0 st st' lo hi} (inv : DSInv c m s0 st)
    (ctx : DSCtx regions image base c m s0)
    (hmem : MemOnlyIn st st' lo hi) (hsub : ∀ a, lo ≤ a → a < hi → m.ModRange c a)
    (hnohdr : hi ≤ m.scratch_ptr ∨ m.scratch_ptr + 112 ≤ lo)
    (hnohalf : hi ≤ m.halfMPtr c ∨ m.halfMPtr c + 8 * c.L_num ≤ lo)
    (hreg : ∀ r, DSReg r → st'.getReg r = st.getReg r)
    (hhi : ∀ r, (r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27) → st'.getReg r = st.getReg r) :
    DSInv c m s0 st' := by
  have hlt : ∀ j < 14, m.scratch_ptr + 8 * j < 2 ^ 64 := fun j hj => by
    have := ctx.hm.hscr.lt_pow64; have : 14 ≤ c.scratchWords := by unfold DiagScaleCfg.scratchWords DiagScaleCfg.offRem DiagScaleCfg.offQuot DiagScaleCfg.offNum DiagScaleCfg.offHalfM; omega
    omega
  have hrd : ∀ j < 14, rdW st' (m.scratch_ptr + 8 * j) = rdW st (m.scratch_ptr + 8 * j) := fun j hj =>
    hmem.rdW_eq (hlt j hj) (by rcases hnohdr with h | h <;> omega)
  have hhm_lt : m.halfMPtr c + 8 * c.L_num < 2 ^ 64 := by
    have := ctx.hm.hscr.lt_pow64
    have : c.offHalfM + c.L_num < c.scratchWords := by
      unfold DiagScaleCfg.scratchWords DiagScaleCfg.offRem DiagScaleCfg.offQuot DiagScaleCfg.offNum DiagScaleCfg.offHalfM; omega
    unfold DiagScaleMem.halfMPtr; omega
  exact ⟨(hreg .x8 (by decide)).trans inv.hs0, (hreg .x9 (by decide)).trans inv.hs1,
    (hreg .x18 (by decide)).trans inv.hs2, (hreg .x19 (by decide)).trans inv.hs3,
    (hreg .x20 (by decide)).trans inv.hs4, (hreg .x21 (by decide)).trans inv.hs5,
    (hreg .x22 (by decide)).trans inv.hs6,
    (hrd 0 (by decide)).trans inv.hsave_ra, (hrd 1 (by decide)).trans inv.hsave_s0,
    (hrd 2 (by decide)).trans inv.hsave_s1, (hrd 3 (by decide)).trans inv.hsave_s2,
    (hrd 4 (by decide)).trans inv.hsave_s3, (hrd 5 (by decide)).trans inv.hsave_s4,
    (hrd 6 (by decide)).trans inv.hsave_s5, (hrd 7 (by decide)).trans inv.hsave_s6,
    (hrd 8 (by decide)).trans inv.hsave_s7, (hrd 9 (by decide)).trans inv.hptr_prod,
    (hrd 10 (by decide)).trans inv.hptr_halfM, (hrd 11 (by decide)).trans inv.hptr_num,
    (hrd 12 (by decide)).trans inv.hptr_quot, (hrd 13 (by decide)).trans inv.hptr_rem,
    (getU_congr fun w hw => hmem.rdW_eq (by omega) (by rcases hnohalf with h | h <;> omega)).trans inv.hhalfM,
    inv.hmod.trans (MemExcept.of_memOnlyIn hmem hsub),
    fun r hr => (hhi r hr).trans (inv.hcs_hi r hr)⟩

private theorem DiagScaleMem.Ok.prod_buf {regions image c m} (h : DiagScaleMem.Ok regions image c m) :
    BufOk regions image (m.prodPtr c) (2 * c.L_r) true :=
  h.hscr.sub (by unfold DiagScaleCfg.scratchWords DiagScaleCfg.offRem DiagScaleCfg.offQuot DiagScaleCfg.offNum DiagScaleCfg.offHalfM DiagScaleCfg.offProd; omega)
private theorem DiagScaleMem.Ok.halfM_buf {regions image c m} (h : DiagScaleMem.Ok regions image c m) :
    BufOk regions image (m.halfMPtr c) c.L_num true :=
  h.hscr.sub (by unfold DiagScaleCfg.scratchWords DiagScaleCfg.offRem DiagScaleCfg.offQuot DiagScaleCfg.offNum; omega)
private theorem DiagScaleMem.Ok.num_buf {regions image c m} (h : DiagScaleMem.Ok regions image c m) :
    BufOk regions image (m.numPtr c) c.L_num true :=
  h.hscr.sub (by unfold DiagScaleCfg.scratchWords DiagScaleCfg.offRem DiagScaleCfg.offQuot; omega)
private theorem DiagScaleMem.Ok.quot_buf {regions image c m} (h : DiagScaleMem.Ok regions image c m) :
    BufOk regions image (m.quotPtr c) c.L_num true :=
  h.hscr.sub (by unfold DiagScaleCfg.scratchWords DiagScaleCfg.offRem; omega)
private theorem DiagScaleMem.Ok.rem_buf {regions image c m} (h : DiagScaleMem.Ok regions image c m) :
    BufOk regions image (m.remPtr c) (c.L_r + 1) true :=
  h.hscr.sub (by unfold DiagScaleCfg.scratchWords; omega)
private theorem DiagScaleMem.Ok.rflEntry_buf {regions image c m i} (h : DiagScaleMem.Ok regions image c m) (hi : i < c.k) :
    BufOk regions image (m.rflEntry c i) c.L_r false :=
  h.hrfl.sub (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right c.L_r hi)
private theorem DiagScaleMem.Ok.dEntry_buf {regions image c m i} (h : DiagScaleMem.Ok regions image c m) (hi : i < c.k) :
    BufOk regions image (m.dEntry c i) c.L_u0 true :=
  h.hd.sub (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right c.L_u0 hi)

/-- Prologue part 1 (`0..29`): save registers, load dims, cache scratch pointers. -/
private theorem diagScale_prologue_setup {regions image base c m s0}
    (ctx : DSCtx regions image base c m s0) (hpc : s0.pc = pcAt base)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr) :
    ∃ c11 : State, GuardedRuns regions image s0 c11 30 30 ∧ c11.pc = pcAt (base + 30) ∧
      c11.getReg .x8 = BitVec.ofNat 64 m.desc_ptr ∧ c11.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr ∧
      c11.getReg .x18 = BitVec.ofNat 64 c.k ∧ c11.getReg .x19 = BitVec.ofNat 64 c.L_r ∧
      c11.getReg .x20 = BitVec.ofNat 64 c.L_res ∧ c11.getReg .x21 = BitVec.ofNat 64 c.L_u0 ∧
      c11.getReg .x22 = BitVec.ofNat 64 c.L_num ∧
      (rdW c11 (m.scratch_ptr + 0) = s0.getReg .x1 ∧ rdW c11 (m.scratch_ptr + 8) = s0.getReg .x8 ∧
       rdW c11 (m.scratch_ptr + 16) = s0.getReg .x9 ∧ rdW c11 (m.scratch_ptr + 24) = s0.getReg .x18 ∧
       rdW c11 (m.scratch_ptr + 32) = s0.getReg .x19 ∧ rdW c11 (m.scratch_ptr + 40) = s0.getReg .x20 ∧
       rdW c11 (m.scratch_ptr + 48) = s0.getReg .x21 ∧ rdW c11 (m.scratch_ptr + 56) = s0.getReg .x22 ∧
       rdW c11 (m.scratch_ptr + 64) = s0.getReg .x23) ∧
      (rdW c11 (m.scratch_ptr + 72) = BitVec.ofNat 64 (m.prodPtr c) ∧
       rdW c11 (m.scratch_ptr + 80) = BitVec.ofNat 64 (m.halfMPtr c) ∧
       rdW c11 (m.scratch_ptr + 88) = BitVec.ofNat 64 (m.numPtr c) ∧
       rdW c11 (m.scratch_ptr + 96) = BitVec.ofNat 64 (m.quotPtr c) ∧
       rdW c11 (m.scratch_ptr + 104) = BitVec.ofNat 64 (m.remPtr c)) ∧
      MemOnlyIn s0 c11 m.scratch_ptr (m.scratch_ptr + 112) ∧
      (∀ r, (r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27) → c11.getReg r = s0.getReg r) := by
  have hLb := ctx.hc.hL_bound; have hLr := ctx.hc.hLr_pos; have hLres := ctx.hc.hLres_pos
  have hsw : 14 < c.scratchWords := by unfold DiagScaleCfg.scratchWords DiagScaleCfg.offRem DiagScaleCfg.offQuot DiagScaleCfg.offNum DiagScaleCfg.offHalfM; omega
  have hscr64 : m.scratch_ptr + 112 < 2 ^ 64 := by have := ctx.hm.hscr.lt_pow64; omega
  have hpc0 : s0.pc = pcAt (base + 0) := hpc
  obtain ⟨a0, ra0, hpa0, hma0, hx5_0, hra0⟩ := step_ld_off (i := 8) (fetch_sub ctx.sl_pro (k := 0) (by decide) rfl (by omega) hpc0) hpc0 ctx.hm.hdesc (by decide) hx10 (by decide) (by decide)
  have hx5_scr : a0.getReg .x5 = BitVec.ofNat 64 m.scratch_ptr := hx5_0.trans ctx.hdesc.2.2.2.2.2.2.2.2
  obtain ⟨a1, ra1, hpa1, h1e, h1n, hra1⟩ := step_sd_off (i := 0) (fetch_sub ctx.sl_pro (k := 1) (by decide) rfl (by omega) hpa0) hpa0 ctx.hm.hscr (by omega) hx5_scr (by decide)
  obtain ⟨a2, ra2, hpa2, h2e, h2n, hra2⟩ := step_sd_off (i := 1) (fetch_sub ctx.sl_pro (k := 2) (by decide) rfl (by omega) hpa1) hpa1 ctx.hm.hscr (by omega) ((hra1 .x5).trans hx5_scr) (by decide)
  obtain ⟨a3, ra3, hpa3, h3e, h3n, hra3⟩ := step_sd_off (i := 2) (fetch_sub ctx.sl_pro (k := 3) (by decide) rfl (by omega) hpa2) hpa2 ctx.hm.hscr (by omega) ((hra2 .x5).trans ((hra1 .x5).trans hx5_scr)) (by decide)
  obtain ⟨a4, ra4, hpa4, h4e, h4n, hra4⟩ := step_sd_off (i := 3) (fetch_sub ctx.sl_pro (k := 4) (by decide) rfl (by omega) hpa3) hpa3 ctx.hm.hscr (by omega) ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_scr))) (by decide)
  obtain ⟨a5, ra5, hpa5, h5e, h5n, hra5⟩ := step_sd_off (i := 4) (fetch_sub ctx.sl_pro (k := 5) (by decide) rfl (by omega) hpa4) hpa4 ctx.hm.hscr (by omega) ((hra4 .x5).trans ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_scr)))) (by decide)
  obtain ⟨a6, ra6, hpa6, h6e, h6n, hra6⟩ := step_sd_off (i := 5) (fetch_sub ctx.sl_pro (k := 6) (by decide) rfl (by omega) hpa5) hpa5 ctx.hm.hscr (by omega) ((hra5 .x5).trans ((hra4 .x5).trans ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_scr))))) (by decide)
  obtain ⟨a7, ra7, hpa7, h7e, h7n, hra7⟩ := step_sd_off (i := 6) (fetch_sub ctx.sl_pro (k := 7) (by decide) rfl (by omega) hpa6) hpa6 ctx.hm.hscr (by omega) ((hra6 .x5).trans ((hra5 .x5).trans ((hra4 .x5).trans ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_scr)))))) (by decide)
  obtain ⟨a8, ra8, hpa8, h8e, h8n, hra8⟩ := step_sd_off (i := 7) (fetch_sub ctx.sl_pro (k := 8) (by decide) rfl (by omega) hpa7) hpa7 ctx.hm.hscr (by omega) ((hra7 .x5).trans ((hra6 .x5).trans ((hra5 .x5).trans ((hra4 .x5).trans ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_scr))))))) (by decide)
  obtain ⟨a9, ra9, hpa9, h9e, h9n, hra9⟩ := step_sd_off (i := 8) (fetch_sub ctx.sl_pro (k := 9) (by decide) rfl (by omega) hpa8) hpa8 ctx.hm.hscr (by omega) ((hra8 .x5).trans ((hra7 .x5).trans ((hra6 .x5).trans ((hra5 .x5).trans ((hra4 .x5).trans ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_scr)))))))) (by decide)
  have hm_a9 : MemOnlyIn s0 a9 m.scratch_ptr (m.scratch_ptr + 72) := fun a ha hdisj => by
    rw [h9n a ha (by omega), h8n a ha (by omega), h7n a ha (by omega), h6n a ha (by omega), h5n a ha (by omega),
        h4n a ha (by omega), h3n a ha (by omega), h2n a ha (by omega), h1n a ha (by omega)]
    unfold rdW MachineState.getMem; rw [hma0]
  have hra9_all : ∀ r, r ≠ .x5 → a9.getReg r = s0.getReg r := fun r hr =>
    (hra9 r).trans ((hra8 r).trans ((hra7 r).trans ((hra6 r).trans ((hra5 r).trans ((hra4 r).trans ((hra3 r).trans ((hra2 r).trans ((hra1 r).trans (hra0 r hr)))))))))
  have hsave_a9 : rdW a9 (m.scratch_ptr + 0) = s0.getReg .x1 ∧ rdW a9 (m.scratch_ptr + 8) = s0.getReg .x8 ∧
      rdW a9 (m.scratch_ptr + 16) = s0.getReg .x9 ∧ rdW a9 (m.scratch_ptr + 24) = s0.getReg .x18 ∧
      rdW a9 (m.scratch_ptr + 32) = s0.getReg .x19 ∧ rdW a9 (m.scratch_ptr + 40) = s0.getReg .x20 ∧
      rdW a9 (m.scratch_ptr + 48) = s0.getReg .x21 ∧ rdW a9 (m.scratch_ptr + 56) = s0.getReg .x22 ∧
      rdW a9 (m.scratch_ptr + 64) = s0.getReg .x23 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7n _ (by omega) (by omega), h6n _ (by omega) (by omega), h5n _ (by omega) (by omega), h4n _ (by omega) (by omega), h3n _ (by omega) (by omega), h2n _ (by omega) (by omega), h1e, hra0 .x1 (by decide)]
    · rw [h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7n _ (by omega) (by omega), h6n _ (by omega) (by omega), h5n _ (by omega) (by omega), h4n _ (by omega) (by omega), h3n _ (by omega) (by omega), h2e, hra1 .x8, hra0 .x8 (by decide)]
    · rw [h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7n _ (by omega) (by omega), h6n _ (by omega) (by omega), h5n _ (by omega) (by omega), h4n _ (by omega) (by omega), h3e, hra2 .x9, hra1 .x9, hra0 .x9 (by decide)]
    · rw [h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7n _ (by omega) (by omega), h6n _ (by omega) (by omega), h5n _ (by omega) (by omega), h4e, hra3 .x18, hra2 .x18, hra1 .x18, hra0 .x18 (by decide)]
    · rw [h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7n _ (by omega) (by omega), h6n _ (by omega) (by omega), h5e, hra4 .x19, hra3 .x19, hra2 .x19, hra1 .x19, hra0 .x19 (by decide)]
    · rw [h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7n _ (by omega) (by omega), h6e, hra5 .x20, hra4 .x20, hra3 .x20, hra2 .x20, hra1 .x20, hra0 .x20 (by decide)]
    · rw [h9n _ (by omega) (by omega), h8n _ (by omega) (by omega), h7e, hra6 .x21, hra5 .x21, hra4 .x21, hra3 .x21, hra2 .x21, hra1 .x21, hra0 .x21 (by decide)]
    · rw [h9n _ (by omega) (by omega), h8e, hra7 .x22, hra6 .x22, hra5 .x22, hra4 .x22, hra3 .x22, hra2 .x22, hra1 .x22, hra0 .x22 (by decide)]
    · rw [h9e, hra8 .x23, hra7 .x23, hra6 .x23, hra5 .x23, hra4 .x23, hra3 .x23, hra2 .x23, hra1 .x23, hra0 .x23 (by decide)]
  -- 10..17: load dims
  obtain ⟨b0, rb0, hpb0, hmb0, hx8_0, hrb0⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 10) (by decide) rfl (by omega) hpa9) hpa9 (by decide)
  obtain ⟨b1, rb1, hpb1, hmb1, hx9_1, hrb1⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 11) (by decide) rfl (by omega) hpb0) hpb0 (by decide)
  have hb1_8 : b1.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hrb1 .x8 (by decide)).trans (hx8_0.trans ((hra9_all .x10 (by decide)).trans hx10))
  have hb1_9 : b1.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr := hx9_1.trans ((hrb0 .x5 (by decide)).trans ((hra9 .x5).trans ((hra8 .x5).trans ((hra7 .x5).trans ((hra6 .x5).trans ((hra5 .x5).trans ((hra4 .x5).trans ((hra3 .x5).trans ((hra2 .x5).trans ((hra1 .x5).trans hx5_scr))))))))))
  obtain ⟨b2, rb2, hpb2, hmb2, hx18_2, hrb2⟩ := step_ld_off (i := 0) (fetch_sub ctx.sl_pro (k := 12) (by decide) rfl (by omega) hpb1) hpb1 ctx.hm.hdesc (by decide) hb1_8 (by decide) (by decide)
  obtain ⟨b3, rb3, hpb3, hmb3, hx19_3, hrb3⟩ := step_ld_off (i := 1) (fetch_sub ctx.sl_pro (k := 13) (by decide) rfl (by omega) hpb2) hpb2 ctx.hm.hdesc (by decide) ((hrb2 .x8 (by decide)).trans hb1_8) (by decide) (by decide)
  obtain ⟨b4, rb4, hpb4, hmb4, hx20_4, hrb4⟩ := step_ld_off (i := 2) (fetch_sub ctx.sl_pro (k := 14) (by decide) rfl (by omega) hpb3) hpb3 ctx.hm.hdesc (by decide) ((hrb3 .x8 (by decide)).trans ((hrb2 .x8 (by decide)).trans hb1_8)) (by decide) (by decide)
  obtain ⟨b5, rb5, hpb5, hmb5, hx21_5, hrb5⟩ := step_ld_off (i := 3) (fetch_sub ctx.sl_pro (k := 15) (by decide) rfl (by omega) hpb4) hpb4 ctx.hm.hdesc (by decide) ((hrb4 .x8 (by decide)).trans ((hrb3 .x8 (by decide)).trans ((hrb2 .x8 (by decide)).trans hb1_8))) (by decide) (by decide)
  obtain ⟨b6, rb6, hpb6, hmb6, hx22_6, hrb6⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 16) (by decide) rfl (by omega) hpb5) hpb5 (by decide)
  obtain ⟨b7, rb7, hpb7, hmb7, hx22_7, hrb7⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 17) (by decide) rfl (by omega) hpb6) hpb6 (by decide)
  have hmb7_a9 : b7.mem = a9.mem := hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans hmb0))))))
  have hdesc_a9 : ∀ idx < 9, rdW a9 (m.desc_ptr + 8 * idx) = rdW s0 (m.desc_ptr + 8 * idx) := fun idx hidx =>
    hm_a9.rdW_eq (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hdisj_sdesc with h | h <;> omega)
  have hb7_8 : b7.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hrb7 .x8 (by decide)).trans ((hrb6 .x8 (by decide)).trans ((hrb5 .x8 (by decide)).trans ((hrb4 .x8 (by decide)).trans ((hrb3 .x8 (by decide)).trans ((hrb2 .x8 (by decide)).trans hb1_8)))))
  have hb7_9 : b7.getReg .x9 = BitVec.ofNat 64 m.scratch_ptr := (hrb7 .x9 (by decide)).trans ((hrb6 .x9 (by decide)).trans ((hrb5 .x9 (by decide)).trans ((hrb4 .x9 (by decide)).trans ((hrb3 .x9 (by decide)).trans ((hrb2 .x9 (by decide)).trans hb1_9)))))
  have hb7_18 : b7.getReg .x18 = BitVec.ofNat 64 c.k := by rw [hrb7 .x18 (by decide), hrb6 .x18 (by decide), hrb5 .x18 (by decide), hrb4 .x18 (by decide), hrb3 .x18 (by decide), hx18_2]; unfold rdW MachineState.getMem; rw [hmb1, hmb0]; exact (hdesc_a9 0 (by decide)).trans ctx.hdesc.1
  have hb7_19 : b7.getReg .x19 = BitVec.ofNat 64 c.L_r := by rw [hrb7 .x19 (by decide), hrb6 .x19 (by decide), hrb5 .x19 (by decide), hrb4 .x19 (by decide), hx19_3]; unfold rdW MachineState.getMem; rw [hmb2, hmb1, hmb0]; exact (hdesc_a9 1 (by decide)).trans ctx.hdesc.2.1
  have hb7_20 : b7.getReg .x20 = BitVec.ofNat 64 c.L_res := by rw [hrb7 .x20 (by decide), hrb6 .x20 (by decide), hrb5 .x20 (by decide), hx20_4]; unfold rdW MachineState.getMem; rw [hmb3, hmb2, hmb1, hmb0]; exact (hdesc_a9 2 (by decide)).trans ctx.hdesc.2.2.1
  have hb7_21 : b7.getReg .x21 = BitVec.ofNat 64 c.L_u0 := by rw [hrb7 .x21 (by decide), hrb6 .x21 (by decide), hx21_5]; unfold rdW MachineState.getMem; rw [hmb4, hmb3, hmb2, hmb1, hmb0]; exact (hdesc_a9 3 (by decide)).trans ctx.hdesc.2.2.2.1
  have hb7_22 : b7.getReg .x22 = BitVec.ofNat 64 c.L_num := by
    rw [hx22_7, hrb6 .x20 (by decide), hrb5 .x20 (by decide), hx20_4, show rdW b3 (m.desc_ptr + 8 * 2) = BitVec.ofNat 64 c.L_res by unfold rdW MachineState.getMem; rw [hmb3, hmb2, hmb1, hmb0]; exact (hdesc_a9 2 (by decide)).trans ctx.hdesc.2.2.1,
        hx22_6, hrb5 .x19 (by decide), hrb4 .x19 (by decide), hx19_3, show rdW b2 (m.desc_ptr + 8 * 1) = BitVec.ofNat 64 c.L_r by unfold rdW MachineState.getMem; rw [hmb2, hmb1, hmb0]; exact (hdesc_a9 1 (by decide)).trans ctx.hdesc.2.1,
        slli1_eq_mul2' (by omega), bv64_add]; rfl
  have hb7_hi : ∀ r, (r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27) → b7.getReg r = s0.getReg r := fun r hr => by
    have hne : r ≠ .x5 ∧ r ≠ .x8 ∧ r ≠ .x9 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x21 ∧ r ≠ .x22 := by rcases hr with rfl | rfl | rfl | rfl <;> decide
    exact (hrb7 r hne.2.2.2.2.2.2.2).trans ((hrb6 r hne.2.2.2.2.2.2.2).trans ((hrb5 r hne.2.2.2.2.2.2.1).trans ((hrb4 r hne.2.2.2.2.2.1).trans
      ((hrb3 r hne.2.2.2.2.1).trans ((hrb2 r hne.2.2.2.1).trans ((hrb1 r hne.2.2.1).trans ((hrb0 r hne.2.1).trans (hra9_all r hne.1))))))))
  -- 18..29: cache scratch pointers
  obtain ⟨c0, rc0, hpc0, hmc0, hx5_c0, hrc0⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 18) (by decide) rfl (by omega) hpb7) hpb7 (by decide) hb7_9 (by decide)
  obtain ⟨c1, rc1, hpc1, h1ce, h1cn, hrc1⟩ := step_sd_off (i := 9) (fetch_sub ctx.sl_pro (k := 19) (by decide) rfl (by omega) hpc0) hpc0 ctx.hm.hscr (by omega) ((hrc0 .x9 (by decide)).trans hb7_9) (by decide)
  obtain ⟨c2, rc2, hpc2, hmc2, hx6_c2, hrc2⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 20) (by decide) rfl (by omega) hpc1) hpc1 (by decide)
  obtain ⟨c3, rc3, hpc3, hmc3, hx5_c3, hrc3⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 21) (by decide) rfl (by omega) hpc2) hpc2 (by decide)
  obtain ⟨c4, rc4, hpc4, h4ce, h4cn, hrc4⟩ := step_sd_off (i := 10) (fetch_sub ctx.sl_pro (k := 22) (by decide) rfl (by omega) hpc3) hpc3 ctx.hm.hscr (by omega) ((hrc3 .x9 (by decide)).trans ((hrc2 .x9 (by decide)).trans ((hrc1 .x9).trans ((hrc0 .x9 (by decide)).trans hb7_9)))) (by decide)
  obtain ⟨c5, rc5, hpc5, hmc5, hx6_c5, hrc5⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 23) (by decide) rfl (by omega) hpc4) hpc4 (by decide)
  obtain ⟨c6, rc6, hpc6, hmc6, hx5_c6, hrc6⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 24) (by decide) rfl (by omega) hpc5) hpc5 (by decide)
  obtain ⟨c7, rc7, hpc7, h7ce, h7cn, hrc7⟩ := step_sd_off (i := 11) (fetch_sub ctx.sl_pro (k := 25) (by decide) rfl (by omega) hpc6) hpc6 ctx.hm.hscr (by omega) ((hrc6 .x9 (by decide)).trans ((hrc5 .x9 (by decide)).trans ((hrc4 .x9).trans ((hrc3 .x9 (by decide)).trans ((hrc2 .x9 (by decide)).trans ((hrc1 .x9).trans ((hrc0 .x9 (by decide)).trans hb7_9))))))) (by decide)
  obtain ⟨c8, rc8, hpc8, hmc8, hx5_c8, hrc8⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 26) (by decide) rfl (by omega) hpc7) hpc7 (by decide)
  obtain ⟨c9, rc9, hpc9, h9ce, h9cn, hrc9⟩ := step_sd_off (i := 12) (fetch_sub ctx.sl_pro (k := 27) (by decide) rfl (by omega) hpc8) hpc8 ctx.hm.hscr (by omega) ((hrc8 .x9 (by decide)).trans ((hrc7 .x9).trans ((hrc6 .x9 (by decide)).trans ((hrc5 .x9 (by decide)).trans ((hrc4 .x9).trans ((hrc3 .x9 (by decide)).trans ((hrc2 .x9 (by decide)).trans ((hrc1 .x9).trans ((hrc0 .x9 (by decide)).trans hb7_9))))))))) (by decide)
  obtain ⟨c10, rc10, hpc10, hmc10, hx5_c10, hrc10⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 28) (by decide) rfl (by omega) hpc9) hpc9 (by decide)
  obtain ⟨c11, rc11, hpc11, h11ce, h11cn, hrc11⟩ := step_sd_off (i := 13) (fetch_sub ctx.sl_pro (k := 29) (by decide) rfl (by omega) hpc10) hpc10 ctx.hm.hscr (by omega) ((hrc10 .x9 (by decide)).trans ((hrc9 .x9).trans ((hrc8 .x9 (by decide)).trans ((hrc7 .x9).trans ((hrc6 .x9 (by decide)).trans ((hrc5 .x9 (by decide)).trans ((hrc4 .x9).trans ((hrc3 .x9 (by decide)).trans ((hrc2 .x9 (by decide)).trans ((hrc1 .x9).trans ((hrc0 .x9 (by decide)).trans hb7_9))))))))))) (by decide)
  have hc11_nt : ∀ r, r ≠ .x5 → r ≠ .x6 → c11.getReg r = b7.getReg r := fun r h5 h6 =>
    (hrc11 r).trans ((hrc10 r h5).trans ((hrc9 r).trans ((hrc8 r h5).trans ((hrc7 r).trans ((hrc6 r h5).trans ((hrc5 r h6).trans ((hrc4 r).trans ((hrc3 r h5).trans ((hrc2 r h6).trans ((hrc1 r).trans (hrc0 r h5)))))))))))
  have h16Lr : BitVec.ofNat 64 c.L_r <<< (4#6).toNat = BitVec.ofNat 64 (16 * c.L_r) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, show (4#6).toNat = 4 from rfl, Nat.shiftLeft_eq, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), Nat.mod_eq_of_lt (by omega)]; ring
  have hptr_vals : c0.getReg .x5 = BitVec.ofNat 64 (m.prodPtr c) ∧ c3.getReg .x5 = BitVec.ofNat 64 (m.halfMPtr c) ∧
      c6.getReg .x5 = BitVec.ofNat 64 (m.numPtr c) ∧ c8.getReg .x5 = BitVec.ofNat 64 (m.quotPtr c) ∧
      c10.getReg .x5 = BitVec.ofNat 64 (m.remPtr c) := by
    have hp0 : c0.getReg .x5 = BitVec.ofNat 64 (m.prodPtr c) := by rw [hx5_c0]; rfl
    have hp3 : c3.getReg .x5 = BitVec.ofNat 64 (m.halfMPtr c) := by
      rw [hx5_c3, hrc2 .x5 (by decide), hrc1 .x5, hp0, hx6_c2, hrc1 .x19, hrc0 .x19 (by decide), hb7_19, h16Lr, bv64_add]
      congr 1; unfold DiagScaleMem.prodPtr DiagScaleMem.halfMPtr DiagScaleCfg.offProd DiagScaleCfg.offHalfM; omega
    have h6_c5 : c5.getReg .x6 = BitVec.ofNat 64 (8 * c.L_num) := by
      rw [hx6_c5, hrc4 .x22, hrc3 .x22 (by decide), hrc2 .x22 (by decide), hrc1 .x22, hrc0 .x22 (by decide), hb7_22, slli3_eq_mul8' (by unfold DiagScaleCfg.L_num; omega)]
    have hp6 : c6.getReg .x5 = BitVec.ofNat 64 (m.numPtr c) := by
      rw [hx5_c6, hrc5 .x5 (by decide), hrc4 .x5, hp3, h6_c5, bv64_add]; congr 1; unfold DiagScaleMem.halfMPtr DiagScaleMem.numPtr DiagScaleCfg.offNum; omega
    have hp8 : c8.getReg .x5 = BitVec.ofNat 64 (m.quotPtr c) := by
      rw [hx5_c8, hrc7 .x5, hp6, hrc7 .x6, hrc6 .x6 (by decide), h6_c5, bv64_add]; congr 1; unfold DiagScaleMem.numPtr DiagScaleMem.quotPtr DiagScaleCfg.offQuot; omega
    have hp10 : c10.getReg .x5 = BitVec.ofNat 64 (m.remPtr c) := by
      rw [hx5_c10, hrc9 .x5, hp8, hrc9 .x6, hrc8 .x6 (by decide), hrc7 .x6, hrc6 .x6 (by decide), h6_c5, bv64_add]; congr 1; unfold DiagScaleMem.quotPtr DiagScaleMem.remPtr DiagScaleCfg.offRem; omega
    exact ⟨hp0, hp3, hp6, hp8, hp10⟩
  have hm_c11 : MemOnlyIn b7 c11 (m.scratch_ptr + 72) (m.scratch_ptr + 112) := fun a ha hdisj => by
    rw [h11cn a ha (by omega), show rdW c10 a = rdW c9 a by unfold rdW MachineState.getMem; rw [hmc10], h9cn a ha (by omega),
        show rdW c8 a = rdW c7 a by unfold rdW MachineState.getMem; rw [hmc8], h7cn a ha (by omega),
        show rdW c6 a = rdW c4 a by unfold rdW MachineState.getMem; rw [hmc6, hmc5], h4cn a ha (by omega),
        show rdW c3 a = rdW c1 a by unfold rdW MachineState.getMem; rw [hmc3, hmc2], h1cn a ha (by omega)]
    unfold rdW MachineState.getMem; rw [hmc0]
  have hm_s0_c11 : MemOnlyIn s0 c11 m.scratch_ptr (m.scratch_ptr + 112) :=
    ((hm_a9.trans (MemOnlyIn.of_mem_eq hmb7_a9 _ _)).mono le_rfl (by omega)).trans (hm_c11.mono (by omega) le_rfl)
  have hsave_c11 : ∀ j < 9, rdW c11 (m.scratch_ptr + 8 * j) = rdW a9 (m.scratch_ptr + 8 * j) := fun j hj =>
    (hm_c11.rdW_eq (by omega) (by omega)).trans (by unfold rdW MachineState.getMem; rw [hmb7_a9])
  have hptr_c11 : rdW c11 (m.scratch_ptr + 72) = BitVec.ofNat 64 (m.prodPtr c) ∧ rdW c11 (m.scratch_ptr + 80) = BitVec.ofNat 64 (m.halfMPtr c) ∧
      rdW c11 (m.scratch_ptr + 88) = BitVec.ofNat 64 (m.numPtr c) ∧ rdW c11 (m.scratch_ptr + 96) = BitVec.ofNat 64 (m.quotPtr c) ∧
      rdW c11 (m.scratch_ptr + 104) = BitVec.ofNat 64 (m.remPtr c) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [h11cn _ (by omega) (by omega), show rdW c10 _ = rdW c9 _ by unfold rdW MachineState.getMem; rw [hmc10], h9cn _ (by omega) (by omega), show rdW c8 _ = rdW c7 _ by unfold rdW MachineState.getMem; rw [hmc8], h7cn _ (by omega) (by omega), show rdW c6 _ = rdW c4 _ by unfold rdW MachineState.getMem; rw [hmc6, hmc5], h4cn _ (by omega) (by omega), show rdW c3 _ = rdW c1 _ by unfold rdW MachineState.getMem; rw [hmc3, hmc2], h1ce, hptr_vals.1]
    · rw [h11cn _ (by omega) (by omega), show rdW c10 _ = rdW c9 _ by unfold rdW MachineState.getMem; rw [hmc10], h9cn _ (by omega) (by omega), show rdW c8 _ = rdW c7 _ by unfold rdW MachineState.getMem; rw [hmc8], h7cn _ (by omega) (by omega), show rdW c6 _ = rdW c4 _ by unfold rdW MachineState.getMem; rw [hmc6, hmc5], h4ce, hptr_vals.2.1]
    · rw [h11cn _ (by omega) (by omega), show rdW c10 _ = rdW c9 _ by unfold rdW MachineState.getMem; rw [hmc10], h9cn _ (by omega) (by omega), show rdW c8 _ = rdW c7 _ by unfold rdW MachineState.getMem; rw [hmc8], h7ce, hptr_vals.2.2.1]
    · rw [h11cn _ (by omega) (by omega), show rdW c10 _ = rdW c9 _ by unfold rdW MachineState.getMem; rw [hmc10], h9ce, hptr_vals.2.2.2.1]
    · rw [h11ce, hptr_vals.2.2.2.2]
  have hr_a := (((((((((ra0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9)
  have hr_b := (((((((rb0.thenDo rb1).thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7)
  have hr_c := (((((((((((rc0.thenDo rc1).thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7).thenDo rc8).thenDo rc9).thenDo rc10).thenDo rc11)
  exact ⟨c11, (hr_a.thenDo hr_b).thenDo hr_c, hpc11,
    (hc11_nt .x8 (by decide) (by decide)).trans hb7_8, (hc11_nt .x9 (by decide) (by decide)).trans hb7_9,
    (hc11_nt .x18 (by decide) (by decide)).trans hb7_18, (hc11_nt .x19 (by decide) (by decide)).trans hb7_19,
    (hc11_nt .x20 (by decide) (by decide)).trans hb7_20, (hc11_nt .x21 (by decide) (by decide)).trans hb7_21,
    (hc11_nt .x22 (by decide) (by decide)).trans hb7_22,
    ⟨(hsave_c11 0 (by decide)).trans hsave_a9.1, (hsave_c11 1 (by decide)).trans hsave_a9.2.1,
     (hsave_c11 2 (by decide)).trans hsave_a9.2.2.1, (hsave_c11 3 (by decide)).trans hsave_a9.2.2.2.1,
     (hsave_c11 4 (by decide)).trans hsave_a9.2.2.2.2.1, (hsave_c11 5 (by decide)).trans hsave_a9.2.2.2.2.2.1,
     (hsave_c11 6 (by decide)).trans hsave_a9.2.2.2.2.2.2.1, (hsave_c11 7 (by decide)).trans hsave_a9.2.2.2.2.2.2.2.1,
     (hsave_c11 8 (by decide)).trans hsave_a9.2.2.2.2.2.2.2.2⟩,
    hptr_c11, hm_s0_c11, fun r hr => (hc11_nt r (by rcases hr with rfl | rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl | rfl <;> decide)).trans (hb7_hi r hr)⟩

/-- Prologue (`0..37`): save registers, setup dimensions & scratch pointers, compute `halfM = M / 2`. -/
private theorem diagScale_prologue {regions image base c m s0}
    (ctx : DSCtx regions image base c m s0) (hpc : s0.pc = pcAt base)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr) :
    ∃ st : State, GuardedRunsLe regions image s0 st (45 + 6 * c.L_num + 11 * c.L_r) (45 + 6 * c.L_num + 11 * c.L_r) ∧
      st.pc = pcAt (base + 38) ∧ DSInv c m s0 st ∧ st.getReg .x23 = BitVec.ofNat 64 0 := by
  have hLb := ctx.hc.hL_bound; have hLr := ctx.hc.hLr_pos; have hLres := ctx.hc.hLres_pos
  have hsw : 14 < c.scratchWords := by unfold DiagScaleCfg.scratchWords DiagScaleCfg.offRem DiagScaleCfg.offQuot DiagScaleCfg.offNum DiagScaleCfg.offHalfM; omega
  have hscr64 : m.scratch_ptr + 112 < 2 ^ 64 := by have := ctx.hm.hscr.lt_pow64; omega
  obtain ⟨c11, rc11, hpc11, hc8, hc9, hc18, hc19, hc20, hc21, hc22, hsave_c11, hptr_c11, hm_s0_c11, hc_hi⟩ :=
    diagScale_prologue_setup ctx hpc hx10
  obtain ⟨d0, rd0, hpd0, hmd0, hx10_d0, hrd0⟩ := step_ld_off (i := 10) (fetch_sub ctx.sl_pro (k := 30) (by decide) rfl (by omega) hpc11) hpc11 ctx.hm.hscr.toRead (by omega) hc9 (by decide) (by decide)
  obtain ⟨d1, rd1, hpd1, hmd1, hx11_d1, hrd1⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 31) (by decide) rfl (by omega) hpd0) hpd0 (by decide)
  obtain ⟨d2, rd2, hpd2, hmd2, hx1_d2, hrd2⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 32) (by decide) rfl (by omega) hpd1) hpd1 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  obtain ⟨u1, ru1, hpu1, hru1, hmu1, hgu1⟩ :=
    biZero_spec ctx.sl_zero ctx.hm.halfM_buf (by unfold DiagScaleCfg.L_num; omega) (ctx.ret_ok (k := 33) (by decide)) hpd2 hx1_d2
      ((hrd2 .x10 (by decide)).trans ((hrd1 .x10 (by decide)).trans (hx10_d0.trans hptr_c11.2.1)))
      ((hrd2 .x11 (by decide)).trans (hx11_d1.trans ((hrd0 .x22 (by decide)).trans hc22)))
  have hu1_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u1.getReg r = c11.getReg r := fun r hcs h1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru1 r hnt.1).trans ((hrd2 r h1).trans ((hrd1 r hnt.2.2).trans (hrd0 r hnt.2.1)))
  have hmem_u1 : MemOnlyIn c11 u1 (m.halfMPtr c) (m.halfMPtr c + 8 * c.L_num) := (MemOnlyIn.of_mem_eq (hmd2.trans (hmd1.trans hmd0)) _ _).trans hmu1
  obtain ⟨e0, re0, hpe0, hme0, hx10_e0, hre0⟩ := step_ld_off (i := 10) (fetch_sub ctx.sl_pro (k := 33) (by decide) rfl (by omega) hpu1) hpu1 ctx.hm.hscr.toRead (by omega) ((hu1_cs .x9 (by decide) (by decide)).trans hc9) (by decide) (by decide)
  obtain ⟨e1, re1, hpe1, hme1, hx11_e1, hre1⟩ := step_ld_off (i := 6) (fetch_sub ctx.sl_pro (k := 34) (by decide) rfl (by omega) hpe0) hpe0 ctx.hm.hdesc (by decide) ((hre0 .x8 (by decide)).trans ((hu1_cs .x8 (by decide) (by decide)).trans hc8)) (by decide) (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hx12_e2, hre2⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 35) (by decide) rfl (by omega) hpe1) hpe1 (by decide)
  obtain ⟨e3, re3, hpe3, hme3, hx1_e3, hre3⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 36) (by decide) rfl (by omega) hpe2) hpe2 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hme3_u1 : e3.mem = u1.mem := hme3.trans (hme2.trans (hme1.trans hme0))
  have hm_s0_u1 : MemOnlyIn s0 u1 m.scratch_ptr (m.scratch_ptr + 8 * c.scratchWords) :=
    (hm_s0_c11.mono le_rfl (by omega)).trans (hmem_u1.mono (by unfold DiagScaleMem.halfMPtr DiagScaleCfg.offHalfM; omega)
      (by unfold DiagScaleMem.halfMPtr DiagScaleCfg.scratchWords DiagScaleCfg.offRem DiagScaleCfg.offQuot DiagScaleCfg.offNum; omega))
  have he3_10 : e3.getReg .x10 = BitVec.ofNat 64 (m.halfMPtr c) := by
    rw [hre3 .x10 (by decide), hre2 .x10 (by decide), hre1 .x10 (by decide), hx10_e0,
        hmem_u1.rdW_eq (by omega) (by unfold DiagScaleMem.halfMPtr DiagScaleCfg.offHalfM; omega), hptr_c11.2.1]
  have he3_11 : e3.getReg .x11 = BitVec.ofNat 64 m.m_ptr := by
    rw [hre3 .x11 (by decide), hre2 .x11 (by decide), hx11_e1]; unfold rdW MachineState.getMem; rw [hme0]
    exact (hm_s0_u1.rdW_eq (by have := ctx.hm.hdesc.lt_pow64; omega) (by rcases ctx.hm.hdisj_sdesc with h | h <;> omega)).trans ctx.hdesc.2.2.2.2.2.2.1
  have he3_12 : e3.getReg .x12 = BitVec.ofNat 64 c.L_r :=
    (hre3 .x12 (by decide)).trans (hx12_e2.trans ((hre1 .x19 (by decide)).trans ((hre0 .x19 (by decide)).trans ((hu1_cs .x19 (by decide) (by decide)).trans hc19))))
  obtain ⟨u2, ru2, hpu2, hru2, hmu2, hshr2⟩ :=
    biShr1_spec ctx.sl_shr1 (BufOk.prefix ctx.hm.halfM_buf (by unfold DiagScaleCfg.L_num; omega)) ctx.hm.hm
      (by rcases ctx.hm.hdisj_sm with h | h <;> [right; right] <;> [left; right] <;> unfold DiagScaleMem.halfMPtr DiagScaleCfg.scratchWords DiagScaleCfg.offRem DiagScaleCfg.offQuot DiagScaleCfg.offNum DiagScaleCfg.offHalfM DiagScaleCfg.L_num at * <;> omega)
      (by omega) (ctx.ret_ok (k := 37) (by decide)) hpe3 hx1_e3 he3_10 he3_11 he3_12
  obtain ⟨sf, rsf, hpf, hmf, hx23_f, hrf⟩ := step_li12_ex (regions := regions) (fetch_sub ctx.sl_pro (k := 37) (by decide) rfl (by omega) hpu2) hpu2 (by decide)
  rw [sext12_zero] at hx23_f
  have hmem_u2 : MemOnlyIn u1 sf (m.halfMPtr c) (m.halfMPtr c + 8 * c.L_r) :=
    ((MemOnlyIn.of_mem_eq hme3_u1 _ _).trans hmu2).trans (MemOnlyIn.of_mem_eq hmf _ _)
  have hmem_c11_sf : MemOnlyIn c11 sf (m.halfMPtr c) (m.halfMPtr c + 8 * c.L_num) :=
    hmem_u1.trans (hmem_u2.mono le_rfl (by unfold DiagScaleCfg.L_num; omega))
  have hmem_s0_sf : MemOnlyIn s0 sf m.scratch_ptr (m.scratch_ptr + 8 * c.scratchWords) :=
    (hm_s0_c11.mono le_rfl (by omega)).trans (hmem_c11_sf.mono (by unfold DiagScaleMem.halfMPtr DiagScaleCfg.offHalfM; omega)
      (by unfold DiagScaleMem.halfMPtr DiagScaleCfg.scratchWords DiagScaleCfg.offRem DiagScaleCfg.offQuot DiagScaleCfg.offNum; omega))
  have hsf_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x23 → sf.getReg r = c11.getReg r := fun r hcs h1 h23 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrf r h23).trans ((hru2 r hnt.1).trans ((hre3 r h1).trans ((hre2 r hnt.2.2.2).trans ((hre1 r hnt.2.2.1).trans ((hre0 r hnt.2.1).trans (hu1_cs r hcs h1))))))
  have hrd_hdr : ∀ j < 14, rdW sf (m.scratch_ptr + 8 * j) = rdW c11 (m.scratch_ptr + 8 * j) := fun j hj =>
    hmem_c11_sf.rdW_eq (by omega) (by unfold DiagScaleMem.halfMPtr DiagScaleCfg.offHalfM; omega)
  have hhalf_sf : getU sf (m.halfMPtr c) c.L_num = getU s0 m.m_ptr c.L_r / 2 := by
    have hsp := getU_split sf (m.halfMPtr c) c.L_r (c.L_num - c.L_r)
    rw [show c.L_r + (c.L_num - c.L_r) = c.L_num by unfold DiagScaleCfg.L_num; omega] at hsp
    have hhi0 : getU sf (m.halfMPtr c + 8 * c.L_r) (c.L_num - c.L_r) = 0 := by
      have heq : getU sf (m.halfMPtr c + 8 * c.L_r) (c.L_num - c.L_r) = getU u1 (m.halfMPtr c + 8 * c.L_r) (c.L_num - c.L_r) :=
        getU_congr fun w hw => hmem_u2.rdW_eq (by have := ctx.hm.halfM_buf.lt_pow64; unfold DiagScaleCfg.L_num at *; omega) (by omega)
      rw [heq]; have hsp1 := getU_split u1 (m.halfMPtr c) c.L_r (c.L_num - c.L_r)
      rw [show c.L_r + (c.L_num - c.L_r) = c.L_num by unfold DiagScaleCfg.L_num; omega, hgu1] at hsp1
      have hpos : 0 < 2 ^ (64 * c.L_r) := by positivity
      nlinarith
    have hm_e3 : getU e3 m.m_ptr c.L_r = getU s0 m.m_ptr c.L_r :=
      getU_congr fun w hw => by
        calc rdW e3 (m.m_ptr + 8 * w) = rdW u1 (m.m_ptr + 8 * w) := by unfold rdW MachineState.getMem; rw [hme3_u1]
          _ = rdW s0 (m.m_ptr + 8 * w) := hm_s0_u1.rdW_eq (by have := ctx.hm.hm.lt_pow64; omega) (by rcases ctx.hm.hdisj_sm with h | h <;> omega)
    have hlo_sf : getU sf (m.halfMPtr c) c.L_r = getU u2 (m.halfMPtr c) c.L_r :=
      getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf]
    rw [hsp, hhi0, Nat.zero_mul, Nat.add_zero, hlo_sf, hshr2, hm_e3]
  have hrun := (((GuardedRunsLe.of_exact (rc11.thenDo ((rd0.thenDo rd1).thenDo rd2))).thenDo ru1).thenDo
    (GuardedRunsLe.of_exact (((re0.thenDo re1).thenDo re2).thenDo re3))).thenDo ru2 |>.thenDo (GuardedRunsLe.of_exact rsf)
  exact ⟨sf, hrun.mono (by omega) (by omega), hpf,
    ⟨(hsf_cs .x8 (by decide) (by decide) (by decide)).trans hc8,
     (hsf_cs .x9 (by decide) (by decide) (by decide)).trans hc9,
     (hsf_cs .x18 (by decide) (by decide) (by decide)).trans hc18,
     (hsf_cs .x19 (by decide) (by decide) (by decide)).trans hc19,
     (hsf_cs .x20 (by decide) (by decide) (by decide)).trans hc20,
     (hsf_cs .x21 (by decide) (by decide) (by decide)).trans hc21,
     (hsf_cs .x22 (by decide) (by decide) (by decide)).trans hc22,
     (hrd_hdr 0 (by decide)).trans hsave_c11.1, (hrd_hdr 1 (by decide)).trans hsave_c11.2.1,
     (hrd_hdr 2 (by decide)).trans hsave_c11.2.2.1, (hrd_hdr 3 (by decide)).trans hsave_c11.2.2.2.1,
     (hrd_hdr 4 (by decide)).trans hsave_c11.2.2.2.2.1, (hrd_hdr 5 (by decide)).trans hsave_c11.2.2.2.2.2.1,
     (hrd_hdr 6 (by decide)).trans hsave_c11.2.2.2.2.2.2.1, (hrd_hdr 7 (by decide)).trans hsave_c11.2.2.2.2.2.2.2.1,
     (hrd_hdr 8 (by decide)).trans hsave_c11.2.2.2.2.2.2.2.2,
     (hrd_hdr 9 (by decide)).trans hptr_c11.1, (hrd_hdr 10 (by decide)).trans hptr_c11.2.1,
     (hrd_hdr 11 (by decide)).trans hptr_c11.2.2.1, (hrd_hdr 12 (by decide)).trans hptr_c11.2.2.2.1,
     (hrd_hdr 13 (by decide)).trans hptr_c11.2.2.2.2, hhalf_sf,
     MemExcept.of_memOnlyIn hmem_s0_sf (fun _ h1 h2 => Or.inr ⟨h1, h2⟩),
     fun r hr => (hsf_cs r (by rcases hr with rfl | rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl | rfl <;> decide)).trans (hc_hi r hr)⟩,
    hx23_f⟩

/-- Part 1 of loop step (`38..60`): `num = 2^(64*L_res) * H * R_fl[i] + M / 2`. -/
private theorem diagScale_num_step {regions image base c m s0 st i}
    (ctx : DSCtx regions image base c m s0) (inv : DSInv c m s0 st)
    (hi : i < c.k) (hpc : st.pc = pcAt (base + 38)) (hsi : st.getReg .x23 = BitVec.ofNat 64 i) :
    ∃ u4 : State, GuardedRunsLe regions image st u4
        ((6 + 12 * c.L_r + c.L_r * (13 + 21 * c.L_r)) + (3 + 6 * c.L_res) + (3 + 8 * (2 * c.L_r)) + (5 + 15 * c.L_num) + 25)
        ((6 + 12 * c.L_r + c.L_r * (13 + 21 * c.L_r)) + (3 + 6 * c.L_res) + (3 + 8 * (2 * c.L_r)) + (5 + 15 * c.L_num) + 26) ∧
      u4.pc = pcAt (base + 61) ∧ DSInv c m s0 u4 ∧ u4.getReg .x23 = BitVec.ofNat 64 i ∧
      MemExcept st u4 (fun a => InRange a (m.prodPtr c) (m.prodPtr c + 8 * (2 * c.L_r)) ∨ InRange a (m.numPtr c) (m.numPtr c + 8 * c.L_num)) ∧
      getU u4 (m.numPtr c) c.L_num = 2 ^ (64 * c.L_res) * getU s0 m.h_ptr c.L_r * getU s0 (m.rflEntry c i) c.L_r + getU s0 m.m_ptr c.L_r / 2 := by
  have hk := ctx.hc.hk_bound; have hLb := ctx.hc.hL_bound; have hLr := ctx.hc.hLr_pos; have hLres := ctx.hc.hLres_pos
  have hsw : 14 ≤ c.scratchWords := by unfold DiagScaleCfg.scratchWords DiagScaleCfg.offRem DiagScaleCfg.offQuot DiagScaleCfg.offNum DiagScaleCfg.offHalfM; omega
  have hlt_ik : (st.getReg .x23).toNat < (st.getReg .x18).toNat := by rw [hsi, inv.hs2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hi
  obtain ⟨a0, ra0, hpa0, hma0, hra0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_sub ctx.sl_body (k := 0) (by decide) rfl (by omega) hpc) hpc hlt_ik
  obtain ⟨a1, ra1, hpa1, hma1, hx10_1, hra1⟩ := step_ld_off (i := 9) (fetch_sub ctx.sl_body (k := 1) (by decide) rfl (by omega) hpa0) hpa0 ctx.hm.hscr.toRead (by omega) ((hra0 .x9).trans inv.hs1) (by decide) (by decide)
  obtain ⟨a2, ra2, hpa2, hma2, hx11_2, hra2⟩ := step_ld_off (i := 5) (fetch_sub ctx.sl_body (k := 2) (by decide) rfl (by omega) hpa1) hpa1 ctx.hm.hdesc (by decide) ((hra1 .x8 (by decide)).trans ((hra0 .x8).trans inv.hs0)) (by decide) (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx5_3, hra3⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_body (k := 3) (by decide) rfl (by omega) hpa2) hpa2 (by decide)
  obtain ⟨a4, ra4, hpa4, hma4, hx5_4, hra4⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_body (k := 4) (by decide) rfl (by omega) hpa3) hpa3 (by decide)
  obtain ⟨a5, ra5, hpa5, hma5, hx6_5, hra5⟩ := step_ld_off (i := 4) (fetch_sub ctx.sl_body (k := 5) (by decide) rfl (by omega) hpa4) hpa4 ctx.hm.hdesc (by decide) ((hra4 .x8 (by decide)).trans ((hra3 .x8 (by decide)).trans ((hra2 .x8 (by decide)).trans ((hra1 .x8 (by decide)).trans ((hra0 .x8).trans inv.hs0))))) (by decide) (by decide)
  obtain ⟨a6, ra6, hpa6, hma6, hx12_6, hra6⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_body (k := 6) (by decide) rfl (by omega) hpa5) hpa5 (by decide)
  obtain ⟨a7, ra7, hpa7, hma7, hx13_7, hra7⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 7) (by decide) rfl (by omega) hpa6) hpa6 (by decide)
  obtain ⟨a8, ra8, hpa8, hma8, hx1_8, hra8⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_body (k := 8) (by decide) rfl (by omega) hpa7) hpa7 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hma8 : a8.mem = st.mem := hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans hma0)))))))
  have ha8_10 : a8.getReg .x10 = BitVec.ofNat 64 (m.prodPtr c) := by
    rw [hra8 .x10 (by decide), hra7 .x10 (by decide), hra6 .x10 (by decide), hra5 .x10 (by decide), hra4 .x10 (by decide), hra3 .x10 (by decide), hra2 .x10 (by decide), hx10_1]; unfold rdW MachineState.getMem; rw [hma0]; exact inv.hptr_prod
  have ha8_11 : a8.getReg .x11 = BitVec.ofNat 64 m.h_ptr := by
    rw [hra8 .x11 (by decide), hra7 .x11 (by decide), hra6 .x11 (by decide), hra5 .x11 (by decide), hra4 .x11 (by decide), hra3 .x11 (by decide), hx11_2]; unfold rdW MachineState.getMem; rw [hma1, hma0]; exact (inv.desc_rdW ctx (by decide)).trans ctx.hdesc.2.2.2.2.2.1
  have ha8_12 : a8.getReg .x12 = BitVec.ofNat 64 (m.rflEntry c i) := by
    have hil : i * c.L_r < 2 ^ 40 := by have := Nat.mul_le_mul (show i ≤ 2 ^ 16 by omega) (show c.L_r ≤ 2 ^ 20 by omega); omega
    rw [hra8 .x12 (by decide), hra7 .x12 (by decide), hx12_6, hx6_5, show rdW a4 (m.desc_ptr + 8 * 4) = rdW st (m.desc_ptr + 8 * 4) by unfold rdW MachineState.getMem; rw [hma4, hma3, hma2, hma1, hma0],
        (inv.desc_rdW ctx (by decide)).trans ctx.hdesc.2.2.2.2.1, hra5 .x5 (by decide), hx5_4, hx5_3,
        hra2 .x23 (by decide), hra1 .x23 (by decide), hra0 .x23, hsi, hra2 .x19 (by decide), hra1 .x19 (by decide), hra0 .x19, inv.hs3,
        bv64_mul_nat, slli3_eq_mul8' (by omega), bv64_add]; rfl
  have ha8_13 : a8.getReg .x13 = BitVec.ofNat 64 c.L_r :=
    (hra8 .x13 (by decide)).trans (hx13_7.trans ((hra6 .x19 (by decide)).trans ((hra5 .x19 (by decide)).trans ((hra4 .x19 (by decide)).trans ((hra3 .x19 (by decide)).trans ((hra2 .x19 (by decide)).trans ((hra1 .x19 (by decide)).trans ((hra0 .x19).trans inv.hs3))))))))
  have hprod_le_scr : c.offProd + 2 * c.L_r ≤ c.scratchWords := by unfold DiagScaleCfg.scratchWords DiagScaleCfg.offRem DiagScaleCfg.offQuot DiagScaleCfg.offNum DiagScaleCfg.offHalfM DiagScaleCfg.offProd; omega
  obtain ⟨u1, ru1, hpu1, hru1, hmu1, hprod⟩ :=
    biMulU_spec ctx.sl_mulu ctx.hm.prod_buf ctx.hm.hh (ctx.hm.rflEntry_buf hi)
      (by rcases ctx.hm.hdisj_sh with h | h <;> [left; right] <;> unfold DiagScaleMem.prodPtr DiagScaleCfg.offProd at * <;> omega)
      (by have : (i + 1) * c.L_r ≤ c.k * c.L_r := Nat.mul_le_mul_right c.L_r hi; rw [Nat.succ_mul] at this
          rcases ctx.hm.hdisj_srfl with h | h <;> [left; right] <;> unfold DiagScaleMem.prodPtr DiagScaleMem.rflEntry DiagScaleCfg.offProd at * <;> omega)
      (by omega) (ctx.ret_ok (k := 47) (by decide)) hpa8 hx1_8 ha8_10 ha8_11 ha8_12 ha8_13
  rw [(getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hma8]).trans (inv.h_getU ctx),
      (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hma8]).trans (inv.rfl_getU ctx hi)] at hprod
  have hu1_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u1.getReg r = st.getReg r := fun r hcs h1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru1 r (Or.inl hcs)).trans ((hra8 r h1).trans ((hra7 r hnt.2.2.2.2).trans ((hra6 r hnt.2.2.2.1).trans ((hra5 r hnt.1.2.1).trans ((hra4 r hnt.1.1).trans ((hra3 r hnt.1.1).trans ((hra2 r hnt.2.2.1).trans ((hra1 r hnt.2.1).trans (hra0 r)))))))))
  have hmem_u1 : MemOnlyIn st u1 (m.prodPtr c) (m.prodPtr c + 8 * (2 * c.L_r)) :=
    ((MemOnlyIn.of_mem_eq hma8 _ _).trans (hmu1.mono le_rfl (by omega)))
  have hinv_u1 : DSInv c m s0 u1 := inv.preserve ctx hmem_u1
    (fun _ h1 h2 => Or.inr (by unfold DiagScaleMem.prodPtr DiagScaleCfg.offProd at *; exact ⟨by omega, by omega⟩))
    (by right; unfold DiagScaleMem.prodPtr DiagScaleCfg.offProd; omega)
    (by left; unfold DiagScaleMem.prodPtr DiagScaleMem.halfMPtr DiagScaleCfg.offProd DiagScaleCfg.offHalfM; omega)
    (fun r hr => hu1_cs r hr.toCS.1 hr.toCS.2.1) (fun r hr => hu1_cs r (by rcases hr with rfl | rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl | rfl <;> decide))
  -- 47..55: biZero(numPtr, L_res) + biCopy(numPtr + 8*L_res, prodPtr, 2*L_r)
  obtain ⟨b0, rb0, hpb0, hmb0, hx10_b0, hrb0⟩ := step_ld_off (i := 11) (fetch_sub ctx.sl_body (k := 9) (by decide) rfl (by omega) hpu1) hpu1 ctx.hm.hscr.toRead (by omega) hinv_u1.hs1 (by decide) (by decide)
  obtain ⟨b1, rb1, hpb1, hmb1, hx11_b1, hrb1⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 10) (by decide) rfl (by omega) hpb0) hpb0 (by decide)
  obtain ⟨b2, rb2, hpb2, hmb2, hx1_b2, hrb2⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_body (k := 11) (by decide) rfl (by omega) hpb1) hpb1 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  obtain ⟨u2, ru2, hpu2, hru2, hmu2, hnum_lo⟩ :=
    biZero_spec ctx.sl_zero (BufOk.prefix ctx.hm.num_buf (by unfold DiagScaleCfg.L_num; omega)) (by omega) (ctx.ret_ok (k := 50) (by decide)) hpb2 hx1_b2
      ((hrb2 .x10 (by decide)).trans ((hrb1 .x10 (by decide)).trans (hx10_b0.trans hinv_u1.hptr_num)))
      ((hrb2 .x11 (by decide)).trans (hx11_b1.trans ((hrb0 .x20 (by decide)).trans hinv_u1.hs4)))
  have hu2_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u2.getReg r = u1.getReg r := fun r hcs h1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru2 r hnt.1).trans ((hrb2 r h1).trans ((hrb1 r hnt.2.2).trans (hrb0 r hnt.2.1)))
  have hmem_u2 : MemOnlyIn u1 u2 (m.numPtr c) (m.numPtr c + 8 * c.L_num) :=
    ((MemOnlyIn.of_mem_eq (hmb2.trans (hmb1.trans hmb0)) _ _).trans hmu2).mono le_rfl (by unfold DiagScaleCfg.L_num; omega)
  have hinv_u2 : DSInv c m s0 u2 := hinv_u1.preserve ctx hmem_u2
    (fun _ h1 h2 => Or.inr (by unfold DiagScaleMem.numPtr DiagScaleCfg.scratchWords DiagScaleCfg.offRem DiagScaleCfg.offQuot DiagScaleCfg.offNum DiagScaleCfg.offHalfM at *; exact ⟨by omega, by omega⟩))
    (by right; unfold DiagScaleMem.numPtr DiagScaleCfg.offNum DiagScaleCfg.offHalfM; omega)
    (by right; unfold DiagScaleMem.numPtr DiagScaleMem.halfMPtr DiagScaleCfg.offNum; omega)
    (fun r hr => hu2_cs r hr.toCS.1 hr.toCS.2.1) (fun r hr => hu2_cs r (by rcases hr with rfl | rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl | rfl <;> decide))
  obtain ⟨c0, rc0, hpc0, hmc0, hx5_c0, hrc0⟩ := step_ld_off (i := 11) (fetch_sub ctx.sl_body (k := 12) (by decide) rfl (by omega) hpu2) hpu2 ctx.hm.hscr.toRead (by omega) hinv_u2.hs1 (by decide) (by decide)
  obtain ⟨c1, rc1, hpc1, hmc1, hx6_c1, hrc1⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_body (k := 13) (by decide) rfl (by omega) hpc0) hpc0 (by decide)
  obtain ⟨c2, rc2, hpc2, hmc2, hx10_c2, hrc2⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_body (k := 14) (by decide) rfl (by omega) hpc1) hpc1 (by decide)
  obtain ⟨c3, rc3, hpc3, hmc3, hx11_c3, hrc3⟩ := step_ld_off (i := 9) (fetch_sub ctx.sl_body (k := 15) (by decide) rfl (by omega) hpc2) hpc2 ctx.hm.hscr.toRead (by omega) ((hrc2 .x9 (by decide)).trans ((hrc1 .x9 (by decide)).trans ((hrc0 .x9 (by decide)).trans hinv_u2.hs1))) (by decide) (by decide)
  obtain ⟨c4, rc4, hpc4, hmc4, hx12_c4, hrc4⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_body (k := 16) (by decide) rfl (by omega) hpc3) hpc3 (by decide)
  obtain ⟨c5, rc5, hpc5, hmc5, hx1_c5, hrc5⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_body (k := 17) (by decide) rfl (by omega) hpc4) hpc4 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmc5 : c5.mem = u2.mem := hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans (hmc1.trans hmc0))))
  have hc5_10 : c5.getReg .x10 = BitVec.ofNat 64 (m.numPtr c + 8 * c.L_res) := by
    rw [hrc5 .x10 (by decide), hrc4 .x10 (by decide), hrc3 .x10 (by decide), hx10_c2, hrc1 .x5 (by decide), hx5_c0, hinv_u2.hptr_num, hx6_c1, hrc0 .x20 (by decide), hinv_u2.hs4, slli3_eq_mul8' (by omega), bv64_add]
  have hc5_11 : c5.getReg .x11 = BitVec.ofNat 64 (m.prodPtr c) := by
    rw [hrc5 .x11 (by decide), hrc4 .x11 (by decide), hx11_c3]; unfold rdW MachineState.getMem; rw [hmc2, hmc1, hmc0]; exact hinv_u2.hptr_prod
  have hc5_12 : c5.getReg .x12 = BitVec.ofNat 64 (2 * c.L_r) := by
    rw [hrc5 .x12 (by decide), hx12_c4, hrc3 .x19 (by decide), hrc2 .x19 (by decide), hrc1 .x19 (by decide), hrc0 .x19 (by decide), hinv_u2.hs3, slli1_eq_mul2' (by omega)]
  have hnum_hi_buf : BufOk regions image (m.numPtr c + 8 * c.L_res) (2 * c.L_r) true := ctx.hm.num_buf.sub (by unfold DiagScaleCfg.L_num; omega)
  obtain ⟨u3, ru3, hpu3, hru3, hmu3, hcopy3⟩ :=
    biCopy_spec ctx.sl_copy hnum_hi_buf ctx.hm.prod_buf.toRead
      (by right; right; unfold DiagScaleMem.prodPtr DiagScaleMem.numPtr DiagScaleCfg.offNum DiagScaleCfg.offHalfM DiagScaleCfg.offProd; omega)
      (by omega) (ctx.ret_ok (k := 56) (by decide)) hpc5 hx1_c5 hc5_10 hc5_11 hc5_12
  have hu3_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u3.getReg r = u2.getReg r := fun r hcs h1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru3 r hnt.1).trans ((hrc5 r h1).trans ((hrc4 r hnt.2.2.2).trans ((hrc3 r hnt.2.2.1).trans ((hrc2 r hnt.2.1).trans ((hrc1 r hnt.1.2.1).trans (hrc0 r hnt.1.1))))))
  have hmem_u3 : MemOnlyIn u2 u3 (m.numPtr c) (m.numPtr c + 8 * c.L_num) :=
    ((MemOnlyIn.of_mem_eq hmc5 _ _).trans hmu3).mono (by omega) (by unfold DiagScaleCfg.L_num; omega)
  have hinv_u3 : DSInv c m s0 u3 := hinv_u2.preserve ctx hmem_u3
    (fun _ h1 h2 => Or.inr (by unfold DiagScaleMem.numPtr DiagScaleCfg.scratchWords DiagScaleCfg.offRem DiagScaleCfg.offQuot DiagScaleCfg.offNum DiagScaleCfg.offHalfM at *; exact ⟨by omega, by omega⟩))
    (by right; unfold DiagScaleMem.numPtr DiagScaleCfg.offNum DiagScaleCfg.offHalfM; omega)
    (by right; unfold DiagScaleMem.numPtr DiagScaleMem.halfMPtr DiagScaleCfg.offNum; omega)
    (fun r hr => hu3_cs r hr.toCS.1 hr.toCS.2.1) (fun r hr => hu3_cs r (by rcases hr with rfl | rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl | rfl <;> decide))
  have hnum_u3 : getU u3 (m.numPtr c) c.L_num = 2 ^ (64 * c.L_res) * getU s0 m.h_ptr c.L_r * getU s0 (m.rflEntry c i) c.L_r := by
    have hsp := getU_split u3 (m.numPtr c) c.L_res (2 * c.L_r)
    have hlo : getU u3 (m.numPtr c) c.L_res = 0 :=
      (getU_congr fun w hw => ((MemOnlyIn.of_mem_eq hmc5 _ _).trans hmu3).rdW_eq (by have := ctx.hm.num_buf.lt_pow64; unfold DiagScaleCfg.L_num at *; omega) (by omega)).trans hnum_lo
    have hhi : getU u3 (m.numPtr c + 8 * c.L_res) (2 * c.L_r) = getU s0 m.h_ptr c.L_r * getU s0 (m.rflEntry c i) c.L_r := by
      have heq : getU u3 (m.numPtr c + 8 * c.L_res) (2 * c.L_r) = getU u1 (m.prodPtr c) (2 * c.L_r) :=
        getU_congr_ptr fun w hw => by
          calc rdW u3 (m.numPtr c + 8 * c.L_res + 8 * w) = rdW c5 (m.prodPtr c + 8 * w) := hcopy3 w hw
            _ = rdW u2 (m.prodPtr c + 8 * w) := by unfold rdW MachineState.getMem; rw [hmc5]
            _ = rdW u1 (m.prodPtr c + 8 * w) := hmem_u2.rdW_eq (by have := ctx.hm.prod_buf.lt_pow64; omega) (by left; unfold DiagScaleMem.prodPtr DiagScaleMem.numPtr DiagScaleCfg.offNum DiagScaleCfg.offHalfM DiagScaleCfg.offProd; omega)
      exact heq.trans hprod
    rw [show c.L_num = c.L_res + 2 * c.L_r from rfl, hsp, hlo, Nat.zero_add, hhi]; ring
  -- 56..60: biAdd(numPtr, numPtr, halfMPtr, L_num)
  obtain ⟨d0, rd0, hpd0, hmd0, hx10_d0, hrd0⟩ := step_ld_off (i := 11) (fetch_sub ctx.sl_body (k := 18) (by decide) rfl (by omega) hpu3) hpu3 ctx.hm.hscr.toRead (by omega) hinv_u3.hs1 (by decide) (by decide)
  obtain ⟨d1, rd1, hpd1, hmd1, hx11_d1, hrd1⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 19) (by decide) rfl (by omega) hpd0) hpd0 (by decide)
  obtain ⟨d2, rd2, hpd2, hmd2, hx12_d2, hrd2⟩ := step_ld_off (i := 10) (fetch_sub ctx.sl_body (k := 20) (by decide) rfl (by omega) hpd1) hpd1 ctx.hm.hscr.toRead (by omega) ((hrd1 .x9 (by decide)).trans ((hrd0 .x9 (by decide)).trans hinv_u3.hs1)) (by decide) (by decide)
  obtain ⟨d3, rd3, hpd3, hmd3, hx13_d3, hrd3⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 21) (by decide) rfl (by omega) hpd2) hpd2 (by decide)
  obtain ⟨d4, rd4, hpd4, hmd4, hx1_d4, hrd4⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_body (k := 22) (by decide) rfl (by omega) hpd3) hpd3 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmd4 : d4.mem = u3.mem := hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans hmd0)))
  obtain ⟨u4, ru4, hpu4, hru4, hmu4, hc4, hadd4⟩ :=
    biAdd_spec ctx.sl_add ctx.hm.num_buf ctx.hm.num_buf.toRead ctx.hm.halfM_buf.toRead (Or.inl rfl)
      (by right; right; unfold DiagScaleMem.numPtr DiagScaleMem.halfMPtr DiagScaleCfg.offNum; omega)
      (by unfold DiagScaleCfg.L_num; omega) (ctx.ret_ok (k := 61) (by decide)) hpd4 hx1_d4
      ((hrd4 .x10 (by decide)).trans ((hrd3 .x10 (by decide)).trans ((hrd2 .x10 (by decide)).trans ((hrd1 .x10 (by decide)).trans (hx10_d0.trans hinv_u3.hptr_num)))))
      ((hrd4 .x11 (by decide)).trans ((hrd3 .x11 (by decide)).trans ((hrd2 .x11 (by decide)).trans (hx11_d1.trans (hx10_d0.trans hinv_u3.hptr_num)))))
      (by rw [hrd4 .x12 (by decide), hrd3 .x12 (by decide), hx12_d2]; unfold rdW MachineState.getMem; rw [hmd1, hmd0]; exact hinv_u3.hptr_halfM)
      ((hrd4 .x13 (by decide)).trans (hx13_d3.trans ((hrd2 .x22 (by decide)).trans ((hrd1 .x22 (by decide)).trans ((hrd0 .x22 (by decide)).trans hinv_u3.hs6)))))
  have hnum_d4 : getU d4 (m.numPtr c) c.L_num = 2 ^ (64 * c.L_res) * getU s0 m.h_ptr c.L_r * getU s0 (m.rflEntry c i) c.L_r :=
    (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd4]).trans hnum_u3
  have hhalf_d4 : getU d4 (m.halfMPtr c) c.L_num = getU s0 m.m_ptr c.L_r / 2 :=
    (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd4]).trans hinv_u3.hhalfM
  have hsum_lt : getU d4 (m.numPtr c) c.L_num + getU d4 (m.halfMPtr c) c.L_num < 2 ^ (64 * c.L_num) := by
    rw [hnum_d4, hhalf_d4]
    have h1 := getU_lt s0 m.h_ptr c.L_r; have h2 := getU_lt s0 (m.rflEntry c i) c.L_r; have h3 := getU_lt s0 m.m_ptr c.L_r
    have hp1 : getU s0 m.h_ptr c.L_r * getU s0 (m.rflEntry c i) c.L_r ≤ (2 ^ (64 * c.L_r) - 1) * (2 ^ (64 * c.L_r) - 1) := Nat.mul_le_mul (by omega) (by omega)
    have hpow : 2 ^ (64 * c.L_num) = 2 ^ (64 * c.L_res) * (2 ^ (64 * c.L_r) * 2 ^ (64 * c.L_r)) := by
      unfold DiagScaleCfg.L_num; rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have h2r : 1 ≤ 2 ^ (64 * c.L_r) := Nat.one_le_two_pow
    have hres_ge : 1 ≤ 2 ^ (64 * c.L_res) := Nat.one_le_two_pow
    have hprod_le : getU s0 m.h_ptr c.L_r * getU s0 (m.rflEntry c i) c.L_r + 2 ^ (64 * c.L_r) ≤ 2 ^ (64 * c.L_r) * 2 ^ (64 * c.L_r) := by
      have : (2 ^ (64 * c.L_r) - 1) * (2 ^ (64 * c.L_r) - 1) + 2 ^ (64 * c.L_r) ≤ 2 ^ (64 * c.L_r) * 2 ^ (64 * c.L_r) := by
        zify [h2r]; nlinarith
      omega
    have hm_lt : getU s0 m.m_ptr c.L_r / 2 < 2 ^ (64 * c.L_res) * 2 ^ (64 * c.L_r) :=
      lt_of_lt_of_le (by omega : getU s0 m.m_ptr c.L_r / 2 < 2 ^ (64 * c.L_r))
        (Nat.le_mul_of_pos_left _ (by positivity))
    have hmul_le : 2 ^ (64 * c.L_res) * (getU s0 m.h_ptr c.L_r * getU s0 (m.rflEntry c i) c.L_r) +
        2 ^ (64 * c.L_res) * 2 ^ (64 * c.L_r) ≤ 2 ^ (64 * c.L_res) * (2 ^ (64 * c.L_r) * 2 ^ (64 * c.L_r)) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hprod_le
    rw [hpow, Nat.mul_assoc]; omega
  have hcout0 : (u4.getReg .x10).toNat = 0 := by
    by_contra hnz
    have hge : 1 * 2 ^ (64 * c.L_num) ≤ (u4.getReg .x10).toNat * 2 ^ (64 * c.L_num) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  rw [hcout0, Nat.zero_mul, Nat.add_zero, hnum_d4, hhalf_d4] at hadd4
  have hu4_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u4.getReg r = u3.getReg r := fun r hcs h1 => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru4 r hcs).trans ((hrd4 r h1).trans ((hrd3 r hne.2.2.2).trans ((hrd2 r hne.2.2.1).trans ((hrd1 r hne.2.1).trans (hrd0 r hne.1)))))
  have hmem_u4 : MemOnlyIn u3 u4 (m.numPtr c) (m.numPtr c + 8 * c.L_num) := (MemOnlyIn.of_mem_eq hmd4 _ _).trans hmu4
  have hinv_u4 : DSInv c m s0 u4 := hinv_u3.preserve ctx hmem_u4
    (fun _ h1 h2 => Or.inr (by unfold DiagScaleMem.numPtr DiagScaleCfg.scratchWords DiagScaleCfg.offRem DiagScaleCfg.offQuot DiagScaleCfg.offNum DiagScaleCfg.offHalfM at *; exact ⟨by omega, by omega⟩))
    (by right; unfold DiagScaleMem.numPtr DiagScaleCfg.offNum DiagScaleCfg.offHalfM; omega)
    (by right; unfold DiagScaleMem.numPtr DiagScaleMem.halfMPtr DiagScaleCfg.offNum; omega)
    (fun r hr => hu4_cs r hr.toCS.1 hr.toCS.2.1) (fun r hr => hu4_cs r (by rcases hr with rfl | rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl | rfl <;> decide))
  have hmul_le : c.L_r * (13 + 19 * c.L_r) ≤ c.L_r * (13 + 21 * c.L_r) := Nat.mul_le_mul_left _ (by omega)
  have hr_a := (((((((ra0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8
  have hr_c := ((((rc0.thenDo rc1).thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5
  have hr_d := (((rd0.thenDo rd1).thenDo rd2).thenDo rd3).thenDo rd4
  have hrun := ((((((GuardedRunsLe.of_exact hr_a).thenDo ru1).thenDo
    (GuardedRunsLe.of_exact ((rb0.thenDo rb1).thenDo rb2))).thenDo ru2).thenDo
    (GuardedRunsLe.of_exact hr_c)).thenDo ru3).thenDo (GuardedRunsLe.of_exact hr_d) |>.thenDo ru4
  exact ⟨u4, hrun.mono (by omega) (by omega), hpu4, hinv_u4,
    (hu4_cs .x23 (by decide) (by decide)).trans ((hu3_cs .x23 (by decide) (by decide)).trans ((hu2_cs .x23 (by decide) (by decide)).trans ((hu1_cs .x23 (by decide) (by decide)).trans hsi))),
    ((MemExcept.of_memOnlyIn hmem_u1 fun _ h1 h2 => Or.inl ⟨h1, h2⟩).trans
      (MemExcept.of_memOnlyIn hmem_u2 fun _ h1 h2 => Or.inr ⟨h1, h2⟩)).trans
      ((MemExcept.of_memOnlyIn hmem_u3 fun _ h1 h2 => Or.inr ⟨h1, h2⟩).trans
        (MemExcept.of_memOnlyIn hmem_u4 fun _ h1 h2 => Or.inr ⟨h1, h2⟩)),
    hadd4⟩

/-- Complete loop step (`38..76 -> 38`): divides `num / M`, copies `d[i]`, increments `i`. -/
private theorem diagScale_iter_step {regions image base c m s0 st i}
    (ctx : DSCtx regions image base c m s0) (inv : DSInv c m s0 st)
    (hM_pos : 0 < getU s0 m.m_ptr c.L_r) (hfit : diagScaleRef (getU s0 m.h_ptr c.L_r) (getU s0 m.m_ptr c.L_r) c.L_res (getU s0 (m.rflEntry c i) c.L_r) < 2 ^ (64 * c.L_u0 - 1))
    (hi : i < c.k) (hpc : st.pc = pcAt (base + 38)) (hsi : st.getReg .x23 = BitVec.ofNat 64 i) :
    ∃ sf : State, GuardedRunsLe regions image st sf (diagScaleStepCyc c) (diagScaleStepCyc c) ∧
      sf.pc = pcAt (base + 38) ∧ DSInv c m s0 sf ∧ sf.getReg .x23 = BitVec.ofNat 64 (i + 1) ∧
      MemExcept st sf (fun a => InRange a (m.dEntry c i) (m.dEntry c i + 8 * c.L_u0) ∨ InRange a m.scratch_ptr (m.scratch_ptr + 8 * c.scratchWords)) ∧
      getS sf (m.dEntry c i) c.L_u0 = (diagScaleRef (getU s0 m.h_ptr c.L_r) (getU s0 m.m_ptr c.L_r) c.L_res (getU s0 (m.rflEntry c i) c.L_r) : Int) := by
  have hk := ctx.hc.hk_bound; have hLb := ctx.hc.hL_bound; have hLr := ctx.hc.hLr_pos
  have hLu0 := ctx.hc.hLu0_pos; have hLu0_le := ctx.hc.hLu0_le
  have hsw : 14 ≤ c.scratchWords := by unfold DiagScaleCfg.scratchWords DiagScaleCfg.offRem DiagScaleCfg.offQuot DiagScaleCfg.offNum DiagScaleCfg.offHalfM; omega
  obtain ⟨u4, ru4, hpu4, hinv_u4, hsi4, hmem_u4, hnum4⟩ := diagScale_num_step ctx inv hi hpc hsi
  -- 61..67: biDivRemU(quotPtr, remPtr, numPtr, M_ptr, L_num, L_r)
  obtain ⟨a0, ra0, hpa0, hma0, hx10_0, hra0⟩ := step_ld_off (i := 12) (fetch_sub ctx.sl_body (k := 23) (by decide) rfl (by omega) hpu4) hpu4 ctx.hm.hscr.toRead (by omega) hinv_u4.hs1 (by decide) (by decide)
  obtain ⟨a1, ra1, hpa1, hma1, hx11_1, hra1⟩ := step_ld_off (i := 13) (fetch_sub ctx.sl_body (k := 24) (by decide) rfl (by omega) hpa0) hpa0 ctx.hm.hscr.toRead (by omega) ((hra0 .x9 (by decide)).trans hinv_u4.hs1) (by decide) (by decide)
  obtain ⟨a2, ra2, hpa2, hma2, hx12_2, hra2⟩ := step_ld_off (i := 11) (fetch_sub ctx.sl_body (k := 25) (by decide) rfl (by omega) hpa1) hpa1 ctx.hm.hscr.toRead (by omega) ((hra1 .x9 (by decide)).trans ((hra0 .x9 (by decide)).trans hinv_u4.hs1)) (by decide) (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx13_3, hra3⟩ := step_ld_off (i := 6) (fetch_sub ctx.sl_body (k := 26) (by decide) rfl (by omega) hpa2) hpa2 ctx.hm.hdesc (by decide) ((hra2 .x8 (by decide)).trans ((hra1 .x8 (by decide)).trans ((hra0 .x8 (by decide)).trans hinv_u4.hs0))) (by decide) (by decide)
  obtain ⟨a4, ra4, hpa4, hma4, hx14_4, hra4⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 27) (by decide) rfl (by omega) hpa3) hpa3 (by decide)
  obtain ⟨a5, ra5, hpa5, hma5, hx15_5, hra5⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 28) (by decide) rfl (by omega) hpa4) hpa4 (by decide)
  obtain ⟨a6, ra6, hpa6, hma6, hx1_6, hra6⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_body (k := 29) (by decide) rfl (by omega) hpa5) hpa5 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hma6 : a6.mem = u4.mem := hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans hma0)))))
  have hm_a6 : getU a6 m.m_ptr c.L_r = getU s0 m.m_ptr c.L_r := (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hma6]).trans (hinv_u4.m_getU ctx)
  have hnum_a6 : getU a6 (m.numPtr c) c.L_num = 2 ^ (64 * c.L_res) * getU s0 m.h_ptr c.L_r * getU s0 (m.rflEntry c i) c.L_r + getU s0 m.m_ptr c.L_r / 2 :=
    (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hma6]).trans hnum4
  obtain ⟨u5, ru5, hpu5, hru5, hmu5, hquot5, _, _⟩ :=
    biDivRemU_spec ctx.sl_div ctx.hm.quot_buf ctx.hm.rem_buf ctx.hm.num_buf.toRead ctx.hm.hm
      (by left; unfold DiagScaleMem.quotPtr DiagScaleMem.remPtr DiagScaleCfg.offRem; omega)
      (by right; unfold DiagScaleMem.numPtr DiagScaleMem.quotPtr DiagScaleCfg.offQuot; omega)
      (by rcases ctx.hm.hdisj_sm with h | h <;> [left; right] <;> unfold DiagScaleMem.quotPtr DiagScaleCfg.scratchWords DiagScaleCfg.offRem DiagScaleCfg.offQuot DiagScaleCfg.offNum DiagScaleCfg.offHalfM at * <;> omega)
      (by right; unfold DiagScaleMem.numPtr DiagScaleMem.remPtr DiagScaleCfg.offRem DiagScaleCfg.offQuot; omega)
      (by rcases ctx.hm.hdisj_sm with h | h <;> [left; right] <;> unfold DiagScaleMem.remPtr DiagScaleCfg.scratchWords DiagScaleCfg.offRem DiagScaleCfg.offQuot DiagScaleCfg.offNum DiagScaleCfg.offHalfM at * <;> omega)
      (by unfold DiagScaleCfg.L_num; omega) (by unfold DiagScaleCfg.L_num; omega) hLr (by omega)
      (by rw [hm_a6]; exact hM_pos) (ctx.ret_ok (k := 68) (by decide)) hpa6 hx1_6
      ((hra6 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans ((hra3 .x10 (by decide)).trans ((hra2 .x10 (by decide)).trans ((hra1 .x10 (by decide)).trans (hx10_0.trans hinv_u4.hptr_quot)))))))
      (by rw [hra6 .x11 (by decide), hra5 .x11 (by decide), hra4 .x11 (by decide), hra3 .x11 (by decide), hra2 .x11 (by decide), hx11_1]; unfold rdW MachineState.getMem; rw [hma0]; exact hinv_u4.hptr_rem)
      (by rw [hra6 .x12 (by decide), hra5 .x12 (by decide), hra4 .x12 (by decide), hra3 .x12 (by decide), hx12_2]; unfold rdW MachineState.getMem; rw [hma1, hma0]; exact hinv_u4.hptr_num)
      (by rw [hra6 .x13 (by decide), hra5 .x13 (by decide), hra4 .x13 (by decide), hx13_3]; unfold rdW MachineState.getMem; rw [hma2, hma1, hma0]; exact (hinv_u4.desc_rdW ctx (by decide)).trans ctx.hdesc.2.2.2.2.2.2.1)
      ((hra6 .x14 (by decide)).trans ((hra5 .x14 (by decide)).trans (hx14_4.trans ((hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans ((hra0 .x22 (by decide)).trans hinv_u4.hs6)))))))
      ((hra6 .x15 (by decide)).trans (hx15_5.trans ((hra4 .x19 (by decide)).trans ((hra3 .x19 (by decide)).trans ((hra2 .x19 (by decide)).trans ((hra1 .x19 (by decide)).trans ((hra0 .x19 (by decide)).trans hinv_u4.hs3)))))))
  rw [hnum_a6, hm_a6] at hquot5
  have hu5_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u5.getReg r = u4.getReg r := fun r hcs h1 => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru5 r hcs).trans ((hra6 r h1).trans ((hra5 r hne.2.2.2.2.2).trans ((hra4 r hne.2.2.2.2.1).trans ((hra3 r hne.2.2.2.1).trans ((hra2 r hne.2.2.1).trans ((hra1 r hne.2.1).trans (hra0 r hne.1)))))))
  have hmem_u5 : MemOnlyIn u4 u5 (m.quotPtr c) (m.remPtr c + 8 * (c.L_r + 1)) := fun a ha hdisj => by
    rw [hmu5.rdW_eq ha (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> unfold DiagScaleMem.quotPtr DiagScaleMem.remPtr DiagScaleCfg.offRem at * <;> omega)]; unfold rdW MachineState.getMem; rw [hma6]
  have hinv_u5 : DSInv c m s0 u5 := hinv_u4.preserve ctx hmem_u5
    (fun _ h1 h2 => Or.inr (by unfold DiagScaleMem.quotPtr DiagScaleMem.remPtr DiagScaleCfg.scratchWords DiagScaleCfg.offRem DiagScaleCfg.offQuot DiagScaleCfg.offNum DiagScaleCfg.offHalfM at *; exact ⟨by omega, by omega⟩))
    (by right; unfold DiagScaleMem.quotPtr DiagScaleCfg.offQuot DiagScaleCfg.offNum DiagScaleCfg.offHalfM; omega)
    (by right; unfold DiagScaleMem.quotPtr DiagScaleMem.halfMPtr DiagScaleCfg.offQuot DiagScaleCfg.offNum; omega)
    (fun r hr => hu5_cs r hr.toCS.1 hr.toCS.2.1) (fun r hr => hu5_cs r (by rcases hr with rfl | rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl | rfl <;> decide))
  -- 68..76: biCopy(d[i], quotPtr, L_u0), i++, goto 38
  obtain ⟨b0, rb0, hpb0, hmb0, hx5_b0, hrb0⟩ := step_mul_ex (regions := regions) (fetch_sub ctx.sl_body (k := 30) (by decide) rfl (by omega) hpu5) hpu5 (by decide)
  obtain ⟨b1, rb1, hpb1, hmb1, hx5_b1, hrb1⟩ := step_slli_ex (regions := regions) (fetch_sub ctx.sl_body (k := 31) (by decide) rfl (by omega) hpb0) hpb0 (by decide)
  obtain ⟨b2, rb2, hpb2, hmb2, hx6_b2, hrb2⟩ := step_ld_off (i := 7) (fetch_sub ctx.sl_body (k := 32) (by decide) rfl (by omega) hpb1) hpb1 ctx.hm.hdesc (by decide) ((hrb1 .x8 (by decide)).trans ((hrb0 .x8 (by decide)).trans hinv_u5.hs0)) (by decide) (by decide)
  obtain ⟨b3, rb3, hpb3, hmb3, hx10_b3, hrb3⟩ := step_add_ex (regions := regions) (fetch_sub ctx.sl_body (k := 33) (by decide) rfl (by omega) hpb2) hpb2 (by decide)
  obtain ⟨b4, rb4, hpb4, hmb4, hx11_b4, hrb4⟩ := step_ld_off (i := 12) (fetch_sub ctx.sl_body (k := 34) (by decide) rfl (by omega) hpb3) hpb3 ctx.hm.hscr.toRead (by omega) ((hrb3 .x9 (by decide)).trans ((hrb2 .x9 (by decide)).trans ((hrb1 .x9 (by decide)).trans ((hrb0 .x9 (by decide)).trans hinv_u5.hs1)))) (by decide) (by decide)
  obtain ⟨b5, rb5, hpb5, hmb5, hx12_b5, hrb5⟩ := step_mv_ex (regions := regions) (fetch_sub ctx.sl_body (k := 35) (by decide) rfl (by omega) hpb4) hpb4 (by decide)
  obtain ⟨b6, rb6, hpb6, hmb6, hx1_b6, hrb6⟩ := step_jal_ex (regions := regions) (fetch_sub ctx.sl_body (k := 36) (by decide) rfl (by omega) hpb5) hpb5 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmb6 : b6.mem = u5.mem := hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans hmb0)))))
  have hsi5 : u5.getReg .x23 = BitVec.ofNat 64 i := (hu5_cs .x23 (by decide) (by decide)).trans hsi4
  have hb6_10 : b6.getReg .x10 = BitVec.ofNat 64 (m.dEntry c i) := by
    have hil : i * c.L_u0 < 2 ^ 40 := by have := Nat.mul_le_mul (show i ≤ 2 ^ 16 by omega) (show c.L_u0 ≤ 2 ^ 20 by omega); omega
    rw [hrb6 .x10 (by decide), hrb5 .x10 (by decide), hrb4 .x10 (by decide), hx10_b3, hx6_b2,
        show rdW b1 (m.desc_ptr + 8 * 7) = rdW u5 (m.desc_ptr + 8 * 7) by unfold rdW MachineState.getMem; rw [hmb1, hmb0],
        (hinv_u5.desc_rdW ctx (by decide)).trans ctx.hdesc.2.2.2.2.2.2.2.1, hrb2 .x5 (by decide), hx5_b1, hx5_b0, hsi5, hinv_u5.hs5,
        bv64_mul_nat, slli3_eq_mul8' (by omega), bv64_add]; rfl
  have hb6_11 : b6.getReg .x11 = BitVec.ofNat 64 (m.quotPtr c) := by
    rw [hrb6 .x11 (by decide), hrb5 .x11 (by decide), hx11_b4]; unfold rdW MachineState.getMem; rw [hmb3, hmb2, hmb1, hmb0]; exact hinv_u5.hptr_quot
  have hb6_12 : b6.getReg .x12 = BitVec.ofNat 64 c.L_u0 :=
    (hrb6 .x12 (by decide)).trans (hx12_b5.trans ((hrb4 .x21 (by decide)).trans ((hrb3 .x21 (by decide)).trans ((hrb2 .x21 (by decide)).trans ((hrb1 .x21 (by decide)).trans ((hrb0 .x21 (by decide)).trans hinv_u5.hs5))))))
  obtain ⟨u6, ru6, hpu6, hru6, hmu6, hcopy6⟩ :=
    biCopy_spec ctx.sl_copy (ctx.hm.dEntry_buf hi) (BufOk.prefix ctx.hm.quot_buf.toRead hLu0_le)
      (by right; have h1 : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 hi; rw [Nat.succ_mul] at h1
          rcases ctx.hm.hdisj_dscr with h | h <;> [left; right] <;> unfold DiagScaleMem.dEntry DiagScaleMem.quotPtr DiagScaleCfg.scratchWords DiagScaleCfg.offRem DiagScaleCfg.offQuot DiagScaleCfg.offNum DiagScaleCfg.offHalfM at * <;> omega)
      (by omega) (ctx.ret_ok (k := 75) (by decide)) hpb6 hx1_b6 hb6_10 hb6_11 hb6_12
  have hu6_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → u6.getReg r = u5.getReg r := fun r hcs h1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru6 r hnt.1).trans ((hrb6 r h1).trans ((hrb5 r hnt.2.2.2).trans ((hrb4 r hnt.2.2.1).trans ((hrb3 r hnt.2.1).trans ((hrb2 r hnt.1.2.1).trans ((hrb1 r hnt.1.1).trans (hrb0 r hnt.1.1)))))))
  obtain ⟨e1, re1, hpe1, hme1, hx23_e1, hre1⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_body (k := 37) (by decide) rfl (by omega) hpu6) hpu6 (by decide) ((hu6_cs .x23 (by decide) (by decide)).trans hsi5) (by decide)
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ := step_j_ex (regions := regions) (fetch_sub ctx.sl_body (k := 38) (by decide) rfl (by omega) hpe1) hpe1 (pcAt_jl base (by omega) (by decide) (by decide))
  have hmem_u6 : MemOnlyIn u5 sf (m.dEntry c i) (m.dEntry c i + 8 * c.L_u0) :=
    ((MemOnlyIn.of_mem_eq hmb6 _ _).trans hmu6).trans (MemOnlyIn.of_mem_eq (hmf.trans hme1) _ _)
  have hinv_sf : DSInv c m s0 sf := hinv_u5.preserve ctx hmem_u6
    (fun _ h1 h2 => Or.inl (by
      have : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 hi; rw [Nat.succ_mul] at this
      unfold DiagScaleMem.dEntry at *; exact ⟨by omega, by omega⟩))
    (by have : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 hi; rw [Nat.succ_mul] at this
        rcases ctx.hm.hdisj_dscr with h | h <;> [left; right] <;> unfold DiagScaleMem.dEntry at * <;> omega)
    (by have : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 hi; rw [Nat.succ_mul] at this
        rcases ctx.hm.hdisj_dscr with h | h <;> [left; right] <;> unfold DiagScaleMem.dEntry DiagScaleMem.halfMPtr DiagScaleCfg.scratchWords DiagScaleCfg.offRem DiagScaleCfg.offQuot DiagScaleCfg.offNum at * <;> omega)
    (fun r hr => (hrf r).trans ((hre1 r hr.toCS.2.2).trans (hu6_cs r hr.toCS.1 hr.toCS.2.1)))
    (fun r hr => (hrf r).trans ((hre1 r (by rcases hr with rfl | rfl | rfl | rfl <;> decide)).trans (hu6_cs r (by rcases hr with rfl | rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl | rfl <;> decide))))
  have hd_u6 : getU sf (m.dEntry c i) c.L_u0 = diagScaleRef (getU s0 m.h_ptr c.L_r) (getU s0 m.m_ptr c.L_r) c.L_res (getU s0 (m.rflEntry c i) c.L_r) := by
    have hgu_lo : getU sf (m.dEntry c i) c.L_u0 = getU u5 (m.quotPtr c) c.L_u0 :=
      getU_congr_ptr fun w hw => by
        calc rdW sf (m.dEntry c i + 8 * w) = rdW u6 (m.dEntry c i + 8 * w) := by unfold rdW MachineState.getMem; rw [hmf, hme1]
          _ = rdW b6 (m.quotPtr c + 8 * w) := hcopy6 w hw
          _ = rdW u5 (m.quotPtr c + 8 * w) := by unfold rdW MachineState.getMem; rw [hmb6]
    have hsp := getU_split u5 (m.quotPtr c) c.L_u0 (c.L_num - c.L_u0)
    rw [show c.L_u0 + (c.L_num - c.L_u0) = c.L_num by omega] at hsp
    have hlt_u0 : diagScaleRef (getU s0 m.h_ptr c.L_r) (getU s0 m.m_ptr c.L_r) c.L_res (getU s0 (m.rflEntry c i) c.L_r) < 2 ^ (64 * c.L_u0) :=
      lt_of_lt_of_le hfit (Nat.pow_le_pow_right (by decide) (by omega))
    have hhi0 : getU u5 (m.quotPtr c + 8 * c.L_u0) (c.L_num - c.L_u0) = 0 := by
      unfold diagScaleRef at hlt_u0; rw [hquot5] at hsp
      by_contra hnz
      have : 1 * 2 ^ (64 * c.L_u0) ≤ getU u5 (m.quotPtr c + 8 * c.L_u0) (c.L_num - c.L_u0) * 2 ^ (64 * c.L_u0) := Nat.mul_le_mul_right _ (by omega)
      omega
    rw [hgu_lo]; unfold diagScaleRef; rw [← hquot5, hsp, hhi0, Nat.zero_mul, Nat.add_zero]
  have hd_sf : getS sf (m.dEntry c i) c.L_u0 = (diagScaleRef (getU s0 m.h_ptr c.L_r) (getU s0 m.m_ptr c.L_r) c.L_res (getU s0 (m.rflEntry c i) c.L_r) : Int) := by
    have hpow_nn : (0 : Int) ≤ (2 : Int) ^ (64 * c.L_u0 - 1) := by positivity
    refine getS_eq_val_of_getU hLu0 (by omega) (by exact_mod_cast hfit) ?_
    rw [hd_u6, sub_self, Int.zero_emod]
  have hrun := ((((ru4.thenDo (GuardedRunsLe.of_exact ((((((ra0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6))).thenDo ru5).thenDo
    (GuardedRunsLe.of_exact ((((((rb0.thenDo rb1).thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6))).thenDo ru6).thenDo (GuardedRunsLe.of_exact (re1.thenDo rsf))
  exact ⟨sf, hrun.mono (by unfold diagScaleStepCyc; omega) (by unfold diagScaleStepCyc; omega), hpf, hinv_sf, (hrf .x23).trans hx23_e1,
    ((hmem_u4.mono fun _ h => Or.inr (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> unfold DiagScaleMem.prodPtr DiagScaleMem.numPtr DiagScaleCfg.scratchWords DiagScaleCfg.offRem DiagScaleCfg.offQuot DiagScaleCfg.offNum DiagScaleCfg.offHalfM DiagScaleCfg.offProd at * <;> exact ⟨by omega, by omega⟩)).trans
      (MemExcept.of_memOnlyIn hmem_u5 fun _ h1 h2 => Or.inr (by unfold DiagScaleMem.quotPtr DiagScaleMem.remPtr DiagScaleCfg.scratchWords DiagScaleCfg.offRem DiagScaleCfg.offQuot DiagScaleCfg.offNum DiagScaleCfg.offHalfM at *; exact ⟨by omega, by omega⟩))).trans
      (MemExcept.of_memOnlyIn hmem_u6 fun _ h1 h2 => Or.inl ⟨h1, h2⟩),
    hd_sf⟩

/-- **Master Relocatable Spec for `diagScaleCode` (268 instrs):**
Computes `d_tilde[i] = round(2^(64*L_res) * H * R_fl[i] / M)` as signed `L_u0`-limb integers
for every `i < k`, preserving ALL `IsCalleeSaved` and touching ONLY `d_ptr` and `scratch_ptr`. -/
theorem diagScale_spec {regions : MemoryRegions} {image : Image}
    {base ret : Nat} {c : DiagScaleCfg} {m : DiagScaleMem} {s0 : State}
    (hslice : SliceAt image base diagScaleCode) (hc : c.Valid) (hm : m.Ok regions image c)
    (hdesc : m.DescMatches c s0) (hbase : 0x1000 + 4 * (base + diagScaleCode.length) < 2 ^ 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64) (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hM_pos : 0 < getU s0 m.m_ptr c.L_r)
    (hfit : ∀ i < c.k, diagScaleRef (getU s0 m.h_ptr c.L_r) (getU s0 m.m_ptr c.L_r) c.L_res (getU s0 (m.rflEntry c i) c.L_r) < 2 ^ (64 * c.L_u0 - 1)) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (diagScaleTotalCyc c) (diagScaleTotalCyc c) ∧
      sf.pc = pcAt ret ∧ (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      (∀ i < c.k, getS sf (m.dEntry c i) c.L_u0 =
        (diagScaleRef (getU s0 m.h_ptr c.L_r) (getU s0 m.m_ptr c.L_r) c.L_res (getU s0 (m.rflEntry c i) c.L_r) : Int)) := by
  have ctx : DSCtx regions image base c m s0 := ⟨hslice, hc, hm, hdesc, by rw [diagScaleCode_length] at hbase; exact hbase⟩
  have hk := hc.hk_bound
  have hsw : 14 ≤ c.scratchWords := by unfold DiagScaleCfg.scratchWords DiagScaleCfg.offRem DiagScaleCfg.offQuot DiagScaleCfg.offNum DiagScaleCfg.offHalfM; omega
  obtain ⟨p1, rp1, hpp1, hinv1, hsi1⟩ := diagScale_prologue ctx hpc hx10
  let Inv : Nat → State → Prop := fun i u =>
    u.pc = pcAt (base + 38) ∧ DSInv c m s0 u ∧ u.getReg .x23 = BitVec.ofNat 64 i ∧
    ∀ j < i, getS u (m.dEntry c j) c.L_u0 = (diagScaleRef (getU s0 m.h_ptr c.L_r) (getU s0 m.m_ptr c.L_r) c.L_res (getU s0 (m.rflEntry c j) c.L_r) : Int)
  have hstep : ∀ i u, i < c.k → Inv i u →
      ∃ u', GuardedRunsLe regions image u u' (diagScaleStepCyc c) (diagScaleStepCyc c) ∧ MemExcept u u' (m.ModRange c) ∧ Inv (i + 1) u' := by
    intro i u hi ⟨hp_i, hinv_i, hsi_i, hd_i⟩
    obtain ⟨u', ru', hp', hinv', hsi', hmem', hdi'⟩ := diagScale_iter_step ctx hinv_i hM_pos (hfit i hi) hi hp_i hsi_i
    refine ⟨u', ru', hmem'.mono fun _ h => by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; have : (i + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 hi; rw [Nat.succ_mul] at this
        unfold DiagScaleMem.dEntry at *; exact ⟨by omega, by omega⟩
      · exact Or.inr ⟨h1, h2⟩, hp', hinv', hsi', fun j hj => ?_⟩
    by_cases hji : j = i
    · subst hji; exact hdi'
    · have hdisj_jd : m.dEntry c j + 8 * c.L_u0 ≤ m.dEntry c i := by
        unfold DiagScaleMem.dEntry; have : (j + 1) * c.L_u0 ≤ i * c.L_u0 := Nat.mul_le_mul_right c.L_u0 (by omega); rw [Nat.succ_mul] at this; omega
      have hdisj_js : m.dEntry c j + 8 * c.L_u0 ≤ m.scratch_ptr ∨ m.scratch_ptr + 8 * c.scratchWords ≤ m.dEntry c j := by
        have : (j + 1) * c.L_u0 ≤ c.k * c.L_u0 := Nat.mul_le_mul_right c.L_u0 (by omega); rw [Nat.succ_mul] at this
        rcases hm.hdisj_dscr with h | h <;> [left; right] <;> unfold DiagScaleMem.dEntry at * <;> omega
      exact (getS_congr_ptr fun w hw => hmem'.rdW_eq (by have := (hm.dEntry_buf (show j < c.k by omega)).lt_pow64; omega) (by
        rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
        · omega
        · rcases hdisj_js with h' | h' <;> omega)).trans (hd_i j (by omega))
  obtain ⟨p2, rloop, _, hpp2, hinv2, hsi2, hd2⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemExcept a b (m.ModRange c)) (fun u => MemExcept.refl u _) (fun _ _ _ => MemExcept.trans) c.k hstep
      ⟨hpp1, hinv1, hsi1, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have hge : (p2.getReg .x18).toNat ≤ (p2.getReg .x23).toNat := by rw [hsi2, hinv2.hs2, bv64_toNat_eq (by omega)]
  obtain ⟨e0, re0, hpe0, hme0, hre0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_sub ctx.sl_body (k := 0) (by decide) rfl (by omega) hpp2) hpp2 hge (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨e1, re1, hpe1, hme1, hx1_1, hre1⟩ := step_ld_off (i := 0) (fetch_sub ctx.sl_epi (k := 0) (by decide) rfl (by omega) hpe0) hpe0 hm.hscr.toRead (by omega) ((hre0 .x9).trans hinv2.hs1) (by decide) (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hx8_2, hre2⟩ := step_ld_off (i := 1) (fetch_sub ctx.sl_epi (k := 1) (by decide) rfl (by omega) hpe1) hpe1 hm.hscr.toRead (by omega) ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1)) (by decide) (by decide)
  obtain ⟨e3, re3, hpe3, hme3, hx18_3, hre3⟩ := step_ld_off (i := 3) (fetch_sub ctx.sl_epi (k := 2) (by decide) rfl (by omega) hpe2) hpe2 hm.hscr.toRead (by omega) ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1))) (by decide) (by decide)
  obtain ⟨e4, re4, hpe4, hme4, hx19_4, hre4⟩ := step_ld_off (i := 4) (fetch_sub ctx.sl_epi (k := 3) (by decide) rfl (by omega) hpe3) hpe3 hm.hscr.toRead (by omega) ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1)))) (by decide) (by decide)
  obtain ⟨e5, re5, hpe5, hme5, hx20_5, hre5⟩ := step_ld_off (i := 5) (fetch_sub ctx.sl_epi (k := 4) (by decide) rfl (by omega) hpe4) hpe4 hm.hscr.toRead (by omega) ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1))))) (by decide) (by decide)
  obtain ⟨e6, re6, hpe6, hme6, hx21_6, hre6⟩ := step_ld_off (i := 6) (fetch_sub ctx.sl_epi (k := 5) (by decide) rfl (by omega) hpe5) hpe5 hm.hscr.toRead (by omega) ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1)))))) (by decide) (by decide)
  obtain ⟨e7, re7, hpe7, hme7, hx22_7, hre7⟩ := step_ld_off (i := 7) (fetch_sub ctx.sl_epi (k := 6) (by decide) rfl (by omega) hpe6) hpe6 hm.hscr.toRead (by omega) ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1))))))) (by decide) (by decide)
  obtain ⟨e8, re8, hpe8, hme8, hx23_8, hre8⟩ := step_ld_off (i := 8) (fetch_sub ctx.sl_epi (k := 7) (by decide) rfl (by omega) hpe7) hpe7 hm.hscr.toRead (by omega) ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1)))))))) (by decide) (by decide)
  obtain ⟨e9, re9, hpe9, hme9, hx9_9, hre9⟩ := step_ld_off (i := 2) (fetch_sub ctx.sl_epi (k := 8) (by decide) rfl (by omega) hpe8) hpe8 hm.hscr.toRead (by omega) ((hre8 .x9 (by decide)).trans ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hre0 .x9).trans hinv2.hs1))))))))) (by decide) (by decide)
  have hm_e9 : e9.mem = p2.mem := hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans (hme1.trans hme0))))))))
  have he9_ra : e9.getReg .x1 = pcAt ret := by
    rw [hre9 .x1 (by decide), hre8 .x1 (by decide), hre7 .x1 (by decide), hre6 .x1 (by decide), hre5 .x1 (by decide),
        hre4 .x1 (by decide), hre3 .x1 (by decide), hre2 .x1 (by decide), hx1_1]; unfold rdW MachineState.getMem; rw [hme0]; exact hinv2.hsave_ra.trans hra
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ := step_ret_ex (regions := regions) (fetch_sub ctx.sl_epi (k := 9) (by decide) rfl (by omega) hpe9) hpe9 he9_ra hret
  have hm_sf : sf.mem = p2.mem := hmf.trans hm_e9
  have hrun := ((rp1.thenDo rloop).thenDo (GuardedRunsLe.of_exact ((((((((((re0.thenDo re1).thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo re9).thenDo rsf)))
  refine ⟨sf, hrun.mono (by unfold diagScaleTotalCyc; omega) (by unfold diagScaleTotalCyc; omega), hpf, fun r hcs => ?_,
    hinv2.hmod.trans (MemExcept.of_mem_eq hm_sf _),
    fun i hi => (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_sf]).trans (hd2 i hi)⟩
  rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hrf .x1).trans (he9_ra.trans hra.symm)
  · rw [hrf .x8, hre9 .x8 (by decide), hre8 .x8 (by decide), hre7 .x8 (by decide), hre6 .x8 (by decide), hre5 .x8 (by decide), hre4 .x8 (by decide), hre3 .x8 (by decide), hx8_2]; unfold rdW MachineState.getMem; rw [hme1, hme0]; exact hinv2.hsave_s0
  · rw [hrf .x9, hx9_9]; unfold rdW MachineState.getMem; rw [hme8, hme7, hme6, hme5, hme4, hme3, hme2, hme1, hme0]; exact hinv2.hsave_s1
  · rw [hrf .x18, hre9 .x18 (by decide), hre8 .x18 (by decide), hre7 .x18 (by decide), hre6 .x18 (by decide), hre5 .x18 (by decide), hre4 .x18 (by decide), hx18_3]; unfold rdW MachineState.getMem; rw [hme2, hme1, hme0]; exact hinv2.hsave_s2
  · rw [hrf .x19, hre9 .x19 (by decide), hre8 .x19 (by decide), hre7 .x19 (by decide), hre6 .x19 (by decide), hre5 .x19 (by decide), hx19_4]; unfold rdW MachineState.getMem; rw [hme3, hme2, hme1, hme0]; exact hinv2.hsave_s3
  · rw [hrf .x20, hre9 .x20 (by decide), hre8 .x20 (by decide), hre7 .x20 (by decide), hre6 .x20 (by decide), hx20_5]; unfold rdW MachineState.getMem; rw [hme4, hme3, hme2, hme1, hme0]; exact hinv2.hsave_s4
  · rw [hrf .x21, hre9 .x21 (by decide), hre8 .x21 (by decide), hre7 .x21 (by decide), hx21_6]; unfold rdW MachineState.getMem; rw [hme5, hme4, hme3, hme2, hme1, hme0]; exact hinv2.hsave_s5
  · rw [hrf .x22, hre9 .x22 (by decide), hre8 .x22 (by decide), hx22_7]; unfold rdW MachineState.getMem; rw [hme6, hme5, hme4, hme3, hme2, hme1, hme0]; exact hinv2.hsave_s6
  · rw [hrf .x23, hre9 .x23 (by decide), hx23_8]; unfold rdW MachineState.getMem; rw [hme7, hme6, hme5, hme4, hme3, hme2, hme1, hme0]; exact hinv2.hsave_s7
  · exact (hrf .x24).trans ((hre9 .x24 (by decide)).trans ((hre8 .x24 (by decide)).trans ((hre7 .x24 (by decide)).trans ((hre6 .x24 (by decide)).trans ((hre5 .x24 (by decide)).trans ((hre4 .x24 (by decide)).trans ((hre3 .x24 (by decide)).trans ((hre2 .x24 (by decide)).trans ((hre1 .x24 (by decide)).trans ((hre0 .x24).trans (hinv2.hcs_hi .x24 (by decide))))))))))))
  · exact (hrf .x25).trans ((hre9 .x25 (by decide)).trans ((hre8 .x25 (by decide)).trans ((hre7 .x25 (by decide)).trans ((hre6 .x25 (by decide)).trans ((hre5 .x25 (by decide)).trans ((hre4 .x25 (by decide)).trans ((hre3 .x25 (by decide)).trans ((hre2 .x25 (by decide)).trans ((hre1 .x25 (by decide)).trans ((hre0 .x25).trans (hinv2.hcs_hi .x25 (by decide))))))))))))
  · exact (hrf .x26).trans ((hre9 .x26 (by decide)).trans ((hre8 .x26 (by decide)).trans ((hre7 .x26 (by decide)).trans ((hre6 .x26 (by decide)).trans ((hre5 .x26 (by decide)).trans ((hre4 .x26 (by decide)).trans ((hre3 .x26 (by decide)).trans ((hre2 .x26 (by decide)).trans ((hre1 .x26 (by decide)).trans ((hre0 .x26).trans (hinv2.hcs_hi .x26 (by decide))))))))))))
  · exact (hrf .x27).trans ((hre9 .x27 (by decide)).trans ((hre8 .x27 (by decide)).trans ((hre7 .x27 (by decide)).trans ((hre6 .x27 (by decide)).trans ((hre5 .x27 (by decide)).trans ((hre4 .x27 (by decide)).trans ((hre3 .x27 (by decide)).trans ((hre2 .x27 (by decide)).trans ((hre1 .x27 (by decide)).trans ((hre0 .x27).trans (hinv2.hcs_hi .x27 (by decide))))))))))))

end Compressor.Primal
