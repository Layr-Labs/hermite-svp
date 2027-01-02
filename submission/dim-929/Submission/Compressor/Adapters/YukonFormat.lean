import Submission.Compressor.Adapters.JalrWrap
import OutputCapacity
import Submission.Compressor.Primal.Lift

/-!
# Yukon `Challenge.lean` Input Formatter & Output Reader Bridge (`Compressor.Adapters.YukonFormat`)

Provides the relocatable RV64IM bridge between our `CompRound` upper-triangular integer basis `Z`
(`k × k` signed `L_Z`-limb row-major matrix) and Yukon's exact `Challenge.lean` ABI:

1. **Pure `SignedEncoding` ↔ `Compressor.Common.getS` Equivalence:**
   - `decodeSigned_eq_getS`: `HermiteSVP.decodeSigned L (fun j => rdW s (ptr + 8*j)) = getS s ptr L`.
   - `rdW_eq_signedLimb_of_getS`: exact word-for-word uniqueness `rdW s (ptr + 8*w) = signedLimb x w`.
2. **Relocatable RV64IM Formatter (`formatYukonInputCore`, 34 instrs; `formatYukonInputCode`, 35 instrs):**
   - Zero stack, zero scratch buffer, zero `MUL`/`DIV`, 100% relocatable via `SliceAt`.
   - Preserves ALL `IsFullCalleeSaved` (`sp, ra, s0..s11`) AND all 5 input regs (`a0..a4`).
   - Writes word 0 = `k`, sign-extends `Z[i, j]` (`L_Z → L_out`) for `i ≤ j`, and zeroes `i > j`.
   - `formatYukonInputCode := jalrWrapCode formatYukonInputCore` returns cleanly to any
     4-byte-aligned `retPC` via `jalrWrap_spec_memOnlyIn`.
3. **Exact `Challenge.lean` Contract Validation (`formatYukonInput_valid` & Certificate Bridge):**
   - Proves word-for-word equality with `HermiteSVP.dimensionInputWord p Z_basis`, exact
     `HermiteSVP.decodeSigned` recovery, exact `riscvDimensionInitial` buffer agreement,
     and `HermiteSVP.RiscvDimensionInput p Z_basis` (`det ≠ 0` + `EntriesFit`).
   - `formatYukonInput_invokes_certificate`: plugs directly into ANY verified
     `HermiteSVP.RiscvPrefixCertificate` binary as a black-box inner solver.
4. **Zero-Copy Output Bridge (`yukonOutputRead_bridge`):**
   - Proves `HermiteSVP.riscvDimensionOutput p k a b state` is ALREADY bit-for-bit the signed
     `L_v`-limb array expected by `Compressor.Primal.Lift.triBacksubCode`, and converts
     `HermiteShortVector a b Z_basis v` directly into `triBacksub_spec`'s exact upper-triangular
     linear-system precondition (`hsol`) with nonzero integer coefficient vector `z_ex`.
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal

-- =====================================================================
-- Section 1: Exact `SignedEncoding` ↔ `getS` / `rdW` Equivalence
-- =====================================================================

private theorem getS_one_eq_toInt (s : State) (ptr : Nat) :
    getS s ptr 1 = (rdW s ptr).toInt := by
  rw [getS_eq_getU_sub_sign s ptr 1 (by decide), bv64_toInt_eq]
  simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero, getU_succ, getU_zero, Nat.zero_add,
    Nat.pow_zero, Nat.mul_one]
  split_ifs <;> rfl

/-- Exact identity between `HermiteSVP.decodeSigned` and `Compressor.Common.getS`. -/
theorem decodeSigned_eq_getS (s : State) :
    ∀ (L ptr : Nat),
      HermiteSVP.decodeSigned L (fun j => rdW s (ptr + 8 * j)) = getS s ptr L
  | 0, ptr => by
    unfold HermiteSVP.decodeSigned getS
    rw [getU_zero]
    decide
  | 1, ptr => by
    unfold HermiteSVP.decodeSigned
    dsimp only
    rw [Nat.mul_zero, Nat.add_zero, getS_one_eq_toInt]
  | m + 2, ptr => by
    unfold HermiteSVP.decodeSigned
    dsimp only
    rw [Nat.mul_zero, Nat.add_zero]
    have hshift : (fun i => rdW s (ptr + 8 * (i + 1))) = fun i => rdW s ((ptr + 8) + 8 * i) :=
      funext fun i => by congr 1; omega
    rw [hshift, decodeSigned_eq_getS s (m + 1) (ptr + 8)]
    rw [getS_eq_getU_sub_sign s (ptr + 8) (m + 1) (Nat.succ_pos m),
        getS_eq_getU_sub_sign s ptr (m + 2) (Nat.succ_pos (m + 1))]
    have htop : ptr + 8 + 8 * (m + 1 - 1) = ptr + 8 * (m + 2 - 1) := by omega
    have hsplit : getU s ptr (m + 2) =
        (rdW s ptr).toNat + getU s (ptr + 8) (m + 1) * 2 ^ 64 := by
      have h := getU_split_at s ptr (m + 2) 1 (by omega)
      have h1 : getU s ptr 1 = (rdW s ptr).toNat := by
        rw [getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
      rw [Nat.mul_one, show m + 2 - 1 = m + 1 by omega, h1] at h
      exact h
    have hpow : (2 : Int) ^ 64 * (2 : Int) ^ (64 * (m + 1)) = (2 : Int) ^ (64 * (m + 2)) := by
      rw [← pow_add]; congr 1; omega
    rw [htop, hsplit]
    by_cases hs : (rdW s (ptr + 8 * (m + 2 - 1))).toNat < 2 ^ 63
    · simp only [hs, ↓reduceIte, Int.sub_zero]; push_cast; ring
    · simp only [hs, ↓reduceIte]
      rw [mul_sub, hpow, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring

private theorem signedLimb_eq_ofInt_ediv (x : Int) :
    ∀ w : Nat, HermiteSVP.signedLimb x w = BitVec.ofInt 64 (x / (2 : Int) ^ (64 * w))
  | 0 => by
    simp only [HermiteSVP.signedLimb, Nat.mul_zero, pow_zero, Int.ediv_one]
  | k + 1 => rfl

/-- Uniqueness of two's-complement limb representation: if `getS s ptr L = x` (`0 < L`),
then every limb `w < L` equals `HermiteSVP.signedLimb x w` bit-for-bit! -/
theorem rdW_eq_signedLimb_of_getS {s : State} {ptr L : Nat} {x : Int}
    (hL : 0 < L) (hval : getS s ptr L = x) :
    ∀ w < L, rdW s (ptr + 8 * w) = HermiteSVP.signedLimb x w := by
  intro w hw
  rw [signedLimb_eq_ofInt_ediv]
  have hsp1 := getU_split_at s ptr L w (by omega)
  have hsp2 := getU_split_at s (ptr + 8 * w) (L - w) 1 (by omega)
  rw [Nat.mul_one, getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.add_zero,
      Nat.pow_zero, Nat.mul_one, show ptr + 8 * w + 8 = ptr + 8 * (w + 1) by omega,
      show L - w - 1 = L - (w + 1) by omega] at hsp2
  rw [hsp2] at hsp1
  have hgs := getS_eq_getU_sub_sign s ptr L hL
  rw [hval] at hgs
  set u_lo : Nat := getU s ptr w
  set d : Nat := (rdW s (ptr + 8 * w)).toNat
  set u_hi : Nat := getU s (ptr + 8 * (w + 1)) (L - (w + 1))
  set ba : Int := if (rdW s (ptr + 8 * (L - 1))).toNat < 2 ^ 63 then 0 else 1
  have hx_eq : x = (u_lo : Int) + (2 : Int) ^ (64 * w) *
      ((d : Int) + (2 : Int) ^ 64 * ((u_hi : Int) - ba * (2 : Int) ^ (64 * (L - (w + 1))))) := by
    have hba : (if (rdW s (ptr + 8 * (L - 1))).toNat < 2 ^ 63 then (0 : Int) else (2 ^ (64 * L) : Int)) =
        ba * (2 : Int) ^ (64 * L) := by
      dsimp only [ba]; split_ifs <;> ring
    have hpowL : (2 : Int) ^ (64 * L) =
        (2 : Int) ^ (64 * w) * ((2 : Int) ^ 64 * (2 : Int) ^ (64 * (L - (w + 1)))) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hsp1_i : (getU s ptr L : Int) =
        (u_lo : Int) + ((d : Int) + (u_hi : Int) * (2 : Int) ^ 64) * (2 : Int) ^ (64 * w) := by
      exact_mod_cast hsp1
    rw [hgs, hba, hpowL, hsp1_i]
    ring
  have hpw_pos : (0 : Int) < (2 : Int) ^ (64 * w) := by positivity
  have hulo_lt : (u_lo : Int) < (2 : Int) ^ (64 * w) := by exact_mod_cast getU_lt s ptr w
  have hulo_div : (u_lo : Int) / (2 : Int) ^ (64 * w) = 0 :=
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg u_lo) hulo_lt
  have hdiv : x / (2 : Int) ^ (64 * w) =
      (d : Int) + (2 : Int) ^ 64 * ((u_hi : Int) - ba * (2 : Int) ^ (64 * (L - (w + 1)))) := by
    rw [hx_eq, Int.add_mul_ediv_left _ _ hpw_pos.ne', hulo_div, Int.zero_add]
  have hd_lt : (d : Int) < (2 : Int) ^ 64 := by exact_mod_cast (rdW s (ptr + 8 * w)).isLt
  have hmod : (x / (2 : Int) ^ (64 * w)) % ((2 ^ 64 : Nat) : Int) = (d : Int) := by
    rw [hdiv]
    have hcast : ((2 ^ 64 : Nat) : Int) = (2 : Int) ^ 64 := by norm_num
    rw [hcast, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg d) hd_lt]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, hmod]
  exact (Int.toNat_natCast d).symm

/-- Pure algebraic sign-extension preservation for `getS`. -/
private theorem yf_getS_signExt_eq {s s' : State} {dst src L_src L_dst : Nat}
    (hLpos : 0 < L_src) (hle : L_src ≤ L_dst)
    (hlo : ∀ w < L_src, rdW s' (dst + 8 * w) = rdW s (src + 8 * w))
    (hhi : ∀ w, L_src ≤ w → w < L_dst →
      rdW s' (dst + 8 * w) = BitVec.sshiftRight (rdW s (src + 8 * (L_src - 1))) 63) :
    getS s' dst L_dst = getS s src L_src := by
  have ⟨hlo_s, hhi_s⟩ := getS_bounds s src L_src hLpos
  have hpow_le : (2 ^ (64 * L_src - 1) : Int) ≤ (2 ^ (64 * L_dst - 1) : Int) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
  apply getS_eq_val_of_getU (by omega) (by linarith) (by linarith)
  have hsp := getU_split_at s' dst L_dst L_src hle
  have hlo_u : getU s' dst L_src = getU s src L_src := getU_congr_ptr hlo
  rw [hsp, hlo_u, getS_eq_getU_sub_sign s src L_src hLpos]
  have hfill : ∀ m, m ≤ L_dst - L_src →
      getU s' (dst + 8 * L_src) m =
        if (rdW s (src + 8 * (L_src - 1))).toNat < 2 ^ 63 then 0 else 2 ^ (64 * m) - 1 := by
    intro m
    induction m with
    | zero => intro _; rw [getU_zero]; split_ifs <;> rfl
    | succ m ih =>
      intro hm
      rw [getU_succ, ih (by omega)]
      have haddr : dst + 8 * L_src + 8 * m = dst + 8 * (L_src + m) := by omega
      rw [haddr, hhi (L_src + m) (by omega) (by omega), bv64_srai63_toNat]
      by_cases h : (rdW s (src + 8 * (L_src - 1))).toNat < 2 ^ 63
      · simp only [h, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
      · simp only [h, ↓reduceIte]
        have hpow : 2 ^ (64 * (m + 1)) = 2 ^ 64 * 2 ^ (64 * m) := by
          rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
        have hp1 : 1 ≤ 2 ^ (64 * m) := Nat.one_le_two_pow
        have hp2 : 1 ≤ 2 ^ 64 := by decide
        have hp3 : 1 ≤ 2 ^ 64 * 2 ^ (64 * m) := Nat.mul_pos hp2 hp1
        rw [hpow]; zify [hp1, hp2, hp3]; ring
  rw [hfill (L_dst - L_src) le_rfl]
  by_cases h : (rdW s (src + 8 * (L_src - 1))).toNat < 2 ^ 63
  · simp only [h, ↓reduceIte, Nat.zero_mul, Nat.add_zero, Int.sub_zero, Int.sub_self, Int.zero_emod]
  · simp only [h, ↓reduceIte]
    have hpow : 2 ^ (64 * (L_dst - L_src)) * 2 ^ (64 * L_src) = 2 ^ (64 * L_dst) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hp1 : 1 ≤ 2 ^ (64 * (L_dst - L_src)) := Nat.one_le_two_pow
    have hdiff : ((getU s src L_src + (2 ^ (64 * (L_dst - L_src)) - 1) * 2 ^ (64 * L_src) : Nat) : Int) -
        ((getU s src L_src : Int) - (2 ^ (64 * L_src) : Int)) = (2 ^ (64 * L_dst) : Int) := by
      have hpow_i : ((2 ^ (64 * (L_dst - L_src)) : Nat) : Int) * (2 ^ (64 * L_src) : Int) =
          (2 ^ (64 * L_dst) : Int) := by exact_mod_cast hpow
      zify [hp1]; linarith
    rw [hdiff, Int.emod_self]

-- =====================================================================
-- Section 2: Relocatable `formatYukonInputCore` (34 instrs) & `formatYukonInputCode` (35 instrs)
-- =====================================================================

/-- Byte address of entry `(i, j)` in a Yukon input buffer starting at `out_ptr`. -/
abbrev yukonOutEntry (out_ptr k L_out i j : Nat) : Nat :=
  out_ptr + 8 * (1 + (i * k + j) * L_out)

/-- Byte address of entry `(i, j)` in a row-major `CompRound` `Z` matrix starting at `z_ptr`. -/
abbrev yukonZEntry (z_ptr k L_Z i j : Nat) : Nat :=
  z_ptr + 8 * ((i * k + j) * L_Z)

/-- Registers untouched by `formatYukonInputCore`: everything except the 7 caller-saved
scratch regs `{x5, x6, x7, x15, x16, x17, x28}` (strictly includes `IsFullCalleeSaved` + `a0..a4`). -/
def YukonFmtPreserved (r : Reg) : Prop :=
  r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x28

instance instDecYukonFmtPreserved (r : Reg) : Decidable (YukonFmtPreserved r) := by
  unfold YukonFmtPreserved; infer_instance

theorem yukonFmtPreserved_of_full {r : Reg} (h : IsFullCalleeSaved r) : YukonFmtPreserved r := by
  rcases h with rfl | hcs
  · decide
  · rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide

/-- Relocatable fall-through RV64IM Yukon input formatter (34 instrs, zero stack, zero scratch):
- `x10 (a0) = out_ptr`, `x11 (a1) = z_ptr`, `x12 (a2) = k`, `x13 (a3) = L_Z`, `x14 (a4) = L_out`.
- Writes `out_ptr[0] := k`; for `0 ≤ i, j < k`: sign-extends `Z[i, j]` (`L_Z → L_out`) if `i ≤ j`,
  writes `L_out` zero words if `i > j`.
- Preserves ALL `IsFullCalleeSaved` (`sp, ra, s0..s11`) and all 5 argument registers `a0..a4`. -/
def formatYukonInputCore : List Instruction :=
  [ .base (.SD   .x10 .x12 (0 : BitVec 12))          -- 0:  out_ptr[0] = k
  , .base (.ADDI .x15 .x10 (8 : BitVec 12))          -- 1:  dst_cur = out_ptr + 8
  , .base (.ADDI .x16 .x11 (0 : BitVec 12))          -- 2:  src_cur = z_ptr
  , .base (.SLLI .x17 .x13 (3#6))                    -- 3:  entry_bytes_z = 8 * L_Z
  , .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 4:  i = 0
  , .base (.BGEU .x5  .x12 (relBranchOff 5 34))      -- 5:  if i >= k goto done (34)
  , .base (.ADDI .x6  .x0  (0 : BitVec 12))          -- 6:  j = 0
  , .base (.BGEU .x6  .x12 (relBranchOff 7 32))      -- 7:  if j >= k goto next_i (32)
  , .base (.BLTU .x6  .x5  (relBranchOff 8 23))      -- 8:  if j < i goto zero_case (23)
  , .base (.ADDI .x7  .x0  (0 : BitVec 12))          -- 9:  w = 0
  , .base (.BGEU .x7  .x13 (relBranchOff 10 17))     -- 10: if w >= L_Z goto sext_init (17)
  , .base (.LD   .x28 .x16 (0 : BitVec 12))          -- 11: val = *src_cur
  , .base (.SD   .x15 .x28 (0 : BitVec 12))          -- 12: *dst_cur = val
  , .base (.ADDI .x16 .x16 (8 : BitVec 12))          -- 13: src_cur += 8
  , .base (.ADDI .x15 .x15 (8 : BitVec 12))          -- 14: dst_cur += 8
  , .base (.ADDI .x7  .x7  (1 : BitVec 12))          -- 15: w++
  , .base (.JAL  .x0  (relJalOff 16 10))             -- 16: goto copy_loop (10)
  , .base (.SRAI .x28 .x28 (63#6))                   -- 17: fill = val >>s 63
  , .base (.BGEU .x7  .x14 (relBranchOff 18 30))     -- 18: if w >= L_out goto next_j (30)
  , .base (.SD   .x15 .x28 (0 : BitVec 12))          -- 19: *dst_cur = fill
  , .base (.ADDI .x15 .x15 (8 : BitVec 12))          -- 20: dst_cur += 8
  , .base (.ADDI .x7  .x7  (1 : BitVec 12))          -- 21: w++
  , .base (.JAL  .x0  (relJalOff 22 18))             -- 22: goto sext_loop (18)
  , .base (.ADD  .x16 .x16 .x17)                     -- 23: zero_case: src_cur += 8 * L_Z
  , .base (.ADDI .x7  .x0  (0 : BitVec 12))          -- 24: w = 0
  , .base (.BGEU .x7  .x14 (relBranchOff 25 30))     -- 25: if w >= L_out goto next_j (30)
  , .base (.SD   .x15 .x0  (0 : BitVec 12))          -- 26: *dst_cur = 0
  , .base (.ADDI .x15 .x15 (8 : BitVec 12))          -- 27: dst_cur += 8
  , .base (.ADDI .x7  .x7  (1 : BitVec 12))          -- 28: w++
  , .base (.JAL  .x0  (relJalOff 29 25))             -- 29: goto zero_loop (25)
  , .base (.ADDI .x6  .x6  (1 : BitVec 12))          -- 30: next_j: j++
  , .base (.JAL  .x0  (relJalOff 31 7))              -- 31: goto j_loop (7)
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 32: next_i: i++
  , .base (.JAL  .x0  (relJalOff 33 5))              -- 33: goto i_loop (5)
  ]

/-- Callable `JALR x0, ra, 0` Yukon input formatter (`jalrWrapCode formatYukonInputCore`, 35 instrs). -/
def formatYukonInputCode : List Instruction :=
  jalrWrapCode formatYukonInputCore

/-- Explicit alias for the `JALR`-wrapped formatter. -/
abbrev formatYukonInputJalrCode : List Instruction :=
  formatYukonInputCode

theorem formatYukonInputCore_length : formatYukonInputCore.length = 34 := rfl
theorem formatYukonInputCode_length : formatYukonInputCode.length = 35 := rfl

theorem formatYukonInputCore_encodable : formatYukonInputCore.all isEncodable = true := by decide
theorem formatYukonInputCode_encodable : formatYukonInputCode.all isEncodable = true :=
  jalrWrapCode_encodable formatYukonInputCore_encodable

theorem formatYukonInputCore_preservesSp : codePreservesSp formatYukonInputCore = true := by decide
theorem formatYukonInputCode_preservesSp : codePreservesSp formatYukonInputCode = true :=
  jalrWrapCode_preservesSp formatYukonInputCore_preservesSp

/-- Per-entry step/cycle upper bound (`8 + 2 * L_Z + 5 * L_out`). -/
def formatYukonEntryCyc (L_Z L_out : Nat) : Nat :=
  8 + 2 * L_Z + 5 * L_out

/-- Per-row step/cycle upper bound. -/
def formatYukonRowCyc (k L_Z L_out : Nat) : Nat :=
  5 + k * formatYukonEntryCyc L_Z L_out

/-- Total step/cycle upper bound for fall-through `formatYukonInputCore`. -/
def formatYukonCoreCyc (k L_Z L_out : Nat) : Nat :=
  6 + k * formatYukonRowCyc k L_Z L_out

/-- Total step/cycle upper bound for `JALR`-wrapped `formatYukonInputCode`. -/
def formatYukonInputCyc (k L_Z L_out : Nat) : Nat :=
  formatYukonCoreCyc k L_Z L_out + 1

-- =====================================================================
-- Section 3: Modular RV64IM Proofs (`copy`, `sext`, `zero`, `entry`, `row`, `core`, `jalr`)
-- =====================================================================

private theorem yf_copy_loop {regions : MemoryRegions} {image : Image}
    {base dst src L_Z L_out : Nat} {s0 st : State}
    (hslice : SliceAt image base formatYukonInputCore)
    (hdst : BufOk regions image dst L_out true)
    (hsrc : BufOk regions image src L_Z false)
    (hdisj : dst + 8 * L_out ≤ src ∨ src + 8 * L_Z ≤ dst)
    (hLZ_pos : 1 ≤ L_Z) (hle : L_Z ≤ L_out) (hLout : L_out < 2 ^ 20)
    (hsrc_eq : ∀ w < L_Z, rdW st (src + 8 * w) = rdW s0 (src + 8 * w))
    (hpc : st.pc = pcAt (base + 10))
    (hx7 : st.getReg .x7 = BitVec.ofNat 64 0)
    (hx13 : st.getReg .x13 = BitVec.ofNat 64 L_Z)
    (hx15 : st.getReg .x15 = BitVec.ofNat 64 dst)
    (hx16 : st.getReg .x16 = BitVec.ofNat 64 src) :
    ∃ sf : State,
      GuardedRunsLe regions image st sf (7 * L_Z) (7 * L_Z) ∧
      MemOnlyIn st sf dst (dst + 8 * L_out) ∧
      sf.pc = pcAt (base + 10) ∧
      sf.getReg .x7 = BitVec.ofNat 64 L_Z ∧
      sf.getReg .x15 = BitVec.ofNat 64 (dst + 8 * L_Z) ∧
      sf.getReg .x16 = BitVec.ofNat 64 (src + 8 * L_Z) ∧
      sf.getReg .x28 = rdW s0 (src + 8 * (L_Z - 1)) ∧
      (∀ r, r ≠ .x7 → r ≠ .x15 → r ≠ .x16 → r ≠ .x28 → sf.getReg r = st.getReg r) ∧
      (∀ w < L_Z, rdW sf (dst + 8 * w) = rdW s0 (src + 8 * w)) := by
  let Inv : Nat → State → Prop := fun w u =>
    u.pc = pcAt (base + 10) ∧
    u.getReg .x7 = BitVec.ofNat 64 w ∧
    u.getReg .x15 = BitVec.ofNat 64 (dst + 8 * w) ∧
    u.getReg .x16 = BitVec.ofNat 64 (src + 8 * w) ∧
    (∀ r, r ≠ .x7 → r ≠ .x15 → r ≠ .x16 → r ≠ .x28 → u.getReg r = st.getReg r) ∧
    (∀ t < w, rdW u (dst + 8 * t) = rdW s0 (src + 8 * t)) ∧
    (∀ t < L_Z, rdW u (src + 8 * t) = rdW s0 (src + 8 * t)) ∧
    (0 < w → u.getReg .x28 = rdW s0 (src + 8 * (w - 1)))
  have hstep : ∀ w u, w < L_Z → Inv w u →
      ∃ u', GuardedRunsLe regions image u u' 7 7 ∧
        MemOnlyIn u u' dst (dst + 8 * L_out) ∧ Inv (w + 1) u' := by
    intro w u hw ⟨hpc_w, hx7_w, hx15_w, hx16_w, hreg_w, hdone_w, hsrc_w, _⟩
    have hx13_w : u.getReg .x13 = BitVec.ofNat 64 L_Z :=
      (hreg_w .x13 (by decide) (by decide) (by decide) (by decide)).trans hx13
    have hlt : (u.getReg .x7).toNat < (u.getReg .x13).toNat := by
      rw [hx7_w, hx13_w, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hw
    obtain ⟨t1, r1, hp1, hm1, hr1⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc_w) hpc_w hlt
    have hsrc_addr : t1.getReg .x16 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (src + 8 * w) := by
      rw [sext12_zero, BitVec.add_zero, hr1 .x16, hx16_w]
    obtain ⟨t2, r2, hp2, hm2, hx28_2, hr2⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hp1)
        hp1 hsrc hw hsrc_addr (by decide)
    have hdst_addr : t2.getReg .x15 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * w) := by
      rw [sext12_zero, BitVec.add_zero, hr2 .x15 (by decide), hr1 .x15, hx15_w]
    obtain ⟨t3, r3, hp3, hwr3, hfr3, hr3⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hp2)
        hp2 hdst (by omega) hdst_addr
    obtain ⟨t4, r4, hp4, hm4, hx16_4, hr4⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hp3)
        hp3 (by decide) ((hr3 .x16).trans ((hr2 .x16 (by decide)).trans ((hr1 .x16).trans hx16_w))) (by decide)
    obtain ⟨t5, r5, hp5, hm5, hx15_5, hr5⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hp4)
        hp4 (by decide) ((hr4 .x15 (by decide)).trans ((hr3 .x15).trans ((hr2 .x15 (by decide)).trans ((hr1 .x15).trans hx15_w)))) (by decide)
    obtain ⟨t6, r6, hp6, hm6, hx7_6, hr6⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hp5)
        hp5 (by decide) ((hr5 .x7 (by decide)).trans ((hr4 .x7 (by decide)).trans ((hr3 .x7).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7_w))))) (by decide)
    obtain ⟨t7, r7, hp7, hm7, hr7⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hp6)
        hp6 (pcAt_jl base (by omega) (by decide) (by decide))
    have hval_eq : t2.getReg .x28 = rdW s0 (src + 8 * w) := by
      rw [hx28_2]; unfold rdW MachineState.getMem; rw [hm1]; exact hsrc_w w hw
    have hm_post : t7.mem = t3.mem := hm7.trans (hm6.trans (hm5.trans hm4))
    have hm_pre : t2.mem = u.mem := hm2.trans hm1
    have hmem : MemOnlyIn u t7 dst (dst + 8 * L_out) := fun a ha hd => by
      rw [show rdW t7 a = rdW t3 a by unfold rdW MachineState.getMem; rw [hm_post]]
      rw [hfr3 a ha (by omega)]
      unfold rdW MachineState.getMem; rw [hm_pre]
    refine ⟨t7, GuardedRunsLe.of_exact ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7),
      hmem, hp7, (hr7 .x7).trans hx7_6,
      by rw [hr7 .x15, hr6 .x15 (by decide), hx15_5, show dst + 8 * w + 8 = dst + 8 * (w + 1) by omega],
      by rw [hr7 .x16, hr6 .x16 (by decide), hr5 .x16 (by decide), hx16_4, show src + 8 * w + 8 = src + 8 * (w + 1) by omega],
      fun r h7 h15 h16 h28 => (hr7 r).trans ((hr6 r h7).trans ((hr5 r h15).trans ((hr4 r h16).trans
        ((hr3 r).trans ((hr2 r h28).trans ((hr1 r).trans (hreg_w r h7 h15 h16 h28))))))),
      fun t ht => ?_, fun t ht => ?_, fun _ => ?_⟩
    · rw [show rdW t7 (dst + 8 * t) = rdW t3 (dst + 8 * t) by unfold rdW MachineState.getMem; rw [hm_post]]
      by_cases htw : t = w
      · subst htw; rw [hwr3, hval_eq]
      · rw [hfr3 _ (by have := hdst.lt_pow64; omega) (by omega)]
        rw [show rdW t2 (dst + 8 * t) = rdW u (dst + 8 * t) by unfold rdW MachineState.getMem; rw [hm_pre]]
        exact hdone_w t (by omega)
    · rw [show rdW t7 (src + 8 * t) = rdW t3 (src + 8 * t) by unfold rdW MachineState.getMem; rw [hm_post]]
      have hne : src + 8 * t ≠ dst + 8 * w := by rcases hdisj with h | h <;> omega
      rw [hfr3 _ (by have := hsrc.lt_pow64; omega) hne]
      rw [show rdW t2 (src + 8 * t) = rdW u (src + 8 * t) by unfold rdW MachineState.getMem; rw [hm_pre]]
      exact hsrc_w t ht
    · rw [hr7 .x28, hr6 .x28 (by decide), hr5 .x28 (by decide), hr4 .x28 (by decide), hr3 .x28, hval_eq, Nat.add_sub_cancel]
  have h0 : Inv 0 st := ⟨hpc, hx7, by rw [Nat.mul_zero, Nat.add_zero]; exact hx15,
    by rw [Nat.mul_zero, Nat.add_zero]; exact hx16, fun _ _ _ _ _ => rfl,
    fun _ ht => absurd ht (Nat.not_lt_zero _), hsrc_eq, fun h => absurd h (Nat.lt_irrefl 0)⟩
  obtain ⟨sf, rloop, hmem, hpcf, hx7f, hx15f, hx16f, hregf, hdonef, _, hx28f⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b dst (dst + 8 * L_out))
      (fun u => MemOnlyIn.refl u _ _) (fun _ _ _ => MemOnlyIn.trans) L_Z hstep h0
  exact ⟨sf, rloop.mono (by omega) (by omega), hmem, hpcf, hx7f, hx15f, hx16f, hx28f (by omega), hregf, hdonef⟩

private theorem yf_sext_loop {regions : MemoryRegions} {image : Image}
    {base dst L_Z L_out : Nat} {st : State} {fill : BitVec 64}
    (hslice : SliceAt image base formatYukonInputCore)
    (hdst : BufOk regions image dst L_out true)
    (hle : L_Z ≤ L_out) (hLout : L_out < 2 ^ 20)
    (hpc : st.pc = pcAt (base + 18))
    (hx7 : st.getReg .x7 = BitVec.ofNat 64 L_Z)
    (hx14 : st.getReg .x14 = BitVec.ofNat 64 L_out)
    (hx15 : st.getReg .x15 = BitVec.ofNat 64 (dst + 8 * L_Z))
    (hx28 : st.getReg .x28 = fill) :
    ∃ sf : State,
      GuardedRunsLe regions image st sf (5 * (L_out - L_Z)) (5 * (L_out - L_Z)) ∧
      MemOnlyIn st sf (dst + 8 * L_Z) (dst + 8 * L_out) ∧
      sf.pc = pcAt (base + 18) ∧
      sf.getReg .x7 = BitVec.ofNat 64 L_out ∧
      sf.getReg .x15 = BitVec.ofNat 64 (dst + 8 * L_out) ∧
      (∀ r, r ≠ .x7 → r ≠ .x15 → sf.getReg r = st.getReg r) ∧
      (∀ w, L_Z ≤ w → w < L_out → rdW sf (dst + 8 * w) = fill) := by
  let Inv : Nat → State → Prop := fun d u =>
    u.pc = pcAt (base + 18) ∧
    u.getReg .x7 = BitVec.ofNat 64 (L_Z + d) ∧
    u.getReg .x15 = BitVec.ofNat 64 (dst + 8 * (L_Z + d)) ∧
    (∀ r, r ≠ .x7 → r ≠ .x15 → u.getReg r = st.getReg r) ∧
    (∀ w, L_Z ≤ w → w < L_Z + d → rdW u (dst + 8 * w) = fill)
  have hstep : ∀ d u, d < L_out - L_Z → Inv d u →
      ∃ u', GuardedRunsLe regions image u u' 5 5 ∧
        MemOnlyIn u u' (dst + 8 * L_Z) (dst + 8 * L_out) ∧ Inv (d + 1) u' := by
    intro d u hd ⟨hpc_d, hx7_d, hx15_d, hreg_d, hfill_d⟩
    have hx14_d : u.getReg .x14 = BitVec.ofNat 64 L_out :=
      (hreg_d .x14 (by decide) (by decide)).trans hx14
    have hlt : (u.getReg .x7).toNat < (u.getReg .x14).toNat := by
      rw [hx7_d, hx14_d, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
    obtain ⟨t1, r1, hp1, hm1, hr1⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpc_d) hpc_d hlt
    have haddr : t1.getReg .x15 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * (L_Z + d)) := by
      rw [sext12_zero, BitVec.add_zero, hr1 .x15, hx15_d]
    obtain ⟨t2, r2, hp2, hwr2, hfr2, hr2⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hp1)
        hp1 hdst (by omega) haddr
    obtain ⟨t3, r3, hp3, hm3, hx15_3, hr3⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hp2)
        hp2 (by decide) ((hr2 .x15).trans ((hr1 .x15).trans hx15_d)) (by decide)
    obtain ⟨t4, r4, hp4, hm4, hx7_4, hr4⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hp3)
        hp3 (by decide) ((hr3 .x7 (by decide)).trans ((hr2 .x7).trans ((hr1 .x7).trans hx7_d))) (by decide)
    obtain ⟨t5, r5, hp5, hm5, hr5⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hp4)
        hp4 (pcAt_jl base (by omega) (by decide) (by decide))
    have hm_post : t5.mem = t2.mem := hm5.trans (hm4.trans hm3)
    have hmem : MemOnlyIn u t5 (dst + 8 * L_Z) (dst + 8 * L_out) := fun a ha hdisj => by
      rw [show rdW t5 a = rdW t2 a by unfold rdW MachineState.getMem; rw [hm_post]]
      rw [hfr2 a ha (by omega)]
      unfold rdW MachineState.getMem; rw [hm1]
    refine ⟨t5, GuardedRunsLe.of_exact ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5),
      hmem, hp5, by rw [hr5 .x7, hx7_4, Nat.add_assoc],
      by rw [hr5 .x15, hr4 .x15 (by decide), hx15_3, show dst + 8 * (L_Z + d) + 8 = dst + 8 * (L_Z + (d + 1)) by omega],
      fun r h7 h15 => (hr5 r).trans ((hr4 r h7).trans ((hr3 r h15).trans ((hr2 r).trans ((hr1 r).trans (hreg_d r h7 h15))))),
      fun w hw1 hw2 => ?_⟩
    rw [show rdW t5 (dst + 8 * w) = rdW t2 (dst + 8 * w) by unfold rdW MachineState.getMem; rw [hm_post]]
    by_cases hweq : w = L_Z + d
    · subst hweq; rw [hwr2, hr1 .x28, hreg_d .x28 (by decide) (by decide), hx28]
    · rw [hfr2 _ (by have := hdst.lt_pow64; omega) (by omega)]
      rw [show rdW t1 (dst + 8 * w) = rdW u (dst + 8 * w) by unfold rdW MachineState.getMem; rw [hm1]]
      exact hfill_d w hw1 (by omega)
  have h0 : Inv 0 st := ⟨hpc, by rw [Nat.add_zero]; exact hx7, by rw [Nat.add_zero]; exact hx15,
    fun _ _ _ => rfl, fun _ h1 h2 => by omega⟩
  obtain ⟨sf, rloop, hmem, hpcf, hx7f, hx15f, hregf, hfillf⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b (dst + 8 * L_Z) (dst + 8 * L_out))
      (fun u => MemOnlyIn.refl u _ _) (fun _ _ _ => MemOnlyIn.trans) (L_out - L_Z) hstep h0
  rw [show L_Z + (L_out - L_Z) = L_out by omega] at hx7f hx15f hfillf
  exact ⟨sf, rloop.mono (by omega) (by omega), hmem, hpcf, hx7f, hx15f, hregf, hfillf⟩

private theorem yf_zero_loop {regions : MemoryRegions} {image : Image}
    {base dst L_out : Nat} {st : State}
    (hslice : SliceAt image base formatYukonInputCore)
    (hdst : BufOk regions image dst L_out true) (hLout : L_out < 2 ^ 20)
    (hpc : st.pc = pcAt (base + 25))
    (hx7 : st.getReg .x7 = BitVec.ofNat 64 0)
    (hx14 : st.getReg .x14 = BitVec.ofNat 64 L_out)
    (hx15 : st.getReg .x15 = BitVec.ofNat 64 dst) :
    ∃ sf : State,
      GuardedRunsLe regions image st sf (5 * L_out) (5 * L_out) ∧
      MemOnlyIn st sf dst (dst + 8 * L_out) ∧
      sf.pc = pcAt (base + 25) ∧
      sf.getReg .x7 = BitVec.ofNat 64 L_out ∧
      sf.getReg .x15 = BitVec.ofNat 64 (dst + 8 * L_out) ∧
      (∀ r, r ≠ .x7 → r ≠ .x15 → sf.getReg r = st.getReg r) ∧
      (∀ w < L_out, rdW sf (dst + 8 * w) = 0#64) := by
  let Inv : Nat → State → Prop := fun w u =>
    u.pc = pcAt (base + 25) ∧
    u.getReg .x7 = BitVec.ofNat 64 w ∧
    u.getReg .x15 = BitVec.ofNat 64 (dst + 8 * w) ∧
    (∀ r, r ≠ .x7 → r ≠ .x15 → u.getReg r = st.getReg r) ∧
    (∀ t < w, rdW u (dst + 8 * t) = 0#64)
  have hstep : ∀ w u, w < L_out → Inv w u →
      ∃ u', GuardedRunsLe regions image u u' 5 5 ∧
        MemOnlyIn u u' dst (dst + 8 * L_out) ∧ Inv (w + 1) u' := by
    intro w u hw ⟨hpc_w, hx7_w, hx15_w, hreg_w, hz_w⟩
    have hx14_w : u.getReg .x14 = BitVec.ofNat 64 L_out :=
      (hreg_w .x14 (by decide) (by decide)).trans hx14
    have hlt : (u.getReg .x7).toNat < (u.getReg .x14).toNat := by
      rw [hx7_w, hx14_w, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hw
    obtain ⟨t1, r1, hp1, hm1, hr1⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hpc_w) hpc_w hlt
    have haddr : t1.getReg .x15 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * w) := by
      rw [sext12_zero, BitVec.add_zero, hr1 .x15, hx15_w]
    obtain ⟨t2, r2, hp2, hwr2, hfr2, hr2⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hp1)
        hp1 hdst hw haddr
    obtain ⟨t3, r3, hp3, hm3, hx15_3, hr3⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hp2)
        hp2 (by decide) ((hr2 .x15).trans ((hr1 .x15).trans hx15_w)) (by decide)
    obtain ⟨t4, r4, hp4, hm4, hx7_4, hr4⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) hp3)
        hp3 (by decide) ((hr3 .x7 (by decide)).trans ((hr2 .x7).trans ((hr1 .x7).trans hx7_w))) (by decide)
    obtain ⟨t5, r5, hp5, hm5, hr5⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by decide) hp4)
        hp4 (pcAt_jl base (by omega) (by decide) (by decide))
    have hm_post : t5.mem = t2.mem := hm5.trans (hm4.trans hm3)
    have hmem : MemOnlyIn u t5 dst (dst + 8 * L_out) := fun a ha hdisj => by
      rw [show rdW t5 a = rdW t2 a by unfold rdW MachineState.getMem; rw [hm_post]]
      rw [hfr2 a ha (by omega)]
      unfold rdW MachineState.getMem; rw [hm1]
    refine ⟨t5, GuardedRunsLe.of_exact ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5),
      hmem, hp5, (hr5 .x7).trans hx7_4,
      by rw [hr5 .x15, hr4 .x15 (by decide), hx15_3, show dst + 8 * w + 8 = dst + 8 * (w + 1) by omega],
      fun r h7 h15 => (hr5 r).trans ((hr4 r h7).trans ((hr3 r h15).trans ((hr2 r).trans ((hr1 r).trans (hreg_w r h7 h15))))),
      fun t ht => ?_⟩
    rw [show rdW t5 (dst + 8 * t) = rdW t2 (dst + 8 * t) by unfold rdW MachineState.getMem; rw [hm_post]]
    by_cases htw : t = w
    · subst htw; rw [hwr2, getReg_x0]
    · rw [hfr2 _ (by have := hdst.lt_pow64; omega) (by omega)]
      rw [show rdW t1 (dst + 8 * t) = rdW u (dst + 8 * t) by unfold rdW MachineState.getMem; rw [hm1]]
      exact hz_w t (by omega)
  have h0 : Inv 0 st := ⟨hpc, hx7, by rw [Nat.mul_zero, Nat.add_zero]; exact hx15,
    fun _ _ _ => rfl, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
  obtain ⟨sf, rloop, hmem, hpcf, hx7f, hx15f, hregf, hzf⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b dst (dst + 8 * L_out))
      (fun u => MemOnlyIn.refl u _ _) (fun _ _ _ => MemOnlyIn.trans) L_out hstep h0
  exact ⟨sf, rloop.mono (by omega) (by omega), hmem, hpcf, hx7f, hx15f, hregf, hzf⟩

private theorem yf_entry_upper {regions : MemoryRegions} {image : Image}
    {base out_ptr z_ptr k L_Z L_out i j : Nat} {s0 st a0 : State}
    (hslice : SliceAt image base formatYukonInputCore)
    (hout_ij : BufOk regions image (yukonOutEntry out_ptr k L_out i j) L_out true)
    (hz_ij : BufOk regions image (yukonZEntry z_ptr k L_Z i j) L_Z false)
    (hdisj : out_ptr + 8 * (1 + k * k * L_out) ≤ z_ptr ∨ z_ptr + 8 * (k * k * L_Z) ≤ out_ptr)
    (hdisj_ij : yukonOutEntry out_ptr k L_out i j + 8 * L_out ≤ yukonZEntry z_ptr k L_Z i j ∨
      yukonZEntry z_ptr k L_Z i j + 8 * L_Z ≤ yukonOutEntry out_ptr k L_out i j)
    (hk : k ≤ 2 ^ 16) (hLZ_pos : 1 ≤ L_Z) (hle : L_Z ≤ L_out) (hLout : L_out < 2 ^ 20)
    (hi : i < k) (hj : j < k) (hle_ij : i ≤ j)
    (hmem_s0 : MemOnlyIn s0 st out_ptr (out_ptr + 8 * (1 + k * k * L_out)))
    (hreg_p : ∀ r, YukonFmtPreserved r → st.getReg r = s0.getReg r)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 L_Z)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 L_out)
    (hx5 : st.getReg .x5 = BitVec.ofNat 64 i)
    (hx6 : st.getReg .x6 = BitVec.ofNat 64 j)
    (hx15 : st.getReg .x15 = BitVec.ofNat 64 (yukonOutEntry out_ptr k L_out i j))
    (hx16 : st.getReg .x16 = BitVec.ofNat 64 (yukonZEntry z_ptr k L_Z i j))
    (hx17 : st.getReg .x17 = BitVec.ofNat 64 (8 * L_Z))
    (ra0 : GuardedRuns regions image st a0 1 1) (hpa0 : a0.pc = pcAt (base + 8))
    (hma0 : a0.mem = st.mem) (hra0 : ∀ r, a0.getReg r = st.getReg r) :
    ∃ sf : State,
      GuardedRunsLe regions image st sf (formatYukonEntryCyc L_Z L_out) (formatYukonEntryCyc L_Z L_out) ∧
      MemOnlyIn st sf (yukonOutEntry out_ptr k L_out i j) (yukonOutEntry out_ptr k L_out i j + 8 * L_out) ∧
      sf.pc = pcAt (base + 7) ∧
      sf.getReg .x5 = BitVec.ofNat 64 i ∧
      sf.getReg .x6 = BitVec.ofNat 64 (j + 1) ∧
      sf.getReg .x15 = BitVec.ofNat 64 (yukonOutEntry out_ptr k L_out i (j + 1)) ∧
      sf.getReg .x16 = BitVec.ofNat 64 (yukonZEntry z_ptr k L_Z i (j + 1)) ∧
      sf.getReg .x17 = BitVec.ofNat 64 (8 * L_Z) ∧
      (∀ r, YukonFmtPreserved r → sf.getReg r = s0.getReg r) ∧
      getS sf (yukonOutEntry out_ptr k L_out i j) L_out = getS s0 (yukonZEntry z_ptr k L_Z i j) L_Z := by
  have hij_kk : i * k + j + 1 ≤ k * k := by
    have h1 : (i + 1) * k ≤ k * k := Nat.mul_le_mul_right k hi
    rw [Nat.succ_mul] at h1; omega
  have hdst_next : yukonOutEntry out_ptr k L_out i j + 8 * L_out = yukonOutEntry out_ptr k L_out i (j + 1) := by
    unfold yukonOutEntry; ring
  have hsrc_next : yukonZEntry z_ptr k L_Z i j + 8 * L_Z = yukonZEntry z_ptr k L_Z i (j + 1) := by
    unfold yukonZEntry; ring
  have hge_ji : (a0.getReg .x5).toNat ≤ (a0.getReg .x6).toNat := by
    rw [hra0 .x5, hra0 .x6, hx5, hx6, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hle_ij
  obtain ⟨a1, ra1, hpa1, hma1, hra1⟩ :=
    step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpa0) hpa0 hge_ji
  obtain ⟨a2, ra2, hpa2, hma2, hx7_a2, hra2⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpa1) hpa1 (by decide)
  rw [sext12_zero] at hx7_a2
  have hma2_tot : a2.mem = st.mem := hma2.trans (hma1.trans hma0)
  have hsrc_a2 : ∀ w < L_Z, rdW a2 (yukonZEntry z_ptr k L_Z i j + 8 * w) =
      rdW s0 (yukonZEntry z_ptr k L_Z i j + 8 * w) := fun w hw => by
    rw [show rdW a2 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hma2_tot]]
    have h2 : (i * k + j) * L_Z + L_Z ≤ k * k * L_Z := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right L_Z hij_kk
    exact hmem_s0.rdW_eq (by have := hz_ij.lt_pow64; omega) (by
      rcases hdisj with h | h <;> unfold yukonZEntry at * <;> omega)
  obtain ⟨b1, rb1, hmb1, hpb1, hx7_b1, hx15_b1, hx16_b1, hx28_b1, hrb1, hlo_b1⟩ :=
    yf_copy_loop hslice hout_ij hz_ij hdisj_ij hLZ_pos hle hLout hsrc_a2 hpa2 hx7_a2
      ((hra2 .x13 (by decide)).trans ((hra1 .x13).trans ((hra0 .x13).trans ((hreg_p .x13 (by decide)).trans hx13))))
      ((hra2 .x15 (by decide)).trans ((hra1 .x15).trans ((hra0 .x15).trans hx15)))
      ((hra2 .x16 (by decide)).trans ((hra1 .x16).trans ((hra0 .x16).trans hx16)))
  have hge_w1 : (b1.getReg .x13).toNat ≤ (b1.getReg .x7).toNat := by
    rw [hx7_b1, hrb1 .x13 (by decide) (by decide) (by decide) (by decide),
        hra2 .x13 (by decide), hra1 .x13, hra0 .x13, hreg_p .x13 (by decide), hx13]
  obtain ⟨b2, rb2, hpb2, hmb2, hrb2⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpb1) hpb1 hge_w1
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨b3, rb3, hpb3, hmb3, hx28_b3, hrb3⟩ :=
    step_srai_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpb2) hpb2 (by decide)
  set fill := BitVec.sshiftRight (rdW s0 (yukonZEntry z_ptr k L_Z i j + 8 * (L_Z - 1))) 63
  have hfill_b3 : b3.getReg .x28 = fill := by
    rw [hx28_b3, hrb2 .x28, hx28_b1]; rfl
  obtain ⟨c1, rc1, hmc1, hpc1, hx7_c1, hx15_c1, hrc1, hhi_c1⟩ :=
    yf_sext_loop hslice hout_ij hle hLout hpb3
      ((hrb3 .x7 (by decide)).trans ((hrb2 .x7).trans hx7_b1))
      ((hrb3 .x14 (by decide)).trans ((hrb2 .x14).trans ((hrb1 .x14 (by decide) (by decide) (by decide) (by decide)).trans
        ((hra2 .x14 (by decide)).trans ((hra1 .x14).trans ((hra0 .x14).trans ((hreg_p .x14 (by decide)).trans hx14)))))))
      ((hrb3 .x15 (by decide)).trans ((hrb2 .x15).trans hx15_b1))
      hfill_b3
  have hge_w2 : (c1.getReg .x14).toNat ≤ (c1.getReg .x7).toNat := by
    rw [hx7_c1, hrc1 .x14 (by decide) (by decide), hrb3 .x14 (by decide), hrb2 .x14,
        hrb1 .x14 (by decide) (by decide) (by decide) (by decide), hra2 .x14 (by decide),
        hra1 .x14, hra0 .x14, hreg_p .x14 (by decide), hx14]
  obtain ⟨d0, rd0, hpd0, hmd0, hrd0⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpc1) hpc1 hge_w2
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨d1, rd1, hpd1, hmd1, hx6_d1, hrd1⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by decide) hpd0) hpd0 (by decide)
      ((hrd0 .x6).trans ((hrc1 .x6 (by decide) (by decide)).trans ((hrb3 .x6 (by decide)).trans
        ((hrb2 .x6).trans ((hrb1 .x6 (by decide) (by decide) (by decide) (by decide)).trans
          ((hra2 .x6 (by decide)).trans ((hra1 .x6).trans ((hra0 .x6).trans hx6)))))))) (by decide)
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 31) (by decide) hpd1) hpd1
      (pcAt_jl base (by omega) (by decide) (by decide))
  have hrun := (((((GuardedRunsLe.of_exact ((ra0.thenDo ra1).thenDo ra2)).thenDo rb1).thenDo
    (GuardedRunsLe.of_exact (rb2.thenDo rb3))).thenDo rc1).thenDo
    (GuardedRunsLe.of_exact ((rd0.thenDo rd1).thenDo rsf)))
  have hmem_tot : MemOnlyIn st sf (yukonOutEntry out_ptr k L_out i j) (yukonOutEntry out_ptr k L_out i j + 8 * L_out) :=
    ((((MemOnlyIn.of_mem_eq hma2_tot _ _).trans hmb1).trans
      (MemOnlyIn.of_mem_eq (hmb3.trans hmb2) _ _)).trans
      (hmc1.mono (by omega) le_rfl)).trans (MemOnlyIn.of_mem_eq (hmf.trans (hmd1.trans hmd0)) _ _)
  have hreg_chain : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x15 → r ≠ .x16 → r ≠ .x28 → sf.getReg r = st.getReg r :=
    fun r h6 h7 h15 h16 h28 =>
      (hrf r).trans ((hrd1 r h6).trans ((hrd0 r).trans ((hrc1 r h7 h15).trans ((hrb3 r h28).trans
        ((hrb2 r).trans ((hrb1 r h7 h15 h16 h28).trans ((hra2 r h7).trans ((hra1 r).trans (hra0 r)))))))))
  refine ⟨sf, hrun.mono (by unfold formatYukonEntryCyc; omega) (by unfold formatYukonEntryCyc; omega),
    hmem_tot, hpf,
    (hreg_chain .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5,
    (hrf .x6).trans hx6_d1,
    by rw [hrf .x15, hrd1 .x15 (by decide), hrd0 .x15, hx15_c1, hdst_next],
    by rw [hrf .x16, hrd1 .x16 (by decide), hrd0 .x16, hrc1 .x16 (by decide) (by decide),
           hrb3 .x16 (by decide), hrb2 .x16, hx16_b1, hsrc_next],
    (hreg_chain .x17 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx17,
    fun r hr => (hreg_chain r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.2).trans (hreg_p r hr),
    ?_⟩
  refine yf_getS_signExt_eq (by omega) hle (fun w hw => ?_) (fun w hw1 hw2 => ?_)
  · rw [show rdW sf _ = rdW c1 _ by unfold rdW MachineState.getMem; rw [hmf, hmd1, hmd0]]
    rw [hmc1.rdW_eq (by have := hout_ij.lt_pow64; omega) (by omega)]
    rw [show rdW b3 _ = rdW b1 _ by unfold rdW MachineState.getMem; rw [hmb3, hmb2]]
    exact hlo_b1 w hw
  · rw [show rdW sf _ = rdW c1 _ by unfold rdW MachineState.getMem; rw [hmf, hmd1, hmd0]]
    exact hhi_c1 w hw1 hw2

private theorem yf_entry_lower {regions : MemoryRegions} {image : Image}
    {base out_ptr z_ptr k L_Z L_out i j : Nat} {s0 st a0 : State}
    (hslice : SliceAt image base formatYukonInputCore)
    (hout_ij : BufOk regions image (yukonOutEntry out_ptr k L_out i j) L_out true)
    (hk : k ≤ 2 ^ 16) (hLout : L_out < 2 ^ 20)
    (hi : i < k) (_hj : j < k) (hlt_ji_nat : j < i)
    (hreg_p : ∀ r, YukonFmtPreserved r → st.getReg r = s0.getReg r)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 L_out)
    (hx5 : st.getReg .x5 = BitVec.ofNat 64 i)
    (hx6 : st.getReg .x6 = BitVec.ofNat 64 j)
    (hx15 : st.getReg .x15 = BitVec.ofNat 64 (yukonOutEntry out_ptr k L_out i j))
    (hx16 : st.getReg .x16 = BitVec.ofNat 64 (yukonZEntry z_ptr k L_Z i j))
    (hx17 : st.getReg .x17 = BitVec.ofNat 64 (8 * L_Z))
    (ra0 : GuardedRuns regions image st a0 1 1) (hpa0 : a0.pc = pcAt (base + 8))
    (hma0 : a0.mem = st.mem) (hra0 : ∀ r, a0.getReg r = st.getReg r) :
    ∃ sf : State,
      GuardedRunsLe regions image st sf (formatYukonEntryCyc L_Z L_out) (formatYukonEntryCyc L_Z L_out) ∧
      MemOnlyIn st sf (yukonOutEntry out_ptr k L_out i j) (yukonOutEntry out_ptr k L_out i j + 8 * L_out) ∧
      sf.pc = pcAt (base + 7) ∧
      sf.getReg .x5 = BitVec.ofNat 64 i ∧
      sf.getReg .x6 = BitVec.ofNat 64 (j + 1) ∧
      sf.getReg .x15 = BitVec.ofNat 64 (yukonOutEntry out_ptr k L_out i (j + 1)) ∧
      sf.getReg .x16 = BitVec.ofNat 64 (yukonZEntry z_ptr k L_Z i (j + 1)) ∧
      sf.getReg .x17 = BitVec.ofNat 64 (8 * L_Z) ∧
      (∀ r, YukonFmtPreserved r → sf.getReg r = s0.getReg r) ∧
      getS sf (yukonOutEntry out_ptr k L_out i j) L_out = 0 := by
  have hdst_next : yukonOutEntry out_ptr k L_out i j + 8 * L_out = yukonOutEntry out_ptr k L_out i (j + 1) := by
    unfold yukonOutEntry; ring
  have hsrc_next : yukonZEntry z_ptr k L_Z i j + 8 * L_Z = yukonZEntry z_ptr k L_Z i (j + 1) := by
    unfold yukonZEntry; ring
  have hlt_ji : (a0.getReg .x6).toNat < (a0.getReg .x5).toNat := by
    rw [hra0 .x5, hra0 .x6, hx5, hx6, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hlt_ji_nat
  obtain ⟨a1, ra1, hpa1, hma1, hra1⟩ :=
    step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpa0) hpa0 hlt_ji
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨a2, ra2, hpa2, hma2, hx16_a2, hra2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpa1) hpa1 (by decide)
  have hx16_next : a2.getReg .x16 = BitVec.ofNat 64 (yukonZEntry z_ptr k L_Z i (j + 1)) := by
    rw [hx16_a2, hra1 .x16, hra0 .x16, hx16, hra1 .x17, hra0 .x17, hx17, bv64_add, hsrc_next]
  obtain ⟨a3, ra3, hpa3, hma3, hx7_a3, hra3⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpa2) hpa2 (by decide)
  rw [sext12_zero] at hx7_a3
  obtain ⟨c1, rc1, hmc1, hpc1, hx7_c1, hx15_c1, hrc1, hzc1⟩ :=
    yf_zero_loop hslice hout_ij hLout hpa3 hx7_a3
      ((hra3 .x14 (by decide)).trans ((hra2 .x14 (by decide)).trans ((hra1 .x14).trans ((hra0 .x14).trans ((hreg_p .x14 (by decide)).trans hx14)))))
      ((hra3 .x15 (by decide)).trans ((hra2 .x15 (by decide)).trans ((hra1 .x15).trans ((hra0 .x15).trans hx15))))
  have hge_w : (c1.getReg .x14).toNat ≤ (c1.getReg .x7).toNat := by
    rw [hx7_c1, hrc1 .x14 (by decide) (by decide), hra3 .x14 (by decide), hra2 .x14 (by decide),
        hra1 .x14, hra0 .x14, hreg_p .x14 (by decide), hx14]
  obtain ⟨d0, rd0, hpd0, hmd0, hrd0⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hpc1) hpc1 hge_w
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨d1, rd1, hpd1, hmd1, hx6_d1, hrd1⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by decide) hpd0) hpd0 (by decide)
      ((hrd0 .x6).trans ((hrc1 .x6 (by decide) (by decide)).trans ((hra3 .x6 (by decide)).trans
        ((hra2 .x6 (by decide)).trans ((hra1 .x6).trans ((hra0 .x6).trans hx6)))))) (by decide)
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 31) (by decide) hpd1) hpd1
      (pcAt_jl base (by omega) (by decide) (by decide))
  have hma3_tot : a3.mem = st.mem := hma3.trans (hma2.trans (hma1.trans hma0))
  have hrun := (((GuardedRunsLe.of_exact (((ra0.thenDo ra1).thenDo ra2).thenDo ra3)).thenDo rc1).thenDo
    (GuardedRunsLe.of_exact ((rd0.thenDo rd1).thenDo rsf)))
  have hmem_tot : MemOnlyIn st sf (yukonOutEntry out_ptr k L_out i j) (yukonOutEntry out_ptr k L_out i j + 8 * L_out) :=
    ((MemOnlyIn.of_mem_eq hma3_tot _ _).trans hmc1).trans (MemOnlyIn.of_mem_eq (hmf.trans (hmd1.trans hmd0)) _ _)
  have hreg_chain : ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x15 → r ≠ .x16 → sf.getReg r = st.getReg r :=
    fun r h6 h7 h15 h16 =>
      (hrf r).trans ((hrd1 r h6).trans ((hrd0 r).trans ((hrc1 r h7 h15).trans
        ((hra3 r h7).trans ((hra2 r h16).trans ((hra1 r).trans (hra0 r)))))))
  refine ⟨sf, hrun.mono (by unfold formatYukonEntryCyc; omega) (by unfold formatYukonEntryCyc; omega),
    hmem_tot, hpf,
    (hreg_chain .x5 (by decide) (by decide) (by decide) (by decide)).trans hx5,
    (hrf .x6).trans hx6_d1,
    by rw [hrf .x15, hrd1 .x15 (by decide), hrd0 .x15, hx15_c1, hdst_next],
    by rw [hrf .x16, hrd1 .x16 (by decide), hrd0 .x16, hrc1 .x16 (by decide) (by decide),
           hra3 .x16 (by decide), hx16_next],
    (hreg_chain .x17 (by decide) (by decide) (by decide) (by decide)).trans hx17,
    fun r hr => (hreg_chain r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1).trans (hreg_p r hr),
    ?_⟩
  have hu0 : getU sf (yukonOutEntry out_ptr k L_out i j) L_out = 0 :=
    (getU_eq_zero_iff sf _ L_out).mpr fun w hw => by
      rw [show rdW sf _ = rdW c1 _ by unfold rdW MachineState.getMem; rw [hmf, hmd1, hmd0]]
      exact hzc1 w hw
  unfold getS; rw [hu0]
  have hpos : 0 < 2 ^ (64 * L_out - 1) := Nat.pow_pos (by decide)
  simp only [hpos, ↓reduceIte]; rfl

private theorem yf_entry_step {regions : MemoryRegions} {image : Image}
    {base out_ptr z_ptr k L_Z L_out i j : Nat} {s0 st : State}
    (hslice : SliceAt image base formatYukonInputCore)
    (hout : BufOk regions image out_ptr (1 + k * k * L_out) true)
    (hz : BufOk regions image z_ptr (k * k * L_Z) false)
    (hdisj : out_ptr + 8 * (1 + k * k * L_out) ≤ z_ptr ∨ z_ptr + 8 * (k * k * L_Z) ≤ out_ptr)
    (hk : k ≤ 2 ^ 16) (hLZ_pos : 1 ≤ L_Z) (hle : L_Z ≤ L_out) (hLout : L_out < 2 ^ 20)
    (hi : i < k) (hj : j < k)
    (hmem_s0 : MemOnlyIn s0 st out_ptr (out_ptr + 8 * (1 + k * k * L_out)))
    (hreg_p : ∀ r, YukonFmtPreserved r → st.getReg r = s0.getReg r)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 L_Z)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 L_out)
    (hpc : st.pc = pcAt (base + 7))
    (hx5 : st.getReg .x5 = BitVec.ofNat 64 i)
    (hx6 : st.getReg .x6 = BitVec.ofNat 64 j)
    (hx15 : st.getReg .x15 = BitVec.ofNat 64 (yukonOutEntry out_ptr k L_out i j))
    (hx16 : st.getReg .x16 = BitVec.ofNat 64 (yukonZEntry z_ptr k L_Z i j))
    (hx17 : st.getReg .x17 = BitVec.ofNat 64 (8 * L_Z)) :
    ∃ sf : State,
      GuardedRunsLe regions image st sf (formatYukonEntryCyc L_Z L_out) (formatYukonEntryCyc L_Z L_out) ∧
      MemOnlyIn st sf (yukonOutEntry out_ptr k L_out i j) (yukonOutEntry out_ptr k L_out i j + 8 * L_out) ∧
      sf.pc = pcAt (base + 7) ∧
      sf.getReg .x5 = BitVec.ofNat 64 i ∧
      sf.getReg .x6 = BitVec.ofNat 64 (j + 1) ∧
      sf.getReg .x15 = BitVec.ofNat 64 (yukonOutEntry out_ptr k L_out i (j + 1)) ∧
      sf.getReg .x16 = BitVec.ofNat 64 (yukonZEntry z_ptr k L_Z i (j + 1)) ∧
      sf.getReg .x17 = BitVec.ofNat 64 (8 * L_Z) ∧
      (∀ r, YukonFmtPreserved r → sf.getReg r = s0.getReg r) ∧
      getS sf (yukonOutEntry out_ptr k L_out i j) L_out =
        if i ≤ j then getS s0 (yukonZEntry z_ptr k L_Z i j) L_Z else 0 := by
  have hij_kk : i * k + j + 1 ≤ k * k := by
    have h1 : (i + 1) * k ≤ k * k := Nat.mul_le_mul_right k hi
    rw [Nat.succ_mul] at h1; omega
  have hout_ij : BufOk regions image (yukonOutEntry out_ptr k L_out i j) L_out true :=
    hout.sub (by
      have h1 : (i * k + j) * L_out + L_out ≤ k * k * L_out := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right L_out hij_kk
      omega)
  have hz_ij : BufOk regions image (yukonZEntry z_ptr k L_Z i j) L_Z false :=
    hz.sub (by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right L_Z hij_kk)
  have hdisj_ij : yukonOutEntry out_ptr k L_out i j + 8 * L_out ≤ yukonZEntry z_ptr k L_Z i j ∨
      yukonZEntry z_ptr k L_Z i j + 8 * L_Z ≤ yukonOutEntry out_ptr k L_out i j := by
    have h1 : (i * k + j) * L_out + L_out ≤ k * k * L_out := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right L_out hij_kk
    have h2 : (i * k + j) * L_Z + L_Z ≤ k * k * L_Z := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right L_Z hij_kk
    rcases hdisj with h | h
    · left; unfold yukonOutEntry yukonZEntry; omega
    · right; unfold yukonOutEntry yukonZEntry; omega
  have hlt_jk : (st.getReg .x6).toNat < (st.getReg .x12).toNat := by
    rw [hx6, (hreg_p .x12 (by decide)).trans hx12, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hj
  obtain ⟨a0, ra0, hpa0, hma0, hra0⟩ :=
    step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc) hpc hlt_jk
  by_cases hle_ij : i ≤ j
  · obtain ⟨sf, r1, hm, hpf, h5, h6, h15, h16, h17, hrp, hval⟩ :=
      yf_entry_upper hslice hout_ij hz_ij hdisj hdisj_ij hk hLZ_pos hle hLout hi hj hle_ij
        hmem_s0 hreg_p hx13 hx14 hx5 hx6 hx15 hx16 hx17 ra0 hpa0 hma0 hra0
    exact ⟨sf, r1, hm, hpf, h5, h6, h15, h16, h17, hrp, by rw [ite_eq_left hle_ij]; exact hval⟩
  · obtain ⟨sf, r1, hm, hpf, h5, h6, h15, h16, h17, hrp, hval⟩ :=
      yf_entry_lower hslice hout_ij hk hLout hi hj (by omega)
        hreg_p hx14 hx5 hx6 hx15 hx16 hx17 ra0 hpa0 hma0 hra0
    exact ⟨sf, r1, hm, hpf, h5, h6, h15, h16, h17, hrp, by rw [ite_eq_right hle_ij]; exact hval⟩

private theorem yf_row_step {regions : MemoryRegions} {image : Image}
    {base out_ptr z_ptr k L_Z L_out i : Nat} {s0 st : State}
    (hslice : SliceAt image base formatYukonInputCore)
    (hout : BufOk regions image out_ptr (1 + k * k * L_out) true)
    (hz : BufOk regions image z_ptr (k * k * L_Z) false)
    (hdisj : out_ptr + 8 * (1 + k * k * L_out) ≤ z_ptr ∨ z_ptr + 8 * (k * k * L_Z) ≤ out_ptr)
    (hk : k ≤ 2 ^ 16) (hLZ_pos : 1 ≤ L_Z) (hle : L_Z ≤ L_out) (hLout : L_out < 2 ^ 20)
    (hi : i < k)
    (hmem_s0 : MemOnlyIn s0 st out_ptr (out_ptr + 8 * (1 + k * k * L_out)))
    (hreg_p : ∀ r, YukonFmtPreserved r → st.getReg r = s0.getReg r)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 L_Z)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 L_out)
    (hpc : st.pc = pcAt (base + 5))
    (hx5 : st.getReg .x5 = BitVec.ofNat 64 i)
    (hx15 : st.getReg .x15 = BitVec.ofNat 64 (yukonOutEntry out_ptr k L_out i 0))
    (hx16 : st.getReg .x16 = BitVec.ofNat 64 (yukonZEntry z_ptr k L_Z i 0))
    (hx17 : st.getReg .x17 = BitVec.ofNat 64 (8 * L_Z)) :
    ∃ sf : State,
      GuardedRunsLe regions image st sf (formatYukonRowCyc k L_Z L_out) (formatYukonRowCyc k L_Z L_out) ∧
      MemOnlyIn st sf (yukonOutEntry out_ptr k L_out i 0) (yukonOutEntry out_ptr k L_out (i + 1) 0) ∧
      sf.pc = pcAt (base + 5) ∧
      sf.getReg .x5 = BitVec.ofNat 64 (i + 1) ∧
      sf.getReg .x15 = BitVec.ofNat 64 (yukonOutEntry out_ptr k L_out (i + 1) 0) ∧
      sf.getReg .x16 = BitVec.ofNat 64 (yukonZEntry z_ptr k L_Z (i + 1) 0) ∧
      sf.getReg .x17 = BitVec.ofNat 64 (8 * L_Z) ∧
      (∀ r, YukonFmtPreserved r → sf.getReg r = s0.getReg r) ∧
      (∀ j < k, getS sf (yukonOutEntry out_ptr k L_out i j) L_out =
        if i ≤ j then getS s0 (yukonZEntry z_ptr k L_Z i j) L_Z else 0) := by
  have hlt_ik : (st.getReg .x5).toNat < (st.getReg .x12).toNat := by
    rw [hx5, (hreg_p .x12 (by decide)).trans hx12, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hi
  obtain ⟨a0, ra0, hpa0, hma0, hra0⟩ :=
    step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc) hpc hlt_ik
  obtain ⟨a1, ra1, hpa1, hma1, hx6_a1, hra1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpa0) hpa0 (by decide)
  rw [sext12_zero] at hx6_a1
  have hrow_hi : yukonOutEntry out_ptr k L_out (i + 1) 0 ≤ out_ptr + 8 * (1 + k * k * L_out) := by
    unfold yukonOutEntry
    rw [Nat.add_zero]
    have h1 : (i + 1) * k ≤ k * k := Nat.mul_le_mul_right k hi
    have h2 : (i + 1) * k * L_out ≤ k * k * L_out := Nat.mul_le_mul_right L_out h1
    omega
  let JInv : Nat → State → Prop := fun j u =>
    u.pc = pcAt (base + 7) ∧
    u.getReg .x5 = BitVec.ofNat 64 i ∧
    u.getReg .x6 = BitVec.ofNat 64 j ∧
    u.getReg .x15 = BitVec.ofNat 64 (yukonOutEntry out_ptr k L_out i j) ∧
    u.getReg .x16 = BitVec.ofNat 64 (yukonZEntry z_ptr k L_Z i j) ∧
    u.getReg .x17 = BitVec.ofNat 64 (8 * L_Z) ∧
    (∀ r, YukonFmtPreserved r → u.getReg r = s0.getReg r) ∧
    MemOnlyIn s0 u out_ptr (out_ptr + 8 * (1 + k * k * L_out)) ∧
    (∀ col < j, getS u (yukonOutEntry out_ptr k L_out i col) L_out =
      if i ≤ col then getS s0 (yukonZEntry z_ptr k L_Z i col) L_Z else 0)
  have hj_step : ∀ j u, j < k → JInv j u →
      ∃ u', GuardedRunsLe regions image u u' (formatYukonEntryCyc L_Z L_out) (formatYukonEntryCyc L_Z L_out) ∧
        MemOnlyIn u u' (yukonOutEntry out_ptr k L_out i 0) (yukonOutEntry out_ptr k L_out (i + 1) 0) ∧
        JInv (j + 1) u' := by
    intro j u hj ⟨hp_j, h5_j, h6_j, h15_j, h16_j, h17_j, hrp_j, hms0_j, hcol_j⟩
    obtain ⟨u', ru', hmu', hp', h5', h6', h15', h16', h17', hrp', hval'⟩ :=
      yf_entry_step hslice hout hz hdisj hk hLZ_pos hle hLout hi hj hms0_j hrp_j hx12 hx13 hx14
        hp_j h5_j h6_j h15_j h16_j h17_j
    have hlo_j : yukonOutEntry out_ptr k L_out i 0 ≤ yukonOutEntry out_ptr k L_out i j := by
      unfold yukonOutEntry
      have : (i * k + 0) * L_out ≤ (i * k + j) * L_out := Nat.mul_le_mul_right L_out (by omega)
      omega
    have hhi_j : yukonOutEntry out_ptr k L_out i j + 8 * L_out ≤ yukonOutEntry out_ptr k L_out (i + 1) 0 := by
      unfold yukonOutEntry
      have h1 : i * k + j + 1 ≤ (i + 1) * k := by rw [Nat.succ_mul]; omega
      have h2 : (i * k + j) * L_out + L_out ≤ ((i + 1) * k + 0) * L_out := by
        rw [← Nat.succ_mul, Nat.add_zero]; exact Nat.mul_le_mul_right L_out h1
      omega
    have hmu_row : MemOnlyIn u u' (yukonOutEntry out_ptr k L_out i 0) (yukonOutEntry out_ptr k L_out (i + 1) 0) :=
      hmu'.mono hlo_j hhi_j
    have hmu_all : MemOnlyIn u u' out_ptr (out_ptr + 8 * (1 + k * k * L_out)) :=
      hmu_row.mono (by unfold yukonOutEntry; omega) hrow_hi
    refine ⟨u', ru', hmu_row, hp', h5', h6', h15', h16', h17', hrp', hms0_j.trans hmu_all, fun col hcol => ?_⟩
    by_cases hcj : col = j
    · subst hcj; exact hval'
    · have hdisj_c : yukonOutEntry out_ptr k L_out i col + 8 * L_out ≤ yukonOutEntry out_ptr k L_out i j := by
        unfold yukonOutEntry
        have : (i * k + col) * L_out + L_out ≤ (i * k + j) * L_out := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right L_out (by omega)
        omega
      have hlt64 : yukonOutEntry out_ptr k L_out i col + 8 * L_out ≤ 2 ^ 64 := by
        have := hout.lt_pow64
        have h1 : (i * k + col) * L_out + L_out ≤ k * k * L_out := by
          rw [← Nat.succ_mul]
          have h2 : (i + 1) * k ≤ k * k := Nat.mul_le_mul_right k hi
          rw [Nat.succ_mul] at h2
          exact Nat.mul_le_mul_right L_out (by omega)
        unfold yukonOutEntry; omega
      exact (hmu'.getS_eq hlt64 (Or.inl hdisj_c)).trans (hcol_j col (by omega))
  have hj0 : JInv 0 a1 :=
    ⟨hpa1, (hra1 .x5 (by decide)).trans ((hra0 .x5).trans hx5), hx6_a1,
     (hra1 .x15 (by decide)).trans ((hra0 .x15).trans hx15),
     (hra1 .x16 (by decide)).trans ((hra0 .x16).trans hx16),
     (hra1 .x17 (by decide)).trans ((hra0 .x17).trans hx17),
     fun r hr => (hra1 r hr.2.1).trans ((hra0 r).trans (hreg_p r hr)),
     hmem_s0.trans (MemOnlyIn.of_mem_eq (hma1.trans hma0) _ _),
     fun _ hc => absurd hc (Nat.not_lt_zero _)⟩
  obtain ⟨b1, rloop, hmloop, hpb1, hx5_b1, hx6_b1, hx15_b1, hx16_b1, hx17_b1, hrp_b1, _, hcols_b1⟩ :=
    GuardedRunsLe.loop_up
      (R := fun a b => MemOnlyIn a b (yukonOutEntry out_ptr k L_out i 0) (yukonOutEntry out_ptr k L_out (i + 1) 0))
      (fun u => MemOnlyIn.refl u _ _) (fun _ _ _ => MemOnlyIn.trans) k hj_step hj0
  have hge_jk : (b1.getReg .x12).toNat ≤ (b1.getReg .x6).toNat := by
    rw [hx6_b1, (hrp_b1 .x12 (by decide)).trans hx12]
  obtain ⟨e0, re0, hpe0, hme0, hre0⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpb1) hpb1 hge_jk
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨e1, re1, hpe1, hme1, hx5_e1, hre1⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 32) (by decide) hpe0) hpe0 (by decide)
      ((hre0 .x5).trans hx5_b1) (by decide)
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 33) (by decide) hpe1) hpe1
      (pcAt_jl base (by omega) (by decide) (by decide))
  have hrow_out_eq : yukonOutEntry out_ptr k L_out i k = yukonOutEntry out_ptr k L_out (i + 1) 0 := by
    unfold yukonOutEntry; ring
  have hrow_z_eq : yukonZEntry z_ptr k L_Z i k = yukonZEntry z_ptr k L_Z (i + 1) 0 := by
    unfold yukonZEntry; ring
  have hm_tail : sf.mem = b1.mem := hmf.trans (hme1.trans hme0)
  have hrun := ((GuardedRunsLe.of_exact (ra0.thenDo ra1)).thenDo rloop).thenDo
    (GuardedRunsLe.of_exact ((re0.thenDo re1).thenDo rsf))
  refine ⟨sf, hrun.mono (by unfold formatYukonRowCyc; omega) (by unfold formatYukonRowCyc; omega),
    ((MemOnlyIn.of_mem_eq (hma1.trans hma0) _ _).trans hmloop).trans (MemOnlyIn.of_mem_eq hm_tail _ _),
    hpf, (hrf .x5).trans hx5_e1,
    by rw [hrf .x15, hre1 .x15 (by decide), hre0 .x15, hx15_b1, hrow_out_eq],
    by rw [hrf .x16, hre1 .x16 (by decide), hre0 .x16, hx16_b1, hrow_z_eq],
    (hrf .x17).trans ((hre1 .x17 (by decide)).trans ((hre0 .x17).trans hx17_b1)),
    fun r hr => (hrf r).trans ((hre1 r hr.1).trans ((hre0 r).trans (hrp_b1 r hr))),
    fun j hj => (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_tail]).trans (hcols_b1 j hj)⟩

/-- **Master Fall-Through Spec for `formatYukonInputCore` (34 instrs):**
Formats any `k × k` upper-triangular signed `L_Z`-limb matrix `Z` at `z_ptr` into Yukon's
exact `Challenge.lean` layout `[k, row-major L_out-limb entries (zeroing i > j)]` at `out_ptr`.
Preserves ALL `YukonFmtPreserved` registers (hence `IsFullCalleeSaved` + `a0..a4`), zero stack,
zero scratch, modifying ONLY `MemOnlyIn s0 sf out_ptr (out_ptr + 8 * (1 + k * k * L_out))`. -/
theorem formatYukonInputCore_spec {regions : MemoryRegions} {image : Image}
    {base out_ptr z_ptr k L_Z L_out : Nat} {s0 : State}
    (hslice : SliceAt image base formatYukonInputCore)
    (hout : BufOk regions image out_ptr (1 + k * k * L_out) true)
    (hz : BufOk regions image z_ptr (k * k * L_Z) false)
    (hdisj : out_ptr + 8 * (1 + k * k * L_out) ≤ z_ptr ∨ z_ptr + 8 * (k * k * L_Z) ≤ out_ptr)
    (hk : k ≤ 2 ^ 16) (hLZ_pos : 1 ≤ L_Z) (hle : L_Z ≤ L_out) (hLout : L_out < 2 ^ 20)
    (hpc : s0.pc = pcAt base)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 out_ptr)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 z_ptr)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 L_Z)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 L_out) :
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (formatYukonCoreCyc k L_Z L_out) (formatYukonCoreCyc k L_Z L_out) ∧
      sf.pc = pcAt (base + formatYukonInputCore.length) ∧
      (∀ r, YukonFmtPreserved r → sf.getReg r = s0.getReg r) ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemOnlyIn s0 sf out_ptr (out_ptr + 8 * (1 + k * k * L_out)) ∧
      rdW sf out_ptr = BitVec.ofNat 64 k ∧
      (∀ i < k, ∀ j < k,
        getS sf (yukonOutEntry out_ptr k L_out i j) L_out =
          if i ≤ j then getS s0 (yukonZEntry z_ptr k L_Z i j) L_Z else 0) := by
  have hpc0 : s0.pc = pcAt (base + 0) := hpc
  have haddr0 : s0.getReg .x10 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (out_ptr + 8 * 0) := by
    rw [sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero, hx10]
  obtain ⟨p0, rp0, hpp0, hwr0, hfr0, hrp0⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0)
      hpc0 hout (i := 0) (by omega) haddr0
  rw [Nat.mul_zero, Nat.add_zero, hx12] at hwr0
  rw [Nat.mul_zero, Nat.add_zero] at hfr0
  obtain ⟨p1, rp1, hpp1, hmp1, hx15_p1, hrp1⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpp0)
      hpp0 (by decide) ((hrp0 .x10).trans hx10) (by decide)
  obtain ⟨p2, rp2, hpp2, hmp2, hx16_p2, hrp2⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpp1) hpp1 (by decide)
  obtain ⟨p3, rp3, hpp3, hmp3, hx17_p3, hrp3⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpp2) hpp2 (by decide)
  obtain ⟨p4, rp4, hpp4, hmp4, hx5_p4, hrp4⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpp3) hpp3 (by decide)
  rw [sext12_zero] at hx5_p4
  have hm_p4 : p4.mem = p0.mem := hmp4.trans (hmp3.trans (hmp2.trans hmp1))
  have hmem_p4 : MemOnlyIn s0 p4 out_ptr (out_ptr + 8 * (1 + k * k * L_out)) := fun a ha hd => by
    rw [show rdW p4 a = rdW p0 a by unfold rdW MachineState.getMem; rw [hm_p4]]
    exact hfr0 a ha (by omega)
  have h15_p4 : p4.getReg .x15 = BitVec.ofNat 64 (yukonOutEntry out_ptr k L_out 0 0) := by
    rw [hrp4 .x15 (by decide), hrp3 .x15 (by decide), hrp2 .x15 (by decide), hx15_p1]
    unfold yukonOutEntry; simp only [Nat.zero_mul, Nat.add_zero, Nat.mul_one]
  have h16_p4 : p4.getReg .x16 = BitVec.ofNat 64 (yukonZEntry z_ptr k L_Z 0 0) := by
    rw [hrp4 .x16 (by decide), hrp3 .x16 (by decide), hx16_p2, hrp1 .x11 (by decide), hrp0 .x11, hx11]
    unfold yukonZEntry; simp only [Nat.zero_mul, Nat.add_zero, Nat.mul_zero]
  have h17_p4 : p4.getReg .x17 = BitVec.ofNat 64 (8 * L_Z) := by
    rw [hrp4 .x17 (by decide), hx17_p3, hrp2 .x13 (by decide), hrp1 .x13 (by decide), hrp0 .x13, hx13,
        slli3_eq_mul8' (by omega)]
  let IInv : Nat → State → Prop := fun i u =>
    u.pc = pcAt (base + 5) ∧
    u.getReg .x5 = BitVec.ofNat 64 i ∧
    u.getReg .x15 = BitVec.ofNat 64 (yukonOutEntry out_ptr k L_out i 0) ∧
    u.getReg .x16 = BitVec.ofNat 64 (yukonZEntry z_ptr k L_Z i 0) ∧
    u.getReg .x17 = BitVec.ofNat 64 (8 * L_Z) ∧
    (∀ r, YukonFmtPreserved r → u.getReg r = s0.getReg r) ∧
    MemOnlyIn s0 u out_ptr (out_ptr + 8 * (1 + k * k * L_out)) ∧
    rdW u out_ptr = BitVec.ofNat 64 k ∧
    (∀ r < i, ∀ j < k, getS u (yukonOutEntry out_ptr k L_out r j) L_out =
      if r ≤ j then getS s0 (yukonZEntry z_ptr k L_Z r j) L_Z else 0)
  have hi_step : ∀ i u, i < k → IInv i u →
      ∃ u', GuardedRunsLe regions image u u' (formatYukonRowCyc k L_Z L_out) (formatYukonRowCyc k L_Z L_out) ∧
        MemOnlyIn u u' out_ptr (out_ptr + 8 * (1 + k * k * L_out)) ∧ IInv (i + 1) u' := by
    intro i u hi ⟨hp_i, h5_i, h15_i, h16_i, h17_i, hrp_i, hms0_i, hhdr_i, hrows_i⟩
    obtain ⟨u', ru', hmu', hp', h5', h15', h16', h17', hrp', hrow'⟩ :=
      yf_row_step hslice hout hz hdisj hk hLZ_pos hle hLout hi hms0_i hrp_i hx12 hx13 hx14
        hp_i h5_i h15_i h16_i h17_i
    have hrow_hi : yukonOutEntry out_ptr k L_out (i + 1) 0 ≤ out_ptr + 8 * (1 + k * k * L_out) := by
      unfold yukonOutEntry
      rw [Nat.add_zero]
      have h1 : (i + 1) * k ≤ k * k := Nat.mul_le_mul_right k hi
      have h2 : (i + 1) * k * L_out ≤ k * k * L_out := Nat.mul_le_mul_right L_out h1
      omega
    have hmu_all : MemOnlyIn u u' out_ptr (out_ptr + 8 * (1 + k * k * L_out)) :=
      hmu'.mono (by unfold yukonOutEntry; omega) hrow_hi
    have hhdr' : rdW u' out_ptr = BitVec.ofNat 64 k :=
      (hmu'.rdW_eq (by have := hout.lt_pow64; omega) (Or.inl (by unfold yukonOutEntry; omega))).trans hhdr_i
    refine ⟨u', ru', hmu_all, hp', h5', h15', h16', h17', hrp', hms0_i.trans hmu_all, hhdr', fun r hr j hj => ?_⟩
    by_cases hri : r = i
    · subst hri; exact hrow' j hj
    · have hdisj_r : yukonOutEntry out_ptr k L_out r j + 8 * L_out ≤ yukonOutEntry out_ptr k L_out i 0 := by
        unfold yukonOutEntry
        have h1 : (r + 1) * k ≤ i * k := Nat.mul_le_mul_right k (by omega)
        rw [Nat.succ_mul] at h1
        have h2 : (r * k + j) * L_out + L_out ≤ (i * k + 0) * L_out := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right L_out (by omega)
        omega
      have hlt64 : yukonOutEntry out_ptr k L_out r j + 8 * L_out ≤ 2 ^ 64 := by
        have := hout.lt_pow64
        have h1 : (r + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
        rw [Nat.succ_mul] at h1
        have h2 : (r * k + j) * L_out + L_out ≤ k * k * L_out := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right L_out (by omega)
        unfold yukonOutEntry; omega
      exact (hmu'.getS_eq hlt64 (Or.inl hdisj_r)).trans (hrows_i r (by omega) j hj)
  have hi0 : IInv 0 p4 :=
    ⟨hpp4, hx5_p4, h15_p4, h16_p4, h17_p4,
     fun r hr => (hrp4 r hr.1).trans ((hrp3 r hr.2.2.2.2.2.1).trans ((hrp2 r hr.2.2.2.2.1).trans
       ((hrp1 r hr.2.2.2.1).trans (hrp0 r)))),
     hmem_p4, by rw [show rdW p4 out_ptr = rdW p0 out_ptr by unfold rdW MachineState.getMem; rw [hm_p4]]; exact hwr0,
     fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
  obtain ⟨p5, rloop, _, hpp5, hx5_p5, _, _, _, hrp_p5, hms0_p5, hhdr_p5, hrows_p5⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b out_ptr (out_ptr + 8 * (1 + k * k * L_out)))
      (fun u => MemOnlyIn.refl u _ _) (fun _ _ _ => MemOnlyIn.trans) k hi_step hi0
  have hge_ik : (p5.getReg .x12).toNat ≤ (p5.getReg .x5).toNat := by
    rw [hx5_p5, (hrp_p5 .x12 (by decide)).trans hx12]
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpp5) hpp5 hge_ik
      (pcAt_br base (by omega) (by decide) (by decide))
  have hrun := ((GuardedRunsLe.of_exact ((((rp0.thenDo rp1).thenDo rp2).thenDo rp3).thenDo rp4)).thenDo rloop).thenDo
    (GuardedRunsLe.of_exact rsf)
  have hrp_sf : ∀ r, YukonFmtPreserved r → sf.getReg r = s0.getReg r :=
    fun r hr => (hrf r).trans (hrp_p5 r hr)
  refine ⟨sf, hrun.mono (by unfold formatYukonCoreCyc; omega) (by unfold formatYukonCoreCyc; omega),
    hpf, hrp_sf, fun r hr => hrp_sf r (yukonFmtPreserved_of_full hr),
    hms0_p5.trans (MemOnlyIn.of_mem_eq hmf _ _),
    by rw [show rdW sf out_ptr = rdW p5 out_ptr by unfold rdW MachineState.getMem; rw [hmf]]; exact hhdr_p5,
    fun i hi j hj => (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf]).trans (hrows_p5 i hi j hj)⟩

/-- **Callable `JALR x0, ra, 0` Spec for `formatYukonInputCode` (35 instrs):**
Proved directly via `jalrWrap_spec_memOnlyIn`! Returns cleanly to ANY 4-byte-aligned `retPC`. -/
theorem formatYukonInput_spec {regions : MemoryRegions} {image : Image}
    {base out_ptr z_ptr k L_Z L_out : Nat} {s0 : State} {retPC : BitVec 64}
    (hslice : SliceAt image base formatYukonInputCode)
    (hout : BufOk regions image out_ptr (1 + k * k * L_out) true)
    (hz : BufOk regions image z_ptr (k * k * L_Z) false)
    (hdisj : out_ptr + 8 * (1 + k * k * L_out) ≤ z_ptr ∨ z_ptr + 8 * (k * k * L_Z) ≤ out_ptr)
    (hk : k ≤ 2 ^ 16) (hLZ_pos : 1 ≤ L_Z) (hle : L_Z ≤ L_out) (hLout : L_out < 2 ^ 20)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC) (halign : retPC.toNat % 4 = 0)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 out_ptr)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 z_ptr)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 L_Z)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 L_out) :
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (formatYukonInputCyc k L_Z L_out) (formatYukonInputCyc k L_Z L_out) ∧
      sf.pc = retPC ∧
      (∀ r, YukonFmtPreserved r → sf.getReg r = s0.getReg r) ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemOnlyIn s0 sf out_ptr (out_ptr + 8 * (1 + k * k * L_out)) ∧
      rdW sf out_ptr = BitVec.ofNat 64 k ∧
      (∀ i < k, ∀ j < k,
        getS sf (yukonOutEntry out_ptr k L_out i j) L_out =
          if i ≤ j then getS s0 (yukonZEntry z_ptr k L_Z i j) L_Z else 0) := by
  obtain ⟨s1, r1, hpc1, hrp1, hfull1, hmem1, hhdr1, hmat1⟩ :=
    formatYukonInputCore_spec (jalrWrap_body hslice) hout hz hdisj hk hLZ_pos hle hLout
      hpc hx10 hx11 hx12 hx13 hx14
  have hra1 : s1.getReg .x1 = retPC := (hfull1 .x1 (Or.inr (Or.inl rfl))).trans hra
  obtain ⟨sf, rwrap, hpcf, hmf, hrf, hfullf, hmemf⟩ :=
    jalrWrap_spec_memOnlyIn hslice r1 hpc1 hra1 halign hfull1 hmem1
  exact ⟨sf, rwrap, hpcf, fun r hr => (hrf r).trans (hrp1 r hr), hfullf, hmemf,
    by rw [show rdW sf out_ptr = rdW s1 out_ptr by unfold rdW MachineState.getMem; rw [hmf]]; exact hhdr1,
    fun i hi j hj => (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf]).trans (hmat1 i hi j hj)⟩

-- =====================================================================
-- Section 4: Exact `Challenge.lean` Validation (`formatYukonInput_valid` & Certificate Bridge)
-- =====================================================================

/-- Upper-triangular `HermiteSVP.Basis k` represented by `Z` in memory at `z_ptr`
(ignoring any entries strictly below the diagonal). -/
def upperTriBasisOfMem (s : State) (z_ptr k L_Z : Nat) : HermiteSVP.Basis k :=
  Matrix.of fun i j =>
    if i.val ≤ j.val then getS s (yukonZEntry z_ptr k L_Z i.val j.val) L_Z else 0

theorem upperTriBasisOfMem_isUpperTriangular (s : State) (z_ptr k L_Z : Nat) :
    (upperTriBasisOfMem s z_ptr k L_Z).IsUpperTriangular := by
  intro i j hij
  change (if i.val ≤ j.val then _ else (0 : Int)) = 0
  have hnot : ¬(i.val ≤ j.val) := Nat.not_le_of_gt hij
  rw [ite_eq_right hnot]

theorem upperTriBasisOfMem_det_ne_zero {s : State} {z_ptr k L_Z : Nat}
    (hdiag : ∀ i : Fin k, getS s (yukonZEntry z_ptr k L_Z i.val i.val) L_Z ≠ 0) :
    (upperTriBasisOfMem s z_ptr k L_Z).det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular (upperTriBasisOfMem_isUpperTriangular s z_ptr k L_Z)]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  change (if i.val ≤ i.val then getS s (yukonZEntry z_ptr k L_Z i.val i.val) L_Z else 0) ≠ 0
  rw [ite_eq_left le_rfl]
  exact hdiag i

/-- Eligibility of `upperTriBasisOfMem` for Yukon's `HermiteSVP.RiscvDimensionInput p`. -/
theorem upperTriBasisOfMem_riscvDimensionInput {s : State} {z_ptr p k L_Z : Nat}
    (hdiag : ∀ i : Fin k, getS s (yukonZEntry z_ptr k L_Z i.val i.val) L_Z ≠ 0)
    (hfit : ∀ i j : Fin k, i.val ≤ j.val →
      (getS s (yukonZEntry z_ptr k L_Z i.val j.val) L_Z).natAbs < 2 ^ HermiteSVP.riscvDimensionEntryBits p) :
    HermiteSVP.RiscvDimensionInput p (upperTriBasisOfMem s z_ptr k L_Z) := by
  refine ⟨upperTriBasisOfMem_det_ne_zero hdiag, fun i j => ?_⟩
  change (if i.val ≤ j.val then getS s (yukonZEntry z_ptr k L_Z i.val j.val) L_Z else 0).natAbs < _
  by_cases h : i.val ≤ j.val
  · rw [ite_eq_left h]; exact hfit i j h
  · rw [ite_eq_right h, Int.natAbs_zero]; exact Nat.pow_pos (by decide)

theorem inputLimbs_pos (p : Nat) : 0 < HermiteSVP.inputLimbs p := by
  by_contra h
  have h0 : HermiteSVP.inputLimbs p ≤ 0 := Nat.le_of_not_lt h
  have hle := (ceilDiv_le_iff_le_mul (by decide : 0 < HermiteSVP.WORD_BITS)).mp h0
  unfold HermiteSVP.SIGN_BIT_COUNT at hle
  omega

theorem inputLimbs_le_five {p : Nat} (hp : p ≤ 1024) : HermiteSVP.inputLimbs p ≤ 5 := by
  have hq : p ⌈/⌉ HermiteSVP.BASIS_DIMENSION_DIVISOR ≤ 256 :=
    (ceilDiv_le_iff_le_mul (by decide : 0 < HermiteSVP.BASIS_DIMENSION_DIVISOR)).mpr hp
  apply (ceilDiv_le_iff_le_mul (by decide : 0 < HermiteSVP.WORD_BITS)).mpr
  unfold HermiteSVP.riscvDimensionEntryBits HermiteSVP.BASIS_ROUNDING_BITS
    HermiteSVP.SIGN_BIT_COUNT HermiteSVP.WORD_BITS
  omega

/-- **Headline Bridge Theorem (`formatYukonInput_valid`):**
Running `formatYukonInputCode` on an upper-triangular `k × k` signed `L_Z`-limb matrix `Z`
with nonzero diagonal and `|Z_{ij}| < 2^{b(p)}` produces a buffer that:
1. Matches `HermiteSVP.dimensionInputWord p Z_basis` **word-for-word** across all
   `1 + k * k * inputLimbs p` words (and matches `riscvDimensionInitial` identically when
   `out_ptr = DIMENSION_INPUT_BASE`);
2. Decodes via `HermiteSVP.decodeSigned (inputLimbs p)` to the exact upper-triangular
   column-lattice integer matrix `Z_basis`;
3. Satisfies `HermiteSVP.RiscvDimensionInput p Z_basis` (`det ≠ 0` and `EntriesFit`);
4. Preserves `IsFullCalleeSaved` (`sp + all 13 IsCalleeSaved`) and `MemOnlyIn` on `inputBytes p k`. -/
theorem formatYukonInput_valid {regions : MemoryRegions} {image : Image}
    {base out_ptr z_ptr p k L_Z : Nat} {s0 : State} {retPC : BitVec 64}
    (hslice : SliceAt image base formatYukonInputCode)
    (hk_pos : 0 < k) (hkp : k ≤ p) (hp : p ≤ 1024)
    (hLZ_pos : 1 ≤ L_Z) (hLZ_le : L_Z ≤ HermiteSVP.inputLimbs p)
    (hout : BufOk regions image out_ptr (1 + k * k * HermiteSVP.inputLimbs p) true)
    (hz : BufOk regions image z_ptr (k * k * L_Z) false)
    (hdisj : out_ptr + HermiteSVP.inputBytes p k ≤ z_ptr ∨ z_ptr + 8 * (k * k * L_Z) ≤ out_ptr)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC) (halign : retPC.toNat % 4 = 0)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 out_ptr)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 z_ptr)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 L_Z)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 (HermiteSVP.inputLimbs p))
    (hdiag : ∀ i : Fin k, getS s0 (yukonZEntry z_ptr k L_Z i.val i.val) L_Z ≠ 0)
    (hfit : ∀ i j : Fin k, i.val ≤ j.val →
      (getS s0 (yukonZEntry z_ptr k L_Z i.val j.val) L_Z).natAbs < 2 ^ HermiteSVP.riscvDimensionEntryBits p) :
    let L_out := HermiteSVP.inputLimbs p
    let Z_basis := upperTriBasisOfMem s0 z_ptr k L_Z
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (formatYukonInputCyc k L_Z L_out) (formatYukonInputCyc k L_Z L_out) ∧
      sf.pc = retPC ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemOnlyIn s0 sf out_ptr (out_ptr + HermiteSVP.inputBytes p k) ∧
      Z_basis.IsUpperTriangular ∧
      HermiteSVP.RiscvDimensionInput p Z_basis ∧
      (∀ idx < 1 + k * k * L_out,
        rdW sf (out_ptr + 8 * idx) = HermiteSVP.dimensionInputWord p Z_basis idx) ∧
      (∀ i j : Fin k,
        HermiteSVP.decodeSigned L_out
          (fun w => rdW sf (yukonOutEntry out_ptr k L_out i.val j.val + 8 * w)) = Z_basis i j) ∧
      (∀ (solverImg : Image) (S a b a_addr : Nat),
        out_ptr = HermiteSVP.DIMENSION_INPUT_BASE →
        HermiteSVP.DIMENSION_INPUT_BASE ≤ a_addr →
        a_addr < HermiteSVP.riscvDimensionOutputBase p k →
        a_addr % 8 = 0 →
        rdW sf a_addr = rdW (HermiteSVP.riscvDimensionInitial p solverImg Z_basis S a b) a_addr) := by
  intro L_out Z_basis
  have hLout_pos : 0 < L_out := inputLimbs_pos p
  have hLout_le5 : L_out ≤ 5 := inputLimbs_le_five hp
  obtain ⟨sf, rrun, hpcf, _, hfullf, hmemf, hhdrf, hmatf⟩ :=
    formatYukonInput_spec hslice hout hz hdisj (by omega) hLZ_pos hLZ_le (by omega)
      hpc hra halign hx10 hx11 hx12 hx13 hx14
  have hgetS_Z : ∀ i j : Fin k,
      getS sf (yukonOutEntry out_ptr k L_out i.val j.val) L_out = Z_basis i j := fun i j =>
    hmatf i.val i.isLt j.val j.isLt
  have hwords : ∀ idx < 1 + k * k * L_out,
      rdW sf (out_ptr + 8 * idx) = HermiteSVP.dimensionInputWord p Z_basis idx := by
    intro idx hidx
    cases idx with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero]
      exact hhdrf
    | succ m =>
      have hm_lt : m < k * k * L_out := by omega
      set entry := m / L_out
      set w := m % L_out
      have hw_lt : w < L_out := Nat.mod_lt m hLout_pos
      have hentry_lt : entry < k * k := (Nat.div_lt_iff_lt_mul hLout_pos).mpr hm_lt
      set i := entry / k
      set j := entry % k
      have hj_lt : j < k := Nat.mod_lt entry hk_pos
      have hi_lt : i < k := (Nat.div_lt_iff_lt_mul hk_pos).mpr hentry_lt
      have hentry_eq : i * k + j = entry := by
        rw [Nat.mul_comm i k]; exact Nat.div_add_mod entry k
      have hm_eq : (i * k + j) * L_out + w = m := by
        rw [hentry_eq, Nat.mul_comm entry L_out]; exact Nat.div_add_mod m L_out
      have haddr_eq : out_ptr + 8 * (m + 1) = yukonOutEntry out_ptr k L_out i j + 8 * w := by
        unfold yukonOutEntry; omega
      rw [haddr_eq, rdW_eq_signedLimb_of_getS hLout_pos (hgetS_Z ⟨i, hi_lt⟩ ⟨j, hj_lt⟩) w hw_lt]
      unfold HermiteSVP.dimensionInputWord
      dsimp only
      have hcond : m / L_out / k < k ∧ m / L_out % k < k := ⟨hi_lt, hj_lt⟩
      rw [dite_eq_left hcond]
  refine ⟨sf, rrun, hpcf, hfullf, hmemf,
    upperTriBasisOfMem_isUpperTriangular s0 z_ptr k L_Z,
    upperTriBasisOfMem_riscvDimensionInput hdiag hfit,
    hwords,
    fun i j => (decodeSigned_eq_getS sf L_out (yukonOutEntry out_ptr k L_out i.val j.val)).trans (hgetS_Z i j),
    ?_⟩
  intro solverImg S a b a_addr hout_base ha_lo ha_hi ha_align
  set idx := (a_addr - HermiteSVP.DIMENSION_INPUT_BASE) / 8
  have hidx_lt : idx < 1 + k * k * L_out := by
    unfold HermiteSVP.riscvDimensionOutputBase HermiteSVP.inputBytes at ha_hi
    dsimp only [idx, L_out]; omega
  have ha_eq : a_addr = out_ptr + 8 * idx := by
    have hbase8 : HermiteSVP.DIMENSION_INPUT_BASE % 8 = 0 := by decide
    rw [hout_base]; dsimp only [idx]; omega
  have ha_lt64 : a_addr < 2 ^ 64 := by
    have hk_le : k ≤ 1024 := hkp.trans hp
    have hkk : k * k ≤ 1024 * 1024 := Nat.mul_le_mul hk_le hk_le
    have hkkl : k * k * L_out ≤ 1024 * 1024 * 5 := Nat.mul_le_mul hkk hLout_le5
    unfold HermiteSVP.riscvDimensionOutputBase HermiteSVP.inputBytes HermiteSVP.DIMENSION_INPUT_BASE at ha_hi
    dsimp only [L_out] at hkkl; omega
  have hinit_word :
      rdW (HermiteSVP.riscvDimensionInitial p solverImg Z_basis S a b) a_addr =
        HermiteSVP.dimensionInputWord p Z_basis idx := by
    change (if HermiteSVP.DIMENSION_INPUT_BASE ≤ (BitVec.ofNat 64 a_addr).toNat ∧
        (BitVec.ofNat 64 a_addr).toNat < HermiteSVP.riscvDimensionOutputBase p k then
        HermiteSVP.dimensionInputWord p Z_basis
          (((BitVec.ofNat 64 a_addr).toNat - HermiteSVP.DIMENSION_INPUT_BASE) / 8)
      else _) = _
    rw [bv64_toNat_eq ha_lt64, ite_eq_left ⟨ha_lo, ha_hi⟩]
  rw [hinit_word, ha_eq]
  exact hwords idx hidx_lt

/-- **Black-Box Yukon Certificate Invocation Bridge:**
Any verified `HermiteSVP.RiscvPrefixCertificate n solverImg W S a b` (`0 < k ≤ p ≤ n ≤ 1024`)
applies verbatim to `Z_basis := upperTriBasisOfMem s0 z_ptr k L_Z` produced by
`formatYukonInputCode`! -/
theorem formatYukonInput_invokes_certificate {n p k W S a b z_ptr L_Z : Nat}
    {solverImg : Image} {s0 : State}
    (hcert : HermiteSVP.RiscvPrefixCertificate n solverImg W S a b)
    (hk_pos : 0 < k) (hkp : k ≤ p) (hpn : p ≤ n)
    (hdiag : ∀ i : Fin k, getS s0 (yukonZEntry z_ptr k L_Z i.val i.val) L_Z ≠ 0)
    (hfit : ∀ i j : Fin k, i.val ≤ j.val →
      (getS s0 (yukonZEntry z_ptr k L_Z i.val j.val) L_Z).natAbs < 2 ^ HermiteSVP.riscvDimensionEntryBits p) :
    let Z_basis := upperTriBasisOfMem s0 z_ptr k L_Z
    let run := HermiteSVP.Riscv.executeRandomized solverImg W
      (HermiteSVP.riscvDimensionInitial p solverImg Z_basis S a b)
      (some (HermiteSVP.dimensionRegions p k solverImg S a b))
    (∀ r ∈ support run, r.withinResources W) ∧
      HermiteSVP.REQUIRED_SUCCESS_PROBABILITY ≤ Pr{let r ← run}[r.exit = .success ∧
        HermiteSVP.HermiteShortVector a b Z_basis (HermiteSVP.riscvDimensionOutput p k a b r.state)] :=
  (hcert.covered p k hk_pos hkp hpn).2 (upperTriBasisOfMem s0 z_ptr k L_Z)
    (upperTriBasisOfMem_riscvDimensionInput hdiag hfit)

-- =====================================================================
-- Section 5: Zero-Copy Output Reader Bridge (`yukonOutputRead_bridge`)
-- =====================================================================

/-- Raw zero-copy identity: `Challenge.lean`'s `output_bytes` buffer at
`riscvDimensionOutputBase p k` is ALREADY bit-for-bit the signed `outputLimbs p a b`-limb
array read by `Compressor.Common.getS`! -/
theorem yukonOutputRead_raw {p k a b : Nat} (state : State) (i : Fin k) :
    getS state (HermiteSVP.riscvDimensionOutputBase p k + 8 * (i.val * HermiteSVP.outputLimbs p a b))
      (HermiteSVP.outputLimbs p a b) =
    HermiteSVP.riscvDimensionOutput p k a b state i := by
  unfold HermiteSVP.riscvDimensionOutput
  rw [← decodeSigned_eq_getS state (HermiteSVP.outputLimbs p a b)]
  congr 1
  funext j
  unfold rdW
  congr 2
  ring

/-- **Zero-Copy Output-to-`triBacksubCode` Bridge (`yukonOutputRead_bridge`):**
1. When `m.v_ptr = HermiteSVP.riscvDimensionOutputBase p c.k` and `c.L_v = HermiteSVP.outputLimbs p a b`,
   `getS state (m.vEntry c i.val) c.L_v = HermiteSVP.riscvDimensionOutput p c.k a b state i`
   holds identically with ZERO copying or re-encoding!
2. Any `HermiteSVP.HermiteShortVector a b Z_basis (riscvDimensionOutput p c.k a b state)` for an
   upper-triangular `Z_basis` matching `m.zMatEntry` immediately yields a nonzero integer
   coefficient vector `z_ex : Nat → Int` satisfying the exact `hsol` upper-triangular system
   required by `Compressor.Primal.triBacksub_spec`! -/
theorem yukonOutputRead_bridge {p a b : Nat}
    {c : TriBacksubCfg} {m : TriBacksubMem} {sZ state : State}
    (hv_ptr : m.v_ptr = HermiteSVP.riscvDimensionOutputBase p c.k)
    (hLv : c.L_v = HermiteSVP.outputLimbs p a b)
    (Z_basis : HermiteSVP.Basis c.k)
    (hZ_tri : Z_basis.IsUpperTriangular)
    (hZ_mem : ∀ i j : Fin c.k, i.val ≤ j.val →
      getS sZ (m.zMatEntry c i.val j.val) c.L_Z = Z_basis i j) :
    (∀ i : Fin c.k,
      getS state (m.vEntry c i.val) c.L_v = HermiteSVP.riscvDimensionOutput p c.k a b state i) ∧
    (HermiteSVP.HermiteShortVector a b Z_basis (HermiteSVP.riscvDimensionOutput p c.k a b state) →
      ∃ z_ex : Nat → Int,
        (∃ i < c.k, z_ex i ≠ 0) ∧
        ∀ i < c.k,
          getS state (m.vEntry c i) c.L_v =
            ∑ j ∈ Finset.Ico i c.k, getS sZ (m.zMatEntry c i j) c.L_Z * z_ex j) := by
  have hread : ∀ i : Fin c.k,
      getS state (m.vEntry c i.val) c.L_v = HermiteSVP.riscvDimensionOutput p c.k a b state i := by
    intro i
    unfold TriBacksubMem.vEntry
    rw [hv_ptr, hLv]
    exact yukonOutputRead_raw state i
  refine ⟨hread, fun ⟨hne, ⟨coeffs, hlin⟩, _⟩ => ?_⟩
  let z_ex : Nat → Int := fun j => if hj : j < c.k then coeffs ⟨j, hj⟩ else 0
  have hnz : ∃ i < c.k, z_ex i ≠ 0 := by
    by_contra hall
    apply hne
    funext i
    rw [hlin i]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj0 : coeffs j = 0 := by
      by_contra hjne
      exact hall ⟨j.val, j.isLt, by simp only [z_ex, j.isLt, ↓reduceDIte]; exact hjne⟩
    rw [hj0, mul_zero]
  refine ⟨z_ex, hnz, fun i hi => ?_⟩
  rw [hread ⟨i, hi⟩, hlin ⟨i, hi⟩]
  have hfin : (∑ j : Fin c.k, Z_basis ⟨i, hi⟩ j * coeffs j) =
      ∑ j ∈ Finset.range c.k,
        if hj : j < c.k then Z_basis ⟨i, hi⟩ ⟨j, hj⟩ * coeffs ⟨j, hj⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => by simp only [j.isLt, ↓reduceDIte]
  rw [hfin]
  have hsub : Finset.Ico i c.k ⊆ Finset.range c.k := fun x hx =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have ⟨hij, hjk⟩ := Finset.mem_Ico.mp hj
    simp only [hjk, ↓reduceDIte, z_ex]
    rw [hZ_mem ⟨i, hi⟩ ⟨j, hjk⟩ hij]
  · intro j hj hnot
    have hjk : j < c.k := Finset.mem_range.mp hj
    have hlt : j < i := by
      simp only [Finset.mem_Ico, not_and_or, not_le] at hnot
      omega
    simp only [hjk, ↓reduceDIte]
    rw [hZ_tri (show (⟨j, hjk⟩ : Fin c.k) < ⟨i, hi⟩ from hlt), zero_mul]

/-- Output coordinate capacity bridge: every qualifying short vector coordinate read by `getS`
strictly fits within `outputLimbs p a b` signed 64-bit limbs. -/
theorem yukonOutputRead_fits {p k a b : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 1024) (hb : 0 < b)
    {Z_basis : HermiteSVP.Basis k} (hZ : HermiteSVP.RiscvDimensionInput p Z_basis) {state : State}
    (hv : HermiteSVP.HermiteLengthBound a b Z_basis (HermiteSVP.riscvDimensionOutput p k a b state))
    (i : Fin k) :
    (getS state (HermiteSVP.riscvDimensionOutputBase p k + 8 * (i.val * HermiteSVP.outputLimbs p a b))
      (HermiteSVP.outputLimbs p a b)).natAbs < 2 ^ (64 * HermiteSVP.outputLimbs p a b - 1) := by
  rw [yukonOutputRead_raw state i]
  exact HermiteSVP.hermite_output_fits hk hkp hp hb hZ hv i

end Compressor.Adapters
