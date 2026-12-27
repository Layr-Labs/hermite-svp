import Submission.GenFPLLLSteps
import Submission.BigIntOps3
import Submission.FPEnumMath

/-!
# Layout, Frame Predicates & Stepping Helpers for Fixed-Point Fincke-Pohst (`FPEnumLayout`)

100% parameterized in `(FP_N, FP_MAX_Q, FP_P_WORDS, FP_P, FP_L_B, FP_L_BTMP, FP_L_MU, FP_L_W)`.
Reused verbatim across Milestone A (`dim-32`) and Milestone B (`dim-64..1024`).
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

-- =====================================================================
-- 1. Signed BigInt Bridge Lemmas (`bi_mul_small`, `bi_neg`, shifts, word1)
-- =====================================================================

private theorem getS_mod_eq_getU_mod (s : State) (ptr L : Nat) :
    getS s ptr L % (2 : Int) ^ (64 * L) = (getU s ptr L : Int) % (2 : Int) ^ (64 * L) :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (getS_sub_getU_mod s ptr L)

theorem bv64_toInt_ofInt {x : Int} (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x < 2 ^ 63) :
    (BitVec.ofInt 64 x).toInt = x :=
  BitVec.toInt_ofInt_eq_self (by decide) hlo hhi

/-- Equal `getU` over `L` limbs implies word-for-word `rdW` equality on `0..L-1`. -/
theorem rdW_eq_of_getU_eq {s1 s2 : State} {p1 p2 L : Nat}
    (h : getU s1 p1 L = getU s2 p2 L) :
    ∀ t < L, rdW s1 (p1 + 8 * t) = rdW s2 (p2 + 8 * t) := by
  induction L generalizing p1 p2 with
  | zero => intro t ht; omega
  | succ m ih =>
    have hsp1 := getU_split s1 p1 1 m
    have hsp2 := getU_split s2 p2 1 m
    rw [show 1 + m = m + 1 by omega] at hsp1 hsp2
    have hu1 : getU s1 p1 1 = (rdW s1 p1).toNat := by simp [getU]
    have hu2 : getU s2 p2 1 = (rdW s2 p2).toNat := by simp [getU]
    rw [hu1] at hsp1; rw [hu2] at hsp2
    have heq : (rdW s1 p1).toNat + 2 ^ 64 * getU s1 (p1 + 8) m =
        (rdW s2 p2).toNat + 2 ^ 64 * getU s2 (p2 + 8) m := by
      simpa [Nat.mul_one] using hsp1.symm.trans (h.trans hsp2)
    have hlt1 := (rdW s1 p1).isLt
    have hlt2 := (rdW s2 p2).isLt
    have hmod : (rdW s1 p1).toNat = (rdW s2 p2).toNat := by
      have h1 := congrArg (· % 2 ^ 64) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
      exact h1
    have hrest : getU s1 (p1 + 8) m = getU s2 (p2 + 8) m := by
      have h1 : 2 ^ 64 * getU s1 (p1 + 8) m = 2 ^ 64 * getU s2 (p2 + 8) m := by omega
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2 ^ 64) h1
    intro t ht
    cases t with
    | zero => simpa using BitVec.eq_of_toNat_eq hmod
    | succ t' =>
      have := ih hrest t' (by omega)
      rwa [show p1 + 8 + 8 * t' = p1 + 8 * (t' + 1) by ring,
           show p2 + 8 + 8 * t' = p2 + 8 * (t' + 1) by ring] at this

/-- `getS` of `bi_mul_small` output equals `getS * m.toNat` when it fits in signed `L` limbs. -/
theorem getS_mul_small_eq {s s' : State} {dst pa L : Nat} {m : BitVec 64} (hL : 0 < L)
    (hU : getU s' dst L = (getU s pa L * m.toNat) % 2 ^ (64 * L))
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ getS s pa L * (m.toNat : Int))
    (hhi : getS s pa L * (m.toNat : Int) < 2 ^ (64 * L - 1)) :
    getS s' dst L = getS s pa L * (m.toNat : Int) := by
  have hb := getS_bounds s' dst L hL
  refine eq_of_mod_pow64 hL ?_ hb.1 hb.2 hlo hhi
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
  have h1 := getS_mod_eq_getU_mod s' dst L
  have h2 := getS_mod_eq_getU_mod s pa L
  have hU_I : (getU s' dst L : Int) % (2 : Int) ^ (64 * L) =
      ((getU s pa L : Int) * (m.toNat : Int)) % (2 : Int) ^ (64 * L) := by
    rw [hU]; push_cast; rw [Int.emod_emod]
  have hmul : (getS s pa L * (m.toNat : Int)) % (2 : Int) ^ (64 * L) =
      ((getU s pa L : Int) * (m.toNat : Int)) % (2 : Int) ^ (64 * L) := by
    rw [Int.mul_emod, h2, ← Int.mul_emod]
  rw [h1, hU_I, hmul]

/-- `getS` of `bi_neg` output equals `-getS` when `-(2^(64*L-1)) < getS`. -/
theorem getS_neg_eq {s s' : State} {dst src L : Nat} (hL : 0 < L)
    (hU : getU s' dst L = (2 ^ (64 * L) - getU s src L) % 2 ^ (64 * L))
    (hgt : -(2 ^ (64 * L - 1) : Int) < getS s src L) :
    getS s' dst L = -getS s src L := by
  have hb := getS_bounds s' dst L hL
  have hsrc := getS_bounds s src L hL
  refine eq_of_mod_pow64 hL ?_ hb.1 hb.2 (by omega) (by omega)
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
  have h1 := getS_mod_eq_getU_mod s' dst L
  have h2 := getS_mod_eq_getU_mod s src L
  have hlt := getU_lt_pow64 s src L
  have hU_I : (getU s' dst L : Int) % (2 : Int) ^ (64 * L) =
      ((2 : Int) ^ (64 * L) - (getU s src L : Int)) % (2 : Int) ^ (64 * L) := by
    rw [hU]
    have hsub : ((2 ^ (64 * L) - getU s src L : Nat) : Int) = (2 : Int) ^ (64 * L) - (getU s src L : Int) := by
      rw [Int.ofNat_sub (le_of_lt hlt)]; push_cast; rfl
    rw [Int.natCast_emod, hsub]; push_cast; rw [Int.emod_emod]
  have hneg : (-getS s src L) % (2 : Int) ^ (64 * L) =
      ((2 : Int) ^ (64 * L) - (getU s src L : Int)) % (2 : Int) ^ (64 * L) := by
    have h1n : (-getS s src L) % (2 : Int) ^ (64 * L) = (-(getU s src L : Int)) % (2 : Int) ^ (64 * L) := by
      rw [show (-getS s src L) = (-1 : Int) * getS s src L by ring,
          show (-(getU s src L : Int)) = (-1 : Int) * (getU s src L : Int) by ring,
          Int.mul_emod, h2, ← Int.mul_emod]
    rw [h1n, show (2 : Int) ^ (64 * L) - (getU s src L : Int) = -(getU s src L : Int) + (2 : Int) ^ (64 * L) by ring,
        Int.add_emod_right]
  rw [h1, hU_I, hneg]

/-- Adding a `(L - P_words)`-limb signed value to the top `L - P_words` limbs of an `L`-limb buffer
adds `val * 2^(64 * P_words)` exactly (when the sum fits in signed `L` limbs). -/
theorem getS_add_high_limbs {s s' : State} {ptr pb P_words L : Nat}
    (hP_lt : P_words < L)
    (hlo : ∀ j < P_words, rdW s' (ptr + 8 * j) = rdW s (ptr + 8 * j))
    (hhi : getU s' (ptr + 8 * P_words) (L - P_words) =
      (getU s (ptr + 8 * P_words) (L - P_words) + getU s pb (L - P_words)) % 2 ^ (64 * (L - P_words)))
    (hfit_lo : -(2 ^ (64 * L - 1) : Int) ≤ getS s ptr L + getS s pb (L - P_words) * (2 : Int) ^ (64 * P_words))
    (hfit_hi : getS s ptr L + getS s pb (L - P_words) * (2 : Int) ^ (64 * P_words) < 2 ^ (64 * L - 1)) :
    getS s' ptr L = getS s ptr L + getS s pb (L - P_words) * (2 : Int) ^ (64 * P_words) := by
  have hL : 0 < L := by omega
  have hb := getS_bounds s' ptr L hL
  refine eq_of_mod_pow64 hL ?_ hb.1 hb.2 hfit_lo hfit_hi
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
  have h1 := getS_mod_eq_getU_mod s' ptr L
  have h2 := getS_mod_eq_getU_mod s ptr L
  have h3 := getS_mod_eq_getU_mod s pb (L - P_words)
  have hloU : getU s' ptr P_words = getU s ptr P_words := getU_eq_of_rdW_eq hlo
  have hsp' := getU_split s' ptr P_words (L - P_words)
  have hsp := getU_split s ptr P_words (L - P_words)
  rw [Nat.add_sub_of_le (le_of_lt hP_lt)] at hsp' hsp
  have hpow : (2 : Int) ^ (64 * L) = (2 : Int) ^ (64 * P_words) * (2 : Int) ^ (64 * (L - P_words)) := by
    rw [← pow_add]; congr 1; omega
  have hU_mod : (getU s' ptr L : Int) % (2 : Int) ^ (64 * L) =
      ((getU s ptr L : Int) + (getU s pb (L - P_words) : Int) * (2 : Int) ^ (64 * P_words)) % (2 : Int) ^ (64 * L) := by
    rw [hsp', hsp, hloU, hhi]
    have hq := Nat.div_add_mod (getU s (ptr + 8 * P_words) (L - P_words) + getU s pb (L - P_words)) (2 ^ (64 * (L - P_words)))
    set q := (getU s (ptr + 8 * P_words) (L - P_words) + getU s pb (L - P_words)) / 2 ^ (64 * (L - P_words))
    set r := (getU s (ptr + 8 * P_words) (L - P_words) + getU s pb (L - P_words)) % 2 ^ (64 * (L - P_words))
    have hdiff : ((getU s ptr P_words + 2 ^ (64 * P_words) * (getU s (ptr + 8 * P_words) (L - P_words) + getU s pb (L - P_words)) : Nat) : Int) =
        ((getU s ptr P_words + 2 ^ (64 * P_words) * r : Nat) : Int) + (q : Int) * (2 : Int) ^ (64 * L) := by
      have hNat : getU s ptr P_words + 2 ^ (64 * P_words) * (getU s (ptr + 8 * P_words) (L - P_words) + getU s pb (L - P_words)) =
          getU s ptr P_words + 2 ^ (64 * P_words) * r + q * (2 ^ (64 * (L - P_words)) * 2 ^ (64 * P_words)) := by
        rw [← hq]; ring
      have hpowN : 2 ^ (64 * (L - P_words)) * 2 ^ (64 * P_words) = 2 ^ (64 * L) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hpowN] at hNat
      exact_mod_cast hNat
    have heq2 : ((getU s ptr P_words + 2 ^ (64 * P_words) * getU s (ptr + 8 * P_words) (L - P_words) : Nat) : Int) +
        (getU s pb (L - P_words) : Int) * (2 : Int) ^ (64 * P_words) =
        ((getU s ptr P_words + 2 ^ (64 * P_words) * (getU s (ptr + 8 * P_words) (L - P_words) + getU s pb (L - P_words)) : Nat) : Int) := by
      push_cast; ring
    rw [heq2, hdiff, Int.add_mul_emod_self_right]
  have hmul_mod : (getS s pb (L - P_words) * (2 : Int) ^ (64 * P_words)) % (2 : Int) ^ (64 * L) =
      ((getU s pb (L - P_words) : Int) * (2 : Int) ^ (64 * P_words)) % (2 : Int) ^ (64 * L) := by
    have hsub_zero : (getS s pb (L - P_words) * (2 : Int) ^ (64 * P_words) -
        (getU s pb (L - P_words) : Int) * (2 : Int) ^ (64 * P_words)) % (2 : Int) ^ (64 * L) = 0 := by
      obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero (getS_sub_getU_mod s pb (L - P_words))
      have hfac : getS s pb (L - P_words) * (2 : Int) ^ (64 * P_words) -
          (getU s pb (L - P_words) : Int) * (2 : Int) ^ (64 * P_words) =
          (2 : Int) ^ (64 * L) * q := by
        rw [← sub_mul, hq, hpow]; ring
      rw [hfac, Int.mul_emod_right]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hsub_zero
  rw [h1, hU_mod]
  rw [Int.add_emod, ← h2, ← hmul_mod, ← Int.add_emod]

/-- Subtracting a `(L - P_words)`-limb signed value from the top `L - P_words` limbs of an `L`-limb buffer
subtracts `val * 2^(64 * P_words)` exactly (when the difference fits in signed `L` limbs). -/
theorem getS_sub_high_limbs {s s' : State} {ptr pb P_words L : Nat}
    (hP_lt : P_words < L)
    (hlo : ∀ j < P_words, rdW s' (ptr + 8 * j) = rdW s (ptr + 8 * j))
    (hhi : getU s' (ptr + 8 * P_words) (L - P_words) =
      (getU s (ptr + 8 * P_words) (L - P_words) + 2 ^ (64 * (L - P_words)) - getU s pb (L - P_words)) % 2 ^ (64 * (L - P_words)))
    (hfit_lo : -(2 ^ (64 * L - 1) : Int) ≤ getS s ptr L - getS s pb (L - P_words) * (2 : Int) ^ (64 * P_words))
    (hfit_hi : getS s ptr L - getS s pb (L - P_words) * (2 : Int) ^ (64 * P_words) < 2 ^ (64 * L - 1)) :
    getS s' ptr L = getS s ptr L - getS s pb (L - P_words) * (2 : Int) ^ (64 * P_words) := by
  have hL : 0 < L := by omega
  have hb := getS_bounds s' ptr L hL
  refine eq_of_mod_pow64 hL ?_ hb.1 hb.2 hfit_lo hfit_hi
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
  have h1 := getS_mod_eq_getU_mod s' ptr L
  have h2 := getS_mod_eq_getU_mod s ptr L
  have hloU : getU s' ptr P_words = getU s ptr P_words := getU_eq_of_rdW_eq hlo
  have hsp' := getU_split s' ptr P_words (L - P_words)
  have hsp := getU_split s ptr P_words (L - P_words)
  rw [Nat.add_sub_of_le (le_of_lt hP_lt)] at hsp' hsp
  have hpow : (2 : Int) ^ (64 * L) = (2 : Int) ^ (64 * P_words) * (2 : Int) ^ (64 * (L - P_words)) := by
    rw [← pow_add]; congr 1; omega
  have hlt_pb := getU_lt_pow64 s pb (L - P_words)
  have hU_mod : (getU s' ptr L : Int) % (2 : Int) ^ (64 * L) =
      ((getU s ptr L : Int) - (getU s pb (L - P_words) : Int) * (2 : Int) ^ (64 * P_words)) % (2 : Int) ^ (64 * L) := by
    rw [hsp', hsp, hloU, hhi]
    set M := 2 ^ (64 * (L - P_words))
    set A := getU s (ptr + 8 * P_words) (L - P_words)
    set B := getU s pb (L - P_words)
    set q := (A + M - B) / M
    set r := (A + M - B) % M
    have hq := Nat.div_add_mod (A + M - B) M
    have hNat : A + M - B = r + q * M := by rw [← hq, Nat.mul_comm, Nat.add_comm]
    have hInt : (A : Int) + (M : Int) - (B : Int) = (r : Int) + (q : Int) * (M : Int) := by
      have : ((A + M - B : Nat) : Int) = (A : Int) + (M : Int) - (B : Int) := by
        rw [Int.ofNat_sub (by omega)]; push_cast; ring
      rw [← this]; exact_mod_cast hNat
    have hsub_zero : (((getU s ptr P_words + 2 ^ (64 * P_words) * r : Nat) : Int) -
        (((getU s ptr P_words + 2 ^ (64 * P_words) * A : Nat) : Int) - (B : Int) * (2 : Int) ^ (64 * P_words))) % (2 : Int) ^ (64 * L) = 0 := by
      have hfac : ((getU s ptr P_words + 2 ^ (64 * P_words) * r : Nat) : Int) -
          (((getU s ptr P_words + 2 ^ (64 * P_words) * A : Nat) : Int) - (B : Int) * (2 : Int) ^ (64 * P_words)) =
          (2 : Int) ^ (64 * L) * (1 - (q : Int)) := by
        have hM_I : (M : Int) = (2 : Int) ^ (64 * (L - P_words)) := by simp [M]
        have hmul := congrArg (fun z : Int => (2 : Int) ^ (64 * P_words) * z) hInt
        push_cast; rw [hpow, ← hM_I]; linarith
      rw [hfac, Int.mul_emod_right]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hsub_zero
  have hmul_mod : (getS s pb (L - P_words) * (2 : Int) ^ (64 * P_words)) % (2 : Int) ^ (64 * L) =
      ((getU s pb (L - P_words) : Int) * (2 : Int) ^ (64 * P_words)) % (2 : Int) ^ (64 * L) := by
    have hsub_zero : (getS s pb (L - P_words) * (2 : Int) ^ (64 * P_words) -
        (getU s pb (L - P_words) : Int) * (2 : Int) ^ (64 * P_words)) % (2 : Int) ^ (64 * L) = 0 := by
      obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero (getS_sub_getU_mod s pb (L - P_words))
      have hfac : getS s pb (L - P_words) * (2 : Int) ^ (64 * P_words) -
          (getU s pb (L - P_words) : Int) * (2 : Int) ^ (64 * P_words) =
          (2 : Int) ^ (64 * L) * q := by
        rw [← sub_mul, hq, hpow]; ring
      rw [hfac, Int.mul_emod_right]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hsub_zero
  rw [h1, hU_mod]
  rw [Int.sub_emod, ← h2, ← hmul_mod, ← Int.sub_emod]

/-- Slicing `Ld` limbs starting at `src + 8 * shift` computes `floor(getS src L / 2^(64 * shift))`
when that quotient fits in `Ld` signed limbs. -/
theorem getS_slice_ediv {s s' : State} {dst src shift L Ld : Nat}
    (hLd : 0 < Ld) (hfit : shift + Ld ≤ L)
    (hcp : ∀ j < Ld, rdW s' (dst + 8 * j) = rdW s (src + 8 * shift + 8 * j))
    (hlo : -(2 ^ (64 * Ld - 1) : Int) ≤ getS s src L / (2 : Int) ^ (64 * shift))
    (hhi : getS s src L / (2 : Int) ^ (64 * shift) < 2 ^ (64 * Ld - 1)) :
    getS s' dst Ld = getS s src L / (2 : Int) ^ (64 * shift) := by
  have hdiv := getS_floor_div_pow2_eq (s := s) (ptr := src) (P_words := shift) (M := L) (by omega)
  have htr := getS_trunc_eq (s := s) (s' := s') (dst := dst) (src := src + 8 * shift)
    (Ls := L - shift) (Ld := Ld) hLd (by omega) hcp (by rw [hdiv]; exact hlo) (by rw [hdiv]; exact hhi)
  rw [htr, hdiv]

/-- Word 1 of a 3-limb signed integer equals `BitVec.ofInt 64 (getS / 2^64)` when `getS / 2^64` fits in `int64`. -/
theorem rdW_word1_eq_ediv64 {s : State} {ptr : Nat}
    (hlo : -(2 ^ 63 : Int) ≤ getS s ptr 3 / (2 : Int) ^ 64)
    (hhi : getS s ptr 3 / (2 : Int) ^ 64 < 2 ^ 63) :
    rdW s (ptr + 8) = BitVec.ofInt 64 (getS s ptr 3 / (2 : Int) ^ 64) ∧
    (rdW s (ptr + 8)).toInt = getS s ptr 3 / (2 : Int) ^ 64 := by
  have h1 := getS_slice_ediv (s := s) (s' := s) (dst := ptr + 8) (src := ptr) (shift := 1) (L := 3) (Ld := 1)
    (by decide) (by decide) (fun j hj => by
      have h0 : j = 0 := by omega
      subst h0; simp) (by simpa using hlo) (by simpa using hhi)
  have hgetS1 : getS s (ptr + 8) 1 = (rdW s (ptr + 8)).toInt := by
    unfold getS getU
    simp only [Finset.sum_range_one, mul_zero, add_zero, pow_zero, Nat.mul_one]
    rw [BitVec.toInt_eq_toNat_cond]
    have hlt := (rdW s (ptr + 8)).isLt
    split_ifs <;> omega
  have htoInt : (rdW s (ptr + 8)).toInt = getS s ptr 3 / (2 : Int) ^ 64 := by
    simp only [Nat.mul_one] at h1
    rw [← hgetS1, h1]
  refine ⟨?_, htoInt⟩
  apply BitVec.eq_of_toInt_eq
  rw [htoInt, bv64_toInt_ofInt hlo hhi]

/-- Words `1..2` of a 3-limb signed integer equal `getS / 2^64` as a 2-limb signed `int128`. -/
theorem getS_word12_eq_ediv64 {s s' : State} {dst src : Nat}
    (h0 : rdW s' dst = rdW s (src + 8)) (h1 : rdW s' (dst + 8) = rdW s (src + 16))
    (hlo : -(2 ^ 127 : Int) ≤ getS s src 3 / (2 : Int) ^ 64)
    (hhi : getS s src 3 / (2 : Int) ^ 64 < 2 ^ 127) :
    getS s' dst 2 = getS s src 3 / (2 : Int) ^ 64 :=
  getS_slice_ediv (s := s) (s' := s') (dst := dst) (src := src) (shift := 1) (L := 3) (Ld := 2)
    (by decide) (by decide)
    (fun j hj => by
      have hcases : j = 0 ∨ j = 1 := by omega
      rcases hcases with rfl | rfl
      · simpa using h0
      · simpa [show src + 8 + 8 = src + 16 by omega] using h1)
    (by simpa using hlo) (by simpa using hhi)

/-- Exact decomposition of a 2-limb signed integer `getS s ptr 2` into `(hi.toInt, lo.toNat)`. -/
theorem getS2_eq_hi_lo (s : State) (ptr : Nat) :
    getS s ptr 2 = (rdW s (ptr + 8)).toInt * (2 : Int) ^ 64 + ((rdW s ptr).toNat : Int) := by
  unfold getS getU
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    mul_zero, add_zero, pow_zero, Nat.mul_one]
  rw [BitVec.toInt_eq_toNat_cond]
  have hlt0 := (rdW s ptr).isLt
  have hlt1 := (rdW s (ptr + 8)).isLt
  split_ifs with h1 h2
  · push_cast; ring
  · omega
  · omega
  · push_cast; ring

/-- Signed `int128` comparison via `(hi, lo)` words (`BLT hi; BLTU lo`). -/
theorem getS2_lt_iff (s : State) (p1 p2 : Nat) :
    getS s p1 2 < getS s p2 2 ↔
      BitVec.slt (rdW s (p1 + 8)) (rdW s (p2 + 8)) = true ∨
      (rdW s (p1 + 8) = rdW s (p2 + 8) ∧ BitVec.ult (rdW s p1) (rdW s p2) = true) := by
  rw [getS2_eq_hi_lo s p1, getS2_eq_hi_lo s p2, BitVec.slt_iff_toInt_lt, BitVec.ult_iff_toNat_lt]
  have hlo1 := (rdW s p1).isLt; have hlo2 := (rdW s p2).isLt
  constructor
  · intro hlt
    rcases lt_trichotomy (rdW s (p1 + 8)).toInt (rdW s (p2 + 8)).toInt with h | h | h
    · exact Or.inl h
    · right; refine ⟨BitVec.eq_of_toInt_eq h, ?_⟩; omega
    · omega
  · rintro (h | ⟨heq, hlo⟩)
    · omega
    · rw [heq]; omega

/-- Low word of a 2-limb signed integer equals `BitVec.ofInt 64 x` whenever `x` fits in `int64`. -/
theorem rdW_of_getS2_int64 {s : State} {ptr : Nat} {x : Int}
    (h : getS s ptr 2 = x) (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x < 2 ^ 63) :
    rdW s ptr = BitVec.ofInt 64 x := by
  have heq := getS2_eq_hi_lo s ptr
  rw [h] at heq
  have hlo_lt := (rdW s ptr).isLt
  have hhi_int : (rdW s (ptr + 8)).toInt = if 0 ≤ x then 0 else -1 := by
    split_ifs with hnn <;> omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  split_ifs at hhi_int with hnn
  · have hlo_nat : ((rdW s ptr).toNat : Int) = x := by omega
    have hmod : x % ((2 ^ 64 : Nat) : Int) = x := Int.emod_eq_of_lt hnn (by omega)
    rw [hmod]; omega
  · have hlo_nat : ((rdW s ptr).toNat : Int) = x + (2 : Int) ^ 64 := by omega
    have hmod : x % ((2 ^ 64 : Nat) : Int) = x + (2 : Int) ^ 64 := by
      have h1 : (x + (2 : Int) ^ 64) % (2 : Int) ^ 64 = x + (2 : Int) ^ 64 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [Int.add_emod_right] at h1
      simpa using h1
    rw [hmod]; omega

/-- 2-limb signed integer is zero iff `lo ||| hi = 0#64`. -/
theorem getS2_eq_zero_iff (s : State) (ptr : Nat) :
    getS s ptr 2 = 0 ↔ (rdW s ptr ||| rdW s (ptr + 8)) = 0#64 := by
  rw [getS2_eq_hi_lo s ptr]
  have hlo_lt := (rdW s ptr).isLt
  constructor
  · intro h
    have h1 : (rdW s (ptr + 8)).toInt = 0 := by omega
    have h2 : (rdW s ptr).toNat = 0 := by omega
    have hb1 : rdW s (ptr + 8) = 0#64 := BitVec.eq_of_toInt_eq (by simpa using h1)
    have hb0 : rdW s ptr = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h2)
    rw [hb0, hb1]; rfl
  · intro hor
    have h0 : rdW s ptr = 0#64 := by
      apply BitVec.eq_of_getElem_eq; intro i hi
      have := congrArg (fun v : BitVec 64 => v[i]) hor
      simp at this ⊢; exact this.1
    have h1 : rdW s (ptr + 8) = 0#64 := by
      apply BitVec.eq_of_getElem_eq; intro i hi
      have := congrArg (fun v : BitVec 64 => v[i]) hor
      simp at this ⊢; exact this.2
    rw [h0, h1]; simp

/-- Exact two's-complement negation of a 2-limb signed `(lo, hi)` pair into unsigned magnitude `(lo_u, hi_u)`. -/
theorem int128_abs_limbs {x : Int} {lo hi : BitVec 64}
    (hx : x = hi.toInt * (2 : Int) ^ 64 + (lo.toNat : Int))
    (hgt : -(2 ^ 127 : Int) < x) :
    (¬ BitVec.slt hi 0#64 → (hi.toNat : Int) * (2 : Int) ^ 64 + (lo.toNat : Int) = x ∧ 0 ≤ x) ∧
    (BitVec.slt hi 0#64 = true →
      let lo_u : BitVec 64 := 0#64 - lo
      let hi_u : BitVec 64 := if lo_u = 0#64 then 0#64 - hi else (0#64 - hi) + signExtend12 (4095 : BitVec 12)
      x < 0 ∧ (hi_u.toNat : Int) * (2 : Int) ^ 64 + (lo_u.toNat : Int) = -x) := by
  have hlo_lt := lo.isLt
  have hhi_lt := hi.isLt
  have hhi_toInt := BitVec.toInt_eq_toNat_cond hi
  constructor
  · intro hge
    have hnn : 0 ≤ hi.toInt := by
      rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_zero] at hge; omega
    have hhi_eq : hi.toInt = (hi.toNat : Int) := by
      rw [hhi_toInt]; split_ifs with hc
      · rfl
      · omega
    rw [hhi_eq] at hx
    exact ⟨hx.symm, by omega⟩
  · intro hlt
    have hneg_hi : hi.toInt < 0 := by
      rwa [BitVec.slt_iff_toInt_lt, BitVec.toInt_zero] at hlt
    have hhi_eq : hi.toInt = (hi.toNat : Int) - (2 : Int) ^ 64 := by
      rw [hhi_toInt]; split_ifs with hc
      · omega
      · rfl
    have hse : (signExtend12 (4095 : BitVec 12)).toNat = 2 ^ 64 - 1 := by decide
    have hneg_x : x < 0 := by omega
    refine ⟨hneg_x, ?_⟩
    by_cases hlo0 : lo = 0#64
    · have hlo_nat : lo.toNat = 0 := by rw [hlo0]; rfl
      have hlo_u0 : (0#64 - lo : BitVec 64) = 0#64 := by rw [hlo0]; rfl
      rw [if_pos hlo_u0, hlo_u0]
      have hhi_pos : 0 < hi.toNat := by omega
      have hhi_u_nat : (0#64 - hi : BitVec 64).toNat = 2 ^ 64 - hi.toNat := by
        rw [BitVec.toNat_sub, BitVec.toNat_zero]; omega
      simp only [BitVec.toNat_zero, Nat.cast_zero, add_zero, hhi_u_nat]
      rw [Int.ofNat_sub (le_of_lt hhi_lt)]; push_cast; omega
    · have hlo_pos : 0 < lo.toNat := by
        by_contra hc; exact hlo0 (BitVec.eq_of_toNat_eq (by simp; omega))
      have hlo_u_nat : (0#64 - lo : BitVec 64).toNat = 2 ^ 64 - lo.toNat := by
        rw [BitVec.toNat_sub, BitVec.toNat_zero]; omega
      have hlo_u_ne : (0#64 - lo : BitVec 64) ≠ 0#64 := by
        intro hc; have := congrArg BitVec.toNat hc; rw [hlo_u_nat, BitVec.toNat_zero] at this; omega
      rw [if_neg hlo_u_ne]
      have hhi_pos : 0 < hi.toNat := by omega
      have hhi_neg_nat : (0#64 - hi : BitVec 64).toNat = 2 ^ 64 - hi.toNat := by
        rw [BitVec.toNat_sub, BitVec.toNat_zero]; omega
      have hhi_u_nat : ((0#64 - hi) + signExtend12 (4095 : BitVec 12)).toNat = 2 ^ 64 - hi.toNat - 1 := by
        rw [BitVec.toNat_add, hhi_neg_nat, hse]; omega
      rw [hhi_u_nat, hlo_u_nat, Int.ofNat_sub (by omega), Int.ofNat_sub (by omega), Int.ofNat_sub (by omega)]
      push_cast; omega

-- =====================================================================
-- 2. EnumLayout (`int128` xArr/bestX/hiArr), EnumPtrs & Frame Predicates
-- =====================================================================

/-- Total extra scratch words above `lay.sbEnd` used by `fp_enum_block128`. -/
def fpEnumWords : Nat :=
  16 + 7 * FP_MAX_Q + (FP_MAX_Q + 1) * FP_L_W + 2 * FP_L_W + FP_MAX_Q * FP_L_W

/-- Extended memory layout adding `fp_enum_block128` scratch buffers directly above `lay.sbEnd`. -/
structure EnumLayout (regions : MemoryRegions) (k inL outL : Nat) extends FPLayout regions k inL outL where
  henum_ok : BufOk regions toFPLayout.sbEnd fpEnumWords true
  henum_lt : toFPLayout.sbEnd + 8 * fpEnumWords < 2 ^ 64

namespace EnumLayout

variable {regions : MemoryRegions} {k inL outL : Nat} (elay : EnumLayout regions k inL outL)

def eb : Nat := elay.toFPLayout.sbEnd
def xBase : Nat := elay.eb + 128
def bestXBase : Nat := elay.xBase + 16 * FP_MAX_Q
def hiBase : Nat := elay.bestXBase + 16 * FP_MAX_Q
def nzBase : Nat := elay.hiBase + 16 * FP_MAX_Q
def remBase : Nat := elay.nzBase + 8 * FP_MAX_Q
def bestRemAddr : Nat := elay.remBase + (FP_MAX_Q + 1) * (8 * FP_L_W)
def rem0Addr : Nat := elay.bestRemAddr + 8 * FP_L_W
def sjBase : Nat := elay.rem0Addr + 8 * FP_L_W
def enumEnd : Nat := elay.sjBase + FP_MAX_Q * (8 * FP_L_W)

def xAddr (r : Nat) : Nat := elay.xBase + 16 * r
def bestXAddr (r : Nat) : Nat := elay.bestXBase + 16 * r
def hiAddr (r : Nat) : Nat := elay.hiBase + 16 * r
def nzAddr (r : Nat) : Nat := elay.nzBase + 8 * r
def remAddr (r : Nat) : Nat := elay.remBase + r * (8 * FP_L_W)
def sjAddr (r : Nat) : Nat := elay.sjBase + r * (8 * FP_L_W)

theorem enumEnd_eq : elay.enumEnd = elay.eb + 8 * fpEnumWords := by
  simp only [enumEnd, sjBase, rem0Addr, bestRemAddr, remBase, nzBase, hiBase, bestXBase, xBase, fpEnumWords]
  ring

theorem enumEnd_lt_pow64 : elay.enumEnd < 2 ^ 64 := by
  rw [elay.enumEnd_eq]; exact elay.henum_lt

theorem ehdr_ok : BufOk regions elay.eb 16 true :=
  elay.henum_ok.sub (off := 0) (n := 16) (by unfold fpEnumWords; omega)

theorem xArr_ok : BufOk regions elay.xBase (2 * FP_MAX_Q) true := by
  have h := elay.henum_ok.sub (off := 16) (n := 2 * FP_MAX_Q) (by unfold fpEnumWords; omega)
  rwa [show elay.toFPLayout.sbEnd + 8 * 16 = elay.xBase by simp [xBase, eb]] at h

theorem bestXArr_ok : BufOk regions elay.bestXBase (2 * FP_MAX_Q) true := by
  have h := elay.henum_ok.sub (off := 16 + 2 * FP_MAX_Q) (n := 2 * FP_MAX_Q) (by unfold fpEnumWords; omega)
  rwa [show elay.toFPLayout.sbEnd + 8 * (16 + 2 * FP_MAX_Q) = elay.bestXBase by simp [bestXBase, xBase, eb]; ring] at h

theorem hiArr_ok : BufOk regions elay.hiBase (2 * FP_MAX_Q) true := by
  have h := elay.henum_ok.sub (off := 16 + 4 * FP_MAX_Q) (n := 2 * FP_MAX_Q) (by unfold fpEnumWords; omega)
  rwa [show elay.toFPLayout.sbEnd + 8 * (16 + 4 * FP_MAX_Q) = elay.hiBase by simp [hiBase, bestXBase, xBase, eb]; ring] at h

theorem xAddr_ok {r : Nat} (hr : r < FP_MAX_Q) : BufOk regions (elay.xAddr r) 2 true := by
  have h := elay.xArr_ok.sub (off := 2 * r) (n := 2) (by omega)
  rwa [show elay.xBase + 8 * (2 * r) = elay.xAddr r by simp [xAddr]; ring] at h

theorem bestXAddr_ok {r : Nat} (hr : r < FP_MAX_Q) : BufOk regions (elay.bestXAddr r) 2 true := by
  have h := elay.bestXArr_ok.sub (off := 2 * r) (n := 2) (by omega)
  rwa [show elay.bestXBase + 8 * (2 * r) = elay.bestXAddr r by simp [bestXAddr]; ring] at h

theorem hiAddr_ok {r : Nat} (hr : r < FP_MAX_Q) : BufOk regions (elay.hiAddr r) 2 true := by
  have h := elay.hiArr_ok.sub (off := 2 * r) (n := 2) (by omega)
  rwa [show elay.hiBase + 8 * (2 * r) = elay.hiAddr r by simp [hiAddr]; ring] at h

theorem nzArr_ok : BufOk regions elay.nzBase FP_MAX_Q true := by
  have h := elay.henum_ok.sub (off := 16 + 6 * FP_MAX_Q) (n := FP_MAX_Q) (by unfold fpEnumWords; omega)
  rwa [show elay.toFPLayout.sbEnd + 8 * (16 + 6 * FP_MAX_Q) = elay.nzBase by simp [nzBase, hiBase, bestXBase, xBase, eb]; ring] at h

theorem remAddr_ok {r : Nat} (hr : r ≤ FP_MAX_Q) : BufOk regions (elay.remAddr r) FP_L_W true := by
  have h := elay.henum_ok.sub (off := 16 + 7 * FP_MAX_Q + r * FP_L_W) (n := FP_L_W) (by
    unfold fpEnumWords
    have : r * FP_L_W + FP_L_W ≤ (FP_MAX_Q + 1) * FP_L_W := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_right (Nat.mul_le_mul_right FP_L_W hr) FP_L_W
    omega)
  rwa [show elay.toFPLayout.sbEnd + 8 * (16 + 7 * FP_MAX_Q + r * FP_L_W) = elay.remAddr r by
    simp [remAddr, remBase, nzBase, hiBase, bestXBase, xBase, eb]; ring] at h

theorem bestRem_ok : BufOk regions elay.bestRemAddr FP_L_W true := by
  have h := elay.henum_ok.sub (off := 16 + 7 * FP_MAX_Q + (FP_MAX_Q + 1) * FP_L_W) (n := FP_L_W)
    (by unfold fpEnumWords; omega)
  rwa [show elay.toFPLayout.sbEnd + 8 * (16 + 7 * FP_MAX_Q + (FP_MAX_Q + 1) * FP_L_W) = elay.bestRemAddr by
    simp [bestRemAddr, remBase, nzBase, hiBase, bestXBase, xBase, eb]; ring] at h

theorem rem0_ok : BufOk regions elay.rem0Addr FP_L_W true := by
  have h := elay.henum_ok.sub (off := 16 + 7 * FP_MAX_Q + (FP_MAX_Q + 1) * FP_L_W + FP_L_W) (n := FP_L_W)
    (by unfold fpEnumWords; omega)
  rwa [show elay.toFPLayout.sbEnd + 8 * (16 + 7 * FP_MAX_Q + (FP_MAX_Q + 1) * FP_L_W + FP_L_W) = elay.rem0Addr by
    simp [rem0Addr, bestRemAddr, remBase, nzBase, hiBase, bestXBase, xBase, eb]; ring] at h

theorem sjAddr_ok {r : Nat} (hr : r < FP_MAX_Q) : BufOk regions (elay.sjAddr r) FP_L_W true := by
  have h := elay.henum_ok.sub
    (off := 16 + 7 * FP_MAX_Q + (FP_MAX_Q + 1) * FP_L_W + 2 * FP_L_W + r * FP_L_W) (n := FP_L_W) (by
      unfold fpEnumWords
      have : r * FP_L_W + FP_L_W ≤ FP_MAX_Q * FP_L_W := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right FP_L_W hr
      omega)
  rwa [show elay.toFPLayout.sbEnd + 8 * (16 + 7 * FP_MAX_Q + (FP_MAX_Q + 1) * FP_L_W + 2 * FP_L_W + r * FP_L_W) = elay.sjAddr r by
    simp [sjAddr, sjBase, rem0Addr, bestRemAddr, remBase, nzBase, hiBase, bestXBase, xBase, eb]; ring] at h

end EnumLayout

/-- Precomputed enum header pointers (written once at `fp_enum_block128` entry, never modified inside DFS!). -/
structure EnumPtrs {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (a b : Nat) (s : State) : Prop where
  heb : rdW s (elay.sb + 240) = BitVec.ofNat 64 elay.eb
  ha : rdW s (elay.eb + 8) = BitVec.ofNat 64 a
  hq : rdW s (elay.eb + 48) = BitVec.ofNat 64 (b - a)
  hpx : rdW s (elay.eb + 64) = BitVec.ofNat 64 elay.xBase
  hpbx : rdW s (elay.eb + 72) = BitVec.ofNat 64 elay.bestXBase
  hphi : rdW s (elay.eb + 80) = BitVec.ofNat 64 elay.hiBase
  hpnz : rdW s (elay.eb + 88) = BitVec.ofNat 64 elay.nzBase
  hprem : rdW s (elay.eb + 96) = BitVec.ofNat 64 elay.remBase
  hpbr : rdW s (elay.eb + 104) = BitVec.ofNat 64 elay.bestRemAddr
  hpr0 : rdW s (elay.eb + 112) = BitVec.ofNat 64 elay.rem0Addr
  hpsj : rdW s (elay.eb + 120) = BitVec.ofNat 64 elay.sjBase

/-- Tier 1: header & temp slots touched by BigInt subroutines inside `fp_enum_block128`. -/
def EnumScratchMod {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (a : Nat) : Prop :=
  InRange a (elay.sb + 24) (elay.sb + 64) ∨
  InRange a (elay.sb + 128) (elay.sb + 240) ∨
  a = elay.sb + 248 ∨
  InRange a elay.tb (elay.slot 20)

/-- Tier 2: memory touched by DFS subtree at level `r` (`0 ≤ r < q`). -/
def EnumLevelMod {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (r : Nat) (a : Nat) : Prop :=
  EnumScratchMod elay a ∨
  a = elay.eb + 24 ∨ a = elay.eb + 32 ∨ a = elay.eb + 40 ∨
  InRange a elay.xBase (elay.xBase + 16 * (r + 1)) ∨
  InRange a elay.bestXBase (elay.bestXBase + 16 * FP_MAX_Q) ∨
  InRange a elay.hiBase (elay.hiBase + 16 * (r + 1)) ∨
  InRange a elay.nzBase (elay.nzBase + 8 * r) ∨
  InRange a elay.remBase (elay.remBase + (r + 1) * (8 * FP_L_W)) ∨
  InRange a elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W) ∨
  InRange a elay.sjBase (elay.sjBase + (r + 1) * (8 * FP_L_W))

/-- Tier 3: all memory touched by `fp_enum_block128`. -/
def EnumAllMod {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (a : Nat) : Prop :=
  EnumScratchMod elay a ∨ a = elay.sb + 240 ∨ InRange a elay.eb elay.enumEnd

theorem enumScratchMod_to_level {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {r a : Nat} (h : EnumScratchMod elay a) :
    EnumLevelMod elay r a := Or.inl h

theorem enumLevelMod_mono {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {r1 r2 a : Nat} (hle : r1 ≤ r2)
    (h : EnumLevelMod elay r1 a) : EnumLevelMod elay r2 a := by
  unfold EnumLevelMod InRange at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩)))))))
  · have hm : (r1 + 1) * (8 * FP_L_W) ≤ (r2 + 1) * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · have hm : (r1 + 1) * (8 * FP_L_W) ≤ (r2 + 1) * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, by omega⟩)))))))))

theorem enumLevelMod_to_all {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {r a : Nat} (hr : r < FP_MAX_Q)
    (h : EnumLevelMod elay r a) : EnumAllMod elay a := by
  unfold EnumLevelMod InRange at h
  unfold EnumAllMod InRange
  have h1 : elay.xBase + 16 * (r + 1) ≤ elay.bestXBase := by simp [EnumLayout.bestXBase]; omega
  have h2 : elay.bestXBase + 16 * FP_MAX_Q = elay.hiBase := rfl
  have h3 : elay.hiBase + 16 * (r + 1) ≤ elay.nzBase := by simp [EnumLayout.nzBase]; omega
  have h4 : elay.nzBase + 8 * r ≤ elay.remBase := by simp [EnumLayout.remBase]; omega
  have h5 : elay.remBase + (r + 1) * (8 * FP_L_W) ≤ elay.bestRemAddr := by
    simp only [EnumLayout.bestRemAddr]
    have := Nat.mul_le_mul_right (8 * FP_L_W) (show r + 1 ≤ FP_MAX_Q + 1 by omega); omega
  have h6 : elay.sjBase + (r + 1) * (8 * FP_L_W) ≤ elay.enumEnd := by
    simp only [EnumLayout.enumEnd]
    have := Nat.mul_le_mul_right (8 * FP_L_W) (show r + 1 ≤ FP_MAX_Q by omega); omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase ≤ elay.bestXBase ∧ elay.bestXBase ≤ elay.hiBase ∧
      elay.hiBase ≤ elay.nzBase ∧ elay.nzBase ≤ elay.remBase ∧ elay.remBase ≤ elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧ elay.rem0Addr + 8 * FP_L_W = elay.sjBase ∧
      elay.sjBase ≤ elay.enumEnd := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩ <;>
      simp [EnumLayout.enumEnd, EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr,
            EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]
  rcases h with h|h|h|h|h|h|h|h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- `EnumLevelMod elay r` preserves `EnumPtrs`! -/
theorem enumPtrs_of_levelMod {regions : MemoryRegions} {k inL outL : Nat}
    {elay : EnumLayout regions k inL outL} {a b r : Nat} {s s' : State}
    (hr : r < FP_MAX_Q) (hp : EnumPtrs elay a b s)
    (hmem : MemExcept s s' (EnumLevelMod elay r)) :
    EnumPtrs elay a b s' := by
  have heb_ge : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hlt := elay.enumEnd_lt_pow64
  have hsb_lt := elay.sb_lt_pow64
  have hdisj_hdr : ∀ off, off ∈ ([0, 8, 16, 48, 64, 72, 80, 88, 96, 104, 112, 120] : List Nat) →
      ¬ EnumLevelMod elay r (elay.eb + off) := fun off hoff h => by
    have hoff_lt : off < 128 ∧ off ≠ 24 ∧ off ≠ 32 ∧ off ≠ 40 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    unfold EnumLevelMod EnumScratchMod InRange at h
    simp only [EnumLayout.xBase, EnumLayout.bestXBase, EnumLayout.hiBase, EnumLayout.nzBase,
      EnumLayout.remBase, EnumLayout.bestRemAddr, EnumLayout.rem0Addr, EnumLayout.sjBase,
      FPLayout.tb, FPLayout.slot] at h heb_ge
    rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
  have hdisj_240 : ¬ EnumLevelMod elay r (elay.sb + 240) := fun h => by
    unfold EnumLevelMod EnumScratchMod InRange at h
    simp only [EnumLayout.xBase, EnumLayout.bestXBase, EnumLayout.hiBase, EnumLayout.nzBase,
      EnumLayout.remBase, EnumLayout.bestRemAddr, EnumLayout.rem0Addr, EnumLayout.sjBase,
      FPLayout.tb, FPLayout.slot] at h heb_ge
    rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
  have hlt_eb : elay.eb + 128 ≤ elay.enumEnd := by
    simp only [EnumLayout.enumEnd, EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr,
      EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega
  exact {
    heb := (hmem (elay.sb + 240) (by omega) hdisj_240).trans hp.heb
    ha := (hmem (elay.eb + 8) (by omega) (hdisj_hdr 8 (by decide))).trans hp.ha
    hq := (hmem (elay.eb + 48) (by omega) (hdisj_hdr 48 (by decide))).trans hp.hq
    hpx := (hmem (elay.eb + 64) (by omega) (hdisj_hdr 64 (by decide))).trans hp.hpx
    hpbx := (hmem (elay.eb + 72) (by omega) (hdisj_hdr 72 (by decide))).trans hp.hpbx
    hphi := (hmem (elay.eb + 80) (by omega) (hdisj_hdr 80 (by decide))).trans hp.hphi
    hpnz := (hmem (elay.eb + 88) (by omega) (hdisj_hdr 88 (by decide))).trans hp.hpnz
    hprem := (hmem (elay.eb + 96) (by omega) (hdisj_hdr 96 (by decide))).trans hp.hprem
    hpbr := (hmem (elay.eb + 104) (by omega) (hdisj_hdr 104 (by decide))).trans hp.hpbr
    hpr0 := (hmem (elay.eb + 112) (by omega) (hdisj_hdr 112 (by decide))).trans hp.hpr0
    hpsj := (hmem (elay.eb + 120) (by omega) (hdisj_hdr 120 (by decide))).trans hp.hpsj
  }

-- =====================================================================
-- 3. Compact Multi-Instruction Stepping Helpers (`step_taddr_ex`, `step_eb_ptr_ex`)
-- =====================================================================

/-- Step 3-instruction `taddr(rd, slot)` sequence (`ADDI rd, x0, slot; MUL rd, rd, x18; ADD rd, x22, rd`). -/
theorem step_taddr_ex {regions : MemoryRegions} {k inL outL : Nat}
    {lay : FPLayout regions k inL outL} {s : State} {idx slot : Nat} {rd : Reg}
    {imm : BitVec 12}
    (hidx : idx + 3 < 2 ^ 40) (hrd : rd ≠ .x0) (hrd18 : rd ≠ .x18) (hrd22 : rd ≠ .x22)
    (hslot : slot < 2048) (himm : imm = BitVec.ofNat 12 slot)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W))
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 lay.tb)
    (hd0 : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd .x0 imm)))
    (hd1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.MUL rd rd .x18)))
    (hd2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.ADD rd .x22 rd))) :
    ∃ s' : State, GuardedRunsLe regions s s' 6 6 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 3)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (lay.slot slot) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hpc1, hm1, hrd1, hr1⟩ := step_li_nat_ex (idx := idx) (rd := rd) (rd_nat := slot)
    (by omega) hpc hd0 hrd himm hslot
  obtain ⟨s2, r2, hpc2, hm2, hrd2, hr2⟩ := step_mul_nat_ex (idx := idx + 1) (rd := rd)
    (by omega) hpc1 hd1 hrd1 ((hr1 .x18 hrd18.symm).trans hx18) hrd
  obtain ⟨s3, r3, hpc3, hm3, hrd3, hr3⟩ := step_add_nat_ex (idx := idx + 2) (rd := rd)
    (by omega) hpc2 hd2 ((hr2 .x22 hrd22.symm).trans ((hr1 .x22 hrd22.symm).trans hx22)) hrd2 hrd
  exact ⟨s3,
    (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono
      (by omega) (by omega),
    hpc3, hm3.trans (hm2.trans hm1), hrd3,
    fun r hr => (hr3 r hr).trans ((hr2 r hr).trans (hr1 r hr))⟩

/-- Step 2-instruction `eb_ptr(rd, ptr_slot)` (`LD rd, 240(x21); LD rd, ptr_slot(rd)`). -/
theorem step_eb_ptr_ex {regions : MemoryRegions} {k inL outL : Nat}
    {elay : EnumLayout regions k inL outL} {s : State} {idx ptr_slot val : Nat} {rd : Reg}
    {imm : BitVec 12}
    (hidx : idx + 2 < 2 ^ 40) (hrd : rd ≠ .x0)
    (hps_div : ptr_slot / 8 < 16) (hps_mod : ptr_slot % 8 = 0) (hps_lt : ptr_slot < 2048)
    (himm : imm = BitVec.ofNat 12 ptr_slot)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 elay.sb)
    (heb : rdW s (elay.sb + 240) = BitVec.ofNat 64 elay.eb)
    (hval : rdW s (elay.eb + ptr_slot) = BitVec.ofNat 64 val)
    (hd0 : (image.code[idx]?).bind decodeInstruction = some (.base (.LD rd .x21 (240 : BitVec 12))))
    (hd1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.LD rd rd imm))) :
    ∃ s' : State, GuardedRunsLe regions s s' 2 2 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 2)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 val ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have hps_w := elay.ehdr_ok.toRead.word hps_div
  have hps_eq : elay.eb + 8 * (ptr_slot / 8) = elay.eb + ptr_slot := by omega
  rw [hps_eq] at hps_w
  obtain ⟨s1, r1, hpc1, hm1, hrd1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
    (idx := idx) (addr := elay.sb + 240) (by omega) hpc hd0
    (by rw [hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 hrd
  obtain ⟨s2, r2, hpc2, hm2, hrd2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := idx + 1) (addr := elay.eb + ptr_slot) (by omega) hpc1 hd1
    (by rw [hrd1, heb, himm, bv64_add_sext12_nat hps_lt])
    hps_w.1 hps_w.2.1 hps_w.2.2 hrd
  exact ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
    hpc2, hm2.trans hm1, by rw [hrd2, rdW_of_mem_eq hm1, hval],
    fun r hr => (hr2 r hr).trans (hr1 r hr)⟩

end HermiteSVP.Gen

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

namespace HermiteSVP.Gen.Compact

open HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

def fpWordsF (k : Nat) : Nat :=
  32 + 21 * FP_L_W + 3 * (k * FP_L_W) + k * (k - 1) / 2 * FP_L_MU

/-- Compact layout: same as `FPLayout` with zero-sized `B` and `Btmp` bands. -/
structure FPLayout (regions : MemoryRegions) (k inL outL : Nat) where
  sb : Nat
  hk1 : 1 ≤ k
  hkN : k ≤ FP_N
  hsb_ok : BufOk regions sb (fpWordsF k) true
  hsb_lt : sb + 8 * fpWordsF k < 2 ^ 64

namespace FPLayout

variable {regions : MemoryRegions} {k inL outL : Nat} (lay : FPLayout regions k inL outL)

def tb : Nat := lay.sb + 256
def slot (idx : Nat) : Nat := lay.tb + idx * (8 * FP_L_W)
def bBase : Nat := lay.tb + 21 * (8 * FP_L_W)
def bStride (_ : FPLayout regions k inL outL) : Nat := 8 * FP_L_B * k
def btmpBase : Nat := lay.bBase
def dBase : Nat := lay.btmpBase
def rBase : Nat := lay.dBase + k * (8 * FP_L_W)
def muRowBase : Nat := lay.rBase + k * (8 * FP_L_W)
def muBase : Nat := lay.muRowBase + k * (8 * FP_L_W)
def sbEnd : Nat := lay.muBase + (k * (k - 1) / 2) * (8 * FP_L_MU)

def bAddr (r c : Nat) : Nat := lay.bBase + r * lay.bStride + c * (8 * FP_L_B)
def btmpAddr (c : Nat) : Nat := lay.btmpBase + c * (8 * FP_L_BTMP)
def dAddr (j : Nat) : Nat := lay.dBase + j * (8 * FP_L_W)
def rAddr (j : Nat) : Nat := lay.rBase + j * (8 * FP_L_W)
def muRowAddr (j : Nat) : Nat := lay.muRowBase + j * (8 * FP_L_W)
def muTriIdx (_ : FPLayout regions k inL outL) (a b : Nat) : Nat := a * (a - 1) / 2 + b
def muAddr (a b : Nat) : Nat := lay.muBase + lay.muTriIdx a b * (8 * FP_L_MU)

theorem sbEnd_eq : lay.sbEnd = lay.sb + 8 * (32 + 21 * FP_L_W + 3 * (k * FP_L_W) +
    k * (k - 1) / 2 * FP_L_MU) := by
  simp only [sbEnd, muBase, muRowBase, rBase, dBase, btmpBase, bBase, tb]
  ring

theorem sbEnd_lt_pow64 : lay.sbEnd < 2 ^ 64 := by
  rw [lay.sbEnd_eq]; exact lay.hsb_lt

theorem sb_lt_pow64 : lay.sb + 256 < 2 ^ 64 := by
  have h := lay.hsb_lt; unfold fpWordsF at h; omega

theorem hdr_ok : HdrOk regions lay.sb :=
  lay.hsb_ok.sub (off := 0) (n := 32) (by unfold fpWordsF; omega)

theorem slot_ok {idx w : Nat} (hw : idx + w ≤ 21) :
    BufOk regions (lay.slot idx) (w * FP_L_W) true := by
  have h := lay.hsb_ok.sub (off := 32 + idx * FP_L_W) (n := w * FP_L_W) (by
    have h1 : (idx + w) * FP_L_W ≤ 21 * FP_L_W := Nat.mul_le_mul_right _ hw
    rw [Nat.add_mul] at h1; unfold fpWordsF; omega)
  have haddr : lay.sb + 8 * (32 + idx * FP_L_W) = lay.slot idx := by
    simp only [slot, tb]; ring
  rwa [haddr] at h

theorem dAddr_ok {j : Nat} (hj : j < k) :
    BufOk regions (lay.dAddr j) FP_L_W true := by
  have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + j * FP_L_W) (n := FP_L_W) (by
    have h1 : (j + 1) * FP_L_W ≤ k * FP_L_W := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, one_mul] at h1; unfold fpWordsF; omega)
  have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + j * FP_L_W) = lay.dAddr j := by
    simp only [dAddr, dBase, btmpBase, bBase, tb]; ring
  rwa [haddr] at h

theorem muTriIdx_lt {a b : Nat} (ha : a < k) (hb : b < a) :
    lay.muTriIdx a b < k * (k - 1) / 2 := by
  unfold muTriIdx
  have h1 : a * (a - 1) / 2 + a = (a + 1) * a / 2 := by
    have hprod : (a + 1) * a = a * (a - 1) + 2 * a := by
      cases a with
      | zero => omega
      | succ n => simp; ring
    rw [hprod, Nat.add_mul_div_left _ _ (by decide)]
  have h2 : (a + 1) * a / 2 ≤ k * (k - 1) / 2 := by
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

theorem muAddr_ok {a b : Nat} (ha : a < k) (hb : b < a) :
    BufOk regions (lay.muAddr a b) FP_L_MU true := by
  have hidx := lay.muTriIdx_lt ha hb
  have h := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + 3 * (k * FP_L_W) +
    lay.muTriIdx a b * FP_L_MU) (n := FP_L_MU) (by
    have h1 : (lay.muTriIdx a b + 1) * FP_L_MU ≤ (k * (k - 1) / 2) * FP_L_MU := Nat.mul_le_mul_right _ hidx
    rw [Nat.add_mul, one_mul] at h1; unfold fpWordsF; omega)
  have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + 3 * (k * FP_L_W) +
      lay.muTriIdx a b * FP_L_MU) = lay.muAddr a b := by
    simp only [muAddr, muBase, muRowBase, rBase, dBase, btmpBase, bBase, tb]; ring
  rwa [haddr] at h

end FPLayout

/-- Compact register invariant (same 12 callee-saved registers as `FPRegs`). -/
structure FPRegs {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (s : State) : Prop where
  hx8  : s.getReg .x8  = BitVec.ofNat 64 k
  hx9  : s.getReg .x9  = BitVec.ofNat 64 FP_L_W
  hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W)
  hx19 : s.getReg .x19 = BitVec.ofNat 64 lay.bBase
  hx20 : s.getReg .x20 = BitVec.ofNat 64 lay.btmpBase
  hx21 : s.getReg .x21 = BitVec.ofNat 64 lay.sb
  hx22 : s.getReg .x22 = BitVec.ofNat 64 lay.tb
  hx23 : s.getReg .x23 = BitVec.ofNat 64 lay.dBase
  hx24 : s.getReg .x24 = BitVec.ofNat 64 lay.rBase
  hx25 : s.getReg .x25 = BitVec.ofNat 64 lay.muRowBase
  hx26 : s.getReg .x26 = BitVec.ofNat 64 lay.muBase
  hx27 : s.getReg .x27 = BitVec.ofNat 64 lay.bStride

def IsSReg (r : Reg) : Prop :=
  r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨
  r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27

theorem FPRegs.of_sregs {regions : MemoryRegions} {k inL outL : Nat}
    {lay : FPLayout regions k inL outL} {s s' : State}
    (hreg : ∀ r, IsSReg r → s'.getReg r = s.getReg r) (hr : FPRegs lay s) :
    FPRegs lay s' :=
  { hx8  := (hreg .x8  (by simp [IsSReg])).trans hr.hx8
    hx9  := (hreg .x9  (by simp [IsSReg])).trans hr.hx9
    hx18 := (hreg .x18 (by simp [IsSReg])).trans hr.hx18
    hx19 := (hreg .x19 (by simp [IsSReg])).trans hr.hx19
    hx20 := (hreg .x20 (by simp [IsSReg])).trans hr.hx20
    hx21 := (hreg .x21 (by simp [IsSReg])).trans hr.hx21
    hx22 := (hreg .x22 (by simp [IsSReg])).trans hr.hx22
    hx23 := (hreg .x23 (by simp [IsSReg])).trans hr.hx23
    hx24 := (hreg .x24 (by simp [IsSReg])).trans hr.hx24
    hx25 := (hreg .x25 (by simp [IsSReg])).trans hr.hx25
    hx26 := (hreg .x26 (by simp [IsSReg])).trans hr.hx26
    hx27 := (hreg .x27 (by simp [IsSReg])).trans hr.hx27 }

theorem FPRegs.of_leaf {regions : MemoryRegions} {k inL outL : Nat}
    {lay : FPLayout regions k inL outL} {s s' : State}
    (hreg : ∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) (hr : FPRegs lay s) :
    FPRegs lay s' :=
  { hx8  := (hreg .x8  (by decide)).trans hr.hx8
    hx9  := (hreg .x9  (by decide)).trans hr.hx9
    hx18 := (hreg .x18 (by decide)).trans hr.hx18
    hx19 := (hreg .x19 (by decide)).trans hr.hx19
    hx20 := (hreg .x20 (by decide)).trans hr.hx20
    hx21 := (hreg .x21 (by decide)).trans hr.hx21
    hx22 := (hreg .x22 (by decide)).trans hr.hx22
    hx23 := (hreg .x23 (by decide)).trans hr.hx23
    hx24 := (hreg .x24 (by decide)).trans hr.hx24
    hx25 := (hreg .x25 (by decide)).trans hr.hx25
    hx26 := (hreg .x26 (by decide)).trans hr.hx26
    hx27 := (hreg .x27 (by decide)).trans hr.hx27 }

def fpEnumWords : Nat :=
  16 + 7 * FP_MAX_Q + (FP_MAX_Q + 1) * FP_L_W + 2 * FP_L_W + FP_MAX_Q * FP_L_W

/-- Extended memory layout adding `fp_enum_block128` scratch buffers directly above `lay.sbEnd`. -/
structure EnumLayout (regions : MemoryRegions) (k inL outL : Nat) extends FPLayout regions k inL outL where
  henum_ok : BufOk regions toFPLayout.sbEnd fpEnumWords true
  henum_lt : toFPLayout.sbEnd + 8 * fpEnumWords < 2 ^ 64

namespace EnumLayout

variable {regions : MemoryRegions} {k inL outL : Nat} (elay : EnumLayout regions k inL outL)

def eb : Nat := elay.toFPLayout.sbEnd
def xBase : Nat := elay.eb + 128
def bestXBase : Nat := elay.xBase + 16 * FP_MAX_Q
def hiBase : Nat := elay.bestXBase + 16 * FP_MAX_Q
def nzBase : Nat := elay.hiBase + 16 * FP_MAX_Q
def remBase : Nat := elay.nzBase + 8 * FP_MAX_Q
def bestRemAddr : Nat := elay.remBase + (FP_MAX_Q + 1) * (8 * FP_L_W)
def rem0Addr : Nat := elay.bestRemAddr + 8 * FP_L_W
def sjBase : Nat := elay.rem0Addr + 8 * FP_L_W
def enumEnd : Nat := elay.sjBase + FP_MAX_Q * (8 * FP_L_W)

def xAddr (r : Nat) : Nat := elay.xBase + 16 * r
def bestXAddr (r : Nat) : Nat := elay.bestXBase + 16 * r
def hiAddr (r : Nat) : Nat := elay.hiBase + 16 * r
def nzAddr (r : Nat) : Nat := elay.nzBase + 8 * r
def remAddr (r : Nat) : Nat := elay.remBase + r * (8 * FP_L_W)
def sjAddr (r : Nat) : Nat := elay.sjBase + r * (8 * FP_L_W)

theorem enumEnd_eq : elay.enumEnd = elay.eb + 8 * fpEnumWords := by
  simp only [enumEnd, sjBase, rem0Addr, bestRemAddr, remBase, nzBase, hiBase, bestXBase, xBase, fpEnumWords]
  ring

theorem enumEnd_lt_pow64 : elay.enumEnd < 2 ^ 64 := by
  rw [elay.enumEnd_eq]; exact elay.henum_lt

theorem ehdr_ok : BufOk regions elay.eb 16 true :=
  elay.henum_ok.sub (off := 0) (n := 16) (by unfold fpEnumWords; omega)

theorem xArr_ok : BufOk regions elay.xBase (2 * FP_MAX_Q) true := by
  have h := elay.henum_ok.sub (off := 16) (n := 2 * FP_MAX_Q) (by unfold fpEnumWords; omega)
  rwa [show elay.toFPLayout.sbEnd + 8 * 16 = elay.xBase by simp [xBase, eb]] at h

theorem bestXArr_ok : BufOk regions elay.bestXBase (2 * FP_MAX_Q) true := by
  have h := elay.henum_ok.sub (off := 16 + 2 * FP_MAX_Q) (n := 2 * FP_MAX_Q) (by unfold fpEnumWords; omega)
  rwa [show elay.toFPLayout.sbEnd + 8 * (16 + 2 * FP_MAX_Q) = elay.bestXBase by simp [bestXBase, xBase, eb]; ring] at h

theorem hiArr_ok : BufOk regions elay.hiBase (2 * FP_MAX_Q) true := by
  have h := elay.henum_ok.sub (off := 16 + 4 * FP_MAX_Q) (n := 2 * FP_MAX_Q) (by unfold fpEnumWords; omega)
  rwa [show elay.toFPLayout.sbEnd + 8 * (16 + 4 * FP_MAX_Q) = elay.hiBase by simp [hiBase, bestXBase, xBase, eb]; ring] at h

theorem xAddr_ok {r : Nat} (hr : r < FP_MAX_Q) : BufOk regions (elay.xAddr r) 2 true := by
  have h := elay.xArr_ok.sub (off := 2 * r) (n := 2) (by omega)
  rwa [show elay.xBase + 8 * (2 * r) = elay.xAddr r by simp [xAddr]; ring] at h

theorem bestXAddr_ok {r : Nat} (hr : r < FP_MAX_Q) : BufOk regions (elay.bestXAddr r) 2 true := by
  have h := elay.bestXArr_ok.sub (off := 2 * r) (n := 2) (by omega)
  rwa [show elay.bestXBase + 8 * (2 * r) = elay.bestXAddr r by simp [bestXAddr]; ring] at h

theorem hiAddr_ok {r : Nat} (hr : r < FP_MAX_Q) : BufOk regions (elay.hiAddr r) 2 true := by
  have h := elay.hiArr_ok.sub (off := 2 * r) (n := 2) (by omega)
  rwa [show elay.hiBase + 8 * (2 * r) = elay.hiAddr r by simp [hiAddr]; ring] at h

theorem nzArr_ok : BufOk regions elay.nzBase FP_MAX_Q true := by
  have h := elay.henum_ok.sub (off := 16 + 6 * FP_MAX_Q) (n := FP_MAX_Q) (by unfold fpEnumWords; omega)
  rwa [show elay.toFPLayout.sbEnd + 8 * (16 + 6 * FP_MAX_Q) = elay.nzBase by simp [nzBase, hiBase, bestXBase, xBase, eb]; ring] at h

theorem remAddr_ok {r : Nat} (hr : r ≤ FP_MAX_Q) : BufOk regions (elay.remAddr r) FP_L_W true := by
  have h := elay.henum_ok.sub (off := 16 + 7 * FP_MAX_Q + r * FP_L_W) (n := FP_L_W) (by
    unfold fpEnumWords
    have : r * FP_L_W + FP_L_W ≤ (FP_MAX_Q + 1) * FP_L_W := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_right (Nat.mul_le_mul_right FP_L_W hr) FP_L_W
    omega)
  rwa [show elay.toFPLayout.sbEnd + 8 * (16 + 7 * FP_MAX_Q + r * FP_L_W) = elay.remAddr r by
    simp [remAddr, remBase, nzBase, hiBase, bestXBase, xBase, eb]; ring] at h

theorem bestRem_ok : BufOk regions elay.bestRemAddr FP_L_W true := by
  have h := elay.henum_ok.sub (off := 16 + 7 * FP_MAX_Q + (FP_MAX_Q + 1) * FP_L_W) (n := FP_L_W)
    (by unfold fpEnumWords; omega)
  rwa [show elay.toFPLayout.sbEnd + 8 * (16 + 7 * FP_MAX_Q + (FP_MAX_Q + 1) * FP_L_W) = elay.bestRemAddr by
    simp [bestRemAddr, remBase, nzBase, hiBase, bestXBase, xBase, eb]; ring] at h

theorem rem0_ok : BufOk regions elay.rem0Addr FP_L_W true := by
  have h := elay.henum_ok.sub (off := 16 + 7 * FP_MAX_Q + (FP_MAX_Q + 1) * FP_L_W + FP_L_W) (n := FP_L_W)
    (by unfold fpEnumWords; omega)
  rwa [show elay.toFPLayout.sbEnd + 8 * (16 + 7 * FP_MAX_Q + (FP_MAX_Q + 1) * FP_L_W + FP_L_W) = elay.rem0Addr by
    simp [rem0Addr, bestRemAddr, remBase, nzBase, hiBase, bestXBase, xBase, eb]; ring] at h

theorem sjAddr_ok {r : Nat} (hr : r < FP_MAX_Q) : BufOk regions (elay.sjAddr r) FP_L_W true := by
  have h := elay.henum_ok.sub
    (off := 16 + 7 * FP_MAX_Q + (FP_MAX_Q + 1) * FP_L_W + 2 * FP_L_W + r * FP_L_W) (n := FP_L_W) (by
      unfold fpEnumWords
      have : r * FP_L_W + FP_L_W ≤ FP_MAX_Q * FP_L_W := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right FP_L_W hr
      omega)
  rwa [show elay.toFPLayout.sbEnd + 8 * (16 + 7 * FP_MAX_Q + (FP_MAX_Q + 1) * FP_L_W + 2 * FP_L_W + r * FP_L_W) = elay.sjAddr r by
    simp [sjAddr, sjBase, rem0Addr, bestRemAddr, remBase, nzBase, hiBase, bestXBase, xBase, eb]; ring] at h

end EnumLayout

/-- Precomputed enum header pointers (written once at `fp_enum_block128` entry, never modified inside DFS!). -/
structure EnumPtrs {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (a b : Nat) (s : State) : Prop where
  heb : rdW s (elay.sb + 240) = BitVec.ofNat 64 elay.eb
  ha : rdW s (elay.eb + 8) = BitVec.ofNat 64 a
  hq : rdW s (elay.eb + 48) = BitVec.ofNat 64 (b - a)
  hpx : rdW s (elay.eb + 64) = BitVec.ofNat 64 elay.xBase
  hpbx : rdW s (elay.eb + 72) = BitVec.ofNat 64 elay.bestXBase
  hphi : rdW s (elay.eb + 80) = BitVec.ofNat 64 elay.hiBase
  hpnz : rdW s (elay.eb + 88) = BitVec.ofNat 64 elay.nzBase
  hprem : rdW s (elay.eb + 96) = BitVec.ofNat 64 elay.remBase
  hpbr : rdW s (elay.eb + 104) = BitVec.ofNat 64 elay.bestRemAddr
  hpr0 : rdW s (elay.eb + 112) = BitVec.ofNat 64 elay.rem0Addr
  hpsj : rdW s (elay.eb + 120) = BitVec.ofNat 64 elay.sjBase

/-- Tier 1: header & temp slots touched by BigInt subroutines inside `fp_enum_block128`. -/
def EnumScratchMod {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (a : Nat) : Prop :=
  InRange a (elay.sb + 24) (elay.sb + 64) ∨
  InRange a (elay.sb + 128) (elay.sb + 240) ∨
  a = elay.sb + 248 ∨
  InRange a elay.tb (elay.slot 20)

/-- Tier 2: memory touched by DFS subtree at level `r` (`0 ≤ r < q`). -/
def EnumLevelMod {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (r : Nat) (a : Nat) : Prop :=
  EnumScratchMod elay a ∨
  a = elay.eb + 24 ∨ a = elay.eb + 32 ∨ a = elay.eb + 40 ∨
  InRange a elay.xBase (elay.xBase + 16 * (r + 1)) ∨
  InRange a elay.bestXBase (elay.bestXBase + 16 * FP_MAX_Q) ∨
  InRange a elay.hiBase (elay.hiBase + 16 * (r + 1)) ∨
  InRange a elay.nzBase (elay.nzBase + 8 * r) ∨
  InRange a elay.remBase (elay.remBase + (r + 1) * (8 * FP_L_W)) ∨
  InRange a elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W) ∨
  InRange a elay.sjBase (elay.sjBase + (r + 1) * (8 * FP_L_W))

/-- Tier 3: all memory touched by `fp_enum_block128`. -/
def EnumAllMod {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (a : Nat) : Prop :=
  EnumScratchMod elay a ∨ a = elay.sb + 240 ∨ InRange a elay.eb elay.enumEnd

theorem enumScratchMod_to_level {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {r a : Nat} (h : EnumScratchMod elay a) :
    EnumLevelMod elay r a := Or.inl h

theorem enumLevelMod_mono {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {r1 r2 a : Nat} (hle : r1 ≤ r2)
    (h : EnumLevelMod elay r1 a) : EnumLevelMod elay r2 a := by
  unfold EnumLevelMod InRange at h ⊢
  rcases h with h|h|h|h|h|h|h|h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩)))))))
  · have hm : (r1 + 1) * (8 * FP_L_W) ≤ (r2 + 1) * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · have hm : (r1 + 1) * (8 * FP_L_W) ≤ (r2 + 1) * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, by omega⟩)))))))))

theorem enumLevelMod_to_all {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {r a : Nat} (hr : r < FP_MAX_Q)
    (h : EnumLevelMod elay r a) : EnumAllMod elay a := by
  unfold EnumLevelMod InRange at h
  unfold EnumAllMod InRange
  have h1 : elay.xBase + 16 * (r + 1) ≤ elay.bestXBase := by simp [EnumLayout.bestXBase]; omega
  have h2 : elay.bestXBase + 16 * FP_MAX_Q = elay.hiBase := rfl
  have h3 : elay.hiBase + 16 * (r + 1) ≤ elay.nzBase := by simp [EnumLayout.nzBase]; omega
  have h4 : elay.nzBase + 8 * r ≤ elay.remBase := by simp [EnumLayout.remBase]; omega
  have h5 : elay.remBase + (r + 1) * (8 * FP_L_W) ≤ elay.bestRemAddr := by
    simp only [EnumLayout.bestRemAddr]
    have := Nat.mul_le_mul_right (8 * FP_L_W) (show r + 1 ≤ FP_MAX_Q + 1 by omega); omega
  have h6 : elay.sjBase + (r + 1) * (8 * FP_L_W) ≤ elay.enumEnd := by
    simp only [EnumLayout.enumEnd]
    have := Nat.mul_le_mul_right (8 * FP_L_W) (show r + 1 ≤ FP_MAX_Q by omega); omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase ≤ elay.bestXBase ∧ elay.bestXBase ≤ elay.hiBase ∧
      elay.hiBase ≤ elay.nzBase ∧ elay.nzBase ≤ elay.remBase ∧ elay.remBase ≤ elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧ elay.rem0Addr + 8 * FP_L_W = elay.sjBase ∧
      elay.sjBase ≤ elay.enumEnd := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩ <;>
      simp [EnumLayout.enumEnd, EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr,
            EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]
  rcases h with h|h|h|h|h|h|h|h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- `EnumLevelMod elay r` preserves `EnumPtrs`! -/
theorem enumPtrs_of_levelMod {regions : MemoryRegions} {k inL outL : Nat}
    {elay : EnumLayout regions k inL outL} {a b r : Nat} {s s' : State}
    (hr : r < FP_MAX_Q) (hp : EnumPtrs elay a b s)
    (hmem : MemExcept s s' (EnumLevelMod elay r)) :
    EnumPtrs elay a b s' := by
  have heb_ge : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hlt := elay.enumEnd_lt_pow64
  have hsb_lt := elay.sb_lt_pow64
  have hdisj_hdr : ∀ off, off ∈ ([0, 8, 16, 48, 64, 72, 80, 88, 96, 104, 112, 120] : List Nat) →
      ¬ EnumLevelMod elay r (elay.eb + off) := fun off hoff h => by
    have hoff_lt : off < 128 ∧ off ≠ 24 ∧ off ≠ 32 ∧ off ≠ 40 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    unfold EnumLevelMod EnumScratchMod InRange at h
    simp only [EnumLayout.xBase, EnumLayout.bestXBase, EnumLayout.hiBase, EnumLayout.nzBase,
      EnumLayout.remBase, EnumLayout.bestRemAddr, EnumLayout.rem0Addr, EnumLayout.sjBase,
      FPLayout.tb, FPLayout.slot] at h heb_ge
    rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
  have hdisj_240 : ¬ EnumLevelMod elay r (elay.sb + 240) := fun h => by
    unfold EnumLevelMod EnumScratchMod InRange at h
    simp only [EnumLayout.xBase, EnumLayout.bestXBase, EnumLayout.hiBase, EnumLayout.nzBase,
      EnumLayout.remBase, EnumLayout.bestRemAddr, EnumLayout.rem0Addr, EnumLayout.sjBase,
      FPLayout.tb, FPLayout.slot] at h heb_ge
    rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
  have hlt_eb : elay.eb + 128 ≤ elay.enumEnd := by
    simp only [EnumLayout.enumEnd, EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr,
      EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega
  exact {
    heb := (hmem (elay.sb + 240) (by omega) hdisj_240).trans hp.heb
    ha := (hmem (elay.eb + 8) (by omega) (hdisj_hdr 8 (by decide))).trans hp.ha
    hq := (hmem (elay.eb + 48) (by omega) (hdisj_hdr 48 (by decide))).trans hp.hq
    hpx := (hmem (elay.eb + 64) (by omega) (hdisj_hdr 64 (by decide))).trans hp.hpx
    hpbx := (hmem (elay.eb + 72) (by omega) (hdisj_hdr 72 (by decide))).trans hp.hpbx
    hphi := (hmem (elay.eb + 80) (by omega) (hdisj_hdr 80 (by decide))).trans hp.hphi
    hpnz := (hmem (elay.eb + 88) (by omega) (hdisj_hdr 88 (by decide))).trans hp.hpnz
    hprem := (hmem (elay.eb + 96) (by omega) (hdisj_hdr 96 (by decide))).trans hp.hprem
    hpbr := (hmem (elay.eb + 104) (by omega) (hdisj_hdr 104 (by decide))).trans hp.hpbr
    hpr0 := (hmem (elay.eb + 112) (by omega) (hdisj_hdr 112 (by decide))).trans hp.hpr0
    hpsj := (hmem (elay.eb + 120) (by omega) (hdisj_hdr 120 (by decide))).trans hp.hpsj
  }

-- =====================================================================
-- 3. Compact Multi-Instruction Stepping Helpers (`step_taddr_ex`, `step_eb_ptr_ex`)


-- Section 3 copied helpers

theorem step_taddr_ex {regions : MemoryRegions} {k inL outL : Nat}
    {lay : FPLayout regions k inL outL} {s : State} {idx slot : Nat} {rd : Reg}
    {imm : BitVec 12}
    (hidx : idx + 3 < 2 ^ 40) (hrd : rd ≠ .x0) (hrd18 : rd ≠ .x18) (hrd22 : rd ≠ .x22)
    (hslot : slot < 2048) (himm : imm = BitVec.ofNat 12 slot)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W))
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 lay.tb)
    (hd0 : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd .x0 imm)))
    (hd1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.MUL rd rd .x18)))
    (hd2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.ADD rd .x22 rd))) :
    ∃ s' : State, GuardedRunsLe regions s s' 6 6 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 3)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (lay.slot slot) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hpc1, hm1, hrd1, hr1⟩ := step_li_nat_ex (idx := idx) (rd := rd) (rd_nat := slot)
    (by omega) hpc hd0 hrd himm hslot
  obtain ⟨s2, r2, hpc2, hm2, hrd2, hr2⟩ := step_mul_nat_ex (idx := idx + 1) (rd := rd)
    (by omega) hpc1 hd1 hrd1 ((hr1 .x18 hrd18.symm).trans hx18) hrd
  obtain ⟨s3, r3, hpc3, hm3, hrd3, hr3⟩ := step_add_nat_ex (idx := idx + 2) (rd := rd)
    (by omega) hpc2 hd2 ((hr2 .x22 hrd22.symm).trans ((hr1 .x22 hrd22.symm).trans hx22)) hrd2 hrd
  exact ⟨s3,
    (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono
      (by omega) (by omega),
    hpc3, hm3.trans (hm2.trans hm1), hrd3,
    fun r hr => (hr3 r hr).trans ((hr2 r hr).trans (hr1 r hr))⟩

/-- Step 2-instruction `eb_ptr(rd, ptr_slot)` (`LD rd, 240(x21); LD rd, ptr_slot(rd)`). -/
theorem step_eb_ptr_ex {regions : MemoryRegions} {k inL outL : Nat}
    {elay : EnumLayout regions k inL outL} {s : State} {idx ptr_slot val : Nat} {rd : Reg}
    {imm : BitVec 12}
    (hidx : idx + 2 < 2 ^ 40) (hrd : rd ≠ .x0)
    (hps_div : ptr_slot / 8 < 16) (hps_mod : ptr_slot % 8 = 0) (hps_lt : ptr_slot < 2048)
    (himm : imm = BitVec.ofNat 12 ptr_slot)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 elay.sb)
    (heb : rdW s (elay.sb + 240) = BitVec.ofNat 64 elay.eb)
    (hval : rdW s (elay.eb + ptr_slot) = BitVec.ofNat 64 val)
    (hd0 : (image.code[idx]?).bind decodeInstruction = some (.base (.LD rd .x21 (240 : BitVec 12))))
    (hd1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.LD rd rd imm))) :
    ∃ s' : State, GuardedRunsLe regions s s' 2 2 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 2)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 val ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have hps_w := elay.ehdr_ok.toRead.word hps_div
  have hps_eq : elay.eb + 8 * (ptr_slot / 8) = elay.eb + ptr_slot := by omega
  rw [hps_eq] at hps_w
  obtain ⟨s1, r1, hpc1, hm1, hrd1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
    (idx := idx) (addr := elay.sb + 240) (by omega) hpc hd0
    (by rw [hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 hrd
  obtain ⟨s2, r2, hpc2, hm2, hrd2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := idx + 1) (addr := elay.eb + ptr_slot) (by omega) hpc1 hd1
    (by rw [hrd1, heb, himm, bv64_add_sext12_nat hps_lt])
    hps_w.1 hps_w.2.1 hps_w.2.2 hrd
  exact ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
    hpc2, hm2.trans hm1, by rw [hrd2, rdW_of_mem_eq hm1, hval],
    fun r hr => (hr2 r hr).trans (hr1 r hr)⟩


end HermiteSVP.Gen.Compact
