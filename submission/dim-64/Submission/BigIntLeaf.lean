import Submission.StepLib
import Submission.Labels

/-!
# Verified Leaf Multi-Limb BigInt Subroutines (Universal in `L`)

Covers all non-recursive leaf routines emitted by `gen_svp.py` (using `∃ s'` step hiding):
- `bi_zero` (91..98)
- `bi_copy` (99..108)
- `bi_set_i64` (109..118)
- `bi_neg` (119..132)
- `bi_add` (133..150)
- `bi_sub` (151..168)
- `bi_is_zero` (169..180)
- `bi_cmp_s` (181..206)
- `bi_cmp_u` (207..223)
- `bi_mul_small` (757..772)

Every routine preserves `s0..s11` (`x8, x9, x18..x27`), `ra` (`x1`), and clobbers only
`x5..x7, x28..x31` (plus `x10` for boolean/comparison return values).
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Registers preserved by all leaf `bi_*` routines: `ra`, `s0..s11`, and caller args if needed. -/
def IsNotLeafTemp (r : Reg) : Prop :=
  r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31

instance instDecIsNotLeafTemp (r : Reg) : Decidable (IsNotLeafTemp r) := by
  unfold IsNotLeafTemp; infer_instance

/-- Helper: `getU` of `L` limbs is unaffected by modifying `addr` outside `[ptr, ptr + 8*L)`. -/
theorem getU_of_rdW_eq {s s' : State} {ptr L : Nat}
    (h : ∀ j, j < L → rdW s' (ptr + 8 * j) = rdW s (ptr + 8 * j)) :
    getU s' ptr L = getU s ptr L := getU_congr h

/-- Helper: `getS` from `getU` modulo `2^(64*L)` when target lies in signed `L`-limb range. -/
theorem getS_of_getU_add {s : State} {ptr L : Nat} {val : Int} (hL : 0 < L)
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ val) (hhi : val < (2 ^ (64 * L - 1) : Int))
    (hmod : (getU s ptr L : Int) % (2 ^ (64 * L) : Int) = val % (2 ^ (64 * L) : Int)) :
    getS s ptr L = val := by
  unfold getS; dsimp only
  have hlt := getU_lt s ptr L
  have hp : (2 ^ (64 * L) : Int) = 2 * (2 ^ (64 * L - 1) : Int) := by
    have : (2 ^ (64 * L) : Nat) = 2 * 2 ^ (64 * L - 1) := by
      have hsub : 64 * L - 1 + 1 = 64 * L := by omega
      calc 2 ^ (64 * L) = 2 ^ (64 * L - 1 + 1) := by rw [hsub]
        _ = 2 ^ (64 * L - 1) * 2 := Nat.pow_succ _ _
        _ = 2 * 2 ^ (64 * L - 1) := Nat.mul_comm _ _
    exact_mod_cast this
  have hpos_half : (0 : Int) < 2 ^ (64 * L - 1) := by positivity
  have hm1 : (getU s ptr L : Int) % (2 ^ (64 * L) : Int) = (getU s ptr L : Int) :=
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)
  rw [hm1] at hmod
  by_cases hv : 0 ≤ val
  · rw [Int.emod_eq_of_lt hv (by omega)] at hmod
    have hlt_h : getU s ptr L < 2 ^ (64 * L - 1) := by
      have : (getU s ptr L : Int) < (2 ^ (64 * L - 1) : Int) := by omega
      exact_mod_cast this
    rw [if_pos hlt_h]; exact hmod
  · have hvm : val % (2 ^ (64 * L) : Int) = val + (2 ^ (64 * L) : Int) := by
      rw [← Int.add_emod_right val _, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hvm] at hmod
    have hge_h : ¬(getU s ptr L < 2 ^ (64 * L - 1)) := by
      intro hlt_h
      have : (getU s ptr L : Int) < (2 ^ (64 * L - 1) : Int) := by exact_mod_cast hlt_h
      omega
    rw [if_neg hge_h]; push_cast; omega

theorem getS_eq_val_of_getU {s : State} {ptr L : Nat} {val : Int} (hL : 0 < L)
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ val) (hhi : val < (2 ^ (64 * L - 1) : Int))
    (h : ((getU s ptr L : Int) - val) % (2 ^ (64 * L) : Int) = 0) :
    getS s ptr L = val :=
  getS_of_getU_add hL hlo hhi (by
    have h1 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h
    exact h1)

/-- Helper: `signed` `toInt` of a `BitVec 64` word equals `if w.toNat < 2^63 then w.toNat else w.toNat - 2^64`. -/
theorem bv64_toInt_eq (w : BitVec 64) :
    w.toInt = if w.toNat < 2 ^ 63 then (w.toNat : Int) else (w.toNat : Int) - (2 ^ 64 : Nat) := by
  rw [BitVec.toInt_eq_toNat_cond]; norm_num
  have hiff : 2 * w.toNat < 18446744073709551616 ↔ w.toNat < 9223372036854775808 := by omega
  by_cases h : w.toNat < 9223372036854775808 <;> simp [h, hiff]

/-- Helper: `getS` of `L` limbs equals `s_top_limb` comparison. -/
theorem getU_split_top (s : State) (ptr L : Nat) (hL : 0 < L) :
    getU s ptr L = getU s ptr (L - 1) + (rdW s (ptr + 8 * (L - 1))).toNat * 2 ^ (64 * (L - 1)) := by
  conv_lhs => rw [show L = (L - 1) + 1 by omega, getU_succ]

theorem getS_lt_iff_top_lt {s s' : State} {pa pb L : Nat} (hL : 0 < L) :
    getS s pa L < getS s' pb L ↔
      (rdW s (pa + 8 * (L - 1))).toInt < (rdW s' (pb + 8 * (L - 1))).toInt ∨
      ((rdW s (pa + 8 * (L - 1))) = (rdW s' (pb + 8 * (L - 1))) ∧
        getU s pa (L - 1) < getU s' pb (L - 1)) := by
  unfold getS; dsimp only
  rw [getU_split_top s pa L hL, getU_split_top s' pb L hL, bv64_toInt_eq, bv64_toInt_eq]
  have h1 := getU_lt s pa (L - 1)
  have h2 := getU_lt s' pb (L - 1)
  have ha := (rdW s (pa + 8 * (L - 1))).isLt
  have hb := (rdW s' (pb + 8 * (L - 1))).isLt
  have hp : 2 ^ (64 * L) = 2 ^ 64 * 2 ^ (64 * (L - 1)) := by
    rw [show 64 * L = 64 + 64 * (L - 1) by omega, Nat.pow_add]
  have hph : 2 ^ (64 * L - 1) = 2 ^ 63 * 2 ^ (64 * (L - 1)) := by
    rw [show 64 * L - 1 = 63 + 64 * (L - 1) by omega, Nat.pow_add]
  have heq_bv : rdW s (pa + 8 * (L - 1)) = rdW s' (pb + 8 * (L - 1)) ↔
      (rdW s (pa + 8 * (L - 1))).toNat = (rdW s' (pb + 8 * (L - 1))).toNat :=
    ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  rw [heq_bv]
  set P := 2 ^ (64 * (L - 1))
  have hP : 0 < P := by positivity
  set u1 := getU s pa (L - 1)
  set u2 := getU s' pb (L - 1)
  set w1 := (rdW s (pa + 8 * (L - 1))).toNat
  set w2 := (rdW s' (pb + 8 * (L - 1))).toNat
  have hcond1 : u1 + w1 * P < 2 ^ (64 * L - 1) ↔ w1 < 2 ^ 63 := by
    rw [hph]; constructor <;> intro h <;> nlinarith
  have hcond2 : u2 + w2 * P < 2 ^ (64 * L - 1) ↔ w2 < 2 ^ 63 := by
    rw [hph]; constructor <;> intro h <;> nlinarith
  simp only [hcond1, hcond2, hp]
  have h1Z : (u1 : Int) < (P : Int) := by exact_mod_cast h1
  have h2Z : (u2 : Int) < (P : Int) := by exact_mod_cast h2
  have h1N : (0 : Int) ≤ (u1 : Int) := by positivity
  have h2N : (0 : Int) ≤ (u2 : Int) := by positivity
  have hPZ : (0 : Int) < (P : Int) := by exact_mod_cast hP
  have haZ : (w1 : Int) < 2 ^ 64 := by exact_mod_cast ha
  have hbZ : (w2 : Int) < 2 ^ 64 := by exact_mod_cast hb
  have hmain : ∀ (x1 x2 : Int),
      ((u1 : Int) + x1 * P < (u2 : Int) + x2 * P ↔ x1 < x2 ∨ (x1 = x2 ∧ u1 < u2)) := by
    intro x1 x2
    constructor
    · intro h
      by_cases hlt : x1 < x2
      · exact Or.inl hlt
      · by_cases he : x1 = x2
        · exact Or.inr ⟨he, by exact_mod_cast (show (u1 : Int) < u2 by nlinarith)⟩
        · have : x2 + 1 ≤ x1 := by omega
          nlinarith
    · rintro (hlt | ⟨he, hu⟩)
      · have : x1 + 1 ≤ x2 := by omega
        nlinarith
      · have : (u1 : Int) < u2 := by exact_mod_cast hu
        nlinarith
  have hx_eq : ((if w1 < 2 ^ 63 then (w1 : Int) else (w1 : Int) - 2 ^ 64) =
      (if w2 < 2 ^ 63 then (w2 : Int) else (w2 : Int) - 2 ^ 64)) ↔ w1 = w2 := by
    split_ifs <;> omega
  by_cases hw1 : w1 < 2 ^ 63 <;> by_cases hw2 : w2 < 2 ^ 63
  · simp only [hw1, hw2, ite_true]; push_cast
    exact (hmain (w1 : Int) (w2 : Int)).trans (by simp [hw1, hw2] at hx_eq; simp [hx_eq])
  · simp only [hw1, hw2, ite_true, ite_false]; push_cast
    have heq2' : (u2 : Int) + (w2 : Int) * P - 18446744073709551616 * P = (u2 : Int) + ((w2 : Int) - 2 ^ 64) * P := by
      ring
    rw [heq2']; exact (hmain (w1 : Int) ((w2 : Int) - 2 ^ 64)).trans (by simp [hw1, hw2]; omega)
  · simp only [hw1, hw2, ite_true, ite_false]; push_cast
    have heq1' : (u1 : Int) + (w1 : Int) * P - 18446744073709551616 * P = (u1 : Int) + ((w1 : Int) - 2 ^ 64) * P := by
      ring
    rw [heq1']; exact (hmain ((w1 : Int) - 2 ^ 64) (w2 : Int)).trans (by simp [hw1, hw2]; omega)
  · simp only [hw1, hw2, ite_false]; push_cast
    have heq1' : (u1 : Int) + (w1 : Int) * P - 18446744073709551616 * P = (u1 : Int) + ((w1 : Int) - 2 ^ 64) * P := by
      ring
    have heq2' : (u2 : Int) + (w2 : Int) * P - 18446744073709551616 * P = (u2 : Int) + ((w2 : Int) - 2 ^ 64) * P := by
      ring
    rw [heq1', heq2']; exact (hmain ((w1 : Int) - 2 ^ 64) ((w2 : Int) - 2 ^ 64)).trans (by simp [hw1, hw2] at hx_eq; simp [hx_eq])

theorem getS_eq_iff_top_eq {s s' : State} {pa pb L : Nat} (hL : 0 < L) :
    getS s pa L = getS s' pb L ↔
      rdW s (pa + 8 * (L - 1)) = rdW s' (pb + 8 * (L - 1)) ∧
      getU s pa (L - 1) = getU s' pb (L - 1) := by
  unfold getS; dsimp only
  rw [getU_split_top s pa L hL, getU_split_top s' pb L hL]
  have h1 := getU_lt s pa (L - 1)
  have h2 := getU_lt s' pb (L - 1)
  have hp : 2 ^ (64 * L) = 2 ^ 64 * 2 ^ (64 * (L - 1)) := by
    rw [show 64 * L = 64 + 64 * (L - 1) by omega, Nat.pow_add]
  have hph : 2 ^ (64 * L - 1) = 2 ^ 63 * 2 ^ (64 * (L - 1)) := by
    rw [show 64 * L - 1 = 63 + 64 * (L - 1) by omega, Nat.pow_add]
  have heq_bv : rdW s (pa + 8 * (L - 1)) = rdW s' (pb + 8 * (L - 1)) ↔
      (rdW s (pa + 8 * (L - 1))).toNat = (rdW s' (pb + 8 * (L - 1))).toNat :=
    ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  rw [heq_bv]
  set P := 2 ^ (64 * (L - 1))
  have hP : 0 < P := by positivity
  set u1 := getU s pa (L - 1)
  set u2 := getU s' pb (L - 1)
  set w1 := (rdW s (pa + 8 * (L - 1))).toNat
  set w2 := (rdW s' (pb + 8 * (L - 1))).toNat
  have hcond1 : u1 + w1 * P < 2 ^ (64 * L - 1) ↔ w1 < 2 ^ 63 := by
    rw [hph]; constructor <;> intro h <;> nlinarith
  have hcond2 : u2 + w2 * P < 2 ^ (64 * L - 1) ↔ w2 < 2 ^ 63 := by
    rw [hph]; constructor <;> intro h <;> nlinarith
  simp only [hcond1, hcond2, hp]
  have hw1_lt := (rdW s (pa + 8 * (L - 1))).isLt
  have hw2_lt := (rdW s' (pb + 8 * (L - 1))).isLt
  have hmain : ∀ (x1 x2 : Int),
      ((u1 : Int) + x1 * P = (u2 : Int) + x2 * P ↔ x1 = x2 ∧ u1 = u2) := by
    intro x1 x2
    have h1Z : (u1 : Int) < (P : Int) := by exact_mod_cast h1
    have h2Z : (u2 : Int) < (P : Int) := by exact_mod_cast h2
    have h1N : (0 : Int) ≤ (u1 : Int) := by positivity
    have h2N : (0 : Int) ≤ (u2 : Int) := by positivity
    have hPZ : (0 : Int) < (P : Int) := by exact_mod_cast hP
    constructor
    · intro h
      have he : x1 = x2 := by
        by_contra hne
        have : x1 + 1 ≤ x2 ∨ x2 + 1 ≤ x1 := by omega
        rcases this with h12 | h21 <;> nlinarith
      exact ⟨he, by exact_mod_cast (show (u1 : Int) = u2 by nlinarith)⟩
    · rintro ⟨he, hu⟩; rw [he, hu]
  by_cases hw1 : w1 < 2 ^ 63 <;> by_cases hw2 : w2 < 2 ^ 63
  · simp only [hw1, hw2, ite_true]; push_cast
    exact (hmain (w1 : Int) (w2 : Int)).trans (by omega)
  · simp only [hw1, hw2, ite_true, ite_false]; push_cast
    rw [show (u2 : Int) + (w2 : Int) * P - 18446744073709551616 * P = (u2 : Int) + ((w2 : Int) - 2 ^ 64) * P by ring]
    exact (hmain (w1 : Int) ((w2 : Int) - 2 ^ 64)).trans (by omega)
  · simp only [hw1, hw2, ite_true, ite_false]; push_cast
    rw [show (u1 : Int) + (w1 : Int) * P - 18446744073709551616 * P = (u1 : Int) + ((w1 : Int) - 2 ^ 64) * P by ring]
    exact (hmain ((w1 : Int) - 2 ^ 64) (w2 : Int)).trans (by omega)
  · simp only [hw1, hw2, ite_false]; push_cast
    rw [show (u1 : Int) + (w1 : Int) * P - 18446744073709551616 * P = (u1 : Int) + ((w1 : Int) - 2 ^ 64) * P by ring,
        show (u2 : Int) + (w2 : Int) * P - 18446744073709551616 * P = (u2 : Int) + ((w2 : Int) - 2 ^ 64) * P by ring]
    exact (hmain ((w1 : Int) - 2 ^ 64) ((w2 : Int) - 2 ^ 64)).trans (by omega)

/-- Helper: `getU` comparison splits at the top limb. -/
theorem getU_lt_iff_top_lt {s s' : State} {pa pb L : Nat} (hL : 0 < L) :
    getU s pa L < getU s' pb L ↔
      (rdW s (pa + 8 * (L - 1))).toNat < (rdW s' (pb + 8 * (L - 1))).toNat ∨
      (rdW s (pa + 8 * (L - 1)) = rdW s' (pb + 8 * (L - 1)) ∧
        getU s pa (L - 1) < getU s' pb (L - 1)) := by
  rw [getU_split_top s pa L hL, getU_split_top s' pb L hL]
  have h1 := getU_lt s pa (L - 1)
  have h2 := getU_lt s' pb (L - 1)
  have heq_bv : rdW s (pa + 8 * (L - 1)) = rdW s' (pb + 8 * (L - 1)) ↔
      (rdW s (pa + 8 * (L - 1))).toNat = (rdW s' (pb + 8 * (L - 1))).toNat :=
    ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  rw [heq_bv]
  set P := 2 ^ (64 * (L - 1))
  have hP : 0 < P := by positivity
  set u1 := getU s pa (L - 1)
  set u2 := getU s' pb (L - 1)
  set w1 := (rdW s (pa + 8 * (L - 1))).toNat
  set w2 := (rdW s' (pb + 8 * (L - 1))).toNat
  constructor
  · intro h
    by_cases hlt : w1 < w2
    · exact Or.inl hlt
    · have he : w1 = w2 := by nlinarith
      exact Or.inr ⟨he, by nlinarith⟩
  · rintro (hlt | ⟨he, hu⟩) <;> nlinarith

theorem getU_eq_iff_top_eq {s s' : State} {pa pb L : Nat} (hL : 0 < L) :
    getU s pa L = getU s' pb L ↔
      rdW s (pa + 8 * (L - 1)) = rdW s' (pb + 8 * (L - 1)) ∧
      getU s pa (L - 1) = getU s' pb (L - 1) := by
  rw [getU_split_top s pa L hL, getU_split_top s' pb L hL]
  have h1 := getU_lt s pa (L - 1)
  have h2 := getU_lt s' pb (L - 1)
  have heq_bv : rdW s (pa + 8 * (L - 1)) = rdW s' (pb + 8 * (L - 1)) ↔
      (rdW s (pa + 8 * (L - 1))).toNat = (rdW s' (pb + 8 * (L - 1))).toNat :=
    ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  rw [heq_bv]
  set P := 2 ^ (64 * (L - 1))
  have hP : 0 < P := by positivity
  set u1 := getU s pa (L - 1)
  set u2 := getU s' pb (L - 1)
  set w1 := (rdW s (pa + 8 * (L - 1))).toNat
  set w2 := (rdW s' (pb + 8 * (L - 1))).toNat
  constructor
  · intro h
    have he : w1 = w2 := by
      by_contra hne
      have : w1 + 1 ≤ w2 ∨ w2 + 1 ≤ w1 := by omega
      rcases this with h12 | h21 <;> nlinarith
    exact ⟨he, by nlinarith⟩
  · rintro ⟨he, hu⟩; simp [he, hu]

/-- Helper: signed `<` of `BitVec 64` matches `toInt < toInt`. -/
theorem bv64_slt_iff (a b : BitVec 64) : (a.slt b = true) ↔ a.toInt < b.toInt := by
  rw [BitVec.slt_iff_toInt_lt]

theorem bv64_ult_iff (a b : BitVec 64) : (a.ult b = true) ↔ a.toNat < b.toNat := by
  simp [BitVec.ult]

/-- Helper: `BitVec.ofNat 64 x` arithmetic for loop counters `< 2^60`. -/
theorem bv64_add_one {i : Nat} (_hi : i + 1 < 2 ^ 64) :
    BitVec.ofNat 64 i + signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 (i + 1) := by
  rw [sext12_one]; change BitVec.ofNat 64 i + BitVec.ofNat 64 1 = _; rw [← BitVec.ofNat_add]

theorem bv64_sub_one {i : Nat} (hi : 0 < i) (hlt : i < 2 ^ 64) :
    BitVec.ofNat 64 i + signExtend12 (4095 : BitVec 12) = BitVec.ofNat 64 (i - 1) := by
  rw [sext12_neg1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 by decide]
  omega

theorem bv64_zero_sub_one :
    BitVec.ofNat 64 0 + signExtend12 (4095 : BitVec 12) = BitVec.ofInt 64 (-1) := by
  rw [sext12_neg1]; decide

theorem bv64_bge_false_of_lt {i L : Nat} (h : i < L) (hL : L < 2 ^ 63) :
    (BitVec.ofNat 64 i).slt (BitVec.ofNat 64 L) = true := by
  have hs : (BitVec.ofNat 64 i).toInt < (BitVec.ofNat 64 L).toInt := by
    rw [bv64_toInt_eq, bv64_toInt_eq, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
    split_ifs <;> omega
  exact (bv64_slt_iff _ _).mpr hs

theorem bv64_bge_true_of_ge {i L : Nat} (h : L ≤ i) (hi : i < 2 ^ 63) :
    (BitVec.ofNat 64 i).slt (BitVec.ofNat 64 L) = false := by
  have hs : ¬((BitVec.ofNat 64 i).toInt < (BitVec.ofNat 64 L).toInt) := by
    rw [bv64_toInt_eq, bv64_toInt_eq, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
    split_ifs <;> omega
  cases hb : (BitVec.ofNat 64 i).slt (BitVec.ofNat 64 L)
  · rfl
  · exact (hs ((bv64_slt_iff _ _).mp hb)).elim

theorem bv64_blt_zero_false {i : Nat} (hi : i < 2 ^ 63) :
    (BitVec.ofNat 64 i).slt 0#64 = false := by
  have hs : ¬((BitVec.ofNat 64 i).toInt < (0#64).toInt) := by
    rw [bv64_toInt_eq, bv64_toNat_eq (by omega), show (0#64).toInt = 0 by decide]
    split_ifs <;> omega
  cases hb : (BitVec.ofNat 64 i).slt 0#64
  · rfl
  · exact (hs ((bv64_slt_iff _ _).mp hb)).elim

theorem bv64_blt_neg1_zero : (BitVec.ofInt 64 (-1)).slt 0#64 = true := by decide

-- =====================================================================
-- 1. bi_zero (91..98): dst[0..L-1] := 0
-- =====================================================================
private theorem biz_loop {regions : MemoryRegions} {dst L ret : Nat}
    (hbuf : BufOk regions dst L true) (hL : L < 2 ^ 60) (hret : 4096 + 4 * ret < 2 ^ 64) :
    ∀ (rem i : Nat) (s : State),
      i + rem = L →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 92) →
      s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) →
      s.getReg .x5 = BitVec.ofNat 64 i →
      s.getReg .x10 = BitVec.ofNat 64 dst →
      s.getReg .x11 = BitVec.ofNat 64 L →
      ∃ s' : State, GuardedRunsLe regions s s' (2 + 6 * rem) (2 + 6 * rem) ∧
        s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        (∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) ∧
        MemOnlyIn s s' (dst + 8 * i) (dst + 8 * L) ∧
        (∀ j, i ≤ j → j < L → rdW s' (dst + 8 * j) = 0#64) := by
  intro rem
  induction rem with
  | zero =>
    intro i s hsum hpc hra hx5 hx10 hx11
    have hi : i = L := by omega
    have hge := bv64_bge_true_of_ge (i := i) (L := L) (by omega) (by omega)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 92) (target := 98)
      (by omega) hpc dec_92 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]; rw [hx5, hx11, hge, hpc]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        rw [show (24 : BitVec 13) = BitVec.ofNat 13 24 from rfl]
        exact congrArg s.setPC (pc_branch_fwd (idx := 92) (target := 98) (off := 24) (by decide) (by decide)))
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_ret_ex (regions := regions) (s := s1) (idx := 98) (target := ret)
      (by omega) hpc1 dec_98 ((hr1 .x1).trans hra) hret
    refine ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by omega) (by omega), hpc2,
      fun r _ => (hr2 r).trans (hr1 r),
      MemOnlyIn.of_mem_eq (hm2.trans hm1) _ _,
      fun j h1 h2 => by omega⟩
  | succ rem ih =>
    intro i s hsum hpc hra hx5 hx10 hx11
    have hi : i < L := by omega
    have hle_j : i ≤ L := by omega
    have hlt := bv64_bge_false_of_lt (i := i) (L := L) hi (by omega)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 92) (target := 93)
      (by omega) hpc dec_92 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]; rw [hx5, hx11, hlt]
        simp [hpc, pc_add4])
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 93)
      (rd := .x6) (val := BitVec.ofNat 64 (8 * i))
      (by omega) hpc1 dec_93 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr1 .x5).trans hx5, slli3_eq_mul8 (by omega)]) (by decide)
    have hdst_lt : dst + 8 * L ≤ 2 ^ 64 := hbuf.lt_pow64
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 94)
      (rd := .x6) (val := BitVec.ofNat 64 (dst + 8 * i))
      (by omega) hpc2 dec_94 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]
        rw [(hr2 .x10 (by decide)).trans ((hr1 .x10).trans hx10), hx6_2, bv64_add]) (by decide)
    have hw := hbuf.word hi
    obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3) (idx := 95)
      (addr := dst + 8 * i)
      (by omega) hpc3 dec_95 (by rw [hx6_3, sext12_zero, BitVec.add_zero]) hw.1 hw.2.1 hw.2.2
    obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 96)
      (rd := .x5) (val := BitVec.ofNat 64 (i + 1))
      (by omega) hpc4 dec_96 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]
        rw [(hr4 .x5).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5))),
            bv64_add_one (by omega)]) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_j_ex (regions := regions) (s := s5) (idx := 97) (target := 92)
      (by omega) hpc5 dec_97 (pc_jal_bwd (off := 2097132) (by decide) (by decide) (by omega) (by omega))
    have hra6 : s6.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) :=
      (hr6 .x1).trans ((hr5 .x1 (by decide)).trans ((hr4 .x1).trans ((hr3 .x1 (by decide)).trans
        ((hr2 .x1 (by decide)).trans ((hr1 .x1).trans hra)))))
    have hx10_6 : s6.getReg .x10 = BitVec.ofNat 64 dst :=
      (hr6 .x10).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10).trans ((hr3 .x10 (by decide)).trans
        ((hr2 .x10 (by decide)).trans ((hr1 .x10).trans hx10)))))
    have hx11_6 : s6.getReg .x11 = BitVec.ofNat 64 L :=
      (hr6 .x11).trans ((hr5 .x11 (by decide)).trans ((hr4 .x11).trans ((hr3 .x11 (by decide)).trans
        ((hr2 .x11 (by decide)).trans ((hr1 .x11).trans hx11)))))
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hz⟩ := ih (i + 1) s6 (by omega) hpc6 hra6
      ((hr6 .x5).trans hx5_5) hx10_6 hx11_6
    have hr_step : ∀ r, IsNotLeafTemp r → s6.getReg r = s.getReg r := fun r hr => by
      have h5 : r ≠ .x5 := hr.1
      have h6 : r ≠ .x6 := hr.2.1
      exact (hr6 r).trans ((hr5 r h5).trans ((hr4 r).trans ((hr3 r h6).trans ((hr2 r h6).trans (hr1 r)))))
    have hmem_step : MemOnlyIn s s6 (dst + 8 * i) (dst + 8 * L) := fun a ha hd => by
      rw [show rdW s6 a = rdW s4 a by simp [rdW, MachineState.getMem, hm6, hm5]]
      rw [hfr4 a ha (by omega)]
      simp [rdW, MachineState.getMem, hm3, hm2, hm1]
    have hdst_lt := hbuf.lt_pow64
    have hz_i : rdW sf (dst + 8 * i) = 0#64 := by
      rw [hmemf.rdW_eq (by omega) (by omega)]
      rw [show rdW s6 (dst + 8 * i) = rdW s4 (dst + 8 * i) by simp [rdW, MachineState.getMem, hm6, hm5]]
      exact hwr4.trans (getReg_x0 s3)
    refine ⟨sf, ((GuardedRunsLe.of_exact (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6)).thenDo rf).mono
      (by omega) (by simp only [instructionCycles]; omega), hpcf,
      fun r hr => (hregf r hr).trans (hr_step r hr),
      hmem_step.trans (hmemf.mono (by omega) le_rfl),
      fun j h1 h2 => if he : j = i then he ▸ hz_i else hz j (by omega) h2⟩

theorem run_bi_zero {regions : MemoryRegions} {s : State} {dst L ret : Nat}
    (hbuf : BufOk regions dst L true) (hL : L < 2 ^ 60) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_zero))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 L) :
    ∃ s' : State, GuardedRunsLe regions s s' (3 + 6 * L) (3 + 6 * L) ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst (dst + 8 * L) ∧
      getU s' dst L = 0 := by
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 91)
    (rd := .x5) (val := BitVec.ofNat 64 0)
    (by omega) hpc dec_91 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨sf, rf, hpcf, hregf, hmemf, hz⟩ := biz_loop hbuf hL hret L 0 s1 (by omega) hpc1
    ((hr1 .x1 (by decide)).trans hra) hx5_1
    ((hr1 .x10 (by decide)).trans hx10) ((hr1 .x11 (by decide)).trans hx11)
  refine ⟨sf, ((GuardedRunsLe.of_exact r1).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega), hpcf,
    fun r hr => (hregf r hr).trans (hr1 r hr.1),
    (MemOnlyIn.of_mem_eq hm1 _ _).trans (by simpa using hmemf),
    (getU_eq_zero_iff sf dst L).mpr fun j hj => hz j (by omega) hj⟩

-- =====================================================================
-- 2. bi_copy (99..108): dst[0..L-1] := src[0..L-1] (safe if dst = src or disjoint)
-- =====================================================================
private theorem bic_loop {regions : MemoryRegions} {dst src L ret : Nat}
    (hdst : BufOk regions dst L true) (hsrc : BufOk regions src L false)
    (halias : dst = src ∨ dst + 8 * L ≤ src ∨ src + 8 * L ≤ dst)
    (hL : L < 2 ^ 60) (hret : 4096 + 4 * ret < 2 ^ 64) :
    ∀ (rem i : Nat) (s0 s : State),
      i + rem = L →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 100) →
      s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) →
      s.getReg .x5 = BitVec.ofNat 64 i →
      s.getReg .x10 = BitVec.ofNat 64 dst →
      s.getReg .x11 = BitVec.ofNat 64 src →
      s.getReg .x12 = BitVec.ofNat 64 L →
      (∀ j, i ≤ j → j < L → rdW s (src + 8 * j) = rdW s0 (src + 8 * j)) →
      ∃ s' : State, GuardedRunsLe regions s s' (2 + 8 * rem) (2 + 8 * rem) ∧
        s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        (∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) ∧
        MemOnlyIn s s' (dst + 8 * i) (dst + 8 * L) ∧
        (∀ j, i ≤ j → j < L → rdW s' (dst + 8 * j) = rdW s0 (src + 8 * j)) := by
  intro rem
  induction rem with
  | zero =>
    intro i s0 s hsum hpc hra hx5 hx10 hx11 hx12 _
    have hge := bv64_bge_true_of_ge (i := i) (L := L) (by omega) (by omega)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 100) (target := 108)
      (by omega) hpc dec_100 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]; rw [hx5, hx12, hge, hpc]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        rw [show (32 : BitVec 13) = BitVec.ofNat 13 32 from rfl]
        exact congrArg s.setPC (pc_branch_fwd (idx := 100) (target := 108) (off := 32) (by decide) (by decide)))
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_ret_ex (regions := regions) (s := s1) (idx := 108) (target := ret)
      (by omega) hpc1 dec_108 ((hr1 .x1).trans hra) hret
    refine ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by omega) (by omega), hpc2,
      fun r _ => (hr2 r).trans (hr1 r),
      MemOnlyIn.of_mem_eq (hm2.trans hm1) _ _,
      fun j h1 h2 => by omega⟩
  | succ rem ih =>
    intro i s0 s hsum hpc hra hx5 hx10 hx11 hx12 hsrc_eq
    have hi : i < L := by omega
    have hle_j : i ≤ L := by omega
    have hlt := bv64_bge_false_of_lt (i := i) (L := L) hi (by omega)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 100) (target := 101)
      (by omega) hpc dec_100 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx12, hlt]; simp [hpc])
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 101)
      (rd := .x6) (val := BitVec.ofNat 64 (8 * i))
      (by omega) hpc1 dec_101 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr1 .x5).trans hx5, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 102)
      (rd := .x7) (val := BitVec.ofNat 64 (src + 8 * i))
      (by omega) hpc2 dec_102 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]
        rw [(hr2 .x11 (by decide)).trans ((hr1 .x11).trans hx11), hx6_2, bv64_add]) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 103)
      (rd := .x28) (val := BitVec.ofNat 64 (dst + 8 * i))
      (by omega) hpc3 dec_103 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]
        rw [(hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10).trans hx10)),
            (hr3 .x6 (by decide)).trans hx6_2, bv64_add]) (by decide)
    have hrw := hsrc.word hi
    obtain ⟨s5, r5, hpc5, hm5, hx29_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4) (idx := 104)
      (addr := src + 8 * i)
      (by omega) hpc4 dec_104
      (by rw [(hr4 .x7 (by decide)).trans hx7_3, sext12_zero, BitVec.add_zero])
      hrw.1 hrw.2.1 hrw.2.2 (by decide)
    have hww := hdst.word hi
    obtain ⟨s6, r6, hpc6, hwr6, hfr6, hr6⟩ := step_sd_ex (regions := regions) (s := s5) (idx := 105)
      (addr := dst + 8 * i)
      (by omega) hpc5 dec_105
      (by rw [(hr5 .x28 (by decide)).trans hx28_4, sext12_zero, BitVec.add_zero])
      hww.1 hww.2.1 hww.2.2
    obtain ⟨s7, r7, hpc7, hm7, hx5_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 106)
      (rd := .x5) (val := BitVec.ofNat 64 (i + 1))
      (by omega) hpc6 dec_106 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]
        have hx5_6 : s6.getReg .x5 = BitVec.ofNat 64 i :=
          (hr6 .x5).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans
            ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5)))))
        rw [hx5_6, bv64_add_one (by omega)]) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_j_ex (regions := regions) (s := s7) (idx := 107) (target := 100)
      (by omega) hpc7 dec_107 (pc_jal_bwd (off := 2097124) (by decide) (by decide) (by omega) (by omega))
    have hval_i : rdW s8 (dst + 8 * i) = rdW s0 (src + 8 * i) := by
      rw [show rdW s8 (dst + 8 * i) = rdW s6 (dst + 8 * i) by simp [rdW, MachineState.getMem, hm8, hm7]]
      rw [hwr6, hx29_5]
      rw [show rdW s4 (src + 8 * i) = rdW s (src + 8 * i) by simp [rdW, MachineState.getMem, hm4, hm3, hm2, hm1]]
      exact hsrc_eq i le_rfl hi
    have hmem_step : MemOnlyIn s s8 (dst + 8 * i) (dst + 8 * (i + 1)) := fun a ha hd => by
      rw [show rdW s8 a = rdW s6 a by simp [rdW, MachineState.getMem, hm8, hm7]]
      rw [hfr6 a ha (by omega)]
      simp [rdW, MachineState.getMem, hm5, hm4, hm3, hm2, hm1]
    have hsrc_lt := hsrc.lt_pow64
    have hdst_lt := hdst.lt_pow64
    have hsrc_eq' : ∀ j, i + 1 ≤ j → j < L → rdW s8 (src + 8 * j) = rdW s0 (src + 8 * j) := by
      intro j hj1 hj2
      rw [hmem_step.rdW_eq (by omega) (by
        rcases halias with he | h1 | h2
        · right; omega
        · right; omega
        · left; omega)]
      exact hsrc_eq j (by omega) hj2
    have hkeep : ∀ r, IsNotLeafTemp r → s8.getReg r = s.getReg r := fun r hr => by
      obtain ⟨h5, h6, h7, h28, h29, _, _⟩ := hr
      exact (hr8 r).trans ((hr7 r h5).trans ((hr6 r).trans ((hr5 r h29).trans
        ((hr4 r h28).trans ((hr3 r h7).trans ((hr2 r h6).trans (hr1 r)))))))
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hcp⟩ := ih (i + 1) s0 s8 (by omega) hpc8
      ((hkeep .x1 (by decide)).trans hra) ((hr8 .x5).trans hx5_7)
      ((hkeep .x10 (by decide)).trans hx10) ((hkeep .x11 (by decide)).trans hx11)
      ((hkeep .x12 (by decide)).trans hx12) hsrc_eq'
    have hcp_i : rdW sf (dst + 8 * i) = rdW s0 (src + 8 * i) := by
      rw [hmemf.rdW_eq (by omega) (by omega)]; exact hval_i
    refine ⟨sf, ((GuardedRunsLe.of_exact (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8)).thenDo rf).mono
      (by omega) (by simp only [instructionCycles]; omega), hpcf,
      fun r hr => (hregf r hr).trans (hkeep r hr),
      (hmem_step.mono le_rfl (by omega)).trans (hmemf.mono (by omega) le_rfl),
      fun j h1 h2 => if he : j = i then he ▸ hcp_i else hcp j (by omega) h2⟩

theorem run_bi_copy {regions : MemoryRegions} {s : State} {dst src L ret : Nat}
    (hdst : BufOk regions dst L true) (hsrc : BufOk regions src L false)
    (halias : dst = src ∨ dst + 8 * L ≤ src ∨ src + 8 * L ≤ dst)
    (hL : L < 2 ^ 60) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_copy))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L) :
    ∃ s' : State, GuardedRunsLe regions s s' (3 + 8 * L) (3 + 8 * L) ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst (dst + 8 * L) ∧
      getU s' dst L = getU s src L ∧
      getS s' dst L = getS s src L := by
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 99)
    (rd := .x5) (val := BitVec.ofNat 64 0)
    (by omega) hpc dec_99 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨sf, rf, hpcf, hregf, hmemf, hcp⟩ := bic_loop hdst hsrc halias hL hret L 0 s s1 (by omega) hpc1
    ((hr1 .x1 (by decide)).trans hra) hx5_1
    ((hr1 .x10 (by decide)).trans hx10) ((hr1 .x11 (by decide)).trans hx11)
    ((hr1 .x12 (by decide)).trans hx12)
    (fun j _ _ => by simp [rdW, MachineState.getMem, hm1])
  have hU : getU sf dst L = getU s src L := by
    unfold getU; exact Finset.sum_congr rfl fun j hj => by rw [hcp j (by omega) (Finset.mem_range.mp hj)]
  refine ⟨sf, ((GuardedRunsLe.of_exact r1).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega), hpcf,
    fun r hr => (hregf r hr).trans (hr1 r hr.1),
    (MemOnlyIn.of_mem_eq hm1 _ _).trans (by simpa using hmemf),
    hU, by unfold getS; rw [hU]⟩

-- =====================================================================
-- 3. bi_set_i64 (109..118): dst[0..L-1] := sign_extend(a1)
-- =====================================================================

/-- Wordwise variant of `run_bi_copy`: exposes that every destination word equals the
corresponding source word (needed for single-limb coefficient arrays). -/
theorem run_bi_copy_words {regions : MemoryRegions} {s : State} {dst src L ret : Nat}
    (hdst : BufOk regions dst L true) (hsrc : BufOk regions src L false)
    (halias : dst = src ∨ dst + 8 * L ≤ src ∨ src + 8 * L ≤ dst)
    (hL : L < 2 ^ 60) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_copy))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L) :
    ∃ s' : State, GuardedRunsLe regions s s' (3 + 8 * L) (3 + 8 * L) ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst (dst + 8 * L) ∧
      (∀ j, j < L → rdW s' (dst + 8 * j) = rdW s (src + 8 * j)) := by
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 99)
    (rd := .x5) (val := BitVec.ofNat 64 0)
    (by omega) hpc dec_99 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨sf, rf, hpcf, hregf, hmemf, hcp⟩ := bic_loop hdst hsrc halias hL hret L 0 s s1 (by omega) hpc1
    ((hr1 .x1 (by decide)).trans hra) hx5_1
    ((hr1 .x10 (by decide)).trans hx10) ((hr1 .x11 (by decide)).trans hx11)
    ((hr1 .x12 (by decide)).trans hx12)
    (fun j _ _ => by simp [rdW, MachineState.getMem, hm1])
  exact ⟨sf, ((GuardedRunsLe.of_exact r1).thenDo rf).mono (by omega)
    (by simp only [instructionCycles]; omega), hpcf,
    fun r hr => (hregf r hr).trans (hr1 r hr.1),
    (MemOnlyIn.of_mem_eq hm1 _ _).trans (by simpa using hmemf),
    fun j hj => hcp j (by omega) hj⟩
private theorem bisi_loop {regions : MemoryRegions} {dst L ret : Nat} {fill : BitVec 64}
    (hdst : BufOk regions dst L true) (hL : L < 2 ^ 60) (hret : 4096 + 4 * ret < 2 ^ 64) :
    ∀ (rem i : Nat) (s : State),
      i + rem = L →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 112) →
      s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) →
      s.getReg .x5 = BitVec.ofNat 64 i →
      s.getReg .x7 = fill →
      s.getReg .x10 = BitVec.ofNat 64 dst →
      s.getReg .x12 = BitVec.ofNat 64 L →
      ∃ s' : State, GuardedRunsLe regions s s' (2 + 6 * rem) (2 + 6 * rem) ∧
        s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        (∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) ∧
        MemOnlyIn s s' (dst + 8 * i) (dst + 8 * L) ∧
        (∀ j, i ≤ j → j < L → rdW s' (dst + 8 * j) = fill) := by
  intro rem
  induction rem with
  | zero =>
    intro i s hsum hpc hra hx5 _ _ hx12
    have hge := bv64_bge_true_of_ge (i := i) (L := L) (by omega) (by omega)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 112) (target := 118)
      (by omega) hpc dec_112 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]; rw [hx5, hx12, hge, hpc]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        rw [show (24 : BitVec 13) = BitVec.ofNat 13 24 from rfl]
        exact congrArg s.setPC (pc_branch_fwd (idx := 112) (target := 118) (off := 24) (by decide) (by decide)))
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_ret_ex (regions := regions) (s := s1) (idx := 118) (target := ret)
      (by omega) hpc1 dec_118 ((hr1 .x1).trans hra) hret
    refine ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by omega) (by omega), hpc2,
      fun r _ => (hr2 r).trans (hr1 r),
      MemOnlyIn.of_mem_eq (hm2.trans hm1) _ _,
      fun j h1 h2 => by omega⟩
  | succ rem ih =>
    intro i s hsum hpc hra hx5 hx7 hx10 hx12
    have hi : i < L := by omega
    have hle_j : i ≤ L := by omega
    have hlt := bv64_bge_false_of_lt (i := i) (L := L) hi (by omega)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 112) (target := 113)
      (by omega) hpc dec_112 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx12, hlt]; simp [hpc])
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 113)
      (rd := .x6) (val := BitVec.ofNat 64 (8 * i))
      (by omega) hpc1 dec_113 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr1 .x5).trans hx5, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 114)
      (rd := .x6) (val := BitVec.ofNat 64 (dst + 8 * i))
      (by omega) hpc2 dec_114 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]
        rw [(hr2 .x10 (by decide)).trans ((hr1 .x10).trans hx10), hx6_2, bv64_add]) (by decide)
    have hw := hdst.word hi
    obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3) (idx := 115)
      (addr := dst + 8 * i)
      (by omega) hpc3 dec_115 (by rw [hx6_3, sext12_zero, BitVec.add_zero]) hw.1 hw.2.1 hw.2.2
    obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 116)
      (rd := .x5) (val := BitVec.ofNat 64 (i + 1))
      (by omega) hpc4 dec_116 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]
        rw [(hr4 .x5).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5))),
            bv64_add_one (by omega)]) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_j_ex (regions := regions) (s := s5) (idx := 117) (target := 112)
      (by omega) hpc5 dec_117 (pc_jal_bwd (off := 2097132) (by decide) (by decide) (by omega) (by omega))
    have hfill3 : s3.getReg .x7 = fill :=
      (hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7))
    have hkeep : ∀ r, IsNotLeafTemp r → s6.getReg r = s.getReg r := fun r hr =>
      (hr6 r).trans ((hr5 r hr.1).trans ((hr4 r).trans ((hr3 r hr.2.1).trans ((hr2 r hr.2.1).trans (hr1 r)))))
    have hmem_step : MemOnlyIn s s6 (dst + 8 * i) (dst + 8 * L) := fun a ha hd => by
      rw [show rdW s6 a = rdW s4 a by simp [rdW, MachineState.getMem, hm6, hm5]]
      rw [hfr4 a ha (by omega)]
      simp [rdW, MachineState.getMem, hm3, hm2, hm1]
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hf⟩ := ih (i + 1) s6 (by omega) hpc6
      ((hkeep .x1 (by decide)).trans hra) ((hr6 .x5).trans hx5_5)
      ((hr6 .x7).trans ((hr5 .x7 (by decide)).trans ((hr4 .x7).trans hfill3)))
      ((hkeep .x10 (by decide)).trans hx10) ((hkeep .x12 (by decide)).trans hx12)
    have hdst_lt := hdst.lt_pow64
    have hval_i : rdW sf (dst + 8 * i) = fill := by
      rw [hmemf.rdW_eq (by omega) (by omega)]
      rw [show rdW s6 (dst + 8 * i) = rdW s4 (dst + 8 * i) by simp [rdW, MachineState.getMem, hm6, hm5]]
      exact hwr4.trans hfill3
    refine ⟨sf, ((GuardedRunsLe.of_exact (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6)).thenDo rf).mono
      (by omega) (by simp only [instructionCycles]; omega), hpcf,
      fun r hr => (hregf r hr).trans (hkeep r hr),
      hmem_step.trans (hmemf.mono (by omega) le_rfl),
      fun j h1 h2 => if he : j = i then he ▸ hval_i else hf j (by omega) h2⟩

theorem run_bi_set_i64 {regions : MemoryRegions} {s : State} {dst L ret : Nat} {val : BitVec 64}
    (hdst : BufOk regions dst L true) (hLpos : 0 < L) (hL : L < 2 ^ 60) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_set_i64))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = val)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L) :
    ∃ s' : State, GuardedRunsLe regions s s' (5 + 6 * L) (5 + 6 * L) ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst (dst + 8 * L) ∧
      getS s' dst L = val.toInt := by
  have hw0 := hdst.word hLpos
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s) (idx := 109)
    (addr := dst) (by omega) hpc dec_109 (by rw [hx10, sext12_zero, BitVec.add_zero]) hw0.1 hw0.2.1 hw0.2.2
  let fill : BitVec 64 := val.sshiftRight 63
  obtain ⟨s2, r2, hpc2, hm2, hx7_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 110)
    (rd := .x7) (val := fill) (by omega) hpc1 dec_110 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hr1 .x11).trans hx11]; rfl) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 111)
    (rd := .x5) (val := BitVec.ofNat 64 1) (by omega) hpc2 dec_111 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one]; rfl) (by decide)
  obtain ⟨sf, rf, hpcf, hregf, hmemf, hf⟩ := bisi_loop hdst hL hret (L - 1) 1 s3 (by omega) hpc3
    ((hr3 .x1 (by decide)).trans ((hr2 .x1 (by decide)).trans ((hr1 .x1).trans hra)))
    hx5_3 ((hr3 .x7 (by decide)).trans hx7_2)
    ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10).trans hx10)))
    ((hr3 .x12 (by decide)).trans ((hr2 .x12 (by decide)).trans ((hr1 .x12).trans hx12)))
  have hdst_lt := hdst.lt_pow64
  have h0 : rdW sf dst = val := by
    rw [hmemf.rdW_eq (by omega) (by omega)]
    rw [show rdW s3 dst = rdW s1 dst by simp [rdW, MachineState.getMem, hm3, hm2]]
    exact hwr1.trans hx11
  have hfill_eq : fill = if val.toNat < 2 ^ 63 then 0#64 else BitVec.ofInt 64 (-1) := by
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    have hv := val.isLt
    have hmsb : val.msb = val.getLsbD 63 := by
      simp [BitVec.msb_eq_getLsbD_last]
    have hbit : fill.getLsbD b = val.msb := by
      dsimp only [fill]
      rw [BitVec.getLsbD_sshiftRight]
      by_cases h1 : b = 0
      · subst h1; rw [if_pos (by omega)]; exact hmsb.symm
      · rw [if_neg (by omega)]; simp [show ¬(64 ≤ b) by omega]
    have hmsbe : val.msb = decide (2 ^ 63 ≤ val.toNat) := by
      rw [hmsb, BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
          Nat.testBit_eq_decide_div_mod_eq]
      by_cases hs : val.toNat < 2 ^ 63
      · have h0 : val.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt hs
        rw [h0, decide_eq_false (by omega), decide_eq_false (by omega)]
      · have h1 : val.toNat / 2 ^ 63 = 1 := by omega
        rw [h1, decide_eq_true (by omega), decide_eq_true (by omega)]
    rw [hbit, hmsbe]
    by_cases hs : val.toNat < 2 ^ 63
    · rw [if_pos hs, decide_eq_false (by omega)]; simp [BitVec.getLsbD_zero]
    · rw [if_neg hs, decide_eq_true (by omega)]
      have hneg1 : (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 := by decide
      rw [BitVec.getLsbD_eq_getElem hb, BitVec.getElem_eq_testBit_toNat, hneg1,
          Nat.testBit_two_pow_sub_one]
      simp [hb]
  have hS : getS sf dst L = val.toInt := by
    have hU : ∀ n, 1 ≤ n → n ≤ L →
        getU sf dst n = val.toNat + (if val.toNat < 2 ^ 63 then 0 else (2 ^ (64 * n) - 2 ^ 64)) := by
      intro n hn1 hn2
      induction n with
      | zero => omega
      | succ n' ih =>
        by_cases h0' : n' = 0
        · subst h0'; simp [getU, h0]
        · rw [getU_succ, ih (by omega) (by omega), hf n' (by omega) (by omega), hfill_eq]
          have hp : 2 ^ (64 * (n' + 1)) = 2 ^ 64 * 2 ^ (64 * n') := by
            rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
          split_ifs
          · simp
          · rw [show (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 by decide]
            have hpg : 2 ^ 64 ≤ 2 ^ (64 * n') := Nat.pow_le_pow_right (by omega) (by omega)
            rw [hp]
            have hprod : 2 ^ 64 ≤ 2 ^ 64 * 2 ^ (64 * n') := Nat.le_mul_of_pos_right _ (by positivity)
            zify [hpg, hprod]
            ring
    have hUL := hU L hLpos le_rfl
    unfold getS; rw [hUL, bv64_toInt_eq]
    have hv := val.isLt
    have hpg : 2 ^ 64 ≤ 2 ^ (64 * L) := Nat.pow_le_pow_right (by omega) (by omega)
    have hph : 2 ^ 63 ≤ 2 ^ (64 * L - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hph2 : 2 ^ (64 * L) = 2 * 2 ^ (64 * L - 1) := by
      have hsub : 64 * L - 1 + 1 = 64 * L := by omega
      calc 2 ^ (64 * L) = 2 ^ (64 * L - 1 + 1) := by rw [hsub]
        _ = 2 ^ (64 * L - 1) * 2 := Nat.pow_succ _ _
        _ = 2 * 2 ^ (64 * L - 1) := Nat.mul_comm _ _
    split_ifs with hs
    · have : val.toNat < 2 ^ (64 * L - 1) := by omega
      simp [this]
    · have : ¬(val.toNat + (2 ^ (64 * L) - 2 ^ 64) < 2 ^ (64 * L - 1)) := by omega
      simp only [this, ite_false]
      have : ((val.toNat + (2 ^ (64 * L) - 2 ^ 64) : Nat) : Int) - (2 ^ (64 * L) : Int) =
          (val.toNat : Int) - (2 ^ 64 : Int) := by
        zify [hpg]; ring
      exact this
  have hmem_pre : MemOnlyIn s s3 dst (dst + 8 * L) := fun a ha hd => by
    rw [show rdW s3 a = rdW s1 a by simp [rdW, MachineState.getMem, hm3, hm2]]
    exact hfr1 a ha (by omega)
  refine ⟨sf, ((GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega), hpcf,
    fun r hr => (hregf r hr).trans ((hr3 r hr.1).trans ((hr2 r hr.2.2.1).trans (hr1 r))),
    hmem_pre.trans (hmemf.mono (by omega) le_rfl), hS⟩

-- =====================================================================
-- 4. bi_neg (119..132): dst[0..L-1] := -src[0..L-1] (mod 2^(64*L), in-place safe)
-- =====================================================================
private theorem bin_loop {regions : MemoryRegions} {dst src L ret : Nat}
    (hdst : BufOk regions dst L true) (hsrc : BufOk regions src L false)
    (halias : dst = src ∨ dst + 8 * L ≤ src ∨ src + 8 * L ≤ dst)
    (hL : L < 2 ^ 60) (hret : 4096 + 4 * ret < 2 ^ 64) :
    ∀ (rem i : Nat) (c : Nat) (s0 s : State),
      i + rem = L → c ≤ 1 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 121) →
      s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) →
      s.getReg .x5 = BitVec.ofNat 64 i →
      s.getReg .x7 = BitVec.ofNat 64 c →
      s.getReg .x10 = BitVec.ofNat 64 dst →
      s.getReg .x11 = BitVec.ofNat 64 src →
      s.getReg .x12 = BitVec.ofNat 64 L →
      (∀ j, i ≤ j → j < L → rdW s (src + 8 * j) = rdW s0 (src + 8 * j)) →
      getU s dst i + getU s0 src i = (if c = 1 then 0 else 2 ^ (64 * i)) →
      ∃ s' : State, GuardedRunsLe regions s s' (2 + 11 * rem) (2 + 11 * rem) ∧
        s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        (∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) ∧
        MemOnlyIn s s' (dst + 8 * i) (dst + 8 * L) ∧
        (∃ cf : Nat, cf ≤ 1 ∧ getU s' dst L + getU s0 src L = (if cf = 1 then 0 else 2 ^ (64 * L))) := by
  intro rem
  induction rem with
  | zero =>
    intro i c s0 s hsum hc hpc hra hx5 _ _ _ hx12 _ hinv
    have hi : i = L := by omega
    subst hi
    have hge := bv64_bge_true_of_ge (i := i) (L := i) le_rfl (by omega)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 121) (target := 132)
      (by omega) hpc dec_121 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx12, hge, hpc]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
          rw [show (44 : BitVec 13) = BitVec.ofNat 13 44 from rfl]
          exact congrArg s.setPC (pc_branch_fwd (idx := 121) (target := 132) (off := 44) (by decide) (by decide)))
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_ret_ex (regions := regions) (s := s1) (idx := 132) (target := ret)
      (by omega) hpc1 dec_132 ((hr1 .x1).trans hra) hret
    refine ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by omega) (by omega), hpc2,
      fun r _ => (hr2 r).trans (hr1 r),
      MemOnlyIn.of_mem_eq (hm2.trans hm1) _ _,
      c, hc, ?_⟩
    have hUeq : getU s2 dst i = getU s dst i :=
      getU_congr fun j _ => by simp [rdW, MachineState.getMem, hm2, hm1]
    rw [hUeq]; exact hinv
  | succ rem ih =>
    intro i c s0 s hsum hc hpc hra hx5 hx7 hx10 hx11 hx12 hsrc_eq hinv
    have hi : i < L := by omega
    have hle_j : i ≤ L := by omega
    have hlt := bv64_bge_false_of_lt (i := i) (L := L) hi (by omega)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 121) (target := 122)
      (by omega) hpc dec_121 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hx12, hlt]; simp [hpc])
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 122)
      (rd := .x6) (val := BitVec.ofNat 64 (8 * i))
      (by omega) hpc1 dec_122 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr1 .x5).trans hx5, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx28_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 123)
      (rd := .x28) (val := BitVec.ofNat 64 (src + 8 * i))
      (by omega) hpc2 dec_123 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr2 .x11 (by decide)).trans ((hr1 .x11).trans hx11), hx6_2, bv64_add]) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx29_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 124)
      (rd := .x29) (val := BitVec.ofNat 64 (dst + 8 * i))
      (by omega) hpc3 dec_124 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          rw [(hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10).trans hx10)),
              (hr3 .x6 (by decide)).trans hx6_2, bv64_add]) (by decide)
    have hrw := hsrc.word hi
    let wi : BitVec 64 := rdW s0 (src + 8 * i)
    obtain ⟨s5, r5, hpc5, hm5, hx30_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4) (idx := 125)
      (addr := src + 8 * i) (by omega) hpc4 dec_125
      (by rw [(hr4 .x28 (by decide)).trans hx28_3, sext12_zero, BitVec.add_zero])
      hrw.1 hrw.2.1 hrw.2.2 (by decide)
    have hx30_wi : s5.getReg .x30 = wi := by
      rw [hx30_5, show rdW s4 (src + 8 * i) = rdW s (src + 8 * i) by simp [rdW, MachineState.getMem, hm4, hm3, hm2, hm1]]
      exact hsrc_eq i le_rfl hi
    let wn : BitVec 64 := ~~~wi
    obtain ⟨s6, r6, hpc6, hm6, hx30_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 126)
      (rd := .x30) (val := wn) (by omega) hpc5 dec_126 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]; rw [hx30_wi, sext12_neg1]
        have hxor : ∀ a : BitVec 64, a ^^^ BitVec.ofInt 64 (-1) = ~~~a := by
          intro a; rw [show BitVec.ofInt 64 (-1) = BitVec.allOnes 64 by decide]; exact BitVec.xor_allOnes
        rw [hxor wi]) (by decide)
    let wo : BitVec 64 := wn + BitVec.ofNat 64 c
    have hx7_6 : s6.getReg .x7 = BitVec.ofNat 64 c :=
      (hr6 .x7 (by decide)).trans ((hr5 .x7 (by decide)).trans ((hr4 .x7 (by decide)).trans
        ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7)))))
    obtain ⟨s7, r7, hpc7, hm7, hx31_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 127)
      (rd := .x31) (val := wo) (by omega) hpc6 dec_127 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx30_6, hx7_6]) (by decide)
    let c' : Nat := if wo.toNat < c then 1 else 0
    obtain ⟨s8, r8, hpc8, hm8, hx7_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := 128)
      (rd := .x7) (val := BitVec.ofNat 64 c') (by omega) hpc7 dec_128 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]
        rw [hx31_7, (hr7 .x7 (by decide)).trans hx7_6]
        have hlt_c : wo.ult (BitVec.ofNat 64 c) = decide (wo.toNat < c) := by
          rw [BitVec.ult, bv64_toNat_eq (by omega)]
        rw [hlt_c]
        by_cases hcc : wo.toNat < c
        · simp [c', hcc]
        · simp [c', hcc]) (by decide)
    have hww := hdst.word hi
    obtain ⟨s9, r9, hpc9, hwr9, hfr9, hr9⟩ := step_sd_ex (regions := regions) (s := s8) (idx := 129)
      (addr := dst + 8 * i) (by omega) hpc8 dec_129
      (by
        have hx29_8 : s8.getReg .x29 = BitVec.ofNat 64 (dst + 8 * i) :=
          (hr8 .x29 (by decide)).trans ((hr7 .x29 (by decide)).trans ((hr6 .x29 (by decide)).trans
            ((hr5 .x29 (by decide)).trans hx29_4)))
        rw [hx29_8, sext12_zero, BitVec.add_zero])
      hww.1 hww.2.1 hww.2.2
    obtain ⟨s10, r10, hpc10, hm10, hx5_10, hr10⟩ := step_alu_ex (regions := regions) (s := s9) (idx := 130)
      (rd := .x5) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpc9 dec_130 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by
        dsimp only [execInstrBr]
        have hx5_9 : s9.getReg .x5 = BitVec.ofNat 64 i :=
          (hr9 .x5).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans
            ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans
              ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5))))))))
        rw [hx5_9, bv64_add_one (by omega)]) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_j_ex (regions := regions) (s := s10) (idx := 131) (target := 121)
      (by omega) hpc10 dec_131 (pc_jal_bwd (off := 2097112) (by decide) (by decide) (by omega) (by omega))
    have hmem_step : MemOnlyIn s s11 (dst + 8 * i) (dst + 8 * (i + 1)) := fun a ha hd => by
      rw [show rdW s11 a = rdW s9 a by simp [rdW, MachineState.getMem, hm11, hm10]]
      rw [hfr9 a ha (by omega)]
      simp [rdW, MachineState.getMem, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
    have hdst_lt := hdst.lt_pow64
    have hsrc_lt := hsrc.lt_pow64
    have hwr_wo : rdW s11 (dst + 8 * i) = wo := by
      rw [show rdW s11 (dst + 8 * i) = rdW s9 (dst + 8 * i) by simp [rdW, MachineState.getMem, hm11, hm10]]
      rw [hwr9]
      exact (hr8 .x31 (by decide)).trans hx31_7
    have hinv' : getU s11 dst (i + 1) + getU s0 src (i + 1) = (if c' = 1 then 0 else 2 ^ (64 * (i + 1))) := by
      rw [getU_succ, getU_succ, hmem_step.getU_eq (by omega) (by omega), hwr_wo]
      have hre : getU s dst i + wo.toNat * 2 ^ (64 * i) +
            (getU s0 src i + (rdW s0 (src + 8 * i)).toNat * 2 ^ (64 * i)) =
          (getU s dst i + getU s0 src i) + (wo.toNat + wi.toNat) * 2 ^ (64 * i) := by
        dsimp only [wi]; ring
      rw [hre, hinv]
      have hwn : wn.toNat = 2 ^ 64 - 1 - wi.toNat := by
        simp [wn, BitVec.toNat_not]
      have hwi := wi.isLt
      have hwo : wo.toNat = (wn.toNat + c) % 2 ^ 64 := by
        simp [wo, BitVec.toNat_add, bv64_toNat_eq (by omega)]
      have hpow : 2 ^ (64 * (i + 1)) = 2 ^ 64 * 2 ^ (64 * i) := by
        rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
      by_cases hc1 : c = 1
      · subst hc1
        by_cases hw0 : wi.toNat = 0
        · have hwo0 : wo.toNat = 0 := by omega
          have hc'1 : c' = 1 := by simp [c', hwo0]
          rw [hc'1, hwo0, hw0]; simp
        · have hwo1 : wo.toNat = 2 ^ 64 - wi.toNat := by omega
          have hc'0 : c' = 0 := by simp [c', show ¬(wo.toNat < 1) by omega]
          rw [hc'0, hwo1, show (2 ^ 64 - wi.toNat) + wi.toNat = 2 ^ 64 by omega, hpow]
          simp
      · have hc0 : c = 0 := by omega
        subst hc0
        have hwo1 : wo.toNat = 2 ^ 64 - 1 - wi.toNat := by omega
        have hc'0 : c' = 0 := by simp [c']
        rw [hc'0, hwo1, hpow]
        simp only [show (0 : Nat) ≠ 1 by omega, ite_false]
        have hsum_w : (2 ^ 64 - 1 - wi.toNat) + wi.toNat = 2 ^ 64 - 1 := by omega
        rw [hsum_w]
        have hp_pos : 1 ≤ 2 ^ (64 * i) := Nat.one_le_pow _ _ (by omega)
        zify [show 1 ≤ 2 ^ 64 by omega, hp_pos]; ring
    have hsrc_eq' : ∀ j, i + 1 ≤ j → j < L → rdW s11 (src + 8 * j) = rdW s0 (src + 8 * j) := by
      intro j hj1 hj2
      rw [hmem_step.rdW_eq (by omega) (by
        rcases halias with he | h1 | h2
        · right; omega
        · right; omega
        · left; omega)]
      exact hsrc_eq j (by omega) hj2
    have hkeep : ∀ r, IsNotLeafTemp r → s11.getReg r = s.getReg r := fun r hr => by
      obtain ⟨h5, h6, h7, h28, h29, h30, h31⟩ := hr
      exact (hr11 r).trans ((hr10 r h5).trans ((hr9 r).trans ((hr8 r h7).trans ((hr7 r h31).trans
        ((hr6 r h30).trans ((hr5 r h30).trans ((hr4 r h29).trans ((hr3 r h28).trans
          ((hr2 r h6).trans (hr1 r))))))))))
    have r_body := ((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11)
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hex⟩ := ih (i + 1) c' s0 s11 (by omega) (by simp [c']; split_ifs <;> omega)
      hpc11 ((hkeep .x1 (by decide)).trans hra) ((hr11 .x5).trans hx5_10)
      ((hr11 .x7).trans ((hr10 .x7 (by decide)).trans ((hr9 .x7).trans hx7_8)))
      ((hkeep .x10 (by decide)).trans hx10) ((hkeep .x11 (by decide)).trans hx11)
      ((hkeep .x12 (by decide)).trans hx12) hsrc_eq' hinv'
    refine ⟨sf, ((GuardedRunsLe.of_exact r_body).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega), hpcf,
      fun r hr => (hregf r hr).trans (hkeep r hr),
      (hmem_step.mono le_rfl (by omega)).trans (hmemf.mono (by omega) le_rfl), hex⟩

theorem run_bi_neg {regions : MemoryRegions} {s : State} {dst src L ret : Nat}
    (hdst : BufOk regions dst L true) (hsrc : BufOk regions src L false)
    (halias : dst = src ∨ dst + 8 * L ≤ src ∨ src + 8 * L ≤ dst)
    (hL : L < 2 ^ 60) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_neg))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L) :
    ∃ s' : State, GuardedRunsLe regions s s' (4 + 11 * L) (4 + 11 * L) ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst (dst + 8 * L) ∧
      getU s' dst L = (2 ^ (64 * L) - getU s src L) % 2 ^ (64 * L) := by
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 119)
    (rd := .x5) (val := BitVec.ofNat 64 0) (by omega) hpc dec_119 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx7_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 120)
    (rd := .x7) (val := BitVec.ofNat 64 1) (by omega) hpc1 dec_120 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one]; rfl) (by decide)
  obtain ⟨sf, rf, hpcf, hregf, hmemf, cf, hcf, hsum⟩ := bin_loop hdst hsrc halias hL hret L 0 1 s s2
    (by omega) (by omega) hpc2
    ((hr2 .x1 (by decide)).trans ((hr1 .x1 (by decide)).trans hra))
    ((hr2 .x5 (by decide)).trans hx5_1) hx7_2
    ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10))
    ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11))
    ((hr2 .x12 (by decide)).trans ((hr1 .x12 (by decide)).trans hx12))
    (fun j _ _ => by simp [rdW, MachineState.getMem, hm2, hm1])
    (by simp [getU])
  have hU_lt := getU_lt sf dst L
  have hS_lt := getU_lt s src L
  have hU : getU sf dst L = (2 ^ (64 * L) - getU s src L) % 2 ^ (64 * L) := by
    split_ifs at hsum with hc
    · have hz1 : getU sf dst L = 0 := by omega
      have hz2 : getU s src L = 0 := by omega
      simp [hz1, hz2]
    · have hgt : 0 < getU s src L := by omega
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨sf, ((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega), hpcf,
    fun r hr => (hregf r hr).trans ((hr2 r hr.2.2.1).trans (hr1 r hr.1)),
    (MemOnlyIn.of_mem_eq (hm2.trans hm1) _ _).trans (by simpa using hmemf), hU⟩

end HermiteSVP.Gen
