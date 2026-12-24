import Submission.BigIntMul

/-!
# Shared Memory-Layout & Bareiss-Index Definitions (`CommonDefs`)

Lightweight shared definitions extracted from `GenBareiss.lean` so `EuclidAsm`, `EnumCommon`,
`BlockLLLDefs`, and `PrimalEnum*` can compile in parallel without waiting for `BigIntOps3`
or `GenBareiss`.
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Lower-triangular slot index `i * (i + 1) / 2 + j`. -/
def triIdx (i j : Nat) : Nat := i * (i + 1) / 2 + j

/-- Memory address of `M[i][j]` (`L` limbs). -/
def triAddr (mBase L i j : Nat) : Nat := mBase + triIdx i j * (8 * L)

/-- Memory address of `B[i][t]` (row-major `i64` array). -/
def bAddr (bBase k i t : Nat) : Nat := bBase + (i * (8 * k) + 8 * t)

/-- Read `k × k` signed `i64` row-basis matrix `B` from `bBase`. -/
def readB (s : State) (bBase k : Nat) : Fin k → Fin k → Int :=
  fun i t => (rdW s (bAddr bBase k i.val t.val)).toInt

/-- Header slots modified by `bareiss_gs`. -/
def BareissHdr (sb a : Nat) : Prop :=
  a = sb + 16 ∨ a = sb + 24 ∨ a = sb + 32 ∨ a = sb + 40 ∨
  a = sb + 88 ∨ a = sb + 96 ∨ a = sb + 104 ∨ InRange a (sb + 128) (sb + 216)

/-- Complete memory footprint modified by `bareiss_gs`. -/
def BareissMod (mBase k L sb tb : Nat) (a : Nat) : Prop :=
  InRange a mBase (mBase + k * (k + 1) / 2 * (8 * L)) ∨
  InRange a tb (tb + 16 * (8 * L)) ∨
  InRange a (tb + 31 * (8 * L)) (tb + 35 * (8 * L)) ∨
  InRange a (tb + 40 * (8 * L)) (tb + 41 * (8 * L)) ∨
  BareissHdr sb a

/-- `triIdx` monotonicity / injectivity for lower triangle `0 ≤ j ≤ i < k`. -/
theorem triIdx_lt {k i j : Nat} (hi : i < k) (hj : j ≤ i) :
    triIdx i j < k * (k + 1) / 2 := by
  unfold triIdx
  have h1 : i * (i + 1) / 2 + i + 1 = (i + 1) * (i + 2) / 2 := by
    have hev : Even (i * (i + 1)) := Nat.even_mul_succ_self i
    have hmul : (i + 1) * (i + 2) = i * (i + 1) + 2 * (i + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by omega)]; omega
  have h2 : (i + 1) * (i + 2) ≤ k * (k + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h3 : (i + 1) * (i + 2) / 2 ≤ k * (k + 1) / 2 := Nat.div_le_div_right h2
  omega

theorem triIdx_ne {i1 j1 i2 j2 : Nat} (hj1 : j1 ≤ i1) (hj2 : j2 ≤ i2)
    (hne : i1 ≠ i2 ∨ j1 ≠ j2) : triIdx i1 j1 ≠ triIdx i2 j2 := by
  unfold triIdx
  have hlt_row : ∀ {a b : Nat}, a < b → a * (a + 1) / 2 + a < b * (b + 1) / 2 := by
    intro a b hab
    have hstep : a * (a + 1) / 2 + a + 1 = (a + 1) * (a + 2) / 2 := by
      have hmul : (a + 1) * (a + 2) = a * (a + 1) + 2 * (a + 1) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ (by omega)]; omega
    have hle : (a + 1) * (a + 2) / 2 ≤ b * (b + 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    omega
  intro heq
  rcases hne with hi | hj
  · rcases Nat.lt_or_gt_of_ne hi with h | h
    · have := hlt_row h; omega
    · have := hlt_row h; omega
  · have hi : i1 = i2 := by
      by_contra hne'
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · have := hlt_row h; omega
      · have := hlt_row h; omega
    subst hi; omega

theorem triAddr_disj {mBase L i1 j1 i2 j2 : Nat} (hj1 : j1 ≤ i1) (hj2 : j2 ≤ i2)
    (hne : i1 ≠ i2 ∨ j1 ≠ j2) :
    triAddr mBase L i1 j1 + 8 * L ≤ triAddr mBase L i2 j2 ∨
    triAddr mBase L i2 j2 + 8 * L ≤ triAddr mBase L i1 j1 := by
  have ht := triIdx_ne hj1 hj2 hne
  unfold triAddr
  rcases Nat.lt_or_gt_of_ne ht with h | h
  · left; have : (triIdx i1 j1 + 1) * (8 * L) ≤ triIdx i2 j2 * (8 * L) := Nat.mul_le_mul_right _ h; nlinarith
  · right; have : (triIdx i2 j2 + 1) * (8 * L) ≤ triIdx i1 j1 * (8 * L) := Nat.mul_le_mul_right _ h; nlinarith

theorem triAddr_buf {regions : MemoryRegions} {mBase k L i j : Nat} {w : Bool}
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) w) (hi : i < k) (hj : j ≤ i) :
    BufOk regions (triAddr mBase L i j) L w := by
  have ht := triIdx_lt hi hj
  have hlt := hm.lt_pow64
  have h1 := hm.sub (off := triIdx i j * L) (n := L) (by
    have : (triIdx i j + 1) * L ≤ k * (k + 1) / 2 * L := Nat.mul_le_mul_right _ ht; nlinarith)
  simpa [triAddr, show 8 * (triIdx i j * L) = triIdx i j * (8 * L) by ring] using h1

theorem triAddr_ge (mBase L i j : Nat) : mBase ≤ triAddr mBase L i j :=
  Nat.le_add_right _ _

theorem triAddr_le_end {mBase k L i j : Nat} (hi : i < k) (hj : j ≤ i) :
    triAddr mBase L i j + 8 * L ≤ mBase + k * (k + 1) / 2 * (8 * L) := by
  have ht := triIdx_lt hi hj
  have : (triIdx i j + 1) * (8 * L) ≤ k * (k + 1) / 2 * (8 * L) := Nat.mul_le_mul_right _ ht
  unfold triAddr; nlinarith

theorem bv64_triIdx_mul8L {i j L : Nat} (hi : i < 2 ^ 30) (hj : j ≤ i) (hL : L < 2 ^ 50) :
    ((BitVec.ofNat 64 i * (BitVec.ofNat 64 i + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 j) *
      BitVec.ofNat 64 (8 * L) = BitVec.ofNat 64 (triIdx i j * (8 * L)) := by
  have h1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := bv64_add_one (by omega)
  have h2 : BitVec.ofNat 64 i * BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 (i * (i + 1)) := (BitVec.ofNat_mul _ _).symm
  have h3 : BitVec.ofNat 64 (i * (i + 1)) >>> (1 : BitVec 6).toNat = BitVec.ofNat 64 (i * (i + 1) / 2) := by
    apply BitVec.eq_of_toNat_eq
    have hmul_lt : i * (i + 1) < 2 ^ 64 := by nlinarith
    rw [BitVec.toNat_ushiftRight, show (1 : BitVec 6).toNat = 1 by decide, Nat.shiftRight_eq_div_pow,
        bv64_toNat_eq hmul_lt, bv64_toNat_eq (by omega)]
  rw [h1, h2, h3, bv64_add, ← BitVec.ofNat_mul]; rfl

theorem bv64_slot_addr {base slot L : Nat} (h : base + slot * (8 * L) < 2 ^ 64) :
    BitVec.ofNat 64 base + BitVec.ofNat 64 slot * BitVec.ofNat 64 (8 * L) =
      BitVec.ofNat 64 (base + slot * (8 * L)) := by
  rw [← BitVec.ofNat_mul, bv64_add]

theorem getS_set_i64_val {w : BitVec 64} {s' : State} {dst L : Nat} (hLpos : 0 < L)
    (heq : getS s' dst L = w.toInt) : getS s' dst L = w.toInt := heq

theorem getS_trunc_eq {s : State} {ptr L : Nat} {v : Int} (hLpos : 0 < L)
    (h2 : getS s ptr (2 * L) = v)
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ v) (hhi : v < 2 ^ (64 * L - 1)) :
    getS s ptr L = v := by
  have hsplit : ∀ m, getU s ptr (L + m) = getU s ptr L + (∑ j ∈ Finset.range m, (rdW s (ptr + 8 * (L + j))).toNat * 2 ^ (64 * j)) * 2 ^ (64 * L) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [show L + (m + 1) = (L + m) + 1 by omega, getU_succ, ih, Finset.sum_range_succ,
          show 64 * (L + m) = 64 * m + 64 * L by omega, Nat.pow_add]; ring
  have h2L : getU s ptr (2 * L) = getU s ptr L + (∑ j ∈ Finset.range L, (rdW s (ptr + 8 * (L + j))).toNat * 2 ^ (64 * j)) * 2 ^ (64 * L) := by
    simpa [two_mul] using hsplit L
  have hmod : getU s ptr L = getU s ptr (2 * L) % 2 ^ (64 * L) := by
    rw [h2L, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (getU_lt s ptr L)]
  have hv_mod : (getU s ptr (2 * L) : Int) % (2 ^ (64 * L) : Int) = v % (2 ^ (64 * L) : Int) := by
    have hdvd : (2 ^ (64 * L) : Int) ∣ (2 ^ (64 * (2 * L)) : Int) := pow_dvd_pow 2 (by omega)
    unfold getS at h2; dsimp only at h2
    split_ifs at h2
    · rw [h2]
    · rw [← h2]; simp [Int.sub_emod, Int.emod_eq_zero_of_dvd hdvd]
  apply getS_eq_val_of_getU hLpos hlo hhi
  have : ((getU s ptr L : Nat) : Int) = (getU s ptr (2 * L) : Int) % (2 ^ (64 * L) : Int) := by
    exact_mod_cast hmod
  rw [this, hv_mod]; simp [Int.sub_emod]

theorem getS_add_of_getU {s s' : State} {dst pa pb L : Nat} (hLpos : 0 < L)
    (hu : getU s' dst L = (getU s pa L + getU s pb L) % 2 ^ (64 * L))
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ getS s pa L + getS s pb L)
    (hhi : getS s pa L + getS s pb L < 2 ^ (64 * L - 1)) :
    getS s' dst L = getS s pa L + getS s pb L := by
  apply getS_eq_val_of_getU hLpos hlo hhi
  have ha : (getU s pa L : Int) % (2 ^ (64 * L) : Int) = getS s pa L % (2 ^ (64 * L) : Int) := by
    unfold getS; dsimp only; split_ifs <;> simp [Int.sub_emod]
  have hb : (getU s pb L : Int) % (2 ^ (64 * L) : Int) = getS s pb L % (2 ^ (64 * L) : Int) := by
    unfold getS; dsimp only; split_ifs <;> simp [Int.sub_emod]
  have : (getU s' dst L : Int) = ((getU s pa L : Int) + (getU s pb L : Int)) % (2 ^ (64 * L) : Int) := by
    exact_mod_cast hu
  rw [this, Int.add_emod, ha, hb, ← Int.add_emod]; simp [Int.sub_emod]

theorem getS_sub_of_getU {s s' : State} {dst pa pb L : Nat} (hLpos : 0 < L)
    (hu : getU s' dst L = (getU s pa L + (2 ^ (64 * L) - getU s pb L)) % 2 ^ (64 * L))
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ getS s pa L - getS s pb L)
    (hhi : getS s pa L - getS s pb L < 2 ^ (64 * L - 1)) :
    getS s' dst L = getS s pa L - getS s pb L := by
  apply getS_eq_val_of_getU hLpos hlo hhi
  have ha : (getU s pa L : Int) % (2 ^ (64 * L) : Int) = getS s pa L % (2 ^ (64 * L) : Int) := by
    unfold getS; dsimp only; split_ifs <;> simp [Int.sub_emod]
  have hb : (getU s pb L : Int) % (2 ^ (64 * L) : Int) = getS s pb L % (2 ^ (64 * L) : Int) := by
    unfold getS; dsimp only; split_ifs <;> simp [Int.sub_emod]
  have hltb := getU_lt s pb L
  have : (getU s' dst L : Int) = ((getU s pa L : Int) + ((2 ^ (64 * L) : Int) - (getU s pb L : Int))) % (2 ^ (64 * L) : Int) := by
    rw [hu]; push_cast [hltb.le]; rfl
  rw [this, show ((getU s pa L : Int) + ((2 ^ (64 * L) : Int) - (getU s pb L : Int))) =
      (getU s pa L : Int) - (getU s pb L : Int) + (2 ^ (64 * L) : Int) by ring,
      Int.add_emod_right]
  have hsub : ((getU s pa L : Int) - (getU s pb L : Int)) % (2 ^ (64 * L) : Int) =
      (getS s pa L - getS s pb L) % (2 ^ (64 * L) : Int) := by
    rw [Int.sub_emod, ha, hb, ← Int.sub_emod]
  rw [hsub]; simp [Int.sub_emod]

/-- Exact sum of inner `j` iteration counts `(i - m)` for `i = start .. start + rem - 1`. -/
def bmJSum (m start rem : Nat) : Nat :=
  match rem with
  | 0 => 0
  | rem' + 1 => (start - m) + bmJSum m (start + 1) rem'

/-- Exact sum of middle `i` iteration counts `(k - (m + 1))` for `m = start .. start + rem - 1`. -/
def bmISum (k start rem : Nat) : Nat :=
  match rem with
  | 0 => 0
  | rem' + 1 => (k - (start + 1)) + bmISum k (start + 1) rem'

/-- Exact sum of inner `(i, j)` iteration counts for `m = start .. start + rem - 1`. -/
def bmLSum (k start rem : Nat) : Nat :=
  match rem with
  | 0 => 0
  | rem' + 1 => bmJSum start (start + 1) (k - (start + 1)) + bmLSum k (start + 1) rem'

end HermiteSVP.Gen
