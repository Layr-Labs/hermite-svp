import Submission.FPEnumRM128
import Submission.FPSlideDualLayout

/-!
# Verified Local `FP192` Enumeration Wrapper (`GenFPEnumLocPack`, PC `3828..4031`)

Certifies `fp_enum_wrap_loc`:
- `3828..3840 → 3851`: Primal entry (`x5 = dlay.eb`, `x7 = dlay.locSave` via `SDPtrs.hpdeb`).
- `3841..3850 → 3851`: Dual entry (`x5 = dlay.dualEb`, `x7 = dlay.locSave`).
- `3851..3874 → 3875`: Saves `(ret, k, a, q, dBase, muBase, eb_glob)` into `locSave`,
  scans `D[a]` top nonzero word `topW`, sets `sh_D = max(0, topW - 3)`.
- `3875..3919 → 3920`: Packs `D_loc[r] = min(D[a+r] / 2^(64 * sh_D), 2^384)` into `locDBase`.
- `3920..3957 → 3958`: Packs `MU_loc[i, j] = MU[a+i, a+j] / 2^(64 * 43)` into `locMuBase`.
- `3958..3974 → 2085`: Writes local `T_ONE_loc = 1` at `tb + 1280`, switches `FPRegsLoc`, calls `2085`.
- `3975..4031 → ret`: Copies `bestX` to `eb_glob + 2432`, unpacks `bestRem_loc << (64 * sh_D)`
  into `eb_glob + 117232`, restores `sb + 240 = eb_glob` and global `FPRegs`, returns to `ret`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff

/-! ## Section 1: Cycle Bounds, Clamped `dLocClamp`, & BigInt Word-Shift Lemmas -/

/-- Overhead cycles of `fp_enum_wrap_loc` (pack + unpack + save/restore), independent of DFS nodes. -/
def cyWrapLoc (q : Nat) : Nat :=
  2500 + 1000 * q + 40 * q * q

/-- Clamped local diagonal entry `min(D(a + r) / 2^(64 * sh), 2^352)`. -/
def dLocClamp (sh : Nat) (D : Nat → Int) (a r : Nat) : Int :=
  min (dLoc sh D a r) ((2 : Int) ^ 352)

/-- Memory touched by `fp_enum_wrap_loc` (within `elay.sb..elay.enumEnd` plus shared `locSave..locEnd`). -/
def WrapLocMod {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (locSave : Nat) (addr : Nat) : Prop :=
  EnumAllMod elay addr ∨ InRange addr locSave (locSave + 8 * fpEnumLocExtraWords)

theorem dLocClamp_nonneg {sh : Nat} {D : Nat → Int} {a r : Nat} (hD : 0 ≤ D (a + r)) :
    0 ≤ dLocClamp sh D a r :=
  le_min (dLoc_nonneg hD) (by positivity)

theorem dLocClamp_lt_pow448 {sh : Nat} {D : Nat → Int} {a r : Nat} :
    dLocClamp sh D a r < (2 : Int) ^ 448 :=
  lt_of_le_of_lt (min_le_right _ _) (pow_lt_pow_right₀ (by norm_num) (by decide))

theorem dLocClamp_eq_dLoc {sh : Nat} {D : Nat → Int} {a r : Nat}
    (hlt : dLoc sh D a r < (2 : Int) ^ 352) :
    dLocClamp sh D a r = dLoc sh D a r :=
  min_eq_left hlt.le

/-- Build `EnumLocLayout regions q` inside `elay.sb / elay.tb` and `locSave`. -/
def mkEnumLocLayout {regions : MemoryRegions} {k inL outL q : Nat}
    (elay : EnumLayout regions k inL outL) (locSave : Nat)
    (hq1 : 1 ≤ q) (hqN : q ≤ FP_MAX_Q)
    (hloc_gt : elay.tb + 21 * (8 * FP_ENUM_L_W) ≤ locSave + 64)
    (hloc_ok : BufOk regions locSave fpEnumLocExtraWords true)
    (hloc_lt : locSave + 8 * fpEnumLocExtraWords < 2 ^ 64) :
    EnumLocLayout regions q where
  hq1 := hq1
  hqN := hqN
  sb := elay.sb
  tb := elay.tb
  dBase := locSave + 64
  muBase := locSave + 64 + FP_MAX_Q * (8 * FP_ENUM_L_W)
  htb_eq := rfl
  hmu_eq := rfl
  hd_gt := hloc_gt
  hdr_ok := elay.hdr_ok
  htb_ok := by
    have h := (elay.slot_ok (idx := 0) (w := 21) (by decide)).sub (off := 0) (n := 21 * FP_ENUM_L_W) (by decide)
    simpa [FPLayout.slot] using h
  hd_ok := by
    have h := hloc_ok.sub (off := 8) (n := FP_MAX_Q * FP_ENUM_L_W) (by unfold fpEnumLocExtraWords; omega)
    simpa [show locSave + 8 * 8 = locSave + 64 by omega] using h
  hmu_ok := by
    have h := hloc_ok.sub (off := 8 + FP_MAX_Q * FP_ENUM_L_W)
      (n := (FP_MAX_Q * (FP_MAX_Q - 1) / 2) * FP_ENUM_L_MU) (by unfold fpEnumLocExtraWords; omega)
    rwa [show locSave + 8 * (8 + FP_MAX_Q * FP_ENUM_L_W) = locSave + 64 + FP_MAX_Q * (8 * FP_ENUM_L_W) by ring] at h
  henum_ok := by
    have hqtri : q * (q - 1) / 2 ≤ FP_MAX_Q * (FP_MAX_Q - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hqN (by omega))
    have hmul : (q * (q - 1) / 2) * FP_ENUM_L_MU ≤ (FP_MAX_Q * (FP_MAX_Q - 1) / 2) * FP_ENUM_L_MU :=
      Nat.mul_le_mul_right FP_ENUM_L_MU hqtri
    have h := hloc_ok.sub (off := 8 + FP_MAX_Q * FP_ENUM_L_W + (q * (q - 1) / 2) * FP_ENUM_L_MU)
      (n := fpEnumLocWords) (by unfold fpEnumLocExtraWords; omega)
    rwa [show locSave + 8 * (8 + FP_MAX_Q * FP_ENUM_L_W + (q * (q - 1) / 2) * FP_ENUM_L_MU) =
      locSave + 64 + FP_MAX_Q * (8 * FP_ENUM_L_W) + (q * (q - 1) / 2) * (8 * FP_ENUM_L_MU) by ring] at h
  henum_lt := by
    have hqtri : q * (q - 1) / 2 ≤ FP_MAX_Q * (FP_MAX_Q - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hqN (by omega))
    have hmul : (q * (q - 1) / 2) * FP_ENUM_L_MU ≤ (FP_MAX_Q * (FP_MAX_Q - 1) / 2) * FP_ENUM_L_MU :=
      Nat.mul_le_mul_right FP_ENUM_L_MU hqtri
    unfold fpEnumLocExtraWords at hloc_lt
    have h8a : FP_MAX_Q * (8 * FP_ENUM_L_W) = 8 * (FP_MAX_Q * FP_ENUM_L_W) := by ring
    have h8b : (q * (q - 1) / 2) * (8 * FP_ENUM_L_MU) = 8 * ((q * (q - 1) / 2) * FP_ENUM_L_MU) := by ring
    omega
  v19 := BitVec.ofNat 64 elay.bBase
  v20 := BitVec.ofNat 64 elay.btmpBase
  v24 := BitVec.ofNat 64 elay.rBase
  v25 := BitVec.ofNat 64 elay.muRowBase
  v27 := BitVec.ofNat 64 elay.bStride

/-- `EnumLocAllMod` of `mkEnumLocLayout` is strictly inside `WrapLocMod`. -/
theorem enumLocAllMod_to_wrapLocMod {regions : MemoryRegions} {k inL outL q : Nat}
    {elay : EnumLayout regions k inL outL} {locSave : Nat}
    {hq1 : 1 ≤ q} {hqN : q ≤ FP_MAX_Q}
    {hloc_gt : elay.tb + 21 * (8 * FP_ENUM_L_W) ≤ locSave + 64}
    {hloc_ok : BufOk regions locSave fpEnumLocExtraWords true}
    {hloc_lt : locSave + 8 * fpEnumLocExtraWords < 2 ^ 64} {addr : Nat}
    (h : EnumLocAllMod (mkEnumLocLayout elay locSave hq1 hqN hloc_gt hloc_ok hloc_lt) addr) :
    WrapLocMod elay locSave addr := by
  have hqtri : q * (q - 1) / 2 ≤ FP_MAX_Q * (FP_MAX_Q - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hqN (by omega))
  have hmul : (q * (q - 1) / 2) * FP_ENUM_L_MU ≤ (FP_MAX_Q * (FP_MAX_Q - 1) / 2) * FP_ENUM_L_MU :=
    Nat.mul_le_mul_right FP_ENUM_L_MU hqtri
  unfold EnumLocAllMod EnumLocScratchMod InRange at h
  unfold WrapLocMod EnumAllMod EnumScratchMod InRange
  simp only [mkEnumLocLayout, EnumLocLayout.slot, EnumLocLayout.enumEnd_eq, EnumLocLayout.eb,
    FPLayout.slot, FPLayout.tb, fpEnumLocExtraWords, FP_ENUM_L_W, FP_L_W] at h ⊢
  have h8a : FP_MAX_Q * (8 * FP_ENUM_L_W) = 8 * (FP_MAX_Q * FP_ENUM_L_W) := by ring
  have h8 : (q * (q - 1) / 2) * (8 * FP_ENUM_L_MU) = 8 * ((q * (q - 1) / 2) * FP_ENUM_L_MU) := by ring
  rcases h with (h|h|h|h)|h|h
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr ⟨h.1, by omega⟩))))
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inr ⟨by omega, by omega⟩

/-- Sum formula for `getU` when words `w ≥ m` are zero. -/
theorem getU_eq_of_hi_zero {s : State} {ptr m L : Nat} (hm : m ≤ L)
    (hhi : ∀ j, m ≤ j → j < L → rdW s (ptr + 8 * j) = 0#64) :
    getU s ptr L = getU s ptr m := by
  have hsp := getU_split s ptr m (L - m)
  rw [Nat.add_sub_cancel' hm] at hsp
  have htop : getU s (ptr + 8 * m) (L - m) = 0 := by
    unfold getU
    apply Finset.sum_eq_zero; intro j hj
    have hj' := Finset.mem_range.mp hj
    have hz := hhi (m + j) (by omega) (by omega)
    rw [show ptr + 8 * m + 8 * j = ptr + 8 * (m + j) by ring, hz]; simp
  rw [hsp, htop, mul_zero, add_zero]

/-- If `getU s ptr L < 2 ^ (64 * L - 1)`, then `getS s ptr L = (getU s ptr L : Int)`. -/
theorem getS_eq_getU_of_lt {s : State} {ptr L : Nat}
    (hlt : getU s ptr L < 2 ^ (64 * L - 1)) :
    getS s ptr L = (getU s ptr L : Int) := by
  unfold getS; exact ite_eq_left hlt

/-- Exact word-shift identity for nonnegative `getS`:
if `dst[0..5] = src[sh..sh+5]` (0 when `sh + j ≥ L`) and `dst[6..7] = 0`, and `src[sh+6..L-1] = 0`,
then `getS dst 8 = getS src L / 2^(64 * sh)`. -/
theorem getS_pack_d_exact {s s' : State} {dst src sh : Nat}
    (hsrc_nn : 0 ≤ getS s src FP_L_W)
    (hhi_zero : ∀ w, sh + 6 ≤ w → w < FP_L_W → rdW s (src + 8 * w) = 0#64)
    (hcp : ∀ j < 6, rdW s' (dst + 8 * j) = if sh + j < FP_L_W then rdW s (src + 8 * (sh + j)) else 0#64)
    (hw6 : rdW s' (dst + 48) = 0#64) (hw7 : rdW s' (dst + 56) = 0#64) :
    getS s' dst FP_ENUM_L_W = getS s src FP_L_W / (2 : Int) ^ (64 * sh) := by
  have hU_src : (getU s src FP_L_W : Int) = getS s src FP_L_W := by
    unfold getS at hsrc_nn ⊢; dsimp only at hsrc_nn ⊢; split_ifs at hsrc_nn ⊢ with h
    · rfl
    · exfalso; have hlt := getU_lt_pow64 s src FP_L_W
      have hltI : (getU s src FP_L_W : Int) < (2 : Int) ^ (64 * FP_L_W) := by exact_mod_cast hlt
      push_cast at hsrc_nn; exact not_lt_of_ge hsrc_nn (sub_neg.mpr hltI)
  have hdst_U : getU s' dst FP_ENUM_L_W = getU s' dst 6 := by
    apply getU_eq_of_hi_zero (by decide)
    intro j hj1 hj2
    have hcases : j = 6 ∨ j = 7 := by unfold FP_ENUM_L_W at hj2; omega
    rcases hcases with rfl | rfl
    · simpa using hw6
    · simpa using hw7
  have hdst_lt : getU s' dst FP_ENUM_L_W < 2 ^ (64 * FP_ENUM_L_W - 1) := by
    rw [hdst_U]
    exact lt_trans (getU_lt_pow64 s' dst 6) (Nat.pow_lt_pow_right (by decide) (by decide))
  rw [getS_eq_getU_of_lt hdst_lt, ← hU_src]
  have hnat_div : getU s' dst FP_ENUM_L_W = getU s src FP_L_W / 2 ^ (64 * sh) := by
    by_cases hsh : sh < FP_L_W
    · have hsp := getU_split s src sh (FP_L_W - sh)
      rw [Nat.add_sub_cancel' (le_of_lt hsh)] at hsp
      have hdiv : getU s src FP_L_W / 2 ^ (64 * sh) = getU s (src + 8 * sh) (FP_L_W - sh) := by
        rw [hsp, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (getU_lt_pow64 s src sh), zero_add]
      rw [hdiv, hdst_U]
      by_cases h6 : sh + 6 ≤ FP_L_W
      · have hhi_eq : getU s (src + 8 * sh) (FP_L_W - sh) = getU s (src + 8 * sh) 6 := by
          apply getU_eq_of_hi_zero (by omega)
          intro j hj1 hj2
          rw [show src + 8 * sh + 8 * j = src + 8 * (sh + j) by ring]
          exact hhi_zero (sh + j) (by omega) (by omega)
        rw [hhi_eq]
        unfold getU; apply Finset.sum_congr rfl; intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [hcp j hj', if_pos (by omega), show src + 8 * sh + 8 * j = src + 8 * (sh + j) by ring]
      · have hhi_eq : getU s' dst 6 = getU s' dst (FP_L_W - sh) := by
          apply getU_eq_of_hi_zero (by omega)
          intro j hj1 hj2
          rw [hcp j hj2, if_neg (by omega)]
        rw [hhi_eq]
        unfold getU; apply Finset.sum_congr rfl; intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [hcp j (by omega), if_pos (by omega), show src + 8 * sh + 8 * j = src + 8 * (sh + j) by ring]
    · have hlt : getU s src FP_L_W < 2 ^ (64 * sh) :=
        lt_of_lt_of_le (getU_lt_pow64 s src FP_L_W) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.div_eq_of_lt hlt, hdst_U]
      unfold getU; apply Finset.sum_eq_zero; intro j hj
      rw [hcp j (Finset.mem_range.mp hj), if_neg (by omega)]; simp
  rw [hnat_div]; push_cast; rfl

/-- If word `w < L` is nonzero, then `2 ^ (64 * w) ≤ getU s ptr L` (generic in `L` so `Finset.range` never unfolds). -/
private theorem pow64_le_getU_of_rdW_nz {s : State} {ptr L w : Nat}
    (hw : w < L) (hnz : rdW s (ptr + 8 * w) ≠ 0#64) :
    2 ^ (64 * w) ≤ getU s ptr L := by
  have hw_pos : 1 ≤ (rdW s (ptr + 8 * w)).toNat := by
    by_contra h0; apply hnz; exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
  have hle := Finset.single_le_sum (f := fun j => (rdW s (ptr + 8 * j)).toNat * 2 ^ (64 * j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hw)
  exact le_trans (le_trans (le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ hw_pos)) hle

/-- Generic `sh_D = topW - 3` bounds on `getU / 2^(64 * sh_D)` (generic in `L` so `2^(64*93)` never reduces). -/
private theorem sh_D_div_bounds {s : State} {dA L topW : Nat}
    (htop_lt : topW < L)
    (htop_nz : rdW s (dA + 8 * topW) ≠ 0#64)
    (htop_hi : ∀ t, topW < t → t < L → rdW s (dA + 8 * t) = 0#64)
    (hU_eq : (getU s dA L : Int) = getS s dA L) :
    (topW - 3 = 0 ∨ (2 : Int) ^ 192 ≤ getS s dA L / (2 : Int) ^ (64 * (topW - 3))) ∧
    getS s dA L / (2 : Int) ^ (64 * (topW - 3)) < (2 : Int) ^ 256 := by
  set sh_D := topW - 3
  have hpos2 : 0 < 2 ^ (64 * sh_D) := Nat.pow_pos (by decide : 0 < 2)
  constructor
  · by_cases h0 : sh_D = 0
    · exact Or.inl h0
    · right
      have hge : 2 ^ (64 * topW) ≤ getU s dA L := pow64_le_getU_of_rdW_nz htop_lt htop_nz
      have hpow : 2 ^ 192 * 2 ^ (64 * sh_D) = 2 ^ (64 * topW) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hnat : 2 ^ 192 ≤ getU s dA L / 2 ^ (64 * sh_D) :=
        (Nat.le_div_iff_mul_le hpos2).mpr (by rw [hpow]; exact hge)
      have hnatI : ((2 ^ 192 : Nat) : Int) ≤ ((getU s dA L / 2 ^ (64 * sh_D) : Nat) : Int) :=
        Int.ofNat_le.mpr hnat
      rw [Int.natCast_ediv, Int.natCast_pow, Int.natCast_pow] at hnatI
      rw [← hU_eq]; exact hnatI
  · have hU_lt : getU s dA L < 2 ^ (64 * (topW + 1)) := by
      rw [getU_eq_of_hi_zero (m := topW + 1) (by omega) (fun j hj1 hj2 => htop_hi j (by omega) hj2)]
      exact getU_lt_pow64 s dA (topW + 1)
    have hpow : 2 ^ (64 * (topW + 1)) ≤ 2 ^ 256 * 2 ^ (64 * sh_D) := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have hnat : getU s dA L / 2 ^ (64 * sh_D) < 2 ^ 256 :=
      (Nat.div_lt_iff_lt_mul hpos2).mpr (lt_of_lt_of_le hU_lt hpow)
    have hnatI : ((getU s dA L / 2 ^ (64 * sh_D) : Nat) : Int) < ((2 ^ 256 : Nat) : Int) :=
      Int.ofNat_lt.mpr hnat
    rw [Int.natCast_ediv, Int.natCast_pow, Int.natCast_pow] at hnatI
    rw [← hU_eq]; exact hnatI

/-- If word `sh + 5 < FP_L_W` of nonnegative `src` has `toNat ≥ 2^32`, then `getS src / 2^(64*sh) ≥ 2^352`. -/
theorem dLoc_ge_pow352_of_w5_hi {s : State} {src sh : Nat}
    (hsrc_nn : 0 ≤ getS s src FP_L_W) (h5 : sh + 5 < FP_L_W)
    (hhi : 2 ^ 32 ≤ (rdW s (src + 8 * (sh + 5))).toNat) :
    (2 : Int) ^ 352 ≤ getS s src FP_L_W / (2 : Int) ^ (64 * sh) := by
  have hU_src : (getU s src FP_L_W : Int) = getS s src FP_L_W := by
    unfold getS at hsrc_nn ⊢; dsimp only at hsrc_nn ⊢; split_ifs at hsrc_nn ⊢ with h
    · rfl
    · exfalso; have hlt := getU_lt_pow64 s src FP_L_W
      have hltI : (getU s src FP_L_W : Int) < (2 : Int) ^ (64 * FP_L_W) := by exact_mod_cast hlt
      push_cast at hsrc_nn; exact not_lt_of_ge hsrc_nn (sub_neg.mpr hltI)
  have hterm_le : 2 ^ 32 * 2 ^ (64 * (sh + 5)) ≤ getU s src FP_L_W := by
    have hle := Finset.single_le_sum (f := fun j => (rdW s (src + 8 * j)).toNat * 2 ^ (64 * j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h5)
    exact le_trans (Nat.mul_le_mul_right _ hhi) hle
  have hpow_le : 2 ^ 352 * 2 ^ (64 * sh) ≤ getU s src FP_L_W := by
    have hpow_eq : 2 ^ 352 * 2 ^ (64 * sh) = 2 ^ 32 * 2 ^ (64 * (sh + 5)) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rwa [hpow_eq]
  have hdiv_nat : 2 ^ 352 ≤ getU s src FP_L_W / 2 ^ (64 * sh) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr hpow_le
  have hdiv_I : ((2 ^ 352 : Nat) : Int) ≤ ((getU s src FP_L_W / 2 ^ (64 * sh) : Nat) : Int) :=
    Int.ofNat_le.mpr hdiv_nat
  rw [Int.natCast_pow, Int.natCast_ediv, Int.natCast_pow] at hdiv_I
  rw [← hU_src]; exact hdiv_I

/-- If some word `w ∈ [sh + 6, FP_L_W)` of nonnegative `src` is nonzero, then `getS src / 2^(64*sh) ≥ 2^384`. -/
theorem dLoc_ge_pow384_of_hi_nz {s : State} {src sh w : Nat}
    (hsrc_nn : 0 ≤ getS s src FP_L_W) (hw_lo : sh + 6 ≤ w) (hw_hi : w < FP_L_W)
    (hnz : rdW s (src + 8 * w) ≠ 0#64) :
    (2 : Int) ^ 384 ≤ getS s src FP_L_W / (2 : Int) ^ (64 * sh) := by
  have hU_src : (getU s src FP_L_W : Int) = getS s src FP_L_W := by
    unfold getS at hsrc_nn ⊢; dsimp only at hsrc_nn ⊢; split_ifs at hsrc_nn ⊢ with h
    · rfl
    · exfalso; have hlt := getU_lt_pow64 s src FP_L_W
      have hltI : (getU s src FP_L_W : Int) < (2 : Int) ^ (64 * FP_L_W) := by exact_mod_cast hlt
      push_cast at hsrc_nn; exact not_lt_of_ge hsrc_nn (sub_neg.mpr hltI)
  have hw_pos : 1 ≤ (rdW s (src + 8 * w)).toNat := by
    by_contra h0; apply hnz; exact BitVec.eq_of_toNat_eq (by simp; omega)
  have hterm_le : 2 ^ (64 * w) ≤ getU s src FP_L_W := by
    have hmem : w ∈ Finset.range FP_L_W := Finset.mem_range.mpr hw_hi
    have hle := Finset.single_le_sum (f := fun j => (rdW s (src + 8 * j)).toNat * 2 ^ (64 * j))
      (fun _ _ => Nat.zero_le _) hmem
    have h1 : 2 ^ (64 * w) ≤ (rdW s (src + 8 * w)).toNat * 2 ^ (64 * w) := by
      calc 2 ^ (64 * w) = 1 * 2 ^ (64 * w) := (Nat.one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ hw_pos
    exact le_trans h1 hle
  have hpow_le : 2 ^ 384 * 2 ^ (64 * sh) ≤ getU s src FP_L_W := by
    calc 2 ^ 384 * 2 ^ (64 * sh) = 2 ^ (384 + 64 * sh) := (Nat.pow_add _ _ _).symm
      _ ≤ 2 ^ (64 * w) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ getU s src FP_L_W := hterm_le
  have hdiv_nat : 2 ^ 384 ≤ getU s src FP_L_W / 2 ^ (64 * sh) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr hpow_le
  rw [← hU_src]; exact_mod_cast hdiv_nat

/-- Exact unpack identity: writing `8`-word nonnegative `v < 2^(64*(94 - sh) - 1)` at offset `sh`
into a zeroed `94`-word buffer produces `getS dst 94 = v * 2^(64 * sh)`. -/
theorem getS_unpack_br_eq {s s' : State} {dst src sh : Nat}
    (hsh_le : sh < FP_L_W)
    (hv_nn : 0 ≤ getS s src FP_ENUM_L_W)
    (hv_fit : getS s src FP_ENUM_L_W * (2 : Int) ^ (64 * sh) < (2 : Int) ^ (64 * FP_L_W - 1))
    (hlo : ∀ j < sh, rdW s' (dst + 8 * j) = 0#64)
    (hmid : ∀ j < FP_ENUM_L_W, sh + j < FP_L_W → rdW s' (dst + 8 * (sh + j)) = rdW s (src + 8 * j))
    (hhi : ∀ j, sh + FP_ENUM_L_W ≤ j → j < FP_L_W → rdW s' (dst + 8 * j) = 0#64) :
    getS s' dst FP_L_W = getS s src FP_ENUM_L_W * (2 : Int) ^ (64 * sh) := by
  have hU_src : (getU s src FP_ENUM_L_W : Int) = getS s src FP_ENUM_L_W := by
    unfold getS at hv_nn ⊢; dsimp only at hv_nn ⊢; split_ifs at hv_nn ⊢ with h
    · rfl
    · exfalso; have hlt := getU_lt_pow64 s src FP_ENUM_L_W
      have hltI : (getU s src FP_ENUM_L_W : Int) < (2 : Int) ^ (64 * FP_ENUM_L_W) := by exact_mod_cast hlt
      push_cast at hv_nn; exact not_lt_of_ge hv_nn (sub_neg.mpr hltI)
  have hU_fit_box : Unit → getU s src FP_ENUM_L_W * 2 ^ (64 * sh) < 2 ^ (64 * FP_L_W - 1) := fun _ => by
    rw [← hU_src] at hv_fit; exact_mod_cast hv_fit
  clear hv_fit
  have hU_lt_rem : getU s src FP_ENUM_L_W < 2 ^ (64 * (FP_L_W - sh)) := by
    have hmul : getU s src FP_ENUM_L_W * 2 ^ (64 * sh) < 2 ^ (64 * (FP_L_W - sh)) * 2 ^ (64 * sh) := by
      rw [← Nat.pow_add, show 64 * (FP_L_W - sh) + 64 * sh = 64 * FP_L_W by omega]
      exact lt_trans (hU_fit_box ()) (Nat.pow_lt_pow_right (by decide) (by decide))
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hsp := getU_split s' dst sh (FP_L_W - sh)
  rw [Nat.add_sub_cancel' (le_of_lt hsh_le)] at hsp
  have hlo0 : getU s' dst sh = 0 := by
    unfold getU; apply Finset.sum_eq_zero; intro j hj
    rw [hlo j (Finset.mem_range.mp hj)]; simp
  have hhi_eq : getU s' (dst + 8 * sh) (FP_L_W - sh) = getU s src FP_ENUM_L_W := by
    by_cases h8 : sh + FP_ENUM_L_W ≤ FP_L_W
    · rw [getU_eq_of_hi_zero (m := FP_ENUM_L_W) (by omega) (fun j hj1 hj2 => by
        rw [show dst + 8 * sh + 8 * j = dst + 8 * (sh + j) by ring]
        exact hhi (sh + j) (by omega) (by omega))]
      unfold getU; apply Finset.sum_congr rfl; intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show dst + 8 * sh + 8 * j = dst + 8 * (sh + j) by ring, hmid j hj' (by omega)]
    · have hsrc_hi : getU s src FP_ENUM_L_W = getU s src (FP_L_W - sh) := by
        have hsp2 := getU_split s src (FP_L_W - sh) (FP_ENUM_L_W - (FP_L_W - sh))
        rw [Nat.add_sub_cancel' (by omega)] at hsp2
        have hq0 : getU s (src + 8 * (FP_L_W - sh)) (FP_ENUM_L_W - (FP_L_W - sh)) = 0 := by
          by_contra hne
          have hge1 : 1 ≤ getU s (src + 8 * (FP_L_W - sh)) (FP_ENUM_L_W - (FP_L_W - sh)) := Nat.pos_of_ne_zero hne
          have hge : 2 ^ (64 * (FP_L_W - sh)) ≤ getU s src FP_ENUM_L_W := by
            rw [hsp2]; calc 2 ^ (64 * (FP_L_W - sh)) = 2 ^ (64 * (FP_L_W - sh)) * 1 := (Nat.mul_one _).symm
              _ ≤ 2 ^ (64 * (FP_L_W - sh)) * _ := Nat.mul_le_mul_left _ hge1
              _ ≤ _ := Nat.le_add_left _ _
          exact not_le_of_gt hU_lt_rem hge
        rw [hsp2, hq0, mul_zero, add_zero]
      rw [hsrc_hi]
      unfold getU; apply Finset.sum_congr rfl; intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show dst + 8 * sh + 8 * j = dst + 8 * (sh + j) by ring, hmid j (by omega) (by omega)]
  have hdst_U : getU s' dst FP_L_W = getU s src FP_ENUM_L_W * 2 ^ (64 * sh) := by
    rw [hsp, hlo0, zero_add, hhi_eq, Nat.mul_comm]
  rw [getS_eq_getU_of_lt (by rw [hdst_U]; exact hU_fit_box ()), hdst_U, ← hU_src]
  push_cast; rfl

/-! ## Section 2: Entry Points (`3828..3840` Primal, `3841..3850` Dual) -/

private theorem pc_branch_bwd {idx off target : Nat} (hidx : idx < 2 ^ 40) (hlo : 4096 ≤ off) (hhi : off < 8192)
    (ht : 4096 + 4 * target + (8192 - off) = 4096 + 4 * idx) :
    BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 (BitVec.ofNat 13 off) =
      BitVec.ofNat 64 (4096 + 4 * target) := by
  have hse : (signExtend13 (BitVec.ofNat 13 off)).toNat = 2 ^ 64 - (8192 - off) := by
    have hmsb : (BitVec.ofNat 13 off).msb = true := by
      rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat]
      exact decide_eq_true (by omega)
    simp only [signExtend13, BitVec.toNat_signExtend, hmsb, ↓reduceIte,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hse, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hidx64 : 4096 + 4 * idx < 2 ^ 64 := by omega
  have ht64 : 4096 + 4 * target < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hidx64, Nat.mod_eq_of_lt ht64]
  have hsum : 4096 + 4 * idx + (2 ^ 64 - (8192 - off)) = 4096 + 4 * target + 2 ^ 64 := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ht64]

/-- Primal entry (`3828..3840 → 3851`): computes `x5 = dlay.eb` and `x7 = dlay.locSave`. -/
private theorem run_wrap_loc_entry_primal {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_enum_wrap_loc_primal))
    (hregs : FPRegs dlay.toFPLayout s)
    (hpdeb : rdW s (dlay.db + 96) = BitVec.ofNat 64 dlay.dualEb) :
    ∃ sf : State, GuardedRunsLe regions s sf 16 16 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_enum_wrap_loc_common) ∧
      sf.mem = s.mem ∧
      FPRegs dlay.toFPLayout sf ∧
      sf.getReg .x5 = BitVec.ofNat 64 dlay.eb ∧
      sf.getReg .x7 = BitVec.ofNat 64 dlay.locSave ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → sf.getReg r = s.getReg r) := by
  have hk1 := dlay.hk1; have hkN := dlay.hkN
  have hk_lt : k < 2 ^ 64 := lt_of_le_of_lt hkN (by decide)
  have hdb_w := dlay.dbHdr82_ok.toRead.word (show 12 < 82 by decide)
  have hdb96 : dlay.db + 8 * 12 = dlay.db + 96 := by omega
  rw [hdb96] at hdb_w
  obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_addi_neg1_ex (idx := 3828) (by decide) hpc dec_3828
    hregs.hx8 hk1 hk_lt (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_mul_nat_ex (idx := 3829) (by decide) hpc1 dec_3829
    ((hr1 .x8 (by decide)).trans hregs.hx8) hx6_1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_srli1_nat_ex (idx := 3830) (by decide) hpc2 dec_3830 hx6_2
    (lt_trans (lt_of_le_of_lt (Nat.mul_le_mul hkN (show k - 1 ≤ FP_N by omega)) (show FP_N * FP_N < 2 ^ 40 by decide)) (by decide)) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_li_nat_ex (idx := 3831) (rd := .x5) (rd_nat := 8 * FP_L_MU)
    (by decide) hpc3 dec_3831 (by decide) (by decide) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_mul_nat_ex (idx := 3832) (by decide) hpc4 dec_3832
    ((hr4 .x6 (by decide)).trans hx6_3) hx5_4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_add_nat_ex (idx := 3833) (by decide) hpc5 dec_3833
    ((hr5 .x26 (by decide)).trans ((hr4 .x26 (by decide)).trans ((hr3 .x26 (by decide)).trans
      ((hr2 .x26 (by decide)).trans ((hr1 .x26 (by decide)).trans hregs.hx26))))) hx6_5 (by decide)
  have heb_eq : dlay.muBase + k * (k - 1) / 2 * (8 * FP_L_MU) = dlay.eb := rfl
  rw [heb_eq] at hx5_6
  obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_li_nat_ex (idx := 3834) (rd := .x6) (rd_nat := 110)
    (by decide) hpc6 dec_3834 (by decide) (by decide) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ := step_slli_nat_ex (idx := 3835) (sh := 11)
    (by decide) hpc7 dec_3835 hx6_7 rfl (by decide) (by decide) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx6_9, hr9⟩ := step_addi_nat_ex (idx := 3836) (rd := .x6) (off := 1744)
    (by decide) hpc8 dec_3836 hx6_8 (by decide) (by decide) (by decide)
  have h227 : 110 * 2 ^ 11 + 1744 = 8 * fpEnumWords := by decide
  rw [h227] at hx6_9
  obtain ⟨s10, r10, hpc10, hm10, hx7_10, hr10⟩ := step_add_nat_ex (idx := 3837) (by decide) hpc9 dec_3837
    ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans hx5_6))) hx6_9 (by decide)
  rw [dlay.db_ge_eb] at hx7_10
  have hm10_s : s10.mem = s.mem :=
    hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))
  obtain ⟨s11, r11, hpc11, hm11, hx7_11, hr11⟩ := step_ld_ex (idx := 3838) (addr := dlay.db + 96)
    (by decide) hpc10 dec_3838
    (by rw [hx7_10, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    hdb_w.1 hdb_w.2.1 hdb_w.2.2 (by decide)
  have hx7_11v : s11.getReg .x7 = BitVec.ofNat 64 dlay.dualEb := by rw [hx7_11, rdW_of_mem_eq hm10_s, hpdeb]
  obtain ⟨s12, r12, hpc12, hm12, hx7_12, hr12⟩ := step_add_nat_ex (idx := 3839) (by decide) hpc11 dec_3839
    hx7_11v ((hr11 .x6 (by decide)).trans ((hr10 .x6 (by decide)).trans hx6_9)) (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hr13⟩ := step_j_ex (idx := 3840) (target := lbl_fp_enum_wrap_loc_common)
    (by decide) hpc12 dec_3840 (pc_jal_fwd (idx := 3840) (off := 44) (target := 3851) (by decide) (by decide))
  have hkeep : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s13.getReg r = s.getReg r := fun r h5 h6 h7 =>
    (hr13 r).trans ((hr12 r h7).trans ((hr11 r h7).trans ((hr10 r h7).trans ((hr9 r h6).trans ((hr8 r h6).trans
      ((hr7 r h6).trans ((hr6 r h5).trans ((hr5 r h6).trans ((hr4 r h5).trans ((hr3 r h6).trans
        ((hr2 r h6).trans (hr1 r h6))))))))))))
  refine ⟨s13,
    ((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
      (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
      (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
      (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
      (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo
      (GuardedRunsLe.of_exact r13) |>.mono (by decide) (by decide),
    hpc13, hm13.trans (hm12.trans (hm11.trans hm10_s)),
    FPRegs.of_sregs (fun r hm => hkeep r (by rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs,
    (hr13 .x5).trans ((hr12 .x5 (by decide)).trans ((hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans
      ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans hx5_6)))))),
    (hr13 .x7).trans hx7_12, hkeep⟩

/-- Dual entry (`3841..3850 → 3851`): computes `x5 = dlay.dualEb` and `x7 = dlay.locSave`. -/
private theorem run_wrap_loc_entry_dual {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_enum_wrap_loc_dual))
    (hregs : FPRegs dlay.dualEnumLayout.toFPLayout s) :
    ∃ sf : State, GuardedRunsLe regions s sf 13 13 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_enum_wrap_loc_common) ∧
      sf.mem = s.mem ∧
      FPRegs dlay.dualEnumLayout.toFPLayout sf ∧
      sf.getReg .x5 = BitVec.ofNat 64 dlay.dualEb ∧
      sf.getReg .x7 = BitVec.ofNat 64 dlay.locSave ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → sf.getReg r = s.getReg r) := by
  have hk1 : 1 ≤ FP_MAX_Q := by decide
  have hk_lt : FP_MAX_Q < 2 ^ 64 := by decide
  obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_addi_neg1_ex (idx := 3841) (by decide) hpc dec_3841
    hregs.hx8 hk1 hk_lt (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_mul_nat_ex (idx := 3842) (by decide) hpc1 dec_3842
    ((hr1 .x8 (by decide)).trans hregs.hx8) hx6_1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_srli1_nat_ex (idx := 3843) (by decide) hpc2 dec_3843 hx6_2
    (by decide) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_li_nat_ex (idx := 3844) (rd := .x5) (rd_nat := 8 * FP_L_MU)
    (by decide) hpc3 dec_3844 (by decide) (by decide) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_mul_nat_ex (idx := 3845) (by decide) hpc4 dec_3845
    ((hr4 .x6 (by decide)).trans hx6_3) hx5_4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_add_nat_ex (idx := 3846) (by decide) hpc5 dec_3846
    ((hr5 .x26 (by decide)).trans ((hr4 .x26 (by decide)).trans ((hr3 .x26 (by decide)).trans
      ((hr2 .x26 (by decide)).trans ((hr1 .x26 (by decide)).trans hregs.hx26))))) hx6_5 (by decide)
  have heb_eq : dlay.dualEnumLayout.muBase + FP_MAX_Q * (FP_MAX_Q - 1) / 2 * (8 * FP_L_MU) = dlay.dualEb := rfl
  rw [heb_eq] at hx5_6
  obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_li_nat_ex (idx := 3847) (rd := .x6) (rd_nat := 110)
    (by decide) hpc6 dec_3847 (by decide) (by decide) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ := step_slli_nat_ex (idx := 3848) (sh := 11)
    (by decide) hpc7 dec_3848 hx6_7 rfl (by decide) (by decide) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx6_9, hr9⟩ := step_addi_nat_ex (idx := 3849) (rd := .x6) (off := 1744)
    (by decide) hpc8 dec_3849 hx6_8 (by decide) (by decide) (by decide)
  have h227 : 110 * 2 ^ 11 + 1744 = 8 * fpEnumWords := by decide
  rw [h227] at hx6_9
  obtain ⟨s10, r10, hpc10, hm10, hx7_10, hr10⟩ := step_add_nat_ex (idx := 3850) (by decide) hpc9 dec_3850
    ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans hx5_6))) hx6_9 (by decide)
  have hkeep : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s10.getReg r = s.getReg r := fun r h5 h6 h7 =>
    (hr10 r h7).trans ((hr9 r h6).trans ((hr8 r h6).trans ((hr7 r h6).trans ((hr6 r h5).trans
      ((hr5 r h6).trans ((hr4 r h5).trans ((hr3 r h6).trans ((hr2 r h6).trans (hr1 r h6)))))))))
  refine ⟨s10,
    (((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
      (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
      (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
      (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10) |>.mono (by decide) (by decide),
    hpc10, hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))),
    FPRegs.of_sregs (fun r hm => hkeep r (by rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs,
    (hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans hx5_6))),
    hx7_10, hkeep⟩

/-! ## Section 3: Save Registers & Scan `D[a]` Top Word (`3851..3874 → 3875`) -/

/-- Scan loop (`3862..3868 → 3869`) finding the highest nonzero word of `D[a]`. -/
private theorem run_wrap_loc_scan_lp {regions : MemoryRegions} {dA : Nat} {s0 : State}
    (hdA : BufOk regions dA FP_L_W false)
    (hD_pos : 0 < getU s0 dA FP_L_W) :
    ∀ w : Nat, w < FP_L_W → ∀ s : State, s.mem = s0.mem →
      (∀ t, w < t → t < FP_L_W → rdW s0 (dA + 8 * t) = 0#64) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 3862) →
      s.getReg .x12 = BitVec.ofNat 64 dA →
      s.getReg .x13 = BitVec.ofNat 64 w →
      ∃ (sf : State) (topW : Nat),
        GuardedRunsLe regions s sf (6 * (w + 1)) (6 * (w + 1)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 3869) ∧
        sf.mem = s.mem ∧
        topW ≤ w ∧
        rdW s0 (dA + 8 * topW) ≠ 0#64 ∧
        (∀ t, topW < t → t < FP_L_W → rdW s0 (dA + 8 * t) = 0#64) ∧
        sf.getReg .x13 = BitVec.ofNat 64 topW ∧
        (∀ r, r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → sf.getReg r = s.getReg r) := by
  intro w
  induction w with
  | zero =>
    intro _ s hms hhi hpc hx12 hx13
    have hnz0 : rdW s0 (dA + 8 * 0) ≠ 0#64 := by
      intro hz
      have h0 : getU s0 dA FP_L_W = 0 := by
        unfold getU; apply Finset.sum_eq_zero; intro j hj
        have hj' := Finset.mem_range.mp hj
        by_cases h0 : j = 0
        · subst h0; rw [hz]; simp
        · rw [hhi j (by omega) hj']; simp
      omega
    have hw0 := hdA.word (show 0 < FP_L_W by decide)
    obtain ⟨s1, r1, hpc1, hm1, hx14_1, hr1⟩ := step_slli3_nat_ex (idx := 3862) (by decide) hpc dec_3862 hx13 (by decide) (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx14_2, hr2⟩ := step_add_nat_ex (idx := 3863) (by decide) hpc1 dec_3863
      ((hr1 .x12 (by decide)).trans hx12) hx14_1 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx15_3, hr3⟩ := step_ld_ex (idx := 3864) (addr := dA + 8 * 0) (by decide) hpc2 dec_3864
      (by rw [hx14_2, sext12_zero, BitVec.add_zero]) hw0.1 hw0.2.1 hw0.2.2 (by decide)
    have hx15_3ne : s3.getReg .x15 ≠ s3.getReg .x0 := by
      rw [hx15_3, getReg_x0, rdW_of_mem_eq (hm2.trans hm1), rdW_of_mem_eq hms]; exact hnz0
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bne_ex (idx := 3865) (target := 3869) (by decide) hpc3 dec_3865
      (Or.inl ⟨hx15_3ne, pc_branch_fwd (idx := 3865) (off := 16) (target := 3869) (by decide) (by decide)⟩)
    refine ⟨s4, 0,
      ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).mono (by decide) (by decide),
      hpc4, hm4.trans (hm3.trans (hm2.trans hm1)), le_rfl, hnz0, hhi,
      (hr4 .x13).trans ((hr3 .x13 (by decide)).trans ((hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13))),
      fun r h13 h14 h15 => (hr4 r).trans ((hr3 r h15).trans ((hr2 r h14).trans (hr1 r h14)))⟩
  | succ m ih =>
    intro hlt s hms hhi hpc hx12 hx13
    have hwm := hdA.word hlt
    obtain ⟨s1, r1, hpc1, hm1, hx14_1, hr1⟩ := step_slli3_nat_ex (idx := 3862) (by decide) hpc dec_3862 hx13 (by unfold FP_L_W at hlt; omega) (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx14_2, hr2⟩ := step_add_nat_ex (idx := 3863) (by decide) hpc1 dec_3863
      ((hr1 .x12 (by decide)).trans hx12) hx14_1 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx15_3, hr3⟩ := step_ld_ex (idx := 3864) (addr := dA + 8 * (m + 1)) (by decide) hpc2 dec_3864
      (by rw [hx14_2, sext12_zero, BitVec.add_zero]) hwm.1 hwm.2.1 hwm.2.2 (by decide)
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hrun3 := ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)
    by_cases hnz : rdW s0 (dA + 8 * (m + 1)) ≠ 0#64
    · obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bne_ex (idx := 3865) (target := 3869) (by decide) hpc3 dec_3865
        (Or.inl ⟨by rw [hx15_3, getReg_x0, rdW_of_mem_eq (hm2.trans hm1), rdW_of_mem_eq hms]; exact hnz,
          pc_branch_fwd (idx := 3865) (off := 16) (target := 3869) (by decide) (by decide)⟩)
      refine ⟨s4, m + 1, (hrun3.thenDo (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega),
        hpc4, hm4.trans hm3_s, le_rfl, hnz, hhi,
        (hr4 .x13).trans ((hr3 .x13 (by decide)).trans ((hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13))),
        fun r h13 h14 h15 => (hr4 r).trans ((hr3 r h15).trans ((hr2 r h14).trans (hr1 r h14)))⟩
    · push_neg at hnz
      obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bne_ex (idx := 3865) (target := 3866) (by decide) hpc3 dec_3865
        (Or.inr ⟨by rw [hx15_3, getReg_x0, rdW_of_mem_eq (hm2.trans hm1), rdW_of_mem_eq hms]; exact hnz, rfl⟩)
      obtain ⟨s5, r5, hpc5, hm5, hx13_5, hr5⟩ := step_addi_neg1_ex (idx := 3866) (by decide) hpc4 dec_3866
        ((hr4 .x13).trans ((hr3 .x13 (by decide)).trans ((hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13))))
        (by omega) (by unfold FP_L_W at hlt; omega) (by decide)
      rw [Nat.add_sub_cancel] at hx13_5
      have hge0 : ¬ BitVec.slt (s5.getReg .x13) (s5.getReg .x0) := by
        rw [hx13_5, getReg_x0, show (0#64) = BitVec.ofNat 64 0 from rfl,
          bv64_slt_of_nat_lt63_sd (by unfold FP_L_W at hlt; omega) (by decide)]
        omega
      obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_bge_ex (idx := 3867) (target := 3862) (by decide) hpc5 dec_3867
        (Or.inl ⟨hge0, pc_branch_bwd (idx := 3867) (off := 8172) (target := 3862) (by decide) (by decide) (by decide) (by decide)⟩)
      have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans hm3_s))
      have hhi_m : ∀ t, m < t → t < FP_L_W → rdW s0 (dA + 8 * t) = 0#64 := fun t ht1 ht2 => by
        by_cases heq : t = m + 1
        · subst heq; exact hnz
        · exact hhi t (by omega) ht2
      obtain ⟨sf, topW, rf, hpcf, hmf, htop_le, htop_nz, htop_hi, hx13f, hrf⟩ :=
        ih (by omega) s6 (hm6_s.trans hms) hhi_m hpc6
          ((hr6 .x12).trans ((hr5 .x12 (by decide)).trans ((hr4 .x12).trans ((hr3 .x12 (by decide)).trans
            ((hr2 .x12 (by decide)).trans ((hr1 .x12 (by decide)).trans hx12))))))
          ((hr6 .x13).trans hx13_5)
      refine ⟨sf, topW,
        ((((hrun3.thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
          (GuardedRunsLe.of_exact r6)).thenDo rf).mono (by omega) (by omega),
        hpcf, hmf.trans hm6_s, by omega, htop_nz, htop_hi, hx13f,
        fun r h13 h14 h15 => (hrf r h13 h14 h15).trans ((hr6 r).trans ((hr5 r h13).trans ((hr4 r).trans
          ((hr3 r h15).trans ((hr2 r h14).trans (hr1 r h14))))))⟩

private theorem step_addi_neg3_lt_ex {regions : MemoryRegions} {s : State} {idx a : Nat}
    {rd rs1 : Reg} (hidx : idx < 2 ^ 40) (ha : a < 3)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd rs1 (4093 : BitVec 12))))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      (s'.getReg rd).toInt = (a : Int) - 3 ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hse : (signExtend12 (4093 : BitVec 12)).toNat = 2 ^ 64 - 3 := by
    have hmsb : (4093 : BitVec 12).msb = true := by decide
    simp only [signExtend12, BitVec.toNat_signExtend, hmsb, ↓reduceIte, BitVec.toNat_setWidth,
      show (4093 : BitVec 12).toNat = 4093 by decide]
    omega
  have htoInt : (BitVec.ofNat 64 a + signExtend12 (4093 : BitVec 12)).toInt = (a : Int) - 3 := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_add, hse, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
    have hsum : a + (2 ^ 64 - 3) = 2 ^ 64 - (3 - a) := by omega
    rw [hsum, Nat.mod_eq_of_lt (by omega)]
    split_ifs with h <;> omega
  obtain ⟨s', r', hpc', hm', hrd', hoth⟩ := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := BitVec.ofNat 64 a + signExtend12 (4093 : BitVec 12))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1]) hrd
  exact ⟨s', by simpa only [instructionCycles] using r', hpc', hm', by rw [hrd', htoInt], hoth⟩

/-- Save registers into `locSave[0..7]` and scan `D[a]` for `sh_D = max(0, topW - 3)` (`3851..3874 → 3875`). -/
private theorem run_wrap_loc_save_scan {regions : MemoryRegions} {k inL outL a b ret : Nat}
    (elay : EnumLayout regions k inL outL) (locSave : Nat) {s : State}
    (hab : a < b) (hbk : b ≤ k) (hqN : b - a ≤ FP_MAX_Q)
    (hloc_ok : BufOk regions locSave fpEnumLocExtraWords true)
    (hloc_disj_d : elay.dBase + k * (8 * FP_L_W) ≤ locSave)
    (hDa_pos : 0 < getS s (elay.dAddr a) FP_L_W)
    (hDa_lt : getS s (elay.dAddr a) FP_L_W < (2 : Int) ^ (64 * (FP_L_W - 1)))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_enum_wrap_loc_common))
    (hregs : FPRegs elay.toFPLayout s)
    (hx1 : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 elay.eb)
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 locSave)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 b) :
    ∃ (sf : State) (sh_D : Nat),
      GuardedRunsLe regions s sf 600 600 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 3875) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr => InRange addr locSave (locSave + 64)) ∧
      sh_D ≤ 89 ∧
      (sh_D = 0 ∨ (2 : Int) ^ 192 ≤ getS s (elay.dAddr a) FP_L_W / (2 : Int) ^ (64 * sh_D)) ∧
      getS s (elay.dAddr a) FP_L_W / (2 : Int) ^ (64 * sh_D) < (2 : Int) ^ 256 ∧
      rdW sf (locSave + 0) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      rdW sf (locSave + 8) = BitVec.ofNat 64 k ∧
      rdW sf (locSave + 16) = BitVec.ofNat 64 a ∧
      rdW sf (locSave + 24) = BitVec.ofNat 64 (b - a) ∧
      rdW sf (locSave + 32) = BitVec.ofNat 64 elay.dBase ∧
      rdW sf (locSave + 40) = BitVec.ofNat 64 elay.muBase ∧
      rdW sf (locSave + 48) = BitVec.ofNat 64 sh_D ∧
      rdW sf (locSave + 56) = BitVec.ofNat 64 elay.eb ∧
      sf.getReg .x6 = BitVec.ofNat 64 (b - a) ∧
      sf.getReg .x7 = BitVec.ofNat 64 locSave ∧
      sf.getReg .x10 = BitVec.ofNat 64 a ∧
      sf.getReg .x13 = BitVec.ofNat 64 0 ∧
      sf.getReg .x28 = BitVec.ofNat 64 sh_D ∧
      sf.getReg .x29 = BitVec.ofNat 64 (locSave + 64) := by
  have hDa_lt_box : Unit → getS s (elay.dAddr a) FP_L_W < (2 : Int) ^ (64 * (FP_L_W - 1)) := fun _ => hDa_lt
  clear hDa_lt
  have hsave_ok := hloc_ok.sub (off := 0) (n := 8) (by unfold fpEnumLocExtraWords; omega)
  have hlt_sv := hsave_ok.lt_pow64
  have hw0 := hsave_ok.word (show 0 < 8 by decide)
  have hw1 := hsave_ok.word (show 1 < 8 by decide)
  have hw2 := hsave_ok.word (show 2 < 8 by decide)
  have hw3 := hsave_ok.word (show 3 < 8 by decide)
  have hw4 := hsave_ok.word (show 4 < 8 by decide)
  have hw5 := hsave_ok.word (show 5 < 8 by decide)
  have hw6 := hsave_ok.word (show 6 < 8 by decide)
  have hw7 := hsave_ok.word (show 7 < 8 by decide)
  have hdA_ok := elay.dAddr_ok (j := a) (by omega)
  have ha_lt : a < 2 ^ 63 := lt_of_lt_of_le (by omega) (le_trans elay.hkN (by decide))
  have hb_lt : b < 2 ^ 63 := lt_of_le_of_lt hbk (lt_of_le_of_lt elay.hkN (by decide))
  -- 3851: SUB x6, x11, x10 (= b - a)
  obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_sub_nat_ex (idx := 3851) (by decide) hpc dec_3851
    hx11 hx10 (by omega) (by omega) (by decide)
  -- 3852..3858: SD locSave + {0,8,16,24,32,40,56}
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (idx := 3852) (addr := locSave + 0) (by decide) hpc1 dec_3852
    (by rw [(hr1 .x7 (by decide)).trans hx7, sext12_zero, BitVec.add_zero]; rfl) hw0.1 hw0.2.1 hw0.2.2
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (idx := 3853) (addr := locSave + 8) (by decide) hpc2 dec_3853
    (by rw [(hr2 .x7).trans ((hr1 .x7 (by decide)).trans hx7), show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hw1.1 hw1.2.1 hw1.2.2
  obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (idx := 3854) (addr := locSave + 16) (by decide) hpc3 dec_3854
    (by rw [(hr3 .x7).trans ((hr2 .x7).trans ((hr1 .x7 (by decide)).trans hx7)), show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hw2.1 hw2.2.1 hw2.2.2
  obtain ⟨s5, r5, hpc5, hwr5, hfr5, hr5⟩ := step_sd_ex (idx := 3855) (addr := locSave + 24) (by decide) hpc4 dec_3855
    (by rw [(hr4 .x7).trans ((hr3 .x7).trans ((hr2 .x7).trans ((hr1 .x7 (by decide)).trans hx7))), show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hw3.1 hw3.2.1 hw3.2.2
  obtain ⟨s6, r6, hpc6, hwr6, hfr6, hr6⟩ := step_sd_ex (idx := 3856) (addr := locSave + 32) (by decide) hpc5 dec_3856
    (by rw [(hr5 .x7).trans ((hr4 .x7).trans ((hr3 .x7).trans ((hr2 .x7).trans ((hr1 .x7 (by decide)).trans hx7)))), show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hw4.1 hw4.2.1 hw4.2.2
  obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (idx := 3857) (addr := locSave + 40) (by decide) hpc6 dec_3857
    (by rw [(hr6 .x7).trans ((hr5 .x7).trans ((hr4 .x7).trans ((hr3 .x7).trans ((hr2 .x7).trans ((hr1 .x7 (by decide)).trans hx7))))), show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hw5.1 hw5.2.1 hw5.2.2
  obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ := step_sd_ex (idx := 3858) (addr := locSave + 56) (by decide) hpc7 dec_3858
    (by rw [(hr7 .x7).trans ((hr6 .x7).trans ((hr5 .x7).trans ((hr4 .x7).trans ((hr3 .x7).trans ((hr2 .x7).trans ((hr1 .x7 (by decide)).trans hx7)))))), show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hw7.1 hw7.2.1 hw7.2.2
  have hkeep8 : ∀ r, r ≠ .x6 → s8.getReg r = s.getReg r := fun r h6 =>
    (hr8 r).trans ((hr7 r).trans ((hr6 r).trans ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r h6)))))))
  have hx6_8 : s8.getReg .x6 = BitVec.ofNat 64 (b - a) :=
    (hr8 .x6).trans ((hr7 .x6).trans ((hr6 .x6).trans ((hr5 .x6).trans ((hr4 .x6).trans ((hr3 .x6).trans ((hr2 .x6).trans hx6_1))))))
  have hmem8 : MemExcept s s8 (fun addr => InRange addr locSave (locSave + 64)) := fun addr ha hnot => by
    unfold InRange at hnot
    rw [hfr8 addr ha (by omega), hfr7 addr ha (by omega), hfr6 addr ha (by omega),
        hfr5 addr ha (by omega), hfr4 addr ha (by omega), hfr3 addr ha (by omega),
        hfr2 addr ha (by omega), rdW_of_mem_eq hm1]
  have hlt_sv_off : ∀ off < 64, locSave + off < 2 ^ 64 := fun off hoff => by omega
  have hsv8_0 : rdW s8 (locSave + 0) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hfr8 (locSave + 0) (hlt_sv_off 0 (by decide)) (by omega),
        hfr7 (locSave + 0) (hlt_sv_off 0 (by decide)) (by omega),
        hfr6 (locSave + 0) (hlt_sv_off 0 (by decide)) (by omega),
        hfr5 (locSave + 0) (hlt_sv_off 0 (by decide)) (by omega),
        hfr4 (locSave + 0) (hlt_sv_off 0 (by decide)) (by omega),
        hfr3 (locSave + 0) (hlt_sv_off 0 (by decide)) (by omega),
        hwr2, hr1 .x1 (by decide), hx1]
  have hsv8_8 : rdW s8 (locSave + 8) = BitVec.ofNat 64 k := by
    rw [hfr8 (locSave + 8) (hlt_sv_off 8 (by decide)) (by omega),
        hfr7 (locSave + 8) (hlt_sv_off 8 (by decide)) (by omega),
        hfr6 (locSave + 8) (hlt_sv_off 8 (by decide)) (by omega),
        hfr5 (locSave + 8) (hlt_sv_off 8 (by decide)) (by omega),
        hfr4 (locSave + 8) (hlt_sv_off 8 (by decide)) (by omega),
        hwr3, hr2 .x8, hr1 .x8 (by decide), hregs.hx8]
  have hsv8_16 : rdW s8 (locSave + 16) = BitVec.ofNat 64 a := by
    rw [hfr8 (locSave + 16) (hlt_sv_off 16 (by decide)) (by omega),
        hfr7 (locSave + 16) (hlt_sv_off 16 (by decide)) (by omega),
        hfr6 (locSave + 16) (hlt_sv_off 16 (by decide)) (by omega),
        hfr5 (locSave + 16) (hlt_sv_off 16 (by decide)) (by omega),
        hwr4, hr3 .x10, hr2 .x10, hr1 .x10 (by decide), hx10]
  have hsv8_24 : rdW s8 (locSave + 24) = BitVec.ofNat 64 (b - a) := by
    rw [hfr8 (locSave + 24) (hlt_sv_off 24 (by decide)) (by omega),
        hfr7 (locSave + 24) (hlt_sv_off 24 (by decide)) (by omega),
        hfr6 (locSave + 24) (hlt_sv_off 24 (by decide)) (by omega),
        hwr5, hr4 .x6, hr3 .x6, hr2 .x6, hx6_1]
  have hsv8_32 : rdW s8 (locSave + 32) = BitVec.ofNat 64 elay.dBase := by
    rw [hfr8 (locSave + 32) (hlt_sv_off 32 (by decide)) (by omega),
        hfr7 (locSave + 32) (hlt_sv_off 32 (by decide)) (by omega),
        hwr6, hr5 .x23, hr4 .x23, hr3 .x23, hr2 .x23, hr1 .x23 (by decide), hregs.hx23]
  have hsv8_40 : rdW s8 (locSave + 40) = BitVec.ofNat 64 elay.muBase := by
    rw [hfr8 (locSave + 40) (hlt_sv_off 40 (by decide)) (by omega),
        hwr7, hr6 .x26, hr5 .x26, hr4 .x26, hr3 .x26, hr2 .x26, hr1 .x26 (by decide), hregs.hx26]
  have hsv8_56 : rdW s8 (locSave + 56) = BitVec.ofNat 64 elay.eb := by
    rw [hwr8, hr7 .x5, hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5 (by decide), hx5]
  -- 3859..3861: x12 = dAddr a, x13 = 93
  obtain ⟨s9, r9, hpc9, hm9, hx12_9, hr9⟩ := step_mul_nat_ex (idx := 3859) (by decide) hpc8 dec_3859
    ((hkeep8 .x10 (by decide)).trans hx10) ((hkeep8 .x18 (by decide)).trans hregs.hx18) (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_add_nat_ex (idx := 3860) (by decide) hpc9 dec_3860
    ((hr9 .x23 (by decide)).trans ((hkeep8 .x23 (by decide)).trans hregs.hx23)) hx12_9 (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx13_11, hr11⟩ := step_li_nat_ex (idx := 3861) (rd := .x13) (rd_nat := 93)
    (by decide) hpc10 dec_3861 (by decide) (by decide) (by decide)
  have hm11_8 : s11.mem = s8.mem := hm11.trans (hm10.trans hm9)
  have hdA_mem11 : getU s11 (elay.dAddr a) FP_L_W = getU s (elay.dAddr a) FP_L_W :=
    getU_congr fun j hj => by
      rw [rdW_of_mem_eq hm11_8]
      apply hmem8 _ (by have := hdA_ok.lt_pow64; omega)
      intro h; unfold InRange at h; simp only [FPLayout.dAddr] at h
      have h1 : (a + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hU_Da : (getU s (elay.dAddr a) FP_L_W : Int) = getS s (elay.dAddr a) FP_L_W := by
    unfold getS at hDa_pos ⊢; dsimp only at hDa_pos ⊢; split_ifs at hDa_pos ⊢ with h
    · rfl
    · exfalso; have hlt := getU_lt_pow64 s (elay.dAddr a) FP_L_W
      have hltI : (getU s (elay.dAddr a) FP_L_W : Int) < (2 : Int) ^ (64 * FP_L_W) := by exact_mod_cast hlt
      push_cast at hDa_pos; exact not_lt_of_ge (le_of_lt (sub_neg.mpr hltI)) hDa_pos
  have hU_Da_pos : 0 < getU s11 (elay.dAddr a) FP_L_W := by rw [hdA_mem11]; omega
  -- 3862..3868 -> 3869: scan_lp
  obtain ⟨s12, topW, r12, hpc12, hm12, htop_le, htop_nz, htop_hi, hx13_12, hr12⟩ :=
    run_wrap_loc_scan_lp hdA_ok.toRead hU_Da_pos 93 (by decide) s11 rfl (fun t ht1 ht2 => by unfold FP_L_W at ht2; omega)
      hpc11 ((hr11 .x12 (by decide)).trans hx12_10) hx13_11
  have htop_le92 : topW ≤ 92 := by
    by_contra hgt
    have h93 : topW = 93 := by omega
    subst h93
    have hge2 : 2 ^ (64 * 93) ≤ getU s11 (elay.dAddr a) FP_L_W :=
      pow64_le_getU_of_rdW_nz (show 93 < FP_L_W by decide) htop_nz
    rw [hdA_mem11] at hge2
    have hgeI : (2 : Int) ^ (64 * 93) ≤ getS s (elay.dAddr a) FP_L_W := by
      have h1 : ((2 ^ (64 * 93) : Nat) : Int) ≤ (getU s (elay.dAddr a) FP_L_W : Int) := Int.ofNat_le.mpr hge2
      rw [Int.natCast_pow] at h1; rw [← hU_Da]; exact h1
    have hltI : getS s (elay.dAddr a) FP_L_W < (2 : Int) ^ (64 * 93) := hDa_lt_box ()
    exact not_lt_of_ge hgeI hltI
  -- 3869..3871 -> 3872: x28 = sh_D = max(0, topW - 3)
  set sh_D : Nat := topW - 3
  have hsh_le : sh_D ≤ 89 := by omega
  have hstep_sh : ∃ s15 : State, GuardedRunsLe regions s12 s15 3 3 ∧
      s15.pc = BitVec.ofNat 64 (4096 + 4 * 3872) ∧ s15.mem = s12.mem ∧
      s15.getReg .x28 = BitVec.ofNat 64 sh_D ∧ (∀ r, r ≠ .x28 → s15.getReg r = s12.getReg r) := by
    by_cases h3 : 3 ≤ topW
    · obtain ⟨s13, r13, hpc13, hm13, hx28_13, hr13⟩ := step_addi_neg_nat_ex (idx := 3869) (off := 3)
        (by decide) hpc12 dec_3869 hx13_12 (by decide) (by decide) (by decide) (by decide) h3 (by omega)
      have hge0 : ¬ BitVec.slt (s13.getReg .x28) (s13.getReg .x0) := by
        rw [hx28_13, getReg_x0, show (0#64) = BitVec.ofNat 64 0 from rfl,
          bv64_slt_of_nat_lt63_sd (by omega) (by decide)]; omega
      obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_bge_ex (idx := 3870) (target := 3872) (by decide) hpc13 dec_3870
        (Or.inl ⟨hge0, pc_branch_fwd (idx := 3870) (off := 8) (target := 3872) (by decide) (by decide)⟩)
      exact ⟨s14, ((GuardedRunsLe.of_exact r13).thenDo (GuardedRunsLe.of_exact r14)).mono (by decide) (by decide),
        hpc14, hm14.trans hm13, (hr14 .x28).trans hx28_13, fun r h28 => (hr14 r).trans (hr13 r h28)⟩
    · have hsh0 : sh_D = 0 := by omega
      obtain ⟨s13, r13, hpc13, hm13, hx28_13, hr13⟩ := step_addi_neg3_lt_ex (regions := regions) (idx := 3869)
        (by decide) (by omega) hpc12 dec_3869 hx13_12 (by decide)
      have hslt0 : BitVec.slt (s13.getReg .x28) (s13.getReg .x0) = true := by
        rw [getReg_x0, BitVec.slt_iff_toInt_lt, BitVec.toInt_zero, hx28_13]; omega
      obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_bge_ex (idx := 3870) (target := 3871) (by decide) hpc13 dec_3870
        (Or.inr ⟨hslt0, rfl⟩)
      obtain ⟨s15, r15, hpc15, hm15, hx28_15, hr15⟩ := step_li_nat_ex (idx := 3871) (rd := .x28) (rd_nat := 0)
        (by decide) hpc14 dec_3871 (by decide) (by decide) (by decide)
      exact ⟨s15,
        (((GuardedRunsLe.of_exact r13).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).mono
          (by decide) (by decide),
        hpc15, hm15.trans (hm14.trans hm13), by rw [hsh0]; exact hx28_15,
        fun r h28 => (hr15 r h28).trans ((hr14 r).trans (hr13 r h28))⟩
  obtain ⟨s15, r15, hpc15, hm15, hx28_15, hr15⟩ := hstep_sh
  have hkeep15 : ∀ r, r ≠ .x6 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x28 → s15.getReg r = s.getReg r :=
    fun r h6 h12 h13 h14 h15 h28 =>
      (hr15 r h28).trans ((hr12 r h13 h14 h15).trans ((hr11 r h13).trans ((hr10 r h12).trans ((hr9 r h12).trans (hkeep8 r h6)))))
  have hx6_15 : s15.getReg .x6 = BitVec.ofNat 64 (b - a) :=
    (hr15 .x6 (by decide)).trans ((hr12 .x6 (by decide) (by decide) (by decide)).trans ((hr11 .x6 (by decide)).trans
      ((hr10 .x6 (by decide)).trans ((hr9 .x6 (by decide)).trans hx6_8))))
  -- 3872..3874: SD x28, 48(x7); ADDI x29, x7, 64; ADDI x13, x0, 0
  obtain ⟨s16, r16, hpc16, hwr16, hfr16, hr16⟩ := step_sd_ex (idx := 3872) (addr := locSave + 48) (by decide) hpc15 dec_3872
    (by rw [(hkeep15 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx7,
      show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) hw6.1 hw6.2.1 hw6.2.2
  obtain ⟨s17, r17, hpc17, hm17, hx29_17, hr17⟩ := step_addi_nat_ex (idx := 3873) (rd := .x29) (off := 64)
    (by decide) hpc16 dec_3873 ((hr16 .x7).trans ((hkeep15 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx7))
    (by decide) (by decide) (by decide)
  obtain ⟨s18, r18, hpc18, hm18, hx13_18, hr18⟩ := step_li_nat_ex (idx := 3874) (rd := .x13) (rd_nat := 0)
    (by decide) hpc17 dec_3874 (by decide) (by decide) (by decide)
  have hm15_8 : s15.mem = s8.mem := hm15.trans (hm12.trans hm11_8)
  have hm18_16 : s18.mem = s16.mem := hm18.trans hm17
  have hmem18 : MemExcept s s18 (fun addr => InRange addr locSave (locSave + 64)) := fun addr ha hnot => by
    unfold InRange at hnot
    rw [rdW_of_mem_eq hm18_16, hfr16 addr ha (by omega), rdW_of_mem_eq hm15_8]
    exact hmem8 addr ha hnot
  -- Prove sh_D bounds on getS s (elay.dAddr a) FP_L_W / 2^(64*sh_D)
  have htop_nz_s : rdW s (elay.dAddr a + 8 * topW) ≠ 0#64 := by
    have heq := rdW_eq_of_getU_eq hdA_mem11 topW (by unfold FP_L_W; omega)
    rwa [heq] at htop_nz
  have htop_hi_s : ∀ t, topW < t → t < FP_L_W → rdW s (elay.dAddr a + 8 * t) = 0#64 := fun t ht1 ht2 => by
    have heq := rdW_eq_of_getU_eq hdA_mem11 t ht2
    rw [← heq]; exact htop_hi t ht1 ht2
  obtain ⟨hdiv_lb, hdiv_ub⟩ := sh_D_div_bounds (show topW < FP_L_W by unfold FP_L_W; omega) htop_nz_s htop_hi_s hU_Da
  have hrun_1_4 : GuardedRunsLe regions s s4 4 4 :=
    (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
      (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)
  have hrun_4_8 : GuardedRunsLe regions s4 s8 4 4 :=
    (((GuardedRunsLe.of_exact r5).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)
  have hrun_8_11 : GuardedRunsLe regions s8 s11 4 4 :=
    (((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo
      (GuardedRunsLe.of_exact r11)).mono (by decide) (by decide)
  have hrun_16_18 : GuardedRunsLe regions s15 s18 3 3 :=
    (((GuardedRunsLe.of_exact r16).thenDo (GuardedRunsLe.of_exact r17)).thenDo
      (GuardedRunsLe.of_exact r18)).mono (by decide) (by decide)
  have hrun_tot : GuardedRunsLe regions s s18 600 600 :=
    (((((hrun_1_4.thenDo hrun_4_8).thenDo hrun_8_11).thenDo r12).thenDo r15).thenDo hrun_16_18).mono
      (by decide) (by decide)
  have hsv_keep : ∀ off < 64, off ≠ 48 → rdW s18 (locSave + off) = rdW s8 (locSave + off) := fun off hoff hne => by
    rw [rdW_of_mem_eq hm18_16, hfr16 (locSave + off) (hlt_sv_off off hoff) (fun heq => hne (Nat.add_left_cancel heq)),
        rdW_of_mem_eq hm15_8]
  refine ⟨s18, sh_D, hrun_tot, hpc18,
    FPRegs.of_sregs (fun r hm => by
      have hne : r ≠ .x6 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x28 ∧ r ≠ .x29 := by
        rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr18 r hne.2.2.1).trans ((hr17 r hne.2.2.2.2.2.2).trans
        ((hr16 r).trans (hkeep15 r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2.1)))) hregs,
    hmem18, hsh_le, hdiv_lb, hdiv_ub,
    (hsv_keep 0 (by decide) (by decide)).trans hsv8_0,
    (hsv_keep 8 (by decide) (by decide)).trans hsv8_8,
    (hsv_keep 16 (by decide) (by decide)).trans hsv8_16,
    (hsv_keep 24 (by decide) (by decide)).trans hsv8_24,
    (hsv_keep 32 (by decide) (by decide)).trans hsv8_32,
    (hsv_keep 40 (by decide) (by decide)).trans hsv8_40,
    by rw [rdW_of_mem_eq hm18_16, hwr16, hx28_15],
    (hsv_keep 56 (by decide) (by decide)).trans hsv8_56,
    (hr18 .x6 (by decide)).trans ((hr17 .x6 (by decide)).trans ((hr16 .x6).trans hx6_15)),
    (hr18 .x7 (by decide)).trans ((hr17 .x7 (by decide)).trans ((hr16 .x7).trans
      ((hkeep15 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx7))),
    (hr18 .x10 (by decide)).trans ((hr17 .x10 (by decide)).trans ((hr16 .x10).trans
      ((hkeep15 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10))),
    hx13_18,
    (hr18 .x28 (by decide)).trans ((hr17 .x28 (by decide)).trans ((hr16 .x28).trans hx28_15)),
    (hr18 .x29 (by decide)).trans hx29_17⟩

/-! ## Section 4: Pack Clamped `D_loc[0..q-1]` (`3875..3919 → 3920`) -/

/-- Check loop (`3882..3889`): scans `src[w..93]` for any nonzero word; jumps to `3899` if found, `3890` if all zero. -/
private theorem run_wrap_loc_pack_d_chk {regions : MemoryRegions} {src : Nat}
    (hsrc : BufOk regions src FP_L_W false) :
    ∀ rem w : Nat, rem = FP_L_W - w → w < 2 ^ 63 → ∀ s : State,
      s.pc = BitVec.ofNat 64 (4096 + 4 * 3882) →
      s.getReg .x14 = BitVec.ofNat 64 src →
      s.getReg .x30 = BitVec.ofNat 64 w →
      ∃ sf : State, GuardedRunsLe regions s sf (8 * rem + 3) (8 * rem + 3) ∧
        sf.mem = s.mem ∧
        ((sf.pc = BitVec.ofNat 64 (4096 + 4 * 3899) ∧ ∃ t, w ≤ t ∧ t < FP_L_W ∧ rdW s (src + 8 * t) ≠ 0#64) ∨
         (sf.pc = BitVec.ofNat 64 (4096 + 4 * 3890) ∧ ∀ t, w ≤ t → t < FP_L_W → rdW s (src + 8 * t) = 0#64)) ∧
        (∀ r, r ≠ .x5 → r ≠ .x30 → r ≠ .x31 → sf.getReg r = s.getReg r) := by
  intro rem
  induction rem with
  | zero =>
    intro w hw hw63 s hpc hx14 hx30
    obtain ⟨s1, r1, hpc1, hm1, hx31_1, hr1⟩ := step_li_nat_ex (regions := regions) (idx := 3882) (rd := .x31) (rd_nat := 94)
      (by decide) hpc dec_3882 (by decide) (by decide) (by decide)
    have hbge : ¬ BitVec.slt (s1.getReg .x30) (s1.getReg .x31) := by
      rw [hr1 .x30 (by decide), hx30, hx31_1, bv64_slt_of_nat_lt63_sd hw63 (by decide)]
      unfold FP_L_W at hw; omega
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (regions := regions) (idx := 3883) (target := 3890)
      (by decide) hpc1 dec_3883 (Or.inl ⟨hbge, pc_branch_fwd (idx := 3883) (off := 28) (target := 3890) (by decide) (by decide)⟩)
    refine ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by decide) (by decide),
      hm2.trans hm1, Or.inr ⟨hpc2, fun t ht1 ht2 => by unfold FP_L_W at hw ht2; omega⟩,
      fun r _ _ h31 => (hr2 r).trans (hr1 r h31)⟩
  | succ m ih =>
    intro w hw hw63 s hpc hx14 hx30
    have hw_lt : w < FP_L_W := by omega
    have hww := hsrc.word hw_lt
    obtain ⟨s1, r1, hpc1, hm1, hx31_1, hr1⟩ := step_li_nat_ex (regions := regions) (idx := 3882) (rd := .x31) (rd_nat := 94)
      (by decide) hpc dec_3882 (by decide) (by decide) (by decide)
    have hslt : BitVec.slt (s1.getReg .x30) (s1.getReg .x31) = true := by
      rw [hr1 .x30 (by decide), hx30, hx31_1, bv64_slt_of_nat_lt63_sd (by unfold FP_L_W at hw_lt; omega) (by decide)]
      unfold FP_L_W at hw_lt; omega
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (regions := regions) (idx := 3883) (target := 3884)
      (by decide) hpc1 dec_3883 (Or.inr ⟨hslt, rfl⟩)
    obtain ⟨s3, r3, hpc3, hm3, hx31_3, hr3⟩ := step_slli3_nat_ex (regions := regions) (idx := 3884)
      (by decide) hpc2 dec_3884 ((hr2 .x30).trans ((hr1 .x30 (by decide)).trans hx30)) (by unfold FP_L_W at hw_lt; omega) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx31_4, hr4⟩ := step_add_nat_ex (regions := regions) (idx := 3885)
      (by decide) hpc3 dec_3885 ((hr3 .x14 (by decide)).trans ((hr2 .x14).trans ((hr1 .x14 (by decide)).trans hx14))) hx31_3 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_ld_ex (regions := regions) (idx := 3886) (addr := src + 8 * w)
      (by decide) hpc4 dec_3886 (by rw [hx31_4, sext12_zero, BitVec.add_zero]) hww.1 hww.2.1 hww.2.2 (by decide)
    have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hrun5 : GuardedRunsLe regions s s5 5 5 :=
      ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)
    by_cases hnz : rdW s (src + 8 * w) ≠ 0#64
    · obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_bne_ex (regions := regions) (idx := 3887) (target := 3899)
        (by decide) hpc5 dec_3887 (Or.inl ⟨by rw [hx5_5, getReg_x0, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1)))]; exact hnz,
          pc_branch_fwd (idx := 3887) (off := 48) (target := 3899) (by decide) (by decide)⟩)
      refine ⟨s6, (hrun5.thenDo (GuardedRunsLe.of_exact r6)).mono (by omega) (by omega),
        hm6.trans hm5_s, Or.inl ⟨hpc6, w, le_rfl, hw_lt, hnz⟩,
        fun r h5 _ h31 => (hr6 r).trans ((hr5 r h5).trans ((hr4 r h31).trans ((hr3 r h31).trans ((hr2 r).trans (hr1 r h31)))))⟩
    · have hz : rdW s (src + 8 * w) = 0#64 := Classical.not_not.mp hnz
      obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_bne_ex (regions := regions) (idx := 3887) (target := 3888)
        (by decide) hpc5 dec_3887 (Or.inr ⟨by rw [hx5_5, getReg_x0, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1)))]; exact hz, rfl⟩)
      obtain ⟨s7, r7, hpc7, hm7, hx30_7, hr7⟩ := step_addi_nat_ex (regions := regions) (idx := 3888) (rd := .x30) (off := 1)
        (by decide) hpc6 dec_3888 ((hr6 .x30).trans ((hr5 .x30 (by decide)).trans ((hr4 .x30 (by decide)).trans
          ((hr3 .x30 (by decide)).trans ((hr2 .x30).trans ((hr1 .x30 (by decide)).trans hx30)))))) (by decide) (by decide) (by decide)
      obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_j_ex (regions := regions) (idx := 3889) (target := 3882)
        (by decide) hpc7 dec_3889 (pc_jal_bwd (idx := 3889) (off := 2097124) (target := 3882) (by decide) (by decide) (by decide) (by decide))
      have hm8_s : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans hm5_s))
      obtain ⟨sf, rf, hmf, hcase, hrf⟩ := ih (w + 1) (by omega) (by unfold FP_L_W at hw_lt; omega) s8 hpc8
        ((hr8 .x14).trans ((hr7 .x14 (by decide)).trans ((hr6 .x14).trans ((hr5 .x14 (by decide)).trans
          ((hr4 .x14 (by decide)).trans ((hr3 .x14 (by decide)).trans ((hr2 .x14).trans ((hr1 .x14 (by decide)).trans hx14))))))))
        ((hr8 .x30).trans hx30_7)
      have hrun_step : GuardedRunsLe regions s s8 8 8 :=
        (((hrun5.thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).mono
          (by decide) (by decide)
      refine ⟨sf, (hrun_step.thenDo rf).mono (by omega) (by omega), hmf.trans hm8_s, ?_,
        fun r h5 h30 h31 => (hrf r h5 h30 h31).trans ((hr8 r).trans ((hr7 r h30).trans ((hr6 r).trans
          ((hr5 r h5).trans ((hr4 r h31).trans ((hr3 r h31).trans ((hr2 r).trans (hr1 r h31))))))))⟩
      rcases hcase with ⟨hpc_c, t, ht1, ht2, htnz⟩ | ⟨hpc_z, hall⟩
      · exact Or.inl ⟨hpc_c, t, by omega, ht2, by rwa [rdW_of_mem_eq hm8_s] at htnz⟩
      · refine Or.inr ⟨hpc_z, fun t ht1 ht2 => ?_⟩
        by_cases heq : t = w
        · subst heq; exact hz
        · have := hall t (by omega) ht2; rwa [rdW_of_mem_eq hm8_s] at this

/-- Check word `sh_D + 5` (`3890..3898`): jumps to `3899` if `sh_D + 5 < 94 ∧ (word[sh_D + 5] >>> 32) ≠ 0`, else `3910`. -/
private theorem run_wrap_loc_pack_d_chk5 {regions : MemoryRegions} {src sh_D : Nat}
    (hsrc : BufOk regions src FP_L_W false) (hsh : sh_D ≤ 89) {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 3890))
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 src)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 sh_D) :
    ∃ sf : State, GuardedRunsLe regions s sf 10 10 ∧
      sf.mem = s.mem ∧
      ((sf.pc = BitVec.ofNat 64 (4096 + 4 * 3899) ∧ sh_D + 5 < FP_L_W ∧ 2 ^ 32 ≤ (rdW s (src + 8 * (sh_D + 5))).toNat) ∨
       (sf.pc = BitVec.ofNat 64 (4096 + 4 * 3910) ∧ (sh_D + 5 < FP_L_W → (rdW s (src + 8 * (sh_D + 5))).toNat < 2 ^ 32))) ∧
      (∀ r, r ≠ .x5 → r ≠ .x30 → r ≠ .x31 → sf.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hpc1, hm1, hx30_1, hr1⟩ := step_addi_nat_ex (regions := regions) (idx := 3890) (rd := .x30) (off := 5)
    (by decide) hpc dec_3890 hx28 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx31_2, hr2⟩ := step_li_nat_ex (regions := regions) (idx := 3891) (rd := .x31) (rd_nat := 94)
    (by decide) hpc1 dec_3891 (by decide) (by decide) (by decide)
  by_cases hlt : sh_D + 5 < FP_L_W
  · have hww := hsrc.word hlt
    have hslt : BitVec.slt (s2.getReg .x30) (s2.getReg .x31) = true := by
      rw [hr2 .x30 (by decide), hx30_1, hx31_2, bv64_slt_of_nat_lt63_sd (by omega) (by decide)]
      unfold FP_L_W at hlt; omega
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bge_ex (regions := regions) (idx := 3892) (target := 3893)
      (by decide) hpc2 dec_3892 (Or.inr ⟨hslt, rfl⟩)
    obtain ⟨s4, r4, hpc4, hm4, hx31_4, hr4⟩ := step_slli3_nat_ex (regions := regions) (idx := 3893)
      (by decide) hpc3 dec_3893 ((hr3 .x30).trans ((hr2 .x30 (by decide)).trans hx30_1)) (by omega) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx31_5, hr5⟩ := step_add_nat_ex (regions := regions) (idx := 3894)
      (by decide) hpc4 dec_3894 ((hr4 .x14 (by decide)).trans ((hr3 .x14).trans ((hr2 .x14 (by decide)).trans ((hr1 .x14 (by decide)).trans hx14))))
      hx31_4 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_ld_ex (regions := regions) (idx := 3895) (addr := src + 8 * (sh_D + 5))
      (by decide) hpc5 dec_3895 (by rw [hx31_5, sext12_zero, BitVec.add_zero]) hww.1 hww.2.1 hww.2.2 (by decide)
    have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    have hval7 : s6.getReg .x5 >>> (32 : BitVec 6).toNat = BitVec.ofNat 64 ((rdW s (src + 8 * (sh_D + 5))).toNat / 2 ^ 32) := by
      apply BitVec.eq_of_toNat_eq
      rw [hx5_6, rdW_of_mem_eq (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))), BitVec.toNat_ushiftRight,
          BitVec.toNat_ofNat, show (32 : BitVec 6).toNat = 32 by decide, Nat.shiftRight_eq_div_pow,
          Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (lt_of_lt_of_le (BitVec.isLt _) (by decide)))]
    obtain ⟨s7, r7, hpc7, hm7, hx5_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 3896) (rd := .x5)
      (val := BitVec.ofNat 64 ((rdW s (src + 8 * (sh_D + 5))).toNat / 2 ^ 32)) (by decide) hpc6 dec_3896 rfl
      (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hval7]) (by decide)
    have r7' : GuardedRuns regions image s6 s7 1 1 := by simpa only [instructionCycles] using r7
    have hrun7 : GuardedRunsLe regions s s7 7 7 :=
      ((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
        (GuardedRunsLe.of_exact r7')
    have hkeep7 : ∀ r, r ≠ .x5 → r ≠ .x30 → r ≠ .x31 → s7.getReg r = s.getReg r := fun r h5 h30 h31 =>
      (hr7 r h5).trans ((hr6 r h5).trans ((hr5 r h31).trans ((hr4 r h31).trans ((hr3 r).trans ((hr2 r h31).trans (hr1 r h30))))))
    by_cases hhi : 2 ^ 32 ≤ (rdW s (src + 8 * (sh_D + 5))).toNat
    · have hne0 : s7.getReg .x5 ≠ s7.getReg .x0 := by
        rw [hx5_7, getReg_x0]; intro heq
        have htn := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (lt_of_lt_of_le (BitVec.isLt _) (by decide)))] at htn
        have : 1 ≤ (rdW s (src + 8 * (sh_D + 5))).toNat / 2 ^ 32 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
        omega
      obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_bne_ex (regions := regions) (idx := 3897) (target := 3899)
        (by decide) hpc7 dec_3897 (Or.inl ⟨hne0, pc_branch_fwd (idx := 3897) (off := 8) (target := 3899) (by decide) (by decide)⟩)
      exact ⟨s8, (hrun7.thenDo (GuardedRunsLe.of_exact r8)).mono (by decide) (by decide),
        hm8.trans (hm7.trans hm6_s), Or.inl ⟨hpc8, hlt, hhi⟩, fun r h5 h30 h31 => (hr8 r).trans (hkeep7 r h5 h30 h31)⟩
    · have hlt32 : (rdW s (src + 8 * (sh_D + 5))).toNat < 2 ^ 32 := Nat.lt_of_not_le hhi
      have heq0 : s7.getReg .x5 = s7.getReg .x0 := by
        rw [hx5_7, getReg_x0, Nat.div_eq_of_lt hlt32]
      obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_bne_ex (regions := regions) (idx := 3897) (target := 3898)
        (by decide) hpc7 dec_3897 (Or.inr ⟨heq0, rfl⟩)
      obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_j_ex (regions := regions) (idx := 3898) (target := 3910)
        (by decide) hpc8 dec_3898 (pc_jal_fwd (idx := 3898) (off := 48) (target := 3910) (by decide) (by decide))
      exact ⟨s9, ((hrun7.thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).mono (by decide) (by decide),
        hm9.trans (hm8.trans (hm7.trans hm6_s)), Or.inr ⟨hpc9, fun _ => hlt32⟩,
        fun r h5 h30 h31 => (hr9 r).trans ((hr8 r).trans (hkeep7 r h5 h30 h31))⟩
  · have hbge : ¬ BitVec.slt (s2.getReg .x30) (s2.getReg .x31) := by
      rw [hr2 .x30 (by decide), hx30_1, hx31_2, bv64_slt_of_nat_lt63_sd (by omega) (by decide)]
      unfold FP_L_W at hlt; omega
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bge_ex (regions := regions) (idx := 3892) (target := 3910)
      (by decide) hpc2 dec_3892 (Or.inl ⟨hbge, pc_branch_fwd (idx := 3892) (off := 72) (target := 3910) (by decide) (by decide)⟩)
    exact ⟨s3, (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono (by decide) (by decide),
      hm3.trans (hm2.trans hm1), Or.inr ⟨hpc3, fun h => (hlt h).elim⟩,
      fun r _ h30 h31 => (hr3 r).trans ((hr2 r h31).trans (hr1 r h30))⟩

/-- Copy loop (`3911..3925 → 3926`): copies `src[sh_D + j]` (0 if `sh_D + j ≥ 94`) to `dst[j]` for `j = 0..5`. -/
private theorem run_wrap_loc_pack_d_j {regions : MemoryRegions} {src dst sh_D : Nat}
    (hsrc : BufOk regions src FP_L_W false) (hdst : BufOk regions dst FP_ENUM_L_W true)
    (hdisj : src + 8 * FP_L_W ≤ dst) (hsh : sh_D ≤ 89) :
    ∀ rem j : Nat, j + rem = 6 → ∀ s : State,
      s.pc = BitVec.ofNat 64 (4096 + 4 * 3911) →
      s.getReg .x14 = BitVec.ofNat 64 src →
      s.getReg .x15 = BitVec.ofNat 64 dst →
      s.getReg .x28 = BitVec.ofNat 64 sh_D →
      s.getReg .x30 = BitVec.ofNat 64 j →
      ∃ sf : State, GuardedRunsLe regions s sf (14 * rem + 3) (14 * rem + 3) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 3926) ∧
        MemExcept s sf (fun addr => InRange addr (dst + 8 * j) (dst + 48)) ∧
        (∀ t, j ≤ t → t < 6 → rdW sf (dst + 8 * t) =
          if sh_D + t < FP_L_W then rdW s (src + 8 * (sh_D + t)) else 0#64) ∧
        (∀ r, r ≠ .x5 → r ≠ .x30 → r ≠ .x31 → sf.getReg r = s.getReg r) := by
  intro rem
  induction rem with
  | zero =>
    intro j hj s hpc hx14 hx15 hx28 hx30
    obtain ⟨s1, r1, hpc1, hm1, hx31_1, hr1⟩ := step_li_nat_ex (regions := regions) (idx := 3911) (rd := .x31) (rd_nat := 6)
      (by decide) hpc dec_3911 (by decide) (by decide) (by decide)
    have hbge : ¬ BitVec.slt (s1.getReg .x30) (s1.getReg .x31) := by
      rw [hr1 .x30 (by decide), hx30, hx31_1, bv64_slt_of_nat_lt63_sd (by omega) (by decide)]; omega
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (regions := regions) (idx := 3912) (target := 3926)
      (by decide) hpc1 dec_3912 (Or.inl ⟨hbge, pc_branch_fwd (idx := 3912) (off := 56) (target := 3926) (by decide) (by decide)⟩)
    refine ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by decide) (by decide),
      hpc2, MemExcept.of_mem_eq (hm2.trans hm1) _, fun t ht1 ht2 => by omega,
      fun r _ _ h31 => (hr2 r).trans (hr1 r h31)⟩
  | succ m ih =>
    intro j hj s hpc hx14 hx15 hx28 hx30
    have hj_lt : j < 6 := by omega
    have hdw := hdst.word (show j < FP_ENUM_L_W by unfold FP_ENUM_L_W; omega)
    have hlt_dst := hdst.lt_pow64
    obtain ⟨s1, r1, hpc1, hm1, hx31_1, hr1⟩ := step_li_nat_ex (regions := regions) (idx := 3911) (rd := .x31) (rd_nat := 6)
      (by decide) hpc dec_3911 (by decide) (by decide) (by decide)
    have hslt : BitVec.slt (s1.getReg .x30) (s1.getReg .x31) = true := by
      rw [hr1 .x30 (by decide), hx30, hx31_1, bv64_slt_of_nat_lt63_sd (by omega) (by decide)]; omega
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (regions := regions) (idx := 3912) (target := 3913)
      (by decide) hpc1 dec_3912 (Or.inr ⟨hslt, rfl⟩)
    obtain ⟨s3, r3, hpc3, hm3, hx31_3, hr3⟩ := step_add_nat_ex (regions := regions) (idx := 3913)
      (by decide) hpc2 dec_3913 ((hr2 .x28).trans ((hr1 .x28 (by decide)).trans hx28))
      ((hr2 .x30).trans ((hr1 .x30 (by decide)).trans hx30)) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_li_nat_ex (regions := regions) (idx := 3914) (rd := .x5) (rd_nat := 94)
      (by decide) hpc3 dec_3914 (by decide) (by decide) (by decide)
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hrun4 : GuardedRunsLe regions s s4 4 4 :=
      (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)
    have hkeep4 : ∀ r, r ≠ .x5 → r ≠ .x31 → s4.getReg r = s.getReg r := fun r h5 h31 =>
      (hr4 r h5).trans ((hr3 r h31).trans ((hr2 r).trans (hr1 r h31)))
    have hval_step : ∃ s9 : State, GuardedRunsLe regions s4 s9 5 5 ∧
        s9.pc = BitVec.ofNat 64 (4096 + 4 * 3921) ∧ s9.mem = s4.mem ∧
        s9.getReg .x5 = (if sh_D + j < FP_L_W then rdW s (src + 8 * (sh_D + j)) else 0#64) ∧
        (∀ r, r ≠ .x5 → r ≠ .x31 → s9.getReg r = s4.getReg r) := by
      by_cases hlt94 : sh_D + j < FP_L_W
      · have hsw := hsrc.word hlt94
        have hslt94 : BitVec.slt (s4.getReg .x31) (s4.getReg .x5) = true := by
          rw [hr4 .x31 (by decide), hx31_3, hx5_4, bv64_slt_of_nat_lt63_sd (by omega) (by decide)]
          unfold FP_L_W at hlt94; omega
        obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_bge_ex (regions := regions) (idx := 3915) (target := 3916)
          (by decide) hpc4 dec_3915 (Or.inr ⟨hslt94, rfl⟩)
        obtain ⟨s6, r6, hpc6, hm6, hx31_6, hr6⟩ := step_slli3_nat_ex (regions := regions) (idx := 3916)
          (by decide) hpc5 dec_3916 ((hr5 .x31).trans ((hr4 .x31 (by decide)).trans hx31_3)) (by omega) (by decide)
        obtain ⟨s7, r7, hpc7, hm7, hx31_7, hr7⟩ := step_add_nat_ex (regions := regions) (idx := 3917)
          (by decide) hpc6 dec_3917 ((hr6 .x14 (by decide)).trans ((hr5 .x14).trans ((hkeep4 .x14 (by decide) (by decide)).trans hx14))) hx31_6 (by decide)
        obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ := step_ld_ex (regions := regions) (idx := 3918) (addr := src + 8 * (sh_D + j))
          (by decide) hpc7 dec_3918 (by rw [hx31_7, sext12_zero, BitVec.add_zero]) hsw.1 hsw.2.1 hsw.2.2 (by decide)
        obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_j_ex (regions := regions) (idx := 3919) (target := 3921)
          (by decide) hpc8 dec_3919 (pc_jal_fwd (idx := 3919) (off := 8) (target := 3921) (by decide) (by decide))
        have hrun5 : GuardedRunsLe regions s4 s9 5 5 :=
          ((((GuardedRunsLe.of_exact r5).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
            (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)
        refine ⟨s9, hrun5, hpc9, hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5))), ?_,
          fun r h5 h31 => (hr9 r).trans ((hr8 r h5).trans ((hr7 r h31).trans ((hr6 r h31).trans (hr5 r))))⟩
        rw [hr9 .x5, hx5_8, rdW_of_mem_eq (hm7.trans (hm6.trans hm5)), rdW_of_mem_eq hm4_s, ite_eq_left hlt94]
      · have hbge94 : ¬ BitVec.slt (s4.getReg .x31) (s4.getReg .x5) := by
          rw [hr4 .x31 (by decide), hx31_3, hx5_4, bv64_slt_of_nat_lt63_sd (by omega) (by decide)]
          unfold FP_L_W at hlt94; omega
        obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_bge_ex (regions := regions) (idx := 3915) (target := 3920)
          (by decide) hpc4 dec_3915 (Or.inl ⟨hbge94, pc_branch_fwd (idx := 3915) (off := 20) (target := 3920) (by decide) (by decide)⟩)
        obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_li_nat_ex (regions := regions) (idx := 3920) (rd := .x5) (rd_nat := 0)
          (by decide) hpc5 dec_3920 (by decide) (by decide) (by decide)
        refine ⟨s6, ((GuardedRunsLe.of_exact r5).thenDo (GuardedRunsLe.of_exact r6)).mono (by decide) (by decide),
          hpc6, hm6.trans hm5, by rw [hx5_6, ite_eq_right hlt94],
          fun r h5 _ => (hr6 r h5).trans (hr5 r)⟩
    obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ := hval_step
    have hkeep9 : ∀ r, r ≠ .x5 → r ≠ .x31 → s9.getReg r = s.getReg r := fun r h5 h31 =>
      (hr9 r h5 h31).trans (hkeep4 r h5 h31)
    -- 3911..3915: store dst + 8 * j, j := j + 1, loop to 3901
    obtain ⟨s10, r10, hpc10, hm10, hx31_10, hr10⟩ := step_slli3_nat_ex (regions := regions) (idx := 3921)
      (by decide) hpc9 dec_3921 ((hkeep9 .x30 (by decide) (by decide)).trans hx30) (by omega) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx31_11, hr11⟩ := step_add_nat_ex (regions := regions) (idx := 3922)
      (by decide) hpc10 dec_3922 ((hr10 .x15 (by decide)).trans ((hkeep9 .x15 (by decide) (by decide)).trans hx15)) hx31_10 (by decide)
    obtain ⟨s12, r12, hpc12, hwr12, hfr12, hr12⟩ := step_sd_ex (regions := regions) (idx := 3923) (addr := dst + 8 * j)
      (by decide) hpc11 dec_3923 (by rw [hx31_11, sext12_zero, BitVec.add_zero]) hdw.1 hdw.2.1 hdw.2.2
    obtain ⟨s13, r13, hpc13, hm13, hx30_13, hr13⟩ := step_addi_nat_ex (regions := regions) (idx := 3924) (rd := .x30) (off := 1)
      (by decide) hpc12 dec_3924 ((hr12 .x30).trans ((hr11 .x30 (by decide)).trans ((hr10 .x30 (by decide)).trans
        ((hkeep9 .x30 (by decide) (by decide)).trans hx30)))) (by decide) (by decide) (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_j_ex (regions := regions) (idx := 3925) (target := 3911)
      (by decide) hpc13 dec_3925 (pc_jal_bwd (idx := 3925) (off := 2097096) (target := 3911) (by decide) (by decide) (by decide) (by decide))
    have hkeep14 : ∀ r, r ≠ .x5 → r ≠ .x30 → r ≠ .x31 → s14.getReg r = s.getReg r := fun r h5 h30 h31 =>
      (hr14 r).trans ((hr13 r h30).trans ((hr12 r).trans ((hr11 r h31).trans ((hr10 r h31).trans (hkeep9 r h5 h31)))))
    have hm11_s : s11.mem = s.mem := hm11.trans (hm10.trans (hm9.trans hm4_s))
    have hmem14_s : MemExcept s s14 (fun addr => addr = dst + 8 * j) := fun addr ha hne => by
      rw [rdW_of_mem_eq (hm14.trans hm13), hfr12 addr ha hne, rdW_of_mem_eq hm11_s]
    have hwr14 : rdW s14 (dst + 8 * j) = (if sh_D + j < FP_L_W then rdW s (src + 8 * (sh_D + j)) else 0#64) := by
      rw [rdW_of_mem_eq (hm14.trans hm13), hwr12, hr11 .x5 (by decide), hr10 .x5 (by decide), hx5_9]
    obtain ⟨sf, rf, hpcf, hmemf, hcp, hrf⟩ := ih (j + 1) (by omega) s14 hpc14
      ((hkeep14 .x14 (by decide) (by decide) (by decide)).trans hx14)
      ((hkeep14 .x15 (by decide) (by decide) (by decide)).trans hx15)
      ((hkeep14 .x28 (by decide) (by decide) (by decide)).trans hx28)
      ((hr14 .x30).trans hx30_13)
    have hrun_tail : GuardedRunsLe regions s9 s14 5 5 :=
      ((((GuardedRunsLe.of_exact r10).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo
        (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)
    refine ⟨sf, (((hrun4.thenDo r9).thenDo hrun_tail).thenDo rf).mono (by omega) (by omega),
      hpcf, (hmem14_s.mono fun addr h => by subst h; unfold InRange; omega).trans
        (hmemf.mono fun addr h => by unfold InRange at h ⊢; omega), ?_,
      fun r h5 h30 h31 => (hrf r h5 h30 h31).trans (hkeep14 r h5 h30 h31)⟩
    intro t ht1 ht2
    by_cases heq : t = j
    · subst heq
      rw [hmemf (dst + 8 * t) (by unfold FP_ENUM_L_W at hlt_dst; omega) (fun h => by unfold InRange at h; omega), hwr14]
    · rw [hcp t (by omega) ht2]
      split_ifs with hlt94
      · exact hmem14_s _ (by have := hsrc.lt_pow64; omega) (by omega)
      · rfl

/-- Outer `pack_d` loop (`3875..3919 → 3920`): packs `D_loc[r] = dLocClamp sh_D D a r` for all `r < q`. -/
private theorem run_wrap_loc_pack_d {regions : MemoryRegions} {k inL outL a b sh_D : Nat}
    (elay : EnumLayout regions k inL outL) (locSave : Nat) (D : Nat → Int)
    (hbk : b ≤ k) (hqN : b - a ≤ FP_MAX_Q) (hsh : sh_D ≤ 89)
    (hloc_ok : BufOk regions locSave fpEnumLocExtraWords true)
    (hloc_disj_d : elay.dBase + k * (8 * FP_L_W) ≤ locSave)
    (hD_nn : ∀ r < b - a, 0 ≤ D (a + r)) :
    ∀ rem r : Nat, r + rem = b - a → ∀ s : State,
      s.pc = BitVec.ofNat 64 (4096 + 4 * 3875) →
      FPRegs elay.toFPLayout s →
      s.getReg .x6 = BitVec.ofNat 64 (b - a) →
      s.getReg .x10 = BitVec.ofNat 64 a →
      s.getReg .x13 = BitVec.ofNat 64 r →
      s.getReg .x28 = BitVec.ofNat 64 sh_D →
      s.getReg .x29 = BitVec.ofNat 64 (locSave + 64) →
      (∀ t < b - a, getS s (elay.dAddr (a + t)) FP_L_W = D (a + t)) →
      ∃ sf : State, GuardedRunsLe regions s sf (900 * rem + 2) (900 * rem + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 3930) ∧
        FPRegs elay.toFPLayout sf ∧
        MemExcept s sf (fun addr => InRange addr (locSave + 64 + 64 * r) (locSave + 64 + 64 * (b - a))) ∧
        (∀ t, r ≤ t → t < b - a → getS sf (locSave + 64 + 64 * t) FP_ENUM_L_W = dLocClamp sh_D D a t) ∧
        sf.getReg .x6 = BitVec.ofNat 64 (b - a) ∧
        sf.getReg .x10 = BitVec.ofNat 64 a ∧
        sf.getReg .x29 = BitVec.ofNat 64 (locSave + 64) := by
  intro rem
  induction rem with
  | zero =>
    intro r hr s hpc hregs hx6 hx10 hx13 hx28 hx29 _
    have hbge : ¬ BitVec.slt (s.getReg .x13) (s.getReg .x6) := by
      rw [hx13, hx6, bv64_slt_of_nat_lt63_sd (by unfold FP_MAX_Q at hqN; omega) (by unfold FP_MAX_Q at hqN; omega)]; omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_bge_ex (regions := regions) (idx := 3875) (target := 3930)
      (by decide) hpc dec_3875 (Or.inl ⟨hbge, pc_branch_fwd (idx := 3875) (off := 220) (target := 3930) (by decide) (by decide)⟩)
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by decide) (by decide), hpc1,
      FPRegs.of_sregs (fun reg _ => hr1 reg) hregs, MemExcept.of_mem_eq hm1 _,
      fun t ht1 ht2 => by omega, (hr1 .x6).trans hx6, (hr1 .x10).trans hx10, (hr1 .x29).trans hx29⟩
  | succ m ih =>
    intro r hr s hpc hregs hx6 hx10 hx13 hx28 hx29 hD_mem
    have hr_lt : r < b - a := by omega
    have hrM : r < FP_MAX_Q := by omega
    have hd_src := elay.dAddr_ok (j := a + r) (by omega)
    have hd_dst : BufOk regions (locSave + 64 + 64 * r) FP_ENUM_L_W true := by
      have h := hloc_ok.sub (off := 8 + r * FP_ENUM_L_W) (n := FP_ENUM_L_W) (by
        unfold fpEnumLocExtraWords
        have : r * FP_ENUM_L_W + FP_ENUM_L_W ≤ FP_MAX_Q * FP_ENUM_L_W := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hrM
        omega)
      rwa [show locSave + 8 * (8 + r * FP_ENUM_L_W) = locSave + 64 + 64 * r by unfold FP_ENUM_L_W; ring] at h
    have hdisj_sd : elay.dAddr (a + r) + 8 * FP_L_W ≤ locSave + 64 + 64 * r := by
      simp only [FPLayout.dAddr]
      have h1 : (a + r + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hslt : BitVec.slt (s.getReg .x13) (s.getReg .x6) = true := by
      rw [hx13, hx6, bv64_slt_of_nat_lt63_sd (by unfold FP_MAX_Q at hqN; omega)
        (by unfold FP_MAX_Q at hqN; omega)]; omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_bge_ex (regions := regions) (idx := 3875) (target := 3876)
      (by decide) hpc dec_3875 (Or.inr ⟨hslt, rfl⟩)
    obtain ⟨s2, r2, hpc2, hm2, hx14_2, hr2⟩ := step_add_nat_ex (regions := regions) (idx := 3876)
      (by decide) hpc1 dec_3876 ((hr1 .x10).trans hx10) ((hr1 .x13).trans hx13) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx14_3, hr3⟩ := step_mul_nat_ex (regions := regions) (idx := 3877)
      (by decide) hpc2 dec_3877 hx14_2 ((hr2 .x18 (by decide)).trans ((hr1 .x18).trans hregs.hx18)) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx14_4, hr4⟩ := step_add_nat_ex (regions := regions) (idx := 3878)
      (by decide) hpc3 dec_3878 ((hr3 .x23 (by decide)).trans ((hr2 .x23 (by decide)).trans ((hr1 .x23).trans hregs.hx23))) hx14_3 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx15_5, hr5⟩ := step_slli_nat_ex (regions := regions) (idx := 3879) (sh := 6)
      (by decide) hpc4 dec_3879 ((hr4 .x13 (by decide)).trans ((hr3 .x13 (by decide)).trans ((hr2 .x13 (by decide)).trans ((hr1 .x13).trans hx13))))
      rfl (by decide) (by unfold FP_MAX_Q at hqN; omega) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx15_6, hr6⟩ := step_add_nat_ex (regions := regions) (idx := 3880)
      (by decide) hpc5 dec_3880 ((hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans ((hr3 .x29 (by decide)).trans
        ((hr2 .x29 (by decide)).trans ((hr1 .x29).trans hx29))))) hx15_5 (by decide)
    have hx15_6v : s6.getReg .x15 = BitVec.ofNat 64 (locSave + 64 + 64 * r) := by
      rw [hx15_6, show r * 2 ^ 6 = 64 * r by ring]
    obtain ⟨s7, r7, hpc7, hm7, hx30_7, hr7⟩ := step_addi_nat_ex (regions := regions) (idx := 3881) (rd := .x30) (off := 6)
      (by decide) hpc6 dec_3881 ((hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans
        ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28)))))) (by decide) (by decide) (by decide)
    have hm7_s : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
    have hkeep7 : ∀ reg, reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x30 → s7.getReg reg = s.getReg reg := fun reg h14 h15 h30 =>
      (hr7 reg h30).trans ((hr6 reg h15).trans ((hr5 reg h15).trans ((hr4 reg h14).trans ((hr3 reg h14).trans ((hr2 reg h14).trans (hr1 reg))))))
    have hx14_7 : s7.getReg .x14 = BitVec.ofNat 64 (elay.dAddr (a + r)) :=
      (hr7 .x14 (by decide)).trans ((hr6 .x14 (by decide)).trans ((hr5 .x14 (by decide)).trans hx14_4))
    have hx15_7 : s7.getReg .x15 = BitVec.ofNat 64 (locSave + 64 + 64 * r) := (hr7 .x15 (by decide)).trans hx15_6v
    -- 3882..3889: check if any word >= sh_D + 6 is nonzero
    obtain ⟨s8, r8, hm8, hchk8, hr8⟩ := run_wrap_loc_pack_d_chk hd_src.toRead (FP_L_W - (sh_D + 6)) (sh_D + 6)
      rfl (by omega) s7 hpc7 hx14_7 hx30_7
    have hm8_s : s8.mem = s.mem := hm8.trans hm7_s
    have hkeep8 : ∀ reg, reg ≠ .x5 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x30 → reg ≠ .x31 → s8.getReg reg = s.getReg reg :=
      fun reg h5 h14 h15 h30 h31 => (hr8 reg h5 h30 h31).trans (hkeep7 reg h14 h15 h30)
    have hdst_body : ∃ s9 : State, GuardedRunsLe regions s8 s9 120 120 ∧
        s9.pc = BitVec.ofNat 64 (4096 + 4 * 3928) ∧
        MemExcept s8 s9 (fun addr => InRange addr (locSave + 64 + 64 * r) (locSave + 64 + 64 * r + 64)) ∧
        getS s9 (locSave + 64 + 64 * r) FP_ENUM_L_W = dLocClamp sh_D D a r ∧
        (∀ reg, reg ≠ .x5 → reg ≠ .x30 → reg ≠ .x31 → s9.getReg reg = s8.getReg reg) := by
      have hw0 := hd_dst.word (show 0 < FP_ENUM_L_W by decide)
      have hw1 := hd_dst.word (show 1 < FP_ENUM_L_W by decide)
      have hw2 := hd_dst.word (show 2 < FP_ENUM_L_W by decide)
      have hw3 := hd_dst.word (show 3 < FP_ENUM_L_W by decide)
      have hw4 := hd_dst.word (show 4 < FP_ENUM_L_W by decide)
      have hw5 := hd_dst.word (show 5 < FP_ENUM_L_W by decide)
      have hw6 := hd_dst.word (show 6 < FP_ENUM_L_W by decide)
      have hw7 := hd_dst.word (show 7 < FP_ENUM_L_W by decide)
      have hlt_d := hd_dst.lt_pow64
      have hx14_8 : s8.getReg .x14 = BitVec.ofNat 64 (elay.dAddr (a + r)) := (hr8 .x14 (by decide) (by decide) (by decide)).trans hx14_7
      have hx15_8 : s8.getReg .x15 = BitVec.ofNat 64 (locSave + 64 + 64 * r) := (hr8 .x15 (by decide) (by decide) (by decide)).trans hx15_7
      have hx28_8 : s8.getReg .x28 = BitVec.ofNat 64 sh_D := (hkeep8 .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx28
      -- Combine chk + chk5 into a single clamped-vs-unclamped dispatch
      have hdispatch : ∃ s8' : State, GuardedRunsLe regions s8 s8' 10 10 ∧ s8'.mem = s8.mem ∧
          (∀ reg, reg ≠ .x5 → reg ≠ .x30 → reg ≠ .x31 → s8'.getReg reg = s8.getReg reg) ∧
          ((s8'.pc = BitVec.ofNat 64 (4096 + 4 * 3899) ∧ (2 : Int) ^ 352 ≤ dLoc sh_D D a r) ∨
           (s8'.pc = BitVec.ofNat 64 (4096 + 4 * 3910) ∧
             (∀ t, sh_D + 6 ≤ t → t < FP_L_W → rdW s (elay.dAddr (a + r) + 8 * t) = 0#64) ∧
             (sh_D + 5 < FP_L_W → (rdW s (elay.dAddr (a + r) + 8 * (sh_D + 5))).toNat < 2 ^ 32))) := by
        rcases hchk8 with ⟨hpc_c, t, ht1, ht2, htnz⟩ | ⟨hpc_5, hall⟩
        · have hge384 : (2 : Int) ^ 384 ≤ dLoc sh_D D a r := by
            have h1 := dLoc_ge_pow384_of_hi_nz (s := s) (src := elay.dAddr (a + r)) (sh := sh_D) (w := t)
              (by rw [hD_mem r hr_lt]; exact hD_nn r hr_lt) ht1 ht2 (by rwa [rdW_of_mem_eq hm7_s] at htnz)
            rwa [hD_mem r hr_lt] at h1
          exact ⟨s8, ⟨0, 0, Nat.zero_le _, Nat.zero_le _, GuardedRuns.zero regions image s8⟩, rfl, fun _ _ _ _ => rfl,
            Or.inl ⟨hpc_c, le_trans (pow_le_pow_right₀ (by decide) (by decide)) hge384⟩⟩
        · obtain ⟨s8', r8', hm8', hcase5, hr8'⟩ := run_wrap_loc_pack_d_chk5 hd_src.toRead hsh hpc_5 hx14_8 hx28_8
          refine ⟨s8', r8', hm8', hr8', ?_⟩
          rcases hcase5 with ⟨hpc_c, h5lt, h5hi⟩ | ⟨hpc_u, h5lo⟩
          · have hge352 : (2 : Int) ^ 352 ≤ dLoc sh_D D a r := by
              have h1 := dLoc_ge_pow352_of_w5_hi (s := s) (src := elay.dAddr (a + r)) (sh := sh_D)
                (by rw [hD_mem r hr_lt]; exact hD_nn r hr_lt) h5lt (by rwa [rdW_of_mem_eq hm8_s] at h5hi)
              rwa [hD_mem r hr_lt] at h1
            exact Or.inl ⟨hpc_c, hge352⟩
          · exact Or.inr ⟨hpc_u, fun t ht1 ht2 => by have := hall t ht1 ht2; rwa [rdW_of_mem_eq hm7_s] at this,
              fun h5 => by have := h5lo h5; rwa [rdW_of_mem_eq hm8_s] at this⟩
      obtain ⟨s8', r8', hm8', hr8', hdisp⟩ := hdispatch
      have hx15_8' : s8'.getReg .x15 = BitVec.ofNat 64 (locSave + 64 + 64 * r) := (hr8' .x15 (by decide) (by decide) (by decide)).trans hx15_8
      rcases hdisp with ⟨hpc_c, hge352⟩ | ⟨hpc_z, hhi_s, h5_lo⟩
      · -- Clamped path (3899..3909 -> 3928): write 2^352 (words 0..4 = 0, word 5 = 2^32, words 6..7 = 0)
        set dst := locSave + 64 + 64 * r
        obtain ⟨c1, rc1, hc1, hwc1, hfc1, hrc1⟩ := step_sd_ex (regions := regions) (idx := 3899) (addr := dst + 0)
          (by decide) hpc_c dec_3899 (by rw [hx15_8', sext12_zero, BitVec.add_zero]; rfl) hw0.1 hw0.2.1 hw0.2.2
        obtain ⟨c2, rc2, hc2, hwc2, hfc2, hrc2⟩ := step_sd_ex (regions := regions) (idx := 3900) (addr := dst + 8)
          (by decide) hc1 dec_3900 (by rw [(hrc1 .x15).trans hx15_8', show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hw1.1 hw1.2.1 hw1.2.2
        obtain ⟨c3, rc3, hc3, hwc3, hfc3, hrc3⟩ := step_sd_ex (regions := regions) (idx := 3901) (addr := dst + 16)
          (by decide) hc2 dec_3901 (by rw [(hrc2 .x15).trans ((hrc1 .x15).trans hx15_8'), show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hw2.1 hw2.2.1 hw2.2.2
        obtain ⟨c4, rc4, hc4, hwc4, hfc4, hrc4⟩ := step_sd_ex (regions := regions) (idx := 3902) (addr := dst + 24)
          (by decide) hc3 dec_3902 (by rw [(hrc3 .x15).trans ((hrc2 .x15).trans ((hrc1 .x15).trans hx15_8')), show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hw3.1 hw3.2.1 hw3.2.2
        obtain ⟨c5, rc5, hc5, hwc5, hfc5, hrc5⟩ := step_sd_ex (regions := regions) (idx := 3903) (addr := dst + 32)
          (by decide) hc4 dec_3903 (by rw [(hrc4 .x15).trans ((hrc3 .x15).trans ((hrc2 .x15).trans ((hrc1 .x15).trans hx15_8'))), show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hw4.1 hw4.2.1 hw4.2.2
        obtain ⟨c6, rc6, hc6, hmc6, hx5_c6, hrc6⟩ := step_li_nat_ex (regions := regions) (idx := 3904) (rd := .x5) (rd_nat := 1)
          (by decide) hc5 dec_3904 (by decide) (by decide) (by decide)
        obtain ⟨c7, rc7, hc7, hmc7, hx5_c7, hrc7⟩ := step_slli_nat_ex (regions := regions) (idx := 3905) (sh := 32)
          (by decide) hc6 dec_3905 hx5_c6 rfl (by decide) (by decide) (by decide)
        obtain ⟨c8, rc8, hc8, hwc8, hfc8, hrc8⟩ := step_sd_ex (regions := regions) (idx := 3906) (addr := dst + 40)
          (by decide) hc7 dec_3906 (by rw [(hrc7 .x15 (by decide)).trans ((hrc6 .x15 (by decide)).trans ((hrc5 .x15).trans ((hrc4 .x15).trans ((hrc3 .x15).trans ((hrc2 .x15).trans ((hrc1 .x15).trans hx15_8')))))), show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hw5.1 hw5.2.1 hw5.2.2
        obtain ⟨c9, rc9, hc9, hwc9, hfc9, hrc9⟩ := step_sd_ex (regions := regions) (idx := 3907) (addr := dst + 48)
          (by decide) hc8 dec_3907 (by rw [(hrc8 .x15).trans ((hrc7 .x15 (by decide)).trans ((hrc6 .x15 (by decide)).trans ((hrc5 .x15).trans ((hrc4 .x15).trans ((hrc3 .x15).trans ((hrc2 .x15).trans ((hrc1 .x15).trans hx15_8'))))))), show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) hw6.1 hw6.2.1 hw6.2.2
        obtain ⟨c10, rc10, hc10, hwc10, hfc10, hrc10⟩ := step_sd_ex (regions := regions) (idx := 3908) (addr := dst + 56)
          (by decide) hc9 dec_3908 (by rw [(hrc9 .x15).trans ((hrc8 .x15).trans ((hrc7 .x15 (by decide)).trans ((hrc6 .x15 (by decide)).trans ((hrc5 .x15).trans ((hrc4 .x15).trans ((hrc3 .x15).trans ((hrc2 .x15).trans ((hrc1 .x15).trans hx15_8')))))))), show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hw7.1 hw7.2.1 hw7.2.2
        obtain ⟨c11, rc11, hc11, hmc11, hrc11⟩ := step_j_ex (regions := regions) (idx := 3909) (target := 3928)
          (by decide) hc10 dec_3909 (pc_jal_fwd (idx := 3909) (off := 76) (target := 3928) (by decide) (by decide))
        have hlt_off : ∀ off < 64, dst + off < 2 ^ 64 := fun off hoff => by unfold FP_ENUM_L_W at hlt_d; omega
        have hmem_c : MemExcept s8 c11 (fun addr => InRange addr dst (dst + 64)) := fun addr ha hnot => by
          unfold InRange at hnot
          rw [rdW_of_mem_eq hmc11, hfc10 addr ha (by omega), hfc9 addr ha (by omega), hfc8 addr ha (by omega),
              rdW_of_mem_eq (hmc7.trans hmc6), hfc5 addr ha (by omega), hfc4 addr ha (by omega),
              hfc3 addr ha (by omega), hfc2 addr ha (by omega), hfc1 addr ha (by omega), rdW_of_mem_eq hm8']
        have hU_c : getU c11 dst FP_ENUM_L_W = 2 ^ 352 := by
          unfold getU FP_ENUM_L_W
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
          have h0 : rdW c11 (dst + 8 * 0) = 0#64 := by
            rw [rdW_of_mem_eq hmc11, hfc10 _ (hlt_off 0 (by decide)) (by omega), hfc9 _ (hlt_off 0 (by decide)) (by omega),
                hfc8 _ (hlt_off 0 (by decide)) (by omega), rdW_of_mem_eq (hmc7.trans hmc6),
                hfc5 _ (hlt_off 0 (by decide)) (by omega), hfc4 _ (hlt_off 0 (by decide)) (by omega),
                hfc3 _ (hlt_off 0 (by decide)) (by omega), hfc2 _ (hlt_off 0 (by decide)) (by omega),
                show dst + 8 * 0 = dst + 0 by omega, hwc1, getReg_x0]
          have h1 : rdW c11 (dst + 8 * 1) = 0#64 := by
            rw [rdW_of_mem_eq hmc11, hfc10 _ (hlt_off 8 (by decide)) (by omega), hfc9 _ (hlt_off 8 (by decide)) (by omega),
                hfc8 _ (hlt_off 8 (by decide)) (by omega), rdW_of_mem_eq (hmc7.trans hmc6),
                hfc5 _ (hlt_off 8 (by decide)) (by omega), hfc4 _ (hlt_off 8 (by decide)) (by omega),
                hfc3 _ (hlt_off 8 (by decide)) (by omega), hwc2, getReg_x0]
          have h2 : rdW c11 (dst + 8 * 2) = 0#64 := by
            rw [rdW_of_mem_eq hmc11, hfc10 _ (hlt_off 16 (by decide)) (by omega), hfc9 _ (hlt_off 16 (by decide)) (by omega),
                hfc8 _ (hlt_off 16 (by decide)) (by omega), rdW_of_mem_eq (hmc7.trans hmc6),
                hfc5 _ (hlt_off 16 (by decide)) (by omega), hfc4 _ (hlt_off 16 (by decide)) (by omega), hwc3, getReg_x0]
          have h3 : rdW c11 (dst + 8 * 3) = 0#64 := by
            rw [rdW_of_mem_eq hmc11, hfc10 _ (hlt_off 24 (by decide)) (by omega), hfc9 _ (hlt_off 24 (by decide)) (by omega),
                hfc8 _ (hlt_off 24 (by decide)) (by omega), rdW_of_mem_eq (hmc7.trans hmc6),
                hfc5 _ (hlt_off 24 (by decide)) (by omega), hwc4, getReg_x0]
          have h4 : rdW c11 (dst + 8 * 4) = 0#64 := by
            rw [rdW_of_mem_eq hmc11, hfc10 _ (hlt_off 32 (by decide)) (by omega), hfc9 _ (hlt_off 32 (by decide)) (by omega),
                hfc8 _ (hlt_off 32 (by decide)) (by omega), rdW_of_mem_eq (hmc7.trans hmc6), hwc5, getReg_x0]
          have h5 : rdW c11 (dst + 8 * 5) = BitVec.ofNat 64 (1 * 2 ^ 32) := by
            rw [rdW_of_mem_eq hmc11, hfc10 _ (hlt_off 40 (by decide)) (by omega), hfc9 _ (hlt_off 40 (by decide)) (by omega), hwc8, hx5_c7]
          have h6 : rdW c11 (dst + 8 * 6) = 0#64 := by
            rw [rdW_of_mem_eq hmc11, hfc10 _ (hlt_off 48 (by decide)) (by omega), hwc9, getReg_x0]
          have h7 : rdW c11 (dst + 8 * 7) = 0#64 := by
            rw [rdW_of_mem_eq hmc11, hwc10, getReg_x0]
          rw [h0, h1, h2, h3, h4, h5, h6, h7]; simp [BitVec.toNat_ofNat]
          rw [show (4294967296 : Nat) = 2 ^ 32 by decide, ← Nat.pow_add]
        have hS_c : getS c11 dst FP_ENUM_L_W = (2 : Int) ^ 352 := by
          rw [getS_eq_getU_of_lt (by rw [hU_c]; exact Nat.pow_lt_pow_right (by decide) (by decide)), hU_c]; push_cast; rfl
        have hrc_1_6 : GuardedRunsLe regions s8' c6 6 6 :=
          (((((GuardedRunsLe.of_exact rc1).thenDo (GuardedRunsLe.of_exact rc2)).thenDo (GuardedRunsLe.of_exact rc3)).thenDo
            (GuardedRunsLe.of_exact rc4)).thenDo (GuardedRunsLe.of_exact rc5)).thenDo (GuardedRunsLe.of_exact rc6)
        have hrc_6_11 : GuardedRunsLe regions c6 c11 5 5 :=
          ((((GuardedRunsLe.of_exact rc7).thenDo (GuardedRunsLe.of_exact rc8)).thenDo (GuardedRunsLe.of_exact rc9)).thenDo
            (GuardedRunsLe.of_exact rc10)).thenDo (GuardedRunsLe.of_exact rc11)
        refine ⟨c11, (r8'.thenDo (hrc_1_6.thenDo hrc_6_11)).mono (by decide) (by decide), hc11, hmem_c,
          by rw [hS_c]; exact (min_eq_right hge352).symm,
          fun reg h5 h30 h31 => (hrc11 reg).trans ((hrc10 reg).trans ((hrc9 reg).trans ((hrc8 reg).trans
            ((hrc7 reg h5).trans ((hrc6 reg h5).trans ((hrc5 reg).trans ((hrc4 reg).trans
              ((hrc3 reg).trans ((hrc2 reg).trans ((hrc1 reg).trans (hr8' reg h5 h30 h31)))))))))))⟩
      · -- Unclamped exact path (3910..3927 -> 3928)
        set dst := locSave + 64 + 64 * r
        obtain ⟨e1, re1, he1, hme1, hx30_e1, hre1⟩ := step_li_nat_ex (regions := regions) (idx := 3910) (rd := .x30) (rd_nat := 0)
          (by decide) hpc_z dec_3910 (by decide) (by decide) (by decide)
        obtain ⟨e2, re2, he2, hmem_e2, hcp_e2, hre2⟩ := run_wrap_loc_pack_d_j hd_src.toRead hd_dst hdisj_sd hsh
          6 0 rfl e1 he1
          ((hre1 .x14 (by decide)).trans ((hr8' .x14 (by decide) (by decide) (by decide)).trans hx14_8))
          ((hre1 .x15 (by decide)).trans hx15_8')
          ((hre1 .x28 (by decide)).trans ((hr8' .x28 (by decide) (by decide) (by decide)).trans hx28_8))
          hx30_e1
        have hx15_e2 : e2.getReg .x15 = BitVec.ofNat 64 dst :=
          (hre2 .x15 (by decide) (by decide) (by decide)).trans ((hre1 .x15 (by decide)).trans hx15_8')
        obtain ⟨e3, re3, he3, hwe3, hfe3, hre3⟩ := step_sd_ex (regions := regions) (idx := 3926) (addr := dst + 48)
          (by decide) he2 dec_3926 (by rw [hx15_e2, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) hw6.1 hw6.2.1 hw6.2.2
        obtain ⟨e4, re4, he4, hwe4, hfe4, hre4⟩ := step_sd_ex (regions := regions) (idx := 3927) (addr := dst + 56)
          (by decide) he3 dec_3927 (by rw [(hre3 .x15).trans hx15_e2, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hw7.1 hw7.2.1 hw7.2.2
        have hlt_off : ∀ off < 64, dst + off < 2 ^ 64 := fun off hoff => by unfold FP_ENUM_L_W at hlt_d; omega
        have hmem_e : MemExcept s8 e4 (fun addr => InRange addr dst (dst + 64)) :=
          ((MemExcept.of_mem_eq (hme1.trans hm8') _).trans (hmem_e2.mono fun addr h => by unfold InRange at h ⊢; omega)).trans
            (fun addr ha hnot => by unfold InRange at hnot; rw [hfe4 addr ha (by omega), hfe3 addr ha (by omega)])
        have hS_e : getS e4 dst FP_ENUM_L_W = dLoc sh_D D a r := by
          have h1 := getS_pack_d_exact (s := s) (s' := e4) (dst := dst) (src := elay.dAddr (a + r)) (sh := sh_D)
            (by rw [hD_mem r hr_lt]; exact hD_nn r hr_lt) hhi_s
            (fun j hj => by
              rw [hfe4 (dst + 8 * j) (hlt_off (8 * j) (by omega)) (by omega),
                  hfe3 (dst + 8 * j) (hlt_off (8 * j) (by omega)) (by omega),
                  hcp_e2 j (Nat.zero_le _) hj]
              split_ifs <;> [rw [rdW_of_mem_eq hme1, rdW_of_mem_eq hm8', rdW_of_mem_eq hm8_s]; rfl])
            (by rw [hfe4 (dst + 48) (hlt_off 48 (by decide)) (by omega), hwe3, getReg_x0])
            (by rw [hwe4, getReg_x0])
          rwa [hD_mem r hr_lt] at h1
        have hlt352 : dLoc sh_D D a r < (2 : Int) ^ 352 := by
          have hU_e : getU e4 dst FP_ENUM_L_W = getU e4 dst 6 := getU_eq_of_hi_zero (by decide) fun j hj1 hj2 => by
            have hcases : j = 6 ∨ j = 7 := by unfold FP_ENUM_L_W at hj2; omega
            rcases hcases with rfl | rfl
            · rw [show dst + 8 * 6 = dst + 48 by omega, hfe4 _ (hlt_off 48 (by decide)) (by omega), hwe3, getReg_x0]
            · rw [show dst + 8 * 7 = dst + 56 by omega, hwe4, getReg_x0]
          have hw5_lt : (rdW e4 (dst + 8 * 5)).toNat < 2 ^ 32 := by
            rw [hfe4 _ (hlt_off 40 (by decide)) (by omega), hfe3 _ (hlt_off 40 (by decide)) (by omega),
                hcp_e2 5 (Nat.zero_le _) (by decide)]
            split_ifs with h5lt
            · rw [rdW_of_mem_eq hme1, rdW_of_mem_eq hm8', rdW_of_mem_eq hm8_s]; exact h5_lo h5lt
            · simp
          have hsp5 := getU_split e4 dst 5 1
          have hU5_lt : getU e4 dst 5 < 2 ^ 320 := getU_lt_pow64 e4 dst 5
          have hU1_eq : getU e4 (dst + 8 * 5) 1 = (rdW e4 (dst + 8 * 5)).toNat := by unfold getU; simp
          have hU_lt : getU e4 dst FP_ENUM_L_W < 2 ^ 352 := by
            rw [hU_e, hsp5, hU1_eq]
            have h1 : (rdW e4 (dst + 8 * 5)).toNat * 2 ^ 320 + 2 ^ 320 ≤ 2 ^ 32 * 2 ^ 320 := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hw5_lt
            have h2 : 2 ^ 32 * 2 ^ 320 = 2 ^ 352 := by rw [← Nat.pow_add]
            omega
          have hS_eq : getS e4 dst FP_ENUM_L_W = (getU e4 dst FP_ENUM_L_W : Int) :=
            getS_eq_getU_of_lt (lt_trans hU_lt (Nat.pow_lt_pow_right (by decide) (by decide)))
          rw [← hS_e, hS_eq]; exact_mod_cast hU_lt
        refine ⟨e4, (r8'.thenDo (((GuardedRunsLe.of_exact re1).thenDo re2).thenDo
          ((GuardedRunsLe.of_exact re3).thenDo (GuardedRunsLe.of_exact re4)))).mono (by decide) (by decide),
          he4, hmem_e, by rw [hS_e, dLocClamp_eq_dLoc hlt352],
          fun reg h5 h30 h31 => (hre4 reg).trans ((hre3 reg).trans ((hre2 reg h5 h30 h31).trans ((hre1 reg h30).trans (hr8' reg h5 h30 h31))))⟩
    obtain ⟨s9, r9, hpc9, hmem9, hD_loc_r, hr9⟩ := hdst_body
    -- 3918..3919: r := r + 1, loop to 3875
    obtain ⟨s10, r10, hpc10, hm10, hx13_10, hr10⟩ := step_addi_nat_ex (regions := regions) (idx := 3928) (rd := .x13) (off := 1)
      (by decide) hpc9 dec_3928 ((hr9 .x13 (by decide) (by decide) (by decide)).trans
        ((hkeep8 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)) (by decide) (by decide) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_j_ex (regions := regions) (idx := 3929) (target := 3875)
      (by decide) hpc10 dec_3929 (pc_jal_bwd (idx := 3929) (off := 2096936) (target := 3875) (by decide) (by decide) (by decide) (by decide))
    have hkeep11 : ∀ reg, reg ≠ .x5 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x30 → reg ≠ .x31 → s11.getReg reg = s.getReg reg :=
      fun reg h5 h13 h14 h15 h30 h31 =>
        (hr11 reg).trans ((hr10 reg h13).trans ((hr9 reg h5 h30 h31).trans (hkeep8 reg h5 h14 h15 h30 h31)))
    have hmem11_s : MemExcept s s11 (fun addr => InRange addr (locSave + 64 + 64 * r) (locSave + 64 + 64 * r + 64)) :=
      ((MemExcept.of_mem_eq hm8_s _).trans hmem9).trans (MemExcept.of_mem_eq (hm11.trans hm10) _)
    have hregs11 : FPRegs elay.toFPLayout s11 := FPRegs.of_sregs (fun reg hm => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x13 ∧ reg ≠ .x14 ∧ reg ≠ .x15 ∧ reg ≠ .x30 ∧ reg ≠ .x31 := by
        rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact hkeep11 reg hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2) hregs
    have hD11 : ∀ t < b - a, getS s11 (elay.dAddr (a + t)) FP_L_W = D (a + t) := fun t ht => by
      have hok := elay.dAddr_ok (j := a + t) (by omega)
      rw [hmem11_s.getS_eq hok.lt_pow64 (fun w hw h => by
        unfold InRange at h; simp only [FPLayout.dAddr] at h
        have h1 : (a + t + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega), hD_mem t ht]
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hD_loc_rest, hx6f, hx10f, hx29f⟩ :=
      ih (r + 1) (by omega) s11 hpc11 hregs11
        ((hkeep11 .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx6)
        ((hkeep11 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10)
        ((hr11 .x13).trans hx13_10)
        ((hkeep11 .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx28)
        ((hkeep11 .x29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx29) hD11
    have hrun_pre : GuardedRunsLe regions s s7 8 8 :=
      ((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
        (GuardedRunsLe.of_exact r7) |>.mono (by decide) (by decide)
    have hrun_step : GuardedRunsLe regions s s11 900 900 :=
      ((((hrun_pre.thenDo r8).thenDo r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).mono
        (by unfold FP_L_W; omega) (by unfold FP_L_W; omega)
    refine ⟨sf, (hrun_step.thenDo rf).mono (by omega) (by omega), hpcf, hregsf,
      (hmem11_s.mono fun addr h => by unfold InRange at h ⊢; omega).trans
        (hmemf.mono fun addr h => by unfold InRange at h ⊢; omega),
      fun t ht1 ht2 => ?_, hx6f, hx10f, hx29f⟩
    by_cases heq : t = r
    · subst heq
      rw [hmemf.getS_eq hd_dst.lt_pow64 (fun w hw h => by unfold InRange at h; unfold FP_ENUM_L_W at hw; omega),
          getS_of_mem_eq (hm11.trans hm10), hD_loc_r]
    · exact hD_loc_rest t (by omega) ht2

/-! ## Section 5: Pack Local `MU_loc[i, j]` (`3920..3957 → 3958`) -/

/-- Exact signed word-slice floor division: copying the top `Ld` words `[sh .. sh + Ld - 1]`
of a `(sh + Ld)`-word signed BigInt gives `getS dst Ld = getS src (sh + Ld) / 2 ^ (64 * sh)`. -/
private theorem getS_slice_ediv_top {s s' : State} {dst src sh Ld : Nat} (hLd : 1 ≤ Ld)
    (hcp : ∀ w < Ld, rdW s' (dst + 8 * w) = rdW s (src + 8 * (sh + w))) :
    getS s' dst Ld = getS s src (sh + Ld) / (2 : Int) ^ (64 * sh) := by
  have hsp := getU_split s src sh Ld
  have hhi_eq : getU s' dst Ld = getU s (src + 8 * sh) Ld := by
    unfold getU; apply Finset.sum_congr rfl; intro w hw
    rw [hcp w (Finset.mem_range.mp hw), show src + 8 * sh + 8 * w = src + 8 * (sh + w) by ring]
  set uLo := getU s src sh
  set uHi := getU s' dst Ld
  have huLo_lt : uLo < 2 ^ (64 * sh) := getU_lt_pow64 s src sh
  have hU_eq : getU s src (sh + Ld) = uLo + 2 ^ (64 * sh) * uHi := by
    rw [hsp, ← hhi_eq]
  have h2sh_pos : (0 : Int) < (2 : Int) ^ (64 * sh) := by positivity
  have huLo_ltI : (uLo : Int) < (2 : Int) ^ (64 * sh) := by exact_mod_cast huLo_lt
  have hpow_tot : (2 : Int) ^ (64 * (sh + Ld)) = (2 : Int) ^ (64 * sh) * (2 : Int) ^ (64 * Ld) := by
    rw [← pow_add]; congr 1; omega
  have hpow_sgn : 2 ^ (64 * (sh + Ld) - 1) = 2 ^ (64 * sh) * 2 ^ (64 * Ld - 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hdiv_add : ∀ q : Int, ((uLo : Int) + (2 : Int) ^ (64 * sh) * q) / (2 : Int) ^ (64 * sh) = q := fun q => by
    rw [Int.add_mul_ediv_left _ _ h2sh_pos.ne', Int.ediv_eq_zero_of_lt (Int.natCast_nonneg uLo) huLo_ltI, zero_add]
  unfold getS; dsimp only
  by_cases hlt : uHi < 2 ^ (64 * Ld - 1)
  · have hlt_tot : getU s src (sh + Ld) < 2 ^ (64 * (sh + Ld) - 1) := by
      rw [hU_eq, hpow_sgn]
      have h1 : uLo + 2 ^ (64 * sh) * uHi < 2 ^ (64 * sh) + 2 ^ (64 * sh) * uHi := Nat.add_lt_add_right huLo_lt _
      have h2 : 2 ^ (64 * sh) + 2 ^ (64 * sh) * uHi = 2 ^ (64 * sh) * (uHi + 1) := by ring
      have h3 : 2 ^ (64 * sh) * (uHi + 1) ≤ 2 ^ (64 * sh) * 2 ^ (64 * Ld - 1) :=
        Nat.mul_le_mul_left _ hlt
      exact lt_of_lt_of_le (h2 ▸ h1) h3
    rw [ite_eq_left hlt, ite_eq_left hlt_tot, hU_eq]
    push_cast; exact (hdiv_add (uHi : Int)).symm
  · have hge_tot : ¬ (getU s src (sh + Ld) < 2 ^ (64 * (sh + Ld) - 1)) := by
      rw [hU_eq, hpow_sgn]
      have hge : 2 ^ (64 * Ld - 1) ≤ uHi := Nat.le_of_not_lt hlt
      have h1 : 2 ^ (64 * sh) * 2 ^ (64 * Ld - 1) ≤ 2 ^ (64 * sh) * uHi := Nat.mul_le_mul_left _ hge
      exact Nat.not_lt.mpr (le_trans h1 (Nat.le_add_left _ _))
    rw [ite_eq_right hlt, ite_eq_right hge_tot, hU_eq]
    push_cast; rw [hpow_tot]
    rw [show (uLo : Int) + (2 : Int) ^ (64 * sh) * (uHi : Int) - (2 : Int) ^ (64 * sh) * (2 : Int) ^ (64 * Ld) =
        (uLo : Int) + (2 : Int) ^ (64 * sh) * ((uHi : Int) - (2 : Int) ^ (64 * Ld)) by ring]
    exact (hdiv_add _).symm

/-- Inner `pack_m` loop (`3926..3955 → 3956`): copies `MU[a+i, a+j]` top 5 words to `locMuBase` for `j ∈ [j0, i)`. -/
private theorem run_wrap_loc_pack_m_j {regions : MemoryRegions} {k inL outL a b i : Nat}
    (elay : EnumLayout regions k inL outL) (locSave : Nat) (MU : Nat → Nat → Int)
    (hbk : b ≤ k) (hqN : b - a ≤ FP_MAX_Q) (hi1 : 1 ≤ i) (hi_lt : i < b - a)
    (hloc_ok : BufOk regions locSave fpEnumLocExtraWords true)
    (hloc_disj_mu : elay.muBase + (k * (k - 1) / 2) * (8 * FP_L_MU) ≤ locSave) :
    ∀ rem j : Nat, j + rem = i → ∀ s : State,
      s.pc = BitVec.ofNat 64 (4096 + 4 * 3936) →
      FPRegs elay.toFPLayout s →
      s.getReg .x6 = BitVec.ofNat 64 (b - a) →
      s.getReg .x10 = BitVec.ofNat 64 a →
      s.getReg .x13 = BitVec.ofNat 64 i →
      s.getReg .x14 = BitVec.ofNat 64 j →
      s.getReg .x30 = BitVec.ofNat 64 (locSave + 64 + FP_MAX_Q * (8 * FP_ENUM_L_W)) →
      (∀ t, j ≤ t → t < i → getS s (elay.muAddr (a + i) (a + t)) FP_L_MU = MU (a + i) (a + t)) →
      ∃ sf : State, GuardedRunsLe regions s sf (36 * rem + 2) (36 * rem + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 3966) ∧
        FPRegs elay.toFPLayout sf ∧
        MemExcept s sf (fun addr => InRange addr
          (locSave + 64 + FP_MAX_Q * (8 * FP_ENUM_L_W) + (i * (i - 1) / 2 + j) * (8 * FP_ENUM_L_MU))
          (locSave + 64 + FP_MAX_Q * (8 * FP_ENUM_L_W) + (i * (i - 1) / 2 + i) * (8 * FP_ENUM_L_MU))) ∧
        (∀ t, j ≤ t → t < i → getS sf
          (locSave + 64 + FP_MAX_Q * (8 * FP_ENUM_L_W) + (i * (i - 1) / 2 + t) * (8 * FP_ENUM_L_MU)) FP_ENUM_L_MU =
          muLoc 46 MU a i t) ∧
        sf.getReg .x6 = BitVec.ofNat 64 (b - a) ∧
        sf.getReg .x10 = BitVec.ofNat 64 a ∧
        sf.getReg .x13 = BitVec.ofNat 64 i ∧
        sf.getReg .x29 = s.getReg .x29 ∧
        sf.getReg .x30 = BitVec.ofNat 64 (locSave + 64 + FP_MAX_Q * (8 * FP_ENUM_L_W)) := by
  set locMuBase := locSave + 64 + FP_MAX_Q * (8 * FP_ENUM_L_W)
  intro rem
  induction rem with
  | zero =>
    intro j hj s hpc hregs hx6 hx10 hx13 hx14 hx30 _
    have hbge : ¬ BitVec.slt (s.getReg .x14) (s.getReg .x13) := by
      rw [hx14, hx13, bv64_slt_of_nat_lt63_sd (by unfold FP_MAX_Q at hqN; omega)
        (by unfold FP_MAX_Q at hqN; omega)]; omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_bge_ex (regions := regions) (idx := 3936) (target := 3966)
      (by decide) hpc dec_3936 (Or.inl ⟨hbge, pc_branch_fwd (idx := 3936) (off := 120) (target := 3966) (by decide) (by decide)⟩)
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by decide) (by decide), hpc1,
      FPRegs.of_sregs (fun reg _ => hr1 reg) hregs, MemExcept.of_mem_eq hm1 _,
      fun t ht1 ht2 => by omega, (hr1 .x6).trans hx6, (hr1 .x10).trans hx10, (hr1 .x13).trans hx13, hr1 .x29, (hr1 .x30).trans hx30⟩
  | succ m ih =>
    intro j hj s hpc hregs hx6 hx10 hx13 hx14 hx30 hMU_mem
    have hj_lt : j < i := by omega
    have hiM : i < FP_MAX_Q := by omega
    have hkN := elay.hkN
    have hai_lt : a + i < k := by omega
    have htri_lt : (a + i) * (a + i - 1) / 2 + (a + j) < k * (k - 1) / 2 := by
      have h1 : (a + i) * (a + i - 1) / 2 + (a + i) = (a + i + 1) * (a + i) / 2 := by
        have hmul : (a + i) * (a + i - 1) + 2 * (a + i) = (a + i + 1) * (a + i) := by
          rcases Nat.exists_eq_succ_of_ne_zero (show a + i ≠ 0 by omega) with ⟨p, hp⟩
          rw [hp]; simp [Nat.add_sub_cancel]; ring
        rw [← hmul, Nat.add_mul_div_left _ _ (by decide)]
      have h2 : (a + i + 1) * (a + i) / 2 ≤ k * (k - 1) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
      omega
    have hloctri_lt : i * (i - 1) / 2 + j < FP_MAX_Q * (FP_MAX_Q - 1) / 2 := by
      have h1 : i * (i - 1) / 2 + i = (i + 1) * i / 2 := by
        have hmul : i * (i - 1) + 2 * i = (i + 1) * i := by
          rcases Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega) with ⟨p, hp⟩
          rw [hp]; simp [Nat.add_sub_cancel]; ring
        rw [← hmul, Nat.add_mul_div_left _ _ (by decide)]
      have h2 : (i + 1) * i / 2 ≤ FP_MAX_Q * (FP_MAX_Q - 1) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
      omega
    have hsrc_ok := elay.muAddr_ok (show a + i < k by omega) (show a + j < a + i by omega)
    set dst := locMuBase + (i * (i - 1) / 2 + j) * (8 * FP_ENUM_L_MU)
    have hdst_ok : BufOk regions dst FP_ENUM_L_MU true := by
      have h := hloc_ok.sub (off := 8 + FP_MAX_Q * FP_ENUM_L_W + (i * (i - 1) / 2 + j) * FP_ENUM_L_MU)
        (n := FP_ENUM_L_MU) (by
          unfold fpEnumLocExtraWords
          have : (i * (i - 1) / 2 + j) * FP_ENUM_L_MU + FP_ENUM_L_MU ≤ (FP_MAX_Q * (FP_MAX_Q - 1) / 2) * FP_ENUM_L_MU := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hloctri_lt
          omega)
      rwa [show locSave + 8 * (8 + FP_MAX_Q * FP_ENUM_L_W + (i * (i - 1) / 2 + j) * FP_ENUM_L_MU) = dst by
        dsimp [dst, locMuBase]; ring] at h
    have hslt : BitVec.slt (s.getReg .x14) (s.getReg .x13) = true := by
      rw [hx14, hx13, bv64_slt_of_nat_lt63_sd (by unfold FP_MAX_Q at hqN; omega)
        (by unfold FP_MAX_Q at hqN; omega)]; omega
    -- 3926..3936: compute x15 = elay.muAddr (a + i) (a + j) + 344
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_bge_ex (regions := regions) (idx := 3936) (target := 3937)
      (by decide) hpc dec_3936 (Or.inr ⟨hslt, rfl⟩)
    obtain ⟨s2, r2, hpc2, hm2, hx15_2, hr2⟩ := step_add_nat_ex (regions := regions) (idx := 3937)
      (by decide) hpc1 dec_3937 ((hr1 .x10).trans hx10) ((hr1 .x13).trans hx13) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx31_3, hr3⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3938) (off := 1)
      (by decide) hpc2 dec_3938 hx15_2 (by decide) (by decide) (by decide) (by decide) (by omega)
      (by have : k < 2 ^ 63 := lt_of_le_of_lt hkN (by decide); omega)
    obtain ⟨s4, r4, hpc4, hm4, hx15_4, hr4⟩ := step_mul_nat_ex (regions := regions) (idx := 3939)
      (by decide) hpc3 dec_3939 ((hr3 .x15 (by decide)).trans hx15_2) hx31_3 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx15_5, hr5⟩ := step_srli1_nat_ex (regions := regions) (idx := 3940)
      (by decide) hpc4 dec_3940 hx15_4 (by
        have hklt : k < 2 ^ 20 := lt_of_le_of_lt hkN (by decide)
        exact lt_of_le_of_lt (Nat.mul_le_mul (by omega : a + i ≤ 2 ^ 20) (by omega : a + i - 1 ≤ 2 ^ 20)) (by decide))
      (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx31_6, hr6⟩ := step_add_nat_ex (regions := regions) (idx := 3941)
      (by decide) hpc5 dec_3941 ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans
        ((hr2 .x10 (by decide)).trans ((hr1 .x10).trans hx10)))))
      ((hr5 .x14 (by decide)).trans ((hr4 .x14 (by decide)).trans ((hr3 .x14 (by decide)).trans
        ((hr2 .x14 (by decide)).trans ((hr1 .x14).trans hx14))))) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx15_7, hr7⟩ := step_add_nat_ex (regions := regions) (idx := 3942)
      (by decide) hpc6 dec_3942 ((hr6 .x15 (by decide)).trans hx15_5) hx31_6 (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx31_8, hr8⟩ := step_li_nat_ex (regions := regions) (idx := 3943) (rd := .x31) (rd_nat := 384)
      (by decide) hpc7 dec_3943 (by decide) (by decide) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx15_9, hr9⟩ := step_mul_nat_ex (regions := regions) (idx := 3944)
      (by decide) hpc8 dec_3944 ((hr8 .x15 (by decide)).trans hx15_7) hx31_8 (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx15_10, hr10⟩ := step_add_nat_ex (regions := regions) (idx := 3945)
      (by decide) hpc9 dec_3945
      ((hr9 .x26 (by decide)).trans ((hr8 .x26 (by decide)).trans ((hr7 .x26 (by decide)).trans ((hr6 .x26 (by decide)).trans
        ((hr5 .x26 (by decide)).trans ((hr4 .x26 (by decide)).trans ((hr3 .x26 (by decide)).trans
          ((hr2 .x26 (by decide)).trans ((hr1 .x26).trans hregs.hx26))))))))) hx15_9 (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx15_11, hr11⟩ := step_addi_nat_ex (regions := regions) (idx := 3946) (rd := .x15) (off := 344)
      (by decide) hpc10 dec_3946 hx15_10 (by decide) (by decide) (by decide)
    have hx15_11v : s11.getReg .x15 = BitVec.ofNat 64 (elay.muAddr (a + i) (a + j) + 344) := by
      rw [hx15_11]; simp only [FPLayout.muAddr, FP_L_MU]; congr 1
    -- 3937..3943: compute x31 = dst
    have hkeep11 : ∀ reg, reg ≠ .x15 → reg ≠ .x31 → s11.getReg reg = s.getReg reg := fun reg h15 h31 =>
      (hr11 reg h15).trans ((hr10 reg h15).trans ((hr9 reg h15).trans ((hr8 reg h31).trans ((hr7 reg h15).trans
        ((hr6 reg h31).trans ((hr5 reg h15).trans ((hr4 reg h15).trans ((hr3 reg h31).trans ((hr2 reg h15).trans (hr1 reg))))))))))
    obtain ⟨s12, r12, hpc12, hm12, hx31_12, hr12⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3947) (off := 1)
      (by decide) hpc11 dec_3947 ((hkeep11 .x13 (by decide) (by decide)).trans hx13) (by decide) (by decide) (by decide) (by decide) hi1
      (by unfold FP_MAX_Q at hqN; omega)
    obtain ⟨s13, r13, hpc13, hm13, hx31_13, hr13⟩ := step_mul_nat_ex (regions := regions) (idx := 3948)
      (by decide) hpc12 dec_3948 ((hr12 .x13 (by decide)).trans ((hkeep11 .x13 (by decide) (by decide)).trans hx13)) hx31_12 (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx31_14, hr14⟩ := step_srli1_nat_ex (regions := regions) (idx := 3949)
      (by decide) hpc13 dec_3949 hx31_13 (by
        have hlt : FP_MAX_Q < 2 ^ 20 := by decide
        exact lt_of_le_of_lt (Nat.mul_le_mul (by omega : i ≤ 2 ^ 20) (by omega : i - 1 ≤ 2 ^ 20)) (by decide))
      (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hx31_15, hr15⟩ := step_add_nat_ex (regions := regions) (idx := 3950)
      (by decide) hpc14 dec_3950 hx31_14
      ((hr14 .x14 (by decide)).trans ((hr13 .x14 (by decide)).trans ((hr12 .x14 (by decide)).trans
        ((hkeep11 .x14 (by decide) (by decide)).trans hx14)))) (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx5_16, hr16⟩ := step_li_nat_ex (regions := regions) (idx := 3951) (rd := .x5) (rd_nat := 40)
      (by decide) hpc15 dec_3951 (by decide) (by decide) (by decide)
    obtain ⟨s17, r17, hpc17, hm17, hx31_17, hr17⟩ := step_mul_nat_ex (regions := regions) (idx := 3952)
      (by decide) hpc16 dec_3952 ((hr16 .x31 (by decide)).trans hx31_15) hx5_16 (by decide)
    obtain ⟨s18, r18, hpc18, hm18, hx31_18, hr18⟩ := step_add_nat_ex (regions := regions) (idx := 3953)
      (by decide) hpc17 dec_3953
      ((hr17 .x30 (by decide)).trans ((hr16 .x30 (by decide)).trans ((hr15 .x30 (by decide)).trans
        ((hr14 .x30 (by decide)).trans ((hr13 .x30 (by decide)).trans ((hr12 .x30 (by decide)).trans
          ((hkeep11 .x30 (by decide) (by decide)).trans hx30))))))) hx31_17 (by decide)
    have hx31_18v : s18.getReg .x31 = BitVec.ofNat 64 dst := by
      rw [hx31_18]; dsimp [dst, locMuBase]; unfold FP_ENUM_L_MU; congr 1
    have hkeep18 : ∀ reg, reg ≠ .x5 → reg ≠ .x15 → reg ≠ .x31 → s18.getReg reg = s.getReg reg := fun reg h5 h15 h31 =>
      (hr18 reg h31).trans ((hr17 reg h31).trans ((hr16 reg h5).trans ((hr15 reg h31).trans
        ((hr14 reg h31).trans ((hr13 reg h31).trans ((hr12 reg h31).trans (hkeep11 reg h15 h31)))))))
    have hx15_18 : s18.getReg .x15 = BitVec.ofNat 64 (elay.muAddr (a + i) (a + j) + 344) :=
      (hr18 .x15 (by decide)).trans ((hr17 .x15 (by decide)).trans ((hr16 .x15 (by decide)).trans ((hr15 .x15 (by decide)).trans
        ((hr14 .x15 (by decide)).trans ((hr13 .x15 (by decide)).trans ((hr12 .x15 (by decide)).trans hx15_11v))))))
    have hm18_s : s18.mem = s.mem :=
      hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans
        (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans
          (hm4.trans (hm3.trans (hm2.trans hm1))))))))))))))))
    -- 3944..3953: 5 unrolled LD/SD copies of words 43..47 -> dst[0..4]
    set src := elay.muAddr (a + i) (a + j)
    have hsw0 := hsrc_ok.toRead.word (show 43 < FP_L_MU by decide)
    have hsw1 := hsrc_ok.toRead.word (show 44 < FP_L_MU by decide)
    have hsw2 := hsrc_ok.toRead.word (show 45 < FP_L_MU by decide)
    have hsw3 := hsrc_ok.toRead.word (show 46 < FP_L_MU by decide)
    have hsw4 := hsrc_ok.toRead.word (show 47 < FP_L_MU by decide)
    have hdw0 := hdst_ok.word (show 0 < FP_ENUM_L_MU by decide)
    have hdw1 := hdst_ok.word (show 1 < FP_ENUM_L_MU by decide)
    have hdw2 := hdst_ok.word (show 2 < FP_ENUM_L_MU by decide)
    have hdw3 := hdst_ok.word (show 3 < FP_ENUM_L_MU by decide)
    have hdw4 := hdst_ok.word (show 4 < FP_ENUM_L_MU by decide)
    have hsrc_lt_dst : src + 8 * FP_L_MU ≤ dst := by
      dsimp only [src, dst, locMuBase, FPLayout.muAddr, FPLayout.muTriIdx]
      have h1 : ((a + i) * (a + i - 1) / 2 + (a + j) + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) :=
        Nat.mul_le_mul_right _ htri_lt
      rw [Nat.add_mul, Nat.one_mul] at h1
      have h2 : elay.muBase + ((a + i) * (a + i - 1) / 2 + (a + j)) * (8 * FP_L_MU) + 8 * FP_L_MU ≤
          elay.muBase + (k * (k - 1) / 2) * (8 * FP_L_MU) := by omega
      have h3 := le_trans h2 hloc_disj_mu
      omega
    have hlt_src := hsrc_ok.lt_pow64
    have hlt_dst := hdst_ok.lt_pow64
    obtain ⟨c1, rc1, hc1, hmc1, hx5_c1, hrc1⟩ := step_ld_ex (regions := regions) (idx := 3954) (addr := src + 8 * 43)
      (by decide) hpc18 dec_3954 (by rw [hx15_18, sext12_zero, BitVec.add_zero]) hsw0.1 hsw0.2.1 hsw0.2.2 (by decide)
    obtain ⟨c2, rc2, hc2, hwc2, hfc2, hrc2⟩ := step_sd_ex (regions := regions) (idx := 3955) (addr := dst + 0)
      (by decide) hc1 dec_3955 (by rw [(hrc1 .x31 (by decide)).trans hx31_18v, sext12_zero, BitVec.add_zero]; rfl) hdw0.1 hdw0.2.1 hdw0.2.2
    obtain ⟨c3, rc3, hc3, hmc3, hx5_c3, hrc3⟩ := step_ld_ex (regions := regions) (idx := 3956) (addr := src + 8 * 44)
      (by decide) hc2 dec_3956 (by rw [(hrc2 .x15).trans ((hrc1 .x15 (by decide)).trans hx15_18),
        show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hsw1.1 hsw1.2.1 hsw1.2.2 (by decide)
    obtain ⟨c4, rc4, hc4, hwc4, hfc4, hrc4⟩ := step_sd_ex (regions := regions) (idx := 3957) (addr := dst + 8)
      (by decide) hc3 dec_3957 (by rw [(hrc3 .x31 (by decide)).trans ((hrc2 .x31).trans ((hrc1 .x31 (by decide)).trans hx31_18v)),
        show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hdw1.1 hdw1.2.1 hdw1.2.2
    obtain ⟨c5, rc5, hc5, hmc5, hx5_c5, hrc5⟩ := step_ld_ex (regions := regions) (idx := 3958) (addr := src + 8 * 45)
      (by decide) hc4 dec_3958 (by rw [(hrc4 .x15).trans ((hrc3 .x15 (by decide)).trans ((hrc2 .x15).trans ((hrc1 .x15 (by decide)).trans hx15_18))),
        show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hsw2.1 hsw2.2.1 hsw2.2.2 (by decide)
    obtain ⟨c6, rc6, hc6, hwc6, hfc6, hrc6⟩ := step_sd_ex (regions := regions) (idx := 3959) (addr := dst + 16)
      (by decide) hc5 dec_3959 (by rw [(hrc5 .x31 (by decide)).trans ((hrc4 .x31).trans ((hrc3 .x31 (by decide)).trans ((hrc2 .x31).trans ((hrc1 .x31 (by decide)).trans hx31_18v)))),
        show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hdw2.1 hdw2.2.1 hdw2.2.2
    obtain ⟨c7, rc7, hc7, hmc7, hx5_c7, hrc7⟩ := step_ld_ex (regions := regions) (idx := 3960) (addr := src + 8 * 46)
      (by decide) hc6 dec_3960 (by rw [(hrc6 .x15).trans ((hrc5 .x15 (by decide)).trans ((hrc4 .x15).trans ((hrc3 .x15 (by decide)).trans ((hrc2 .x15).trans ((hrc1 .x15 (by decide)).trans hx15_18))))),
        show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hsw3.1 hsw3.2.1 hsw3.2.2 (by decide)
    obtain ⟨c8, rc8, hc8, hwc8, hfc8, hrc8⟩ := step_sd_ex (regions := regions) (idx := 3961) (addr := dst + 24)
      (by decide) hc7 dec_3961 (by rw [(hrc7 .x31 (by decide)).trans ((hrc6 .x31).trans ((hrc5 .x31 (by decide)).trans ((hrc4 .x31).trans ((hrc3 .x31 (by decide)).trans ((hrc2 .x31).trans ((hrc1 .x31 (by decide)).trans hx31_18v)))))),
        show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hdw3.1 hdw3.2.1 hdw3.2.2
    obtain ⟨c9, rc9, hc9, hmc9, hx5_c9, hrc9⟩ := step_ld_ex (regions := regions) (idx := 3962) (addr := src + 8 * 47)
      (by decide) hc8 dec_3962 (by rw [(hrc8 .x15).trans ((hrc7 .x15 (by decide)).trans ((hrc6 .x15).trans ((hrc5 .x15 (by decide)).trans ((hrc4 .x15).trans ((hrc3 .x15 (by decide)).trans ((hrc2 .x15).trans ((hrc1 .x15 (by decide)).trans hx15_18))))))),
        show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hsw4.1 hsw4.2.1 hsw4.2.2 (by decide)
    obtain ⟨c10, rc10, hc10, hwc10, hfc10, hrc10⟩ := step_sd_ex (regions := regions) (idx := 3963) (addr := dst + 32)
      (by decide) hc9 dec_3963 (by rw [(hrc9 .x31 (by decide)).trans ((hrc8 .x31).trans ((hrc7 .x31 (by decide)).trans ((hrc6 .x31).trans ((hrc5 .x31 (by decide)).trans ((hrc4 .x31).trans ((hrc3 .x31 (by decide)).trans ((hrc2 .x31).trans ((hrc1 .x31 (by decide)).trans hx31_18v)))))))),
        show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hdw4.1 hdw4.2.1 hdw4.2.2
    -- 3954..3955: j := j + 1, loop to 3926
    have hkeep_c10 : ∀ reg, reg ≠ .x5 → reg ≠ .x15 → reg ≠ .x31 → c10.getReg reg = s.getReg reg := fun reg h5 h15 h31 =>
      (hrc10 reg).trans ((hrc9 reg h5).trans ((hrc8 reg).trans ((hrc7 reg h5).trans ((hrc6 reg).trans
        ((hrc5 reg h5).trans ((hrc4 reg).trans ((hrc3 reg h5).trans ((hrc2 reg).trans ((hrc1 reg h5).trans (hkeep18 reg h5 h15 h31))))))))))
    obtain ⟨c11, rc11, hc11, hmc11, hx14_c11, hrc11⟩ := step_addi_nat_ex (regions := regions) (idx := 3964) (rd := .x14) (off := 1)
      (by decide) hc10 dec_3964 ((hkeep_c10 .x14 (by decide) (by decide) (by decide)).trans hx14) (by decide) (by decide) (by decide)
    obtain ⟨c12, rc12, hc12, hmc12, hrc12⟩ := step_j_ex (regions := regions) (idx := 3965) (target := 3936)
      (by decide) hc11 dec_3965 (pc_jal_bwd (idx := 3965) (off := 2097036) (target := 3936) (by decide) (by decide) (by decide) (by decide))
    have hmem_c12 : MemExcept s c12 (fun addr => InRange addr dst (dst + 40)) := fun addr ha hnot => by
      unfold InRange at hnot
      rw [rdW_of_mem_eq (hmc12.trans hmc11), hfc10 addr ha (by omega), rdW_of_mem_eq hmc9,
          hfc8 addr ha (by omega), rdW_of_mem_eq hmc7, hfc6 addr ha (by omega), rdW_of_mem_eq hmc5,
          hfc4 addr ha (by omega), rdW_of_mem_eq hmc3, hfc2 addr ha (by omega), rdW_of_mem_eq hmc1,
          rdW_of_mem_eq hm18_s]
    have hS_mu : getS c12 dst FP_ENUM_L_MU = muLoc 46 MU a i j := by
      have hlt_off : ∀ off < 40, dst + off < 2 ^ 64 := fun off hoff => by unfold FP_ENUM_L_MU at hlt_dst; omega
      have hlt_src_w : ∀ w < FP_L_MU, src + 8 * w < 2 ^ 64 := fun w hw => by omega
      have h1 := getS_slice_ediv_top (s := s) (s' := c12) (dst := dst) (src := src) (sh := 43) (Ld := FP_ENUM_L_MU)
        (by decide) fun w hw => by
          have hcases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by unfold FP_ENUM_L_MU at hw; omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl
          · rw [rdW_of_mem_eq (hmc12.trans hmc11), hfc10 _ (hlt_off 0 (by decide)) (by omega), rdW_of_mem_eq hmc9,
                hfc8 _ (hlt_off 0 (by decide)) (by omega), rdW_of_mem_eq hmc7, hfc6 _ (hlt_off 0 (by decide)) (by omega),
                rdW_of_mem_eq hmc5, hfc4 _ (hlt_off 0 (by decide)) (by omega), rdW_of_mem_eq hmc3,
                show dst + 8 * 0 = dst + 0 by omega, hwc2, hx5_c1, rdW_of_mem_eq hm18_s]
          · rw [rdW_of_mem_eq (hmc12.trans hmc11), hfc10 _ (hlt_off 8 (by decide)) (by omega), rdW_of_mem_eq hmc9,
                hfc8 _ (hlt_off 8 (by decide)) (by omega), rdW_of_mem_eq hmc7, hfc6 _ (hlt_off 8 (by decide)) (by omega),
                rdW_of_mem_eq hmc5, hwc4, hx5_c3, hfc2 _ (hlt_src_w 44 (by decide)) (by unfold FP_L_MU at hsrc_lt_dst; omega),
                rdW_of_mem_eq hmc1, rdW_of_mem_eq hm18_s]
          · rw [rdW_of_mem_eq (hmc12.trans hmc11), hfc10 _ (hlt_off 16 (by decide)) (by omega), rdW_of_mem_eq hmc9,
                hfc8 _ (hlt_off 16 (by decide)) (by omega), rdW_of_mem_eq hmc7, hwc6, hx5_c5,
                hfc4 _ (hlt_src_w 45 (by decide)) (by unfold FP_L_MU at hsrc_lt_dst; omega), rdW_of_mem_eq hmc3,
                hfc2 _ (hlt_src_w 45 (by decide)) (by unfold FP_L_MU at hsrc_lt_dst; omega), rdW_of_mem_eq hmc1, rdW_of_mem_eq hm18_s]
          · rw [rdW_of_mem_eq (hmc12.trans hmc11), hfc10 _ (hlt_off 24 (by decide)) (by omega), rdW_of_mem_eq hmc9,
                hwc8, hx5_c7, hfc6 _ (hlt_src_w 46 (by decide)) (by unfold FP_L_MU at hsrc_lt_dst; omega), rdW_of_mem_eq hmc5,
                hfc4 _ (hlt_src_w 46 (by decide)) (by unfold FP_L_MU at hsrc_lt_dst; omega), rdW_of_mem_eq hmc3,
                hfc2 _ (hlt_src_w 46 (by decide)) (by unfold FP_L_MU at hsrc_lt_dst; omega), rdW_of_mem_eq hmc1, rdW_of_mem_eq hm18_s]
          · rw [rdW_of_mem_eq (hmc12.trans hmc11), hwc10, hx5_c9,
                hfc8 _ (hlt_src_w 47 (by decide)) (by unfold FP_L_MU at hsrc_lt_dst; omega), rdW_of_mem_eq hmc7,
                hfc6 _ (hlt_src_w 47 (by decide)) (by unfold FP_L_MU at hsrc_lt_dst; omega), rdW_of_mem_eq hmc5,
                hfc4 _ (hlt_src_w 47 (by decide)) (by unfold FP_L_MU at hsrc_lt_dst; omega), rdW_of_mem_eq hmc3,
                hfc2 _ (hlt_src_w 47 (by decide)) (by unfold FP_L_MU at hsrc_lt_dst; omega), rdW_of_mem_eq hmc1, rdW_of_mem_eq hm18_s]
      rw [h1, show 43 + FP_ENUM_L_MU = FP_L_MU by decide, hMU_mem j le_rfl hj_lt]; rfl
    have hkeep_c12 : ∀ reg, reg ≠ .x5 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x31 → c12.getReg reg = s.getReg reg :=
      fun reg h5 h14 h15 h31 => (hrc12 reg).trans ((hrc11 reg h14).trans (hkeep_c10 reg h5 h15 h31))
    have hregs12 : FPRegs elay.toFPLayout c12 := FPRegs.of_sregs (fun reg hm => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x14 ∧ reg ≠ .x15 ∧ reg ≠ .x31 := by
        rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact hkeep_c12 reg hne.1 hne.2.1 hne.2.2.1 hne.2.2.2) hregs
    have hMU12 : ∀ t, j + 1 ≤ t → t < i → getS c12 (elay.muAddr (a + i) (a + t)) FP_L_MU = MU (a + i) (a + t) := fun t ht1 ht2 => by
      have hok := elay.muAddr_ok (show a + i < k by omega) (show a + t < a + i by omega)
      have htri_t : (a + i) * (a + i - 1) / 2 + (a + t) < k * (k - 1) / 2 := by
        have h1 : (a + i) * (a + i - 1) / 2 + (a + i) = (a + i + 1) * (a + i) / 2 := by
          have hmul : (a + i) * (a + i - 1) + 2 * (a + i) = (a + i + 1) * (a + i) := by
            rcases Nat.exists_eq_succ_of_ne_zero (show a + i ≠ 0 by omega) with ⟨p, hp⟩
            rw [hp]; simp [Nat.add_sub_cancel]; ring
          rw [← hmul, Nat.add_mul_div_left _ _ (by decide)]
        have h2 : (a + i + 1) * (a + i) / 2 ≤ k * (k - 1) / 2 :=
          Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
        omega
      rw [hmem_c12.getS_eq hok.lt_pow64 (fun w hw h => by
        unfold InRange at h; simp only [FPLayout.muAddr, FPLayout.muTriIdx] at h
        have h1 : ((a + i) * (a + i - 1) / 2 + (a + t) + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) :=
          Nat.mul_le_mul_right _ htri_t
        rw [Nat.add_mul, Nat.one_mul] at h1
        have h2 : elay.muBase + ((a + i) * (a + i - 1) / 2 + (a + t)) * (8 * FP_L_MU) + 8 * w <
            elay.muBase + (k * (k - 1) / 2) * (8 * FP_L_MU) := by omega
        have h3 : elay.muBase + ((a + i) * (a + i - 1) / 2 + (a + t)) * (8 * FP_L_MU) + 8 * w < locSave :=
          lt_of_lt_of_le h2 hloc_disj_mu
        dsimp only [dst, locMuBase] at h; omega), hMU_mem t (by omega) ht2]
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hMU_rest, hx6f, hx10f, hx13f, hx29f, hx30f⟩ :=
      ih (j + 1) (by omega) c12 hc12 hregs12
        ((hkeep_c12 .x6 (by decide) (by decide) (by decide) (by decide)).trans hx6)
        ((hkeep_c12 .x10 (by decide) (by decide) (by decide) (by decide)).trans hx10)
        ((hkeep_c12 .x13 (by decide) (by decide) (by decide) (by decide)).trans hx13)
        ((hrc12 .x14).trans hx14_c11)
        ((hkeep_c12 .x30 (by decide) (by decide) (by decide) (by decide)).trans hx30) hMU12
    have hrun_a : GuardedRunsLe regions s s6 6 7 :=
      (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)
    have hrun_b : GuardedRunsLe regions s6 s12 6 7 :=
      (((((GuardedRunsLe.of_exact r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo
        (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)
    have hrun_c : GuardedRunsLe regions s12 s18 6 8 :=
      (((((GuardedRunsLe.of_exact r13).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo
        (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)
    have hrun_d : GuardedRunsLe regions s18 c6 6 6 :=
      (((((GuardedRunsLe.of_exact rc1).thenDo (GuardedRunsLe.of_exact rc2)).thenDo (GuardedRunsLe.of_exact rc3)).thenDo
        (GuardedRunsLe.of_exact rc4)).thenDo (GuardedRunsLe.of_exact rc5)).thenDo (GuardedRunsLe.of_exact rc6)
    have hrun_e : GuardedRunsLe regions c6 c12 6 6 :=
      (((((GuardedRunsLe.of_exact rc7).thenDo (GuardedRunsLe.of_exact rc8)).thenDo (GuardedRunsLe.of_exact rc9)).thenDo
        (GuardedRunsLe.of_exact rc10)).thenDo (GuardedRunsLe.of_exact rc11)).thenDo (GuardedRunsLe.of_exact rc12)
    have hrun_step : GuardedRunsLe regions s c12 36 36 :=
      ((((hrun_a.thenDo hrun_b).thenDo hrun_c).thenDo hrun_d).thenDo hrun_e).mono (by decide) (by decide)
    refine ⟨sf, (hrun_step.thenDo rf).mono (by omega) (by omega), hpcf, hregsf,
      (hmem_c12.mono fun addr h => by
        dsimp only [dst, locMuBase] at h ⊢; unfold InRange at h ⊢
        have h1 : (i * (i - 1) / 2 + j + 1) * (8 * FP_ENUM_L_MU) ≤ (i * (i - 1) / 2 + i) * (8 * FP_ENUM_L_MU) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; unfold FP_ENUM_L_MU at h h1 ⊢; omega).trans
        (hmemf.mono fun addr h => by
          dsimp only [locMuBase] at h ⊢; unfold InRange at h ⊢
          have h1 : (i * (i - 1) / 2 + j) * (8 * FP_ENUM_L_MU) ≤ (i * (i - 1) / 2 + (j + 1)) * (8 * FP_ENUM_L_MU) :=
            Nat.mul_le_mul_right _ (by omega)
          omega),
      fun t ht1 ht2 => ?_, hx6f, hx10f, hx13f,
      hx29f.trans (hkeep_c12 .x29 (by decide) (by decide) (by decide) (by decide)), hx30f⟩
    by_cases heq : t = j
    · subst heq
      rw [hmemf.getS_eq hdst_ok.lt_pow64 (fun w hw h => by
        unfold InRange at h; dsimp [dst, locMuBase] at h ⊢; unfold FP_ENUM_L_MU at *; omega), hS_mu]
    · exact hMU_rest t (by omega) ht2

/-- Outer `pack_m` loop (`3924..3957 → 3958`): packs `MU_loc[i, j]` for all `i ∈ [i0, q), j < i`. -/
private theorem run_wrap_loc_pack_m_i {regions : MemoryRegions} {k inL outL a b : Nat}
    (elay : EnumLayout regions k inL outL) (locSave : Nat) (MU : Nat → Nat → Int)
    (hbk : b ≤ k) (hqN : b - a ≤ FP_MAX_Q)
    (hloc_ok : BufOk regions locSave fpEnumLocExtraWords true)
    (hloc_disj_mu : elay.muBase + (k * (k - 1) / 2) * (8 * FP_L_MU) ≤ locSave) :
    ∀ rem i : Nat, 1 ≤ i → i + rem = b - a → ∀ s : State,
      s.pc = BitVec.ofNat 64 (4096 + 4 * 3934) →
      FPRegs elay.toFPLayout s →
      s.getReg .x6 = BitVec.ofNat 64 (b - a) →
      s.getReg .x10 = BitVec.ofNat 64 a →
      s.getReg .x13 = BitVec.ofNat 64 i →
      s.getReg .x30 = BitVec.ofNat 64 (locSave + 64 + FP_MAX_Q * (8 * FP_ENUM_L_W)) →
      (∀ t j, i ≤ t → t < b - a → j < t → getS s (elay.muAddr (a + t) (a + j)) FP_L_MU = MU (a + t) (a + j)) →
      ∃ sf : State, GuardedRunsLe regions s sf (rem * (36 * (b - a) + 10) + 2) (rem * (36 * (b - a) + 10) + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 3968) ∧
        FPRegs elay.toFPLayout sf ∧
        MemExcept s sf (fun addr => InRange addr
          (locSave + 64 + FP_MAX_Q * (8 * FP_ENUM_L_W) + (i * (i - 1) / 2) * (8 * FP_ENUM_L_MU))
          (locSave + 64 + FP_MAX_Q * (8 * FP_ENUM_L_W) + ((b - a) * (b - a - 1) / 2) * (8 * FP_ENUM_L_MU))) ∧
        (∀ t j, i ≤ t → t < b - a → j < t → getS sf
          (locSave + 64 + FP_MAX_Q * (8 * FP_ENUM_L_W) + (t * (t - 1) / 2 + j) * (8 * FP_ENUM_L_MU)) FP_ENUM_L_MU =
          muLoc 46 MU a t j) ∧
        sf.getReg .x6 = BitVec.ofNat 64 (b - a) ∧
        sf.getReg .x29 = s.getReg .x29 ∧
        sf.getReg .x30 = BitVec.ofNat 64 (locSave + 64 + FP_MAX_Q * (8 * FP_ENUM_L_W)) := by
  set locMuBase := locSave + 64 + FP_MAX_Q * (8 * FP_ENUM_L_W)
  intro rem
  induction rem with
  | zero =>
    intro i hi1 hi s hpc hregs hx6 hx10 hx13 hx30 _
    have hbge : ¬ BitVec.slt (s.getReg .x13) (s.getReg .x6) := by
      rw [hx13, hx6, bv64_slt_of_nat_lt63_sd (by unfold FP_MAX_Q at hqN; omega)
        (by unfold FP_MAX_Q at hqN; omega)]; omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_bge_ex (regions := regions) (idx := 3934) (target := 3968)
      (by decide) hpc dec_3934 (Or.inl ⟨hbge, pc_branch_fwd (idx := 3934) (off := 136) (target := 3968) (by decide) (by decide)⟩)
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      FPRegs.of_sregs (fun reg _ => hr1 reg) hregs, MemExcept.of_mem_eq hm1 _,
      fun t j ht1 ht2 _ => by omega, (hr1 .x6).trans hx6, hr1 .x29, (hr1 .x30).trans hx30⟩
  | succ m ih =>
    intro i hi1 hi s hpc hregs hx6 hx10 hx13 hx30 hMU_mem
    have hi_lt : i < b - a := by omega
    have htri_step : i * (i - 1) / 2 + i = (i + 1) * i / 2 := by
      have hmul : i * (i - 1) + 2 * i = (i + 1) * i := by
        rcases Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega) with ⟨p, hp⟩
        rw [hp]; simp [Nat.add_sub_cancel]; ring
      rw [← hmul, Nat.add_mul_div_left _ _ (by decide)]
    have htri_end : (i + 1) * i / 2 ≤ (b - a) * (b - a - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    have hslt : BitVec.slt (s.getReg .x13) (s.getReg .x6) = true := by
      rw [hx13, hx6, bv64_slt_of_nat_lt63_sd (by unfold FP_MAX_Q at hqN; omega)
        (by unfold FP_MAX_Q at hqN; omega)]; omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_bge_ex (regions := regions) (idx := 3934) (target := 3935)
      (by decide) hpc dec_3934 (Or.inr ⟨hslt, rfl⟩)
    obtain ⟨s2, r2, hpc2, hm2, hx14_2, hr2⟩ := step_li_nat_ex (regions := regions) (idx := 3935) (rd := .x14) (rd_nat := 0)
      (by decide) hpc1 dec_3935 (by decide) (by decide) (by decide)
    have hregs2 : FPRegs elay.toFPLayout s2 := FPRegs.of_sregs (fun reg hm => by
      have hne : reg ≠ .x14 := by rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr2 reg hne).trans (hr1 reg)) hregs
    obtain ⟨s3, r3, hpc3, hregs3, hmem3, hMU_i, hx6_3, hx10_3, hx13_3, hx29_3, hx30_3⟩ :=
      run_wrap_loc_pack_m_j elay locSave MU hbk hqN hi1 hi_lt hloc_ok hloc_disj_mu i 0 (by omega) s2 hpc2 hregs2
        ((hr2 .x6 (by decide)).trans ((hr1 .x6).trans hx6))
        ((hr2 .x10 (by decide)).trans ((hr1 .x10).trans hx10))
        ((hr2 .x13 (by decide)).trans ((hr1 .x13).trans hx13))
        hx14_2
        ((hr2 .x30 (by decide)).trans ((hr1 .x30).trans hx30))
        (fun t _ ht => by rw [getS_of_mem_eq (hm2.trans hm1)]; exact hMU_mem i t le_rfl hi_lt ht)
    obtain ⟨s4, r4, hpc4, hm4, hx13_4, hr4⟩ := step_addi_nat_ex (regions := regions) (idx := 3966) (rd := .x13) (off := 1)
      (by decide) hpc3 dec_3966 hx13_3 (by decide) (by decide) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_j_ex (regions := regions) (idx := 3967) (target := 3934)
      (by decide) hpc4 dec_3967 (pc_jal_bwd (idx := 3967) (off := 2097020) (target := 3934) (by decide) (by decide) (by decide) (by decide))
    have hmem5_s : MemExcept s s5 (fun addr => InRange addr
        (locMuBase + (i * (i - 1) / 2) * (8 * FP_ENUM_L_MU))
        (locMuBase + ((i + 1) * i / 2) * (8 * FP_ENUM_L_MU))) :=
      ((MemExcept.of_mem_eq (hm2.trans hm1) _).trans (hmem3.mono fun addr h => by
        rw [Nat.add_zero, htri_step] at h; exact h)).trans (MemExcept.of_mem_eq (hm5.trans hm4) _)
    have hregs5 : FPRegs elay.toFPLayout s5 := FPRegs.of_sregs (fun reg hm => by
      have hne : reg ≠ .x13 := by rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr5 reg).trans (hr4 reg hne)) hregs3
    have hMU5 : ∀ t j, i + 1 ≤ t → t < b - a → j < t → getS s5 (elay.muAddr (a + t) (a + j)) FP_L_MU = MU (a + t) (a + j) :=
      fun t j ht1 ht2 hj => by
        have hok := elay.muAddr_ok (show a + t < k by omega) (show a + j < a + t by omega)
        have htri_t : (a + t) * (a + t - 1) / 2 + (a + j) < k * (k - 1) / 2 := by
          have h1 : (a + t) * (a + t - 1) / 2 + (a + t) = (a + t + 1) * (a + t) / 2 := by
            have hmul : (a + t) * (a + t - 1) + 2 * (a + t) = (a + t + 1) * (a + t) := by
              rcases Nat.exists_eq_succ_of_ne_zero (show a + t ≠ 0 by omega) with ⟨p, hp⟩
              rw [hp]; simp [Nat.add_sub_cancel]; ring
            rw [← hmul, Nat.add_mul_div_left _ _ (by decide)]
          have h2 : (a + t + 1) * (a + t) / 2 ≤ k * (k - 1) / 2 :=
            Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
          omega
        rw [hmem5_s.getS_eq hok.lt_pow64 (fun w hw h => by
          unfold InRange at h; simp only [FPLayout.muAddr, FPLayout.muTriIdx] at h
          have h1 : ((a + t) * (a + t - 1) / 2 + (a + j) + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) :=
            Nat.mul_le_mul_right _ htri_t
          rw [Nat.add_mul, Nat.one_mul] at h1
          have h2 : elay.muBase + ((a + t) * (a + t - 1) / 2 + (a + j)) * (8 * FP_L_MU) + 8 * w <
              elay.muBase + (k * (k - 1) / 2) * (8 * FP_L_MU) := by omega
          have h3 : elay.muBase + ((a + t) * (a + t - 1) / 2 + (a + j)) * (8 * FP_L_MU) + 8 * w < locSave :=
            lt_of_lt_of_le h2 hloc_disj_mu
          dsimp only [locMuBase] at h; omega), hMU_mem t j (by omega) ht2 hj]
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hMU_rest, hx6f, hx29f, hx30f⟩ :=
      ih (i + 1) (by omega) (by omega) s5 hpc5 hregs5
        ((hr5 .x6).trans ((hr4 .x6 (by decide)).trans hx6_3))
        ((hr5 .x10).trans ((hr4 .x10 (by decide)).trans hx10_3))
        ((hr5 .x13).trans hx13_4)
        ((hr5 .x30).trans ((hr4 .x30 (by decide)).trans hx30_3)) hMU5
    have hrun_step : GuardedRunsLe regions s s5 (36 * (b - a) + 10) (36 * (b - a) + 10) :=
      ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo r3).thenDo
        ((GuardedRunsLe.of_exact r4).thenDo (GuardedRunsLe.of_exact r5))).mono (by omega) (by omega)
    have hcy_succ : 36 * (b - a) + 10 + (m * (36 * (b - a) + 10) + 2) ≤ (m + 1) * (36 * (b - a) + 10) + 2 := by
      have : (m + 1) * (36 * (b - a) + 10) = 36 * (b - a) + 10 + m * (36 * (b - a) + 10) := by ring
      omega
    refine ⟨sf, (hrun_step.thenDo rf).mono hcy_succ hcy_succ,
      hpcf, hregsf,
      (hmem5_s.mono fun addr h => by
        dsimp [locMuBase] at h ⊢; unfold InRange at h ⊢
        have := Nat.mul_le_mul_right (8 * FP_ENUM_L_MU) htri_end; omega).trans
        (hmemf.mono fun addr h => by
          dsimp [locMuBase] at h ⊢; unfold InRange at h ⊢
          have : i * (i - 1) / 2 ≤ (i + 1) * i / 2 := by omega
          have := Nat.mul_le_mul_right (8 * FP_ENUM_L_MU) this; omega),
      fun t j ht1 ht2 hj => ?_, hx6f,
      hx29f.trans ((hr5 .x29).trans ((hr4 .x29 (by decide)).trans (hx29_3.trans ((hr2 .x29 (by decide)).trans (hr1 .x29))))), hx30f⟩
    by_cases heq : t = i
    · subst heq
      have hloctri : t * (t - 1) / 2 + j < FP_MAX_Q * (FP_MAX_Q - 1) / 2 := by
        have h2 : (t + 1) * t / 2 ≤ FP_MAX_Q * (FP_MAX_Q - 1) / 2 :=
          Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
        omega
      have hdst_lt : locMuBase + (t * (t - 1) / 2 + j) * (8 * FP_ENUM_L_MU) + 8 * FP_ENUM_L_MU ≤ 2 ^ 64 := by
        have h := hloc_ok.sub (off := 8 + FP_MAX_Q * FP_ENUM_L_W + (t * (t - 1) / 2 + j) * FP_ENUM_L_MU)
          (n := FP_ENUM_L_MU) (by
            unfold fpEnumLocExtraWords
            have : (t * (t - 1) / 2 + j) * FP_ENUM_L_MU + FP_ENUM_L_MU ≤ (FP_MAX_Q * (FP_MAX_Q - 1) / 2) * FP_ENUM_L_MU := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hloctri
            omega)
        have hlt := h.lt_pow64
        rwa [show locSave + 8 * (8 + FP_MAX_Q * FP_ENUM_L_W + (t * (t - 1) / 2 + j) * FP_ENUM_L_MU) =
          locMuBase + (t * (t - 1) / 2 + j) * (8 * FP_ENUM_L_MU) by dsimp [locMuBase]; ring] at hlt
      rw [hmemf.getS_eq hdst_lt (fun w hw h => by
        unfold InRange at h; dsimp [locMuBase] at h ⊢; unfold FP_ENUM_L_MU at *
        have : (t * (t - 1) / 2 + j + 1) * 40 ≤ ((t + 1) * t / 2) * 40 := Nat.mul_le_mul_right 40 (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega),
        getS_of_mem_eq (hm5.trans hm4), hMU_i j (Nat.zero_le _) hj]
    · exact hMU_rest t j (by omega) ht2 hj

/-- Full `pack_m` (`3920..3957 → 3958`): computes `x30 = locMuBase` and packs `MU_loc[i, j]` for `0 ≤ j < i < q`. -/
private theorem run_wrap_loc_pack_m {regions : MemoryRegions} {k inL outL a b : Nat}
    (elay : EnumLayout regions k inL outL) (locSave : Nat) (MU : Nat → Nat → Int)
    (hab : a < b) (hbk : b ≤ k) (hqN : b - a ≤ FP_MAX_Q)
    (hloc_ok : BufOk regions locSave fpEnumLocExtraWords true)
    (hloc_disj_mu : elay.muBase + (k * (k - 1) / 2) * (8 * FP_L_MU) ≤ locSave) {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 3930))
    (hregs : FPRegs elay.toFPLayout s)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 (b - a))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (locSave + 64))
    (hMU_mem : ∀ i j, i < b - a → j < i → getS s (elay.muAddr (a + i) (a + j)) FP_L_MU = MU (a + i) (a + j)) :
    ∃ sf : State, GuardedRunsLe regions s sf (36 * (b - a) * (b - a) + 10 * (b - a) + 10) (36 * (b - a) * (b - a) + 10 * (b - a) + 10) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 3968) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr => InRange addr
        (locSave + 64 + FP_MAX_Q * (8 * FP_ENUM_L_W))
        (locSave + 64 + FP_MAX_Q * (8 * FP_ENUM_L_W) + ((b - a) * (b - a - 1) / 2) * (8 * FP_ENUM_L_MU))) ∧
      (∀ i j, i < b - a → j < i → getS sf
        (locSave + 64 + FP_MAX_Q * (8 * FP_ENUM_L_W) + (i * (i - 1) / 2 + j) * (8 * FP_ENUM_L_MU)) FP_ENUM_L_MU =
        muLoc 46 MU a i j) ∧
      sf.getReg .x6 = BitVec.ofNat 64 (b - a) ∧
      sf.getReg .x29 = BitVec.ofNat 64 (locSave + 64) ∧
      sf.getReg .x30 = BitVec.ofNat 64 (locSave + 64 + FP_MAX_Q * (8 * FP_ENUM_L_W)) := by
  obtain ⟨s1, r1, hpc1, hm1, hx30_1, hr1⟩ := step_li_nat_ex (regions := regions) (idx := 3930) (rd := .x30) (rd_nat := 9)
    (by decide) hpc dec_3930 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx30_2, hr2⟩ := step_slli_nat_ex (regions := regions) (idx := 3931) (sh := 10)
    (by decide) hpc1 dec_3931 hx30_1 rfl (by decide) (by decide) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx30_3, hr3⟩ := step_add_nat_ex (regions := regions) (idx := 3932)
    (by decide) hpc2 dec_3932 ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans hx29)) hx30_2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx13_4, hr4⟩ := step_li_nat_ex (regions := regions) (idx := 3933) (rd := .x13) (rd_nat := 1)
    (by decide) hpc3 dec_3933 (by decide) (by decide) (by decide)
  have hx30_4 : s4.getReg .x30 = BitVec.ofNat 64 (locSave + 64 + FP_MAX_Q * (8 * FP_ENUM_L_W)) := by
    rw [hr4 .x30 (by decide), hx30_3]; unfold FP_MAX_Q FP_ENUM_L_W; congr 1
  have hkeep4 : ∀ reg, reg ≠ .x13 → reg ≠ .x30 → s4.getReg reg = s.getReg reg := fun reg h13 h30 =>
    (hr4 reg h13).trans ((hr3 reg h30).trans ((hr2 reg h30).trans (hr1 reg h30)))
  have hregs4 : FPRegs elay.toFPLayout s4 := FPRegs.of_sregs (fun reg hm => by
    have hne : reg ≠ .x13 ∧ reg ≠ .x30 := by rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact hkeep4 reg hne.1 hne.2) hregs
  have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  obtain ⟨sf, rf, hpcf, hregsf, hmemf, hMUf, hx6f, hx29f, hx30f⟩ :=
    run_wrap_loc_pack_m_i elay locSave MU hbk hqN hloc_ok hloc_disj_mu (b - a - 1) 1 le_rfl (by omega) s4 hpc4 hregs4
      ((hkeep4 .x6 (by decide) (by decide)).trans hx6)
      ((hkeep4 .x10 (by decide) (by decide)).trans hx10)
      hx13_4 hx30_4 (fun t j _ ht hj => by rw [getS_of_mem_eq hm4_s]; exact hMU_mem t j ht hj)
  have hrun_pre : GuardedRunsLe regions s s4 4 4 :=
    (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)
  have hcy_le : 4 + ((b - a - 1) * (36 * (b - a) + 10) + 2) ≤ 36 * (b - a) * (b - a) + 10 * (b - a) + 10 := by
    have h1 : (b - a - 1) * (36 * (b - a) + 10) ≤ (b - a) * (36 * (b - a) + 10) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (b - a) * (36 * (b - a) + 10) = 36 * (b - a) * (b - a) + 10 * (b - a) := by ring
    omega
  refine ⟨sf, (hrun_pre.thenDo rf).mono hcy_le hcy_le, hpcf, hregsf,
    (MemExcept.of_mem_eq hm4_s _).trans (hmemf.mono fun addr h => by simpa using h),
    fun i j hi hj => hMUf i j (by omega) hi hj, hx6f,
    hx29f.trans ((hkeep4 .x29 (by decide) (by decide)).trans hx29), hx30f⟩

/-! ## Section 6: Local Setup & Call `2085` (`3958..3974 → 2085`) -/

/-- Writes `T_ONE_loc = 1` at `tb + 1280` (`slot 20` of `EnumLocLayout`), switches `FPRegsLoc`,
and executes `JAL x1, lbl_fp_enum_block128` (`3958..3974 → 2085`). -/
private theorem run_wrap_loc_setup_call {regions : MemoryRegions} {k inL outL q : Nat}
    (elay : EnumLayout regions k inL outL) (locSave : Nat)
    (hq1 : 1 ≤ q) (hqN : q ≤ FP_MAX_Q)
    (hloc_gt : elay.tb + 21 * (8 * FP_ENUM_L_W) ≤ locSave + 64)
    (hloc_ok : BufOk regions locSave fpEnumLocExtraWords true)
    (hloc_lt : locSave + 8 * fpEnumLocExtraWords < 2 ^ 64) {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 3968))
    (hregs : FPRegs elay.toFPLayout s)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 q)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (locSave + 64))
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 (locSave + 64 + FP_MAX_Q * (8 * FP_ENUM_L_W))) :
    let eloc := mkEnumLocLayout elay locSave hq1 hqN hloc_gt hloc_ok hloc_lt
    ∃ sf : State, GuardedRunsLe regions s sf 20 20 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_enum_block128) ∧
      FPRegsLoc eloc sf ∧
      MemExcept s sf (fun addr => InRange addr (eloc.slot 20) (eloc.slot 20 + 8 * FP_ENUM_L_W)) ∧
      getS sf (eloc.slot 20) FP_ENUM_L_W = 1 ∧
      sf.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 3985) ∧
      sf.getReg .x10 = BitVec.ofNat 64 0 ∧
      sf.getReg .x11 = BitVec.ofNat 64 q := by
  intro eloc
  have hs20 := eloc.slot_ok (idx := 20) (w := 1) (by decide)
  have hlt20 := hs20.lt_pow64
  have hw0 := hs20.word (show 0 < FP_ENUM_L_W by decide)
  have hw1 := hs20.word (show 1 < FP_ENUM_L_W by decide)
  have hw2 := hs20.word (show 2 < FP_ENUM_L_W by decide)
  have hw3 := hs20.word (show 3 < FP_ENUM_L_W by decide)
  have hw4 := hs20.word (show 4 < FP_ENUM_L_W by decide)
  have hw5 := hs20.word (show 5 < FP_ENUM_L_W by decide)
  have hw6 := hs20.word (show 6 < FP_ENUM_L_W by decide)
  have hw7 := hs20.word (show 7 < FP_ENUM_L_W by decide)
  have hs20_eq : eloc.slot 20 = elay.tb + 1280 := by
    simp [eloc, mkEnumLocLayout, EnumLocLayout.slot, FP_ENUM_L_W]
  -- 3958..3966: T_ONE_loc = 1 at tb + 1280..1336
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_li_nat_ex (regions := regions) (idx := 3968) (rd := .x5) (rd_nat := 1)
    (by decide) hpc dec_3968 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (idx := 3969) (addr := eloc.slot 20 + 0)
    (by decide) hpc1 dec_3969 (by rw [(hr1 .x22 (by decide)).trans hregs.hx22,
      show (1280 : BitVec 12) = BitVec.ofNat 12 1280 from rfl, bv64_add_sext12_nat (by decide), hs20_eq]) hw0.1 hw0.2.1 hw0.2.2
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (regions := regions) (idx := 3970) (addr := eloc.slot 20 + 8)
    (by decide) hpc2 dec_3970 (by rw [(hr2 .x22).trans ((hr1 .x22 (by decide)).trans hregs.hx22),
      show (1288 : BitVec 12) = BitVec.ofNat 12 1288 from rfl, bv64_add_sext12_nat (by decide), hs20_eq]) hw1.1 hw1.2.1 hw1.2.2
  obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (idx := 3971) (addr := eloc.slot 20 + 16)
    (by decide) hpc3 dec_3971 (by rw [(hr3 .x22).trans ((hr2 .x22).trans ((hr1 .x22 (by decide)).trans hregs.hx22)),
      show (1296 : BitVec 12) = BitVec.ofNat 12 1296 from rfl, bv64_add_sext12_nat (by decide), hs20_eq]) hw2.1 hw2.2.1 hw2.2.2
  obtain ⟨s5, r5, hpc5, hwr5, hfr5, hr5⟩ := step_sd_ex (regions := regions) (idx := 3972) (addr := eloc.slot 20 + 24)
    (by decide) hpc4 dec_3972 (by rw [(hr4 .x22).trans ((hr3 .x22).trans ((hr2 .x22).trans ((hr1 .x22 (by decide)).trans hregs.hx22))),
      show (1304 : BitVec 12) = BitVec.ofNat 12 1304 from rfl, bv64_add_sext12_nat (by decide), hs20_eq]) hw3.1 hw3.2.1 hw3.2.2
  obtain ⟨s6, r6, hpc6, hwr6, hfr6, hr6⟩ := step_sd_ex (regions := regions) (idx := 3973) (addr := eloc.slot 20 + 32)
    (by decide) hpc5 dec_3973 (by rw [(hr5 .x22).trans ((hr4 .x22).trans ((hr3 .x22).trans ((hr2 .x22).trans ((hr1 .x22 (by decide)).trans hregs.hx22)))),
      show (1312 : BitVec 12) = BitVec.ofNat 12 1312 from rfl, bv64_add_sext12_nat (by decide), hs20_eq]) hw4.1 hw4.2.1 hw4.2.2
  obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (regions := regions) (idx := 3974) (addr := eloc.slot 20 + 40)
    (by decide) hpc6 dec_3974 (by rw [(hr6 .x22).trans ((hr5 .x22).trans ((hr4 .x22).trans ((hr3 .x22).trans ((hr2 .x22).trans ((hr1 .x22 (by decide)).trans hregs.hx22))))),
      show (1320 : BitVec 12) = BitVec.ofNat 12 1320 from rfl, bv64_add_sext12_nat (by decide), hs20_eq]) hw5.1 hw5.2.1 hw5.2.2
  obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ := step_sd_ex (regions := regions) (idx := 3975) (addr := eloc.slot 20 + 48)
    (by decide) hpc7 dec_3975 (by rw [(hr7 .x22).trans ((hr6 .x22).trans ((hr5 .x22).trans ((hr4 .x22).trans ((hr3 .x22).trans ((hr2 .x22).trans ((hr1 .x22 (by decide)).trans hregs.hx22)))))),
      show (1328 : BitVec 12) = BitVec.ofNat 12 1328 from rfl, bv64_add_sext12_nat (by decide), hs20_eq]) hw6.1 hw6.2.1 hw6.2.2
  obtain ⟨s9, r9, hpc9, hwr9, hfr9, hr9⟩ := step_sd_ex (regions := regions) (idx := 3976) (addr := eloc.slot 20 + 56)
    (by decide) hpc8 dec_3976 (by rw [(hr8 .x22).trans ((hr7 .x22).trans ((hr6 .x22).trans ((hr5 .x22).trans ((hr4 .x22).trans ((hr3 .x22).trans ((hr2 .x22).trans ((hr1 .x22 (by decide)).trans hregs.hx22))))))),
      show (1336 : BitVec 12) = BitVec.ofNat 12 1336 from rfl, bv64_add_sext12_nat (by decide), hs20_eq]) hw7.1 hw7.2.1 hw7.2.2
  have hkeep9 : ∀ reg, reg ≠ .x5 → s9.getReg reg = s.getReg reg := fun reg h5 =>
    (hr9 reg).trans ((hr8 reg).trans ((hr7 reg).trans ((hr6 reg).trans ((hr5 reg).trans
      ((hr4 reg).trans ((hr3 reg).trans ((hr2 reg).trans (hr1 reg h5))))))))
  -- 3967..3974: switch FPRegsLoc and JAL x1, 2085
  obtain ⟨s10, r10, hpc10, hm10, hx8_10, hr10⟩ := step_add_nat_ex (regions := regions) (idx := 3977)
    (by decide) hpc9 dec_3977 ((hkeep9 .x6 (by decide)).trans hx6) (by rw [getReg_x0]) (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx9_11, hr11⟩ := step_li_nat_ex (regions := regions) (idx := 3978) (rd := .x9) (rd_nat := 8)
    (by decide) hpc10 dec_3978 (by decide) (by decide) (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx18_12, hr12⟩ := step_li_nat_ex (regions := regions) (idx := 3979) (rd := .x18) (rd_nat := 64)
    (by decide) hpc11 dec_3979 (by decide) (by decide) (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx23_13, hr13⟩ := step_add_nat_ex (regions := regions) (idx := 3980)
    (by decide) hpc12 dec_3980 ((hr12 .x29 (by decide)).trans ((hr11 .x29 (by decide)).trans
      ((hr10 .x29 (by decide)).trans ((hkeep9 .x29 (by decide)).trans hx29)))) (by rw [getReg_x0]) (by decide)
  obtain ⟨s14, r14, hpc14, hm14, hx26_14, hr14⟩ := step_add_nat_ex (regions := regions) (idx := 3981)
    (by decide) hpc13 dec_3981 ((hr13 .x30 (by decide)).trans ((hr12 .x30 (by decide)).trans
      ((hr11 .x30 (by decide)).trans ((hr10 .x30 (by decide)).trans ((hkeep9 .x30 (by decide)).trans hx30))))) (by rw [getReg_x0]) (by decide)
  obtain ⟨s15, r15, hpc15, hm15, hx10_15, hr15⟩ := step_li_nat_ex (regions := regions) (idx := 3982) (rd := .x10) (rd_nat := 0)
    (by decide) hpc14 dec_3982 (by decide) (by decide) (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx11_16, hr16⟩ := step_add_nat_ex (regions := regions) (idx := 3983)
    (by decide) hpc15 dec_3983 ((hr15 .x6 (by decide)).trans ((hr14 .x6 (by decide)).trans ((hr13 .x6 (by decide)).trans
      ((hr12 .x6 (by decide)).trans ((hr11 .x6 (by decide)).trans ((hr10 .x6 (by decide)).trans ((hkeep9 .x6 (by decide)).trans hx6)))))))
    (by rw [getReg_x0]) (by decide)
  obtain ⟨s17, r17, hpc17, hm17, hx1_17, hr17⟩ := step_jal_ex (regions := regions) (idx := 3984) (target := lbl_fp_enum_block128)
    (by decide) hpc16 dec_3984
    (pc_jal_bwd (idx := 3984) (off := 2089556) (target := lbl_fp_enum_block128) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm17_9 : s17.mem = s9.mem :=
    hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans hm10))))))
  have hmem17 : MemExcept s s17 (fun addr => InRange addr (eloc.slot 20) (eloc.slot 20 + 8 * FP_ENUM_L_W)) :=
    fun addr ha hnot => by
      unfold InRange at hnot; unfold FP_ENUM_L_W at hnot
      rw [rdW_of_mem_eq hm17_9, hfr9 addr ha (by omega), hfr8 addr ha (by omega), hfr7 addr ha (by omega),
          hfr6 addr ha (by omega), hfr5 addr ha (by omega), hfr4 addr ha (by omega),
          hfr3 addr ha (by omega), hfr2 addr ha (by omega), rdW_of_mem_eq hm1]
  have hlt_off : ∀ off < 64, eloc.slot 20 + off < 2 ^ 64 := fun off hoff => by unfold FP_ENUM_L_W at hlt20; omega
  have hU1 : getU s17 (eloc.slot 20) FP_ENUM_L_W = 1 := by
    unfold getU FP_ENUM_L_W
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have h0 : rdW s17 (eloc.slot 20 + 8 * 0) = 1#64 := by
      rw [rdW_of_mem_eq hm17_9, hfr9 _ (hlt_off 0 (by decide)) (by omega), hfr8 _ (hlt_off 0 (by decide)) (by omega),
          hfr7 _ (hlt_off 0 (by decide)) (by omega), hfr6 _ (hlt_off 0 (by decide)) (by omega),
          hfr5 _ (hlt_off 0 (by decide)) (by omega), hfr4 _ (hlt_off 0 (by decide)) (by omega),
          hfr3 _ (hlt_off 0 (by decide)) (by omega), show eloc.slot 20 + 8 * 0 = eloc.slot 20 + 0 by omega, hwr2, hx5_1]
    have h1 : rdW s17 (eloc.slot 20 + 8 * 1) = 0#64 := by
      rw [rdW_of_mem_eq hm17_9, hfr9 _ (hlt_off 8 (by decide)) (by omega), hfr8 _ (hlt_off 8 (by decide)) (by omega),
          hfr7 _ (hlt_off 8 (by decide)) (by omega), hfr6 _ (hlt_off 8 (by decide)) (by omega),
          hfr5 _ (hlt_off 8 (by decide)) (by omega), hfr4 _ (hlt_off 8 (by decide)) (by omega), hwr3, getReg_x0]
    have h2 : rdW s17 (eloc.slot 20 + 8 * 2) = 0#64 := by
      rw [rdW_of_mem_eq hm17_9, hfr9 _ (hlt_off 16 (by decide)) (by omega), hfr8 _ (hlt_off 16 (by decide)) (by omega),
          hfr7 _ (hlt_off 16 (by decide)) (by omega), hfr6 _ (hlt_off 16 (by decide)) (by omega),
          hfr5 _ (hlt_off 16 (by decide)) (by omega), hwr4, getReg_x0]
    have h3 : rdW s17 (eloc.slot 20 + 8 * 3) = 0#64 := by
      rw [rdW_of_mem_eq hm17_9, hfr9 _ (hlt_off 24 (by decide)) (by omega), hfr8 _ (hlt_off 24 (by decide)) (by omega),
          hfr7 _ (hlt_off 24 (by decide)) (by omega), hfr6 _ (hlt_off 24 (by decide)) (by omega), hwr5, getReg_x0]
    have h4 : rdW s17 (eloc.slot 20 + 8 * 4) = 0#64 := by
      rw [rdW_of_mem_eq hm17_9, hfr9 _ (hlt_off 32 (by decide)) (by omega), hfr8 _ (hlt_off 32 (by decide)) (by omega),
          hfr7 _ (hlt_off 32 (by decide)) (by omega), hwr6, getReg_x0]
    have h5 : rdW s17 (eloc.slot 20 + 8 * 5) = 0#64 := by
      rw [rdW_of_mem_eq hm17_9, hfr9 _ (hlt_off 40 (by decide)) (by omega), hfr8 _ (hlt_off 40 (by decide)) (by omega),
          hwr7, getReg_x0]
    have h6 : rdW s17 (eloc.slot 20 + 8 * 6) = 0#64 := by
      rw [rdW_of_mem_eq hm17_9, hfr9 _ (hlt_off 48 (by decide)) (by omega), hwr8, getReg_x0]
    have h7 : rdW s17 (eloc.slot 20 + 8 * 7) = 0#64 := by
      rw [rdW_of_mem_eq hm17_9, hwr9, getReg_x0]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]; simp
  have hS1 : getS s17 (eloc.slot 20) FP_ENUM_L_W = 1 := by
    rw [getS_eq_getU_of_lt (by rw [hU1]; exact Nat.one_lt_pow (by decide) (by decide)), hU1]; rfl
  have hkeep_sb : ∀ reg, reg ∈ ([.x19, .x20, .x21, .x22, .x24, .x25, .x27] : List Reg) → s17.getReg reg = s.getReg reg := fun reg hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    have hne : reg ≠ .x1 ∧ reg ≠ .x5 ∧ reg ≠ .x8 ∧ reg ≠ .x9 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧
        reg ≠ .x18 ∧ reg ≠ .x23 ∧ reg ≠ .x26 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hr17 reg hne.1).trans ((hr16 reg hne.2.2.2.2.2.1).trans ((hr15 reg hne.2.2.2.2.1).trans
      ((hr14 reg hne.2.2.2.2.2.2.2.2).trans ((hr13 reg hne.2.2.2.2.2.2.2.1).trans
        ((hr12 reg hne.2.2.2.2.2.2.1).trans ((hr11 reg hne.2.2.2.1).trans
          ((hr10 reg hne.2.2.1).trans (hkeep9 reg hne.2.1))))))))
  have hrun_a : GuardedRunsLe regions s s6 6 6 :=
    (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)
  have hrun_b : GuardedRunsLe regions s6 s12 6 6 :=
    (((((GuardedRunsLe.of_exact r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo
      (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)
  have hrun_c : GuardedRunsLe regions s12 s17 5 5 :=
    ((((GuardedRunsLe.of_exact r13).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo
      (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)
  refine ⟨s17, ((hrun_a.thenDo hrun_b).thenDo hrun_c).mono (by decide) (by decide), hpc17,
    { hx8 := (hr17 .x8 (by decide)).trans ((hr16 .x8 (by decide)).trans ((hr15 .x8 (by decide)).trans
        ((hr14 .x8 (by decide)).trans ((hr13 .x8 (by decide)).trans ((hr12 .x8 (by decide)).trans
          ((hr11 .x8 (by decide)).trans (by simpa using hx8_10)))))))
      hx9 := (hr17 .x9 (by decide)).trans ((hr16 .x9 (by decide)).trans ((hr15 .x9 (by decide)).trans
        ((hr14 .x9 (by decide)).trans ((hr13 .x9 (by decide)).trans ((hr12 .x9 (by decide)).trans hx9_11)))))
      hx18 := (hr17 .x18 (by decide)).trans ((hr16 .x18 (by decide)).trans ((hr15 .x18 (by decide)).trans
        ((hr14 .x18 (by decide)).trans ((hr13 .x18 (by decide)).trans hx18_12))))
      hx19 := (hkeep_sb .x19 (by simp)).trans hregs.hx19
      hx20 := (hkeep_sb .x20 (by simp)).trans hregs.hx20
      hx21 := (hkeep_sb .x21 (by simp)).trans hregs.hx21
      hx22 := (hkeep_sb .x22 (by simp)).trans hregs.hx22
      hx23 := (hr17 .x23 (by decide)).trans ((hr16 .x23 (by decide)).trans ((hr15 .x23 (by decide)).trans
        ((hr14 .x23 (by decide)).trans (by simpa [eloc, mkEnumLocLayout] using hx23_13))))
      hx24 := (hkeep_sb .x24 (by simp)).trans hregs.hx24
      hx25 := (hkeep_sb .x25 (by simp)).trans hregs.hx25
      hx26 := (hr17 .x26 (by decide)).trans ((hr16 .x26 (by decide)).trans ((hr15 .x26 (by decide)).trans
        (by simpa [eloc, mkEnumLocLayout] using hx26_14)))
      hx27 := (hkeep_sb .x27 (by simp)).trans hregs.hx27 },
    hmem17, hS1, hx1_17,
    (hr17 .x10 (by decide)).trans ((hr16 .x10 (by decide)).trans hx10_15),
    (hr17 .x11 (by decide)).trans (by simpa using hx11_16)⟩

/-! ## Section 7: Epilogue — Unpack `bestX` & `bestRem`, Restore Globals (`3975..4031 → ret`) -/

/-- Copy `2 * q` words of `bestX` from `src` (`x30`) to `dst` (`x12`) (`3989..3996 → 3997`). -/
private theorem run_wrap_loc_copy_bx {regions : MemoryRegions} {src dst q : Nat}
    (hsrc : BufOk regions src (2 * q) false) (hdst : BufOk regions dst (2 * q) true)
    (hdisj : dst + 8 * (2 * q) ≤ src) (hqN : q ≤ FP_MAX_Q) :
    ∀ rem i : Nat, i + rem = 2 * q → ∀ s : State,
      s.pc = BitVec.ofNat 64 (4096 + 4 * 3999) →
      s.getReg .x12 = BitVec.ofNat 64 dst →
      s.getReg .x13 = BitVec.ofNat 64 (2 * q) →
      s.getReg .x14 = BitVec.ofNat 64 i →
      s.getReg .x30 = BitVec.ofNat 64 src →
      ∃ sf : State, GuardedRunsLe regions s sf (8 * rem + 2) (8 * rem + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 4007) ∧
        MemExcept s sf (fun addr => InRange addr (dst + 8 * i) (dst + 8 * (2 * q))) ∧
        (∀ w, i ≤ w → w < 2 * q → rdW sf (dst + 8 * w) = rdW s (src + 8 * w)) ∧
        (∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x14 → reg ≠ .x15 → sf.getReg reg = s.getReg reg) := by
  intro rem
  induction rem with
  | zero =>
    intro i hi s hpc hx12 hx13 hx14 hx30
    have hbge : ¬ BitVec.slt (s.getReg .x14) (s.getReg .x13) := by
      rw [hx14, hx13, bv64_slt_of_nat_lt63_sd (by unfold FP_MAX_Q at hqN; omega)
        (by unfold FP_MAX_Q at hqN; omega)]; omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_bge_ex (regions := regions) (idx := 3999) (target := 4007)
      (by decide) hpc dec_3999 (Or.inl ⟨hbge, pc_branch_fwd (idx := 3999) (off := 32) (target := 4007) (by decide) (by decide)⟩)
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by decide) (by decide), hpc1, MemExcept.of_mem_eq hm1 _,
      fun w hw1 hw2 => by omega, fun reg _ _ _ _ => hr1 reg⟩
  | succ m ih =>
    intro i hi s hpc hx12 hx13 hx14 hx30
    have hi_lt : i < 2 * q := by omega
    have hsw := hsrc.word hi_lt; have hdw := hdst.word hi_lt
    have hslt : BitVec.slt (s.getReg .x14) (s.getReg .x13) = true := by
      rw [hx14, hx13, bv64_slt_of_nat_lt63_sd (by unfold FP_MAX_Q at hqN; omega)
        (by unfold FP_MAX_Q at hqN; omega)]; omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_bge_ex (regions := regions) (idx := 3999) (target := 4000)
      (by decide) hpc dec_3999 (Or.inr ⟨hslt, rfl⟩)
    obtain ⟨s2, r2, hpc2, hm2, hx15_2, hr2⟩ := step_slli3_nat_ex (regions := regions) (idx := 4000)
      (by decide) hpc1 dec_4000 ((hr1 .x14).trans hx14) (by unfold FP_MAX_Q at hqN; omega) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx10_3, hr3⟩ := step_add_nat_ex (regions := regions) (idx := 4001)
      (by decide) hpc2 dec_4001 ((hr2 .x30 (by decide)).trans ((hr1 .x30).trans hx30)) hx15_2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx11_4, hr4⟩ := step_ld_ex (regions := regions) (idx := 4002) (addr := src + 8 * i)
      (by decide) hpc3 dec_4002 (by rw [hx10_3, sext12_zero, BitVec.add_zero]) hsw.1 hsw.2.1 hsw.2.2 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_add_nat_ex (regions := regions) (idx := 4003)
      (by decide) hpc4 dec_4003 ((hr4 .x12 (by decide)).trans ((hr3 .x12 (by decide)).trans ((hr2 .x12 (by decide)).trans ((hr1 .x12).trans hx12))))
      ((hr4 .x15 (by decide)).trans ((hr3 .x15 (by decide)).trans hx15_2)) (by decide)
    obtain ⟨s6, r6, hpc6, hwr6, hfr6, hr6⟩ := step_sd_ex (regions := regions) (idx := 4004) (addr := dst + 8 * i)
      (by decide) hpc5 dec_4004 (by rw [hx10_5, sext12_zero, BitVec.add_zero]) hdw.1 hdw.2.1 hdw.2.2
    obtain ⟨s7, r7, hpc7, hm7, hx14_7, hr7⟩ := step_addi_nat_ex (regions := regions) (idx := 4005) (rd := .x14) (off := 1)
      (by decide) hpc6 dec_4005 ((hr6 .x14).trans ((hr5 .x14 (by decide)).trans ((hr4 .x14 (by decide)).trans
        ((hr3 .x14 (by decide)).trans ((hr2 .x14 (by decide)).trans ((hr1 .x14).trans hx14)))))) (by decide) (by decide) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_j_ex (regions := regions) (idx := 4006) (target := 3999)
      (by decide) hpc7 dec_4006 (pc_jal_bwd (idx := 4006) (off := 2097124) (target := 3999) (by decide) (by decide) (by decide) (by decide))
    have hkeep8 : ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x14 → reg ≠ .x15 → s8.getReg reg = s.getReg reg :=
      fun reg h10 h11 h14 h15 =>
        (hr8 reg).trans ((hr7 reg h14).trans ((hr6 reg).trans ((hr5 reg h10).trans
          ((hr4 reg h11).trans ((hr3 reg h10).trans ((hr2 reg h15).trans (hr1 reg)))))))
    have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hmem8_s : MemExcept s s8 (fun addr => addr = dst + 8 * i) := fun addr ha hne => by
      rw [rdW_of_mem_eq (hm8.trans hm7), hfr6 addr ha hne, rdW_of_mem_eq hm5_s]
    have hwr8 : rdW s8 (dst + 8 * i) = rdW s (src + 8 * i) := by
      rw [rdW_of_mem_eq (hm8.trans hm7), hwr6, hr5 .x11 (by decide), hx11_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1))]
    obtain ⟨sf, rf, hpcf, hmemf, hcp, hrf⟩ := ih (i + 1) (by omega) s8 hpc8
      ((hkeep8 .x12 (by decide) (by decide) (by decide) (by decide)).trans hx12)
      ((hkeep8 .x13 (by decide) (by decide) (by decide) (by decide)).trans hx13)
      ((hr8 .x14).trans hx14_7)
      ((hkeep8 .x30 (by decide) (by decide) (by decide) (by decide)).trans hx30)
    have hrun_step : GuardedRunsLe regions s s8 8 8 :=
      (((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
        (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)
    refine ⟨sf, (hrun_step.thenDo rf).mono (by omega) (by omega), hpcf,
      (hmem8_s.mono fun addr h => by subst h; unfold InRange; omega).trans
        (hmemf.mono fun addr h => by unfold InRange at h ⊢; omega),
      fun w hw1 hw2 => ?_,
      fun reg h10 h11 h14 h15 => (hrf reg h10 h11 h14 h15).trans (hkeep8 reg h10 h11 h14 h15)⟩
    by_cases heq : w = i
    · subst heq
      rw [hmemf (dst + 8 * w) (by have := hdst.lt_pow64; omega) (fun h => by unfold InRange at h; omega), hwr8]
    · rw [hcp w (by omega) hw2, hmem8_s _ (by have := hsrc.lt_pow64; omega) (by omega)]

/-- Zero `94` words at `dst` (`x12`) (`4004..4009 → 4010`). -/
private theorem run_wrap_loc_zero_br {regions : MemoryRegions} {dst : Nat}
    (hdst : BufOk regions dst FP_L_W true) :
    ∀ rem i : Nat, i + rem = FP_L_W → ∀ s : State,
      s.pc = BitVec.ofNat 64 (4096 + 4 * 4014) →
      s.getReg .x12 = BitVec.ofNat 64 dst →
      s.getReg .x13 = BitVec.ofNat 64 FP_L_W →
      s.getReg .x14 = BitVec.ofNat 64 i →
      ∃ sf : State, GuardedRunsLe regions s sf (6 * rem + 2) (6 * rem + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 4020) ∧
        MemExcept s sf (fun addr => InRange addr (dst + 8 * i) (dst + 8 * FP_L_W)) ∧
        (∀ w, i ≤ w → w < FP_L_W → rdW sf (dst + 8 * w) = 0#64) ∧
        (∀ reg, reg ≠ .x10 → reg ≠ .x14 → reg ≠ .x15 → sf.getReg reg = s.getReg reg) := by
  intro rem
  induction rem with
  | zero =>
    intro i hi s hpc hx12 hx13 hx14
    have hbge : ¬ BitVec.slt (s.getReg .x14) (s.getReg .x13) := by
      rw [hx14, hx13, bv64_slt_of_nat_lt63_sd (by unfold FP_L_W at hi; omega) (by decide)]
      unfold FP_L_W at hi ⊢; omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_bge_ex (regions := regions) (idx := 4014) (target := 4020)
      (by decide) hpc dec_4014 (Or.inl ⟨hbge, pc_branch_fwd (idx := 4014) (off := 24) (target := 4020) (by decide) (by decide)⟩)
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by decide) (by decide), hpc1, MemExcept.of_mem_eq hm1 _,
      fun w hw1 hw2 => by omega, fun reg _ _ _ => hr1 reg⟩
  | succ m ih =>
    intro i hi s hpc hx12 hx13 hx14
    have hi_lt : i < FP_L_W := by omega
    have hdw := hdst.word hi_lt
    have hslt : BitVec.slt (s.getReg .x14) (s.getReg .x13) = true := by
      rw [hx14, hx13, bv64_slt_of_nat_lt63_sd (by unfold FP_L_W at hi_lt; omega) (by decide)]; omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_bge_ex (regions := regions) (idx := 4014) (target := 4015)
      (by decide) hpc dec_4014 (Or.inr ⟨hslt, rfl⟩)
    obtain ⟨s2, r2, hpc2, hm2, hx15_2, hr2⟩ := step_slli3_nat_ex (regions := regions) (idx := 4015)
      (by decide) hpc1 dec_4015 ((hr1 .x14).trans hx14) (by unfold FP_L_W at hi_lt; omega) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx10_3, hr3⟩ := step_add_nat_ex (regions := regions) (idx := 4016)
      (by decide) hpc2 dec_4016 ((hr2 .x12 (by decide)).trans ((hr1 .x12).trans hx12)) hx15_2 (by decide)
    obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (idx := 4017) (addr := dst + 8 * i)
      (by decide) hpc3 dec_4017 (by rw [hx10_3, sext12_zero, BitVec.add_zero]) hdw.1 hdw.2.1 hdw.2.2
    obtain ⟨s5, r5, hpc5, hm5, hx14_5, hr5⟩ := step_addi_nat_ex (regions := regions) (idx := 4018) (rd := .x14) (off := 1)
      (by decide) hpc4 dec_4018 ((hr4 .x14).trans ((hr3 .x14 (by decide)).trans ((hr2 .x14 (by decide)).trans ((hr1 .x14).trans hx14))))
      (by decide) (by decide) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_j_ex (regions := regions) (idx := 4019) (target := 4014)
      (by decide) hpc5 dec_4019 (pc_jal_bwd (idx := 4019) (off := 2097132) (target := 4014) (by decide) (by decide) (by decide) (by decide))
    have hkeep6 : ∀ reg, reg ≠ .x10 → reg ≠ .x14 → reg ≠ .x15 → s6.getReg reg = s.getReg reg :=
      fun reg h10 h14 h15 => (hr6 reg).trans ((hr5 reg h14).trans ((hr4 reg).trans ((hr3 reg h10).trans ((hr2 reg h15).trans (hr1 reg)))))
    have hmem6_s : MemExcept s s6 (fun addr => addr = dst + 8 * i) := fun addr ha hne => by
      rw [rdW_of_mem_eq (hm6.trans hm5), hfr4 addr ha hne, rdW_of_mem_eq (hm3.trans (hm2.trans hm1))]
    have hwr6 : rdW s6 (dst + 8 * i) = 0#64 := by
      rw [rdW_of_mem_eq (hm6.trans hm5), hwr4, getReg_x0]
    obtain ⟨sf, rf, hpcf, hmemf, hz, hrf⟩ := ih (i + 1) (by omega) s6 hpc6
      ((hkeep6 .x12 (by decide) (by decide) (by decide)).trans hx12)
      ((hkeep6 .x13 (by decide) (by decide) (by decide)).trans hx13)
      ((hr6 .x14).trans hx14_5)
    have hrun_step : GuardedRunsLe regions s s6 6 6 :=
      (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)
    refine ⟨sf, (hrun_step.thenDo rf).mono (by omega) (by omega), hpcf,
      (hmem6_s.mono fun addr h => by subst h; unfold InRange; omega).trans
        (hmemf.mono fun addr h => by unfold InRange at h ⊢; omega),
      fun w hw1 hw2 => ?_,
      fun reg h10 h14 h15 => (hrf reg h10 h14 h15).trans (hkeep6 reg h10 h14 h15)⟩
    by_cases heq : w = i
    · subst heq
      rw [hmemf (dst + 8 * w) (by have := hdst.lt_pow64; omega) (fun h => by unfold InRange at h; omega), hwr6]
    · exact hz w (by omega) hw2

/-- Copy `8` words from `src` (`x31`) into `dst[sh_D + j]` for `sh_D + j < 94` (`4011..4023 → 4024`). -/
private theorem run_wrap_loc_copy_br {regions : MemoryRegions} {src dst sh_D : Nat}
    (hsrc : BufOk regions src FP_ENUM_L_W false) (hdst : BufOk regions dst FP_L_W true)
    (hdisj : dst + 8 * FP_L_W ≤ src) (hsh : sh_D ≤ 89) :
    ∀ rem j : Nat, j + rem = FP_ENUM_L_W → ∀ s : State,
      s.pc = BitVec.ofNat 64 (4096 + 4 * 4021) →
      s.getReg .x12 = BitVec.ofNat 64 dst →
      s.getReg .x14 = BitVec.ofNat 64 j →
      s.getReg .x28 = BitVec.ofNat 64 sh_D →
      s.getReg .x31 = BitVec.ofNat 64 src →
      ∃ sf : State, GuardedRunsLe regions s sf (13 * rem + 3) (13 * rem + 3) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 4034) ∧
        MemExcept s sf (fun addr => InRange addr (dst + 8 * (sh_D + j)) (dst + 8 * (sh_D + FP_ENUM_L_W))) ∧
        (∀ t, j ≤ t → t < FP_ENUM_L_W → sh_D + t < FP_L_W →
          rdW sf (dst + 8 * (sh_D + t)) = rdW s (src + 8 * t)) ∧
        (∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → sf.getReg reg = s.getReg reg) := by
  intro rem
  induction rem with
  | zero =>
    intro j hj s hpc hx12 hx14 hx28 hx31
    obtain ⟨s1, r1, hpc1, hm1, hx13_1, hr1⟩ := step_li_nat_ex (regions := regions) (idx := 4021) (rd := .x13) (rd_nat := 8)
      (by decide) hpc dec_4021 (by decide) (by decide) (by decide)
    have hbge : ¬ BitVec.slt (s1.getReg .x14) (s1.getReg .x13) := by
      rw [hr1 .x14 (by decide), hx14, hx13_1, bv64_slt_of_nat_lt63_sd (by unfold FP_ENUM_L_W at hj; omega) (by decide)]
      unfold FP_ENUM_L_W at hj; omega
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (regions := regions) (idx := 4022) (target := 4034)
      (by decide) hpc1 dec_4022 (Or.inl ⟨hbge, pc_branch_fwd (idx := 4022) (off := 48) (target := 4034) (by decide) (by decide)⟩)
    refine ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by decide) (by decide),
      hpc2, MemExcept.of_mem_eq (hm2.trans hm1) _, fun t ht1 ht2 _ => by omega,
      fun reg _ _ h13 _ _ => (hr2 reg).trans (hr1 reg h13)⟩
  | succ m ih =>
    intro j hj s hpc hx12 hx14 hx28 hx31
    have hj_lt : j < FP_ENUM_L_W := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx13_1, hr1⟩ := step_li_nat_ex (regions := regions) (idx := 4021) (rd := .x13) (rd_nat := 8)
      (by decide) hpc dec_4021 (by decide) (by decide) (by decide)
    have hslt8 : BitVec.slt (s1.getReg .x14) (s1.getReg .x13) = true := by
      rw [hr1 .x14 (by decide), hx14, hx13_1, bv64_slt_of_nat_lt63_sd (by unfold FP_ENUM_L_W at hj_lt; omega) (by decide)]
      unfold FP_ENUM_L_W at hj_lt; omega
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (regions := regions) (idx := 4022) (target := 4023)
      (by decide) hpc1 dec_4022 (Or.inr ⟨hslt8, rfl⟩)
    obtain ⟨s3, r3, hpc3, hm3, hx15_3, hr3⟩ := step_add_nat_ex (regions := regions) (idx := 4023)
      (by decide) hpc2 dec_4023 ((hr2 .x28).trans ((hr1 .x28 (by decide)).trans hx28))
      ((hr2 .x14).trans ((hr1 .x14 (by decide)).trans hx14)) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx13_4, hr4⟩ := step_li_nat_ex (regions := regions) (idx := 4024) (rd := .x13) (rd_nat := 94)
      (by decide) hpc3 dec_4024 (by decide) (by decide) (by decide)
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hrun4 : GuardedRunsLe regions s s4 4 4 :=
      (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)
    have hkeep4 : ∀ reg, reg ≠ .x13 → reg ≠ .x15 → s4.getReg reg = s.getReg reg := fun reg h13 h15 =>
      (hr4 reg h13).trans ((hr3 reg h15).trans ((hr2 reg).trans (hr1 reg h13)))
    by_cases hlt94 : sh_D + j < FP_L_W
    · have hsw := hsrc.word hj_lt; have hdw := hdst.word hlt94
      have hslt94 : BitVec.slt (s4.getReg .x15) (s4.getReg .x13) = true := by
        rw [hr4 .x15 (by decide), hx15_3, hx13_4, bv64_slt_of_nat_lt63_sd (by unfold FP_ENUM_L_W at hj_lt; omega) (by decide)]
        unfold FP_L_W at hlt94; omega
      obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_bge_ex (regions := regions) (idx := 4025) (target := 4026)
        (by decide) hpc4 dec_4025 (Or.inr ⟨hslt94, rfl⟩)
      obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_slli3_nat_ex (regions := regions) (idx := 4026)
        (by decide) hpc5 dec_4026 ((hr5 .x14).trans ((hkeep4 .x14 (by decide) (by decide)).trans hx14))
        (by unfold FP_ENUM_L_W at hj_lt; omega) (by decide)
      obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_add_nat_ex (regions := regions) (idx := 4027)
        (by decide) hpc6 dec_4027 ((hr6 .x31 (by decide)).trans ((hr5 .x31).trans ((hkeep4 .x31 (by decide) (by decide)).trans hx31)))
        hx10_6 (by decide)
      obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ := step_ld_ex (regions := regions) (idx := 4028) (addr := src + 8 * j)
        (by decide) hpc7 dec_4028 (by rw [hx10_7, sext12_zero, BitVec.add_zero]) hsw.1 hsw.2.1 hsw.2.2 (by decide)
      obtain ⟨s9, r9, hpc9, hm9, hx15_9, hr9⟩ := step_slli3_nat_ex (regions := regions) (idx := 4029)
        (by decide) hpc8 dec_4029 ((hr8 .x15 (by decide)).trans ((hr7 .x15 (by decide)).trans ((hr6 .x15 (by decide)).trans
          ((hr5 .x15).trans ((hr4 .x15 (by decide)).trans hx15_3))))) (by unfold FP_L_W at hlt94; omega) (by decide)
      obtain ⟨s10, r10, hpc10, hm10, hx15_10, hr10⟩ := step_add_nat_ex (regions := regions) (idx := 4030)
        (by decide) hpc9 dec_4030 ((hr9 .x12 (by decide)).trans ((hr8 .x12 (by decide)).trans ((hr7 .x12 (by decide)).trans
          ((hr6 .x12 (by decide)).trans ((hr5 .x12).trans ((hkeep4 .x12 (by decide) (by decide)).trans hx12)))))) hx15_9 (by decide)
      obtain ⟨s11, r11, hpc11, hwr11, hfr11, hr11⟩ := step_sd_ex (regions := regions) (idx := 4031) (addr := dst + 8 * (sh_D + j))
        (by decide) hpc10 dec_4031 (by rw [hx15_10, sext12_zero, BitVec.add_zero]) hdw.1 hdw.2.1 hdw.2.2
      obtain ⟨s12, r12, hpc12, hm12, hx14_12, hr12⟩ := step_addi_nat_ex (regions := regions) (idx := 4032) (rd := .x14) (off := 1)
        (by decide) hpc11 dec_4032 ((hr11 .x14).trans ((hr10 .x14 (by decide)).trans ((hr9 .x14 (by decide)).trans
          ((hr8 .x14 (by decide)).trans ((hr7 .x14 (by decide)).trans ((hr6 .x14 (by decide)).trans
            ((hr5 .x14).trans ((hkeep4 .x14 (by decide) (by decide)).trans hx14)))))))) (by decide) (by decide) (by decide)
      obtain ⟨s13, r13, hpc13, hm13, hr13⟩ := step_j_ex (regions := regions) (idx := 4033) (target := 4021)
        (by decide) hpc12 dec_4033 (pc_jal_bwd (idx := 4033) (off := 2097104) (target := 4021) (by decide) (by decide) (by decide) (by decide))
      have hkeep13 : ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → s13.getReg reg = s.getReg reg :=
        fun reg h10 h11 h13 h14 h15 =>
          (hr13 reg).trans ((hr12 reg h14).trans ((hr11 reg).trans ((hr10 reg h15).trans ((hr9 reg h15).trans
            ((hr8 reg h11).trans ((hr7 reg h10).trans ((hr6 reg h10).trans ((hr5 reg).trans (hkeep4 reg h13 h15)))))))))
      have hm10_s : s10.mem = s.mem := hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans hm4_s)))))
      have hmem13_s : MemExcept s s13 (fun addr => addr = dst + 8 * (sh_D + j)) := fun addr ha hne => by
        rw [rdW_of_mem_eq (hm13.trans hm12), hfr11 addr ha hne, rdW_of_mem_eq hm10_s]
      have hwr13 : rdW s13 (dst + 8 * (sh_D + j)) = rdW s (src + 8 * j) := by
        rw [rdW_of_mem_eq (hm13.trans hm12), hwr11, hr10 .x11 (by decide), hr9 .x11 (by decide), hx11_8,
            rdW_of_mem_eq (hm7.trans (hm6.trans (hm5.trans hm4_s)))]
      obtain ⟨sf, rf, hpcf, hmemf, hcp, hrf⟩ := ih (j + 1) (by omega) s13 hpc13
        ((hkeep13 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12)
        ((hr13 .x14).trans hx14_12)
        ((hkeep13 .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx28)
        ((hkeep13 .x31 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx31)
      have hrun_a : GuardedRunsLe regions s4 s9 5 5 :=
        ((((GuardedRunsLe.of_exact r5).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
          (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)
      have hrun_b : GuardedRunsLe regions s9 s13 4 4 :=
        (((GuardedRunsLe.of_exact r10).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo
          (GuardedRunsLe.of_exact r13)
      refine ⟨sf, (((hrun4.thenDo hrun_a).thenDo hrun_b).thenDo rf).mono (by omega) (by omega), hpcf,
        (hmem13_s.mono fun addr h => by subst h; unfold InRange; unfold FP_ENUM_L_W at hj_lt ⊢; omega).trans
          (hmemf.mono fun addr h => by unfold InRange at h ⊢; omega),
        fun t ht1 ht2 ht3 => ?_,
        fun reg h10 h11 h13 h14 h15 => (hrf reg h10 h11 h13 h14 h15).trans (hkeep13 reg h10 h11 h13 h14 h15)⟩
      by_cases heq : t = j
      · subst heq
        rw [hmemf (dst + 8 * (sh_D + t)) (by have := hdst.lt_pow64; omega) (fun h => by unfold InRange at h; omega), hwr13]
      · rw [hcp t (by omega) ht2 ht3, hmem13_s _ (by have := hsrc.lt_pow64; omega) (by omega)]
    · have hbge94 : ¬ BitVec.slt (s4.getReg .x15) (s4.getReg .x13) := by
        rw [hr4 .x15 (by decide), hx15_3, hx13_4, bv64_slt_of_nat_lt63_sd (by unfold FP_ENUM_L_W at hj_lt; omega) (by decide)]
        unfold FP_L_W at hlt94; omega
      obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_bge_ex (regions := regions) (idx := 4025) (target := 4034)
        (by decide) hpc4 dec_4025 (Or.inl ⟨hbge94, pc_branch_fwd (idx := 4025) (off := 36) (target := 4034) (by decide) (by decide)⟩)
      refine ⟨s5, (hrun4.thenDo (GuardedRunsLe.of_exact r5)).mono (by omega) (by omega),
        hpc5, MemExcept.of_mem_eq (hm5.trans hm4_s) _, fun t ht1 _ ht3 => by omega,
        fun reg _ _ h13 _ h15 => (hr5 reg).trans (hkeep4 reg h13 h15)⟩

/-- Epilogue (`3975..4031 → ret`): copies `bestX`, unpacks `bestRem << (64 * sh_D)`,
restores `sb + 240 = eb_glob` and global `FPRegs`, and returns to `ret`. -/
private theorem run_wrap_loc_epilogue {regions : MemoryRegions} {k inL outL q sh_D ret : Nat}
    (elay : EnumLayout regions k inL outL) (locSave : Nat)
    (hq1 : 1 ≤ q) (hqN : q ≤ FP_MAX_Q) (hsh : sh_D ≤ 89)
    (hloc_gt : elay.tb + 21 * (8 * FP_ENUM_L_W) ≤ locSave + 64)
    (hloc_ok : BufOk regions locSave fpEnumLocExtraWords true)
    (hloc_lt : locSave + 8 * fpEnumLocExtraWords < 2 ^ 64)
    (heb_disj : elay.enumEnd ≤ locSave) {s : State}
    (hret : ret < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 3985))
    (hregsLoc : FPRegsLoc (mkEnumLocLayout elay locSave hq1 hqN hloc_gt hloc_ok hloc_lt) s)
    (hloc_eb : rdW s (elay.sb + 240) = BitVec.ofNat 64 (mkEnumLocLayout elay locSave hq1 hqN hloc_gt hloc_ok hloc_lt).eb)
    (hloc_bx : rdW s ((mkEnumLocLayout elay locSave hq1 hqN hloc_gt hloc_ok hloc_lt).eb + 72) =
      BitVec.ofNat 64 (mkEnumLocLayout elay locSave hq1 hqN hloc_gt hloc_ok hloc_lt).bestXBase)
    (hloc_br : rdW s ((mkEnumLocLayout elay locSave hq1 hqN hloc_gt hloc_ok hloc_lt).eb + 104) =
      BitVec.ofNat 64 (mkEnumLocLayout elay locSave hq1 hqN hloc_gt hloc_ok hloc_lt).bestRemAddr)
    (hsv0 : rdW s (locSave + 0) = BitVec.ofNat 64 (4096 + 4 * ret))
    (hsv8 : rdW s (locSave + 8) = BitVec.ofNat 64 k)
    (hsv24 : rdW s (locSave + 24) = BitVec.ofNat 64 q)
    (hsv32 : rdW s (locSave + 32) = BitVec.ofNat 64 elay.dBase)
    (hsv40 : rdW s (locSave + 40) = BitVec.ofNat 64 elay.muBase)
    (hsv48 : rdW s (locSave + 48) = BitVec.ofNat 64 sh_D)
    (hsv56 : rdW s (locSave + 56) = BitVec.ofNat 64 elay.eb)
    (hbr_nn : 0 ≤ getS s (mkEnumLocLayout elay locSave hq1 hqN hloc_gt hloc_ok hloc_lt).bestRemAddr FP_ENUM_L_W)
    (hbr_fit : getS s (mkEnumLocLayout elay locSave hq1 hqN hloc_gt hloc_ok hloc_lt).bestRemAddr FP_ENUM_L_W *
      (2 : Int) ^ (64 * sh_D) < (2 : Int) ^ (64 * FP_L_W - 1)) :
    let eloc := mkEnumLocLayout elay locSave hq1 hqN hloc_gt hloc_ok hloc_lt
    ∃ sf : State, GuardedRunsLe regions s sf (16 * q + 800) (16 * q + 800) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr => EnumAllMod elay addr) ∧
      rdW sf (elay.sb + 240) = BitVec.ofNat 64 elay.eb ∧
      rdW sf (elay.eb + 72) = BitVec.ofNat 64 elay.bestXBase ∧
      rdW sf (elay.eb + 104) = BitVec.ofNat 64 elay.bestRemAddr ∧
      (∀ r < q, getS sf (elay.bestXAddr r) 2 = getS s (eloc.bestXAddr r) 2) ∧
      getS sf elay.bestRemAddr FP_L_W = getS s eloc.bestRemAddr FP_ENUM_L_W * (2 : Int) ^ (64 * sh_D) := by
  intro eloc
  have hsave_ok := hloc_ok.sub (off := 0) (n := 8) (by unfold fpEnumLocExtraWords; omega)
  have hsb240 := elay.hdr_ok.word (show 30 < 32 by decide)
  have hsb240r := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have hsb240_eq : elay.sb + 8 * 30 = elay.sb + 240 := by omega
  have heloc_eb_ok := eloc.henum_ok
  have heloc_bxp := heloc_eb_ok.toRead.word (show 9 < fpEnumLocWords by unfold fpEnumLocWords; omega)
  have heloc_brp := heloc_eb_ok.toRead.word (show 13 < fpEnumLocWords by unfold fpEnumLocWords; omega)
  have hglob_eb_ok := elay.henum_ok
  have hglob_bxp := hglob_eb_ok.word (show 9 < fpEnumWords by unfold fpEnumWords fpEnumWordsBase; omega)
  have hglob_brp := hglob_eb_ok.word (show 13 < fpEnumWords by unfold fpEnumWords fpEnumWordsBase; omega)
  have hbx_src_ok : BufOk regions eloc.bestXBase (2 * q) false := by
    have h := eloc.henum_ok.toRead.sub (off := 16 + 2 * FP_MAX_Q) (n := 2 * q)
      (by unfold fpEnumLocWords FP_MAX_Q at *; omega)
    simpa only [EnumLocLayout.bestXBase, EnumLocLayout.xBase, EnumLocLayout.eb,
      show eloc.muBase + q * (q - 1) / 2 * (8 * FP_ENUM_L_MU) + 8 * (16 + 2 * FP_MAX_Q) =
        eloc.muBase + q * (q - 1) / 2 * (8 * FP_ENUM_L_MU) + 128 + 16 * FP_MAX_Q by ring] using h
  have hbx_dst_ok : BufOk regions elay.bestXBase (2 * q) true := by
    have h := elay.henum_ok.sub (off := 16 + 2 * FP_MAX_Q) (n := 2 * q)
      (by unfold fpEnumWords fpEnumWordsBase FP_MAX_Q at *; omega)
    simpa only [EnumLayout.bestXBase, EnumLayout.xBase, EnumLayout.eb,
      show elay.toFPLayout.sbEnd + 8 * (16 + 2 * FP_MAX_Q) =
        elay.toFPLayout.sbEnd + 128 + 16 * FP_MAX_Q by ring] using h
  have hbr_src_ok : BufOk regions eloc.bestRemAddr FP_ENUM_L_W false := eloc.bestRem_ok.toRead
  have hbr_dst_ok : BufOk regions elay.bestRemAddr FP_L_W true := elay.bestRem_ok
  have hbx_disj : elay.bestXBase + 8 * (2 * q) ≤ eloc.bestXBase := by
    simp only [EnumLayout.bestXBase, EnumLayout.xBase, EnumLocLayout.bestXBase, EnumLocLayout.xBase,
      eloc, mkEnumLocLayout, EnumLocLayout.eb]
    have := elay.enumEnd_eq; unfold fpEnumWords fpEnumWordsBase FP_MAX_Q at *; omega
  have hbr_disj : elay.bestRemAddr + 8 * FP_L_W ≤ eloc.bestRemAddr := by
    simp only [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
      EnumLayout.bestXBase, EnumLayout.xBase, EnumLocLayout.bestRemAddr, EnumLocLayout.remBase,
      EnumLocLayout.nzBase, EnumLocLayout.hiBase, EnumLocLayout.bestXBase, EnumLocLayout.xBase,
      eloc, mkEnumLocLayout, EnumLocLayout.eb]
    have := elay.enumEnd_eq; unfold fpEnumWords fpEnumWordsBase FP_L_W FP_ENUM_L_W FP_MAX_Q at *; omega
  have hloc_le64 : locSave + 64 < 2 ^ 64 := by unfold fpEnumLocExtraWords at hloc_lt; omega
  -- 3975..3988: load saved vars & pointers, store glob bestX ptr, set x13 = 2*q, x14 = 0
  obtain ⟨s1, r1, hpc1, hm1, hx7_1, hr1⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3985) (off := 64)
    (by decide) hpc dec_3985 hregsLoc.hx23 (by decide) (by decide) (by decide) (by decide)
    (by dsimp [eloc, mkEnumLocLayout]; omega)
    (by dsimp [eloc, mkEnumLocLayout]; have := hloc_ok.lt_pow64; unfold fpEnumLocExtraWords at this; omega)
  have hx7_1v : s1.getReg .x7 = BitVec.ofNat 64 locSave := by simpa [eloc, mkEnumLocLayout] using hx7_1
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (idx := 3986) (addr := locSave + 56)
    (by decide) hpc1 dec_3986 (by rw [hx7_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
    (hsave_ok.toRead.word (show 7 < 8 by decide)).1 (hsave_ok.toRead.word (show 7 < 8 by decide)).2.1
    (hsave_ok.toRead.word (show 7 < 8 by decide)).2.2 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (regions := regions) (idx := 3987) (addr := locSave + 24)
    (by decide) hpc2 dec_3987 (by rw [(hr2 .x7 (by decide)).trans hx7_1v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    (hsave_ok.toRead.word (show 3 < 8 by decide)).1 (hsave_ok.toRead.word (show 3 < 8 by decide)).2.1
    (hsave_ok.toRead.word (show 3 < 8 by decide)).2.2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ := step_ld_ex (regions := regions) (idx := 3988) (addr := locSave + 48)
    (by decide) hpc3 dec_3988 (by rw [(hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans hx7_1v),
      show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
    (hsave_ok.toRead.word (show 6 < 8 by decide)).1 (hsave_ok.toRead.word (show 6 < 8 by decide)).2.1
    (hsave_ok.toRead.word (show 6 < 8 by decide)).2.2 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx29_5, hr5⟩ := step_ld_ex (regions := regions) (idx := 3989) (addr := elay.sb + 240)
    (by decide) hpc4 dec_3989 (by rw [(hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21 (by decide)).trans
      ((hr1 .x21 (by decide)).trans hregsLoc.hx21))), show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    (by rw [← hsb240_eq]; exact hsb240r.1) (by rw [← hsb240_eq]; exact hsb240r.2.1) (by rw [← hsb240_eq]; exact hsb240r.2.2) (by decide)
  have hx29_5v : s5.getReg .x29 = BitVec.ofNat 64 eloc.eb := by
    rw [hx29_5, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))), hloc_eb]
  obtain ⟨s6, r6, hpc6, hm6, hx30_6, hr6⟩ := step_ld_ex (regions := regions) (idx := 3990) (addr := eloc.eb + 72)
    (by decide) hpc5 dec_3990 (by rw [hx29_5v, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
    heloc_bxp.1 heloc_bxp.2.1 heloc_bxp.2.2 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx31_7, hr7⟩ := step_ld_ex (regions := regions) (idx := 3991) (addr := eloc.eb + 104)
    (by decide) hpc6 dec_3991 (by rw [(hr6 .x29 (by decide)).trans hx29_5v, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
    heloc_brp.1 heloc_brp.2.1 heloc_brp.2.2 (by decide)
  have hm7_s : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
  have hx5_7 : s7.getReg .x5 = BitVec.ofNat 64 elay.eb := by
    rw [hr7 .x5 (by decide), hr6 .x5 (by decide), hr5 .x5 (by decide), hr4 .x5 (by decide), hr3 .x5 (by decide), hx5_2,
        rdW_of_mem_eq hm1, hsv56]
  have hx6_7 : s7.getReg .x6 = BitVec.ofNat 64 q := by
    rw [hr7 .x6 (by decide), hr6 .x6 (by decide), hr5 .x6 (by decide), hr4 .x6 (by decide), hx6_3,
        rdW_of_mem_eq (hm2.trans hm1), hsv24]
  have hx28_7 : s7.getReg .x28 = BitVec.ofNat 64 sh_D := by
    rw [hr7 .x28 (by decide), hr6 .x28 (by decide), hr5 .x28 (by decide), hx28_4,
        rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hsv48]
  have hx30_7 : s7.getReg .x30 = BitVec.ofNat 64 eloc.bestXBase := by
    rw [hr7 .x30 (by decide), hx30_6, rdW_of_mem_eq (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))), hloc_bx]
  have hx31_7v : s7.getReg .x31 = BitVec.ofNat 64 eloc.bestRemAddr := by
    rw [hx31_7, rdW_of_mem_eq (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))), hloc_br]
  have hx7_7 : s7.getReg .x7 = BitVec.ofNat 64 locSave :=
    (hr7 .x7 (by decide)).trans ((hr6 .x7 (by decide)).trans ((hr5 .x7 (by decide)).trans ((hr4 .x7 (by decide)).trans
      ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans hx7_1v)))))
  have hx21_7 : s7.getReg .x21 = BitVec.ofNat 64 elay.sb :=
    (hr7 .x21 (by decide)).trans ((hr6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans ((hr4 .x21 (by decide)).trans
      ((hr3 .x21 (by decide)).trans ((hr2 .x21 (by decide)).trans ((hr1 .x21 (by decide)).trans hregsLoc.hx21))))))
  have hx22_7 : s7.getReg .x22 = BitVec.ofNat 64 elay.tb :=
    (hr7 .x22 (by decide)).trans ((hr6 .x22 (by decide)).trans ((hr5 .x22 (by decide)).trans ((hr4 .x22 (by decide)).trans
      ((hr3 .x22 (by decide)).trans ((hr2 .x22 (by decide)).trans ((hr1 .x22 (by decide)).trans hregsLoc.hx22))))))
  -- 3982..3988: x12 = elay.bestXAddr, SD elay.eb + 72, x13 = 2*q, x14 = 0
  obtain ⟨s8, r8, hpc8, hm8, hx12_8, hr8⟩ := step_li_nat_ex (regions := regions) (idx := 3992) (rd := .x12) (rd_nat := 1)
    (by decide) hpc7 dec_3992 (by decide) (by decide) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx12_9, hr9⟩ := step_slli_nat_ex (regions := regions) (idx := 3993) (sh := 11)
    (by decide) hpc8 dec_3993 hx12_8 rfl (by decide) (by decide) (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_addi_nat_ex (regions := regions) (idx := 3994) (rd := .x12) (off := 384)
    (by decide) hpc9 dec_3994 hx12_9 (by decide) (by decide) (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx12_11, hr11⟩ := step_add_nat_ex (regions := regions) (idx := 3995)
    (by decide) hpc10 dec_3995 ((hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans hx5_7))) hx12_10 (by decide)
  have hx12_11v : s11.getReg .x12 = BitVec.ofNat 64 elay.bestXBase := by
    rw [hx12_11]; simp only [EnumLayout.bestXBase, EnumLayout.xBase, FP_MAX_Q]; congr 1
  obtain ⟨s12, r12, hpc12, hwr12, hfr12, hr12⟩ := step_sd_ex (regions := regions) (idx := 3996) (addr := elay.eb + 72)
    (by decide) hpc11 dec_3996 (by rw [(hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans hx5_7))),
      show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)]) hglob_bxp.1 hglob_bxp.2.1 hglob_bxp.2.2
  obtain ⟨s13, r13, hpc13, hm13, hx13_13, hr13⟩ := step_slli_nat_ex (regions := regions) (idx := 3997) (sh := 1)
    (by decide) hpc12 dec_3997 ((hr12 .x6).trans ((hr11 .x6 (by decide)).trans ((hr10 .x6 (by decide)).trans
      ((hr9 .x6 (by decide)).trans ((hr8 .x6 (by decide)).trans hx6_7))))) rfl (by decide) (by unfold FP_MAX_Q at hqN; omega) (by decide)
  obtain ⟨s14, r14, hpc14, hm14, hx14_14, hr14⟩ := step_li_nat_ex (regions := regions) (idx := 3998) (rd := .x14) (rd_nat := 0)
    (by decide) hpc13 dec_3998 (by decide) (by decide) (by decide)
  have hkeep14 : ∀ reg, reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → s14.getReg reg = s7.getReg reg := fun reg h12 h13 h14 =>
    (hr14 reg h14).trans ((hr13 reg h13).trans ((hr12 reg).trans ((hr11 reg h12).trans ((hr10 reg h12).trans ((hr9 reg h12).trans (hr8 reg h12))))))
  have hmem14_s : MemExcept s s14 (fun addr => addr = elay.eb + 72) := fun addr ha hne => by
    rw [rdW_of_mem_eq (hm14.trans hm13), hfr12 addr ha hne, rdW_of_mem_eq (hm11.trans (hm10.trans (hm9.trans (hm8.trans hm7_s))))]
  have hbxp_14 : rdW s14 (elay.eb + 72) = BitVec.ofNat 64 elay.bestXBase := by
    rw [rdW_of_mem_eq (hm14.trans hm13), hwr12, hx12_11v]
  -- 3989..3996 -> 3997: copy_bx
  obtain ⟨s15, r15, hpc15, hmem15, hbx_cp, hr15⟩ := run_wrap_loc_copy_bx hbx_src_ok hbx_dst_ok hbx_disj hqN (2 * q) 0 (by omega) s14 hpc14
    ((hr14 .x12 (by decide)).trans ((hr13 .x12 (by decide)).trans ((hr12 .x12).trans hx12_11v)))
    ((hr14 .x13 (by decide)).trans (by simpa [Nat.mul_comm] using hx13_13))
    hx14_14 ((hkeep14 .x30 (by decide) (by decide) (by decide)).trans hx30_7)
  have hkeep15 : ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → s15.getReg reg = s7.getReg reg :=
    fun reg h10 h11 h12 h13 h14 h15 => (hr15 reg h10 h11 h14 h15).trans (hkeep14 reg h12 h13 h14)
  -- 3997..4003: x12 = elay.bestRemAddr, SD elay.eb + 104, x13 = 94, x14 = 0
  obtain ⟨s16, r16, hpc16, hm16, hx12_16, hr16⟩ := step_li_nat_ex (regions := regions) (idx := 4007) (rd := .x12) (rd_nat := 57)
    (by decide) hpc15 dec_4007 (by decide) (by decide) (by decide)
  obtain ⟨s17, r17, hpc17, hm17, hx12_17, hr17⟩ := step_slli_nat_ex (regions := regions) (idx := 4008) (sh := 11)
    (by decide) hpc16 dec_4008 hx12_16 rfl (by decide) (by decide) (by decide)
  obtain ⟨s18, r18, hpc18, hm18, hx12_18, hr18⟩ := step_addi_nat_ex (regions := regions) (idx := 4009) (rd := .x12) (off := 496)
    (by decide) hpc17 dec_4009 hx12_17 (by decide) (by decide) (by decide)
  obtain ⟨s19, r19, hpc19, hm19, hx12_19, hr19⟩ := step_add_nat_ex (regions := regions) (idx := 4010)
    (by decide) hpc18 dec_4010 ((hr18 .x5 (by decide)).trans ((hr17 .x5 (by decide)).trans ((hr16 .x5 (by decide)).trans
      ((hkeep15 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5_7)))) hx12_18 (by decide)
  have hx12_19v : s19.getReg .x12 = BitVec.ofNat 64 elay.bestRemAddr := by
    rw [hx12_19]
    simp only [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
      EnumLayout.bestXBase, EnumLayout.xBase, FP_MAX_Q, FP_L_W]; congr 1
  obtain ⟨s20, r20, hpc20, hwr20, hfr20, hr20⟩ := step_sd_ex (regions := regions) (idx := 4011) (addr := elay.eb + 104)
    (by decide) hpc19 dec_4011 (by rw [(hr19 .x5 (by decide)).trans ((hr18 .x5 (by decide)).trans ((hr17 .x5 (by decide)).trans
      ((hr16 .x5 (by decide)).trans ((hkeep15 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5_7)))),
      show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)]) hglob_brp.1 hglob_brp.2.1 hglob_brp.2.2
  obtain ⟨s21, r21, hpc21, hm21, hx13_21, hr21⟩ := step_li_nat_ex (regions := regions) (idx := 4012) (rd := .x13) (rd_nat := 94)
    (by decide) hpc20 dec_4012 (by decide) (by decide) (by decide)
  obtain ⟨s22, r22, hpc22, hm22, hx14_22, hr22⟩ := step_li_nat_ex (regions := regions) (idx := 4013) (rd := .x14) (rd_nat := 0)
    (by decide) hpc21 dec_4013 (by decide) (by decide) (by decide)
  have hkeep22 : ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → s22.getReg reg = s7.getReg reg :=
    fun reg h10 h11 h12 h13 h14 h15 =>
      (hr22 reg h14).trans ((hr21 reg h13).trans ((hr20 reg).trans ((hr19 reg h12).trans ((hr18 reg h12).trans
        ((hr17 reg h12).trans ((hr16 reg h12).trans (hkeep15 reg h10 h11 h12 h13 h14 h15)))))))
  have hmem22_15 : MemExcept s15 s22 (fun addr => addr = elay.eb + 104) := fun addr ha hne => by
    rw [rdW_of_mem_eq (hm22.trans hm21), hfr20 addr ha hne, rdW_of_mem_eq (hm19.trans (hm18.trans (hm17.trans hm16)))]
  have hbrp_22 : rdW s22 (elay.eb + 104) = BitVec.ofNat 64 elay.bestRemAddr := by
    rw [rdW_of_mem_eq (hm22.trans hm21), hwr20, hx12_19v]
  -- 4004..4009 -> 4010: zero_br
  obtain ⟨s23, r23, hpc23, hmem23, hz23, hr23⟩ := run_wrap_loc_zero_br hbr_dst_ok FP_L_W 0 (by decide) s22 hpc22
    ((hr22 .x12 (by decide)).trans ((hr21 .x12 (by decide)).trans ((hr20 .x12).trans hx12_19v)))
    ((hr22 .x13 (by decide)).trans hx13_21) hx14_22
  obtain ⟨s24, r24, hpc24, hm24, hx14_24, hr24⟩ := step_li_nat_ex (regions := regions) (idx := 4020) (rd := .x14) (rd_nat := 0)
    (by decide) hpc23 dec_4020 (by decide) (by decide) (by decide)
  -- 4011..4023 -> 4024: copy_br
  obtain ⟨s25, r25, hpc25, hmem25, hbr_cp, hr25⟩ := run_wrap_loc_copy_br hbr_src_ok hbr_dst_ok hbr_disj hsh FP_ENUM_L_W 0 (by decide) s24 hpc24
    ((hr24 .x12 (by decide)).trans ((hr23 .x12 (by decide) (by decide) (by decide)).trans
      ((hr22 .x12 (by decide)).trans ((hr21 .x12 (by decide)).trans ((hr20 .x12).trans hx12_19v)))))
    hx14_24
    ((hr24 .x28 (by decide)).trans ((hr23 .x28 (by decide) (by decide) (by decide)).trans
      ((hkeep22 .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx28_7)))
    ((hr24 .x31 (by decide)).trans ((hr23 .x31 (by decide) (by decide) (by decide)).trans
      ((hkeep22 .x31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx31_7v)))
  have hkeep25 : ∀ reg, reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → s25.getReg reg = s7.getReg reg :=
    fun reg h10 h11 h12 h13 h14 h15 =>
      (hr25 reg h10 h11 h13 h14 h15).trans ((hr24 reg h14).trans ((hr23 reg h10 h14 h15).trans (hkeep22 reg h10 h11 h12 h13 h14 h15)))
  have hmem25_s : MemExcept s s25 (fun addr => InRange addr elay.eb elay.enumEnd) :=
    ((hmem14_s.mono fun addr h => by subst h; unfold InRange; rw [elay.enumEnd_eq]; unfold fpEnumWords fpEnumWordsBase; omega).trans
      (hmem15.mono fun addr h => by
        unfold InRange at h ⊢; rw [elay.enumEnd_eq]; simp only [EnumLayout.bestXBase, EnumLayout.xBase] at h
        unfold fpEnumWords fpEnumWordsBase FP_MAX_Q at *; omega)).trans
      ((hmem22_15.mono fun addr h => by subst h; unfold InRange; rw [elay.enumEnd_eq]; unfold fpEnumWords fpEnumWordsBase; omega).trans
        ((hmem23.mono fun addr h => by
          unfold InRange at h ⊢; rw [elay.enumEnd_eq]
          simp only [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
            EnumLayout.bestXBase, EnumLayout.xBase] at h
          unfold fpEnumWords fpEnumWordsBase FP_L_W FP_MAX_Q at *; omega).trans
          ((MemExcept.of_mem_eq hm24 _).trans (hmem25.mono fun addr h => by
            unfold InRange at h ⊢; rw [elay.enumEnd_eq]
            simp only [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
              EnumLayout.bestXBase, EnumLayout.xBase] at h
            unfold fpEnumWords fpEnumWordsBase FP_L_W FP_ENUM_L_W FP_MAX_Q at *; omega))))
  -- 4024..4031 -> ret: restore sb + 240 = eb_glob, FPRegs, JALR ret
  obtain ⟨s26, r26, hpc26, hwr26, hfr26, hr26⟩ := step_sd_ex (regions := regions) (idx := 4034) (addr := elay.sb + 240)
    (by decide) hpc25 dec_4034 (by rw [(hkeep25 .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx21_7,
      show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    (by rw [← hsb240_eq]; exact hsb240.1) (by rw [← hsb240_eq]; exact hsb240.2.1) (by rw [← hsb240_eq]; exact hsb240.2.2)
  have hx7_26 : s26.getReg .x7 = BitVec.ofNat 64 locSave :=
    (hr26 .x7).trans ((hkeep25 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx7_7)
  obtain ⟨s27, r27, hpc27, hm27, hx1_27, hr27⟩ := step_ld_ex (regions := regions) (idx := 4035) (addr := locSave + 0)
    (by decide) hpc26 dec_4035 (by rw [hx7_26, sext12_zero, BitVec.add_zero]; rfl)
    (hsave_ok.toRead.word (show 0 < 8 by decide)).1 (hsave_ok.toRead.word (show 0 < 8 by decide)).2.1
    (hsave_ok.toRead.word (show 0 < 8 by decide)).2.2 (by decide)
  obtain ⟨s28, r28, hpc28, hm28, hx8_28, hr28⟩ := step_ld_ex (regions := regions) (idx := 4036) (addr := locSave + 8)
    (by decide) hpc27 dec_4036 (by rw [(hr27 .x7 (by decide)).trans hx7_26, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
    (hsave_ok.toRead.word (show 1 < 8 by decide)).1 (hsave_ok.toRead.word (show 1 < 8 by decide)).2.1
    (hsave_ok.toRead.word (show 1 < 8 by decide)).2.2 (by decide)
  obtain ⟨s29, r29, hpc29, hm29, hx9_29, hr29⟩ := step_li_nat_ex (regions := regions) (idx := 4037) (rd := .x9) (rd_nat := 94)
    (by decide) hpc28 dec_4037 (by decide) (by decide) (by decide)
  obtain ⟨s30, r30, hpc30, hm30, hx18_30, hr30⟩ := step_li_nat_ex (regions := regions) (idx := 4038) (rd := .x18) (rd_nat := 752)
    (by decide) hpc29 dec_4038 (by decide) (by decide) (by decide)
  obtain ⟨s31, r31, hpc31, hm31, hx23_31, hr31⟩ := step_ld_ex (regions := regions) (idx := 4039) (addr := locSave + 32)
    (by decide) hpc30 dec_4039 (by rw [(hr30 .x7 (by decide)).trans ((hr29 .x7 (by decide)).trans ((hr28 .x7 (by decide)).trans ((hr27 .x7 (by decide)).trans hx7_26))),
      show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
    (hsave_ok.toRead.word (show 4 < 8 by decide)).1 (hsave_ok.toRead.word (show 4 < 8 by decide)).2.1
    (hsave_ok.toRead.word (show 4 < 8 by decide)).2.2 (by decide)
  obtain ⟨s32, r32, hpc32, hm32, hx26_32, hr32⟩ := step_ld_ex (regions := regions) (idx := 4040) (addr := locSave + 40)
    (by decide) hpc31 dec_4040 (by rw [(hr31 .x7 (by decide)).trans ((hr30 .x7 (by decide)).trans ((hr29 .x7 (by decide)).trans ((hr28 .x7 (by decide)).trans ((hr27 .x7 (by decide)).trans hx7_26)))),
      show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
    (hsave_ok.toRead.word (show 5 < 8 by decide)).1 (hsave_ok.toRead.word (show 5 < 8 by decide)).2.1
    (hsave_ok.toRead.word (show 5 < 8 by decide)).2.2 (by decide)
  have hm32_26 : s32.mem = s26.mem := hm32.trans (hm31.trans (hm30.trans (hm29.trans (hm28.trans hm27))))
  have hsb_lt_eb : elay.sb + 240 < elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase,
      FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
  have hsv_keep : ∀ off < 64, rdW s26 (locSave + off) = rdW s (locSave + off) := fun off hoff => by
    have hlt := hsave_ok.lt_pow64
    rw [hfr26 (locSave + off) (by omega) (by have := elay.enumEnd_eq; unfold fpEnumWords fpEnumWordsBase at this; omega),
        hmem25_s (locSave + off) (by omega) (fun h => by unfold InRange at h; omega)]
  have hx1_32 : s32.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hr32 .x1 (by decide), hr31 .x1 (by decide), hr30 .x1 (by decide), hr29 .x1 (by decide), hr28 .x1 (by decide),
        hx1_27, hsv_keep 0 (by decide), hsv0]
  obtain ⟨s33, r33, hpc33, hm33, hr33⟩ := step_ret_ex (regions := regions) (idx := 4041) (target := ret)
    (by decide) hpc32 dec_4041 hx1_32 (by omega)
  have hm33_26 : s33.mem = s26.mem := hm33.trans hm32_26
  have hmem_25_33 : MemExcept s25 s33 (fun addr => EnumAllMod elay addr) := fun addr ha hnot => by
    rw [rdW_of_mem_eq hm33_26, hfr26 addr ha (fun heq => hnot (by subst heq; exact Or.inr (Or.inl rfl)))]
  have hmem33_s : MemExcept s s33 (fun addr => EnumAllMod elay addr) :=
    (hmem25_s.mono fun addr h => Or.inr (Or.inr h)).trans hmem_25_33
  have hglob_eb_lt : elay.eb + 8 * fpEnumWords ≤ 2 ^ 64 := hglob_eb_ok.lt_pow64
  -- Prove bestX and bestRem values
  have hbx_eq : ∀ r < q, getS s33 (elay.bestXAddr r) 2 = getS s (eloc.bestXAddr r) 2 := fun r hr => by
    have hU : getU s33 (elay.bestXAddr r) 2 = getU s (eloc.bestXAddr r) 2 := by
      unfold getU; apply Finset.sum_congr rfl; intro w hw
      have hw' : w < 2 := Finset.mem_range.mp hw
      have hidx : 2 * r + w < 2 * q := by omega
      have hlt_w : elay.bestXBase + 8 * (2 * r + w) < 2 ^ 64 := by have := hbx_dst_ok.lt_pow64; omega
      have hrew1 : elay.bestXAddr r + 8 * w = elay.bestXBase + 8 * (2 * r + w) := by simp [EnumLayout.bestXAddr]; ring
      have hrew2 : eloc.bestXAddr r + 8 * w = eloc.bestXBase + 8 * (2 * r + w) := by simp [EnumLocLayout.bestXAddr]; ring
      rw [hrew1, hrew2, rdW_of_mem_eq hm33_26,
          hfr26 _ hlt_w (by simp only [EnumLayout.bestXBase, EnumLayout.xBase]; omega),
          hmem25 _ hlt_w (fun h => by unfold InRange at h; simp only [EnumLayout.bestXBase, EnumLayout.xBase, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, FP_MAX_Q, FP_L_W, FP_ENUM_L_W] at h hqN ⊢; omega),
          rdW_of_mem_eq hm24,
          hmem23 _ hlt_w (fun h => by unfold InRange at h; simp only [EnumLayout.bestXBase, EnumLayout.xBase, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, FP_MAX_Q, FP_L_W] at h hqN ⊢; omega),
          hmem22_15 _ hlt_w (by simp only [EnumLayout.bestXBase, EnumLayout.xBase, FP_MAX_Q]; omega),
          hbx_cp (2 * r + w) (Nat.zero_le _) hidx,
          hmem14_s _ (by have := hbx_src_ok.lt_pow64; omega) (by simp only [EnumLayout.bestXBase, EnumLayout.xBase] at hbx_disj; omega)]
    unfold getS; rw [hU]
  have hbr_eq : getS s33 elay.bestRemAddr FP_L_W = getS s eloc.bestRemAddr FP_ENUM_L_W * (2 : Int) ^ (64 * sh_D) := by
    have hlt_br := hbr_dst_ok.lt_pow64
    apply getS_unpack_br_eq (by unfold FP_L_W; omega) hbr_nn hbr_fit
    · intro j hj
      rw [rdW_of_mem_eq hm33_26, hfr26 _ (by unfold FP_L_W at hlt_br; omega) (by simp only [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega),
          hmem25 _ (by unfold FP_L_W at hlt_br; omega) (fun h => by unfold InRange at h; omega),
          rdW_of_mem_eq hm24, hz23 j (Nat.zero_le _) (by unfold FP_L_W; omega)]
    · intro j hj1 hj2
      rw [rdW_of_mem_eq hm33_26, hfr26 _ (by omega) (by simp only [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega),
          hbr_cp j (Nat.zero_le _) hj1 hj2, rdW_of_mem_eq hm24,
          hmem23 _ (by have := hbr_src_ok.lt_pow64; omega) (fun h => by unfold InRange at h; omega),
          hmem22_15 _ (by have := hbr_src_ok.lt_pow64; omega) (by simp only [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FP_L_W, FP_MAX_Q] at hbr_disj; omega),
          hmem15 _ (by have := hbr_src_ok.lt_pow64; omega) (fun h => by
            unfold InRange at h; dsimp only at h
            have h1 : elay.bestXBase + 8 * (2 * q) ≤ elay.bestRemAddr := by
              simp only [EnumLayout.bestXBase, EnumLayout.xBase, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, FP_MAX_Q, FP_L_W] at hqN ⊢; omega
            omega),
          hmem14_s _ (by have := hbr_src_ok.lt_pow64; omega) (by simp only [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FP_L_W, FP_MAX_Q] at hbr_disj; omega)]
    · intro j hj1 hj2
      rw [rdW_of_mem_eq hm33_26, hfr26 _ (by omega) (by simp only [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega),
          hmem25 _ (by omega) (fun h => by unfold InRange at h; unfold FP_ENUM_L_W at hj1 h; omega),
          rdW_of_mem_eq hm24, hz23 j (Nat.zero_le _) hj2]
  -- Cycle composition
  have hrun_a : GuardedRunsLe regions s s7 7 7 :=
    ((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)
  have hrun_b : GuardedRunsLe regions s7 s14 7 7 :=
    ((((((GuardedRunsLe.of_exact r8).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
      (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo
      (GuardedRunsLe.of_exact r14)
  have hrun_c : GuardedRunsLe regions s15 s22 7 7 :=
    ((((((GuardedRunsLe.of_exact r16).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo
      (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo (GuardedRunsLe.of_exact r21)).thenDo
      (GuardedRunsLe.of_exact r22)
  have hrun_d : GuardedRunsLe regions s25 s33 8 8 :=
    (((((((GuardedRunsLe.of_exact r26).thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo
      (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo (GuardedRunsLe.of_exact r31)).thenDo
      (GuardedRunsLe.of_exact r32)).thenDo (GuardedRunsLe.of_exact r33)
  have hrun_tot : GuardedRunsLe regions s s33 (16 * q + 800) (16 * q + 800) :=
    ((((((hrun_a.thenDo hrun_b).thenDo r15).thenDo hrun_c).thenDo r23).thenDo
      ((GuardedRunsLe.of_exact r24).thenDo r25)).thenDo hrun_d).mono
      (by unfold FP_L_W FP_ENUM_L_W; omega) (by unfold FP_L_W FP_ENUM_L_W; omega)
  have hkeep33_25 : ∀ reg, reg ∈ ([.x19, .x20, .x21, .x22, .x24, .x25, .x27] : List Reg) → s33.getReg reg = s25.getReg reg := fun reg hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    have hne : reg ≠ .x1 ∧ reg ≠ .x8 ∧ reg ≠ .x9 ∧ reg ≠ .x18 ∧ reg ≠ .x23 ∧ reg ≠ .x26 := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hr33 reg).trans ((hr32 reg hne.2.2.2.2.2).trans ((hr31 reg hne.2.2.2.2.1).trans
      ((hr30 reg hne.2.2.2.1).trans ((hr29 reg hne.2.2.1).trans ((hr28 reg hne.2.1).trans
        ((hr27 reg hne.1).trans (hr26 reg)))))))
  have hkeep7_s : ∀ reg, reg ∈ ([.x19, .x20, .x24, .x25, .x27] : List Reg) → s7.getReg reg = s.getReg reg := fun reg hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 ∧ reg ≠ .x30 ∧ reg ≠ .x31 := by
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hr7 reg hne.2.2.2.2.2.2).trans ((hr6 reg hne.2.2.2.2.2.1).trans ((hr5 reg hne.2.2.2.2.1).trans
      ((hr4 reg hne.2.2.2.1).trans ((hr3 reg hne.2.1).trans ((hr2 reg hne.1).trans (hr1 reg hne.2.2.1))))))
  refine ⟨s33, hrun_tot, hpc33,
    { hx8 := (hr33 .x8).trans ((hr32 .x8 (by decide)).trans ((hr31 .x8 (by decide)).trans ((hr30 .x8 (by decide)).trans
        ((hr29 .x8 (by decide)).trans (by rw [hx8_28, rdW_of_mem_eq hm27, hsv_keep 8 (by decide), hsv8])))))
      hx9 := (hr33 .x9).trans ((hr32 .x9 (by decide)).trans ((hr31 .x9 (by decide)).trans ((hr30 .x9 (by decide)).trans hx9_29)))
      hx18 := (hr33 .x18).trans ((hr32 .x18 (by decide)).trans ((hr31 .x18 (by decide)).trans hx18_30))
      hx19 := (hkeep33_25 .x19 (by simp)).trans ((hkeep25 .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkeep7_s .x19 (by simp)).trans hregsLoc.hx19))
      hx20 := (hkeep33_25 .x20 (by simp)).trans ((hkeep25 .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkeep7_s .x20 (by simp)).trans hregsLoc.hx20))
      hx21 := (hkeep33_25 .x21 (by simp)).trans ((hkeep25 .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx21_7)
      hx22 := (hkeep33_25 .x22 (by simp)).trans ((hkeep25 .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx22_7)
      hx23 := (hr33 .x23).trans ((hr32 .x23 (by decide)).trans (by rw [hx23_31, rdW_of_mem_eq (hm30.trans (hm29.trans (hm28.trans hm27))), hsv_keep 32 (by decide), hsv32]))
      hx24 := (hkeep33_25 .x24 (by simp)).trans ((hkeep25 .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkeep7_s .x24 (by simp)).trans hregsLoc.hx24))
      hx25 := (hkeep33_25 .x25 (by simp)).trans ((hkeep25 .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkeep7_s .x25 (by simp)).trans hregsLoc.hx25))
      hx26 := (hr33 .x26).trans (by rw [hx26_32, rdW_of_mem_eq (hm31.trans (hm30.trans (hm29.trans (hm28.trans hm27)))), hsv_keep 40 (by decide), hsv40])
      hx27 := (hkeep33_25 .x27 (by simp)).trans ((hkeep25 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hkeep7_s .x27 (by simp)).trans hregsLoc.hx27)) },
    hmem33_s,
    by rw [rdW_of_mem_eq hm33_26, hwr26, hkeep25 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx5_7],
    by rw [rdW_of_mem_eq hm33_26, hfr26 (elay.eb + 72) (by unfold fpEnumWords fpEnumWordsBase at hglob_eb_lt; omega) (by omega),
           hmem25 (elay.eb + 72) (by unfold fpEnumWords fpEnumWordsBase at hglob_eb_lt; omega) (fun h => by unfold InRange at h; simp only [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FP_MAX_Q, FP_L_W] at h; omega),
           rdW_of_mem_eq hm24,
           hmem23 (elay.eb + 72) (by unfold fpEnumWords fpEnumWordsBase at hglob_eb_lt; omega) (fun h => by unfold InRange at h; simp only [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FP_MAX_Q, FP_L_W] at h; omega),
           hmem22_15 (elay.eb + 72) (by unfold fpEnumWords fpEnumWordsBase at hglob_eb_lt; omega) (by omega),
           hmem15 (elay.eb + 72) (by unfold fpEnumWords fpEnumWordsBase at hglob_eb_lt; omega) (fun h => by unfold InRange at h; simp only [EnumLayout.bestXBase, EnumLayout.xBase, FP_MAX_Q] at h; omega),
           hbxp_14],
    by rw [rdW_of_mem_eq hm33_26, hfr26 (elay.eb + 104) (by unfold fpEnumWords fpEnumWordsBase at hglob_eb_lt; omega) (by omega),
           hmem25 (elay.eb + 104) (by unfold fpEnumWords fpEnumWordsBase at hglob_eb_lt; omega) (fun h => by unfold InRange at h; simp only [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FP_MAX_Q, FP_L_W] at h; omega),
           rdW_of_mem_eq hm24,
           hmem23 (elay.eb + 104) (by unfold fpEnumWords fpEnumWordsBase at hglob_eb_lt; omega) (fun h => by unfold InRange at h; simp only [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FP_MAX_Q, FP_L_W] at h; omega),
           hbrp_22],
    hbx_eq, hbr_eq⟩

/-! ## Section 8: Master Theorems (`common`, `primal`, `dual`) -/

/-- Common local `FP192` enumeration wrapper (`3851 → ret`): packs `(MU_loc, D_loc)`,
runs `fp_enum_block128` via Sharp Reverse Minkowski, unpacks `(bestX, bestRem)`, restores globals. -/
theorem run_fp_enum_wrap_loc_common_rm {regions : MemoryRegions} {k inL outL a b ret nodeUB : Nat}
    (elay : EnumLayout regions k inL outL) (locSave : Nat)
    (MU : Nat → Nat → Int) (D : Nat → Int)
    (hab : a < b) (hbk : b ≤ k) (hqN : b - a ≤ FP_MAX_Q) (hret : ret < 2 ^ 40)
    (hloc_gt : elay.tb + 21 * (8 * FP_ENUM_L_W) ≤ locSave + 64)
    (hloc_ok : BufOk regions locSave fpEnumLocExtraWords true)
    (hloc_lt : locSave + 8 * fpEnumLocExtraWords < 2 ^ 64)
    (hloc_disj_d : elay.dBase + k * (8 * FP_L_W) ≤ locSave)
    (hloc_disj_mu : elay.muBase + (k * (k - 1) / 2) * (8 * FP_L_MU) ≤ locSave)
    (heb_disj : elay.enumEnd ≤ locSave)
    (hD_nn : ∀ r < b - a, 0 ≤ D (a + r))
    (hDa_pos : 0 < D a)
    (hDa_lt : D a < (2 : Int) ^ (64 * (FP_L_W - 1)))
    (hloc_cond : ∀ sh_D : Nat,
      sh_D ≤ 89 →
      (sh_D = 0 ∨ (2 : Int) ^ 192 ≤ dLoc sh_D D a 0) →
      dLoc sh_D D a 0 < (2 : Int) ^ 256 →
      FPEnum128ArithOk (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (b - a) ∧
      FPEnum128LLL2Ok (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (b - a) ∧
      (∀ R0 : Int, 0 < R0 → R0 ≤ fpRem0 (dLocClamp sh_D D a 0) →
        (∀ m, 2 ≤ m → m ≤ b - a →
          (R0 : ℝ) ≤ ((ceGammaNum144 m : ℝ) / 1024) * (10049 / 10000 : ℝ) *
            (∏ j ∈ Finset.range m, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) →
        (R0 = fpRem0 (dLocClamp sh_D D a 0) ∨
          ∃ m0, 2 ≤ m0 ∧ m0 ≤ b - a ∧
            (1012 / 1000 : ℝ) * (gammaBarRatCE144 m0 : ℝ) *
              (∏ j ∈ Finset.range m0, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ (R0 : ℝ)) →
        ∃ (R_ref : ℝ) (ch : RMChernoffProfile (b - a) (fun j => (dLocClamp sh_D D a j : ℝ) / R_ref)),
          0 < R_ref ∧ ch.nodeUB ≤ nodeUB ∧ ch.c ≤ 55 ∧ ch.fZ 0 ≤ 3 ∧
          fpPadRem FP_ENUM_P (dLocClamp sh_D D a) 0 (b - a) R0 ≤ (1002 / 1000 : ℝ) * R_ref) ∧
      (∀ R0 : Int, 0 < R0 → R0 ≤ fpRem0 (dLocClamp sh_D D a 0) →
        (R0 = fpRem0 (dLocClamp sh_D D a 0) ∨
          ∃ m0, 2 ≤ m0 ∧ m0 ≤ b - a ∧
            (1012 / 1000 : ℝ) * (gammaBarRatCE144 m0 : ℝ) *
              (∏ j ∈ Finset.range m0, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ (R0 : ℝ)) →
        ∃ y0 : Nat → Int, (∃ t < b - a, y0 t ≠ 0) ∧
          fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (b - a) y0 < R0))
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_enum_wrap_loc_common))
    (hregs : FPRegs elay.toFPLayout s)
    (hx1 : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 elay.eb)
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 locSave)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 b)
    (hD_mem : ∀ r < b - a, getS s (elay.dAddr (a + r)) FP_L_W = D (a + r))
    (hMU_mem : ∀ i j, i < b - a → j < i → getS s (elay.muAddr (a + i) (a + j)) FP_L_MU = MU (a + i) (a + j)) :
    ∃ (sf : State) (sh_D : Nat) (bestX : Nat → Int),
      GuardedRunsLe regions s sf (cyWrapLoc (b - a) + cyEn128Chernoff (b - a) nodeUB)
        (cyWrapLoc (b - a) + cyEn128Chernoff (b - a) nodeUB) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (WrapLocMod elay locSave) ∧
      rdW sf (elay.sb + 240) = BitVec.ofNat 64 elay.eb ∧
      rdW sf (elay.eb + 72) = BitVec.ofNat 64 elay.bestXBase ∧
      rdW sf (elay.eb + 104) = BitVec.ofNat 64 elay.bestRemAddr ∧
      sh_D ≤ 89 ∧
      (sh_D = 0 ∨ (2 : Int) ^ 192 ≤ dLoc sh_D D a 0) ∧
      dLoc sh_D D a 0 < (2 : Int) ^ 256 ∧
      getS sf elay.bestRemAddr FP_L_W =
        fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (b - a) bestX * (2 : Int) ^ (64 * sh_D) ∧
      (∀ r < b - a, getS sf (elay.bestXAddr r) 2 = bestX r) ∧
      (∃ r < b - a, bestX r ≠ 0) ∧
      (∀ y : Nat → Int, (∃ r < b - a, y r ≠ 0) →
        fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (b - a) bestX ≤
          fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (b - a) y) := by
  have hDa_mem : getS s (elay.dAddr a) FP_L_W = D a := by simpa only [Nat.add_zero] using hD_mem 0 (by omega)
  -- 1. Save & scan (3851..3874 -> 3875)
  obtain ⟨s1, sh_D, r1, hpc1, hregs1, hmem1, hsh_le, hdiv_lb, hdiv_ub,
      hsv0, hsv8, hsv16, hsv24, hsv32, hsv40, hsv48, hsv56, hx6_1, hx7_1, hx10_1, hx13_1, hx28_1, hx29_1⟩ :=
    run_wrap_loc_save_scan elay locSave hab hbk hqN hloc_ok hloc_disj_d
      (by rw [hDa_mem]; exact hDa_pos) (by rw [hDa_mem]; exact hDa_lt) hpc hregs hx1 hx5 hx7 hx10 hx11
  have hdiv_lb' : sh_D = 0 ∨ (2 : Int) ^ 192 ≤ dLoc sh_D D a 0 := by
    simpa only [dLoc, Nat.add_zero, hDa_mem] using hdiv_lb
  have hdiv_ub' : dLoc sh_D D a 0 < (2 : Int) ^ 256 := by
    simpa only [dLoc, Nat.add_zero, hDa_mem] using hdiv_ub
  -- 2. Pack D_loc (3875..3919 -> 3920)
  have hD_s1 : ∀ t < b - a, getS s1 (elay.dAddr (a + t)) FP_L_W = D (a + t) := fun t ht => by
    have hok := elay.dAddr_ok (j := a + t) (by omega)
    rw [hmem1.getS_eq hok.lt_pow64 (fun w hw h => by
      unfold InRange at h; simp only [FPLayout.dAddr] at h
      have h1 : (a + t + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega), hD_mem t ht]
  obtain ⟨s2, r2, hpc2, hregs2, hmem2, hDloc2, hx6_2, hx10_2, hx29_2⟩ :=
    run_wrap_loc_pack_d elay locSave D hbk hqN hsh_le hloc_ok hloc_disj_d hD_nn (b - a) 0 (by omega)
      s1 hpc1 hregs1 hx6_1 hx10_1 hx13_1 hx28_1 hx29_1 hD_s1
  -- 3. Pack MU_loc (3920..3957 -> 3958)
  have hMU_s2 : ∀ i j, i < b - a → j < i → getS s2 (elay.muAddr (a + i) (a + j)) FP_L_MU = MU (a + i) (a + j) := fun i j hi hj => by
    have hok := elay.muAddr_ok (show a + i < k by omega) (show a + j < a + i by omega)
    have htri : (a + i) * (a + i - 1) / 2 + (a + j) < k * (k - 1) / 2 := by
      have h1 : (a + i) * (a + i - 1) / 2 + (a + i) = (a + i + 1) * (a + i) / 2 := by
        have hmul : (a + i) * (a + i - 1) + 2 * (a + i) = (a + i + 1) * (a + i) := by
          rcases Nat.exists_eq_succ_of_ne_zero (show a + i ≠ 0 by omega) with ⟨p, hp⟩
          rw [hp]; simp; ring
        rw [← hmul, Nat.add_mul_div_left _ _ (by decide)]
      have h2 : (a + i + 1) * (a + i) / 2 ≤ k * (k - 1) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
      omega
    have hlt_loc : ∀ w < FP_L_MU, elay.muAddr (a + i) (a + j) + 8 * w < locSave := fun w hw => by
      simp only [FPLayout.muAddr, FPLayout.muTriIdx]
      have h1 : ((a + i) * (a + i - 1) / 2 + (a + j) + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) :=
        Nat.mul_le_mul_right _ htri
      rw [Nat.add_mul, Nat.one_mul] at h1
      have h2 : elay.muBase + ((a + i) * (a + i - 1) / 2 + (a + j)) * (8 * FP_L_MU) + 8 * w <
          elay.muBase + (k * (k - 1) / 2) * (8 * FP_L_MU) := by omega
      exact lt_of_lt_of_le h2 hloc_disj_mu
    rw [hmem2.getS_eq hok.lt_pow64 (fun w hw h => by unfold InRange at h; have := hlt_loc w hw; omega),
        hmem1.getS_eq hok.lt_pow64 (fun w hw h => by unfold InRange at h; have := hlt_loc w hw; omega),
        hMU_mem i j hi hj]
  obtain ⟨s3, r3, hpc3, hregs3, hmem3, hMUloc3, hx6_3, hx29_3, hx30_3⟩ :=
    run_wrap_loc_pack_m elay locSave MU hab hbk hqN hloc_ok hloc_disj_mu hpc2 hregs2 hx6_2 hx10_2 hx29_2 hMU_s2
  -- 4. Setup local T_ONE & call 2085 (3958..3974 -> 2085)
  set eloc := mkEnumLocLayout elay locSave (by omega) hqN hloc_gt hloc_ok hloc_lt
  obtain ⟨s4, r4, hpc4, hregs4, hmem4, htone4, hx1_4, hx10_4, hx11_4⟩ :=
    run_wrap_loc_setup_call elay locSave (by omega) hqN hloc_gt hloc_ok hloc_lt hpc3 hregs3 hx6_3 hx29_3 hx30_3
  -- 5. Run `fp_enum_block128` on `eloc` (2085 -> 3975)
  obtain ⟨harith_loc, hlll2_loc, hch_loc, hex_loc⟩ := hloc_cond sh_D hsh_le hdiv_lb' hdiv_ub'
  have hDloc4 : ∀ j < b - a - 0, getS s4 (eloc.dAddr (0 + j)) FP_ENUM_L_W = dLocClamp sh_D D a (0 + j) := fun j hj => by
    rw [Nat.zero_add]
    have hok := eloc.dAddr_ok (r := j) (by omega)
    have haddr : eloc.dAddr j = locSave + 64 + 64 * j := by
      simp only [EnumLocLayout.dAddr, eloc, mkEnumLocLayout, FP_ENUM_L_W]; ring
    rw [hmem4.getS_eq hok.lt_pow64 (fun w hw h => by
      unfold InRange at h; rw [haddr] at h
      simp only [EnumLocLayout.slot, mkEnumLocLayout, FP_ENUM_L_W] at h hloc_gt ⊢; omega)]
    rw [hmem3.getS_eq hok.lt_pow64 (fun w hw h => by
      unfold InRange at h; rw [haddr] at h; unfold FP_MAX_Q at h hqN; unfold FP_ENUM_L_W at h hw; omega)]
    rw [haddr]; exact hDloc2 j (Nat.zero_le _) (by omega)
  have hMUloc4 : ∀ i j, i < b - a - 0 → j < i → getS s4 (eloc.muAddr (0 + i) (0 + j)) FP_ENUM_L_MU = muLoc 46 MU a (0 + i) (0 + j) :=
    fun i j hi hj => by
      rw [Nat.zero_add, Nat.zero_add]
      have hok := eloc.muAddr_ok (i := i) (j := j) (by omega) hj
      have haddr : eloc.muAddr i j = locSave + 64 + FP_MAX_Q * (8 * FP_ENUM_L_W) + (i * (i - 1) / 2 + j) * (8 * FP_ENUM_L_MU) := by
        simp only [EnumLocLayout.muAddr, EnumLocLayout.muTriIdx, eloc, mkEnumLocLayout]
      rw [hmem4.getS_eq hok.lt_pow64 (fun w hw h => by
        unfold InRange at h; rw [haddr] at h
        simp only [EnumLocLayout.slot, mkEnumLocLayout, FP_ENUM_L_W] at h hloc_gt ⊢; omega)]
      rw [haddr]; exact hMUloc3 i j (by omega) hj
  obtain ⟨s5, bestX, r5, hpc5, hregs5, hmem5, hptrs5, hbr5, hbx5, hnz5, hmin5⟩ :=
    run_fp_enum_block128_rm eloc (muLoc 46 MU a) (dLocClamp sh_D D a) (a := 0) (b := b - a) (ret := 3985)
      (nodeUB := nodeUB) le_rfl (by omega)
      (by simpa only [Nat.sub_zero] using harith_loc)
      (by simpa only [Nat.sub_zero] using hlll2_loc)
      (fun R0 h1 h2 h3 h4 => by
        obtain ⟨R_ref, ch, hR, hub, hc, hf0, hpad⟩ :=
          hch_loc R0 h1 h2 (by simpa only [Nat.zero_add, Nat.sub_zero] using h3)
            (by simpa only [Nat.zero_add, Nat.sub_zero] using h4)
        have hfun : (fun j => (dLocClamp sh_D D a (0 + j) : ℝ) / R_ref) = (fun j => (dLocClamp sh_D D a j : ℝ) / R_ref) := by
          funext j; rw [Nat.zero_add]
        simp only [Nat.sub_zero]
        refine ⟨R_ref, ?_⟩; rw [hfun]; exact ⟨ch, hR, hub, hc, hf0, hpad⟩)
      (fun R0 h1 h2 h3 => by
        simpa only [Nat.sub_zero] using hex_loc R0 h1 h2 (by simpa only [Nat.zero_add, Nat.sub_zero] using h3))
      hpc4 hregs4 hx1_4 hx10_4 hx11_4 htone4 hDloc4 hMUloc4
  -- 6. Epilogue (3975..4031 -> ret)
  have hsave_ok := hloc_ok.sub (off := 0) (n := 8) (by unfold fpEnumLocExtraWords; omega)
  have htb_lt_loc : elay.tb + 21 * (8 * FP_ENUM_L_W) ≤ locSave := by
    have h1 : elay.tb + 21 * (8 * FP_ENUM_L_W) ≤ elay.eb := by
      simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
        FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb, FP_L_W, FP_ENUM_L_W]; omega
    have := elay.enumEnd_eq; omega
  have hsave_keep : ∀ off < 64, rdW s5 (locSave + off) = rdW s1 (locSave + off) := fun off hoff => by
    have hlt : locSave + off < 2 ^ 64 := by have := hsave_ok.lt_pow64; omega
    have hnot5 : ¬ EnumLocAllMod eloc (locSave + off) := by
      intro h; unfold EnumLocAllMod EnumLocScratchMod InRange at h
      simp only [EnumLocLayout.slot, EnumLocLayout.eb, eloc, mkEnumLocLayout, FP_ENUM_L_W] at h htb_lt_loc
      have hsb_lt_tb : elay.sb + 256 = elay.tb := rfl
      rcases h with (h|h|h|h)|h|h <;> omega
    rw [hmem5 _ hlt hnot5,
        hmem4 _ hlt (fun h => by unfold InRange at h; simp only [EnumLocLayout.slot, mkEnumLocLayout, FP_ENUM_L_W] at h htb_lt_loc; omega),
        hmem3 _ hlt (fun h => by unfold InRange at h; omega),
        hmem2 _ hlt (fun h => by unfold InRange at h; omega)]
  have hbr5' : getS s5 eloc.bestRemAddr FP_ENUM_L_W =
      fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (b - a) bestX := by
    simpa only [Nat.sub_zero] using hbr5
  have hbr5_nn : 0 ≤ getS s5 eloc.bestRemAddr FP_ENUM_L_W := by
    rw [hbr5']; unfold fpRho
    exact Finset.sum_nonneg fun j hj => by
      have hDj := harith_loc.hD_ge j (by have := (Finset.mem_Ico.mp hj).2; omega)
      unfold fpTerm
      exact Int.ediv_nonneg (mul_nonneg (Int.ediv_nonneg (mul_self_nonneg _) (by positivity)) (by omega)) (by positivity)
  have hbr5_fit : getS s5 eloc.bestRemAddr FP_ENUM_L_W * (2 : Int) ^ (64 * sh_D) < (2 : Int) ^ (64 * FP_L_W - 1) := by
    rw [hbr5']
    have hle_e0 : fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (b - a) bestX ≤
        fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (b - a) (fun t => if t = 0 then 1 else 0) :=
      hmin5 (fun t => if t = 0 then 1 else 0) ⟨0, by omega, by simp⟩
    have he0 : fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (b - a) (fun t => if t = 0 then 1 else 0) =
        dLocClamp sh_D D a 0 :=
      (fp_e0_in_tree (P := FP_ENUM_P) (MU := muLoc 46 MU a) (D := dLocClamp sh_D D a) (a := 0) (q := b - a)
        (by omega) (by have h := harith_loc.hD_ge 0 (by omega); rw [Nat.zero_add] at h; omega)).1
    have hlt256 : fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (b - a) bestX < (2 : Int) ^ 256 :=
      lt_of_le_of_lt (hle_e0.trans_eq he0) (lt_of_le_of_lt (min_le_left _ _) hdiv_ub')
    have hsh_pow : (2 : Int) ^ (64 * sh_D) ≤ (2 : Int) ^ (64 * 89) :=
      pow_le_pow_right₀ (by decide) (by omega)
    calc fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (b - a) bestX * (2 : Int) ^ (64 * sh_D)
        < (2 : Int) ^ 256 * (2 : Int) ^ (64 * sh_D) := mul_lt_mul_of_pos_right hlt256 (by positivity)
      _ ≤ (2 : Int) ^ 256 * (2 : Int) ^ (64 * 89) := mul_le_mul_of_nonneg_left hsh_pow (by positivity)
      _ = (2 : Int) ^ (256 + 64 * 89) := (pow_add _ _ _).symm
      _ < (2 : Int) ^ (64 * FP_L_W - 1) := pow_lt_pow_right₀ (by decide) (by decide)
  obtain ⟨sf, r6, hpcf, hregsf, hmem6, hsb240f, hbxpf, hbrpf, hbxf, hbrf⟩ :=
    run_wrap_loc_epilogue elay locSave (by omega) hqN hsh_le hloc_gt hloc_ok hloc_lt heb_disj hret hpc5 hregs5
      hptrs5.heb hptrs5.hpbx hptrs5.hpbr
      ((hsave_keep 0 (by decide)).trans hsv0)
      ((hsave_keep 8 (by decide)).trans hsv8)
      ((hsave_keep 24 (by decide)).trans hsv24)
      ((hsave_keep 32 (by decide)).trans hsv32)
      ((hsave_keep 40 (by decide)).trans hsv40)
      ((hsave_keep 48 (by decide)).trans hsv48)
      ((hsave_keep 56 (by decide)).trans hsv56)
      hbr5_nn hbr5_fit
  -- Combine memory footprints and cycle counts
  have hmem_all : MemExcept s sf (WrapLocMod elay locSave) :=
    (hmem1.mono fun _ h => Or.inr ⟨h.1, by unfold InRange at h; unfold fpEnumLocExtraWords; omega⟩).trans
      ((hmem2.mono fun _ h => Or.inr ⟨by unfold InRange at h; omega, by unfold InRange at h; unfold fpEnumLocExtraWords FP_MAX_Q FP_ENUM_L_W at *; omega⟩).trans
        ((hmem3.mono fun _ h => Or.inr ⟨by unfold InRange at h; omega, by
          unfold InRange at h; unfold fpEnumLocExtraWords
          have htri : (b - a) * (b - a - 1) / 2 ≤ FP_MAX_Q * (FP_MAX_Q - 1) / 2 :=
            Nat.div_le_div_right (Nat.mul_le_mul hqN (by omega))
          have hmul : (b - a) * (b - a - 1) / 2 * (8 * FP_ENUM_L_MU) ≤ (FP_MAX_Q * (FP_MAX_Q - 1) / 2) * (8 * FP_ENUM_L_MU) :=
            Nat.mul_le_mul_right _ htri
          unfold FP_MAX_Q FP_ENUM_L_W FP_ENUM_L_MU at *; omega⟩).trans
          ((hmem4.mono fun _ h => Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (by
            unfold InRange at h ⊢; simp only [EnumLocLayout.slot, eloc, mkEnumLocLayout, FPLayout.slot, FP_ENUM_L_W, FP_L_W] at h ⊢; omega)))))).trans
            ((hmem5.mono fun _ h => enumLocAllMod_to_wrapLocMod h).trans
              (hmem6.mono fun _ h => Or.inl h)))))
  have hcy_le : 600 + (900 * (b - a) + 2) + (36 * (b - a) * (b - a) + 10 * (b - a) + 10) + 20 +
      cyEn128Chernoff (b - a - 0) nodeUB + (16 * (b - a) + 800) ≤
      cyWrapLoc (b - a) + cyEn128Chernoff (b - a) nodeUB := by
    rw [Nat.sub_zero]; unfold cyWrapLoc
    have hsq : 36 * (b - a) * (b - a) ≤ 40 * (b - a) * (b - a) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hrun_tot := (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).mono hcy_le hcy_le
  refine ⟨sf, sh_D, bestX, hrun_tot, hpcf, hregsf, hmem_all, hsb240f, hbxpf, hbrpf,
    hsh_le, hdiv_lb', hdiv_ub', by rw [hbrf, hbr5'],
    fun r hr => (hbxf r hr).trans (hbx5 r (by omega)),
    by simpa only [Nat.sub_zero] using hnz5,
    by simpa only [Nat.sub_zero] using hmin5⟩

/-- Primal local `FP192` enumeration wrapper (`3828 → ret`). -/
theorem run_fp_enum_wrap_loc_primal_rm {regions : MemoryRegions} {k inL outL a b ret nodeUB : Nat}
    (dlay : FPSlideDualLayout regions k inL outL)
    (MU : Nat → Nat → Int) (D : Nat → Int)
    (hab : a < b) (hbk : b ≤ k) (hqN : b - a ≤ FP_MAX_Q) (hret : ret < 2 ^ 40)
    (hD_nn : ∀ r < b - a, 0 ≤ D (a + r))
    (hDa_pos : 0 < D a)
    (hDa_lt : D a < (2 : Int) ^ (64 * (FP_L_W - 1)))
    (hloc_cond : ∀ sh_D : Nat,
      sh_D ≤ 89 →
      (sh_D = 0 ∨ (2 : Int) ^ 192 ≤ dLoc sh_D D a 0) →
      dLoc sh_D D a 0 < (2 : Int) ^ 256 →
      FPEnum128ArithOk (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (b - a) ∧
      FPEnum128LLL2Ok (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (b - a) ∧
      (∀ R0 : Int, 0 < R0 → R0 ≤ fpRem0 (dLocClamp sh_D D a 0) →
        (∀ m, 2 ≤ m → m ≤ b - a →
          (R0 : ℝ) ≤ ((ceGammaNum144 m : ℝ) / 1024) * (10049 / 10000 : ℝ) *
            (∏ j ∈ Finset.range m, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) →
        (R0 = fpRem0 (dLocClamp sh_D D a 0) ∨
          ∃ m0, 2 ≤ m0 ∧ m0 ≤ b - a ∧
            (1012 / 1000 : ℝ) * (gammaBarRatCE144 m0 : ℝ) *
              (∏ j ∈ Finset.range m0, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ (R0 : ℝ)) →
        ∃ (R_ref : ℝ) (ch : RMChernoffProfile (b - a) (fun j => (dLocClamp sh_D D a j : ℝ) / R_ref)),
          0 < R_ref ∧ ch.nodeUB ≤ nodeUB ∧ ch.c ≤ 55 ∧ ch.fZ 0 ≤ 3 ∧
          fpPadRem FP_ENUM_P (dLocClamp sh_D D a) 0 (b - a) R0 ≤ (1002 / 1000 : ℝ) * R_ref) ∧
      (∀ R0 : Int, 0 < R0 → R0 ≤ fpRem0 (dLocClamp sh_D D a 0) →
        (R0 = fpRem0 (dLocClamp sh_D D a 0) ∨
          ∃ m0, 2 ≤ m0 ∧ m0 ≤ b - a ∧
            (1012 / 1000 : ℝ) * (gammaBarRatCE144 m0 : ℝ) *
              (∏ j ∈ Finset.range m0, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ (R0 : ℝ)) →
        ∃ y0 : Nat → Int, (∃ t < b - a, y0 t ≠ 0) ∧
          fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (b - a) y0 < R0))
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_enum_wrap_loc_primal))
    (hregs : FPRegs dlay.toFPLayout s)
    (hpdeb : rdW s (dlay.db + 96) = BitVec.ofNat 64 dlay.dualEb)
    (hx1 : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 b)
    (hD_mem : ∀ r < b - a, getS s (dlay.dAddr (a + r)) FP_L_W = D (a + r))
    (hMU_mem : ∀ i j, i < b - a → j < i → getS s (dlay.muAddr (a + i) (a + j)) FP_L_MU = MU (a + i) (a + j)) :
    ∃ (sf : State) (sh_D : Nat) (bestX : Nat → Int),
      GuardedRunsLe regions s sf (cyWrapLoc (b - a) + 20 + cyEn128Chernoff (b - a) nodeUB)
        (cyWrapLoc (b - a) + 20 + cyEn128Chernoff (b - a) nodeUB) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧
      MemExcept s sf (WrapLocMod dlay.toEnumLayout dlay.locSave) ∧
      rdW sf (dlay.sb + 240) = BitVec.ofNat 64 dlay.eb ∧
      rdW sf (dlay.eb + 72) = BitVec.ofNat 64 dlay.bestXBase ∧
      rdW sf (dlay.eb + 104) = BitVec.ofNat 64 dlay.bestRemAddr ∧
      sh_D ≤ 89 ∧
      (sh_D = 0 ∨ (2 : Int) ^ 192 ≤ dLoc sh_D D a 0) ∧
      dLoc sh_D D a 0 < (2 : Int) ^ 256 ∧
      getS sf dlay.bestRemAddr FP_L_W =
        fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (b - a) bestX * (2 : Int) ^ (64 * sh_D) ∧
      (∀ r < b - a, getS sf (dlay.bestXAddr r) 2 = bestX r) ∧
      (∃ r < b - a, bestX r ≠ 0) ∧
      (∀ y : Nat → Int, (∃ r < b - a, y r ≠ 0) →
        fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (b - a) bestX ≤
          fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (b - a) y) := by
  obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, hx7_1, hoth1⟩ := run_wrap_loc_entry_primal dlay hpc hregs hpdeb
  have hloc_ge_eb : dlay.enumEnd ≤ dlay.locSave := by
    simp only [FPSlideDualLayout.locSave, dlay.dualEb_eq, FPSlideDualLayout.dualSb, FPSlideDualLayout.uBase,
      FPSlideDualLayout.db, EnumLayout.enumEnd_eq]; omega
  have hloc_gt : dlay.tb + 21 * (8 * FP_ENUM_L_W) ≤ dlay.locSave + 64 := by
    have h1 : dlay.tb + 21 * (8 * FP_ENUM_L_W) ≤ dlay.eb := by
      simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
        FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot, FPLayout.tb, FP_L_W, FP_ENUM_L_W]; omega
    have := dlay.enumEnd_eq; omega
  have hloc_disj_d : dlay.dBase + k * (8 * FP_L_W) ≤ dlay.locSave := by
    have h1 : dlay.dBase + k * (8 * FP_L_W) ≤ dlay.eb := by
      simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase]; omega
    have := dlay.enumEnd_eq; omega
  have hloc_disj_mu : dlay.muBase + (k * (k - 1) / 2) * (8 * FP_L_MU) ≤ dlay.locSave := by
    have h1 : dlay.muBase + (k * (k - 1) / 2) * (8 * FP_L_MU) ≤ dlay.eb := by
      simp only [EnumLayout.eb, FPLayout.sbEnd]; omega
    have := dlay.enumEnd_eq; omega
  obtain ⟨sf, sh_D, bestX, r2, hpcf, hregsf, hmemf, h240, h72, h104, hsh, hlb, hub, hbr, hbx, hnz, hmin⟩ :=
    run_fp_enum_wrap_loc_common_rm dlay.toEnumLayout dlay.locSave MU D hab hbk hqN hret
      hloc_gt dlay.locArea_ok dlay.locArea_lt_pow64 hloc_disj_d hloc_disj_mu hloc_ge_eb
      hD_nn hDa_pos hDa_lt hloc_cond hpc1 hregs1
      ((hoth1 .x1 (by decide) (by decide) (by decide)).trans hx1) hx5_1 hx7_1
      ((hoth1 .x10 (by decide) (by decide) (by decide)).trans hx10)
      ((hoth1 .x11 (by decide) (by decide) (by decide)).trans hx11)
      (fun r hr => by rw [getS_of_mem_eq hm1]; exact hD_mem r hr)
      (fun i j hi hj => by rw [getS_of_mem_eq hm1]; exact hMU_mem i j hi hj)
  exact ⟨sf, sh_D, bestX, (r1.thenDo r2).mono (by omega) (by omega), hpcf, hregsf,
    (MemExcept.of_mem_eq hm1 _).trans hmemf, h240, h72, h104, hsh, hlb, hub, hbr, hbx, hnz, hmin⟩

/-- Dual local `FP192` enumeration wrapper (`3841 → ret`). -/
theorem run_fp_enum_wrap_loc_dual_rm {regions : MemoryRegions} {k inL outL a b ret nodeUB : Nat}
    (dlay : FPSlideDualLayout regions k inL outL)
    (MU : Nat → Nat → Int) (D : Nat → Int)
    (hab : a < b) (hbK : b ≤ FP_MAX_Q) (hret : ret < 2 ^ 40)
    (hD_nn : ∀ r < b - a, 0 ≤ D (a + r))
    (hDa_pos : 0 < D a)
    (hDa_lt : D a < (2 : Int) ^ (64 * (FP_L_W - 1)))
    (hloc_cond : ∀ sh_D : Nat,
      sh_D ≤ 89 →
      (sh_D = 0 ∨ (2 : Int) ^ 192 ≤ dLoc sh_D D a 0) →
      dLoc sh_D D a 0 < (2 : Int) ^ 256 →
      FPEnum128ArithOk (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (b - a) ∧
      FPEnum128LLL2Ok (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (b - a) ∧
      (∀ R0 : Int, 0 < R0 → R0 ≤ fpRem0 (dLocClamp sh_D D a 0) →
        (∀ m, 2 ≤ m → m ≤ b - a →
          (R0 : ℝ) ≤ ((ceGammaNum144 m : ℝ) / 1024) * (10049 / 10000 : ℝ) *
            (∏ j ∈ Finset.range m, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) →
        (R0 = fpRem0 (dLocClamp sh_D D a 0) ∨
          ∃ m0, 2 ≤ m0 ∧ m0 ≤ b - a ∧
            (1012 / 1000 : ℝ) * (gammaBarRatCE144 m0 : ℝ) *
              (∏ j ∈ Finset.range m0, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ (R0 : ℝ)) →
        ∃ (R_ref : ℝ) (ch : RMChernoffProfile (b - a) (fun j => (dLocClamp sh_D D a j : ℝ) / R_ref)),
          0 < R_ref ∧ ch.nodeUB ≤ nodeUB ∧ ch.c ≤ 55 ∧ ch.fZ 0 ≤ 3 ∧
          fpPadRem FP_ENUM_P (dLocClamp sh_D D a) 0 (b - a) R0 ≤ (1002 / 1000 : ℝ) * R_ref) ∧
      (∀ R0 : Int, 0 < R0 → R0 ≤ fpRem0 (dLocClamp sh_D D a 0) →
        (R0 = fpRem0 (dLocClamp sh_D D a 0) ∨
          ∃ m0, 2 ≤ m0 ∧ m0 ≤ b - a ∧
            (1012 / 1000 : ℝ) * (gammaBarRatCE144 m0 : ℝ) *
              (∏ j ∈ Finset.range m0, (dLocClamp sh_D D a j : ℝ)) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ (R0 : ℝ)) →
        ∃ y0 : Nat → Int, (∃ t < b - a, y0 t ≠ 0) ∧
          fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (b - a) y0 < R0))
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_enum_wrap_loc_dual))
    (hregs : FPRegs dlay.dualEnumLayout.toFPLayout s)
    (hx1 : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 b)
    (hD_mem : ∀ r < b - a, getS s (dlay.dualEnumLayout.dAddr (a + r)) FP_L_W = D (a + r))
    (hMU_mem : ∀ i j, i < b - a → j < i → getS s (dlay.dualEnumLayout.muAddr (a + i) (a + j)) FP_L_MU = MU (a + i) (a + j)) :
    ∃ (sf : State) (sh_D : Nat) (bestX : Nat → Int),
      GuardedRunsLe regions s sf (cyWrapLoc (b - a) + 20 + cyEn128Chernoff (b - a) nodeUB)
        (cyWrapLoc (b - a) + 20 + cyEn128Chernoff (b - a) nodeUB) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.dualEnumLayout.toFPLayout sf ∧
      MemExcept s sf (WrapLocMod dlay.dualEnumLayout dlay.locSave) ∧
      rdW sf (dlay.dualEnumLayout.sb + 240) = BitVec.ofNat 64 dlay.dualEnumLayout.eb ∧
      rdW sf (dlay.dualEnumLayout.eb + 72) = BitVec.ofNat 64 dlay.dualEnumLayout.bestXBase ∧
      rdW sf (dlay.dualEnumLayout.eb + 104) = BitVec.ofNat 64 dlay.dualEnumLayout.bestRemAddr ∧
      sh_D ≤ 89 ∧
      (sh_D = 0 ∨ (2 : Int) ^ 192 ≤ dLoc sh_D D a 0) ∧
      dLoc sh_D D a 0 < (2 : Int) ^ 256 ∧
      getS sf dlay.dualEnumLayout.bestRemAddr FP_L_W =
        fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (b - a) bestX * (2 : Int) ^ (64 * sh_D) ∧
      (∀ r < b - a, getS sf (dlay.dualEnumLayout.bestXAddr r) 2 = bestX r) ∧
      (∃ r < b - a, bestX r ≠ 0) ∧
      (∀ y : Nat → Int, (∃ r < b - a, y r ≠ 0) →
        fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (b - a) bestX ≤
          fpRho FP_ENUM_P (muLoc 46 MU a) (dLocClamp sh_D D a) 0 (b - a) y) := by
  obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, hx7_1, hoth1⟩ := run_wrap_loc_entry_dual dlay hpc hregs
  have hloc_ge_eb : dlay.dualEnumLayout.enumEnd ≤ dlay.locSave := by
    rw [dlay.dualEnumLayout.enumEnd_eq, dlay.dualEnumLayout_eb]; unfold FPSlideDualLayout.locSave; omega
  have hloc_gt : dlay.dualEnumLayout.tb + 21 * (8 * FP_ENUM_L_W) ≤ dlay.locSave + 64 := by
    have h1 : dlay.dualEnumLayout.tb + 21 * (8 * FP_ENUM_L_W) ≤ dlay.dualEnumLayout.eb := by
      simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
        FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot, FPLayout.tb, FP_L_W, FP_ENUM_L_W]; omega
    have := dlay.dualEnumLayout.enumEnd_eq; omega
  have hloc_disj_d : dlay.dualEnumLayout.dBase + FP_MAX_Q * (8 * FP_L_W) ≤ dlay.locSave := by
    have h1 : dlay.dualEnumLayout.dBase + FP_MAX_Q * (8 * FP_L_W) ≤ dlay.dualEnumLayout.eb := by
      simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase]; omega
    have := dlay.dualEnumLayout.enumEnd_eq; omega
  have hloc_disj_mu : dlay.dualEnumLayout.muBase + (FP_MAX_Q * (FP_MAX_Q - 1) / 2) * (8 * FP_L_MU) ≤ dlay.locSave := by
    have h1 : dlay.dualEnumLayout.muBase + (FP_MAX_Q * (FP_MAX_Q - 1) / 2) * (8 * FP_L_MU) ≤ dlay.dualEnumLayout.eb := by
      simp only [EnumLayout.eb, FPLayout.sbEnd]; omega
    have := dlay.dualEnumLayout.enumEnd_eq; omega
  obtain ⟨sf, sh_D, bestX, r2, hpcf, hregsf, hmemf, h240, h72, h104, hsh, hlb, hub, hbr, hbx, hnz, hmin⟩ :=
    run_fp_enum_wrap_loc_common_rm dlay.dualEnumLayout dlay.locSave MU D hab hbK (by omega) hret
      hloc_gt dlay.locArea_ok dlay.locArea_lt_pow64 hloc_disj_d hloc_disj_mu hloc_ge_eb
      hD_nn hDa_pos hDa_lt hloc_cond hpc1 hregs1
      ((hoth1 .x1 (by decide) (by decide) (by decide)).trans hx1)
      (by simpa [dlay.dualEnumLayout_eb] using hx5_1) hx7_1
      ((hoth1 .x10 (by decide) (by decide) (by decide)).trans hx10)
      ((hoth1 .x11 (by decide) (by decide) (by decide)).trans hx11)
      (fun r hr => by rw [getS_of_mem_eq hm1]; exact hD_mem r hr)
      (fun i j hi hj => by rw [getS_of_mem_eq hm1]; exact hMU_mem i j hi hj)
  exact ⟨sf, sh_D, bestX, (r1.thenDo r2).mono (by omega) (by omega), hpcf, hregsf,
    (MemExcept.of_mem_eq hm1 _).trans hmemf, h240, h72, h104, hsh, hlb, hub, hbr, hbx, hnz, hmin⟩

end HermiteSVP.Gen
