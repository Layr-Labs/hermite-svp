import Submission.GenEnumHelpers
import Submission.EllipsoidBound

/-!
# Verified Exact Ceiling-Recurrence Prefix Enumeration (`enum_run`, 1200..1895)

Proves `run_enum_run` for any `1 ≤ k ≤ 28`, `1 ≤ k1 ≤ min k 16`, `L = 24`, given a `99/100`-LLL reduced
input basis `B` with `∀ t, gsSqQ B t ≤ 2^51`, `∀ r, rowSqQ B r ≤ 8 * 2^51`,
and exact Bareiss minor table `M[r][c] = minorB (gramMat B) c r c`.
Adapted from `grittygrease`'s `dim-16` `GenEnum.lean` (`1f0aa4d7-a1d2-4269-ad69-ddafdcb06ecd`),
extended with prefix-rank parameter `k1` (passed in `x26` by the trampoline at `1896..1900`).

Guarantees:
- `best_x ≠ 0` and `∀ t, k1 ≤ t.val → best_x t = 0`
- `∀ y : Fin k → Int, y ≠ 0 → (∀ t, k1 ≤ t.val → y t = 0) → qform (gramMat B) best_x ≤ qform (gramMat B) y`
- `∀ t, |best_x t| ≤ 2^(29 + (k - t.val))`
- Total cycle count bounded by `cEnum k 24 k1` via the exact Schur-complement
  ellipsoid recurrence (`EllipsoidBound.lean`).
-/

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Bundled static memory layout and reduced-basis hypotheses for `enum_run`. -/
structure EnumCtx (regions : MemoryRegions) (bBase mBase eBase k L sb tb : Nat)
    (B : Fin k → Fin k → Int) : Prop where
  hb : BufOk regions bBase (k * k) false
  hm : BufOk regions mBase (k * (k + 1) / 2 * L) false
  he : BufOk regions eBase ((5 * k + 1) * L) true
  h_ta : BufOk regions tb (2 * L) true
  h_tb : BufOk regions (tb + 2 * (8 * L)) (2 * L) true
  h_tq : BufOk regions (tb + 4 * (8 * L)) (2 * L) true
  h_tr : BufOk regions (tb + 6 * (8 * L)) (L + 1) true
  h_sa : BufOk regions (tb + 9 * (8 * L)) L true
  h_sb : BufOk regions (tb + 10 * (8 * L)) L true
  h_tsc : BufOk regions (tb + 11 * (8 * L)) (2 * L) true
  h_sd : BufOk regions (tb + 13 * (8 * L)) L true
  h_best : BufOk regions (tb + 16 * (8 * L)) L true
  h_num : BufOk regions (tb + 17 * (8 * L)) L true
  h_rad : BufOk regions (tb + 18 * (8 * L)) L true
  h_sj : BufOk regions (tb + 19 * (8 * L)) L true
  h_rhs : BufOk regions (tb + 20 * (8 * L)) (2 * L) true
  h_qf : BufOk regions (tb + 22 * (8 * L)) (2 * L) true
  h_cand : BufOk regions (tb + 25 * (8 * L)) L true
  h_c2 : BufOk regions (tb + 26 * (8 * L)) (2 * L) true
  h_tzero : BufOk regions (tb + 28 * (8 * L)) (2 * L) false
  h_tone : BufOk regions (tb + 30 * (8 * L)) L false
  h_tdm : BufOk regions (tb + 31 * (8 * L)) L true
  h_dm1 : BufOk regions (tb + 32 * (8 * L)) L true
  h_bars : BufOk regions (tb + 40 * (8 * L)) L true
  h_lo : BufOk regions (tb + 45 * (8 * L)) L true
  h_hi : BufOk regions (tb + 46 * (8 * L)) L true
  hhdr : HdrOk regions sb
  hL24 : L = 24
  hk1 : 1 ≤ k
  hk28 : k ≤ 28
  hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 48 * (8 * L) ≤ bBase
  hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 256 ≤ bBase
  hb_e : bBase + 8 * (k * k) ≤ eBase ∨ eBase + (5 * k + 1) * (8 * L) ≤ bBase
  hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 48 * (8 * L) ≤ mBase
  hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 256 ≤ mBase
  hm_e : mBase + k * (k + 1) / 2 * (8 * L) ≤ eBase ∨ eBase + (5 * k + 1) * (8 * L) ≤ mBase
  he_tb : eBase + (5 * k + 1) * (8 * L) ≤ tb ∨ tb + 48 * (8 * L) ≤ eBase
  he_hdr : eBase + (5 * k + 1) * (8 * L) ≤ sb ∨ sb + 256 ≤ eBase
  htb_hdr : tb + 48 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb
  hdet : (Matrix.of B).det ≠ 0
  hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 51
  hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ 8 * (2 : ℚ) ^ 51
  hred : ∀ a b, 1 ≤ a → a < k → b < a →
    2 * |minorB (gramMat B) b a b| ≤ bD (gramMat B) (b + 1)
  hlov : ∀ a, 1 ≤ a → a < k →
    (99 : Int) * bD (gramMat B) a ^ 2 - (100 : Int) * minorB (gramMat B) (a - 1) a (a - 1) ^ 2 ≤
      (100 : Int) * (bD (gramMat B) (a + 1) * bD (gramMat B) (a - 1))

/-- Static state invariants preserved across every step of `enum_run`. -/
def EnumInv {regions : MemoryRegions} {bBase mBase eBase k L sb tb : Nat}
    {B : Fin k → Fin k → Int} (ctx : EnumCtx regions bBase mBase eBase k L sb tb B) (s : State) : Prop :=
  s.getReg .x8 = BitVec.ofNat 64 k ∧
  s.getReg .x9 = BitVec.ofNat 64 L ∧
  s.getReg .x18 = BitVec.ofNat 64 (8 * L) ∧
  s.getReg .x19 = BitVec.ofNat 64 bBase ∧
  s.getReg .x21 = BitVec.ofNat 64 sb ∧
  s.getReg .x22 = BitVec.ofNat 64 tb ∧
  s.getReg .x23 = BitVec.ofNat 64 eBase ∧
  s.getReg .x24 = BitVec.ofNat 64 mBase ∧
  s.getReg .x27 = BitVec.ofNat 64 (8 * k) ∧
  getS s (tb + 28 * (8 * L)) (2 * L) = 0 ∧
  getS s (tb + 28 * (8 * L)) L = 0 ∧
  getS s (tb + 30 * (8 * L)) L = 1 ∧
  readB s bBase k = B ∧
  (∀ r c, r < k → c ≤ r → getS s (triAddr mBase L r c) L = minorB (gramMat B) c r c)

/-- Preserving `EnumInv` across any `MemExcept s s' (EnumMod eBase k L sb tb)` and callee-saved regs. -/
theorem enumInv_preserve {regions : MemoryRegions} {bBase mBase eBase k L sb tb : Nat}
    {B : Fin k → Fin k → Int} {ctx : EnumCtx regions bBase mBase eBase k L sb tb B}
    {s s' : State} (hinv : EnumInv ctx s)
    (hreg : ∀ r, IsCalleeSaved r → r ≠ .x1 → s'.getReg r = s.getReg r)
    (hmem : MemExcept s s' (EnumMod eBase k L sb tb)) :
    EnumInv ctx s' := by
  have hL24 := ctx.hL24
  have htz_lt := ctx.h_tzero.lt_pow64
  have hto_lt := ctx.h_tone.lt_pow64
  have hhb := ctx.hb.lt_pow64
  have hhm : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
    have h := ctx.hm.lt_pow64; rwa [show 8 * (k * (k + 1) / 2 * L) = k * (k + 1) / 2 * (8 * L) by ring] at h
  refine ⟨(hreg .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1,
    (hreg .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1,
    (hreg .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1,
    (hreg .x19 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.1,
    (hreg .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1,
    (hreg .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1,
    (hreg .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1,
    (hreg .x24 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.1,
    (hreg .x27 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show getS s' (tb + 28 * (8 * L)) (2 * L) = getS s (tb + 28 * (8 * L)) (2 * L) from
          getS_congr fun l hl => hmem _ (by omega) (not_enumMod_tzero ctx.he_tb ctx.htb_hdr hl), hinv.2.2.2.2.2.2.2.2.2.1]
  · rw [show getS s' (tb + 28 * (8 * L)) L = getS s (tb + 28 * (8 * L)) L from
          getS_congr fun l hl => hmem _ (by omega) (not_enumMod_tzero ctx.he_tb ctx.htb_hdr (by omega : l < 2 * L)), hinv.2.2.2.2.2.2.2.2.2.2.1]
  · rw [show getS s' (tb + 30 * (8 * L)) L = getS s (tb + 30 * (8 * L)) L from
          getS_congr fun l hl => hmem _ (by omega) (not_enumMod_tone ctx.he_tb ctx.htb_hdr hl), hinv.2.2.2.2.2.2.2.2.2.2.2.1]
  · funext r c
    have hle := bAddr_le_end_en (bBase := bBase) r.isLt c.isLt
    have hge : bBase ≤ bAddr bBase k r.val c.val := Nat.le_add_right _ _
    let a := bAddr bBase k r.val c.val
    change (rdW s' a).toInt = _
    rw [hmem a (by omega) (not_enumMod_bAddr ctx.hb_e ctx.hb_tb ctx.hb_hdr r.isLt c.isLt)]
    exact congrFun (congrFun hinv.2.2.2.2.2.2.2.2.2.2.2.2.1 r) c
  · intro r c hr hc
    have hle := triAddr_le_end (mBase := mBase) (L := L) hr hc
    have hge := triAddr_ge mBase L r c
    rw [show getS s' (triAddr mBase L r c) L = getS s (triAddr mBase L r c) L from
          getS_congr fun l hl => hmem _ (by omega) (not_enumMod_triAddr ctx.hm_e ctx.hm_tb ctx.hm_hdr hr hc hl)]
    exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2 r c hr hc

/-- Non-leaf temp footprint: excludes `T_BEST` (slot 16), `T_ZERO` (28..29), and `T_ONE` (30). -/
def EnumTmpNoBest (L tb a : Nat) : Prop :=
  InRange a tb (tb + 16 * (8 * L)) ∨
  InRange a (tb + 17 * (8 * L)) (tb + 28 * (8 * L)) ∨
  InRange a (tb + 31 * (8 * L)) (tb + 33 * (8 * L)) ∨
  InRange a (tb + 40 * (8 * L)) (tb + 41 * (8 * L)) ∨
  InRange a (tb + 45 * (8 * L)) (tb + 47 * (8 * L))

/-- Non-leaf subtree footprint: excludes `best_x` (bank 1) and `T_BEST` (slot 16). -/
def EnumSubModNoBest (eBase k L sb tb j : Nat) (a : Nat) : Prop :=
  InRange a (eAddr eBase k L 0 0) (eAddr eBase k L 0 (j + 1)) ∨
  InRange a (eAddr eBase k L 2 0) (eAddr eBase k L 2 (j + 1)) ∨
  InRange a (eAddr eBase k L 3 0) (eAddr eBase k L 3 (j + 1)) ∨
  InRange a (eAddr eBase k L 4 0) (eAddr eBase k L 4 (j + 1)) ∨
  EnumTmpNoBest L tb a ∨ EnumHdr sb a

/-- Footprint of `en_try_part2`: only `f_arr[j]`, `EnumTmpNoBest`, `EnumHdr`. -/
def EnumTry2Mod (eBase k L sb tb j : Nat) (a : Nat) : Prop :=
  InRange a (eAddr eBase k L 4 j) (eAddr eBase k L 4 j + 8 * L) ∨
  EnumTmpNoBest L tb a ∨ EnumHdr sb a

theorem enumTmpNoBest_to_enumTmp {L tb a : Nat} (h : EnumTmpNoBest L tb a) : EnumTmp L tb a := by
  simp only [EnumTmpNoBest, EnumTmp, InRange] at h ⊢
  rcases h with h | h | h | h | h <;> omega

theorem enumSubModNoBest_to_enumSubMod {eBase k L sb tb j a : Nat}
    (h : EnumSubModNoBest eBase k L sb tb j a) : EnumSubMod eBase k L sb tb j a := by
  rcases h with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (enumTmpNoBest_to_enumTmp h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

theorem enumTry2Mod_to_enumSubModNoBest {eBase k L sb tb j a : Nat}
    (h : EnumTry2Mod eBase k L sb tb j a) : EnumSubModNoBest eBase k L sb tb j a := by
  rcases h with h | h | h
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)))
    · have : eAddr eBase k L 4 0 ≤ eAddr eBase k L 4 j := by
        unfold eAddr; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      exact this.trans h.1
    · have heq : eAddr eBase k L 4 j + 8 * L = eAddr eBase k L 4 (j + 1) := by unfold eAddr; ring
      have h2 := h.2
      omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

theorem mulsHdr_to_enumHdr {sb a : Nat} (h : MulsHdr sb a) : EnumHdr sb a := by
  simp only [MulsHdr, EnumHdr, InRange] at h ⊢
  rcases h with h | h | h | h <;> omega

theorem cdiv_abs_lt_of_abs_lt {a d B : Int} (hd : 0 < d) (hB : 0 ≤ B) (ha : |a| < B) :
    |cdiv a d| ≤ B := by
  have habs := abs_lt.mp ha
  rw [abs_le]
  constructor
  · have h1 : (-B) * d ≤ a := by nlinarith
    have h2 := le_cdiv_mul (a := a) hd
    have h3 : (-B) * d ≤ cdiv a d * d := h1.trans h2
    exact le_of_mul_le_mul_right h3 hd
  · apply cdiv_le_of_le_mul hd
    nlinarith

theorem ediv_abs_lt_of_abs_lt {a d B : Int} (hd : 0 < d) (hB : 0 ≤ B) (ha : |a| < B) :
    |a / d| ≤ B := by
  have habs := abs_lt.mp ha
  have hdiv := Int.mul_ediv_add_emod a d
  have hmod_nn := Int.emod_nonneg a hd.ne'
  have hmod_lt := Int.emod_lt_of_pos a hd
  rw [abs_le]
  constructor
  · have h1 : (-B - 1) * d < d * (a / d) := by nlinarith
    have h2 : (-B - 1) < a / d := by nlinarith
    omega
  · have h1 : d * (a / d) ≤ B * d := by nlinarith
    nlinarith

theorem cdivMod_to_enumTmpNoBest {L sb tb a : Nat} (hLpos : 0 < L)
    (h : CdivMod (tb + 4 * (8 * L)) L sb tb a) : EnumTmpNoBest L tb a ∨ EnumHdr sb a := by
  simp only [CdivMod, SdivHdr, EnumTmpNoBest, EnumHdr, InRange] at h ⊢
  rcases h with h | h | h | h | h | h <;> omega

theorem isqrtMod_to_enumTmpNoBest {L sb tb a : Nat}
    (h : IsqrtMod (tb + 18 * (8 * L)) L sb tb a) : EnumTmpNoBest L tb a ∨ EnumHdr sb a := by
  simp only [IsqrtMod, EnumTmpNoBest, EnumHdr, InRange] at h ⊢
  rcases h with h | h | h | h | h | h | h | h <;> omega

theorem not_enumTmpNoBest_tbest {L sb tb l : Nat} (hL24 : L = 24)
    (htb_hdr : tb + 48 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb) (hl : l < L) :
    ¬(EnumTmpNoBest L tb (tb + 16 * (8 * L) + 8 * l) ∨ EnumHdr sb (tb + 16 * (8 * L) + 8 * l)) := by
  simp only [EnumTmpNoBest, EnumHdr, InRange, hL24] at htb_hdr hl ⊢
  rintro (h | h)
  · omega
  · rcases htb_hdr with h1 | h1 <;> omega

theorem not_enumTmpNoBest_e {eBase k L sb tb bank t l : Nat} (hL24 : L = 24)
    (he_tb : eBase + (5 * k + 1) * (8 * L) ≤ tb ∨ tb + 48 * (8 * L) ≤ eBase)
    (he_hdr : eBase + (5 * k + 1) * (8 * L) ≤ sb ∨ sb + 256 ≤ eBase)
    (hbi : bank * k + t < 5 * k + 1) (hl : l < L) :
    ¬(EnumTmpNoBest L tb (eAddr eBase k L bank t + 8 * l) ∨ EnumHdr sb (eAddr eBase k L bank t + 8 * l)) := by
  have hle := eAddr_le_end (eBase := eBase) (L := L) hbi
  have hge := eAddr_ge eBase k L bank t
  simp only [EnumTmpNoBest, EnumHdr, InRange, hL24] at he_tb he_hdr hle hge hl ⊢
  rintro (h | h)
  · rcases he_tb with h1 | h1 <;> omega
  · rcases he_hdr with h1 | h1 <;> omega

theorem not_enumSubModNoBest_tbest {eBase k L sb tb j l : Nat} (hL24 : L = 24) (hj : j < k)
    (he_tb : eBase + (5 * k + 1) * (8 * L) ≤ tb ∨ tb + 48 * (8 * L) ≤ eBase)
    (htb_hdr : tb + 48 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb) (hl : l < L) :
    ¬EnumSubModNoBest eBase k L sb tb j (tb + 16 * (8 * L) + 8 * l) := by
  have hge0 := eAddr_ge eBase k L 0 0
  have hge2 := eAddr_ge eBase k L 2 0
  have hge3 := eAddr_ge eBase k L 3 0
  have hge4 := eAddr_ge eBase k L 4 0
  have hle0 : eAddr eBase k L 0 (j + 1) ≤ eBase + (5 * k + 1) * (8 * L) := by
    unfold eAddr; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hle2 : eAddr eBase k L 2 (j + 1) ≤ eBase + (5 * k + 1) * (8 * L) := by
    unfold eAddr; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hle3 : eAddr eBase k L 3 (j + 1) ≤ eBase + (5 * k + 1) * (8 * L) := by
    unfold eAddr; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hle4 : eAddr eBase k L 4 (j + 1) ≤ eBase + (5 * k + 1) * (8 * L) := by
    unfold eAddr; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  intro h
  rcases h with h | h | h | h | h | h
  · simp only [InRange, hL24] at h he_tb hge0 hle0 hl; rcases he_tb with h1 | h1 <;> omega
  · simp only [InRange, hL24] at h he_tb hge2 hle2 hl; rcases he_tb with h1 | h1 <;> omega
  · simp only [InRange, hL24] at h he_tb hge3 hle3 hl; rcases he_tb with h1 | h1 <;> omega
  · simp only [InRange, hL24] at h he_tb hge4 hle4 hl; rcases he_tb with h1 | h1 <;> omega
  · exact not_enumTmpNoBest_tbest hL24 htb_hdr hl (Or.inl h)
  · exact not_enumTmpNoBest_tbest hL24 htb_hdr hl (Or.inr h)

theorem not_enumSubModNoBest_best {eBase k L sb tb j u l : Nat} (hL24 : L = 24) (hj : j < k) (hu : u < k)
    (he_tb : eBase + (5 * k + 1) * (8 * L) ≤ tb ∨ tb + 48 * (8 * L) ≤ eBase)
    (he_hdr : eBase + (5 * k + 1) * (8 * L) ≤ sb ∨ sb + 256 ≤ eBase) (hl : l < L) :
    ¬EnumSubModNoBest eBase k L sb tb j (eAddr eBase k L 1 u + 8 * l) := by
  intro h
  rcases h with h | h | h | h | h | h
  · simp only [InRange, eAddr] at h
    have : (0 * k + (j + 1)) * (8 * L) ≤ (1 * k + u) * (8 * L) := Nat.mul_le_mul_right _ (by omega)
    omega
  · simp only [InRange, eAddr] at h
    have : (1 * k + u + 1) * (8 * L) ≤ (2 * k + 0) * (8 * L) := Nat.mul_le_mul_right _ (by omega)
    have : 8 * l < 8 * L := by omega
    linarith
  · simp only [InRange, eAddr] at h
    have : (1 * k + u + 1) * (8 * L) ≤ (3 * k + 0) * (8 * L) := Nat.mul_le_mul_right _ (by omega)
    have : 8 * l < 8 * L := by omega
    linarith
  · simp only [InRange, eAddr] at h
    have : (1 * k + u + 1) * (8 * L) ≤ (4 * k + 0) * (8 * L) := Nat.mul_le_mul_right _ (by omega)
    have : 8 * l < 8 * L := by omega
    linarith
  · exact not_enumTmpNoBest_e hL24 he_tb he_hdr (show 1 * k + u < 5 * k + 1 by omega) hl (Or.inl h)
  · exact not_enumTmpNoBest_e hL24 he_tb he_hdr (show 1 * k + u < 5 * k + 1 by omega) hl (Or.inr h)

theorem not_enumSubMod_e_gt {eBase k L sb tb j bank t l : Nat} (hL24 : L = 24) (hj : j < k)
    (hbank : bank = 0 ∨ bank = 2 ∨ bank = 3 ∨ bank = 4)
    (hjt : j < t) (hbi : bank * k + t < 5 * k + 1) (ht : bank = 4 ∨ t < k)
    (he_tb : eBase + (5 * k + 1) * (8 * L) ≤ tb ∨ tb + 48 * (8 * L) ≤ eBase)
    (he_hdr : eBase + (5 * k + 1) * (8 * L) ≤ sb ∨ sb + 256 ≤ eBase) (hl : l < L) :
    ¬EnumSubMod eBase k L sb tb j (eAddr eBase k L bank t + 8 * l) := by
  have hle := eAddr_le_end (eBase := eBase) (L := L) hbi
  have hge := eAddr_ge eBase k L bank t
  intro h
  rcases h with h | h | h | h | h | h | h
  · simp only [InRange, eAddr] at h
    have : (0 * k + (j + 1)) * (8 * L) ≤ (bank * k + t) * (8 * L) := Nat.mul_le_mul_right _ (by omega)
    omega
  · simp only [InRange, eAddr] at h
    rcases hbank with rfl | rfl | rfl | rfl
    · have : (0 * k + t + 1) * (8 * L) ≤ (1 * k + 0) * (8 * L) := Nat.mul_le_mul_right _ (by omega)
      have : 8 * l < 8 * L := by omega
      linarith
    · have : (1 * k + k) * (8 * L) ≤ (2 * k + t) * (8 * L) := Nat.mul_le_mul_right _ (by omega); omega
    · have : (1 * k + k) * (8 * L) ≤ (3 * k + t) * (8 * L) := Nat.mul_le_mul_right _ (by omega); omega
    · have : (1 * k + k) * (8 * L) ≤ (4 * k + t) * (8 * L) := Nat.mul_le_mul_right _ (by omega); omega
  · simp only [InRange, eAddr] at h
    rcases hbank with rfl | rfl | rfl | rfl
    · have : (0 * k + t + 1) * (8 * L) ≤ (2 * k + 0) * (8 * L) := Nat.mul_le_mul_right _ (by omega)
      have : 8 * l < 8 * L := by omega
      linarith
    · have : (2 * k + (j + 1)) * (8 * L) ≤ (2 * k + t) * (8 * L) := Nat.mul_le_mul_right _ (by omega); omega
    · have : (2 * k + (j + 1)) * (8 * L) ≤ (3 * k + t) * (8 * L) := Nat.mul_le_mul_right _ (by omega); omega
    · have : (2 * k + (j + 1)) * (8 * L) ≤ (4 * k + t) * (8 * L) := Nat.mul_le_mul_right _ (by omega); omega
  · simp only [InRange, eAddr] at h
    rcases hbank with rfl | rfl | rfl | rfl
    · have : (0 * k + t + 1) * (8 * L) ≤ (3 * k + 0) * (8 * L) := Nat.mul_le_mul_right _ (by omega)
      have : 8 * l < 8 * L := by omega
      linarith
    · have : (2 * k + t + 1) * (8 * L) ≤ (3 * k + 0) * (8 * L) := Nat.mul_le_mul_right _ (by omega)
      have : 8 * l < 8 * L := by omega
      linarith
    · have : (3 * k + (j + 1)) * (8 * L) ≤ (3 * k + t) * (8 * L) := Nat.mul_le_mul_right _ (by omega); omega
    · have : (3 * k + (j + 1)) * (8 * L) ≤ (4 * k + t) * (8 * L) := Nat.mul_le_mul_right _ (by omega); omega
  · simp only [InRange, eAddr] at h
    rcases hbank with rfl | rfl | rfl | rfl
    · have : (0 * k + t + 1) * (8 * L) ≤ (4 * k + 0) * (8 * L) := Nat.mul_le_mul_right _ (by omega)
      have : 8 * l < 8 * L := by omega
      linarith
    · have : (2 * k + t + 1) * (8 * L) ≤ (4 * k + 0) * (8 * L) := Nat.mul_le_mul_right _ (by omega)
      have : 8 * l < 8 * L := by omega
      linarith
    · have : (3 * k + t + 1) * (8 * L) ≤ (4 * k + 0) * (8 * L) := Nat.mul_le_mul_right _ (by omega)
      have : 8 * l < 8 * L := by omega
      linarith
    · have : (4 * k + (j + 1)) * (8 * L) ≤ (4 * k + t) * (8 * L) := Nat.mul_le_mul_right _ (by omega); omega
  · simp only [EnumTmp, InRange, hL24] at h he_tb hle hge hl; rcases he_tb with h1 | h1 <;> omega
  · simp only [EnumHdr, InRange, hL24] at h he_hdr hle hge hl; rcases he_hdr with h1 | h1 <;> omega

theorem not_enumTry2Mod_e {eBase k L sb tb j bank t l : Nat} (hL24 : L = 24)
    (hne : bank * k + t ≠ 4 * k + j) (hbi : bank * k + t < 5 * k + 1)
    (he_tb : eBase + (5 * k + 1) * (8 * L) ≤ tb ∨ tb + 48 * (8 * L) ≤ eBase)
    (he_hdr : eBase + (5 * k + 1) * (8 * L) ≤ sb ∨ sb + 256 ≤ eBase) (hl : l < L) :
    ¬EnumTry2Mod eBase k L sb tb j (eAddr eBase k L bank t + 8 * l) := by
  intro h
  rcases h with h | h | h
  · have hd := eAddr_disj_eAddr (eBase := eBase) (k := k) (L := L) hne
    simp only [InRange] at h; rcases hd with h1 | h1 <;> omega
  · exact not_enumTmpNoBest_e hL24 he_tb he_hdr hbi hl (Or.inl h)
  · exact not_enumTmpNoBest_e hL24 he_tb he_hdr hbi hl (Or.inr h)

-- =====================================================================
-- 1. Pure math helpers for exact enumeration soundness & range bounds
-- =====================================================================
theorem enumTailSum_le_zero {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (y : Fin k → Int) (j : Nat) :
    enumTailSum B y j ≤ enumTailSum B y 0 := by
  unfold enumTailSum
  refine Finset.sum_le_sum fun t _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact mul_nonneg (bStar_props B hdet t.val t.isLt).2.1.le (sq_nonneg _)
  · exact le_rfl

theorem enumTailSum_congr_suffix {k : Nat} (B : Fin k → Fin k → Int) (x y : Fin k → Int) (j : Nat)
    (h : ∀ t : Fin k, j ≤ t.val → y t = x t) :
    enumTailSum B y j = enumTailSum B x j := by
  unfold enumTailSum
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs with ht
  · congr 1; congr 1; rw [h t ht]; congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    have htu : t.val < u.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hu)
    rw [h u (by omega)]
  · rfl

theorem enumSj_congr_suffix {k : Nat} (G : Matrix (Fin k) (Fin k) Int) (x y : Fin k → Int)
    {j : Nat} (hj : j < k) (h : ∀ t : Fin k, j < t.val → y t = x t) :
    enumSj G y j hj = enumSj G x j hj := by
  unfold enumSj
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [h t (Fin.lt_def.mp (Finset.mem_Ioi.mp ht))]

/-- Any vector `y` matching `x` above `j` with `y[j] ∉ [lo, hi]` satisfies `qform (gramMat B) y ≥ best_sq`. -/
theorem enum_out_of_range_ge {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (x y : Fin k → Int) {j : Nat} (hj : j < k) {best_sq f_jp1 : Int}
    (hf_pos : 0 < f_jp1)
    (hprev : ((best_sq : ℚ) - enumTailSum B x (j + 1)) * (bD (gramMat B) (j + 1) : ℚ) ≤ (f_jp1 : ℚ))
    (hmatch : ∀ t : Fin k, j < t.val → y t = x t)
    (hout : y ⟨j, hj⟩ < cdiv (-enumSj (gramMat B) x j hj - (Nat.sqrt (f_jp1 * bD (gramMat B) j - 1).toNat : Int)) (bD (gramMat B) (j + 1)) ∨
      (-enumSj (gramMat B) x j hj + (Nat.sqrt (f_jp1 * bD (gramMat B) j - 1).toNat : Int)) / bD (gramMat B) (j + 1) < y ⟨j, hj⟩) :
    best_sq ≤ qform (gramMat B) y := by
  let d_j := bD (gramMat B) j
  let d_jp1 := bD (gramMat B) (j + 1)
  let sj := enumSj (gramMat B) x j hj
  let rad : Int := (Nat.sqrt (f_jp1 * d_j - 1).toNat : Int)
  have hd_j : 0 < d_j := bD_gram_pos B hdet (by omega)
  have hd_jp1 : 0 < d_jp1 := bD_gram_pos B hdet (by omega)
  have hsj_eq : enumSj (gramMat B) y j hj = sj := enumSj_congr_suffix _ x y hj hmatch
  have htail_eq : enumTailSum B y (j + 1) = enumTailSum B x (j + 1) :=
    enumTailSum_congr_suffix B x y (j + 1) (fun t ht => hmatch t (by omega))
  have hprev_y : ((best_sq : ℚ) - enumTailSum B y (j + 1)) * (d_jp1 : ℚ) ≤ (f_jp1 : ℚ) := by
    rw [htail_eq]; exact hprev
  have hrad_gt : f_jp1 * d_j ≤ (rad + 1) ^ 2 := by
    have h1 : 1 ≤ f_jp1 * d_j := by nlinarith
    have hlt_nat : (f_jp1 * d_j - 1).toNat < (Nat.sqrt (f_jp1 * d_j - 1).toNat + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt (f_jp1 * d_j - 1).toNat
      simpa [sq] using this
    have hlt_int : ((f_jp1 * d_j - 1).toNat : Int) < (rad + 1) ^ 2 := by
      dsimp only [rad]; exact_mod_cast hlt_nat
    rw [Int.toNat_of_nonneg (by omega)] at hlt_int; omega
  have hnum_ge : f_jp1 * d_j ≤ (y ⟨j, hj⟩ * d_jp1 + enumSj (gramMat B) y j hj) ^ 2 := by
    rw [hsj_eq]
    rcases hout with hlo | hhi
    · have hlt : y ⟨j, hj⟩ * d_jp1 < -sj - rad := by
        by_contra hge; push Not at hge
        have hcd := cdiv_le_of_le_mul hd_jp1 hge
        dsimp only [d_j, d_jp1, sj, rad] at hcd
        omega
      have hneg : rad + 1 ≤ -(y ⟨j, hj⟩ * d_jp1 + sj) := by omega
      have hsq : (rad + 1) ^ 2 ≤ (-(y ⟨j, hj⟩ * d_jp1 + sj)) ^ 2 :=
        pow_le_pow_left₀ (by dsimp [rad]; positivity) hneg 2
      rw [neg_sq] at hsq; exact hrad_gt.trans hsq
    · have hdiv := Int.mul_ediv_add_emod (-sj + rad) d_jp1
      have hmod := Int.emod_lt_of_pos (-sj + rad) hd_jp1
      have hhi' : (-sj + rad) / d_jp1 < y ⟨j, hj⟩ := hhi
      have hmul : ((-sj + rad) / d_jp1 + 1) * d_jp1 ≤ y ⟨j, hj⟩ * d_jp1 :=
        mul_le_mul_of_nonneg_right (by omega) hd_jp1.le
      have hpos : rad + 1 ≤ y ⟨j, hj⟩ * d_jp1 + sj := by nlinarith
      have hsq : (rad + 1) ^ 2 ≤ (y ⟨j, hj⟩ * d_jp1 + sj) ^ 2 :=
        pow_le_pow_left₀ (by dsimp [rad]; positivity) hpos 2
      exact hrad_gt.trans hsq
  have hge_j : (best_sq : ℚ) ≤ enumTailSum B y j := by
    by_contra hlt; push Not at hlt
    have hlt2 := (enum_descent_sound B hdet y hj hprev_y).1 hlt
    dsimp only [d_j, d_jp1] at hnum_ge
    omega
  have hge_0 : (best_sq : ℚ) ≤ (qform (gramMat B) y : ℚ) := by
    rw [← enumTailSum_zero B hdet y]
    exact hge_j.trans (enumTailSum_le_zero B hdet y j)
  exact_mod_cast hge_0

/-- Pure bound `|minorB G j t j| ≤ 2^815` for `j < 16`, `j < t < k ≤ 28` under size-reduction + `gsSqQ ≤ 2^51`. -/
theorem enum_minorB_le {k j t : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk28 : k ≤ 28) (hj16 : j < 16) (hjt : j < t) (htk : t < k)
    (hgs : ∀ u (hu : u < k), gsSqQ B u hu ≤ (2 : ℚ) ^ 51)
    (hred : ∀ a b, 1 ≤ a → a < k → b < a →
      2 * |minorB (gramMat B) b a b| ≤ bD (gramMat B) (b + 1)) :
    |minorB (gramMat B) j t j| ≤ 2 ^ 815 := by
  have hd : bD (gramMat B) (j + 1) ≤ 2 ^ 816 := by
    have hq : (bD (gramMat B) (j + 1) : ℚ) ≤ (2 : ℚ) ^ 816 := by
      calc (bD (gramMat B) (j + 1) : ℚ) ≤ ((2 : ℚ) ^ 51) ^ (j + 1) := bD_le_pow B hdet (by norm_num) hgs (by omega)
        _ ≤ ((2 : ℚ) ^ 51) ^ 16 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = (2 : ℚ) ^ 816 := by rw [← pow_mul]
    have hq' : ((bD (gramMat B) (j + 1) : Int) : ℚ) ≤ (((2 : Int) ^ 816 : Int) : ℚ) := by
      simpa only [Int.cast_pow, Int.cast_ofNat] using hq
    exact_mod_cast hq'
  have hr := hred t j (by omega) htk hjt
  have h816 : (2 : Int) ^ 816 = 2 * 2 ^ 815 := by
    rw [show (816 : Nat) = 815 + 1 by decide, pow_succ, mul_comm]
  rw [h816] at hd
  linarith

/-- Pure bound on `|enumSj| < 2^877` when `∀ t > j, |x[t]| ≤ 2^(29 + (k - t))`. -/
theorem enum_sj_bound {k j : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk28 : k ≤ 28) (hj : j < k) (hj16 : j < 16)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 51)
    (hred : ∀ a b, 1 ≤ a → a < k → b < a →
      2 * |minorB (gramMat B) b a b| ≤ bD (gramMat B) (b + 1))
    (x : Fin k → Int) (htail : ∀ t : Fin k, j < t.val → |x t| ≤ 2 ^ (29 + (k - t.val))) :
    |enumSj (gramMat B) x j hj| < 2 ^ 877 := by
  have hsum : |enumSj (gramMat B) x j hj| ≤ ∑ t ∈ Finset.Ioi (⟨j, hj⟩ : Fin k), (2 : Int) ^ 872 := by
    calc |enumSj (gramMat B) x j hj|
        ≤ ∑ t ∈ Finset.Ioi (⟨j, hj⟩ : Fin k), |minorB (gramMat B) j t.val j * x t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.Ioi (⟨j, hj⟩ : Fin k), (2 : Int) ^ 872 :=
          Finset.sum_le_sum fun t ht => by
            have hjt : j < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
            have hm := enum_minorB_le B hdet hk28 hj16 hjt t.isLt hgs hred
            have hx : |x t| ≤ 2 ^ 57 := (htail t hjt).trans (pow_le_pow_right₀ (by norm_num) (by omega))
            rw [abs_mul]
            exact (mul_le_mul hm hx (abs_nonneg _) (by positivity)).trans (by rw [← pow_add])
  have hcard : (Finset.Ioi (⟨j, hj⟩ : Fin k)).card ≤ 27 := by
    have hlt : (Finset.Ioi (⟨j, hj⟩ : Fin k)).card < (Finset.univ : Finset (Fin k)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => by
        have : (⟨j, hj⟩ : Fin k) ∈ Finset.Ioi (⟨j, hj⟩ : Fin k) := heq.symm ▸ Finset.mem_univ _
        exact lt_irrefl _ (Finset.mem_Ioi.mp this)⟩)
    rw [Finset.card_univ, Fintype.card_fin] at hlt; omega
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have h27 : ((Finset.Ioi (⟨j, hj⟩ : Fin k)).card : Int) * 2 ^ 872 ≤ 27 * 2 ^ 872 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have h32 : (27 : Int) * 2 ^ 872 < 2 ^ 877 := by
    have h877 : (2 : Int) ^ 877 = 32 * 2 ^ 872 := by rw [show (877 : Nat) = 872 + 5 by decide, pow_add]; ring
    have hp : (0 : Int) < 2 ^ 872 := by positivity
    rw [h877]
    exact mul_lt_mul_of_pos_right (by norm_num : (27 : Int) < 32) hp
  exact hsum.trans_lt (h27.trans_lt h32)

/-- Always `cdiv (-sj - rad) d ≤ (-sj + rad) / d + 1` when `0 ≤ rad` and `0 < d`. -/
theorem enum_lo_le_hi_add_one {sj rad d : Int} (hrad : 0 ≤ rad) (hd : 0 < d) :
    cdiv (-sj - rad) d ≤ (-sj + rad) / d + 1 := by
  apply cdiv_le_of_le_mul hd
  have hdiv := Int.mul_ediv_add_emod (-sj + rad) d
  have hmod := Int.emod_lt_of_pos (-sj + rad) hd
  linarith

private theorem nat_sqrt_le_pow842 {n : Nat} (hn : n ≤ 2 ^ 1684) : Nat.sqrt n ≤ 2 ^ 842 := by
  have h : Nat.sqrt n ≤ Nat.sqrt (2 ^ 842 * 2 ^ 842) :=
    Nat.sqrt_le_sqrt (hn.trans_eq (by rw [← pow_add]))
  rwa [Nat.sqrt_eq] at h

-- =====================================================================
-- 2. Cost definitions for GenEnum
-- =====================================================================
def cEnUp (L : Nat) : Nat := 24 + (3 + 8 * L)
def cEnStep (L : Nat) : Nat := 24 + (4 + 15 * L)

private def cEnFresh1a (k L : Nat) : Nat :=
  60 + (14 + 10 * L) + (3 + 8 * L) + (2 + k * cEnSjStep L) + (30 + 10 * L)

private def cEnFresh1b (L : Nat) : Nat :=
  100 + (120 + 64 * L + L * (13 + 21 * L)) + (14 + 10 * (2 * L)) + (4 + 10 * (2 * L)) +
    (1 + (2 * L) * 10) + (15 + 6 * L + 64 * L * (100 + 66 * L + L * (13 + 21 * L))) +
    (4 + 10 * L)

def cEnFresh1 (k L : Nat) : Nat := cEnFresh1a k L + cEnFresh1b L

def cEnFresh2 (L : Nat) : Nat :=
  160 + 2 * (4 + 11 * L) + 2 * (4 + 15 * L) + 5 * (4 + 10 * L) + 2 * (12 + 6 * L) +
    2 * (180 + 180 * L + 128 * L * (76 + 40 * L))

def cEnFresh (k L : Nat) : Nat := cEnFresh1 k L + cEnFresh2 L

def cEnTry1 (k L : Nat) : Nat :=
  100 + (14 + 10 * L) + (3 + 8 * L) + (2 + k * cEnSjStep L) + (30 + 10 * L) +
    (4 + 10 * L) + (120 + 64 * L + L * (13 + 21 * L)) + (4 + 15 * L)

private def cEnTry2a (L : Nat) : Nat :=
  80 + 2 * (120 + 64 * L + L * (13 + 21 * L)) + (4 + 15 * (2 * L)) + (14 + 10 * (2 * L))

private def cEnTry2b (L : Nat) : Nat :=
  80 + (180 + 180 * L + 128 * L * (76 + 40 * L)) + (4 + 10 * L) + (14 + 10 * L)

def cEnTry2 (L : Nat) : Nat := cEnTry2a L + cEnTry2b L

def cEnEllip (k L j : Nat) : Nat :=
  ∑ m ∈ Finset.range (j + 2),
    ellipCoeff (cEnFresh k L) (cEnTry1 k L + cEnTry2 L + cEnLeaf k L + cEnStep L)
      (cEnTry1 k L + cEnTry2 L + 8 + cEnStep L) ((24 + 14 + 10 * L) + cEnUp L) j m

def cEnum (k L : Nat) (k1 : Nat := k) : Nat :=
  96 + 3 * (4 + 10 * L) + (2 + k * (34 + 16 * L)) +
    (120 + 64 * L + L * (13 + 21 * L)) + cEnEllip k L (k1 - 1)

-- =====================================================================
-- 3. en_up_block (1880..1893 -> 1270) and en_step_block (1534..1545 -> 1546)
-- =====================================================================
theorem en_up_block {regions : MemoryRegions} {bBase mBase eBase k L sb tb j : Nat}
    {B : Fin k → Fin k → Int} (ctx : EnumCtx regions bBase mBase eBase k L sb tb B)
    (hj : j < k) {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1880))
    (hinv : EnumInv ctx s)
    (h112 : rdW s (sb + 112) = BitVec.ofNat 64 j) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (cEnUp L) (cEnUp L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1270) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (EnumSubModNoBest eBase k L sb tb j) ∧
      rdW sf (sb + 112) = BitVec.ofNat 64 (j + 1) ∧
      rdW sf (sb + 240) = 0#64 ∧
      readE sf eBase k L 0 j = 0 := by
  have hh_lt := ctx.hhdr.lt_pow64
  have h112r := ctx.hhdr.toRead.word (show 14 < 32 by decide)
  have h112w := ctx.hhdr.word (show 14 < 32 by decide)
  have h240w := ctx.hhdr.word (show 30 < 32 by decide)
  have hL24 := ctx.hL24; have hk1 := ctx.hk1; have hk28 := ctx.hk28
  have he_tb := ctx.he_tb; have he_hdr := ctx.he_hdr; have hm_tb := ctx.hm_tb; have hm_hdr := ctx.hm_hdr; have htb_hdr := ctx.htb_hdr
  have hhe : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by
    have h := ctx.he.lt_pow64; rwa [show 8 * ((5 * k + 1) * L) = (5 * k + 1) * (8 * L) by ring] at h
  -- 1880..1887: bi_zero(&x[j], L)
  obtain ⟨a1, ra1, hpca1, hma1, hx5_a1, hra1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1880) (addr := sb + 112) (by omega) hpc dec_1880 (by rw [hinv.2.2.2.2.1, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx28_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 1881) (rd := .x28) (val := 0#64) (by omega) hpca1 dec_1881 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx28_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 1882) (rd := .x28) (val := BitVec.ofNat 64 0 * BitVec.ofNat 64 k) (by omega) hpca2 dec_1882 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a2, (hra2 .x8 (by decide)).trans ((hra1 .x8 (by decide)).trans hinv.1)]) (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx28_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 1883) (rd := .x28) (val := BitVec.ofNat 64 0 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) (by omega) hpca3 dec_1883 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a3, (hra3 .x5 (by decide)).trans ((hra2 .x5 (by decide)).trans (hx5_a1.trans h112))]) (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx28_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 1884) (rd := .x28) (val := (BitVec.ofNat 64 0 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) * BitVec.ofNat 64 (8 * L)) (by omega) hpca4 dec_1884 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a4, (hra4 .x18 (by decide)).trans ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans hinv.2.2.1)))]) (by decide)
  obtain ⟨a6, ra6, hpca6, hma6, hx10_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 1885) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 0 j)) (by omega) hpca5 dec_1885 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra5 .x23 (by decide)).trans ((hra4 .x23 (by decide)).trans ((hra3 .x23 (by decide)).trans ((hra2 .x23 (by decide)).trans ((hra1 .x23 (by decide)).trans hinv.2.2.2.2.2.2.1)))), hx28_a5, bv64_eAddr_eq]) (by decide)
  obtain ⟨a7, ra7, hpca7, hma7, hx11_a7, hra7⟩ := step_alu_ex (regions := regions) (s := a6) (idx := 1886) (rd := .x11) (val := BitVec.ofNat 64 L) (by omega) hpca6 dec_1886 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra6 .x9 (by decide)).trans ((hra5 .x9 (by decide)).trans ((hra4 .x9 (by decide)).trans ((hra3 .x9 (by decide)).trans ((hra2 .x9 (by decide)).trans ((hra1 .x9 (by decide)).trans hinv.2.1))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨a8, ra8, hpca8, hma8, hx1_a8, hra8⟩ := step_jal_ex (regions := regions) (s := a7) (idx := 1887) (target := lbl_bi_zero) (by omega) hpca7 dec_1887 (pc_jal_bwd (off := 2089968) (by decide) (by decide) (by omega) (by simp [lbl_bi_zero])) (by decide)
  have hma8_s : a8.mem = s.mem := hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1))))))
  obtain ⟨z, rz, hpcz, hregz, hmemz, hUz⟩ :=
    run_bi_zero (eAddr_buf ctx.he (show 0 * k + j < 5 * k + 1 by omega)) (by omega) (by omega) hpca8 hx1_a8
      ((hra8 .x10 (by decide)).trans ((hra7 .x10 (by decide)).trans hx10_a6))
      ((hra8 .x11 (by decide)).trans hx11_a7)
  have hcs_z : ∀ r, IsCalleeSaved r → r ≠ .x1 → z.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregz r hn.1).trans ((hra8 r h1).trans ((hra7 r hn.2.2.2.1).trans ((hra6 r hn.2.2.1).trans ((hra5 r hn.2.2.2.2).trans ((hra4 r hn.2.2.2.2).trans ((hra3 r hn.2.2.2.2).trans ((hra2 r hn.2.2.2.2).trans (hra1 r hn.2.1))))))))
  have h112_z : rdW z (sb + 112) = BitVec.ofNat 64 j := by
    have hdisj := eAddr_disj_hdr ctx.he_hdr (show 0 * k + j < 5 * k + 1 by omega)
    rw [hmemz.rdW_eq (by omega) (hdisj.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))]
    simpa [rdW, MachineState.getMem, hma8_s] using h112
  -- 1888..1893: sb+112 := j+1; sb+240 := 0; j 1270
  have h21_z := (hcs_z .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1
  obtain ⟨b1, rb1, hpcb1, hmb1, hx5_b1, hrb1⟩ := step_ld_ex (regions := regions) (s := z) (idx := 1888) (addr := sb + 112) (by omega) hpcz dec_1888 (by rw [h21_z, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
  obtain ⟨b2, rb2, hpcb2, hmb2, hx5_b2, hrb2⟩ := step_alu_ex (regions := regions) (s := b1) (idx := 1889) (rd := .x5) (val := BitVec.ofNat 64 (j + 1)) (by omega) hpcb1 dec_1889 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_b1, h112_z, bv64_add_one (by omega)]) (by decide)
  obtain ⟨b3, rb3, hpcb3, hwrb3, hfrb3, hrb3⟩ := step_sd_ex (regions := regions) (s := b2) (idx := 1890) (addr := sb + 112) (by omega) hpcb2 dec_1890 (by rw [(hrb2 .x21 (by decide)).trans ((hrb1 .x21 (by decide)).trans h21_z), show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112w.1 h112w.2.1 h112w.2.2
  obtain ⟨b4, rb4, hpcb4, hmb4, hx5_b4, hrb4⟩ := step_alu_ex (regions := regions) (s := b3) (idx := 1891) (rd := .x5) (val := 0#64) (by omega) hpcb3 dec_1891 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨b5, rb5, hpcb5, hwrb5, hfrb5, hrb5⟩ := step_sd_ex (regions := regions) (s := b4) (idx := 1892) (addr := sb + 240) (by omega) hpcb4 dec_1892 (by rw [(hrb4 .x21 (by decide)).trans ((hrb3 .x21).trans ((hrb2 .x21 (by decide)).trans ((hrb1 .x21 (by decide)).trans h21_z))), show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (off := 240) (by decide)]) h240w.1 h240w.2.1 h240w.2.2
  obtain ⟨b6, rb6, hpcb6, hmb6, hrb6⟩ := step_j_ex (regions := regions) (s := b5) (idx := 1893) (target := 1270) (by omega) hpcb5 dec_1893 (pc_jal_bwd (off := 2094660) (by decide) (by decide) (by omega) (by decide))
  have hcs_b6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → b6.getReg r = s.getReg r := fun r hr h1 => by
    have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrb6 r).trans ((hrb5 r).trans ((hrb4 r h5).trans ((hrb3 r).trans ((hrb2 r h5).trans ((hrb1 r h5).trans (hcs_z r hr h1))))))
  have hmem_sf : MemExcept s b6 (EnumSubModNoBest eBase k L sb tb j) := by
    have hz_s : MemExcept s z (EnumSubModNoBest eBase k L sb tb j) :=
      (MemExcept.of_mem_eq hma8_s _).trans (MemExcept.of_memOnlyIn hmemz fun a h1 h2 => Or.inl ⟨by unfold eAddr at h1 ⊢; omega, by unfold eAddr at h2 ⊢; linarith [show (0 * k + j + 1) * (8 * L) = (0 * k + (j + 1)) * (8 * L) by ring]⟩)
    have hb6_z : MemExcept z b6 (EnumSubModNoBest eBase k L sb tb j) := fun a ha hn => by
      have hne112 : a ≠ sb + 112 := fun heq => hn (by simp [EnumSubModNoBest, EnumHdr, heq])
      have hne240 : a ≠ sb + 240 := fun heq => hn (by simp [EnumSubModNoBest, EnumHdr, heq])
      rw [show rdW b6 a = rdW b5 a by simp [rdW, MachineState.getMem, hmb6], hfrb5 a ha hne240,
          show rdW b4 a = rdW b3 a by simp [rdW, MachineState.getMem, hmb4], hfrb3 a ha hne112]
      simp [rdW, MachineState.getMem, hmb2, hmb1]
    exact hz_s.trans hb6_z
  have hr_all := ((GuardedRunsLe.of_exact (((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8)).thenDo rz).thenDo
    (GuardedRunsLe.of_exact (((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6))
  refine ⟨b6, hr_all.mono (by unfold cEnUp; omega) (by simp only [instructionCycles]; unfold cEnUp; omega),
    hpcb6, hcs_b6, hmem_sf,
    by rw [show rdW b6 (sb + 112) = rdW b5 (sb + 112) by simp [rdW, MachineState.getMem, hmb6],
           hfrb5 (sb + 112) (by omega) (by omega),
           show rdW b4 (sb + 112) = rdW b3 (sb + 112) by simp [rdW, MachineState.getMem, hmb4], hwrb3, hx5_b2],
    by rw [show rdW b6 (sb + 240) = rdW b5 (sb + 240) by simp [rdW, MachineState.getMem, hmb6], hwrb5, hx5_b4],
    by have hu : getU b6 (eAddr eBase k L 0 j) L = 0 := by
         have hle := eAddr_le_end (eBase := eBase) (L := L) (show 0 * k + j < 5 * k + 1 by omega)
         have hdisj := eAddr_disj_hdr ctx.he_hdr (show 0 * k + j < 5 * k + 1 by omega)
         rw [show getU b6 (eAddr eBase k L 0 j) L = getU z (eAddr eBase k L 0 j) L from getU_congr fun l hl => by
           let a := eAddr eBase k L 0 j + 8 * l
           change rdW b6 a = rdW z a
           rw [show rdW b6 a = rdW b5 a by simp [rdW, MachineState.getMem, hmb6], hfrb5 a (by omega) (by omega),
               show rdW b4 a = rdW b3 a by simp [rdW, MachineState.getMem, hmb4], hfrb3 a (by omega) (by omega)]
           simp [rdW, MachineState.getMem, hmb2, hmb1], hUz]
       unfold readE getS; dsimp only; rw [hu]; simp⟩

theorem en_step_block {regions : MemoryRegions} {bBase mBase eBase k L sb tb j : Nat}
    {B : Fin k → Fin k → Int} (ctx : EnumCtx regions bBase mBase eBase k L sb tb B)
    (hj : j < k) {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1534))
    (hinv : EnumInv ctx s)
    (h112 : rdW s (sb + 112) = BitVec.ofNat 64 j)
    (hfit : |readE s eBase k L 0 j + 1| < 2 ^ (64 * L - 1)) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (cEnStep L) (cEnStep L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1546) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemOnlyIn s sf (eAddr eBase k L 0 j) (eAddr eBase k L 0 j + 8 * L) ∧
      readE sf eBase k L 0 j = readE s eBase k L 0 j + 1 := by
  have hh_lt := ctx.hhdr.lt_pow64
  have h112r := ctx.hhdr.toRead.word (show 14 < 32 by decide)
  have hL24 := ctx.hL24; have hk1 := ctx.hk1; have hk28 := ctx.hk28
  have he_tb := ctx.he_tb; have he_hdr := ctx.he_hdr; have hm_tb := ctx.hm_tb; have hm_hdr := ctx.hm_hdr; have htb_hdr := ctx.htb_hdr
  have hLpos : 0 < L := by omega
  obtain ⟨a1, ra1, hpca1, hma1, hx5_a1, hra1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1534) (addr := sb + 112) (by omega) hpc dec_1534 (by rw [hinv.2.2.2.2.1, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx28_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 1535) (rd := .x28) (val := 0#64) (by omega) hpca1 dec_1535 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx28_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 1536) (rd := .x28) (val := BitVec.ofNat 64 0 * BitVec.ofNat 64 k) (by omega) hpca2 dec_1536 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a2, (hra2 .x8 (by decide)).trans ((hra1 .x8 (by decide)).trans hinv.1)]) (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx28_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 1537) (rd := .x28) (val := BitVec.ofNat 64 0 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) (by omega) hpca3 dec_1537 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a3, (hra3 .x5 (by decide)).trans ((hra2 .x5 (by decide)).trans (hx5_a1.trans h112))]) (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx28_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 1538) (rd := .x28) (val := (BitVec.ofNat 64 0 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) * BitVec.ofNat 64 (8 * L)) (by omega) hpca4 dec_1538 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a4, (hra4 .x18 (by decide)).trans ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans hinv.2.2.1)))]) (by decide)
  obtain ⟨a6, ra6, hpca6, hma6, hx10_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 1539) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 0 j)) (by omega) hpca5 dec_1539 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra5 .x23 (by decide)).trans ((hra4 .x23 (by decide)).trans ((hra3 .x23 (by decide)).trans ((hra2 .x23 (by decide)).trans ((hra1 .x23 (by decide)).trans hinv.2.2.2.2.2.2.1)))), hx28_a5, bv64_eAddr_eq]) (by decide)
  obtain ⟨a7, ra7, hpca7, hma7, hx11_a7, hra7⟩ := step_alu_ex (regions := regions) (s := a6) (idx := 1540) (rd := .x11) (val := BitVec.ofNat 64 (eAddr eBase k L 0 j)) (by omega) hpca6 dec_1540 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a6, sext12_zero, BitVec.add_zero]) (by decide)
  have hcs_a7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a7.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hra7 r hn.2.2.1).trans ((hra6 r hn.2.1).trans ((hra5 r hn.2.2.2).trans ((hra4 r hn.2.2.2).trans ((hra3 r hn.2.2.2).trans ((hra2 r hn.2.2.2).trans (hra1 r hn.1))))))
  obtain ⟨a8, ra8, hpca8, hma8, hx12_a8, hra8⟩ := step_alu_ex (regions := regions) (s := a7) (idx := 1541) (rd := .x12) (val := 30#64) (by omega) hpca7 dec_1541 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨a9, ra9, hpca9, hma9, hx12_a9, hra9⟩ := step_alu_ex (regions := regions) (s := a8) (idx := 1542) (rd := .x12) (val := BitVec.ofNat 64 (30 * (8 * L))) (by omega) hpca8 dec_1542 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_a8, (hra8 .x18 (by decide)).trans ((hcs_a7 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1), show (30#64 : BitVec 64) = BitVec.ofNat 64 30 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨a10, ra10, hpca10, hma10, hx12_a10, hra10⟩ := step_alu_ex (regions := regions) (s := a9) (idx := 1543) (rd := .x12) (val := BitVec.ofNat 64 (tb + 30 * (8 * L))) (by omega) hpca9 dec_1543 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra9 .x22 (by decide)).trans ((hra8 .x22 (by decide)).trans ((hcs_a7 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)), hx12_a9, bv64_add]) (by decide)
  obtain ⟨a11, ra11, hpca11, hma11, hx13_a11, hra11⟩ := step_alu_ex (regions := regions) (s := a10) (idx := 1544) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpca10 dec_1544 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra10 .x9 (by decide)).trans ((hra9 .x9 (by decide)).trans ((hra8 .x9 (by decide)).trans ((hcs_a7 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨a12, ra12, hpca12, hma12, hx1_a12, hra12⟩ := step_jal_ex (regions := regions) (s := a11) (idx := 1545) (target := lbl_bi_add) (by omega) hpca11 dec_1545 (pc_jal_bwd (off := 2091504) (by decide) (by decide) (by omega) (by simp [lbl_bi_add])) (by decide)
  have hma12_s : a12.mem = s.mem := hma12.trans (hma11.trans (hma10.trans (hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1))))))))))
  have hdisj := eAddr_disj_slot ctx.he_tb (show 0 * k + j < 5 * k + 1 by omega) (slot := 30) (w := 8) (by decide)
  obtain ⟨ad, rad, hpcad, hregad, hmemad, hUad⟩ :=
    run_bi_add (eAddr_buf ctx.he (show 0 * k + j < 5 * k + 1 by omega))
      (eAddr_buf ctx.he (show 0 * k + j < 5 * k + 1 by omega)).toRead ctx.h_tone
      (Or.inl rfl) (Or.inr hdisj) (by omega) (by omega) hpca12 hx1_a12
      ((hra12 .x10 (by decide)).trans ((hra11 .x10 (by decide)).trans ((hra10 .x10 (by decide)).trans ((hra9 .x10 (by decide)).trans ((hra8 .x10 (by decide)).trans ((hra7 .x10 (by decide)).trans hx10_a6))))))
      ((hra12 .x11 (by decide)).trans ((hra11 .x11 (by decide)).trans ((hra10 .x11 (by decide)).trans ((hra9 .x11 (by decide)).trans ((hra8 .x11 (by decide)).trans hx11_a7)))))
      ((hra12 .x12 (by decide)).trans ((hra11 .x12 (by decide)).trans hx12_a10))
      ((hra12 .x13 (by decide)).trans hx13_a11)
  have hcs_ad : ∀ r, IsCalleeSaved r → r ≠ .x1 → ad.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregad r hn.1).trans ((hra12 r h1).trans ((hra11 r hn.2.2).trans ((hra10 r hn.2.1).trans ((hra9 r hn.2.1).trans ((hra8 r hn.2.1).trans (hcs_a7 r hr h1))))))
  have hval : readE ad eBase k L 0 j = readE s eBase k L 0 j + 1 := by
    have ha : getS a12 (eAddr eBase k L 0 j) L = readE s eBase k L 0 j :=
      getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma12_s]
    have hb : getS a12 (tb + 30 * (8 * L)) L = 1 :=
      (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma12_s]).trans hinv.2.2.2.2.2.2.2.2.2.2.2.1
    have habs := abs_lt.mp hfit
    have hres := getS_add_of_getU hLpos hUad (by rw [ha, hb]; exact habs.1.le) (by rw [ha, hb]; exact habs.2)
    unfold readE; rwa [ha, hb] at hres
  have r_all := (GuardedRunsLe.of_exact (((((((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11).thenDo ra12)).thenDo rad
  exact ⟨ad, r_all.mono (by unfold cEnStep; omega) (by simp only [instructionCycles]; unfold cEnStep; omega),
    hpcad, hcs_ad, (MemOnlyIn.of_mem_eq hma12_s _ _).trans hmemad, hval⟩

-- =====================================================================
-- 4. en_fresh_part1 (1270..1407 -> 1408) and en_fresh_part2 (1408..1533 -> 1546)
-- =====================================================================
private theorem en_fresh_part1a {regions : MemoryRegions} {bBase mBase eBase k L sb tb j : Nat}
    {B : Fin k → Fin k → Int} (ctx : EnumCtx regions bBase mBase eBase k L sb tb B)
    (hj : j < k) (hj16 : j < 16) {k1 : Nat} (hj_k1 : j < k1) (hk1_le : k1 ≤ k) (hk1_16 : k1 ≤ 16) {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1270))
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 k1)
    (hinv : EnumInv ctx s)
    (h112 : rdW s (sb + 112) = BitVec.ofNat 64 j)
    (h240 : rdW s (sb + 240) = 1#64)
    (hf_pos : 0 < readE s eBase k L 4 (j + 1))
    (htail : ∀ t : Fin k, j < t.val → |readXVec s eBase k L t| ≤ 2 ^ (29 + (k - t.val))) :
    let G := gramMat B
    let sj := enumSj G (readXVec s eBase k L) j hj
    ∃ dj : State,
      GuardedRunsLe regions s dj (cEnFresh1a k L) (cEnFresh1a k L) ∧
      dj.pc = BitVec.ofNat 64 (4096 + 4 * 1347) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → dj.getReg r = s.getReg r) ∧
      MemExcept s dj (fun a => EnumTmpNoBest L tb a ∨ EnumHdr sb a) ∧
      rdW dj (sb + 112) = BitVec.ofNat 64 j ∧
      getS dj (tb + 19 * (8 * L)) L = sj ∧
      getS dj (tb + 31 * (8 * L)) L = bD G j := by
  let G := gramMat B
  let fjp1 := readE s eBase k L 4 (j + 1)
  let sj := enumSj G (readXVec s eBase k L) j hj
  have hL24 := ctx.hL24; have hk1 := ctx.hk1; have hk28 := ctx.hk28; have hLpos : 0 < L := by omega
  have he_tb := ctx.he_tb; have he_hdr := ctx.he_hdr; have hm_tb := ctx.hm_tb; have hm_hdr := ctx.hm_hdr; have htb_hdr := ctx.htb_hdr
  have hh_lt := ctx.hhdr.lt_pow64
  have h112r := ctx.hhdr.toRead.word (show 14 < 32 by decide)
  have h120w := ctx.hhdr.word (show 15 < 32 by decide)
  have h240r := ctx.hhdr.toRead.word (show 30 < 32 by decide)
  have hhe : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by
    have h := ctx.he.lt_pow64; rwa [show 8 * ((5 * k + 1) * L) = (5 * k + 1) * (8 * L) by ring] at h
  have hhm : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
    have h := ctx.hm.lt_pow64; rwa [show 8 * (k * (k + 1) / 2 * L) = k * (k + 1) / 2 * (8 * L) by ring] at h
  have hsj_lt := ctx.h_sj.lt_pow64; have htdm_lt := ctx.h_tdm.lt_pow64
  -- 1270..1273: j < k (not taken), fresh = 1 ≠ 0 (not taken)
  obtain ⟨p1, rp1, hpcp1, hmp1, hx5_p1, hrp1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1270) (addr := sb + 112) (by omega) hpc dec_1270 (by rw [hinv.2.2.2.2.1, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
  obtain ⟨p2, rp2, hpcp2, hmp2, hrp2⟩ := step_br_ex (regions := regions) (s := p1) (idx := 1271) (target := 1272) (by omega) hpcp1 dec_1271 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [hx5_p1, h112, (hrp1 .x26 (by decide)).trans hx26, bv64_bge_false_of_lt hj_k1 (by omega)]; simp only [not_true_eq_false, ite_false, hpcp1]; exact congrArg p1.setPC (pc_add4 1271))
  obtain ⟨p3, rp3, hpcp3, hmp3, hx6_p3, hrp3⟩ := step_ld_ex (regions := regions) (s := p2) (idx := 1272) (addr := sb + 240) (by omega) hpcp2 dec_1272 (by rw [(hrp2 .x21).trans ((hrp1 .x21 (by decide)).trans hinv.2.2.2.2.1), show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (off := 240) (by decide)]) h240r.1 h240r.2.1 h240r.2.2 (by decide)
  obtain ⟨p4, rp4, hpcp4, hmp4, hrp4⟩ := step_br_ex (regions := regions) (s := p3) (idx := 1273) (target := 1274) (by omega) hpcp3 dec_1273 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [hx6_p3, show rdW p2 (sb + 240) = rdW s (sb + 240) by simp [rdW, MachineState.getMem, hmp2, hmp1], h240, getReg_x0]; simp only [show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ite_false, hpcp3]; exact congrArg p3.setPC (pc_add4 1273))
  have hmp4_s : p4.mem = s.mem := hmp4.trans (hmp3.trans (hmp2.trans hmp1))
  have hcs_p4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → p4.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrp4 r).trans ((hrp3 r hn.2).trans ((hrp2 r).trans (hrp1 r hn.1)))
  have hx5_p4 : p4.getReg .x5 = BitVec.ofNat 64 j := (hrp4 .x5).trans ((hrp3 .x5 (by decide)).trans ((hrp2 .x5).trans (hx5_p1.trans h112)))
  -- 1274..1285: bi_cmp_s(&f_arr[j+1], T_ZERO, L) -> > 0, so BGE 1285 not taken
  obtain ⟨c1, rc1, hpcc1, hmc1, hx7_c1, hrc1⟩ := step_alu_ex (regions := regions) (s := p4) (idx := 1274) (rd := .x7) (val := BitVec.ofNat 64 (j + 1)) (by omega) hpcp4 dec_1274 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_p4, bv64_add_one (by omega)]) (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx28_c2, hrc2⟩ := step_alu_ex (regions := regions) (s := c1) (idx := 1275) (rd := .x28) (val := 4#64) (by omega) hpcc1 dec_1275 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx28_c3, hrc3⟩ := step_alu_ex (regions := regions) (s := c2) (idx := 1276) (rd := .x28) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 k) (by omega) hpcc2 dec_1276 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_c2, (hrc2 .x8 (by decide)).trans ((hrc1 .x8 (by decide)).trans ((hcs_p4 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1))]) (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx28_c4, hrc4⟩ := step_alu_ex (regions := regions) (s := c3) (idx := 1277) (rd := .x28) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 k + BitVec.ofNat 64 (j + 1)) (by omega) hpcc3 dec_1277 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_c3, (hrc3 .x7 (by decide)).trans ((hrc2 .x7 (by decide)).trans hx7_c1)]) (by decide)
  obtain ⟨c5, rc5, hpcc5, hmc5, hx28_c5, hrc5⟩ := step_alu_ex (regions := regions) (s := c4) (idx := 1278) (rd := .x28) (val := (BitVec.ofNat 64 4 * BitVec.ofNat 64 k + BitVec.ofNat 64 (j + 1)) * BitVec.ofNat 64 (8 * L)) (by omega) hpcc4 dec_1278 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_c4, (hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans ((hcs_p4 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1))))]) (by decide)
  obtain ⟨c6, rc6, hpcc6, hmc6, hx10_c6, hrc6⟩ := step_alu_ex (regions := regions) (s := c5) (idx := 1279) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 4 (j + 1))) (by omega) hpcc5 dec_1279 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc5 .x23 (by decide)).trans ((hrc4 .x23 (by decide)).trans ((hrc3 .x23 (by decide)).trans ((hrc2 .x23 (by decide)).trans ((hrc1 .x23 (by decide)).trans ((hcs_p4 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1))))), hx28_c5, bv64_eAddr_eq]) (by decide)
  have hcs_c6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → c6.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrc6 r hn.2.1).trans ((hrc5 r hn.2.2).trans ((hrc4 r hn.2.2).trans ((hrc3 r hn.2.2).trans ((hrc2 r hn.2.2).trans ((hrc1 r hn.1).trans (hcs_p4 r hr h1))))))
  obtain ⟨c7, rc7, hpcc7, hmc7, hx11_c7, hrc7⟩ := step_alu_ex (regions := regions) (s := c6) (idx := 1280) (rd := .x11) (val := 28#64) (by omega) hpcc6 dec_1280 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨c8, rc8, hpcc8, hmc8, hx11_c8, hrc8⟩ := step_alu_ex (regions := regions) (s := c7) (idx := 1281) (rd := .x11) (val := BitVec.ofNat 64 (28 * (8 * L))) (by omega) hpcc7 dec_1281 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_c7, (hrc7 .x18 (by decide)).trans ((hcs_c6 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1), show (28#64 : BitVec 64) = BitVec.ofNat 64 28 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨c9, rc9, hpcc9, hmc9, hx11_c9, hrc9⟩ := step_alu_ex (regions := regions) (s := c8) (idx := 1282) (rd := .x11) (val := BitVec.ofNat 64 (tb + 28 * (8 * L))) (by omega) hpcc8 dec_1282 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc8 .x22 (by decide)).trans ((hrc7 .x22 (by decide)).trans ((hcs_c6 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)), hx11_c8, bv64_add]) (by decide)
  obtain ⟨c10, rc10, hpcc10, hmc10, hx12_c10, hrc10⟩ := step_alu_ex (regions := regions) (s := c9) (idx := 1283) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcc9 dec_1283 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc9 .x9 (by decide)).trans ((hrc8 .x9 (by decide)).trans ((hrc7 .x9 (by decide)).trans ((hcs_c6 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨c11, rc11, hpcc11, hmc11, hx1_c11, hrc11⟩ := step_jal_ex (regions := regions) (s := c10) (idx := 1284) (target := lbl_bi_cmp_s) (by omega) hpcc10 dec_1284 (pc_jal_bwd (off := 2092740) (by decide) (by decide) (by omega) (by simp [lbl_bi_cmp_s])) (by decide)
  have hmc11_s : c11.mem = s.mem := hmc11.trans (hmc10.trans (hmc9.trans (hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans (hmc1.trans hmp4_s))))))))))
  have h_tz_L : BufOk regions (tb + 28 * (8 * L)) L false := by simpa using ctx.h_tzero.sub (off := 0) (n := L) (by omega)
  obtain ⟨cm1, rcm1, hpccm1, hmcm1, hregcm1, hx10_cm1⟩ :=
    run_bi_cmp_s (eAddr_buf ctx.he (show 4 * k + (j + 1) < 5 * k + 1 by omega)).toRead
      h_tz_L (by omega) (by omega) (by omega) hpcc11 hx1_c11
      ((hrc11 .x10 (by decide)).trans ((hrc10 .x10 (by decide)).trans ((hrc9 .x10 (by decide)).trans ((hrc8 .x10 (by decide)).trans ((hrc7 .x10 (by decide)).trans hx10_c6)))))
      ((hrc11 .x11 (by decide)).trans ((hrc10 .x11 (by decide)).trans hx11_c9))
      ((hrc11 .x12 (by decide)).trans hx12_c10)
  have hcm1_val : cm1.getReg .x10 = 1#64 := by
    rw [hx10_cm1,
        show getS c11 (eAddr eBase k L 4 (j + 1)) L = fjp1 from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmc11_s],
        show getS c11 (tb + 28 * (8 * L)) L = getS s (tb + 28 * (8 * L)) L from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmc11_s], hinv.2.2.2.2.2.2.2.2.2.2.1]
    rw [ite_eq_right (by omega : ¬(fjp1 < 0)), ite_eq_left hf_pos]
  obtain ⟨c12, rc12, hpcc12, hmc12, hrc12⟩ := step_br_ex (regions := regions) (s := cm1) (idx := 1285) (target := 1286) (by omega) hpccm1 dec_1285 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [getReg_x0, hcm1_val]; simp only [show (0#64).slt 1#64 = true by decide, not_true_eq_false, ite_false, hpccm1]; exact congrArg cm1.setPC (pc_add4 1285))
  have hmc12_s : c12.mem = s.mem := hmc12.trans (hmcm1.trans hmc11_s)
  have hcs_c12 : ∀ r, IsCalleeSaved r → r ≠ .x1 → c12.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrc12 r).trans ((hregcm1 r hn.1 hn.2.1).trans ((hrc11 r h1).trans ((hrc10 r hn.2.2.2).trans ((hrc9 r hn.2.2.1).trans ((hrc8 r hn.2.2.1).trans ((hrc7 r hn.2.2.1).trans (hcs_c6 r hr h1)))))))
  -- 1286..1293: bi_zero(T_SJ, L); sb+120 := j+1
  obtain ⟨z1, rz1, hpcz1, hmz1, hx10_z1, hrz1⟩ := step_alu_ex (regions := regions) (s := c12) (idx := 1286) (rd := .x10) (val := 19#64) (by omega) hpcc12 dec_1286 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨z2, rz2, hpcz2, hmz2, hx10_z2, hrz2⟩ := step_alu_ex (regions := regions) (s := z1) (idx := 1287) (rd := .x10) (val := BitVec.ofNat 64 (19 * (8 * L))) (by omega) hpcz1 dec_1287 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_z1, (hrz1 .x18 (by decide)).trans ((hcs_c12 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1), show (19#64 : BitVec 64) = BitVec.ofNat 64 19 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨z3, rz3, hpcz3, hmz3, hx10_z3, hrz3⟩ := step_alu_ex (regions := regions) (s := z2) (idx := 1288) (rd := .x10) (val := BitVec.ofNat 64 (tb + 19 * (8 * L))) (by omega) hpcz2 dec_1288 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrz2 .x22 (by decide)).trans ((hrz1 .x22 (by decide)).trans ((hcs_c12 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)), hx10_z2, bv64_add]) (by decide)
  obtain ⟨z4, rz4, hpcz4, hmz4, hx11_z4, hrz4⟩ := step_alu_ex (regions := regions) (s := z3) (idx := 1289) (rd := .x11) (val := BitVec.ofNat 64 L) (by omega) hpcz3 dec_1289 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrz3 .x9 (by decide)).trans ((hrz2 .x9 (by decide)).trans ((hrz1 .x9 (by decide)).trans ((hcs_c12 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨z5, rz5, hpcz5, hmz5, hx1_z5, hrz5⟩ := step_jal_ex (regions := regions) (s := z4) (idx := 1290) (target := lbl_bi_zero) (by omega) hpcz4 dec_1290 (pc_jal_bwd (off := 2092356) (by decide) (by decide) (by omega) (by simp [lbl_bi_zero])) (by decide)
  have hmz5_s : z5.mem = s.mem := (hmz5.trans (hmz4.trans (hmz3.trans (hmz2.trans hmz1)))).trans hmc12_s
  obtain ⟨sz, rsz, hpcsz, hregsz, hmemsz, hUsz⟩ :=
    run_bi_zero ctx.h_sj (by omega) (by omega) hpcz5 hx1_z5
      ((hrz5 .x10 (by decide)).trans ((hrz4 .x10 (by decide)).trans hx10_z3))
      ((hrz5 .x11 (by decide)).trans hx11_z4)
  have hcs_sz : ∀ r, IsCalleeSaved r → r ≠ .x1 → sz.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregsz r hn.1).trans ((hrz5 r h1).trans ((hrz4 r hn.2.2).trans ((hrz3 r hn.2.1).trans ((hrz2 r hn.2.1).trans ((hrz1 r hn.2.1).trans (hcs_c12 r hr h1))))))
  have h112_sz : rdW sz (sb + 112) = BitVec.ofNat 64 j := by
    rw [hmemsz.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inl (by omega)))]
    simpa [rdW, MachineState.getMem, hmz5_s] using h112
  obtain ⟨i1, ri1, hpci1, hmi1, hx5_i1, hri1⟩ := step_ld_ex (regions := regions) (s := sz) (idx := 1291) (addr := sb + 112) (by omega) hpcsz dec_1291 (by rw [(hcs_sz .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
  obtain ⟨i2, ri2, hpci2, hmi2, hx5_i2, hri2⟩ := step_alu_ex (regions := regions) (s := i1) (idx := 1292) (rd := .x5) (val := BitVec.ofNat 64 (j + 1)) (by omega) hpci1 dec_1292 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_i1, h112_sz, bv64_add_one (by omega)]) (by decide)
  obtain ⟨i3, ri3, hpci3, hwri3, hfri3, hri3⟩ := step_sd_ex (regions := regions) (s := i2) (idx := 1293) (addr := sb + 120) (by omega) hpci2 dec_1293 (by rw [(hri2 .x21 (by decide)).trans ((hri1 .x21 (by decide)).trans ((hcs_sz .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1)), show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (off := 120) (by decide)]) h120w.1 h120w.2.1 h120w.2.2
  have hcs_i3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → i3.getReg r = s.getReg r := fun r hr h1 => by
    have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hri3 r).trans ((hri2 r h5).trans ((hri1 r h5).trans (hcs_sz r hr h1)))
  have hmem_i3_s : MemExcept s i3 (fun a => InRange a (tb + 19 * (8 * L)) (tb + 20 * (8 * L)) ∨ a = sb + 120) :=
    ((MemExcept.of_mem_eq hmz5_s _).trans (MemExcept.of_memOnlyIn hmemsz fun a h1 h2 => Or.inl ⟨h1, by omega⟩)).trans
      (fun a ha hn => by rw [hfri3 a ha (fun heq => hn (Or.inr heq))]; simp [rdW, MachineState.getMem, hmi2, hmi1])
  have hSJ_i3 : getS i3 (tb + 19 * (8 * L)) L = 0 := by
    have hu : getU i3 (tb + 19 * (8 * L)) L = 0 := by
      rw [show getU i3 (tb + 19 * (8 * L)) L = getU sz (tb + 19 * (8 * L)) L from getU_congr fun l hl => by
        let a := tb + 19 * (8 * L) + 8 * l
        change rdW i3 a = rdW sz a
        rw [hfri3 a (by omega) (by dsimp only [a]; rcases htb_hdr with h|h <;> simp only [hL24] at h ⊢ <;> omega)]
        simp [rdW, MachineState.getMem, hmi2, hmi1], hUsz]
    unfold getS; dsimp only; rw [hu]; simp
  -- 1294..1322: en_sj_loop -> T_SJ = sj
  obtain ⟨sjSt, rsj, hpcsj, hregsj, hmemsj, hSJ_val⟩ :=
    en_sj_loop (B := B) (lp := 1294) (offMul := 2092984) (offAdd := 2092412)
      ctx.he ctx.hm ctx.h_ta ctx.h_sa ctx.h_sb ctx.h_sj ctx.hhdr hL24 hj hj16 hk28
      ctx.he_tb ctx.he_hdr ctx.hm_tb ctx.hm_hdr ctx.htb_hdr ctx.hdet ctx.hgs ctx.hred (by decide)
      ⟨by decide, by decide, by simp [lbl_bi_mul_s]⟩ ⟨by decide, by decide, by simp [lbl_bi_add]⟩
      dec_1294 dec_1295 dec_1296 dec_1297 dec_1298 dec_1299 dec_1300 dec_1301 dec_1302
      dec_1303 dec_1304 dec_1305 dec_1306 dec_1307 dec_1308 dec_1309 dec_1310 dec_1311
      dec_1312 dec_1313 dec_1314 dec_1315 dec_1316 dec_1317 dec_1318 dec_1319 dec_1320 dec_1321 dec_1322
      (k - (j + 1)) (j + 1) s i3 (by omega) (by omega) hpci3
      ((hcs_i3 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1)
      ((hcs_i3 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1)
      ((hcs_i3 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)
      ((hcs_i3 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1)
      ((hcs_i3 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)
      ((hcs_i3 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1)
      ((hcs_i3 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.1)
      (by rw [hmem_i3_s (sb + 112) (by omega) (by simp only [InRange, hL24] at htb_hdr ⊢; rintro (h|h) <;> [rcases htb_hdr with h1|h1 <;> omega; omega])]; exact h112)
      (by rw [hwri3, hx5_i2])
      (fun u hu1 hu2 => ⟨by
        have hle := eAddr_le_end (eBase := eBase) (L := L) (show 0 * k + u < 5 * k + 1 by omega)
        have hge := eAddr_ge eBase k L 0 u
        exact getS_congr fun l hl => hmem_i3_s _ (by omega) (by simp only [InRange, hL24] at he_tb he_hdr hle hge ⊢; rintro (h|h) <;> [rcases he_tb with h1|h1 <;> omega; rcases he_hdr with h1|h1 <;> omega]),
        (htail ⟨u, hu2⟩ (by dsimp; omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩)
      (fun u hu1 hu2 => by
        have hle := triAddr_le_end (mBase := mBase) (L := L) hu2 (by omega : j ≤ u)
        have hge := triAddr_ge mBase L u j
        rw [show getS i3 (triAddr mBase L u j) L = getS s (triAddr mBase L u j) L from
              getS_congr fun l hl => hmem_i3_s _ (by omega) (by simp only [InRange, hL24] at hm_tb hm_hdr hle hge ⊢; rintro (h|h) <;> [rcases hm_tb with h1|h1 <;> omega; rcases hm_hdr with h1|h1 <;> omega])]
        exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2 u j hu2 (by omega))
      (by rw [hSJ_i3]; symm; exact Finset.sum_eq_zero fun u _ => by simp [show ¬(j < u.val ∧ u.val < j + 1) by omega])
      (by rw [hSJ_i3]; simp)
  have hcs_sj : ∀ r, IsCalleeSaved r → r ≠ .x1 → sjSt.getReg r = s.getReg r := fun r hr h1 =>
    (hregsj r hr h1).trans (hcs_i3 r hr h1)
  have hmem_sj_s : MemExcept s sjSt (fun a => EnumTmpNoBest L tb a ∨ EnumHdr sb a) := by
    let P : Nat → Prop := fun a => EnumTmpNoBest L tb a ∨ EnumHdr sb a
    have h1 : MemExcept s i3 P :=
      hmem_i3_s.mono fun a ha => by
        rcases ha with h|h
        · simp only [InRange] at h; exact Or.inl (Or.inr (Or.inl ⟨by omega, by omega⟩))
        · exact Or.inr (by simp [EnumHdr, h])
    have h2 : MemExcept i3 sjSt P :=
      hmemsj.mono fun a ha => by
        rcases ha with h|h|h|h|h
        · simp only [InRange] at h; exact Or.inl (Or.inl ⟨h.1, by omega⟩)
        · simp only [InRange] at h; exact Or.inl (Or.inl ⟨by omega, by omega⟩)
        · simp only [InRange] at h; exact Or.inl (Or.inr (Or.inl ⟨by omega, by omega⟩))
        · exact Or.inr (mulsHdr_to_enumHdr h)
        · exact Or.inr (by simp [EnumHdr, h])
    exact h1.trans h2
  -- 1323..1346: en_dj_block -> T_DM = bD G j
  have h112_sj : rdW sjSt (sb + 112) = BitVec.ofNat 64 j := by
    rw [hmemsj (sb + 112) (by omega) (by simp only [InRange, MulsHdr, hL24] at htb_hdr ⊢; rintro (h|h|h|h|h) <;> first | (rcases htb_hdr with h1|h1 <;> omega) | omega),
        hmem_i3_s (sb + 112) (by omega) (by simp only [InRange, hL24] at htb_hdr ⊢; rintro (h|h) <;> [rcases htb_hdr with h1|h1 <;> omega; omega]), h112]
  obtain ⟨dj, rdj, hpcdj, hregdj, hmemdj, hDM_val⟩ :=
    en_dj_block (G := gramMat B) (lp := 1323) (offCp0 := 2092220) (offCp1 := 2092164)
      ctx.hm ctx.h_tone ctx.h_tdm ctx.hhdr hL24 hj hj16 hk28 ctx.hm_tb (by decide)
      ⟨by decide, by decide, by simp [lbl_bi_copy]⟩ ⟨by decide, by decide, by simp [lbl_bi_copy]⟩
      dec_1323 dec_1324 dec_1325 dec_1326 dec_1327 dec_1328 dec_1329 dec_1330 dec_1331 dec_1332 dec_1333
      dec_1334 dec_1335 dec_1336 dec_1337 dec_1338 dec_1339 dec_1340 dec_1341 dec_1342 dec_1343 dec_1344 dec_1345 dec_1346
      hpcsj
      ((hcs_sj .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1)
      ((hcs_sj .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)
      ((hcs_sj .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1)
      ((hcs_sj .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)
      ((hcs_sj .x24 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.1)
      h112_sj
      (by have hto_lt := ctx.h_tone.lt_pow64
          rw [show getS sjSt (tb + 30 * (8 * L)) L = getS s (tb + 30 * (8 * L)) L from
                getS_congr fun l hl => hmem_sj_s _ (by omega) (by simp only [EnumTmpNoBest, EnumHdr, InRange, hL24] at htb_hdr ⊢; rintro (h|h) <;> [omega; rcases htb_hdr with h1|h1 <;> omega]), hinv.2.2.2.2.2.2.2.2.2.2.2.1])
      (fun u hu => by
        have hle := triAddr_le_end (mBase := mBase) (L := L) hu le_rfl
        have hge := triAddr_ge mBase L u u
        rw [show getS sjSt (triAddr mBase L u u) L = getS s (triAddr mBase L u u) L from
              getS_congr fun l hl => hmem_sj_s _ (by omega) (by simp only [EnumTmpNoBest, EnumHdr, InRange, hL24] at hm_tb hm_hdr hle hge ⊢; rintro (h|h) <;> [rcases hm_tb with h1|h1 <;> omega; rcases hm_hdr with h1|h1 <;> omega])]
        exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2 u u hu le_rfl)
  have hcs_dj : ∀ r, IsCalleeSaved r → r ≠ .x1 → dj.getReg r = s.getReg r := fun r hr h1 =>
    (hregdj r hr h1).trans (hcs_sj r hr h1)
  have h112_dj : rdW dj (sb + 112) = BitVec.ofNat 64 j := by
    rw [hmemdj.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inl (by omega))), h112_sj]
  have hmem_dj_s : MemExcept s dj (fun a => EnumTmpNoBest L tb a ∨ EnumHdr sb a) :=
    hmem_sj_s.trans (MemExcept.of_memOnlyIn hmemdj fun a h1 h2 => Or.inl (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩))))
  have hSJ_dj : getS dj (tb + 19 * (8 * L)) L = sj :=
    (getS_congr fun l hl => hmemdj.rdW_eq (by omega) (Or.inl (by omega))).trans hSJ_val
  have r1 := (GuardedRunsLe.of_exact ((((((((((((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rc1).thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7).thenDo rc8).thenDo rc9).thenDo rc10).thenDo rc11)).thenDo rcm1
  have r2 := (((r1.thenDo (GuardedRunsLe.of_exact (((((rc12.thenDo rz1).thenDo rz2).thenDo rz3).thenDo rz4).thenDo rz5))).thenDo rsz).thenDo (GuardedRunsLe.of_exact ((ri1.thenDo ri2).thenDo ri3))).thenDo rsj |>.thenDo rdj
  exact ⟨dj, r2.mono (by unfold cEnFresh1a; have : (k - (j + 1)) * cEnSjStep L ≤ k * cEnSjStep L := Nat.mul_le_mul_right _ (by omega); omega)
    (by simp only [instructionCycles]; unfold cEnFresh1a; have : (k - (j + 1)) * cEnSjStep L ≤ k * cEnSjStep L := Nat.mul_le_mul_right _ (by omega); omega),
    hpcdj, hcs_dj, hmem_dj_s, h112_dj, hSJ_dj, hDM_val⟩

private theorem en_fresh_part1b {regions : MemoryRegions} {bBase mBase eBase k L sb tb j : Nat}
    {B : Fin k → Fin k → Int} (ctx : EnumCtx regions bBase mBase eBase k L sb tb B)
    (hj : j < k) (hj16 : j < 16) {dj : State} {sj bestSq : Int}
    (hpcdj : dj.pc = BitVec.ofNat 64 (4096 + 4 * 1347))
    (hinv : EnumInv ctx dj)
    (h112_dj : rdW dj (sb + 112) = BitVec.ofNat 64 j)
    (hSJ_val : getS dj (tb + 19 * (8 * L)) L = sj)
    (hDM_val : getS dj (tb + 31 * (8 * L)) L = bD (gramMat B) j)
    (hbest_ub : bestSq ≤ 2 ^ 51)
    (hf_pos : 0 < readE dj eBase k L 4 (j + 1))
    (hf_ub : readE dj eBase k L 4 (j + 1) ≤ bestSq * bD (gramMat B) (j + 1)) :
    let G := gramMat B
    let fjp1 := readE dj eBase k L 4 (j + 1)
    let rad : Int := (Nat.sqrt (fjp1 * bD G j - 1).toNat : Int)
    ∃ sf : State,
      GuardedRunsLe regions dj sf (cEnFresh1b L) (cEnFresh1b L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1408) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = dj.getReg r) ∧
      MemExcept dj sf (fun a => EnumTmpNoBest L tb a ∨ EnumHdr sb a) ∧
      rdW sf (sb + 112) = BitVec.ofNat 64 j ∧
      getS sf (tb + 19 * (8 * L)) L = sj ∧
      getS sf (tb + 18 * (8 * L)) L = rad ∧
      getS sf (tb + 32 * (8 * L)) L = bD G (j + 1) := by
  let s := dj
  let G := gramMat B
  let fjp1 := readE dj eBase k L 4 (j + 1)
  let rad : Int := (Nat.sqrt (fjp1 * bD G j - 1).toNat : Int)
  have hL24 := ctx.hL24; have hk1 := ctx.hk1; have hk28 := ctx.hk28; have hLpos : 0 < L := by omega
  have he_tb := ctx.he_tb; have he_hdr := ctx.he_hdr; have hm_tb := ctx.hm_tb; have hm_hdr := ctx.hm_hdr; have htb_hdr := ctx.htb_hdr
  have hh_lt := ctx.hhdr.lt_pow64
  have h112r := ctx.hhdr.toRead.word (show 14 < 32 by decide)
  have hhe : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by
    have h := ctx.he.lt_pow64; rwa [show 8 * ((5 * k + 1) * L) = (5 * k + 1) * (8 * L) by ring] at h
  have hhm : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
    have h := ctx.hm.lt_pow64; rwa [show 8 * (k * (k + 1) / 2 * L) = k * (k + 1) / 2 * (8 * L) by ring] at h
  have hta_lt := ctx.h_ta.lt_pow64; have hrad_lt := ctx.h_rad.lt_pow64
  have hsj_lt := ctx.h_sj.lt_pow64; have hrhs_lt := ctx.h_rhs.lt_pow64
  have htdm_lt := ctx.h_tdm.lt_pow64; have hdm1_lt := ctx.h_dm1.lt_pow64
  have hd_j_pos : 0 < bD G j := bD_gram_pos B ctx.hdet (by omega)
  have hd_jp1_pos : 0 < bD G (j + 1) := bD_gram_pos B ctx.hdet (by omega)
  have hd_j_le : bD G j ≤ 2 ^ 816 := (enum_bD_le B ctx.hdet ctx.hgs (by omega)).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  have hd_jp1_le : bD G (j + 1) ≤ 2 ^ 816 := (enum_bD_le B ctx.hdet ctx.hgs (by omega)).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  have hf_le867 : fjp1 ≤ 2 ^ 867 := by
    have h1 : bestSq * bD G (j + 1) ≤ 2 ^ 51 * 2 ^ 816 := mul_le_mul hbest_ub hd_jp1_le hd_jp1_pos.le (by positivity)
    exact hf_ub.trans (h1.trans (by rw [← pow_add]))
  have hprod_pos : 0 < fjp1 * bD G j := mul_pos hf_pos hd_j_pos
  have hprod_le1408 : fjp1 * bD G j ≤ 2 ^ 1683 :=
    (mul_le_mul hf_le867 hd_j_le hd_j_pos.le (by positivity)).trans (by rw [← pow_add])
  have hcs_dj : ∀ r, IsCalleeSaved r → r ≠ .x1 → dj.getReg r = s.getReg r := fun _ _ _ => rfl
  have hmem_dj_s : MemExcept s dj (fun a => EnumTmpNoBest L tb a ∨ EnumHdr sb a) := MemExcept.of_mem_eq rfl _
  -- 1347..1361: bi_mul_s(T_RHS, &f_arr[j+1], T_DM, L) -> T_RHS = f_{j+1} * d_j
  obtain ⟨m1, rm1, hpcm1, hmm1, hx5_m1, hrm1⟩ := step_ld_ex (regions := regions) (s := dj) (idx := 1347) (addr := sb + 112) (by omega) hpcdj dec_1347 (by rw [(hcs_dj .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
  obtain ⟨m2, rm2, hpcm2, hmm2, hx5_m2, hrm2⟩ := step_alu_ex (regions := regions) (s := m1) (idx := 1348) (rd := .x5) (val := BitVec.ofNat 64 (j + 1)) (by omega) hpcm1 dec_1348 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_m1, h112_dj, bv64_add_one (by omega)]) (by decide)
  obtain ⟨m3, rm3, hpcm3, hmm3, hx28_m3, hrm3⟩ := step_alu_ex (regions := regions) (s := m2) (idx := 1349) (rd := .x28) (val := 4#64) (by omega) hpcm2 dec_1349 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨m4, rm4, hpcm4, hmm4, hx28_m4, hrm4⟩ := step_alu_ex (regions := regions) (s := m3) (idx := 1350) (rd := .x28) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 k) (by omega) hpcm3 dec_1350 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m3, (hrm3 .x8 (by decide)).trans ((hrm2 .x8 (by decide)).trans ((hrm1 .x8 (by decide)).trans ((hcs_dj .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1)))]) (by decide)
  obtain ⟨m5, rm5, hpcm5, hmm5, hx28_m5, hrm5⟩ := step_alu_ex (regions := regions) (s := m4) (idx := 1351) (rd := .x28) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 k + BitVec.ofNat 64 (j + 1)) (by omega) hpcm4 dec_1351 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m4, (hrm4 .x5 (by decide)).trans ((hrm3 .x5 (by decide)).trans hx5_m2)]) (by decide)
  obtain ⟨m6, rm6, hpcm6, hmm6, hx28_m6, hrm6⟩ := step_alu_ex (regions := regions) (s := m5) (idx := 1352) (rd := .x28) (val := (BitVec.ofNat 64 4 * BitVec.ofNat 64 k + BitVec.ofNat 64 (j + 1)) * BitVec.ofNat 64 (8 * L)) (by omega) hpcm5 dec_1352 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m5, (hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans ((hcs_dj .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)))))]) (by decide)
  obtain ⟨m7, rm7, hpcm7, hmm7, hx11_m7, hrm7⟩ := step_alu_ex (regions := regions) (s := m6) (idx := 1353) (rd := .x11) (val := BitVec.ofNat 64 (eAddr eBase k L 4 (j + 1))) (by omega) hpcm6 dec_1353 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm6 .x23 (by decide)).trans ((hrm5 .x23 (by decide)).trans ((hrm4 .x23 (by decide)).trans ((hrm3 .x23 (by decide)).trans ((hrm2 .x23 (by decide)).trans ((hrm1 .x23 (by decide)).trans ((hcs_dj .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1)))))), hx28_m6, bv64_eAddr_eq]) (by decide)
  have hcs_m7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m7.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrm7 r hn.2.1).trans ((hrm6 r hn.2.2).trans ((hrm5 r hn.2.2).trans ((hrm4 r hn.2.2).trans ((hrm3 r hn.2.2).trans ((hrm2 r hn.1).trans ((hrm1 r hn.1).trans (hcs_dj r hr h1)))))))
  obtain ⟨m8, rm8, hpcm8, hmm8, hx10_m8, hrm8⟩ := step_alu_ex (regions := regions) (s := m7) (idx := 1354) (rd := .x10) (val := 20#64) (by omega) hpcm7 dec_1354 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨m9, rm9, hpcm9, hmm9, hx10_m9, hrm9⟩ := step_alu_ex (regions := regions) (s := m8) (idx := 1355) (rd := .x10) (val := BitVec.ofNat 64 (20 * (8 * L))) (by omega) hpcm8 dec_1355 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_m8, (hrm8 .x18 (by decide)).trans ((hcs_m7 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1), show (20#64 : BitVec 64) = BitVec.ofNat 64 20 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨m10, rm10, hpcm10, hmm10, hx10_m10, hrm10⟩ := step_alu_ex (regions := regions) (s := m9) (idx := 1356) (rd := .x10) (val := BitVec.ofNat 64 (tb + 20 * (8 * L))) (by omega) hpcm9 dec_1356 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm9 .x22 (by decide)).trans ((hrm8 .x22 (by decide)).trans ((hcs_m7 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)), hx10_m9, bv64_add]) (by decide)
  obtain ⟨m11, rm11, hpcm11, hmm11, hx12_m11, hrm11⟩ := step_alu_ex (regions := regions) (s := m10) (idx := 1357) (rd := .x12) (val := 31#64) (by omega) hpcm10 dec_1357 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨m12, rm12, hpcm12, hmm12, hx12_m12, hrm12⟩ := step_alu_ex (regions := regions) (s := m11) (idx := 1358) (rd := .x12) (val := BitVec.ofNat 64 (31 * (8 * L))) (by omega) hpcm11 dec_1358 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_m11, (hrm11 .x18 (by decide)).trans ((hrm10 .x18 (by decide)).trans ((hrm9 .x18 (by decide)).trans ((hrm8 .x18 (by decide)).trans ((hcs_m7 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)))), show (31#64 : BitVec 64) = BitVec.ofNat 64 31 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨m13, rm13, hpcm13, hmm13, hx12_m13, hrm13⟩ := step_alu_ex (regions := regions) (s := m12) (idx := 1359) (rd := .x12) (val := BitVec.ofNat 64 (tb + 31 * (8 * L))) (by omega) hpcm12 dec_1359 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm12 .x22 (by decide)).trans ((hrm11 .x22 (by decide)).trans ((hrm10 .x22 (by decide)).trans ((hrm9 .x22 (by decide)).trans ((hrm8 .x22 (by decide)).trans ((hcs_m7 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1))))), hx12_m12, bv64_add]) (by decide)
  obtain ⟨m14, rm14, hpcm14, hmm14, hx13_m14, hrm14⟩ := step_alu_ex (regions := regions) (s := m13) (idx := 1360) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcm13 dec_1360 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm13 .x9 (by decide)).trans ((hrm12 .x9 (by decide)).trans ((hrm11 .x9 (by decide)).trans ((hrm10 .x9 (by decide)).trans ((hrm9 .x9 (by decide)).trans ((hrm8 .x9 (by decide)).trans ((hcs_m7 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1)))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨m15, rm15, hpcm15, hmm15, hx1_m15, hrm15⟩ := step_jal_ex (regions := regions) (s := m14) (idx := 1361) (target := lbl_bi_mul_s) (by omega) hpcm14 dec_1361 (pc_jal_bwd (off := 2092784) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
  have hmm15_dj : m15.mem = dj.mem := hmm15.trans (hmm14.trans (hmm13.trans (hmm12.trans (hmm11.trans (hmm10.trans (hmm9.trans (hmm8.trans (hmm7.trans (hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1)))))))))))))
  have hcs_m15 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m15.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrm15 r h1).trans ((hrm14 r hn.2.2).trans ((hrm13 r hn.2.1).trans ((hrm12 r hn.2.1).trans ((hrm11 r hn.2.1).trans ((hrm10 r hn.1).trans ((hrm9 r hn.1).trans ((hrm8 r hn.1).trans (hcs_m7 r hr h1))))))))
  obtain ⟨rhsSt, rrhs, hpcrhs, hregrhs, hmemrhs, hSrhs⟩ :=
    run_bi_mul_s ctx.h_rhs (eAddr_buf ctx.he (show 4 * k + (j + 1) < 5 * k + 1 by omega)).toRead ctx.h_tdm.toRead
      ctx.h_sa ctx.h_sb ctx.hhdr hLpos (by omega) (by omega)
      (Or.inr (by omega))
      (eAddr_disj_slot ctx.he_tb (show 4 * k + (j + 1) < 5 * k + 1 by omega) (slot := 9) (w := 8) (by decide)).symm
      (Or.inl (by omega)) (Or.inl (by omega))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (eAddr_disj_hdr ctx.he_hdr (show 4 * k + (j + 1) < 5 * k + 1 by omega))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      hpcm15 hx1_m15
      ((hrm15 .x10 (by decide)).trans ((hrm14 .x10 (by decide)).trans ((hrm13 .x10 (by decide)).trans ((hrm12 .x10 (by decide)).trans ((hrm11 .x10 (by decide)).trans hx10_m10)))))
      ((hrm15 .x11 (by decide)).trans ((hrm14 .x11 (by decide)).trans ((hrm13 .x11 (by decide)).trans ((hrm12 .x11 (by decide)).trans ((hrm11 .x11 (by decide)).trans ((hrm10 .x11 (by decide)).trans ((hrm9 .x11 (by decide)).trans ((hrm8 .x11 (by decide)).trans hx11_m7))))))))
      ((hrm15 .x12 (by decide)).trans ((hrm14 .x12 (by decide)).trans hx12_m13))
      ((hrm15 .x13 (by decide)).trans hx13_m14)
      ((hcs_m15 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)
      ((hcs_m15 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1)
      ((hcs_m15 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)
  have hcs_rhs : ∀ r, IsCalleeSaved r → r ≠ .x1 → rhsSt.getReg r = s.getReg r := fun r hr h1 =>
    (hregrhs r hr).trans (hcs_m15 r hr h1)
  have hRHS_val : getS rhsSt (tb + 20 * (8 * L)) (2 * L) = fjp1 * bD G j := by
    have hf_m15 : getS m15 (eAddr eBase k L 4 (j + 1)) L = fjp1 :=
      getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmm15_dj]
    have hd_m15 : getS m15 (tb + 31 * (8 * L)) L = bD G j :=
      (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmm15_dj]).trans hDM_val
    rw [hSrhs, hf_m15, hd_m15]
  have hmem_rhs_s : MemExcept s rhsSt (fun a => EnumTmpNoBest L tb a ∨ EnumHdr sb a) := by
    let P : Nat → Prop := fun a => EnumTmpNoBest L tb a ∨ EnumHdr sb a
    have h1 : MemExcept dj rhsSt P :=
      (MemExcept.of_mem_eq hmm15_dj _).trans (hmemrhs.mono fun a ha => by
        rcases ha with h|h|h
        · simp only [InRange] at h; exact Or.inl (Or.inr (Or.inl ⟨by omega, by omega⟩))
        · exact Or.inr (mulsHdr_to_enumHdr h)
        · simp only [InRange] at h; exact Or.inl (Or.inl ⟨by omega, by omega⟩))
    exact hmem_dj_s.trans h1
  -- 1362..1370: bi_cmp_s(T_RHS, T_ZERO, 2*L) -> > 0, so BGE 1370 not taken
  obtain ⟨k1, rk1, hpck1, hmk1, hx10_k1, hrk1⟩ := step_alu_ex (regions := regions) (s := rhsSt) (idx := 1362) (rd := .x10) (val := 20#64) (by omega) hpcrhs dec_1362 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨k2, rk2, hpck2, hmk2, hx10_k2, hrk2⟩ := step_alu_ex (regions := regions) (s := k1) (idx := 1363) (rd := .x10) (val := BitVec.ofNat 64 (20 * (8 * L))) (by omega) hpck1 dec_1363 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_k1, (hrk1 .x18 (by decide)).trans ((hcs_rhs .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1), show (20#64 : BitVec 64) = BitVec.ofNat 64 20 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨k3, rk3, hpck3, hmk3, hx10_k3, hrk3⟩ := step_alu_ex (regions := regions) (s := k2) (idx := 1364) (rd := .x10) (val := BitVec.ofNat 64 (tb + 20 * (8 * L))) (by omega) hpck2 dec_1364 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrk2 .x22 (by decide)).trans ((hrk1 .x22 (by decide)).trans ((hcs_rhs .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)), hx10_k2, bv64_add]) (by decide)
  obtain ⟨k4, rk4, hpck4, hmk4, hx11_k4, hrk4⟩ := step_alu_ex (regions := regions) (s := k3) (idx := 1365) (rd := .x11) (val := 28#64) (by omega) hpck3 dec_1365 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨k5, rk5, hpck5, hmk5, hx11_k5, hrk5⟩ := step_alu_ex (regions := regions) (s := k4) (idx := 1366) (rd := .x11) (val := BitVec.ofNat 64 (28 * (8 * L))) (by omega) hpck4 dec_1366 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_k4, (hrk4 .x18 (by decide)).trans ((hrk3 .x18 (by decide)).trans ((hrk2 .x18 (by decide)).trans ((hrk1 .x18 (by decide)).trans ((hcs_rhs .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)))), show (28#64 : BitVec 64) = BitVec.ofNat 64 28 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨k6, rk6, hpck6, hmk6, hx11_k6, hrk6⟩ := step_alu_ex (regions := regions) (s := k5) (idx := 1367) (rd := .x11) (val := BitVec.ofNat 64 (tb + 28 * (8 * L))) (by omega) hpck5 dec_1367 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrk5 .x22 (by decide)).trans ((hrk4 .x22 (by decide)).trans ((hrk3 .x22 (by decide)).trans ((hrk2 .x22 (by decide)).trans ((hrk1 .x22 (by decide)).trans ((hcs_rhs .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1))))), hx11_k5, bv64_add]) (by decide)
  obtain ⟨k7, rk7, hpck7, hmk7, hx12_k7, hrk7⟩ := step_alu_ex (regions := regions) (s := k6) (idx := 1368) (rd := .x12) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpck6 dec_1368 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrk6 .x9 (by decide)).trans ((hrk5 .x9 (by decide)).trans ((hrk4 .x9 (by decide)).trans ((hrk3 .x9 (by decide)).trans ((hrk2 .x9 (by decide)).trans ((hrk1 .x9 (by decide)).trans ((hcs_rhs .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1)))))), bv64_slli1_en (by omega)]) (by decide)
  obtain ⟨k8, rk8, hpck8, hmk8, hx1_k8, hrk8⟩ := step_jal_ex (regions := regions) (s := k7) (idx := 1369) (target := lbl_bi_cmp_s) (by omega) hpck7 dec_1369 (pc_jal_bwd (off := 2092400) (by decide) (by decide) (by omega) (by simp [lbl_bi_cmp_s])) (by decide)
  have hmk8_rhs : k8.mem = rhsSt.mem := hmk8.trans (hmk7.trans (hmk6.trans (hmk5.trans (hmk4.trans (hmk3.trans (hmk2.trans hmk1))))))
  obtain ⟨cm2, rcm2, hpccm2, hmcm2, hregcm2, hx10_cm2⟩ :=
    run_bi_cmp_s ctx.h_rhs.toRead ctx.h_tzero (by omega) (by omega) (by omega) hpck8 hx1_k8
      ((hrk8 .x10 (by decide)).trans ((hrk7 .x10 (by decide)).trans ((hrk6 .x10 (by decide)).trans ((hrk5 .x10 (by decide)).trans ((hrk4 .x10 (by decide)).trans hx10_k3)))))
      ((hrk8 .x11 (by decide)).trans ((hrk7 .x11 (by decide)).trans hx11_k6))
      ((hrk8 .x12 (by decide)).trans hx12_k7)
  have hcm2_val : cm2.getReg .x10 = 1#64 := by
    have htz_k8 : getS k8 (tb + 28 * (8 * L)) (2 * L) = 0 := by
      have htz_lt := ctx.h_tzero.lt_pow64
      rw [show getS k8 (tb + 28 * (8 * L)) (2 * L) = getS s (tb + 28 * (8 * L)) (2 * L) from getS_congr fun l hl => by
        let a := tb + 28 * (8 * L) + 8 * l
        change rdW k8 a = rdW s a
        rw [show rdW k8 a = rdW rhsSt a by simp [rdW, MachineState.getMem, hmk8_rhs]]
        exact hmem_rhs_s a (by omega) (by dsimp only [a]; simp only [EnumTmpNoBest, EnumHdr, InRange, hL24] at htb_hdr ⊢; rintro (h|h) <;> [omega; rcases htb_hdr with h1|h1 <;> omega]), hinv.2.2.2.2.2.2.2.2.2.1]
    rw [hx10_cm2,
        show getS k8 (tb + 20 * (8 * L)) (2 * L) = getS rhsSt (tb + 20 * (8 * L)) (2 * L) from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmk8_rhs], hRHS_val, htz_k8]
    rw [ite_eq_right (by omega : ¬(fjp1 * bD G j < 0)), ite_eq_left hprod_pos]
  obtain ⟨k9, rk9, hpck9, hmk9, hrk9⟩ := step_br_ex (regions := regions) (s := cm2) (idx := 1370) (target := 1371) (by omega) hpccm2 dec_1370 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [getReg_x0, hcm2_val]; simp only [show (0#64).slt 1#64 = true by decide, not_true_eq_false, ite_false, hpccm2]; exact congrArg cm2.setPC (pc_add4 1370))
  have hmk9_rhs : k9.mem = rhsSt.mem := hmk9.trans (hmcm2.trans hmk8_rhs)
  have hcs_k9 : ∀ r, IsCalleeSaved r → r ≠ .x1 → k9.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrk9 r).trans ((hregcm2 r hn.1 hn.2.1).trans ((hrk8 r h1).trans ((hrk7 r hn.2.2.2).trans ((hrk6 r hn.2.2.1).trans ((hrk5 r hn.2.2.1).trans ((hrk4 r hn.2.2.1).trans ((hrk3 r hn.2.1).trans ((hrk2 r hn.2.1).trans ((hrk1 r hn.2.1).trans (hcs_rhs r hr h1))))))))))
  -- 1371..1376: bi_copy(T_A, T_RHS, 2*L)
  obtain ⟨cp1, rcp1, hpccp1, hmcp1, hx10_cp1, hrcp1⟩ := step_alu_ex (regions := regions) (s := k9) (idx := 1371) (rd := .x10) (val := BitVec.ofNat 64 tb) (by omega) hpck9 dec_1371 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hcs_k9 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨cp2, rcp2, hpccp2, hmcp2, hx11_cp2, hrcp2⟩ := step_alu_ex (regions := regions) (s := cp1) (idx := 1372) (rd := .x11) (val := 20#64) (by omega) hpccp1 dec_1372 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨cp3, rcp3, hpccp3, hmcp3, hx11_cp3, hrcp3⟩ := step_alu_ex (regions := regions) (s := cp2) (idx := 1373) (rd := .x11) (val := BitVec.ofNat 64 (20 * (8 * L))) (by omega) hpccp2 dec_1373 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_cp2, (hrcp2 .x18 (by decide)).trans ((hrcp1 .x18 (by decide)).trans ((hcs_k9 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)), show (20#64 : BitVec 64) = BitVec.ofNat 64 20 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨cp4, rcp4, hpccp4, hmcp4, hx11_cp4, hrcp4⟩ := step_alu_ex (regions := regions) (s := cp3) (idx := 1374) (rd := .x11) (val := BitVec.ofNat 64 (tb + 20 * (8 * L))) (by omega) hpccp3 dec_1374 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrcp3 .x22 (by decide)).trans ((hrcp2 .x22 (by decide)).trans ((hrcp1 .x22 (by decide)).trans ((hcs_k9 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1))), hx11_cp3, bv64_add]) (by decide)
  obtain ⟨cp5, rcp5, hpccp5, hmcp5, hx12_cp5, hrcp5⟩ := step_alu_ex (regions := regions) (s := cp4) (idx := 1375) (rd := .x12) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpccp4 dec_1375 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrcp4 .x9 (by decide)).trans ((hrcp3 .x9 (by decide)).trans ((hrcp2 .x9 (by decide)).trans ((hrcp1 .x9 (by decide)).trans ((hcs_k9 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1)))), bv64_slli1_en (by omega)]) (by decide)
  obtain ⟨cp6, rcp6, hpccp6, hmcp6, hx1_cp6, hrcp6⟩ := step_jal_ex (regions := regions) (s := cp5) (idx := 1376) (target := lbl_bi_copy) (by omega) hpccp5 dec_1376 (pc_jal_bwd (off := 2092044) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hmcp6_rhs : cp6.mem = rhsSt.mem := (hmcp6.trans (hmcp5.trans (hmcp4.trans (hmcp3.trans (hmcp2.trans hmcp1))))).trans hmk9_rhs
  obtain ⟨ta1, rta1, hpcta1, hregta1, hmemta1, _, hSta1⟩ :=
    run_bi_copy ctx.h_ta ctx.h_rhs.toRead (Or.inr (Or.inl (by omega))) (by omega) (by omega) hpccp6 hx1_cp6
      ((hrcp6 .x10 (by decide)).trans ((hrcp5 .x10 (by decide)).trans ((hrcp4 .x10 (by decide)).trans ((hrcp3 .x10 (by decide)).trans ((hrcp2 .x10 (by decide)).trans hx10_cp1)))))
      ((hrcp6 .x11 (by decide)).trans ((hrcp5 .x11 (by decide)).trans hx11_cp4))
      ((hrcp6 .x12 (by decide)).trans hx12_cp5)
  have hcs_ta1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → ta1.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregta1 r hn.1).trans ((hrcp6 r h1).trans ((hrcp5 r hn.2.2.2).trans ((hrcp4 r hn.2.2.1).trans ((hrcp3 r hn.2.2.1).trans ((hrcp2 r hn.2.2.1).trans ((hrcp1 r hn.2.1).trans (hcs_k9 r hr h1)))))))
  have hTA_val1 : getU ta1 tb (2 * L) = (fjp1 * bD G j).toNat := by
    have hS : getS ta1 tb (2 * L) = fjp1 * bD G j := by
      rw [hSta1, show getS cp6 (tb + 20 * (8 * L)) (2 * L) = getS rhsSt (tb + 20 * (8 * L)) (2 * L) from
            getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmcp6_rhs], hRHS_val]
    have hU := getU_of_getS_nonneg (by omega : 0 < 2 * L) (by rw [hS]; exact hprod_pos.le)
    rw [hS] at hU; omega
  -- 1377..1390: en_m1_loop -> T_A = f_{j+1} * d_j - 1
  obtain ⟨m1a, rm1a, hpcm1a, hmm1a, hx5_m1a, hrm1a⟩ := step_alu_ex (regions := regions) (s := ta1) (idx := 1377) (rd := .x5) (val := BitVec.ofNat 64 tb) (by omega) hpcta1 dec_1377 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hcs_ta1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨m1b, rm1b, hpcm1b, hmm1b, hx6_m1b, hrm1b⟩ := step_alu_ex (regions := regions) (s := m1a) (idx := 1378) (rd := .x6) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpcm1a dec_1378 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm1a .x9 (by decide)).trans ((hcs_ta1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1), bv64_slli1_en (by omega)]) (by decide)
  obtain ⟨m1c, rm1c, hpcm1c, hmm1c, hx7_m1c, hrm1c⟩ := step_alu_ex (regions := regions) (s := m1b) (idx := 1379) (rd := .x7) (val := 1#64) (by omega) hpcm1b dec_1379 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
  obtain ⟨m1d, rm1d, hpcm1d, hmm1d, hx28_m1d, hrm1d⟩ := step_alu_ex (regions := regions) (s := m1c) (idx := 1380) (rd := .x28) (val := 0#64) (by omega) hpcm1c dec_1380 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  have hmm1d_ta1 : m1d.mem = ta1.mem := hmm1d.trans (hmm1c.trans (hmm1b.trans hmm1a))
  obtain ⟨ta2, rta2, hpcta2, hregta2, hmemta2, bf, hbf1, hbf_eq⟩ :=
    en_m1_loop ctx.h_ta (by omega) (2 * L) 0 1 ta1 m1d (by omega) le_rfl hpcm1d
      ((hrm1d .x5 (by decide)).trans ((hrm1c .x5 (by decide)).trans ((hrm1b .x5 (by decide)).trans hx5_m1a)))
      ((hrm1d .x6 (by decide)).trans ((hrm1c .x6 (by decide)).trans hx6_m1b))
      ((hrm1d .x7 (by decide)).trans hx7_m1c) hx28_m1d
      (fun _ _ _ => by simp [rdW, MachineState.getMem, hmm1d_ta1]) (by simp [getU])
  have hcs_ta2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → ta2.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregta2 r hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2.1 hn.2.2.2.2.2.2).trans
      ((hrm1d r hn.2.2.2.1).trans ((hrm1c r hn.2.2.1).trans ((hrm1b r hn.2.1).trans ((hrm1a r hn.1).trans (hcs_ta1 r hr h1)))))
  have hTA_val2 : getU ta2 tb (2 * L) = (fjp1 * bD G j - 1).toNat := by
    have hlt_ta2 := getU_lt ta2 tb (2 * L)
    have hbf0 : bf = 0 := by
      by_contra hne; have : 1 ≤ bf := by omega
      have hge : 2 ^ (64 * (2 * L)) ≤ bf * 2 ^ (64 * (2 * L)) := Nat.le_mul_of_pos_left _ (by omega)
      rw [hTA_val1] at hbf_eq; omega
    rw [hbf0, zero_mul, add_zero, hTA_val1] at hbf_eq; omega
  -- 1391..1395: bi_isqrt(T_RAD, T_A, L) -> T_RAD = rad
  obtain ⟨q1, rq1, hpcq1, hmq1, hx10_q1, hrq1⟩ := step_alu_ex (regions := regions) (s := ta2) (idx := 1391) (rd := .x10) (val := 18#64) (by omega) hpcta2 dec_1391 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨q2, rq2, hpcq2, hmq2, hx10_q2, hrq2⟩ := step_alu_ex (regions := regions) (s := q1) (idx := 1392) (rd := .x10) (val := BitVec.ofNat 64 (18 * (8 * L))) (by omega) hpcq1 dec_1392 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_q1, (hrq1 .x18 (by decide)).trans ((hcs_ta2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1), show (18#64 : BitVec 64) = BitVec.ofNat 64 18 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨q3, rq3, hpcq3, hmq3, hx10_q3, hrq3⟩ := step_alu_ex (regions := regions) (s := q2) (idx := 1393) (rd := .x10) (val := BitVec.ofNat 64 (tb + 18 * (8 * L))) (by omega) hpcq2 dec_1393 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrq2 .x22 (by decide)).trans ((hrq1 .x22 (by decide)).trans ((hcs_ta2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)), hx10_q2, bv64_add]) (by decide)
  obtain ⟨q4, rq4, hpcq4, hmq4, hx11_q4, hrq4⟩ := step_alu_ex (regions := regions) (s := q3) (idx := 1394) (rd := .x11) (val := BitVec.ofNat 64 tb) (by omega) hpcq3 dec_1394 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrq3 .x22 (by decide)).trans ((hrq2 .x22 (by decide)).trans ((hrq1 .x22 (by decide)).trans ((hcs_ta2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨q5, rq5, hpcq5, hmq5, hx1_q5, hrq5⟩ := step_jal_ex (regions := regions) (s := q4) (idx := 1395) (target := lbl_bi_isqrt) (by omega) hpcq4 dec_1395 (pc_jal_bwd (off := 2094364) (by decide) (by decide) (by omega) (by simp [lbl_bi_isqrt])) (by decide)
  have hmq5_ta2 : q5.mem = ta2.mem := hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans hmq1)))
  have hcs_q5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → q5.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrq5 r h1).trans ((hrq4 r hn.2).trans ((hrq3 r hn.1).trans ((hrq2 r hn.1).trans ((hrq1 r hn.1).trans (hcs_ta2 r hr h1)))))
  obtain ⟨sqSt, rsq, hpcsq, hregsq, hmemsq, hUsq⟩ :=
    run_bi_isqrt ctx.h_rad ctx.h_ta.toRead ctx.h_cand ctx.h_c2 ctx.hhdr hLpos (by omega) (by omega)
      (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) Or.inr)
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      hpcq5 hx1_q5
      ((hrq5 .x10 (by decide)).trans ((hrq4 .x10 (by decide)).trans hx10_q3))
      ((hrq5 .x11 (by decide)).trans hx11_q4)
      ((hcs_q5 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1)
      ((hcs_q5 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)
      ((hcs_q5 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1)
      ((hcs_q5 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)
  have hcs_sq : ∀ r, IsCalleeSaved r → r ≠ .x1 → sqSt.getReg r = s.getReg r := fun r hr h1 =>
    (hregsq r hr).trans (hcs_q5 r hr h1)
  have hRAD_sq : getS sqSt (tb + 18 * (8 * L)) L = rad := by
    have hU : getU sqSt (tb + 18 * (8 * L)) L = Nat.sqrt (fjp1 * bD G j - 1).toNat := by
      rw [hUsq, show getU q5 tb (2 * L) = getU ta2 tb (2 * L) from
            getU_congr fun _ _ => by simp [rdW, MachineState.getMem, hmq5_ta2], hTA_val2]
    have hlt : Nat.sqrt (fjp1 * bD G j - 1).toNat < 2 ^ (64 * L - 1) := by
      have h1 : (fjp1 * bD G j - 1).toNat ≤ 2 ^ 1684 := by
        have hstep : (fjp1 * bD G j - 1).toNat ≤ 2 ^ 1683 := by omega
        exact hstep.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      have h2 : Nat.sqrt (fjp1 * bD G j - 1).toNat ≤ 2 ^ 842 := nat_sqrt_le_pow842 h1
      have h3 : 2 ^ 842 < 2 ^ (64 * L - 1) := by rw [hL24]; exact Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    exact (getS_of_getU_nonneg hLpos (by rw [hU]; exact hlt)).trans (by rw [hU])
  have hmem_sq_s : MemExcept s sqSt (fun a => EnumTmpNoBest L tb a ∨ EnumHdr sb a) := by
    let P : Nat → Prop := fun a => EnumTmpNoBest L tb a ∨ EnumHdr sb a
    have h1 : MemExcept rhsSt ta1 P := (MemExcept.of_mem_eq hmcp6_rhs _).trans (MemExcept.of_memOnlyIn hmemta1 fun a h1 h2 => Or.inl (Or.inl ⟨h1, by omega⟩))
    have h2 : MemExcept ta1 ta2 P := (MemExcept.of_mem_eq hmm1d_ta1 _).trans (MemExcept.of_memOnlyIn hmemta2 fun a h1 h2 => Or.inl (Or.inl ⟨by omega, by omega⟩))
    have h3 : MemExcept ta2 sqSt P := (MemExcept.of_mem_eq hmq5_ta2 _).trans (hmemsq.mono fun a ha => isqrtMod_to_enumTmpNoBest ha)
    exact hmem_rhs_s.trans (h1.trans (h2.trans h3))
  have h112_sq : rdW sqSt (sb + 112) = BitVec.ofNat 64 j := by
    let a := sb + 112
    change rdW sqSt a = _
    rw [hmemsq a (by omega) (by simp only [IsqrtMod, InRange, hL24] at htb_hdr ⊢; rintro (h|h|h|h|h|h|h|h) <;> first | (rcases htb_hdr with h1|h1 <;> omega) | omega),
        show rdW q5 a = rdW ta2 a by simp [rdW, MachineState.getMem, hmq5_ta2],
        hmemta2.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inl (by omega))),
        show rdW m1d a = rdW ta1 a by simp [rdW, MachineState.getMem, hmm1d_ta1],
        hmemta1.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inl (by omega))),
        show rdW cp6 a = rdW rhsSt a by simp [rdW, MachineState.getMem, hmcp6_rhs],
        hmemrhs a (by omega) (by simp only [InRange, MulsHdr, hL24] at htb_hdr ⊢; rintro (h|h|h) <;> first | (rcases htb_hdr with h1|h1 <;> omega) | omega),
        show rdW m15 a = rdW dj a by simp [rdW, MachineState.getMem, hmm15_dj], h112_dj]
  -- 1396..1407: bi_copy(T_DM1, &M[j][j], L) -> T_DM1 = bD G (j + 1)
  obtain ⟨d1, rd1, hpcd1, hmd1, hx5_d1, hrd1⟩ := step_ld_ex (regions := regions) (s := sqSt) (idx := 1396) (addr := sb + 112) (by omega) hpcsq dec_1396 (by rw [(hcs_sq .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
  obtain ⟨d2, rd2, hpcd2, hmd2, hx28_d2, hrd2⟩ := step_alu_ex (regions := regions) (s := d1) (idx := 1397) (rd := .x28) (val := BitVec.ofNat 64 j + 1#64) (by omega) hpcd1 dec_1397 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_d1, h112_sq, sext12_one]) (by decide)
  obtain ⟨d3, rd3, hpcd3, hmd3, hx28_d3, hrd3⟩ := step_alu_ex (regions := regions) (s := d2) (idx := 1398) (rd := .x28) (val := BitVec.ofNat 64 j * (BitVec.ofNat 64 j + 1#64)) (by omega) hpcd2 dec_1398 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd2 .x5 (by decide)).trans (hx5_d1.trans h112_sq), hx28_d2]) (by decide)
  obtain ⟨d4, rd4, hpcd4, hmd4, hx28_d4, hrd4⟩ := step_alu_ex (regions := regions) (s := d3) (idx := 1399) (rd := .x28) (val := (BitVec.ofNat 64 j * (BitVec.ofNat 64 j + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpcd3 dec_1399 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_d3]) (by decide)
  obtain ⟨d5, rd5, hpcd5, hmd5, hx28_d5, hrd5⟩ := step_alu_ex (regions := regions) (s := d4) (idx := 1400) (rd := .x28) (val := (BitVec.ofNat 64 j * (BitVec.ofNat 64 j + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 j) (by omega) hpcd4 dec_1400 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_d4, (hrd4 .x5 (by decide)).trans ((hrd3 .x5 (by decide)).trans ((hrd2 .x5 (by decide)).trans (hx5_d1.trans h112_sq)))]) (by decide)
  obtain ⟨d6, rd6, hpcd6, hmd6, hx28_d6, hrd6⟩ := step_alu_ex (regions := regions) (s := d5) (idx := 1401) (rd := .x28) (val := BitVec.ofNat 64 (triIdx j j * (8 * L))) (by omega) hpcd5 dec_1401 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_d5, (hrd5 .x18 (by decide)).trans ((hrd4 .x18 (by decide)).trans ((hrd3 .x18 (by decide)).trans ((hrd2 .x18 (by decide)).trans ((hrd1 .x18 (by decide)).trans ((hcs_sq .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1))))), bv64_triIdx_mul8L (by omega) le_rfl (by omega)]) (by decide)
  obtain ⟨d7, rd7, hpcd7, hmd7, hx11_d7, hrd7⟩ := step_alu_ex (regions := regions) (s := d6) (idx := 1402) (rd := .x11) (val := BitVec.ofNat 64 (triAddr mBase L j j)) (by omega) hpcd6 dec_1402 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd6 .x24 (by decide)).trans ((hrd5 .x24 (by decide)).trans ((hrd4 .x24 (by decide)).trans ((hrd3 .x24 (by decide)).trans ((hrd2 .x24 (by decide)).trans ((hrd1 .x24 (by decide)).trans ((hcs_sq .x24 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.1)))))), hx28_d6, bv64_add]; rfl) (by decide)
  have hcs_d7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → d7.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrd7 r hn.2.1).trans ((hrd6 r hn.2.2).trans ((hrd5 r hn.2.2).trans ((hrd4 r hn.2.2).trans ((hrd3 r hn.2.2).trans ((hrd2 r hn.2.2).trans ((hrd1 r hn.1).trans (hcs_sq r hr h1)))))))
  obtain ⟨d8, rd8, hpcd8, hmd8, hx10_d8, hrd8⟩ := step_alu_ex (regions := regions) (s := d7) (idx := 1403) (rd := .x10) (val := 32#64) (by omega) hpcd7 dec_1403 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨d9, rd9, hpcd9, hmd9, hx10_d9, hrd9⟩ := step_alu_ex (regions := regions) (s := d8) (idx := 1404) (rd := .x10) (val := BitVec.ofNat 64 (32 * (8 * L))) (by omega) hpcd8 dec_1404 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_d8, (hrd8 .x18 (by decide)).trans ((hcs_d7 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1), show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨d10, rd10, hpcd10, hmd10, hx10_d10, hrd10⟩ := step_alu_ex (regions := regions) (s := d9) (idx := 1405) (rd := .x10) (val := BitVec.ofNat 64 (tb + 32 * (8 * L))) (by omega) hpcd9 dec_1405 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd9 .x22 (by decide)).trans ((hrd8 .x22 (by decide)).trans ((hcs_d7 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)), hx10_d9, bv64_add]) (by decide)
  obtain ⟨d11, rd11, hpcd11, hmd11, hx12_d11, hrd11⟩ := step_alu_ex (regions := regions) (s := d10) (idx := 1406) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcd10 dec_1406 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd10 .x9 (by decide)).trans ((hrd9 .x9 (by decide)).trans ((hrd8 .x9 (by decide)).trans ((hcs_d7 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨d12, rd12, hpcd12, hmd12, hx1_d12, hrd12⟩ := step_jal_ex (regions := regions) (s := d11) (idx := 1407) (target := lbl_bi_copy) (by omega) hpcd11 dec_1407 (pc_jal_bwd (off := 2091920) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hmd12_sq : d12.mem = sqSt.mem := hmd12.trans (hmd11.trans (hmd10.trans (hmd9.trans (hmd8.trans (hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1))))))))))
  have hdisj_dm1 : tb + 32 * (8 * L) + 8 * L ≤ triAddr mBase L j j ∨ triAddr mBase L j j + 8 * L ≤ tb + 32 * (8 * L) := by
    have hle := triAddr_le_end (mBase := mBase) (L := L) hj le_rfl; have hge := triAddr_ge mBase L j j
    rcases hm_tb with h|h <;> simp only [hL24] at h hle hge ⊢ <;> [right; left] <;> omega
  obtain ⟨sf, rsf, hpcf, hregsf, hmemsf, _, hSsf⟩ :=
    run_bi_copy ctx.h_dm1 (triAddr_buf ctx.hm hj le_rfl) (Or.inr hdisj_dm1) (by omega) (by omega) hpcd12 hx1_d12
      ((hrd12 .x10 (by decide)).trans ((hrd11 .x10 (by decide)).trans hx10_d10))
      ((hrd12 .x11 (by decide)).trans ((hrd11 .x11 (by decide)).trans ((hrd10 .x11 (by decide)).trans ((hrd9 .x11 (by decide)).trans ((hrd8 .x11 (by decide)).trans hx11_d7)))))
      ((hrd12 .x12 (by decide)).trans hx12_d11)
  have hcs_sf : ∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregsf r hn.1).trans ((hrd12 r h1).trans ((hrd11 r hn.2.2).trans ((hrd10 r hn.2.1).trans ((hrd9 r hn.2.1).trans ((hrd8 r hn.2.1).trans (hcs_d7 r hr h1))))))
  have hmem_sf_s : MemExcept s sf (fun a => EnumTmpNoBest L tb a ∨ EnumHdr sb a) :=
    hmem_sq_s.trans ((MemExcept.of_mem_eq hmd12_sq _).trans (MemExcept.of_memOnlyIn hmemsf fun a h1 h2 => Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
  have hSJ_sf : getS sf (tb + 19 * (8 * L)) L = sj := by
    rw [show getS sf (tb + 19 * (8 * L)) L = getS dj (tb + 19 * (8 * L)) L from getS_congr fun l hl => by
      let a := tb + 19 * (8 * L) + 8 * l
      change rdW sf a = rdW dj a
      rw [hmemsf.rdW_eq (by omega) (Or.inl (by omega)),
          show rdW d12 a = rdW sqSt a by simp [rdW, MachineState.getMem, hmd12_sq],
          hmemsq a (by omega) (by dsimp only [a]; simp only [IsqrtMod, InRange, hL24] at htb_hdr ⊢; rintro (h|h|h|h|h|h|h|h) <;> first | omega | (rcases htb_hdr with h1|h1 <;> omega)),
          show rdW q5 a = rdW ta2 a by simp [rdW, MachineState.getMem, hmq5_ta2],
          hmemta2.rdW_eq (by omega) (Or.inr (by omega)),
          show rdW m1d a = rdW ta1 a by simp [rdW, MachineState.getMem, hmm1d_ta1],
          hmemta1.rdW_eq (by omega) (Or.inr (by omega)),
          show rdW cp6 a = rdW rhsSt a by simp [rdW, MachineState.getMem, hmcp6_rhs],
          hmemrhs a (by omega) (by dsimp only [a]; simp only [InRange, MulsHdr, hL24] at htb_hdr ⊢; rintro (h|h|h) <;> first | omega | (rcases htb_hdr with h1|h1 <;> omega)),
          show rdW m15 a = rdW dj a by simp [rdW, MachineState.getMem, hmm15_dj]], hSJ_val]
  have hRAD_sf : getS sf (tb + 18 * (8 * L)) L = rad := by
    rw [show getS sf (tb + 18 * (8 * L)) L = getS sqSt (tb + 18 * (8 * L)) L from getS_congr fun l hl => by
      let a := tb + 18 * (8 * L) + 8 * l
      change rdW sf a = rdW sqSt a
      rw [hmemsf.rdW_eq (by omega) (Or.inl (by omega)), show rdW d12 a = rdW sqSt a by simp [rdW, MachineState.getMem, hmd12_sq]], hRAD_sq]
  have hDM1_sf : getS sf (tb + 32 * (8 * L)) L = bD G (j + 1) := by
    have hle := triAddr_le_end (mBase := mBase) (L := L) hj le_rfl; have hge := triAddr_ge mBase L j j
    rw [hSsf, show getS d12 (triAddr mBase L j j) L = getS s (triAddr mBase L j j) L from getS_congr fun l hl => by
      let a := triAddr mBase L j j + 8 * l
      change rdW d12 a = rdW s a
      rw [show rdW d12 a = rdW sqSt a by simp [rdW, MachineState.getMem, hmd12_sq]]
      exact hmem_sq_s a (by omega) (by dsimp only [a]; simp only [EnumTmpNoBest, EnumHdr, InRange, hL24] at hm_tb hm_hdr hle hge ⊢; rintro (h|h) <;> [rcases hm_tb with h1|h1 <;> omega; rcases hm_hdr with h1|h1 <;> omega]),
      hinv.2.2.2.2.2.2.2.2.2.2.2.2.2 j j hj le_rfl, minorB_diag G hj]
  have r3 := (GuardedRunsLe.of_exact ((((((((((((((rm1.thenDo rm2).thenDo rm3).thenDo rm4).thenDo rm5).thenDo rm6).thenDo rm7).thenDo rm8).thenDo rm9).thenDo rm10).thenDo rm11).thenDo rm12).thenDo rm13).thenDo rm14).thenDo rm15)).thenDo rrhs
  have r4 := ((r3.thenDo ((GuardedRunsLe.of_exact (((((((rk1.thenDo rk2).thenDo rk3).thenDo rk4).thenDo rk5).thenDo rk6).thenDo rk7).thenDo rk8)).thenDo rcm2)).thenDo
    ((GuardedRunsLe.of_exact ((((((rk9.thenDo rcp1).thenDo rcp2).thenDo rcp3).thenDo rcp4).thenDo rcp5).thenDo rcp6)).thenDo rta1)).thenDo
    ((GuardedRunsLe.of_exact (((rm1a.thenDo rm1b).thenDo rm1c).thenDo rm1d)).thenDo rta2)
  have r5 := (r4.thenDo ((GuardedRunsLe.of_exact ((((rq1.thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5)).thenDo rsq)).thenDo
    ((GuardedRunsLe.of_exact (((((((((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rd7).thenDo rd8).thenDo rd9).thenDo rd10).thenDo rd11).thenDo rd12)).thenDo rsf)
  have h112_sf : rdW sf (sb + 112) = BitVec.ofNat 64 j := by
    rw [hmemsf.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inl (by omega))),
        show rdW d12 (sb + 112) = rdW sqSt (sb + 112) by simp [rdW, MachineState.getMem, hmd12_sq], h112_sq]
  exact ⟨sf, r5.mono (by unfold cEnFresh1b; rw [hL24]; omega) (by simp only [instructionCycles]; unfold cEnFresh1b; rw [hL24]; omega),
    hpcf, hcs_sf, hmem_sf_s, h112_sf, hSJ_sf, hRAD_sf, hDM1_sf⟩

theorem en_fresh_part1 {regions : MemoryRegions} {bBase mBase eBase k L sb tb j : Nat}
    {B : Fin k → Fin k → Int} (ctx : EnumCtx regions bBase mBase eBase k L sb tb B)
    (hj : j < k) (hj16 : j < 16) {k1 : Nat} (hj_k1 : j < k1) (hk1_le : k1 ≤ k) (hk1_16 : k1 ≤ 16) {s : State} {bestSq : Int}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1270))
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 k1)
    (hinv : EnumInv ctx s)
    (h112 : rdW s (sb + 112) = BitVec.ofNat 64 j)
    (h240 : rdW s (sb + 240) = 1#64)
    (hbest_ub : bestSq ≤ 2 ^ 51)
    (hf_pos : 0 < readE s eBase k L 4 (j + 1))
    (hf_ub : readE s eBase k L 4 (j + 1) ≤ bestSq * bD (gramMat B) (j + 1))
    (htail : ∀ t : Fin k, j < t.val → |readXVec s eBase k L t| ≤ 2 ^ (29 + (k - t.val))) :
    let G := gramMat B
    let fjp1 := readE s eBase k L 4 (j + 1)
    let sj := enumSj G (readXVec s eBase k L) j hj
    let rad : Int := (Nat.sqrt (fjp1 * bD G j - 1).toNat : Int)
    ∃ sf : State,
      GuardedRunsLe regions s sf (cEnFresh1 k L) (cEnFresh1 k L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1408) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (fun a => EnumTmpNoBest L tb a ∨ EnumHdr sb a) ∧
      rdW sf (sb + 112) = BitVec.ofNat 64 j ∧
      getS sf (tb + 19 * (8 * L)) L = sj ∧
      getS sf (tb + 18 * (8 * L)) L = rad ∧
      getS sf (tb + 32 * (8 * L)) L = bD G (j + 1) := by
  have hhe : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by
    have h := ctx.he.lt_pow64; rwa [show 8 * ((5 * k + 1) * L) = (5 * k + 1) * (8 * L) by ring] at h
  obtain ⟨dj, ra, hpcdj, hregdj, hmemdj, h112_dj, hSJ_dj, hDM_dj⟩ :=
    en_fresh_part1a ctx hj hj16 hj_k1 hk1_le hk1_16 hpc hx26 hinv h112 h240 hf_pos htail
  have hinv_dj : EnumInv ctx dj := enumInv_preserve hinv hregdj (hmemdj.mono fun a ha => by
    rcases ha with h|h
    · exact Or.inr (Or.inl (enumTmpNoBest_to_enumTmp h))
    · exact Or.inr (Or.inr h))
  have hf_dj : readE dj eBase k L 4 (j + 1) = readE s eBase k L 4 (j + 1) := by
    have hle := eAddr_le_end (eBase := eBase) (L := L) (show 4 * k + (j + 1) < 5 * k + 1 by omega)
    exact getS_congr fun l hl => hmemdj _ (by omega) (not_enumTmpNoBest_e ctx.hL24 ctx.he_tb ctx.he_hdr (by omega) hl)
  obtain ⟨sf, rb, hpcf, hregsf, hmemsf, h112_sf, hSJ_sf, hRAD_sf, hDM1_sf⟩ :=
    en_fresh_part1b ctx hj hj16 hpcdj hinv_dj h112_dj hSJ_dj hDM_dj hbest_ub (by rwa [hf_dj]) (by rwa [hf_dj])
  rw [hf_dj] at hRAD_sf
  exact ⟨sf, (ra.thenDo rb).mono (by unfold cEnFresh1; omega) (by unfold cEnFresh1; omega),
    hpcf, fun r hr h1 => (hregsf r hr h1).trans (hregdj r hr h1),
    hmemdj.trans hmemsf, h112_sf, hSJ_sf, hRAD_sf, hDM1_sf⟩

private def cEnFresh2a (L : Nat) : Nat :=
  80 + (4 + 11 * L) + (4 + 15 * L) + 3 * (4 + 10 * L) + (12 + 6 * L) +
    (180 + 180 * L + 128 * L * (76 + 40 * L))

private def cEnFresh2b (L : Nat) : Nat :=
  80 + (4 + 11 * L) + (4 + 15 * L) + 2 * (4 + 10 * L) + (12 + 6 * L) +
    (180 + 180 * L + 128 * L * (76 + 40 * L))

/-- First half of `en_fresh_part2` (1408..1476 -> 1477): computes `lo_b[j] = x[j] = cdiv (-sj - rad) d_jp1`. -/
private theorem en_fresh_part2a {regions : MemoryRegions} {bBase mBase eBase k L sb tb j : Nat}
    {B : Fin k → Fin k → Int} (ctx : EnumCtx regions bBase mBase eBase k L sb tb B)
    (hj : j < k) {s : State} {sj rad d_jp1 : Int}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1408))
    (hinv : EnumInv ctx s)
    (h112 : rdW s (sb + 112) = BitVec.ofNat 64 j)
    (hSJ : getS s (tb + 19 * (8 * L)) L = sj)
    (hRAD : getS s (tb + 18 * (8 * L)) L = rad)
    (hDM1 : getS s (tb + 32 * (8 * L)) L = d_jp1)
    (hsj_bnd : |sj| < 2 ^ 877)
    (hrad_nn : 0 ≤ rad) (hrad_ub : rad ≤ 2 ^ 842)
    (hdm1_pos : 0 < d_jp1) :
    let lo := cdiv (-sj - rad) d_jp1
    ∃ sf : State,
      GuardedRunsLe regions s sf (cEnFresh2a L) (cEnFresh2a L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1477) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (EnumSubModNoBest eBase k L sb tb j) ∧
      rdW sf (sb + 112) = BitVec.ofNat 64 j ∧
      getS sf (tb + 19 * (8 * L)) L = sj ∧
      getS sf (tb + 18 * (8 * L)) L = rad ∧
      getS sf (tb + 32 * (8 * L)) L = d_jp1 ∧
      readE sf eBase k L 2 j = lo ∧
      readE sf eBase k L 0 j = lo := by
  let lo := cdiv (-sj - rad) d_jp1
  have hL24 := ctx.hL24; have hk1 := ctx.hk1; have hk28 := ctx.hk28; have hLpos : 0 < L := by omega
  have he_tb := ctx.he_tb; have he_hdr := ctx.he_hdr; have hm_tb := ctx.hm_tb; have hm_hdr := ctx.hm_hdr; have htb_hdr := ctx.htb_hdr
  have hh_lt := ctx.hhdr.lt_pow64
  have h112r := ctx.hhdr.toRead.word (show 14 < 32 by decide)
  have hhe : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by
    have h := ctx.he.lt_pow64; rwa [show 8 * ((5 * k + 1) * L) = (5 * k + 1) * (8 * L) by ring] at h
  have hta_lt := ctx.h_ta.lt_pow64; have htq_lt := ctx.h_tq.lt_pow64
  have hrad_lt := ctx.h_rad.lt_pow64; have hsj_lt := ctx.h_sj.lt_pow64
  have hdm1_lt := ctx.h_dm1.lt_pow64; have hlo_lt := ctx.h_lo.lt_pow64
  have h_ta_L : BufOk regions tb L true := by simpa using ctx.h_ta.sub (off := 0) (n := L) (by omega)
  have h_tq_L : BufOk regions (tb + 4 * (8 * L)) L true := by simpa using ctx.h_tq.sub (off := 0) (n := L) (by omega)
  have h877_lt : (2 : Int) ^ 877 < 2 ^ (64 * L - 1) := by rw [hL24]; exact pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
  have h878_lt : (2 : Int) ^ 878 < 2 ^ (64 * L - 1) := by rw [hL24]; exact pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
  have h879_lt : (2 : Int) ^ 879 < 2 ^ (64 * L - 1) := by rw [hL24]; exact pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
  have h878_lt1535 : (2 : Int) ^ 878 < 2 ^ (64 * (2 * L) - 1) - 1 := by
    have h1 : (2 : Int) ^ 879 < 2 ^ (64 * (2 * L) - 1) := by rw [hL24]; exact pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
    have h2 : (2 : Int) ^ 879 = 2 ^ 878 + 2 ^ 878 := by rw [show (879 : Nat) = 878 + 1 by decide, pow_succ]; ring
    have hp : (1 : Int) < 2 ^ 878 := by simpa using pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (show 0 < 878 by decide)
    exact lt_sub_iff_add_lt.mpr ((add_lt_add_of_le_of_lt (le_refl ((2 : Int) ^ 878)) hp).trans (h2 ▸ h1))
  have hsj_abs := abs_lt.mp hsj_bnd
  have hdiff_bnd : |-sj - rad| < 2 ^ 878 := by
    have h1 : (2 : Int) ^ 842 < 2 ^ 877 := pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
    have h2 : (2 : Int) ^ 878 = 2 ^ 877 + 2 ^ 877 := by rw [show (878 : Nat) = 877 + 1 by decide, pow_succ]; ring
    rw [abs_lt, h2]
    have hpos : (0 : Int) < 2 ^ 877 := by positivity
    constructor
    · calc -(2 ^ 877 + 2 ^ 877) = -2 ^ 877 + -2 ^ 877 := by ring
        _ < -2 ^ 877 + -2 ^ 842 := add_lt_add_right (neg_lt_neg h1) _
        _ = -2 ^ 877 - 2 ^ 842 := by ring
        _ ≤ -sj - rad := sub_le_sub (neg_le_neg hsj_abs.2.le) hrad_ub
    · calc -sj - rad ≤ -sj - 0 := sub_le_sub_left hrad_nn (-sj)
        _ < 2 ^ 877 - 0 := sub_lt_sub_right (neg_lt.mpr hsj_abs.1) 0
        _ = 2 ^ 877 := sub_zero _
        _ < 2 ^ 877 + 2 ^ 877 := lt_add_of_pos_right _ hpos
  -- 1408..1415: bi_neg(T_LO=45, T_SJ=19, L) -> T_LO = -sj
  obtain ⟨n1, rn1, hpcn1, hmn1, hx10_n1, hrn1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 1408) (rd := .x10) (val := 45#64) (by omega) hpc dec_1408 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨n2, rn2, hpcn2, hmn2, hx10_n2, hrn2⟩ := step_alu_ex (regions := regions) (s := n1) (idx := 1409) (rd := .x10) (val := BitVec.ofNat 64 (45 * (8 * L))) (by omega) hpcn1 dec_1409 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_n1, (hrn1 .x18 (by decide)).trans hinv.2.2.1, show (45#64 : BitVec 64) = BitVec.ofNat 64 45 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨n3, rn3, hpcn3, hmn3, hx10_n3, hrn3⟩ := step_alu_ex (regions := regions) (s := n2) (idx := 1410) (rd := .x10) (val := BitVec.ofNat 64 (tb + 45 * (8 * L))) (by omega) hpcn2 dec_1410 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrn2 .x22 (by decide)).trans ((hrn1 .x22 (by decide)).trans hinv.2.2.2.2.2.1), hx10_n2, bv64_add]) (by decide)
  obtain ⟨n4, rn4, hpcn4, hmn4, hx11_n4, hrn4⟩ := step_alu_ex (regions := regions) (s := n3) (idx := 1411) (rd := .x11) (val := 19#64) (by omega) hpcn3 dec_1411 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨n5, rn5, hpcn5, hmn5, hx11_n5, hrn5⟩ := step_alu_ex (regions := regions) (s := n4) (idx := 1412) (rd := .x11) (val := BitVec.ofNat 64 (19 * (8 * L))) (by omega) hpcn4 dec_1412 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_n4, (hrn4 .x18 (by decide)).trans ((hrn3 .x18 (by decide)).trans ((hrn2 .x18 (by decide)).trans ((hrn1 .x18 (by decide)).trans hinv.2.2.1))), show (19#64 : BitVec 64) = BitVec.ofNat 64 19 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨n6, rn6, hpcn6, hmn6, hx11_n6, hrn6⟩ := step_alu_ex (regions := regions) (s := n5) (idx := 1413) (rd := .x11) (val := BitVec.ofNat 64 (tb + 19 * (8 * L))) (by omega) hpcn5 dec_1413 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrn5 .x22 (by decide)).trans ((hrn4 .x22 (by decide)).trans ((hrn3 .x22 (by decide)).trans ((hrn2 .x22 (by decide)).trans ((hrn1 .x22 (by decide)).trans hinv.2.2.2.2.2.1)))), hx11_n5, bv64_add]) (by decide)
  obtain ⟨n7, rn7, hpcn7, hmn7, hx12_n7, hrn7⟩ := step_alu_ex (regions := regions) (s := n6) (idx := 1414) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcn6 dec_1414 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrn6 .x9 (by decide)).trans ((hrn5 .x9 (by decide)).trans ((hrn4 .x9 (by decide)).trans ((hrn3 .x9 (by decide)).trans ((hrn2 .x9 (by decide)).trans ((hrn1 .x9 (by decide)).trans hinv.2.1))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨n8, rn8, hpcn8, hmn8, hx1_n8, hrn8⟩ := step_jal_ex (regions := regions) (s := n7) (idx := 1415) (target := lbl_bi_neg) (by omega) hpcn7 dec_1415 (pc_jal_bwd (off := 2091968) (by decide) (by decide) (by omega) (by simp [lbl_bi_neg])) (by decide)
  have hmn8_s : n8.mem = s.mem := hmn8.trans (hmn7.trans (hmn6.trans (hmn5.trans (hmn4.trans (hmn3.trans (hmn2.trans hmn1))))))
  obtain ⟨neg1, rneg1, hpcneg1, hregneg1, hmemneg1, hUneg1⟩ :=
    run_bi_neg ctx.h_lo ctx.h_sj.toRead (Or.inr (Or.inr (by omega))) (by omega) (by omega) hpcn8 hx1_n8
      ((hrn8 .x10 (by decide)).trans ((hrn7 .x10 (by decide)).trans ((hrn6 .x10 (by decide)).trans ((hrn5 .x10 (by decide)).trans ((hrn4 .x10 (by decide)).trans hx10_n3)))))
      ((hrn8 .x11 (by decide)).trans ((hrn7 .x11 (by decide)).trans hx11_n6))
      ((hrn8 .x12 (by decide)).trans hx12_n7)
  have hcs_neg1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → neg1.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregneg1 r hn.1).trans ((hrn8 r h1).trans ((hrn7 r hn.2.2.2).trans ((hrn6 r hn.2.2.1).trans ((hrn5 r hn.2.2.1).trans ((hrn4 r hn.2.2.1).trans ((hrn3 r hn.2.1).trans ((hrn2 r hn.2.1).trans (hrn1 r hn.2.1))))))))
  have hLO_neg1 : getS neg1 (tb + 45 * (8 * L)) L = -sj := by
    have h1 : getS n8 (tb + 19 * (8 * L)) L = sj := (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmn8_s]).trans hSJ
    exact (getS_neg_of_getU hLpos hUneg1 (by rw [h1]; omega)).trans (by rw [h1])
  -- 1416..1424: bi_sub(T_LO=45, T_LO=45, T_RAD=18, L) -> T_LO = -sj - rad
  obtain ⟨u1, ru1, hpcu1, hmu1, hx10_u1, hru1⟩ := step_alu_ex (regions := regions) (s := neg1) (idx := 1416) (rd := .x10) (val := 45#64) (by omega) hpcneg1 dec_1416 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx10_u2, hru2⟩ := step_alu_ex (regions := regions) (s := u1) (idx := 1417) (rd := .x10) (val := BitVec.ofNat 64 (45 * (8 * L))) (by omega) hpcu1 dec_1417 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_u1, (hru1 .x18 (by decide)).trans ((hcs_neg1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1), show (45#64 : BitVec 64) = BitVec.ofNat 64 45 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨u3, ru3, hpcu3, hmu3, hx10_u3, hru3⟩ := step_alu_ex (regions := regions) (s := u2) (idx := 1418) (rd := .x10) (val := BitVec.ofNat 64 (tb + 45 * (8 * L))) (by omega) hpcu2 dec_1418 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru2 .x22 (by decide)).trans ((hru1 .x22 (by decide)).trans ((hcs_neg1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)), hx10_u2, bv64_add]) (by decide)
  obtain ⟨u4, ru4, hpcu4, hmu4, hx11_u4, hru4⟩ := step_alu_ex (regions := regions) (s := u3) (idx := 1419) (rd := .x11) (val := BitVec.ofNat 64 (tb + 45 * (8 * L))) (by omega) hpcu3 dec_1419 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_u3, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨u5, ru5, hpcu5, hmu5, hx12_u5, hru5⟩ := step_alu_ex (regions := regions) (s := u4) (idx := 1420) (rd := .x12) (val := 18#64) (by omega) hpcu4 dec_1420 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨u6, ru6, hpcu6, hmu6, hx12_u6, hru6⟩ := step_alu_ex (regions := regions) (s := u5) (idx := 1421) (rd := .x12) (val := BitVec.ofNat 64 (18 * (8 * L))) (by omega) hpcu5 dec_1421 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_u5, (hru5 .x18 (by decide)).trans ((hru4 .x18 (by decide)).trans ((hru3 .x18 (by decide)).trans ((hru2 .x18 (by decide)).trans ((hru1 .x18 (by decide)).trans ((hcs_neg1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1))))), show (18#64 : BitVec 64) = BitVec.ofNat 64 18 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨u7, ru7, hpcu7, hmu7, hx12_u7, hru7⟩ := step_alu_ex (regions := regions) (s := u6) (idx := 1422) (rd := .x12) (val := BitVec.ofNat 64 (tb + 18 * (8 * L))) (by omega) hpcu6 dec_1422 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru6 .x22 (by decide)).trans ((hru5 .x22 (by decide)).trans ((hru4 .x22 (by decide)).trans ((hru3 .x22 (by decide)).trans ((hru2 .x22 (by decide)).trans ((hru1 .x22 (by decide)).trans ((hcs_neg1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)))))), hx12_u6, bv64_add]) (by decide)
  obtain ⟨u8, ru8, hpcu8, hmu8, hx13_u8, hru8⟩ := step_alu_ex (regions := regions) (s := u7) (idx := 1423) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcu7 dec_1423 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru7 .x9 (by decide)).trans ((hru6 .x9 (by decide)).trans ((hru5 .x9 (by decide)).trans ((hru4 .x9 (by decide)).trans ((hru3 .x9 (by decide)).trans ((hru2 .x9 (by decide)).trans ((hru1 .x9 (by decide)).trans ((hcs_neg1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨u9, ru9, hpcu9, hmu9, hx1_u9, hru9⟩ := step_jal_ex (regions := regions) (s := u8) (idx := 1424) (target := lbl_bi_sub) (by omega) hpcu8 dec_1424 (pc_jal_bwd (off := 2092060) (by decide) (by decide) (by omega) (by simp [lbl_bi_sub])) (by decide)
  have hmu9_neg1 : u9.mem = neg1.mem := hmu9.trans (hmu8.trans (hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1)))))))
  obtain ⟨sub1, rsub1, hpcsub1, hregsub1, hmemsub1, hUsub1⟩ :=
    run_bi_sub ctx.h_lo ctx.h_lo.toRead ctx.h_rad.toRead (Or.inl rfl) (Or.inr (Or.inr (by omega))) (by omega) (by omega) hpcu9 hx1_u9
      ((hru9 .x10 (by decide)).trans ((hru8 .x10 (by decide)).trans ((hru7 .x10 (by decide)).trans ((hru6 .x10 (by decide)).trans ((hru5 .x10 (by decide)).trans ((hru4 .x10 (by decide)).trans hx10_u3))))))
      ((hru9 .x11 (by decide)).trans ((hru8 .x11 (by decide)).trans ((hru7 .x11 (by decide)).trans ((hru6 .x11 (by decide)).trans ((hru5 .x11 (by decide)).trans hx11_u4)))))
      ((hru9 .x12 (by decide)).trans ((hru8 .x12 (by decide)).trans hx12_u7))
      ((hru9 .x13 (by decide)).trans hx13_u8)
  have hcs_sub1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → sub1.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregsub1 r hn.1).trans ((hru9 r h1).trans ((hru8 r hn.2.2.2.2).trans ((hru7 r hn.2.2.2.1).trans ((hru6 r hn.2.2.2.1).trans ((hru5 r hn.2.2.2.1).trans ((hru4 r hn.2.2.1).trans ((hru3 r hn.2.1).trans ((hru2 r hn.2.1).trans ((hru1 r hn.2.1).trans (hcs_neg1 r hr h1))))))))))
  have hLO_sub1 : getS sub1 (tb + 45 * (8 * L)) L = -sj - rad := by
    have ha : getS u9 (tb + 45 * (8 * L)) L = -sj := (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu9_neg1]).trans hLO_neg1
    have hb : getS u9 (tb + 18 * (8 * L)) L = rad := by
      rw [show getS u9 (tb + 18 * (8 * L)) L = getS neg1 (tb + 18 * (8 * L)) L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu9_neg1],
          hmemneg1.getS_eq (by omega) (Or.inl (by omega)),
          show getS n8 (tb + 18 * (8 * L)) L = getS s (tb + 18 * (8 * L)) L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmn8_s], hRAD]
    have hd := abs_lt.mp hdiff_bnd
    exact (getS_sub_of_mod hLpos hUsub1 (by rw [ha, hb]; omega) (by rw [ha, hb]; omega)).trans (by rw [ha, hb])
  -- 1425..1430: bi_copy(T_A, T_LO, L)
  obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ := step_alu_ex (regions := regions) (s := sub1) (idx := 1425) (rd := .x10) (val := BitVec.ofNat 64 tb) (by omega) hpcsub1 dec_1425 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hcs_sub1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx11_c2, hrc2⟩ := step_alu_ex (regions := regions) (s := c1) (idx := 1426) (rd := .x11) (val := 45#64) (by omega) hpcc1 dec_1426 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx11_c3, hrc3⟩ := step_alu_ex (regions := regions) (s := c2) (idx := 1427) (rd := .x11) (val := BitVec.ofNat 64 (45 * (8 * L))) (by omega) hpcc2 dec_1427 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_c2, (hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans ((hcs_sub1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)), show (45#64 : BitVec 64) = BitVec.ofNat 64 45 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx11_c4, hrc4⟩ := step_alu_ex (regions := regions) (s := c3) (idx := 1428) (rd := .x11) (val := BitVec.ofNat 64 (tb + 45 * (8 * L))) (by omega) hpcc3 dec_1428 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc3 .x22 (by decide)).trans ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans ((hcs_sub1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1))), hx11_c3, bv64_add]) (by decide)
  obtain ⟨c5, rc5, hpcc5, hmc5, hx12_c5, hrc5⟩ := step_alu_ex (regions := regions) (s := c4) (idx := 1429) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcc4 dec_1429 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc4 .x9 (by decide)).trans ((hrc3 .x9 (by decide)).trans ((hrc2 .x9 (by decide)).trans ((hrc1 .x9 (by decide)).trans ((hcs_sub1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1)))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨c6, rc6, hpcc6, hmc6, hx1_c6, hrc6⟩ := step_jal_ex (regions := regions) (s := c5) (idx := 1430) (target := lbl_bi_copy) (by omega) hpcc5 dec_1430 (pc_jal_bwd (off := 2091828) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hmc6_sub1 : c6.mem = sub1.mem := hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1))))
  obtain ⟨cp1, rcp1, hpccp1, hregcp1, hmemcp1, _, hScp1⟩ :=
    run_bi_copy h_ta_L ctx.h_lo.toRead (Or.inr (Or.inl (by omega))) (by omega) (by omega) hpcc6 hx1_c6
      ((hrc6 .x10 (by decide)).trans ((hrc5 .x10 (by decide)).trans ((hrc4 .x10 (by decide)).trans ((hrc3 .x10 (by decide)).trans ((hrc2 .x10 (by decide)).trans hx10_c1)))))
      ((hrc6 .x11 (by decide)).trans ((hrc5 .x11 (by decide)).trans hx11_c4))
      ((hrc6 .x12 (by decide)).trans hx12_c5)
  have hcs_cp1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → cp1.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregcp1 r hn.1).trans ((hrc6 r h1).trans ((hrc5 r hn.2.2.2).trans ((hrc4 r hn.2.2.1).trans ((hrc3 r hn.2.2.1).trans ((hrc2 r hn.2.2.1).trans ((hrc1 r hn.2.1).trans (hcs_sub1 r hr h1)))))))
  -- 1431..1444: en_sext_block -> T_A[2L] = -sj - rad
  obtain ⟨sx1, rsx1, hpcsx1, hregsx1, hmemsx1, hSsx1⟩ :=
    en_sext_block (base := 1431) ctx.h_ta hLpos (by omega) (by decide)
      dec_1431 dec_1432 dec_1433 dec_1434 dec_1435 dec_1436 dec_1437 dec_1438 dec_1439 dec_1440 dec_1441 dec_1442 dec_1443 dec_1444
      hpccp1 ((hcs_cp1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1)
      ((hcs_cp1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)
  have hcs_sx1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → sx1.getReg r = s.getReg r := fun r hr h1 =>
    (hregsx1 r hr).trans (hcs_cp1 r hr h1)
  have hTA_sx1 : getS sx1 tb (2 * L) = -sj - rad := by
    rw [hSsx1, hScp1, show getS c6 (tb + 45 * (8 * L)) L = getS sub1 (tb + 45 * (8 * L)) L from
      getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmc6_sub1], hLO_sub1]
  -- 1445..1452: bi_cdiv_pos(T_Q=4, T_A=0, T_DM1=32) -> T_Q = lo
  obtain ⟨d1, rd1, hpcd1, hmd1, hx10_d1, hrd1⟩ := step_alu_ex (regions := regions) (s := sx1) (idx := 1445) (rd := .x10) (val := 4#64) (by omega) hpcsx1 dec_1445 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨d2, rd2, hpcd2, hmd2, hx10_d2, hrd2⟩ := step_alu_ex (regions := regions) (s := d1) (idx := 1446) (rd := .x10) (val := BitVec.ofNat 64 (4 * (8 * L))) (by omega) hpcd1 dec_1446 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_d1, (hrd1 .x18 (by decide)).trans ((hcs_sx1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1), show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨d3, rd3, hpcd3, hmd3, hx10_d3, hrd3⟩ := step_alu_ex (regions := regions) (s := d2) (idx := 1447) (rd := .x10) (val := BitVec.ofNat 64 (tb + 4 * (8 * L))) (by omega) hpcd2 dec_1447 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd2 .x22 (by decide)).trans ((hrd1 .x22 (by decide)).trans ((hcs_sx1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)), hx10_d2, bv64_add]) (by decide)
  obtain ⟨d4, rd4, hpcd4, hmd4, hx11_d4, hrd4⟩ := step_alu_ex (regions := regions) (s := d3) (idx := 1448) (rd := .x11) (val := BitVec.ofNat 64 tb) (by omega) hpcd3 dec_1448 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd3 .x22 (by decide)).trans ((hrd2 .x22 (by decide)).trans ((hrd1 .x22 (by decide)).trans ((hcs_sx1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨d5, rd5, hpcd5, hmd5, hx12_d5, hrd5⟩ := step_alu_ex (regions := regions) (s := d4) (idx := 1449) (rd := .x12) (val := 32#64) (by omega) hpcd4 dec_1449 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨d6, rd6, hpcd6, hmd6, hx12_d6, hrd6⟩ := step_alu_ex (regions := regions) (s := d5) (idx := 1450) (rd := .x12) (val := BitVec.ofNat 64 (32 * (8 * L))) (by omega) hpcd5 dec_1450 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_d5, (hrd5 .x18 (by decide)).trans ((hrd4 .x18 (by decide)).trans ((hrd3 .x18 (by decide)).trans ((hrd2 .x18 (by decide)).trans ((hrd1 .x18 (by decide)).trans ((hcs_sx1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1))))), show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨d7, rd7, hpcd7, hmd7, hx12_d7, hrd7⟩ := step_alu_ex (regions := regions) (s := d6) (idx := 1451) (rd := .x12) (val := BitVec.ofNat 64 (tb + 32 * (8 * L))) (by omega) hpcd6 dec_1451 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd6 .x22 (by decide)).trans ((hrd5 .x22 (by decide)).trans ((hrd4 .x22 (by decide)).trans ((hrd3 .x22 (by decide)).trans ((hrd2 .x22 (by decide)).trans ((hrd1 .x22 (by decide)).trans ((hcs_sx1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)))))), hx12_d6, bv64_add]) (by decide)
  obtain ⟨d8, rd8, hpcd8, hmd8, hx1_d8, hrd8⟩ := step_jal_ex (regions := regions) (s := d7) (idx := 1452) (target := lbl_bi_cdiv_pos) (by omega) hpcd7 dec_1452 (pc_jal_bwd (off := 2093244) (by decide) (by decide) (by omega) (by simp [lbl_bi_cdiv_pos])) (by decide)
  have hmd8_sx1 : d8.mem = sx1.mem := hmd8.trans (hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1))))))
  have hcs_d8 : ∀ r, IsCalleeSaved r → r ≠ .x1 → d8.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrd8 r h1).trans ((hrd7 r hn.2.2).trans ((hrd6 r hn.2.2).trans ((hrd5 r hn.2.2).trans ((hrd4 r hn.2.1).trans ((hrd3 r hn.1).trans ((hrd2 r hn.1).trans ((hrd1 r hn.1).trans (hcs_sx1 r hr h1))))))))
  have hmem_sx1_s : MemExcept s sx1 (fun a => InRange a tb (tb + 2 * (8 * L)) ∨ InRange a (tb + 45 * (8 * L)) (tb + 46 * (8 * L))) := by
    let P : Nat → Prop := fun a => InRange a tb (tb + 2 * (8 * L)) ∨ InRange a (tb + 45 * (8 * L)) (tb + 46 * (8 * L))
    have h1 : MemExcept s neg1 P := (MemExcept.of_mem_eq hmn8_s _).trans (MemExcept.of_memOnlyIn hmemneg1 fun a h1 h2 => Or.inr ⟨h1, by omega⟩)
    have h2 : MemExcept neg1 sub1 P := (MemExcept.of_mem_eq hmu9_neg1 _).trans (MemExcept.of_memOnlyIn hmemsub1 fun a h1 h2 => Or.inr ⟨h1, by omega⟩)
    have h3 : MemExcept sub1 cp1 P := (MemExcept.of_mem_eq hmc6_sub1 _).trans (MemExcept.of_memOnlyIn hmemcp1 fun a h1 h2 => Or.inl ⟨h1, by omega⟩)
    have h4 : MemExcept cp1 sx1 P := MemExcept.of_memOnlyIn hmemsx1 fun a h1 h2 => Or.inl ⟨by omega, by omega⟩
    exact h1.trans (h2.trans (h3.trans h4))
  have hDM1_d8 : getS d8 (tb + 32 * (8 * L)) L = d_jp1 := by
    rw [show getS d8 (tb + 32 * (8 * L)) L = getS sx1 (tb + 32 * (8 * L)) L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmd8_sx1],
        show getS sx1 (tb + 32 * (8 * L)) L = getS s (tb + 32 * (8 * L)) L from getS_congr fun l hl => hmem_sx1_s _ (by omega) (by simp only [InRange]; rintro (h|h) <;> omega), hDM1]
  have hTA_d8 : getS d8 tb (2 * L) = -sj - rad :=
    (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmd8_sx1]).trans hTA_sx1
  obtain ⟨cd1, rcd1, hpccd1, hregcd1, hmemcd1, hcd1_lt, hcd1_le⟩ :=
    run_bi_cdiv_pos ctx.h_tq ctx.h_ta.toRead ctx.h_dm1.toRead ctx.h_tr ctx.h_tsc ctx.hhdr hLpos (by omega) (by omega)
      (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) Or.inr)
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (by rw [hDM1_d8]; exact hdm1_pos)
      (by rw [hTA_d8]; have := abs_lt.mp hdiff_bnd; omega)
      (by rw [hTA_d8]; have := abs_lt.mp hdiff_bnd; omega)
      hpcd8 hx1_d8
      ((hrd8 .x10 (by decide)).trans ((hrd7 .x10 (by decide)).trans ((hrd6 .x10 (by decide)).trans ((hrd5 .x10 (by decide)).trans ((hrd4 .x10 (by decide)).trans hx10_d3)))))
      ((hrd8 .x11 (by decide)).trans ((hrd7 .x11 (by decide)).trans ((hrd6 .x11 (by decide)).trans ((hrd5 .x11 (by decide)).trans hx11_d4))))
      ((hrd8 .x12 (by decide)).trans hx12_d7)
      ((hcs_d8 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1)
      ((hcs_d8 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)
      ((hcs_d8 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1)
      ((hcs_d8 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)
  have hcs_cd1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → cd1.getReg r = s.getReg r := fun r hr h1 =>
    (hregcd1 r hr).trans (hcs_d8 r hr h1)
  have hTQ_2L : getS cd1 (tb + 4 * (8 * L)) (2 * L) = lo := by
    rw [hDM1_d8, hTA_d8] at hcd1_lt hcd1_le
    exact getS_cdiv_eq hdm1_pos hcd1_lt hcd1_le
  have hlo_bnd : |lo| < 2 ^ 879 := by
    have hle : |lo| ≤ 2 ^ 878 := cdiv_abs_lt_of_abs_lt hdm1_pos (by positivity) hdiff_bnd
    have h2 : (2 : Int) ^ 879 = 2 * 2 ^ 878 := by rw [show (879 : Nat) = 878 + 1 by decide, pow_succ]; ring
    have hp : (0 : Int) < 2 ^ 878 := by positivity
    omega
  have hTQ_L : getS cd1 (tb + 4 * (8 * L)) L = lo := by
    have h := abs_lt.mp hlo_bnd
    exact getS_trunc_eq hLpos hTQ_2L (by omega) (by omega)
  have h112_cd1 : rdW cd1 (sb + 112) = BitVec.ofNat 64 j := by
    rw [hmemcd1 (sb + 112) (by omega) (by simp only [CdivMod, SdivHdr, InRange, hL24] at htb_hdr ⊢; rintro (h|h|h|h|h|h) <;> first | (rcases htb_hdr with h1|h1 <;> omega) | omega),
        show rdW d8 (sb + 112) = rdW sx1 (sb + 112) by simp [rdW, MachineState.getMem, hmd8_sx1],
        hmem_sx1_s (sb + 112) (by omega) (by simp only [InRange, hL24] at htb_hdr ⊢; rintro (h|h) <;> rcases htb_hdr with h1|h1 <;> omega), h112]
  -- 1453..1463: bi_copy(&lo_b[j], T_Q, L)
  obtain ⟨e1, re1, hpce1, hme1, hx5_e1, hre1⟩ := step_ld_ex (regions := regions) (s := cd1) (idx := 1453) (addr := sb + 112) (by omega) hpccd1 dec_1453 (by rw [(hcs_cd1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx28_e2, hre2⟩ := step_alu_ex (regions := regions) (s := e1) (idx := 1454) (rd := .x28) (val := 2#64) (by omega) hpce1 dec_1454 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hx28_e3, hre3⟩ := step_alu_ex (regions := regions) (s := e2) (idx := 1455) (rd := .x28) (val := BitVec.ofNat 64 2 * BitVec.ofNat 64 k) (by omega) hpce2 dec_1455 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_e2, (hre2 .x8 (by decide)).trans ((hre1 .x8 (by decide)).trans ((hcs_cd1 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1))]) (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx28_e4, hre4⟩ := step_alu_ex (regions := regions) (s := e3) (idx := 1456) (rd := .x28) (val := BitVec.ofNat 64 2 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) (by omega) hpce3 dec_1456 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_e3, (hre3 .x5 (by decide)).trans ((hre2 .x5 (by decide)).trans (hx5_e1.trans h112_cd1))]) (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx28_e5, hre5⟩ := step_alu_ex (regions := regions) (s := e4) (idx := 1457) (rd := .x28) (val := (BitVec.ofNat 64 2 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) * BitVec.ofNat 64 (8 * L)) (by omega) hpce4 dec_1457 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_e4, (hre4 .x18 (by decide)).trans ((hre3 .x18 (by decide)).trans ((hre2 .x18 (by decide)).trans ((hre1 .x18 (by decide)).trans ((hcs_cd1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1))))]) (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx10_e6, hre6⟩ := step_alu_ex (regions := regions) (s := e5) (idx := 1458) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 2 j)) (by omega) hpce5 dec_1458 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre5 .x23 (by decide)).trans ((hre4 .x23 (by decide)).trans ((hre3 .x23 (by decide)).trans ((hre2 .x23 (by decide)).trans ((hre1 .x23 (by decide)).trans ((hcs_cd1 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1))))), hx28_e5, bv64_eAddr_eq]) (by decide)
  have hcs_e6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → e6.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hre6 r hn.2.1).trans ((hre5 r hn.2.2).trans ((hre4 r hn.2.2).trans ((hre3 r hn.2.2).trans ((hre2 r hn.2.2).trans ((hre1 r hn.1).trans (hcs_cd1 r hr h1))))))
  obtain ⟨e7, re7, hpce7, hme7, hx11_e7, hre7⟩ := step_alu_ex (regions := regions) (s := e6) (idx := 1459) (rd := .x11) (val := 4#64) (by omega) hpce6 dec_1459 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨e8, re8, hpce8, hme8, hx11_e8, hre8⟩ := step_alu_ex (regions := regions) (s := e7) (idx := 1460) (rd := .x11) (val := BitVec.ofNat 64 (4 * (8 * L))) (by omega) hpce7 dec_1460 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_e7, (hre7 .x18 (by decide)).trans ((hcs_e6 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1), show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨e9, re9, hpce9, hme9, hx11_e9, hre9⟩ := step_alu_ex (regions := regions) (s := e8) (idx := 1461) (rd := .x11) (val := BitVec.ofNat 64 (tb + 4 * (8 * L))) (by omega) hpce8 dec_1461 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre8 .x22 (by decide)).trans ((hre7 .x22 (by decide)).trans ((hcs_e6 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)), hx11_e8, bv64_add]) (by decide)
  obtain ⟨e10, re10, hpce10, hme10, hx12_e10, hre10⟩ := step_alu_ex (regions := regions) (s := e9) (idx := 1462) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpce9 dec_1462 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre9 .x9 (by decide)).trans ((hre8 .x9 (by decide)).trans ((hre7 .x9 (by decide)).trans ((hcs_e6 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨e11, re11, hpce11, hme11, hx1_e11, hre11⟩ := step_jal_ex (regions := regions) (s := e10) (idx := 1463) (target := lbl_bi_copy) (by omega) hpce10 dec_1463 (pc_jal_bwd (off := 2091696) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hme11_cd1 : e11.mem = cd1.mem := hme11.trans (hme10.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))))))
  obtain ⟨loSt, rloSt, hpcloSt, hregloSt, hmemloSt, _, hSloSt⟩ :=
    run_bi_copy (eAddr_buf ctx.he (show 2 * k + j < 5 * k + 1 by omega)) h_tq_L.toRead
      (Or.inr (eAddr_disj_slot ctx.he_tb (show 2 * k + j < 5 * k + 1 by omega) (slot := 4) (w := 8) (by decide))) (by omega) (by omega) hpce11 hx1_e11
      ((hre11 .x10 (by decide)).trans ((hre10 .x10 (by decide)).trans ((hre9 .x10 (by decide)).trans ((hre8 .x10 (by decide)).trans ((hre7 .x10 (by decide)).trans hx10_e6)))))
      ((hre11 .x11 (by decide)).trans ((hre10 .x11 (by decide)).trans hx11_e9))
      ((hre11 .x12 (by decide)).trans hx12_e10)
  have hcs_loSt : ∀ r, IsCalleeSaved r → r ≠ .x1 → loSt.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregloSt r hn.1).trans ((hre11 r h1).trans ((hre10 r hn.2.2).trans ((hre9 r hn.2.1).trans ((hre8 r hn.2.1).trans ((hre7 r hn.2.1).trans (hcs_e6 r hr h1))))))
  have hLO_val : readE loSt eBase k L 2 j = lo := by
    unfold readE
    rw [hSloSt, show getS e11 (tb + 4 * (8 * L)) L = getS cd1 (tb + 4 * (8 * L)) L from
      getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hme11_cd1], hTQ_L]
  have h112_loSt : rdW loSt (sb + 112) = BitVec.ofNat 64 j := by
    have hdisj := eAddr_disj_hdr ctx.he_hdr (show 2 * k + j < 5 * k + 1 by omega)
    rw [hmemloSt.rdW_eq (by omega) (hdisj.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        show rdW e11 (sb + 112) = rdW cd1 (sb + 112) by simp [rdW, MachineState.getMem, hme11_cd1], h112_cd1]
  -- 1464..1476: bi_copy(&x[j], &lo_b[j], L)
  obtain ⟨f1, rf1, hpcf1, hmf1, hx5_f1, hrf1⟩ := step_ld_ex (regions := regions) (s := loSt) (idx := 1464) (addr := sb + 112) (by omega) hpcloSt dec_1464 (by rw [(hcs_loSt .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
  obtain ⟨f2, rf2, hpcf2, hmf2, hx28_f2, hrf2⟩ := step_alu_ex (regions := regions) (s := f1) (idx := 1465) (rd := .x28) (val := 0#64) (by omega) hpcf1 dec_1465 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨f3, rf3, hpcf3, hmf3, hx28_f3, hrf3⟩ := step_alu_ex (regions := regions) (s := f2) (idx := 1466) (rd := .x28) (val := BitVec.ofNat 64 0 * BitVec.ofNat 64 k) (by omega) hpcf2 dec_1466 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_f2, (hrf2 .x8 (by decide)).trans ((hrf1 .x8 (by decide)).trans ((hcs_loSt .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1))]) (by decide)
  obtain ⟨f4, rf4, hpcf4, hmf4, hx28_f4, hrf4⟩ := step_alu_ex (regions := regions) (s := f3) (idx := 1467) (rd := .x28) (val := BitVec.ofNat 64 0 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) (by omega) hpcf3 dec_1467 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_f3, (hrf3 .x5 (by decide)).trans ((hrf2 .x5 (by decide)).trans (hx5_f1.trans h112_loSt))]) (by decide)
  obtain ⟨f5, rf5, hpcf5, hmf5, hx28_f5, hrf5⟩ := step_alu_ex (regions := regions) (s := f4) (idx := 1468) (rd := .x28) (val := (BitVec.ofNat 64 0 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) * BitVec.ofNat 64 (8 * L)) (by omega) hpcf4 dec_1468 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_f4, (hrf4 .x18 (by decide)).trans ((hrf3 .x18 (by decide)).trans ((hrf2 .x18 (by decide)).trans ((hrf1 .x18 (by decide)).trans ((hcs_loSt .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1))))]) (by decide)
  obtain ⟨f6, rf6, hpcf6, hmf6, hx10_f6, hrf6⟩ := step_alu_ex (regions := regions) (s := f5) (idx := 1469) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 0 j)) (by omega) hpcf5 dec_1469 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrf5 .x23 (by decide)).trans ((hrf4 .x23 (by decide)).trans ((hrf3 .x23 (by decide)).trans ((hrf2 .x23 (by decide)).trans ((hrf1 .x23 (by decide)).trans ((hcs_loSt .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1))))), hx28_f5, bv64_eAddr_eq]) (by decide)
  have hcs_f6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → f6.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrf6 r hn.2.1).trans ((hrf5 r hn.2.2).trans ((hrf4 r hn.2.2).trans ((hrf3 r hn.2.2).trans ((hrf2 r hn.2.2).trans ((hrf1 r hn.1).trans (hcs_loSt r hr h1))))))
  have hx5_f6 : f6.getReg .x5 = BitVec.ofNat 64 j :=
    (hrf6 .x5 (by decide)).trans ((hrf5 .x5 (by decide)).trans ((hrf4 .x5 (by decide)).trans ((hrf3 .x5 (by decide)).trans ((hrf2 .x5 (by decide)).trans (hx5_f1.trans h112_loSt)))))
  obtain ⟨f7, rf7, hpcf7, hmf7, hx29_f7, hrf7⟩ := step_alu_ex (regions := regions) (s := f6) (idx := 1470) (rd := .x29) (val := 2#64) (by omega) hpcf6 dec_1470 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨f8, rf8, hpcf8, hmf8, hx29_f8, hrf8⟩ := step_alu_ex (regions := regions) (s := f7) (idx := 1471) (rd := .x29) (val := BitVec.ofNat 64 2 * BitVec.ofNat 64 k) (by omega) hpcf7 dec_1471 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx29_f7, (hrf7 .x8 (by decide)).trans ((hcs_f6 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1)]) (by decide)
  obtain ⟨f9, rf9, hpcf9, hmf9, hx29_f9, hrf9⟩ := step_alu_ex (regions := regions) (s := f8) (idx := 1472) (rd := .x29) (val := BitVec.ofNat 64 2 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) (by omega) hpcf8 dec_1472 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx29_f8, (hrf8 .x5 (by decide)).trans ((hrf7 .x5 (by decide)).trans hx5_f6)]) (by decide)
  obtain ⟨f10, rf10, hpcf10, hmf10, hx29_f10, hrf10⟩ := step_alu_ex (regions := regions) (s := f9) (idx := 1473) (rd := .x29) (val := (BitVec.ofNat 64 2 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) * BitVec.ofNat 64 (8 * L)) (by omega) hpcf9 dec_1473 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx29_f9, (hrf9 .x18 (by decide)).trans ((hrf8 .x18 (by decide)).trans ((hrf7 .x18 (by decide)).trans ((hcs_f6 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)))]) (by decide)
  obtain ⟨f11, rf11, hpcf11, hmf11, hx11_f11, hrf11⟩ := step_alu_ex (regions := regions) (s := f10) (idx := 1474) (rd := .x11) (val := BitVec.ofNat 64 (eAddr eBase k L 2 j)) (by omega) hpcf10 dec_1474 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrf10 .x23 (by decide)).trans ((hrf9 .x23 (by decide)).trans ((hrf8 .x23 (by decide)).trans ((hrf7 .x23 (by decide)).trans ((hcs_f6 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1)))), hx29_f10, bv64_eAddr_eq]) (by decide)
  obtain ⟨f12, rf12, hpcf12, hmf12, hx12_f12, hrf12⟩ := step_alu_ex (regions := regions) (s := f11) (idx := 1475) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcf11 dec_1475 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrf11 .x9 (by decide)).trans ((hrf10 .x9 (by decide)).trans ((hrf9 .x9 (by decide)).trans ((hrf8 .x9 (by decide)).trans ((hrf7 .x9 (by decide)).trans ((hcs_f6 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨f13, rf13, hpcf13, hmf13, hx1_f13, hrf13⟩ := step_jal_ex (regions := regions) (s := f12) (idx := 1476) (target := lbl_bi_copy) (by omega) hpcf12 dec_1476 (pc_jal_bwd (off := 2091644) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hmf13_loSt : f13.mem = loSt.mem := hmf13.trans (hmf12.trans (hmf11.trans (hmf10.trans (hmf9.trans (hmf8.trans (hmf7.trans (hmf6.trans (hmf5.trans (hmf4.trans (hmf3.trans (hmf2.trans hmf1)))))))))))
  obtain ⟨sf, rsf, hpcf, hregsf, hmemsf, _, hSsf⟩ :=
    run_bi_copy (eAddr_buf ctx.he (show 0 * k + j < 5 * k + 1 by omega)) (eAddr_buf ctx.he (show 2 * k + j < 5 * k + 1 by omega)).toRead
      (Or.inr (eAddr_disj_eAddr (show 0 * k + j ≠ 2 * k + j by omega))) (by omega) (by omega) hpcf13 hx1_f13
      ((hrf13 .x10 (by decide)).trans ((hrf12 .x10 (by decide)).trans ((hrf11 .x10 (by decide)).trans ((hrf10 .x10 (by decide)).trans ((hrf9 .x10 (by decide)).trans ((hrf8 .x10 (by decide)).trans ((hrf7 .x10 (by decide)).trans hx10_f6)))))))
      ((hrf13 .x11 (by decide)).trans ((hrf12 .x11 (by decide)).trans hx11_f11))
      ((hrf13 .x12 (by decide)).trans hx12_f12)
  have hcs_sf : ∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregsf r hn.1).trans ((hrf13 r h1).trans ((hrf12 r hn.2.2.1).trans ((hrf11 r hn.2.1).trans ((hrf10 r hn.2.2.2).trans ((hrf9 r hn.2.2.2).trans ((hrf8 r hn.2.2.2).trans ((hrf7 r hn.2.2.2).trans (hcs_f6 r hr h1))))))))
  have hmem_all : MemExcept s sf (EnumSubModNoBest eBase k L sb tb j) := by
    let P := EnumSubModNoBest eBase k L sb tb j
    have h1 : MemExcept s sx1 P := hmem_sx1_s.mono fun a ha => by
      simp only [P, EnumSubModNoBest, EnumTmpNoBest, InRange] at ha ⊢
      rcases ha with h|h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨h.1, by omega⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, by omega⟩))))))))
    have h2 : MemExcept sx1 cd1 P := (MemExcept.of_mem_eq hmd8_sx1 _).trans (hmemcd1.mono fun a ha =>
      (cdivMod_to_enumTmpNoBest hLpos ha).elim (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
    have h3 : MemExcept cd1 loSt P := (MemExcept.of_mem_eq hme11_cd1 _).trans (MemExcept.of_memOnlyIn hmemloSt fun a h1 h2 =>
      Or.inr (Or.inl ⟨by unfold eAddr at h1 ⊢; simp only [hL24] at h1 ⊢; omega, by unfold eAddr at h2 ⊢; linarith [show (2 * k + j + 1) * (8 * L) = (2 * k + (j + 1)) * (8 * L) by ring]⟩))
    have h4 : MemExcept loSt sf P := (MemExcept.of_mem_eq hmf13_loSt _).trans (MemExcept.of_memOnlyIn hmemsf fun a h1 h2 =>
      Or.inl ⟨by unfold eAddr at h1 ⊢; simp only [hL24] at h1 ⊢; omega, by unfold eAddr at h2 ⊢; linarith [show (0 * k + j + 1) * (8 * L) = (0 * k + (j + 1)) * (8 * L) by ring]⟩)
    exact h1.trans (h2.trans (h3.trans h4))
  have hpres_slot : ∀ slot, (slot = 18 ∨ slot = 19 ∨ slot = 32) → getS sf (tb + slot * (8 * L)) L = getS s (tb + slot * (8 * L)) L := fun slot hslot => by
    have hlt_sl : tb + slot * (8 * L) + 8 * L ≤ 2 ^ 64 := by rcases hslot with rfl|rfl|rfl <;> omega
    refine getS_congr fun l hl => ?_
    let a := tb + slot * (8 * L) + 8 * l
    change rdW sf a = rdW s a
    have hdisj0 := eAddr_disj_slot ctx.he_tb (show 0 * k + j < 5 * k + 1 by omega) (slot := slot) (w := 8) (by rcases hslot with rfl|rfl|rfl <;> decide)
    have hdisj2 := eAddr_disj_slot ctx.he_tb (show 2 * k + j < 5 * k + 1 by omega) (slot := slot) (w := 8) (by rcases hslot with rfl|rfl|rfl <;> decide)
    rw [hmemsf.rdW_eq (by omega) (hdisj0.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        show rdW f13 a = rdW loSt a by simp [rdW, MachineState.getMem, hmf13_loSt],
        hmemloSt.rdW_eq (by omega) (hdisj2.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        show rdW e11 a = rdW cd1 a by simp [rdW, MachineState.getMem, hme11_cd1],
        hmemcd1 a (by omega) (by dsimp only [a]; rcases hslot with rfl|rfl|rfl <;> (simp only [CdivMod, SdivHdr, InRange, hL24] at htb_hdr ⊢; rintro (h|h|h|h|h|h) <;> first | omega | (rcases htb_hdr with h1|h1 <;> omega))),
        show rdW d8 a = rdW sx1 a by simp [rdW, MachineState.getMem, hmd8_sx1],
        hmem_sx1_s a (by omega) (by dsimp only [a]; rcases hslot with rfl|rfl|rfl <;> (simp only [InRange]; rintro (h|h) <;> omega))]
  have r_neg := (GuardedRunsLe.of_exact (((((((rn1.thenDo rn2).thenDo rn3).thenDo rn4).thenDo rn5).thenDo rn6).thenDo rn7).thenDo rn8)).thenDo rneg1
  have r_sub := (GuardedRunsLe.of_exact ((((((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7).thenDo ru8).thenDo ru9)).thenDo rsub1
  have r_cp1 := ((GuardedRunsLe.of_exact (((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6)).thenDo rcp1).thenDo rsx1
  have r_cd := (GuardedRunsLe.of_exact (((((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rd7).thenDo rd8)).thenDo rcd1
  have r_lo := (GuardedRunsLe.of_exact ((((((((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo re9).thenDo re10).thenDo re11)).thenDo rloSt
  have r_x := (GuardedRunsLe.of_exact ((((((((((((rf1.thenDo rf2).thenDo rf3).thenDo rf4).thenDo rf5).thenDo rf6).thenDo rf7).thenDo rf8).thenDo rf9).thenDo rf10).thenDo rf11).thenDo rf12).thenDo rf13)).thenDo rsf
  have r_all := ((((r_neg.thenDo r_sub).thenDo r_cp1).thenDo r_cd).thenDo r_lo).thenDo r_x
  refine ⟨sf, r_all.mono (by unfold cEnFresh2a; omega) (by simp only [instructionCycles]; unfold cEnFresh2a; omega),
    hpcf, hcs_sf, hmem_all,
    by have hdisj0 := eAddr_disj_hdr ctx.he_hdr (show 0 * k + j < 5 * k + 1 by omega)
       rw [hmemsf.rdW_eq (by omega) (hdisj0.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
           show rdW f13 (sb + 112) = rdW loSt (sb + 112) by simp [rdW, MachineState.getMem, hmf13_loSt], h112_loSt],
    (hpres_slot 19 (Or.inr (Or.inl rfl))).trans hSJ,
    (hpres_slot 18 (Or.inl rfl)).trans hRAD,
    (hpres_slot 32 (Or.inr (Or.inr rfl))).trans hDM1,
    by unfold readE
       have hle := eAddr_le_end (eBase := eBase) (L := L) (show 2 * k + j < 5 * k + 1 by omega)
       rw [hmemsf.getS_eq (by omega) (eAddr_disj_eAddr (show 2 * k + j ≠ 0 * k + j by omega)),
           show getS f13 (eAddr eBase k L 2 j) L = getS loSt (eAddr eBase k L 2 j) L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmf13_loSt]]
       exact hLO_val,
    by unfold readE
       rw [hSsf, show getS f13 (eAddr eBase k L 2 j) L = getS loSt (eAddr eBase k L 2 j) L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmf13_loSt]]
       exact hLO_val⟩

/-- Second half of `en_fresh_part2` (1477..1533 -> 1546): computes `hi_b[j] = (-sj + rad) / d_jp1`. -/
private theorem en_fresh_part2b {regions : MemoryRegions} {bBase mBase eBase k L sb tb j : Nat}
    {B : Fin k → Fin k → Int} (ctx : EnumCtx regions bBase mBase eBase k L sb tb B)
    (hj : j < k) {s : State} {sj rad d_jp1 : Int}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1477))
    (hinv : EnumInv ctx s)
    (h112 : rdW s (sb + 112) = BitVec.ofNat 64 j)
    (hSJ : getS s (tb + 19 * (8 * L)) L = sj)
    (hRAD : getS s (tb + 18 * (8 * L)) L = rad)
    (hDM1 : getS s (tb + 32 * (8 * L)) L = d_jp1)
    (hsj_bnd : |sj| < 2 ^ 877)
    (hrad_nn : 0 ≤ rad) (hrad_ub : rad ≤ 2 ^ 842)
    (hdm1_pos : 0 < d_jp1) :
    let hi := (-sj + rad) / d_jp1
    ∃ sf : State,
      GuardedRunsLe regions s sf (cEnFresh2b L) (cEnFresh2b L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1546) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (EnumSubModNoBest eBase k L sb tb j) ∧
      rdW sf (sb + 112) = BitVec.ofNat 64 j ∧
      readE sf eBase k L 2 j = readE s eBase k L 2 j ∧
      readE sf eBase k L 0 j = readE s eBase k L 0 j ∧
      readE sf eBase k L 3 j = hi := by
  let hi := (-sj + rad) / d_jp1
  have hL24 := ctx.hL24; have hk1 := ctx.hk1; have hk28 := ctx.hk28; have hLpos : 0 < L := by omega
  have he_tb := ctx.he_tb; have he_hdr := ctx.he_hdr; have hm_tb := ctx.hm_tb; have hm_hdr := ctx.hm_hdr; have htb_hdr := ctx.htb_hdr
  have hh_lt := ctx.hhdr.lt_pow64
  have h112r := ctx.hhdr.toRead.word (show 14 < 32 by decide)
  have hhe : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by
    have h := ctx.he.lt_pow64; rwa [show 8 * ((5 * k + 1) * L) = (5 * k + 1) * (8 * L) by ring] at h
  have hta_lt := ctx.h_ta.lt_pow64; have htq_lt := ctx.h_tq.lt_pow64
  have hrad_lt := ctx.h_rad.lt_pow64; have hsj_lt := ctx.h_sj.lt_pow64
  have hdm1_lt := ctx.h_dm1.lt_pow64; have hhi_lt := ctx.h_hi.lt_pow64
  have h_ta_L : BufOk regions tb L true := by simpa using ctx.h_ta.sub (off := 0) (n := L) (by omega)
  have h_tq_L : BufOk regions (tb + 4 * (8 * L)) L true := by simpa using ctx.h_tq.sub (off := 0) (n := L) (by omega)
  have h877_lt : (2 : Int) ^ 877 < 2 ^ (64 * L - 1) := by rw [hL24]; exact pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
  have h878_lt : (2 : Int) ^ 878 < 2 ^ (64 * L - 1) := by rw [hL24]; exact pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
  have h879_lt : (2 : Int) ^ 879 < 2 ^ (64 * L - 1) := by rw [hL24]; exact pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
  have h878_lt1535 : (2 : Int) ^ 878 < 2 ^ (64 * (2 * L) - 1) - 1 := by
    have h1 : (2 : Int) ^ 879 < 2 ^ (64 * (2 * L) - 1) := by rw [hL24]; exact pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
    have h2 : (2 : Int) ^ 879 = 2 ^ 878 + 2 ^ 878 := by rw [show (879 : Nat) = 878 + 1 by decide, pow_succ]; ring
    have hp : (1 : Int) < 2 ^ 878 := by simpa using pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (show 0 < 878 by decide)
    exact lt_sub_iff_add_lt.mpr ((add_lt_add_of_le_of_lt (le_refl ((2 : Int) ^ 878)) hp).trans (h2 ▸ h1))
  have hsj_abs := abs_lt.mp hsj_bnd
  have hsum_bnd : |-sj + rad| < 2 ^ 878 := by
    have h1 : (2 : Int) ^ 842 < 2 ^ 877 := pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
    have h2 : (2 : Int) ^ 878 = 2 ^ 877 + 2 ^ 877 := by rw [show (878 : Nat) = 877 + 1 by decide, pow_succ]; ring
    rw [abs_lt, h2]
    have hpos : (0 : Int) < 2 ^ 877 := by positivity
    constructor
    · calc -(2 ^ 877 + 2 ^ 877) < -2 ^ 877 + 0 := by
            rw [neg_add]; exact add_lt_add_right (neg_lt_zero.mpr hpos) _
        _ ≤ -sj + rad := add_le_add (neg_le_neg hsj_abs.2.le) hrad_nn
    · calc -sj + rad < 2 ^ 877 + 2 ^ 842 := add_lt_add_of_lt_of_le (neg_lt.mpr hsj_abs.1) hrad_ub
        _ < 2 ^ 877 + 2 ^ 877 := add_lt_add_right h1 _
  -- 1477..1484: bi_neg(T_HI=46, T_SJ=19, L) -> T_HI = -sj
  obtain ⟨n1, rn1, hpcn1, hmn1, hx10_n1, hrn1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 1477) (rd := .x10) (val := 46#64) (by omega) hpc dec_1477 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨n2, rn2, hpcn2, hmn2, hx10_n2, hrn2⟩ := step_alu_ex (regions := regions) (s := n1) (idx := 1478) (rd := .x10) (val := BitVec.ofNat 64 (46 * (8 * L))) (by omega) hpcn1 dec_1478 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_n1, (hrn1 .x18 (by decide)).trans hinv.2.2.1, show (46#64 : BitVec 64) = BitVec.ofNat 64 46 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨n3, rn3, hpcn3, hmn3, hx10_n3, hrn3⟩ := step_alu_ex (regions := regions) (s := n2) (idx := 1479) (rd := .x10) (val := BitVec.ofNat 64 (tb + 46 * (8 * L))) (by omega) hpcn2 dec_1479 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrn2 .x22 (by decide)).trans ((hrn1 .x22 (by decide)).trans hinv.2.2.2.2.2.1), hx10_n2, bv64_add]) (by decide)
  obtain ⟨n4, rn4, hpcn4, hmn4, hx11_n4, hrn4⟩ := step_alu_ex (regions := regions) (s := n3) (idx := 1480) (rd := .x11) (val := 19#64) (by omega) hpcn3 dec_1480 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨n5, rn5, hpcn5, hmn5, hx11_n5, hrn5⟩ := step_alu_ex (regions := regions) (s := n4) (idx := 1481) (rd := .x11) (val := BitVec.ofNat 64 (19 * (8 * L))) (by omega) hpcn4 dec_1481 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_n4, (hrn4 .x18 (by decide)).trans ((hrn3 .x18 (by decide)).trans ((hrn2 .x18 (by decide)).trans ((hrn1 .x18 (by decide)).trans hinv.2.2.1))), show (19#64 : BitVec 64) = BitVec.ofNat 64 19 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨n6, rn6, hpcn6, hmn6, hx11_n6, hrn6⟩ := step_alu_ex (regions := regions) (s := n5) (idx := 1482) (rd := .x11) (val := BitVec.ofNat 64 (tb + 19 * (8 * L))) (by omega) hpcn5 dec_1482 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrn5 .x22 (by decide)).trans ((hrn4 .x22 (by decide)).trans ((hrn3 .x22 (by decide)).trans ((hrn2 .x22 (by decide)).trans ((hrn1 .x22 (by decide)).trans hinv.2.2.2.2.2.1)))), hx11_n5, bv64_add]) (by decide)
  obtain ⟨n7, rn7, hpcn7, hmn7, hx12_n7, hrn7⟩ := step_alu_ex (regions := regions) (s := n6) (idx := 1483) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcn6 dec_1483 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrn6 .x9 (by decide)).trans ((hrn5 .x9 (by decide)).trans ((hrn4 .x9 (by decide)).trans ((hrn3 .x9 (by decide)).trans ((hrn2 .x9 (by decide)).trans ((hrn1 .x9 (by decide)).trans hinv.2.1))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨n8, rn8, hpcn8, hmn8, hx1_n8, hrn8⟩ := step_jal_ex (regions := regions) (s := n7) (idx := 1484) (target := lbl_bi_neg) (by omega) hpcn7 dec_1484 (pc_jal_bwd (off := 2091692) (by decide) (by decide) (by omega) (by simp [lbl_bi_neg])) (by decide)
  have hmn8_s : n8.mem = s.mem := hmn8.trans (hmn7.trans (hmn6.trans (hmn5.trans (hmn4.trans (hmn3.trans (hmn2.trans hmn1))))))
  obtain ⟨neg2, rneg2, hpcneg2, hregneg2, hmemneg2, hUneg2⟩ :=
    run_bi_neg ctx.h_hi ctx.h_sj.toRead (Or.inr (Or.inr (by omega))) (by omega) (by omega) hpcn8 hx1_n8
      ((hrn8 .x10 (by decide)).trans ((hrn7 .x10 (by decide)).trans ((hrn6 .x10 (by decide)).trans ((hrn5 .x10 (by decide)).trans ((hrn4 .x10 (by decide)).trans hx10_n3)))))
      ((hrn8 .x11 (by decide)).trans ((hrn7 .x11 (by decide)).trans hx11_n6))
      ((hrn8 .x12 (by decide)).trans hx12_n7)
  have hcs_neg2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → neg2.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregneg2 r hn.1).trans ((hrn8 r h1).trans ((hrn7 r hn.2.2.2).trans ((hrn6 r hn.2.2.1).trans ((hrn5 r hn.2.2.1).trans ((hrn4 r hn.2.2.1).trans ((hrn3 r hn.2.1).trans ((hrn2 r hn.2.1).trans (hrn1 r hn.2.1))))))))
  have hHI_neg2 : getS neg2 (tb + 46 * (8 * L)) L = -sj := by
    have h1 : getS n8 (tb + 19 * (8 * L)) L = sj := (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmn8_s]).trans hSJ
    exact (getS_neg_of_getU hLpos hUneg2 (by rw [h1]; omega)).trans (by rw [h1])
  -- 1485..1493: bi_add(T_HI=46, T_HI=46, T_RAD=18, L) -> T_HI = -sj + rad
  obtain ⟨u1, ru1, hpcu1, hmu1, hx10_u1, hru1⟩ := step_alu_ex (regions := regions) (s := neg2) (idx := 1485) (rd := .x10) (val := 46#64) (by omega) hpcneg2 dec_1485 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx10_u2, hru2⟩ := step_alu_ex (regions := regions) (s := u1) (idx := 1486) (rd := .x10) (val := BitVec.ofNat 64 (46 * (8 * L))) (by omega) hpcu1 dec_1486 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_u1, (hru1 .x18 (by decide)).trans ((hcs_neg2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1), show (46#64 : BitVec 64) = BitVec.ofNat 64 46 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨u3, ru3, hpcu3, hmu3, hx10_u3, hru3⟩ := step_alu_ex (regions := regions) (s := u2) (idx := 1487) (rd := .x10) (val := BitVec.ofNat 64 (tb + 46 * (8 * L))) (by omega) hpcu2 dec_1487 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru2 .x22 (by decide)).trans ((hru1 .x22 (by decide)).trans ((hcs_neg2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)), hx10_u2, bv64_add]) (by decide)
  obtain ⟨u4, ru4, hpcu4, hmu4, hx11_u4, hru4⟩ := step_alu_ex (regions := regions) (s := u3) (idx := 1488) (rd := .x11) (val := BitVec.ofNat 64 (tb + 46 * (8 * L))) (by omega) hpcu3 dec_1488 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_u3, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨u5, ru5, hpcu5, hmu5, hx12_u5, hru5⟩ := step_alu_ex (regions := regions) (s := u4) (idx := 1489) (rd := .x12) (val := 18#64) (by omega) hpcu4 dec_1489 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨u6, ru6, hpcu6, hmu6, hx12_u6, hru6⟩ := step_alu_ex (regions := regions) (s := u5) (idx := 1490) (rd := .x12) (val := BitVec.ofNat 64 (18 * (8 * L))) (by omega) hpcu5 dec_1490 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_u5, (hru5 .x18 (by decide)).trans ((hru4 .x18 (by decide)).trans ((hru3 .x18 (by decide)).trans ((hru2 .x18 (by decide)).trans ((hru1 .x18 (by decide)).trans ((hcs_neg2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1))))), show (18#64 : BitVec 64) = BitVec.ofNat 64 18 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨u7, ru7, hpcu7, hmu7, hx12_u7, hru7⟩ := step_alu_ex (regions := regions) (s := u6) (idx := 1491) (rd := .x12) (val := BitVec.ofNat 64 (tb + 18 * (8 * L))) (by omega) hpcu6 dec_1491 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru6 .x22 (by decide)).trans ((hru5 .x22 (by decide)).trans ((hru4 .x22 (by decide)).trans ((hru3 .x22 (by decide)).trans ((hru2 .x22 (by decide)).trans ((hru1 .x22 (by decide)).trans ((hcs_neg2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)))))), hx12_u6, bv64_add]) (by decide)
  obtain ⟨u8, ru8, hpcu8, hmu8, hx13_u8, hru8⟩ := step_alu_ex (regions := regions) (s := u7) (idx := 1492) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcu7 dec_1492 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru7 .x9 (by decide)).trans ((hru6 .x9 (by decide)).trans ((hru5 .x9 (by decide)).trans ((hru4 .x9 (by decide)).trans ((hru3 .x9 (by decide)).trans ((hru2 .x9 (by decide)).trans ((hru1 .x9 (by decide)).trans ((hcs_neg2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨u9, ru9, hpcu9, hmu9, hx1_u9, hru9⟩ := step_jal_ex (regions := regions) (s := u8) (idx := 1493) (target := lbl_bi_add) (by omega) hpcu8 dec_1493 (pc_jal_bwd (off := 2091712) (by decide) (by decide) (by omega) (by simp [lbl_bi_add])) (by decide)
  have hmu9_neg2 : u9.mem = neg2.mem := hmu9.trans (hmu8.trans (hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1)))))))
  obtain ⟨add2, radd2, hpcadd2, hregadd2, hmemadd2, hUadd2⟩ :=
    run_bi_add ctx.h_hi ctx.h_hi.toRead ctx.h_rad.toRead (Or.inl rfl) (Or.inr (Or.inr (by omega))) (by omega) (by omega) hpcu9 hx1_u9
      ((hru9 .x10 (by decide)).trans ((hru8 .x10 (by decide)).trans ((hru7 .x10 (by decide)).trans ((hru6 .x10 (by decide)).trans ((hru5 .x10 (by decide)).trans ((hru4 .x10 (by decide)).trans hx10_u3))))))
      ((hru9 .x11 (by decide)).trans ((hru8 .x11 (by decide)).trans ((hru7 .x11 (by decide)).trans ((hru6 .x11 (by decide)).trans ((hru5 .x11 (by decide)).trans hx11_u4)))))
      ((hru9 .x12 (by decide)).trans ((hru8 .x12 (by decide)).trans hx12_u7))
      ((hru9 .x13 (by decide)).trans hx13_u8)
  have hcs_add2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → add2.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregadd2 r hn.1).trans ((hru9 r h1).trans ((hru8 r hn.2.2.2.2).trans ((hru7 r hn.2.2.2.1).trans ((hru6 r hn.2.2.2.1).trans ((hru5 r hn.2.2.2.1).trans ((hru4 r hn.2.2.1).trans ((hru3 r hn.2.1).trans ((hru2 r hn.2.1).trans ((hru1 r hn.2.1).trans (hcs_neg2 r hr h1))))))))))
  have hHI_add2 : getS add2 (tb + 46 * (8 * L)) L = -sj + rad := by
    have ha : getS u9 (tb + 46 * (8 * L)) L = -sj := (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu9_neg2]).trans hHI_neg2
    have hb : getS u9 (tb + 18 * (8 * L)) L = rad := by
      rw [show getS u9 (tb + 18 * (8 * L)) L = getS neg2 (tb + 18 * (8 * L)) L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu9_neg2],
          hmemneg2.getS_eq (by omega) (Or.inl (by omega)),
          show getS n8 (tb + 18 * (8 * L)) L = getS s (tb + 18 * (8 * L)) L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmn8_s], hRAD]
    have hs := abs_lt.mp hsum_bnd
    exact (getS_add_of_getU hLpos hUadd2 (by rw [ha, hb]; omega) (by rw [ha, hb]; omega)).trans (by rw [ha, hb])
  -- 1494..1499: bi_copy(T_A, T_HI, L)
  obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ := step_alu_ex (regions := regions) (s := add2) (idx := 1494) (rd := .x10) (val := BitVec.ofNat 64 tb) (by omega) hpcadd2 dec_1494 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hcs_add2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx11_c2, hrc2⟩ := step_alu_ex (regions := regions) (s := c1) (idx := 1495) (rd := .x11) (val := 46#64) (by omega) hpcc1 dec_1495 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx11_c3, hrc3⟩ := step_alu_ex (regions := regions) (s := c2) (idx := 1496) (rd := .x11) (val := BitVec.ofNat 64 (46 * (8 * L))) (by omega) hpcc2 dec_1496 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_c2, (hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans ((hcs_add2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)), show (46#64 : BitVec 64) = BitVec.ofNat 64 46 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx11_c4, hrc4⟩ := step_alu_ex (regions := regions) (s := c3) (idx := 1497) (rd := .x11) (val := BitVec.ofNat 64 (tb + 46 * (8 * L))) (by omega) hpcc3 dec_1497 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc3 .x22 (by decide)).trans ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans ((hcs_add2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1))), hx11_c3, bv64_add]) (by decide)
  obtain ⟨c5, rc5, hpcc5, hmc5, hx12_c5, hrc5⟩ := step_alu_ex (regions := regions) (s := c4) (idx := 1498) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcc4 dec_1498 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc4 .x9 (by decide)).trans ((hrc3 .x9 (by decide)).trans ((hrc2 .x9 (by decide)).trans ((hrc1 .x9 (by decide)).trans ((hcs_add2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1)))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨c6, rc6, hpcc6, hmc6, hx1_c6, hrc6⟩ := step_jal_ex (regions := regions) (s := c5) (idx := 1499) (target := lbl_bi_copy) (by omega) hpcc5 dec_1499 (pc_jal_bwd (off := 2091552) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hmc6_add2 : c6.mem = add2.mem := hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1))))
  obtain ⟨cp2, rcp2, hpccp2, hregcp2, hmemcp2, _, hScp2⟩ :=
    run_bi_copy h_ta_L ctx.h_hi.toRead (Or.inr (Or.inl (by omega))) (by omega) (by omega) hpcc6 hx1_c6
      ((hrc6 .x10 (by decide)).trans ((hrc5 .x10 (by decide)).trans ((hrc4 .x10 (by decide)).trans ((hrc3 .x10 (by decide)).trans ((hrc2 .x10 (by decide)).trans hx10_c1)))))
      ((hrc6 .x11 (by decide)).trans ((hrc5 .x11 (by decide)).trans hx11_c4))
      ((hrc6 .x12 (by decide)).trans hx12_c5)
  have hcs_cp2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → cp2.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregcp2 r hn.1).trans ((hrc6 r h1).trans ((hrc5 r hn.2.2.2).trans ((hrc4 r hn.2.2.1).trans ((hrc3 r hn.2.2.1).trans ((hrc2 r hn.2.2.1).trans ((hrc1 r hn.2.1).trans (hcs_add2 r hr h1)))))))
  -- 1500..1513: en_sext_block -> T_A[2L] = -sj + rad
  obtain ⟨sx2, rsx2, hpcsx2, hregsx2, hmemsx2, hSsx2⟩ :=
    en_sext_block (base := 1500) ctx.h_ta hLpos (by omega) (by decide)
      dec_1500 dec_1501 dec_1502 dec_1503 dec_1504 dec_1505 dec_1506 dec_1507 dec_1508 dec_1509 dec_1510 dec_1511 dec_1512 dec_1513
      hpccp2 ((hcs_cp2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1)
      ((hcs_cp2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)
  have hcs_sx2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → sx2.getReg r = s.getReg r := fun r hr h1 =>
    (hregsx2 r hr).trans (hcs_cp2 r hr h1)
  have hTA_sx2 : getS sx2 tb (2 * L) = -sj + rad := by
    rw [hSsx2, hScp2, show getS c6 (tb + 46 * (8 * L)) L = getS add2 (tb + 46 * (8 * L)) L from
      getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmc6_add2], hHI_add2]
  -- 1514..1521: bi_fdiv_pos(T_Q=4, T_A=0, T_DM1=32) -> T_Q = hi
  obtain ⟨d1, rd1, hpcd1, hmd1, hx10_d1, hrd1⟩ := step_alu_ex (regions := regions) (s := sx2) (idx := 1514) (rd := .x10) (val := 4#64) (by omega) hpcsx2 dec_1514 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨d2, rd2, hpcd2, hmd2, hx10_d2, hrd2⟩ := step_alu_ex (regions := regions) (s := d1) (idx := 1515) (rd := .x10) (val := BitVec.ofNat 64 (4 * (8 * L))) (by omega) hpcd1 dec_1515 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_d1, (hrd1 .x18 (by decide)).trans ((hcs_sx2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1), show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨d3, rd3, hpcd3, hmd3, hx10_d3, hrd3⟩ := step_alu_ex (regions := regions) (s := d2) (idx := 1516) (rd := .x10) (val := BitVec.ofNat 64 (tb + 4 * (8 * L))) (by omega) hpcd2 dec_1516 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd2 .x22 (by decide)).trans ((hrd1 .x22 (by decide)).trans ((hcs_sx2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)), hx10_d2, bv64_add]) (by decide)
  obtain ⟨d4, rd4, hpcd4, hmd4, hx11_d4, hrd4⟩ := step_alu_ex (regions := regions) (s := d3) (idx := 1517) (rd := .x11) (val := BitVec.ofNat 64 tb) (by omega) hpcd3 dec_1517 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd3 .x22 (by decide)).trans ((hrd2 .x22 (by decide)).trans ((hrd1 .x22 (by decide)).trans ((hcs_sx2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨d5, rd5, hpcd5, hmd5, hx12_d5, hrd5⟩ := step_alu_ex (regions := regions) (s := d4) (idx := 1518) (rd := .x12) (val := 32#64) (by omega) hpcd4 dec_1518 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨d6, rd6, hpcd6, hmd6, hx12_d6, hrd6⟩ := step_alu_ex (regions := regions) (s := d5) (idx := 1519) (rd := .x12) (val := BitVec.ofNat 64 (32 * (8 * L))) (by omega) hpcd5 dec_1519 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_d5, (hrd5 .x18 (by decide)).trans ((hrd4 .x18 (by decide)).trans ((hrd3 .x18 (by decide)).trans ((hrd2 .x18 (by decide)).trans ((hrd1 .x18 (by decide)).trans ((hcs_sx2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1))))), show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨d7, rd7, hpcd7, hmd7, hx12_d7, hrd7⟩ := step_alu_ex (regions := regions) (s := d6) (idx := 1520) (rd := .x12) (val := BitVec.ofNat 64 (tb + 32 * (8 * L))) (by omega) hpcd6 dec_1520 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd6 .x22 (by decide)).trans ((hrd5 .x22 (by decide)).trans ((hrd4 .x22 (by decide)).trans ((hrd3 .x22 (by decide)).trans ((hrd2 .x22 (by decide)).trans ((hrd1 .x22 (by decide)).trans ((hcs_sx2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)))))), hx12_d6, bv64_add]) (by decide)
  obtain ⟨d8, rd8, hpcd8, hmd8, hx1_d8, hrd8⟩ := step_jal_ex (regions := regions) (s := d7) (idx := 1521) (target := lbl_bi_fdiv_pos) (by omega) hpcd7 dec_1521 (pc_jal_bwd (off := 2093112) (by decide) (by decide) (by omega) (by simp [lbl_bi_fdiv_pos])) (by decide)
  have hmd8_sx2 : d8.mem = sx2.mem := hmd8.trans (hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1))))))
  have hcs_d8 : ∀ r, IsCalleeSaved r → r ≠ .x1 → d8.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrd8 r h1).trans ((hrd7 r hn.2.2).trans ((hrd6 r hn.2.2).trans ((hrd5 r hn.2.2).trans ((hrd4 r hn.2.1).trans ((hrd3 r hn.1).trans ((hrd2 r hn.1).trans ((hrd1 r hn.1).trans (hcs_sx2 r hr h1))))))))
  have hmem_sx2_s : MemExcept s sx2 (fun a => InRange a tb (tb + 2 * (8 * L)) ∨ InRange a (tb + 46 * (8 * L)) (tb + 47 * (8 * L))) := by
    let P : Nat → Prop := fun a => InRange a tb (tb + 2 * (8 * L)) ∨ InRange a (tb + 46 * (8 * L)) (tb + 47 * (8 * L))
    have h1 : MemExcept s neg2 P := (MemExcept.of_mem_eq hmn8_s _).trans (MemExcept.of_memOnlyIn hmemneg2 fun a h1 h2 => Or.inr ⟨h1, by omega⟩)
    have h2 : MemExcept neg2 add2 P := (MemExcept.of_mem_eq hmu9_neg2 _).trans (MemExcept.of_memOnlyIn hmemadd2 fun a h1 h2 => Or.inr ⟨h1, by omega⟩)
    have h3 : MemExcept add2 cp2 P := (MemExcept.of_mem_eq hmc6_add2 _).trans (MemExcept.of_memOnlyIn hmemcp2 fun a h1 h2 => Or.inl ⟨h1, by omega⟩)
    have h4 : MemExcept cp2 sx2 P := MemExcept.of_memOnlyIn hmemsx2 fun a h1 h2 => Or.inl ⟨by omega, by omega⟩
    exact h1.trans (h2.trans (h3.trans h4))
  have hDM1_d8 : getS d8 (tb + 32 * (8 * L)) L = d_jp1 := by
    rw [show getS d8 (tb + 32 * (8 * L)) L = getS sx2 (tb + 32 * (8 * L)) L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmd8_sx2],
        show getS sx2 (tb + 32 * (8 * L)) L = getS s (tb + 32 * (8 * L)) L from getS_congr fun l hl => hmem_sx2_s _ (by omega) (by simp only [InRange]; rintro (h|h) <;> omega), hDM1]
  have hTA_d8 : getS d8 tb (2 * L) = -sj + rad :=
    (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmd8_sx2]).trans hTA_sx2
  obtain ⟨fd2, rfd2, hpcfd2, hregfd2, hmemfd2, hfd2_le, hfd2_lt⟩ :=
    run_bi_fdiv_pos ctx.h_tq ctx.h_ta.toRead ctx.h_dm1.toRead ctx.h_tr ctx.h_tsc ctx.hhdr hLpos (by omega) (by omega)
      (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) Or.inr)
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (by rw [hDM1_d8]; exact hdm1_pos)
      (by rw [hTA_d8]; have := abs_lt.mp hsum_bnd; omega)
      hpcd8 hx1_d8
      ((hrd8 .x10 (by decide)).trans ((hrd7 .x10 (by decide)).trans ((hrd6 .x10 (by decide)).trans ((hrd5 .x10 (by decide)).trans ((hrd4 .x10 (by decide)).trans hx10_d3)))))
      ((hrd8 .x11 (by decide)).trans ((hrd7 .x11 (by decide)).trans ((hrd6 .x11 (by decide)).trans ((hrd5 .x11 (by decide)).trans hx11_d4))))
      ((hrd8 .x12 (by decide)).trans hx12_d7)
      ((hcs_d8 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1)
      ((hcs_d8 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)
      ((hcs_d8 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1)
      ((hcs_d8 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)
  have hcs_fd2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → fd2.getReg r = s.getReg r := fun r hr h1 =>
    (hregfd2 r hr).trans (hcs_d8 r hr h1)
  have hTQ_2L : getS fd2 (tb + 4 * (8 * L)) (2 * L) = hi := by
    rw [hDM1_d8, hTA_d8] at hfd2_le hfd2_lt
    exact getS_fdiv_eq hdm1_pos hfd2_le hfd2_lt
  have hhi_bnd : |hi| < 2 ^ 879 := by
    have hle : |hi| ≤ 2 ^ 878 := ediv_abs_lt_of_abs_lt hdm1_pos (by positivity) hsum_bnd
    have h2 : (2 : Int) ^ 879 = 2 * 2 ^ 878 := by rw [show (879 : Nat) = 878 + 1 by decide, pow_succ]; ring
    have hp : (0 : Int) < 2 ^ 878 := by positivity
    omega
  have hTQ_L : getS fd2 (tb + 4 * (8 * L)) L = hi := by
    have h := abs_lt.mp hhi_bnd
    exact getS_trunc_eq hLpos hTQ_2L (by omega) (by omega)
  have h112_fd2 : rdW fd2 (sb + 112) = BitVec.ofNat 64 j := by
    rw [hmemfd2 (sb + 112) (by omega) (by simp only [CdivMod, SdivHdr, InRange, hL24] at htb_hdr ⊢; rintro (h|h|h|h|h|h) <;> first | (rcases htb_hdr with h1|h1 <;> omega) | omega),
        show rdW d8 (sb + 112) = rdW sx2 (sb + 112) by simp [rdW, MachineState.getMem, hmd8_sx2],
        hmem_sx2_s (sb + 112) (by omega) (by simp only [InRange, hL24] at htb_hdr ⊢; rintro (h|h) <;> rcases htb_hdr with h1|h1 <;> omega), h112]
  -- 1522..1532: bi_copy(&hi_b[j], T_Q, L)
  obtain ⟨e1, re1, hpce1, hme1, hx5_e1, hre1⟩ := step_ld_ex (regions := regions) (s := fd2) (idx := 1522) (addr := sb + 112) (by omega) hpcfd2 dec_1522 (by rw [(hcs_fd2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx28_e2, hre2⟩ := step_alu_ex (regions := regions) (s := e1) (idx := 1523) (rd := .x28) (val := 3#64) (by omega) hpce1 dec_1523 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hx28_e3, hre3⟩ := step_alu_ex (regions := regions) (s := e2) (idx := 1524) (rd := .x28) (val := BitVec.ofNat 64 3 * BitVec.ofNat 64 k) (by omega) hpce2 dec_1524 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_e2, (hre2 .x8 (by decide)).trans ((hre1 .x8 (by decide)).trans ((hcs_fd2 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1))]) (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx28_e4, hre4⟩ := step_alu_ex (regions := regions) (s := e3) (idx := 1525) (rd := .x28) (val := BitVec.ofNat 64 3 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) (by omega) hpce3 dec_1525 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_e3, (hre3 .x5 (by decide)).trans ((hre2 .x5 (by decide)).trans (hx5_e1.trans h112_fd2))]) (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx28_e5, hre5⟩ := step_alu_ex (regions := regions) (s := e4) (idx := 1526) (rd := .x28) (val := (BitVec.ofNat 64 3 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) * BitVec.ofNat 64 (8 * L)) (by omega) hpce4 dec_1526 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_e4, (hre4 .x18 (by decide)).trans ((hre3 .x18 (by decide)).trans ((hre2 .x18 (by decide)).trans ((hre1 .x18 (by decide)).trans ((hcs_fd2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1))))]) (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx10_e6, hre6⟩ := step_alu_ex (regions := regions) (s := e5) (idx := 1527) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 3 j)) (by omega) hpce5 dec_1527 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre5 .x23 (by decide)).trans ((hre4 .x23 (by decide)).trans ((hre3 .x23 (by decide)).trans ((hre2 .x23 (by decide)).trans ((hre1 .x23 (by decide)).trans ((hcs_fd2 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1))))), hx28_e5, bv64_eAddr_eq]) (by decide)
  have hcs_e6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → e6.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hre6 r hn.2.1).trans ((hre5 r hn.2.2).trans ((hre4 r hn.2.2).trans ((hre3 r hn.2.2).trans ((hre2 r hn.2.2).trans ((hre1 r hn.1).trans (hcs_fd2 r hr h1))))))
  obtain ⟨e7, re7, hpce7, hme7, hx11_e7, hre7⟩ := step_alu_ex (regions := regions) (s := e6) (idx := 1528) (rd := .x11) (val := 4#64) (by omega) hpce6 dec_1528 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨e8, re8, hpce8, hme8, hx11_e8, hre8⟩ := step_alu_ex (regions := regions) (s := e7) (idx := 1529) (rd := .x11) (val := BitVec.ofNat 64 (4 * (8 * L))) (by omega) hpce7 dec_1529 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_e7, (hre7 .x18 (by decide)).trans ((hcs_e6 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1), show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨e9, re9, hpce9, hme9, hx11_e9, hre9⟩ := step_alu_ex (regions := regions) (s := e8) (idx := 1530) (rd := .x11) (val := BitVec.ofNat 64 (tb + 4 * (8 * L))) (by omega) hpce8 dec_1530 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre8 .x22 (by decide)).trans ((hre7 .x22 (by decide)).trans ((hcs_e6 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)), hx11_e8, bv64_add]) (by decide)
  obtain ⟨e10, re10, hpce10, hme10, hx12_e10, hre10⟩ := step_alu_ex (regions := regions) (s := e9) (idx := 1531) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpce9 dec_1531 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre9 .x9 (by decide)).trans ((hre8 .x9 (by decide)).trans ((hre7 .x9 (by decide)).trans ((hcs_e6 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨e11, re11, hpce11, hme11, hx1_e11, hre11⟩ := step_jal_ex (regions := regions) (s := e10) (idx := 1532) (target := lbl_bi_copy) (by omega) hpce10 dec_1532 (pc_jal_bwd (off := 2091420) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hme11_fd2 : e11.mem = fd2.mem := hme11.trans (hme10.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))))))
  obtain ⟨hiSt, rhiSt, hpchiSt, hreghiSt, hmemhiSt, _, hShiSt⟩ :=
    run_bi_copy (eAddr_buf ctx.he (show 3 * k + j < 5 * k + 1 by omega)) h_tq_L.toRead
      (Or.inr (eAddr_disj_slot ctx.he_tb (show 3 * k + j < 5 * k + 1 by omega) (slot := 4) (w := 8) (by decide))) (by omega) (by omega) hpce11 hx1_e11
      ((hre11 .x10 (by decide)).trans ((hre10 .x10 (by decide)).trans ((hre9 .x10 (by decide)).trans ((hre8 .x10 (by decide)).trans ((hre7 .x10 (by decide)).trans hx10_e6)))))
      ((hre11 .x11 (by decide)).trans ((hre10 .x11 (by decide)).trans hx11_e9))
      ((hre11 .x12 (by decide)).trans hx12_e10)
  have hcs_hiSt : ∀ r, IsCalleeSaved r → r ≠ .x1 → hiSt.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hreghiSt r hn.1).trans ((hre11 r h1).trans ((hre10 r hn.2.2).trans ((hre9 r hn.2.1).trans ((hre8 r hn.2.1).trans ((hre7 r hn.2.1).trans (hcs_e6 r hr h1))))))
  -- 1533: JAL x0 52 -> 1546
  obtain ⟨sf, rj, hpcf, hmj, hrj⟩ := step_j_ex (regions := regions) (s := hiSt) (idx := 1533) (target := 1546) (by omega) hpchiSt dec_1533 (pc_jal_fwd (off := 52) (by decide) (by decide))
  have hmem_all : MemExcept s sf (EnumSubModNoBest eBase k L sb tb j) := by
    let P := EnumSubModNoBest eBase k L sb tb j
    have h1 : MemExcept s sx2 P := hmem_sx2_s.mono fun a ha => by
      simp only [P, EnumSubModNoBest, EnumTmpNoBest, InRange] at ha ⊢
      rcases ha with h|h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨h.1, by omega⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))))))
    have h2 : MemExcept sx2 fd2 P := (MemExcept.of_mem_eq hmd8_sx2 _).trans (hmemfd2.mono fun a ha =>
      (cdivMod_to_enumTmpNoBest hLpos ha).elim (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) (fun h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
    have h3 : MemExcept fd2 sf P := (MemExcept.of_mem_eq hme11_fd2 _).trans ((MemExcept.of_memOnlyIn hmemhiSt fun a h1 h2 =>
      Or.inr (Or.inr (Or.inl ⟨by unfold eAddr at h1 ⊢; simp only [hL24] at h1 ⊢; omega, by unfold eAddr at h2 ⊢; linarith [show (3 * k + j + 1) * (8 * L) = (3 * k + (j + 1)) * (8 * L) by ring]⟩))).trans (MemExcept.of_mem_eq hmj _))
    exact h1.trans (h2.trans h3)
  have hpres_e : ∀ bank, bank < 3 → readE sf eBase k L bank j = readE s eBase k L bank j := fun bank hbk => by
    have hbk2 : bank * k ≤ 2 * k := Nat.mul_le_mul_right k (by omega)
    have hle := eAddr_le_end (eBase := eBase) (L := L) (show bank * k + j < 5 * k + 1 by omega)
    have hge := eAddr_ge eBase k L bank j
    have hdisj := eAddr_disj_eAddr (eBase := eBase) (k := k) (L := L) (show bank * k + j ≠ 3 * k + j by omega)
    refine getS_congr fun l hl => ?_
    let a := eAddr eBase k L bank j + 8 * l
    change rdW sf a = rdW s a
    rw [show rdW sf a = rdW hiSt a by simp [rdW, MachineState.getMem, hmj],
        hmemhiSt.rdW_eq (by omega) (hdisj.elim (fun h => Or.inl (by dsimp only [a]; omega)) (fun h => Or.inr (by dsimp only [a]; omega))),
        show rdW e11 a = rdW fd2 a by simp [rdW, MachineState.getMem, hme11_fd2],
        hmemfd2 a (by omega) (by dsimp only [a]; simp only [CdivMod, SdivHdr, InRange, hL24] at he_tb he_hdr hle hge ⊢; rintro (h|h|h|h|h|h) <;> first | (rcases he_tb with h1|h1 <;> omega) | (rcases he_hdr with h1|h1 <;> omega)),
        show rdW d8 a = rdW sx2 a by simp [rdW, MachineState.getMem, hmd8_sx2],
        hmem_sx2_s a (by omega) (by dsimp only [a]; simp only [InRange, hL24] at he_tb hle hge ⊢; rintro (h|h) <;> rcases he_tb with h1|h1 <;> omega)]
  have r_neg := (GuardedRunsLe.of_exact (((((((rn1.thenDo rn2).thenDo rn3).thenDo rn4).thenDo rn5).thenDo rn6).thenDo rn7).thenDo rn8)).thenDo rneg2
  have r_add := (GuardedRunsLe.of_exact ((((((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7).thenDo ru8).thenDo ru9)).thenDo radd2
  have r_cp2 := ((GuardedRunsLe.of_exact (((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6)).thenDo rcp2).thenDo rsx2
  have r_fd := (GuardedRunsLe.of_exact (((((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rd7).thenDo rd8)).thenDo rfd2
  have r_hi := ((GuardedRunsLe.of_exact ((((((((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo re9).thenDo re10).thenDo re11)).thenDo rhiSt).thenDo (GuardedRunsLe.of_exact rj)
  have r_all := (((r_neg.thenDo r_add).thenDo r_cp2).thenDo r_fd).thenDo r_hi
  refine ⟨sf, r_all.mono (by unfold cEnFresh2b; omega) (by simp only [instructionCycles]; unfold cEnFresh2b; omega),
    hpcf, fun r hr h1 => (hrj r).trans (hcs_hiSt r hr h1), hmem_all,
    by have hdisj3 := eAddr_disj_hdr ctx.he_hdr (show 3 * k + j < 5 * k + 1 by omega)
       rw [show rdW sf (sb + 112) = rdW hiSt (sb + 112) by simp [rdW, MachineState.getMem, hmj],
           hmemhiSt.rdW_eq (by omega) (hdisj3.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
           show rdW e11 (sb + 112) = rdW fd2 (sb + 112) by simp [rdW, MachineState.getMem, hme11_fd2], h112_fd2],
    hpres_e 2 (by omega), hpres_e 0 (by omega),
    by unfold readE
       rw [show getS sf (eAddr eBase k L 3 j) L = getS hiSt (eAddr eBase k L 3 j) L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmj],
           hShiSt, show getS e11 (tb + 4 * (8 * L)) L = getS fd2 (tb + 4 * (8 * L)) L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hme11_fd2], hTQ_L]⟩

theorem en_fresh_part2 {regions : MemoryRegions} {bBase mBase eBase k L sb tb j : Nat}
    {B : Fin k → Fin k → Int} (ctx : EnumCtx regions bBase mBase eBase k L sb tb B)
    (hj : j < k) {s : State} {sj rad d_jp1 : Int}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1408))
    (hinv : EnumInv ctx s)
    (h112 : rdW s (sb + 112) = BitVec.ofNat 64 j)
    (hSJ : getS s (tb + 19 * (8 * L)) L = sj)
    (hRAD : getS s (tb + 18 * (8 * L)) L = rad)
    (hDM1 : getS s (tb + 32 * (8 * L)) L = d_jp1)
    (hsj_bnd : |sj| < 2 ^ 877)
    (hrad_nn : 0 ≤ rad) (hrad_ub : rad ≤ 2 ^ 842)
    (hdm1_pos : 0 < d_jp1) :
    let lo := cdiv (-sj - rad) d_jp1
    let hi := (-sj + rad) / d_jp1
    ∃ sf : State,
      GuardedRunsLe regions s sf (cEnFresh2 L) (cEnFresh2 L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1546) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (EnumSubModNoBest eBase k L sb tb j) ∧
      rdW sf (sb + 112) = BitVec.ofNat 64 j ∧
      readE sf eBase k L 2 j = lo ∧
      readE sf eBase k L 0 j = lo ∧
      readE sf eBase k L 3 j = hi := by
  obtain ⟨s1, r1, hpc1, hreg1, hmem1, h112_1, hSJ1, hRAD1, hDM1_1, hlo1, hx1⟩ :=
    en_fresh_part2a ctx hj hpc hinv h112 hSJ hRAD hDM1 hsj_bnd hrad_nn hrad_ub hdm1_pos
  have hinv1 := enumInv_preserve hinv hreg1 (hmem1.mono fun _ h => enumSubMod_to_enumMod hj (enumSubModNoBest_to_enumSubMod h))
  obtain ⟨sf, r2, hpcf, hreg2, hmem2, h112_f, hlo2, hx2, hhi2⟩ :=
    en_fresh_part2b ctx hj hpc1 hinv1 h112_1 hSJ1 hRAD1 hDM1_1 hsj_bnd hrad_nn hrad_ub hdm1_pos
  exact ⟨sf, (r1.thenDo r2).mono (by unfold cEnFresh2 cEnFresh2a cEnFresh2b; omega) (by unfold cEnFresh2 cEnFresh2a cEnFresh2b; omega),
    hpcf, fun r hr h1 => (hreg2 r hr h1).trans (hreg1 r hr h1), hmem1.trans hmem2, h112_f,
    hlo2.trans hlo1, hx2.trans hx1, hhi2⟩

-- =====================================================================
-- 5. en_try_done (1546..1559 -> 1880), en_try_part1 (1546..1653 -> 1654),
--    en_try_part2 (1654..1736 -> 1534 | 1737 | 1270)
-- =====================================================================

/-- Exit branch of `en_try` (1546..1559 -> 1880) when `hi_b[j] < x[j]`. -/
theorem en_try_done {regions : MemoryRegions} {bBase mBase eBase k L sb tb j : Nat}
    {B : Fin k → Fin k → Int} (ctx : EnumCtx regions bBase mBase eBase k L sb tb B)
    (hj : j < k) {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1546))
    (hinv : EnumInv ctx s)
    (h112 : rdW s (sb + 112) = BitVec.ofNat 64 j)
    (hgt : readE s eBase k L 3 j < readE s eBase k L 0 j) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (24 + 14 + 10 * L) (24 + 14 + 10 * L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1880) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      sf.mem = s.mem := by
  have hL24 := ctx.hL24; have hk1 := ctx.hk1; have hk28 := ctx.hk28
  have he_tb := ctx.he_tb; have he_hdr := ctx.he_hdr; have hm_tb := ctx.hm_tb; have hm_hdr := ctx.hm_hdr; have htb_hdr := ctx.htb_hdr
  have hh_lt := ctx.hhdr.lt_pow64
  have h112r := ctx.hhdr.toRead.word (show 14 < 32 by decide)
  have hhe : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by
    have h := ctx.he.lt_pow64; rwa [show 8 * ((5 * k + 1) * L) = (5 * k + 1) * (8 * L) by ring] at h
  obtain ⟨a1, ra1, hpca1, hma1, hx5_a1, hra1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1546) (addr := sb + 112) (by omega) hpc dec_1546 (by rw [hinv.2.2.2.2.1, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx28_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 1547) (rd := .x28) (val := 0#64) (by omega) hpca1 dec_1547 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx28_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 1548) (rd := .x28) (val := BitVec.ofNat 64 0 * BitVec.ofNat 64 k) (by omega) hpca2 dec_1548 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a2, (hra2 .x8 (by decide)).trans ((hra1 .x8 (by decide)).trans hinv.1)]) (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx28_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 1549) (rd := .x28) (val := BitVec.ofNat 64 0 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) (by omega) hpca3 dec_1549 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a3, (hra3 .x5 (by decide)).trans ((hra2 .x5 (by decide)).trans (hx5_a1.trans h112))]) (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx28_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 1550) (rd := .x28) (val := (BitVec.ofNat 64 0 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) * BitVec.ofNat 64 (8 * L)) (by omega) hpca4 dec_1550 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a4, (hra4 .x18 (by decide)).trans ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans hinv.2.2.1)))]) (by decide)
  obtain ⟨a6, ra6, hpca6, hma6, hx10_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 1551) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 0 j)) (by omega) hpca5 dec_1551 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra5 .x23 (by decide)).trans ((hra4 .x23 (by decide)).trans ((hra3 .x23 (by decide)).trans ((hra2 .x23 (by decide)).trans ((hra1 .x23 (by decide)).trans hinv.2.2.2.2.2.2.1)))), hx28_a5, bv64_eAddr_eq]) (by decide)
  have hcs_a6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a6.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hra6 r hn.2.1).trans ((hra5 r hn.2.2).trans ((hra4 r hn.2.2).trans ((hra3 r hn.2.2).trans ((hra2 r hn.2.2).trans (hra1 r hn.1)))))
  have hx5_a6 : a6.getReg .x5 = BitVec.ofNat 64 j :=
    (hra6 .x5 (by decide)).trans ((hra5 .x5 (by decide)).trans ((hra4 .x5 (by decide)).trans ((hra3 .x5 (by decide)).trans ((hra2 .x5 (by decide)).trans (hx5_a1.trans h112)))))
  obtain ⟨a7, ra7, hpca7, hma7, hx29_a7, hra7⟩ := step_alu_ex (regions := regions) (s := a6) (idx := 1552) (rd := .x29) (val := 3#64) (by omega) hpca6 dec_1552 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨a8, ra8, hpca8, hma8, hx29_a8, hra8⟩ := step_alu_ex (regions := regions) (s := a7) (idx := 1553) (rd := .x29) (val := BitVec.ofNat 64 3 * BitVec.ofNat 64 k) (by omega) hpca7 dec_1553 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx29_a7, (hra7 .x8 (by decide)).trans ((hcs_a6 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1)]) (by decide)
  obtain ⟨a9, ra9, hpca9, hma9, hx29_a9, hra9⟩ := step_alu_ex (regions := regions) (s := a8) (idx := 1554) (rd := .x29) (val := BitVec.ofNat 64 3 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) (by omega) hpca8 dec_1554 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx29_a8, (hra8 .x5 (by decide)).trans ((hra7 .x5 (by decide)).trans hx5_a6)]) (by decide)
  obtain ⟨a10, ra10, hpca10, hma10, hx29_a10, hra10⟩ := step_alu_ex (regions := regions) (s := a9) (idx := 1555) (rd := .x29) (val := (BitVec.ofNat 64 3 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) * BitVec.ofNat 64 (8 * L)) (by omega) hpca9 dec_1555 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx29_a9, (hra9 .x18 (by decide)).trans ((hra8 .x18 (by decide)).trans ((hra7 .x18 (by decide)).trans ((hcs_a6 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)))]) (by decide)
  obtain ⟨a11, ra11, hpca11, hma11, hx11_a11, hra11⟩ := step_alu_ex (regions := regions) (s := a10) (idx := 1556) (rd := .x11) (val := BitVec.ofNat 64 (eAddr eBase k L 3 j)) (by omega) hpca10 dec_1556 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra10 .x23 (by decide)).trans ((hra9 .x23 (by decide)).trans ((hra8 .x23 (by decide)).trans ((hra7 .x23 (by decide)).trans ((hcs_a6 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1)))), hx29_a10, bv64_eAddr_eq]) (by decide)
  obtain ⟨a12, ra12, hpca12, hma12, hx12_a12, hra12⟩ := step_alu_ex (regions := regions) (s := a11) (idx := 1557) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpca11 dec_1557 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra11 .x9 (by decide)).trans ((hra10 .x9 (by decide)).trans ((hra9 .x9 (by decide)).trans ((hra8 .x9 (by decide)).trans ((hra7 .x9 (by decide)).trans ((hcs_a6 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨a13, ra13, hpca13, hma13, hx1_a13, hra13⟩ := step_jal_ex (regions := regions) (s := a12) (idx := 1558) (target := lbl_bi_cmp_s) (by omega) hpca12 dec_1558 (pc_jal_bwd (off := 2091644) (by decide) (by decide) (by omega) (by simp [lbl_bi_cmp_s])) (by decide)
  have hma13_s : a13.mem = s.mem := hma13.trans (hma12.trans (hma11.trans (hma10.trans (hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))))))))
  obtain ⟨cm, rcm, hpccm, hmcm, hregcm, hx10_cm⟩ :=
    run_bi_cmp_s (eAddr_buf ctx.he (show 0 * k + j < 5 * k + 1 by omega)).toRead
      (eAddr_buf ctx.he (show 3 * k + j < 5 * k + 1 by omega)).toRead (by omega) (by omega) (by omega) hpca13 hx1_a13
      ((hra13 .x10 (by decide)).trans ((hra12 .x10 (by decide)).trans ((hra11 .x10 (by decide)).trans ((hra10 .x10 (by decide)).trans ((hra9 .x10 (by decide)).trans ((hra8 .x10 (by decide)).trans ((hra7 .x10 (by decide)).trans hx10_a6)))))))
      ((hra13 .x11 (by decide)).trans ((hra12 .x11 (by decide)).trans hx11_a11))
      ((hra13 .x12 (by decide)).trans hx12_a12)
  have hx10_1 : cm.getReg .x10 = 1#64 := by
    rw [hx10_cm,
        show getS a13 (eAddr eBase k L 0 j) L = readE s eBase k L 0 j from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma13_s],
        show getS a13 (eAddr eBase k L 3 j) L = readE s eBase k L 3 j from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma13_s]]
    rw [ite_eq_right (by omega : ¬(readE s eBase k L 0 j < readE s eBase k L 3 j)), ite_eq_left hgt]
  obtain ⟨sf, rbr, hpcf, hmbr, hrbr⟩ := step_br_ex (regions := regions) (s := cm) (idx := 1559) (target := 1880) (by omega) hpccm dec_1559 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [getReg_x0, hx10_1]; simp only [show (0#64).slt 1#64 = true by decide, ite_true, hpccm]
        rw [show (1284 : BitVec 13) = BitVec.ofNat 13 1284 from rfl]
        exact congrArg cm.setPC (pc_branch_fwd (idx := 1559) (target := 1880) (off := 1284) (by decide) (by decide)))
  have r_all := ((GuardedRunsLe.of_exact ((((((((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11).thenDo ra12).thenDo ra13)).thenDo rcm).thenDo (GuardedRunsLe.of_exact rbr)
  refine ⟨sf, r_all.mono (by omega) (by simp only [instructionCycles]; omega), hpcf,
    fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrbr r).trans ((hregcm r hn.1 (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans ((hra13 r h1).trans ((hra12 r hn.2.2.1).trans ((hra11 r hn.2.1).trans ((hra10 r hn.2.2.2).trans ((hra9 r hn.2.2.2).trans ((hra8 r hn.2.2.2).trans ((hra7 r hn.2.2.2).trans (hcs_a6 r hr h1))))))))),
    hmbr.trans (hmcm.trans hma13_s)⟩

/-- First half of `en_try` (1546..1653 -> 1654) when `x[j] ≤ hi_b[j]`: computes `T_DM = d_j`, `T_DM1 = d_{j+1}`, `T_NUM = x[j] * d_{j+1} + sj`. -/
theorem en_try_part1 {regions : MemoryRegions} {bBase mBase eBase k L sb tb j : Nat}
    {B : Fin k → Fin k → Int} (ctx : EnumCtx regions bBase mBase eBase k L sb tb B)
    (hj : j < k) (hj16 : j < 16) {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1546))
    (hinv : EnumInv ctx s)
    (h112 : rdW s (sb + 112) = BitVec.ofNat 64 j)
    (hle : readE s eBase k L 0 j ≤ readE s eBase k L 3 j)
    (hxj_bnd : |readE s eBase k L 0 j| ≤ 2 ^ 57)
    (htail : ∀ t : Fin k, j < t.val → |readXVec s eBase k L t| ≤ 2 ^ (29 + (k - t.val))) :
    let G := gramMat B
    let num := readE s eBase k L 0 j * bD G (j + 1) + enumSj G (readXVec s eBase k L) j hj
    ∃ sf : State,
      GuardedRunsLe regions s sf (cEnTry1 k L) (cEnTry1 k L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1654) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (fun a => EnumTmpNoBest L tb a ∨ EnumHdr sb a) ∧
      rdW sf (sb + 112) = BitVec.ofNat 64 j ∧
      getS sf (tb + 31 * (8 * L)) L = bD G j ∧
      getS sf (tb + 32 * (8 * L)) L = bD G (j + 1) ∧
      getS sf (tb + 17 * (8 * L)) L = num ∧
      |num| < 2 ^ 878 := by
  let G := gramMat B
  let sj := enumSj G (readXVec s eBase k L) j hj
  let num := readE s eBase k L 0 j * bD G (j + 1) + sj
  have hL24 := ctx.hL24; have hk1 := ctx.hk1; have hk28 := ctx.hk28; have hLpos : 0 < L := by omega
  have he_tb := ctx.he_tb; have he_hdr := ctx.he_hdr; have hm_tb := ctx.hm_tb; have hm_hdr := ctx.hm_hdr; have htb_hdr := ctx.htb_hdr
  have hh_lt := ctx.hhdr.lt_pow64
  have h112r := ctx.hhdr.toRead.word (show 14 < 32 by decide)
  have h120w := ctx.hhdr.word (show 15 < 32 by decide)
  have hhe : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by
    have h := ctx.he.lt_pow64; rwa [show 8 * ((5 * k + 1) * L) = (5 * k + 1) * (8 * L) by ring] at h
  have hhm : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
    have h := ctx.hm.lt_pow64; rwa [show 8 * (k * (k + 1) / 2 * L) = k * (k + 1) / 2 * (8 * L) by ring] at h
  have hta_lt := ctx.h_ta.lt_pow64; have hnum_lt := ctx.h_num.lt_pow64
  have hsj_lt := ctx.h_sj.lt_pow64; have htdm_lt := ctx.h_tdm.lt_pow64
  have hdm1_lt := ctx.h_dm1.lt_pow64
  have h_ta_L : BufOk regions tb L true := by simpa using ctx.h_ta.sub (off := 0) (n := L) (by omega)
  have hd_jp1_pos : 0 < bD G (j + 1) := bD_gram_pos B ctx.hdet (by omega)
  have hd_jp1_le : bD G (j + 1) ≤ 2 ^ 816 := (enum_bD_le B ctx.hdet ctx.hgs (by omega)).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  have hprod_bnd : |readE s eBase k L 0 j * bD G (j + 1)| ≤ 2 ^ 877 := by
    rw [abs_mul, abs_of_pos hd_jp1_pos]
    exact (mul_le_mul hxj_bnd hd_jp1_le hd_jp1_pos.le (by positivity)).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega))
  have hsj_bnd : |sj| < 2 ^ 877 := enum_sj_bound B ctx.hdet hk28 hj hj16 ctx.hgs ctx.hred (readXVec s eBase k L) htail
  have hnum_bnd : |num| < 2 ^ 878 := by
    have htri : |num| ≤ |readE s eBase k L 0 j * bD G (j + 1)| + |sj| := abs_add_le _ _
    have h2 : (2 : Int) ^ 878 = 2 ^ 877 + 2 ^ 877 := by rw [show (878 : Nat) = 877 + 1 by decide, pow_succ]; ring
    rw [h2]
    exact lt_of_le_of_lt htri (add_lt_add_of_le_of_lt hprod_bnd hsj_bnd)
  have h343_lt : (2 : Int) ^ 878 < 2 ^ (64 * L - 1) := by rw [hL24]; exact pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
  -- 1546..1559: bi_cmp_s(&x[j], &hi_b[j], L) -> ≤ 0, so BLT 1559 NOT taken
  obtain ⟨a1, ra1, hpca1, hma1, hx5_a1, hra1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1546) (addr := sb + 112) (by omega) hpc dec_1546 (by rw [hinv.2.2.2.2.1, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx28_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 1547) (rd := .x28) (val := 0#64) (by omega) hpca1 dec_1547 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx28_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 1548) (rd := .x28) (val := BitVec.ofNat 64 0 * BitVec.ofNat 64 k) (by omega) hpca2 dec_1548 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a2, (hra2 .x8 (by decide)).trans ((hra1 .x8 (by decide)).trans hinv.1)]) (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx28_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 1549) (rd := .x28) (val := BitVec.ofNat 64 0 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) (by omega) hpca3 dec_1549 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a3, (hra3 .x5 (by decide)).trans ((hra2 .x5 (by decide)).trans (hx5_a1.trans h112))]) (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx28_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 1550) (rd := .x28) (val := (BitVec.ofNat 64 0 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) * BitVec.ofNat 64 (8 * L)) (by omega) hpca4 dec_1550 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a4, (hra4 .x18 (by decide)).trans ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans hinv.2.2.1)))]) (by decide)
  obtain ⟨a6, ra6, hpca6, hma6, hx10_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 1551) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 0 j)) (by omega) hpca5 dec_1551 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra5 .x23 (by decide)).trans ((hra4 .x23 (by decide)).trans ((hra3 .x23 (by decide)).trans ((hra2 .x23 (by decide)).trans ((hra1 .x23 (by decide)).trans hinv.2.2.2.2.2.2.1)))), hx28_a5, bv64_eAddr_eq]) (by decide)
  have hcs_a6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a6.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hra6 r hn.2.1).trans ((hra5 r hn.2.2).trans ((hra4 r hn.2.2).trans ((hra3 r hn.2.2).trans ((hra2 r hn.2.2).trans (hra1 r hn.1)))))
  have hx5_a6 : a6.getReg .x5 = BitVec.ofNat 64 j :=
    (hra6 .x5 (by decide)).trans ((hra5 .x5 (by decide)).trans ((hra4 .x5 (by decide)).trans ((hra3 .x5 (by decide)).trans ((hra2 .x5 (by decide)).trans (hx5_a1.trans h112)))))
  obtain ⟨a7, ra7, hpca7, hma7, hx29_a7, hra7⟩ := step_alu_ex (regions := regions) (s := a6) (idx := 1552) (rd := .x29) (val := 3#64) (by omega) hpca6 dec_1552 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨a8, ra8, hpca8, hma8, hx29_a8, hra8⟩ := step_alu_ex (regions := regions) (s := a7) (idx := 1553) (rd := .x29) (val := BitVec.ofNat 64 3 * BitVec.ofNat 64 k) (by omega) hpca7 dec_1553 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx29_a7, (hra7 .x8 (by decide)).trans ((hcs_a6 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1)]) (by decide)
  obtain ⟨a9, ra9, hpca9, hma9, hx29_a9, hra9⟩ := step_alu_ex (regions := regions) (s := a8) (idx := 1554) (rd := .x29) (val := BitVec.ofNat 64 3 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) (by omega) hpca8 dec_1554 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx29_a8, (hra8 .x5 (by decide)).trans ((hra7 .x5 (by decide)).trans hx5_a6)]) (by decide)
  obtain ⟨a10, ra10, hpca10, hma10, hx29_a10, hra10⟩ := step_alu_ex (regions := regions) (s := a9) (idx := 1555) (rd := .x29) (val := (BitVec.ofNat 64 3 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) * BitVec.ofNat 64 (8 * L)) (by omega) hpca9 dec_1555 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx29_a9, (hra9 .x18 (by decide)).trans ((hra8 .x18 (by decide)).trans ((hra7 .x18 (by decide)).trans ((hcs_a6 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)))]) (by decide)
  obtain ⟨a11, ra11, hpca11, hma11, hx11_a11, hra11⟩ := step_alu_ex (regions := regions) (s := a10) (idx := 1556) (rd := .x11) (val := BitVec.ofNat 64 (eAddr eBase k L 3 j)) (by omega) hpca10 dec_1556 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra10 .x23 (by decide)).trans ((hra9 .x23 (by decide)).trans ((hra8 .x23 (by decide)).trans ((hra7 .x23 (by decide)).trans ((hcs_a6 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1)))), hx29_a10, bv64_eAddr_eq]) (by decide)
  obtain ⟨a12, ra12, hpca12, hma12, hx12_a12, hra12⟩ := step_alu_ex (regions := regions) (s := a11) (idx := 1557) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpca11 dec_1557 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra11 .x9 (by decide)).trans ((hra10 .x9 (by decide)).trans ((hra9 .x9 (by decide)).trans ((hra8 .x9 (by decide)).trans ((hra7 .x9 (by decide)).trans ((hcs_a6 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨a13, ra13, hpca13, hma13, hx1_a13, hra13⟩ := step_jal_ex (regions := regions) (s := a12) (idx := 1558) (target := lbl_bi_cmp_s) (by omega) hpca12 dec_1558 (pc_jal_bwd (off := 2091644) (by decide) (by decide) (by omega) (by simp [lbl_bi_cmp_s])) (by decide)
  have hma13_s : a13.mem = s.mem := hma13.trans (hma12.trans (hma11.trans (hma10.trans (hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))))))))
  obtain ⟨cm, rcm, hpccm, hmcm, hregcm, hx10_cm⟩ :=
    run_bi_cmp_s (eAddr_buf ctx.he (show 0 * k + j < 5 * k + 1 by omega)).toRead
      (eAddr_buf ctx.he (show 3 * k + j < 5 * k + 1 by omega)).toRead (by omega) (by omega) (by omega) hpca13 hx1_a13
      ((hra13 .x10 (by decide)).trans ((hra12 .x10 (by decide)).trans ((hra11 .x10 (by decide)).trans ((hra10 .x10 (by decide)).trans ((hra9 .x10 (by decide)).trans ((hra8 .x10 (by decide)).trans ((hra7 .x10 (by decide)).trans hx10_a6)))))))
      ((hra13 .x11 (by decide)).trans ((hra12 .x11 (by decide)).trans hx11_a11))
      ((hra13 .x12 (by decide)).trans hx12_a12)
  have hslt_f : (0#64).slt (cm.getReg .x10) = false := by
    rw [hx10_cm,
        show getS a13 (eAddr eBase k L 0 j) L = readE s eBase k L 0 j from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma13_s],
        show getS a13 (eAddr eBase k L 3 j) L = readE s eBase k L 3 j from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma13_s]]
    split_ifs with h1 h2
    · decide
    · omega
    · decide
  obtain ⟨a14, ra14, hpca14, hma14, hra14⟩ := step_br_ex (regions := regions) (s := cm) (idx := 1559) (target := 1560) (by omega) hpccm dec_1559 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [getReg_x0, hslt_f]; simp only [Bool.false_eq_true, ite_false, hpccm]; exact congrArg cm.setPC (pc_add4 1559))
  have hma14_s : a14.mem = s.mem := hma14.trans (hmcm.trans hma13_s)
  have hcs_a14 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a14.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hra14 r).trans ((hregcm r hn.1 (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans ((hra13 r h1).trans ((hra12 r hn.2.2.1).trans ((hra11 r hn.2.1).trans ((hra10 r hn.2.2.2).trans ((hra9 r hn.2.2.2).trans ((hra8 r hn.2.2.2).trans ((hra7 r hn.2.2.2).trans (hcs_a6 r hr h1)))))))))
  -- 1560..1567: bi_zero(T_SJ, L); sb+120 := j+1
  obtain ⟨z1, rz1, hpcz1, hmz1, hx10_z1, hrz1⟩ := step_alu_ex (regions := regions) (s := a14) (idx := 1560) (rd := .x10) (val := 19#64) (by omega) hpca14 dec_1560 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨z2, rz2, hpcz2, hmz2, hx10_z2, hrz2⟩ := step_alu_ex (regions := regions) (s := z1) (idx := 1561) (rd := .x10) (val := BitVec.ofNat 64 (19 * (8 * L))) (by omega) hpcz1 dec_1561 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_z1, (hrz1 .x18 (by decide)).trans ((hcs_a14 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1), show (19#64 : BitVec 64) = BitVec.ofNat 64 19 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨z3, rz3, hpcz3, hmz3, hx10_z3, hrz3⟩ := step_alu_ex (regions := regions) (s := z2) (idx := 1562) (rd := .x10) (val := BitVec.ofNat 64 (tb + 19 * (8 * L))) (by omega) hpcz2 dec_1562 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrz2 .x22 (by decide)).trans ((hrz1 .x22 (by decide)).trans ((hcs_a14 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)), hx10_z2, bv64_add]) (by decide)
  obtain ⟨z4, rz4, hpcz4, hmz4, hx11_z4, hrz4⟩ := step_alu_ex (regions := regions) (s := z3) (idx := 1563) (rd := .x11) (val := BitVec.ofNat 64 L) (by omega) hpcz3 dec_1563 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrz3 .x9 (by decide)).trans ((hrz2 .x9 (by decide)).trans ((hrz1 .x9 (by decide)).trans ((hcs_a14 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨z5, rz5, hpcz5, hmz5, hx1_z5, hrz5⟩ := step_jal_ex (regions := regions) (s := z4) (idx := 1564) (target := lbl_bi_zero) (by omega) hpcz4 dec_1564 (pc_jal_bwd (off := 2091260) (by decide) (by decide) (by omega) (by simp [lbl_bi_zero])) (by decide)
  have hmz5_s : z5.mem = s.mem := (hmz5.trans (hmz4.trans (hmz3.trans (hmz2.trans hmz1)))).trans hma14_s
  obtain ⟨sz, rsz, hpcsz, hregsz, hmemsz, hUsz⟩ :=
    run_bi_zero ctx.h_sj (by omega) (by omega) hpcz5 hx1_z5
      ((hrz5 .x10 (by decide)).trans ((hrz4 .x10 (by decide)).trans hx10_z3))
      ((hrz5 .x11 (by decide)).trans hx11_z4)
  have hcs_sz : ∀ r, IsCalleeSaved r → r ≠ .x1 → sz.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregsz r hn.1).trans ((hrz5 r h1).trans ((hrz4 r hn.2.2).trans ((hrz3 r hn.2.1).trans ((hrz2 r hn.2.1).trans ((hrz1 r hn.2.1).trans (hcs_a14 r hr h1))))))
  have h112_sz : rdW sz (sb + 112) = BitVec.ofNat 64 j := by
    rw [hmemsz.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inl (by omega)))]
    simpa [rdW, MachineState.getMem, hmz5_s] using h112
  obtain ⟨i1, ri1, hpci1, hmi1, hx5_i1, hri1⟩ := step_ld_ex (regions := regions) (s := sz) (idx := 1565) (addr := sb + 112) (by omega) hpcsz dec_1565 (by rw [(hcs_sz .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
  obtain ⟨i2, ri2, hpci2, hmi2, hx5_i2, hri2⟩ := step_alu_ex (regions := regions) (s := i1) (idx := 1566) (rd := .x5) (val := BitVec.ofNat 64 (j + 1)) (by omega) hpci1 dec_1566 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_i1, h112_sz, bv64_add_one (by omega)]) (by decide)
  obtain ⟨i3, ri3, hpci3, hwri3, hfri3, hri3⟩ := step_sd_ex (regions := regions) (s := i2) (idx := 1567) (addr := sb + 120) (by omega) hpci2 dec_1567 (by rw [(hri2 .x21 (by decide)).trans ((hri1 .x21 (by decide)).trans ((hcs_sz .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1)), show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (off := 120) (by decide)]) h120w.1 h120w.2.1 h120w.2.2
  have hcs_i3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → i3.getReg r = s.getReg r := fun r hr h1 => by
    have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hri3 r).trans ((hri2 r h5).trans ((hri1 r h5).trans (hcs_sz r hr h1)))
  have hmem_i3_s : MemExcept s i3 (fun a => InRange a (tb + 19 * (8 * L)) (tb + 20 * (8 * L)) ∨ a = sb + 120) :=
    ((MemExcept.of_mem_eq hmz5_s _).trans (MemExcept.of_memOnlyIn hmemsz fun a h1 h2 => Or.inl ⟨h1, by omega⟩)).trans
      (fun a ha hn => by rw [hfri3 a ha (fun heq => hn (Or.inr heq))]; simp [rdW, MachineState.getMem, hmi2, hmi1])
  have hSJ_i3 : getS i3 (tb + 19 * (8 * L)) L = 0 := by
    have hu : getU i3 (tb + 19 * (8 * L)) L = 0 := by
      rw [show getU i3 (tb + 19 * (8 * L)) L = getU sz (tb + 19 * (8 * L)) L from getU_congr fun l hl => by
        let a := tb + 19 * (8 * L) + 8 * l
        change rdW i3 a = rdW sz a
        rw [hfri3 a (by omega) (by dsimp only [a]; rcases htb_hdr with h|h <;> simp only [hL24] at h ⊢ <;> omega)]
        simp [rdW, MachineState.getMem, hmi2, hmi1], hUsz]
    unfold getS; dsimp only; rw [hu]; simp
  -- 1568..1596: en_sj_loop -> T_SJ = sj
  obtain ⟨sjSt, rsj, hpcsj, hregsj, hmemsj, hSJ_val⟩ :=
    en_sj_loop (B := B) (lp := 1568) (offMul := 2091888) (offAdd := 2091316)
      ctx.he ctx.hm ctx.h_ta ctx.h_sa ctx.h_sb ctx.h_sj ctx.hhdr hL24 hj hj16 hk28
      ctx.he_tb ctx.he_hdr ctx.hm_tb ctx.hm_hdr ctx.htb_hdr ctx.hdet ctx.hgs ctx.hred (by decide)
      ⟨by decide, by decide, by simp [lbl_bi_mul_s]⟩ ⟨by decide, by decide, by simp [lbl_bi_add]⟩
      dec_1568 dec_1569 dec_1570 dec_1571 dec_1572 dec_1573 dec_1574 dec_1575 dec_1576
      dec_1577 dec_1578 dec_1579 dec_1580 dec_1581 dec_1582 dec_1583 dec_1584 dec_1585
      dec_1586 dec_1587 dec_1588 dec_1589 dec_1590 dec_1591 dec_1592 dec_1593 dec_1594 dec_1595 dec_1596
      (k - (j + 1)) (j + 1) s i3 (by omega) (by omega) hpci3
      ((hcs_i3 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1)
      ((hcs_i3 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1)
      ((hcs_i3 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)
      ((hcs_i3 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1)
      ((hcs_i3 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)
      ((hcs_i3 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1)
      ((hcs_i3 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.1)
      (by rw [hmem_i3_s (sb + 112) (by omega) (by simp only [InRange, hL24] at htb_hdr ⊢; rintro (h|h) <;> [rcases htb_hdr with h1|h1 <;> omega; omega])]; exact h112)
      (by rw [hwri3, hx5_i2])
      (fun u hu1 hu2 => ⟨by
        have hle := eAddr_le_end (eBase := eBase) (L := L) (show 0 * k + u < 5 * k + 1 by omega)
        have hge := eAddr_ge eBase k L 0 u
        exact getS_congr fun l hl => hmem_i3_s _ (by omega) (by simp only [InRange, hL24] at he_tb he_hdr hle hge ⊢; rintro (h|h) <;> [rcases he_tb with h1|h1 <;> omega; rcases he_hdr with h1|h1 <;> omega]),
        (htail ⟨u, hu2⟩ (by dsimp; omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩)
      (fun u hu1 hu2 => by
        have hle := triAddr_le_end (mBase := mBase) (L := L) hu2 (by omega : j ≤ u)
        have hge := triAddr_ge mBase L u j
        rw [show getS i3 (triAddr mBase L u j) L = getS s (triAddr mBase L u j) L from
              getS_congr fun l hl => hmem_i3_s _ (by omega) (by simp only [InRange, hL24] at hm_tb hm_hdr hle hge ⊢; rintro (h|h) <;> [rcases hm_tb with h1|h1 <;> omega; rcases hm_hdr with h1|h1 <;> omega])]
        exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2 u j hu2 (by omega))
      (by rw [hSJ_i3]; symm; exact Finset.sum_eq_zero fun u _ => by simp [show ¬(j < u.val ∧ u.val < j + 1) by omega])
      (by rw [hSJ_i3]; simp)
  have hcs_sj : ∀ r, IsCalleeSaved r → r ≠ .x1 → sjSt.getReg r = s.getReg r := fun r hr h1 =>
    (hregsj r hr h1).trans (hcs_i3 r hr h1)
  have hmem_sj_s : MemExcept s sjSt (fun a => EnumTmpNoBest L tb a ∨ EnumHdr sb a) := by
    let P : Nat → Prop := fun a => EnumTmpNoBest L tb a ∨ EnumHdr sb a
    have h1 : MemExcept s i3 P :=
      hmem_i3_s.mono fun a ha => by
        rcases ha with h|h
        · simp only [InRange] at h; exact Or.inl (Or.inr (Or.inl ⟨by omega, by omega⟩))
        · exact Or.inr (by simp [EnumHdr, h])
    have h2 : MemExcept i3 sjSt P :=
      hmemsj.mono fun a ha => by
        rcases ha with h|h|h|h|h
        · simp only [InRange] at h; exact Or.inl (Or.inl ⟨h.1, by omega⟩)
        · simp only [InRange] at h; exact Or.inl (Or.inl ⟨by omega, by omega⟩)
        · simp only [InRange] at h; exact Or.inl (Or.inr (Or.inl ⟨by omega, by omega⟩))
        · exact Or.inr (mulsHdr_to_enumHdr h)
        · exact Or.inr (by simp [EnumHdr, h])
    exact h1.trans h2
  have h112_sj : rdW sjSt (sb + 112) = BitVec.ofNat 64 j := by
    rw [hmemsj (sb + 112) (by omega) (by simp only [InRange, MulsHdr, hL24] at htb_hdr ⊢; rintro (h|h|h|h|h) <;> first | (rcases htb_hdr with h1|h1 <;> omega) | omega),
        hmem_i3_s (sb + 112) (by omega) (by simp only [InRange, hL24] at htb_hdr ⊢; rintro (h|h) <;> [rcases htb_hdr with h1|h1 <;> omega; omega]), h112]
  -- 1597..1620: en_dj_block -> T_DM = bD G j
  obtain ⟨dj, rdj, hpcdj, hregdj, hmemdj, hDM_val⟩ :=
    en_dj_block (G := gramMat B) (lp := 1597) (offCp0 := 2091124) (offCp1 := 2091068)
      ctx.hm ctx.h_tone ctx.h_tdm ctx.hhdr hL24 hj hj16 hk28 ctx.hm_tb (by decide)
      ⟨by decide, by decide, by simp [lbl_bi_copy]⟩ ⟨by decide, by decide, by simp [lbl_bi_copy]⟩
      dec_1597 dec_1598 dec_1599 dec_1600 dec_1601 dec_1602 dec_1603 dec_1604 dec_1605 dec_1606 dec_1607
      dec_1608 dec_1609 dec_1610 dec_1611 dec_1612 dec_1613 dec_1614 dec_1615 dec_1616 dec_1617 dec_1618 dec_1619 dec_1620
      hpcsj
      ((hcs_sj .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1)
      ((hcs_sj .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)
      ((hcs_sj .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1)
      ((hcs_sj .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)
      ((hcs_sj .x24 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.1)
      h112_sj
      (by have hto_lt := ctx.h_tone.lt_pow64
          rw [show getS sjSt (tb + 30 * (8 * L)) L = getS s (tb + 30 * (8 * L)) L from
                getS_congr fun l hl => hmem_sj_s _ (by omega) (by simp only [EnumTmpNoBest, EnumHdr, InRange, hL24] at htb_hdr ⊢; rintro (h|h) <;> [omega; rcases htb_hdr with h1|h1 <;> omega]), hinv.2.2.2.2.2.2.2.2.2.2.2.1])
      (fun u hu => by
        have hle := triAddr_le_end (mBase := mBase) (L := L) hu le_rfl
        have hge := triAddr_ge mBase L u u
        rw [show getS sjSt (triAddr mBase L u u) L = getS s (triAddr mBase L u u) L from
              getS_congr fun l hl => hmem_sj_s _ (by omega) (by simp only [EnumTmpNoBest, EnumHdr, InRange, hL24] at hm_tb hm_hdr hle hge ⊢; rintro (h|h) <;> [rcases hm_tb with h1|h1 <;> omega; rcases hm_hdr with h1|h1 <;> omega])]
        exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2 u u hu le_rfl)
  have hcs_dj : ∀ r, IsCalleeSaved r → r ≠ .x1 → dj.getReg r = s.getReg r := fun r hr h1 =>
    (hregdj r hr h1).trans (hcs_sj r hr h1)
  have h112_dj : rdW dj (sb + 112) = BitVec.ofNat 64 j := by
    rw [hmemdj.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inl (by omega))), h112_sj]
  have hmem_dj_s : MemExcept s dj (fun a => EnumTmpNoBest L tb a ∨ EnumHdr sb a) :=
    hmem_sj_s.trans (MemExcept.of_memOnlyIn hmemdj fun a h1 h2 => Or.inl (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩))))
  -- 1621..1632: bi_copy(T_DM1=32, M[j][j], L) -> T_DM1 = bD G (j + 1)
  obtain ⟨d1, rd1, hpcd1, hmd1, hx5_d1, hrd1⟩ := step_ld_ex (regions := regions) (s := dj) (idx := 1621) (addr := sb + 112) (by omega) hpcdj dec_1621 (by rw [(hcs_dj .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
  obtain ⟨d2, rd2, hpcd2, hmd2, hx28_d2, hrd2⟩ := step_alu_ex (regions := regions) (s := d1) (idx := 1622) (rd := .x28) (val := BitVec.ofNat 64 j + 1#64) (by omega) hpcd1 dec_1622 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_d1, h112_dj, sext12_one]) (by decide)
  obtain ⟨d3, rd3, hpcd3, hmd3, hx28_d3, hrd3⟩ := step_alu_ex (regions := regions) (s := d2) (idx := 1623) (rd := .x28) (val := BitVec.ofNat 64 j * (BitVec.ofNat 64 j + 1#64)) (by omega) hpcd2 dec_1623 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd2 .x5 (by decide)).trans (hx5_d1.trans h112_dj), hx28_d2]) (by decide)
  obtain ⟨d4, rd4, hpcd4, hmd4, hx28_d4, hrd4⟩ := step_alu_ex (regions := regions) (s := d3) (idx := 1624) (rd := .x28) (val := (BitVec.ofNat 64 j * (BitVec.ofNat 64 j + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpcd3 dec_1624 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_d3]) (by decide)
  obtain ⟨d5, rd5, hpcd5, hmd5, hx28_d5, hrd5⟩ := step_alu_ex (regions := regions) (s := d4) (idx := 1625) (rd := .x28) (val := (BitVec.ofNat 64 j * (BitVec.ofNat 64 j + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 j) (by omega) hpcd4 dec_1625 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_d4, (hrd4 .x5 (by decide)).trans ((hrd3 .x5 (by decide)).trans ((hrd2 .x5 (by decide)).trans (hx5_d1.trans h112_dj)))]) (by decide)
  obtain ⟨d6, rd6, hpcd6, hmd6, hx28_d6, hrd6⟩ := step_alu_ex (regions := regions) (s := d5) (idx := 1626) (rd := .x28) (val := BitVec.ofNat 64 (triIdx j j * (8 * L))) (by omega) hpcd5 dec_1626 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_d5, (hrd5 .x18 (by decide)).trans ((hrd4 .x18 (by decide)).trans ((hrd3 .x18 (by decide)).trans ((hrd2 .x18 (by decide)).trans ((hrd1 .x18 (by decide)).trans ((hcs_dj .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1))))), bv64_triIdx_mul8L (by omega) le_rfl (by omega)]) (by decide)
  obtain ⟨d7, rd7, hpcd7, hmd7, hx11_d7, hrd7⟩ := step_alu_ex (regions := regions) (s := d6) (idx := 1627) (rd := .x11) (val := BitVec.ofNat 64 (triAddr mBase L j j)) (by omega) hpcd6 dec_1627 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd6 .x24 (by decide)).trans ((hrd5 .x24 (by decide)).trans ((hrd4 .x24 (by decide)).trans ((hrd3 .x24 (by decide)).trans ((hrd2 .x24 (by decide)).trans ((hrd1 .x24 (by decide)).trans ((hcs_dj .x24 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.1)))))), hx28_d6, bv64_add]; rfl) (by decide)
  have hcs_d7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → d7.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrd7 r hn.2.1).trans ((hrd6 r hn.2.2).trans ((hrd5 r hn.2.2).trans ((hrd4 r hn.2.2).trans ((hrd3 r hn.2.2).trans ((hrd2 r hn.2.2).trans ((hrd1 r hn.1).trans (hcs_dj r hr h1)))))))
  obtain ⟨d8, rd8, hpcd8, hmd8, hx10_d8, hrd8⟩ := step_alu_ex (regions := regions) (s := d7) (idx := 1628) (rd := .x10) (val := 32#64) (by omega) hpcd7 dec_1628 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨d9, rd9, hpcd9, hmd9, hx10_d9, hrd9⟩ := step_alu_ex (regions := regions) (s := d8) (idx := 1629) (rd := .x10) (val := BitVec.ofNat 64 (32 * (8 * L))) (by omega) hpcd8 dec_1629 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_d8, (hrd8 .x18 (by decide)).trans ((hcs_d7 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1), show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨d10, rd10, hpcd10, hmd10, hx10_d10, hrd10⟩ := step_alu_ex (regions := regions) (s := d9) (idx := 1630) (rd := .x10) (val := BitVec.ofNat 64 (tb + 32 * (8 * L))) (by omega) hpcd9 dec_1630 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd9 .x22 (by decide)).trans ((hrd8 .x22 (by decide)).trans ((hcs_d7 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)), hx10_d9, bv64_add]) (by decide)
  obtain ⟨d11, rd11, hpcd11, hmd11, hx12_d11, hrd11⟩ := step_alu_ex (regions := regions) (s := d10) (idx := 1631) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcd10 dec_1631 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd10 .x9 (by decide)).trans ((hrd9 .x9 (by decide)).trans ((hrd8 .x9 (by decide)).trans ((hcs_d7 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨d12, rd12, hpcd12, hmd12, hx1_d12, hrd12⟩ := step_jal_ex (regions := regions) (s := d11) (idx := 1632) (target := lbl_bi_copy) (by omega) hpcd11 dec_1632 (pc_jal_bwd (off := 2091020) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hmd12_dj : d12.mem = dj.mem := hmd12.trans (hmd11.trans (hmd10.trans (hmd9.trans (hmd8.trans (hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1))))))))))
  have hdisj_dm1 : tb + 32 * (8 * L) + 8 * L ≤ triAddr mBase L j j ∨ triAddr mBase L j j + 8 * L ≤ tb + 32 * (8 * L) := by
    have hle := triAddr_le_end (mBase := mBase) (L := L) hj le_rfl; have hge := triAddr_ge mBase L j j
    rcases hm_tb with h|h <;> simp only [hL24] at h hle hge ⊢ <;> [right; left] <;> omega
  obtain ⟨dm1St, rdm1, hpcdm1, hregdm1, hmemdm1, _, hSdm1⟩ :=
    run_bi_copy ctx.h_dm1 (triAddr_buf ctx.hm hj le_rfl) (Or.inr hdisj_dm1) (by omega) (by omega) hpcd12 hx1_d12
      ((hrd12 .x10 (by decide)).trans ((hrd11 .x10 (by decide)).trans hx10_d10))
      ((hrd12 .x11 (by decide)).trans ((hrd11 .x11 (by decide)).trans ((hrd10 .x11 (by decide)).trans ((hrd9 .x11 (by decide)).trans ((hrd8 .x11 (by decide)).trans hx11_d7)))))
      ((hrd12 .x12 (by decide)).trans hx12_d11)
  have hcs_dm1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → dm1St.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregdm1 r hn.1).trans ((hrd12 r h1).trans ((hrd11 r hn.2.2).trans ((hrd10 r hn.2.1).trans ((hrd9 r hn.2.1).trans ((hrd8 r hn.2.1).trans (hcs_d7 r hr h1))))))
  have hmem_dm1_s : MemExcept s dm1St (fun a => EnumTmpNoBest L tb a ∨ EnumHdr sb a) :=
    hmem_dj_s.trans ((MemExcept.of_mem_eq hmd12_dj _).trans (MemExcept.of_memOnlyIn hmemdm1 fun a h1 h2 => Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
  have hDM1_val : getS dm1St (tb + 32 * (8 * L)) L = bD G (j + 1) := by
    have hle := triAddr_le_end (mBase := mBase) (L := L) hj le_rfl; have hge := triAddr_ge mBase L j j
    rw [hSdm1, show getS d12 (triAddr mBase L j j) L = getS s (triAddr mBase L j j) L from getS_congr fun l hl => by
      let a := triAddr mBase L j j + 8 * l
      change rdW d12 a = rdW s a
      rw [show rdW d12 a = rdW dj a by simp [rdW, MachineState.getMem, hmd12_dj]]
      exact hmem_dj_s a (by omega) (by dsimp only [a]; simp only [EnumTmpNoBest, EnumHdr, InRange, hL24] at hm_tb hm_hdr hle hge ⊢; rintro (h|h) <;> [rcases hm_tb with h1|h1 <;> omega; rcases hm_hdr with h1|h1 <;> omega]),
      hinv.2.2.2.2.2.2.2.2.2.2.2.2.2 j j hj le_rfl, minorB_diag G hj]
  have h112_dm1 : rdW dm1St (sb + 112) = BitVec.ofNat 64 j := by
    rw [hmemdm1.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inl (by omega))),
        show rdW d12 (sb + 112) = rdW dj (sb + 112) by simp [rdW, MachineState.getMem, hmd12_dj], h112_dj]
  -- 1633..1644: bi_mul_s(T_A, &x[j], T_DM1, L) -> T_A = x[j] * d_{j+1}
  obtain ⟨m1, rm1, hpcm1, hmm1, hx5_m1, hrm1⟩ := step_ld_ex (regions := regions) (s := dm1St) (idx := 1633) (addr := sb + 112) (by omega) hpcdm1 dec_1633 (by rw [(hcs_dm1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
  obtain ⟨m2, rm2, hpcm2, hmm2, hx28_m2, hrm2⟩ := step_alu_ex (regions := regions) (s := m1) (idx := 1634) (rd := .x28) (val := 0#64) (by omega) hpcm1 dec_1634 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨m3, rm3, hpcm3, hmm3, hx28_m3, hrm3⟩ := step_alu_ex (regions := regions) (s := m2) (idx := 1635) (rd := .x28) (val := BitVec.ofNat 64 0 * BitVec.ofNat 64 k) (by omega) hpcm2 dec_1635 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m2, (hrm2 .x8 (by decide)).trans ((hrm1 .x8 (by decide)).trans ((hcs_dm1 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1))]) (by decide)
  obtain ⟨m4, rm4, hpcm4, hmm4, hx28_m4, hrm4⟩ := step_alu_ex (regions := regions) (s := m3) (idx := 1636) (rd := .x28) (val := BitVec.ofNat 64 0 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) (by omega) hpcm3 dec_1636 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m3, (hrm3 .x5 (by decide)).trans ((hrm2 .x5 (by decide)).trans (hx5_m1.trans h112_dm1))]) (by decide)
  obtain ⟨m5, rm5, hpcm5, hmm5, hx28_m5, hrm5⟩ := step_alu_ex (regions := regions) (s := m4) (idx := 1637) (rd := .x28) (val := (BitVec.ofNat 64 0 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) * BitVec.ofNat 64 (8 * L)) (by omega) hpcm4 dec_1637 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m4, (hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans ((hcs_dm1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1))))]) (by decide)
  obtain ⟨m6, rm6, hpcm6, hmm6, hx11_m6, hrm6⟩ := step_alu_ex (regions := regions) (s := m5) (idx := 1638) (rd := .x11) (val := BitVec.ofNat 64 (eAddr eBase k L 0 j)) (by omega) hpcm5 dec_1638 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm5 .x23 (by decide)).trans ((hrm4 .x23 (by decide)).trans ((hrm3 .x23 (by decide)).trans ((hrm2 .x23 (by decide)).trans ((hrm1 .x23 (by decide)).trans ((hcs_dm1 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1))))), hx28_m5, bv64_eAddr_eq]) (by decide)
  have hcs_m6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m6.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrm6 r hn.2.1).trans ((hrm5 r hn.2.2).trans ((hrm4 r hn.2.2).trans ((hrm3 r hn.2.2).trans ((hrm2 r hn.2.2).trans ((hrm1 r hn.1).trans (hcs_dm1 r hr h1))))))
  obtain ⟨m7, rm7, hpcm7, hmm7, hx10_m7, hrm7⟩ := step_alu_ex (regions := regions) (s := m6) (idx := 1639) (rd := .x10) (val := BitVec.ofNat 64 tb) (by omega) hpcm6 dec_1639 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hcs_m6 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨m8, rm8, hpcm8, hmm8, hx12_m8, hrm8⟩ := step_alu_ex (regions := regions) (s := m7) (idx := 1640) (rd := .x12) (val := 32#64) (by omega) hpcm7 dec_1640 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨m9, rm9, hpcm9, hmm9, hx12_m9, hrm9⟩ := step_alu_ex (regions := regions) (s := m8) (idx := 1641) (rd := .x12) (val := BitVec.ofNat 64 (32 * (8 * L))) (by omega) hpcm8 dec_1641 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_m8, (hrm8 .x18 (by decide)).trans ((hrm7 .x18 (by decide)).trans ((hcs_m6 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)), show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨m10, rm10, hpcm10, hmm10, hx12_m10, hrm10⟩ := step_alu_ex (regions := regions) (s := m9) (idx := 1642) (rd := .x12) (val := BitVec.ofNat 64 (tb + 32 * (8 * L))) (by omega) hpcm9 dec_1642 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm9 .x22 (by decide)).trans ((hrm8 .x22 (by decide)).trans ((hrm7 .x22 (by decide)).trans ((hcs_m6 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1))), hx12_m9, bv64_add]) (by decide)
  obtain ⟨m11, rm11, hpcm11, hmm11, hx13_m11, hrm11⟩ := step_alu_ex (regions := regions) (s := m10) (idx := 1643) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcm10 dec_1643 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm10 .x9 (by decide)).trans ((hrm9 .x9 (by decide)).trans ((hrm8 .x9 (by decide)).trans ((hrm7 .x9 (by decide)).trans ((hcs_m6 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1)))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨m12, rm12, hpcm12, hmm12, hx1_m12, hrm12⟩ := step_jal_ex (regions := regions) (s := m11) (idx := 1644) (target := lbl_bi_mul_s) (by omega) hpcm11 dec_1644 (pc_jal_bwd (off := 2091652) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
  have hmm12_dm1 : m12.mem = dm1St.mem := hmm12.trans (hmm11.trans (hmm10.trans (hmm9.trans (hmm8.trans (hmm7.trans (hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1))))))))))
  have hcs_m12 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m12.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrm12 r h1).trans ((hrm11 r hn.2.2).trans ((hrm10 r hn.2.1).trans ((hrm9 r hn.2.1).trans ((hrm8 r hn.2.1).trans ((hrm7 r hn.1).trans (hcs_m6 r hr h1))))))
  obtain ⟨mulSt, rmul, hpcmul, hregmul, hmemmul, hSmul⟩ :=
    run_bi_mul_s ctx.h_ta (eAddr_buf ctx.he (show 0 * k + j < 5 * k + 1 by omega)).toRead ctx.h_dm1.toRead
      ctx.h_sa ctx.h_sb ctx.hhdr hLpos (by omega) (by omega)
      (Or.inl (by omega))
      (eAddr_disj_slot ctx.he_tb (show 0 * k + j < 5 * k + 1 by omega) (slot := 9) (w := 8) (by decide)).symm
      (Or.inl (by omega)) (Or.inl (by omega))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) Or.inr)
      (eAddr_disj_hdr ctx.he_hdr (show 0 * k + j < 5 * k + 1 by omega))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      hpcm12 hx1_m12
      ((hrm12 .x10 (by decide)).trans ((hrm11 .x10 (by decide)).trans ((hrm10 .x10 (by decide)).trans ((hrm9 .x10 (by decide)).trans ((hrm8 .x10 (by decide)).trans hx10_m7)))))
      ((hrm12 .x11 (by decide)).trans ((hrm11 .x11 (by decide)).trans ((hrm10 .x11 (by decide)).trans ((hrm9 .x11 (by decide)).trans ((hrm8 .x11 (by decide)).trans ((hrm7 .x11 (by decide)).trans hx11_m6))))))
      ((hrm12 .x12 (by decide)).trans ((hrm11 .x12 (by decide)).trans hx12_m10))
      ((hrm12 .x13 (by decide)).trans hx13_m11)
      ((hcs_m12 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)
      ((hcs_m12 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1)
      ((hcs_m12 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)
  have hcs_mul : ∀ r, IsCalleeSaved r → r ≠ .x1 → mulSt.getReg r = s.getReg r := fun r hr h1 =>
    (hregmul r hr).trans (hcs_m12 r hr h1)
  have hTA_mul : getS mulSt tb L = readE s eBase k L 0 j * bD G (j + 1) := by
    have hx_m12 : getS m12 (eAddr eBase k L 0 j) L = readE s eBase k L 0 j := by
      have hle := eAddr_le_end (eBase := eBase) (L := L) (show 0 * k + j < 5 * k + 1 by omega)
      have hge := eAddr_ge eBase k L 0 j
      exact getS_congr fun l hl => by
        let a := eAddr eBase k L 0 j + 8 * l
        change rdW m12 a = rdW s a
        rw [show rdW m12 a = rdW dm1St a by simp [rdW, MachineState.getMem, hmm12_dm1]]
        exact hmem_dm1_s a (by omega) (by dsimp only [a]; simp only [EnumTmpNoBest, EnumHdr, InRange, hL24] at he_tb he_hdr hle hge ⊢; rintro (h|h) <;> [rcases he_tb with h1|h1 <;> omega; rcases he_hdr with h1|h1 <;> omega])
    have hd_m12 : getS m12 (tb + 32 * (8 * L)) L = bD G (j + 1) :=
      (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmm12_dm1]).trans hDM1_val
    rw [hx_m12, hd_m12] at hSmul
    have h342_lt : (2 : Int) ^ 877 < 2 ^ (64 * L - 1) := by rw [hL24]; exact pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
    have habs := abs_le.mp hprod_bnd
    exact getS_trunc_eq hLpos hSmul (by omega) (by omega)
  -- 1645..1653: bi_add(T_NUM=17, T_A=0, T_SJ=19, L) -> T_NUM = num
  obtain ⟨n1, rn1, hpcn1, hmn1, hx10_n1, hrn1⟩ := step_alu_ex (regions := regions) (s := mulSt) (idx := 1645) (rd := .x10) (val := 17#64) (by omega) hpcmul dec_1645 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨n2, rn2, hpcn2, hmn2, hx10_n2, hrn2⟩ := step_alu_ex (regions := regions) (s := n1) (idx := 1646) (rd := .x10) (val := BitVec.ofNat 64 (17 * (8 * L))) (by omega) hpcn1 dec_1646 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_n1, (hrn1 .x18 (by decide)).trans ((hcs_mul .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1), show (17#64 : BitVec 64) = BitVec.ofNat 64 17 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨n3, rn3, hpcn3, hmn3, hx10_n3, hrn3⟩ := step_alu_ex (regions := regions) (s := n2) (idx := 1647) (rd := .x10) (val := BitVec.ofNat 64 (tb + 17 * (8 * L))) (by omega) hpcn2 dec_1647 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrn2 .x22 (by decide)).trans ((hrn1 .x22 (by decide)).trans ((hcs_mul .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)), hx10_n2, bv64_add]) (by decide)
  obtain ⟨n4, rn4, hpcn4, hmn4, hx11_n4, hrn4⟩ := step_alu_ex (regions := regions) (s := n3) (idx := 1648) (rd := .x11) (val := BitVec.ofNat 64 tb) (by omega) hpcn3 dec_1648 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrn3 .x22 (by decide)).trans ((hrn2 .x22 (by decide)).trans ((hrn1 .x22 (by decide)).trans ((hcs_mul .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨n5, rn5, hpcn5, hmn5, hx12_n5, hrn5⟩ := step_alu_ex (regions := regions) (s := n4) (idx := 1649) (rd := .x12) (val := 19#64) (by omega) hpcn4 dec_1649 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨n6, rn6, hpcn6, hmn6, hx12_n6, hrn6⟩ := step_alu_ex (regions := regions) (s := n5) (idx := 1650) (rd := .x12) (val := BitVec.ofNat 64 (19 * (8 * L))) (by omega) hpcn5 dec_1650 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_n5, (hrn5 .x18 (by decide)).trans ((hrn4 .x18 (by decide)).trans ((hrn3 .x18 (by decide)).trans ((hrn2 .x18 (by decide)).trans ((hrn1 .x18 (by decide)).trans ((hcs_mul .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1))))), show (19#64 : BitVec 64) = BitVec.ofNat 64 19 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨n7, rn7, hpcn7, hmn7, hx12_n7, hrn7⟩ := step_alu_ex (regions := regions) (s := n6) (idx := 1651) (rd := .x12) (val := BitVec.ofNat 64 (tb + 19 * (8 * L))) (by omega) hpcn6 dec_1651 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrn6 .x22 (by decide)).trans ((hrn5 .x22 (by decide)).trans ((hrn4 .x22 (by decide)).trans ((hrn3 .x22 (by decide)).trans ((hrn2 .x22 (by decide)).trans ((hrn1 .x22 (by decide)).trans ((hcs_mul .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)))))), hx12_n6, bv64_add]) (by decide)
  obtain ⟨n8, rn8, hpcn8, hmn8, hx13_n8, hrn8⟩ := step_alu_ex (regions := regions) (s := n7) (idx := 1652) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcn7 dec_1652 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrn7 .x9 (by decide)).trans ((hrn6 .x9 (by decide)).trans ((hrn5 .x9 (by decide)).trans ((hrn4 .x9 (by decide)).trans ((hrn3 .x9 (by decide)).trans ((hrn2 .x9 (by decide)).trans ((hrn1 .x9 (by decide)).trans ((hcs_mul .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨n9, rn9, hpcn9, hmn9, hx1_n9, hrn9⟩ := step_jal_ex (regions := regions) (s := n8) (idx := 1653) (target := lbl_bi_add) (by omega) hpcn8 dec_1653 (pc_jal_bwd (off := 2091072) (by decide) (by decide) (by omega) (by simp [lbl_bi_add])) (by decide)
  have hmn9_mul : n9.mem = mulSt.mem := hmn9.trans (hmn8.trans (hmn7.trans (hmn6.trans (hmn5.trans (hmn4.trans (hmn3.trans (hmn2.trans hmn1)))))))
  obtain ⟨sf, radd, hpcf, hregsf, hmemsf, hUsf⟩ :=
    run_bi_add ctx.h_num h_ta_L.toRead ctx.h_sj.toRead (Or.inr (Or.inr (by omega))) (Or.inr (Or.inl (by omega))) (by omega) (by omega) hpcn9 hx1_n9
      ((hrn9 .x10 (by decide)).trans ((hrn8 .x10 (by decide)).trans ((hrn7 .x10 (by decide)).trans ((hrn6 .x10 (by decide)).trans ((hrn5 .x10 (by decide)).trans ((hrn4 .x10 (by decide)).trans hx10_n3))))))
      ((hrn9 .x11 (by decide)).trans ((hrn8 .x11 (by decide)).trans ((hrn7 .x11 (by decide)).trans ((hrn6 .x11 (by decide)).trans ((hrn5 .x11 (by decide)).trans hx11_n4)))))
      ((hrn9 .x12 (by decide)).trans ((hrn8 .x12 (by decide)).trans hx12_n7))
      ((hrn9 .x13 (by decide)).trans hx13_n8)
  have hcs_sf : ∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregsf r hn.1).trans ((hrn9 r h1).trans ((hrn8 r hn.2.2.2.2).trans ((hrn7 r hn.2.2.2.1).trans ((hrn6 r hn.2.2.2.1).trans ((hrn5 r hn.2.2.2.1).trans ((hrn4 r hn.2.2.1).trans ((hrn3 r hn.2.1).trans ((hrn2 r hn.2.1).trans ((hrn1 r hn.2.1).trans (hcs_mul r hr h1))))))))))
  have hmem_sf_s : MemExcept s sf (fun a => EnumTmpNoBest L tb a ∨ EnumHdr sb a) := by
    let P : Nat → Prop := fun a => EnumTmpNoBest L tb a ∨ EnumHdr sb a
    have h1 : MemExcept dm1St mulSt P := (MemExcept.of_mem_eq hmm12_dm1 _).trans (hmemmul.mono fun a ha => by
      rcases ha with h|h|h
      · simp only [InRange] at h; exact Or.inl (Or.inl ⟨h.1, by omega⟩)
      · exact Or.inr (mulsHdr_to_enumHdr h)
      · simp only [InRange] at h; exact Or.inl (Or.inl ⟨by omega, by omega⟩))
    have h2 : MemExcept mulSt sf P := (MemExcept.of_mem_eq hmn9_mul _).trans (MemExcept.of_memOnlyIn hmemsf fun a h1 h2 => Or.inl (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    exact hmem_dm1_s.trans (h1.trans h2)
  have hSJ_n9 : getS n9 (tb + 19 * (8 * L)) L = sj := by
    rw [show getS n9 (tb + 19 * (8 * L)) L = getS sjSt (tb + 19 * (8 * L)) L from getS_congr fun l hl => by
      let a := tb + 19 * (8 * L) + 8 * l
      change rdW n9 a = rdW sjSt a
      rw [show rdW n9 a = rdW mulSt a by simp [rdW, MachineState.getMem, hmn9_mul],
          hmemmul a (by omega) (by dsimp only [a]; simp only [InRange, MulsHdr, hL24] at htb_hdr ⊢; rintro (h|h|h) <;> first | omega | (rcases htb_hdr with h1|h1 <;> omega)),
          show rdW m12 a = rdW dm1St a by simp [rdW, MachineState.getMem, hmm12_dm1],
          hmemdm1.rdW_eq (by omega) (Or.inl (by omega)),
          show rdW d12 a = rdW dj a by simp [rdW, MachineState.getMem, hmd12_dj],
          hmemdj.rdW_eq (by omega) (Or.inl (by omega))], hSJ_val]
  have hTA_n9 : getS n9 tb L = readE s eBase k L 0 j * bD G (j + 1) :=
    (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmn9_mul]).trans hTA_mul
  have hNUM_sf : getS sf (tb + 17 * (8 * L)) L = num := by
    have habs := abs_lt.mp hnum_bnd
    exact (getS_add_of_getU hLpos hUsf (by rw [hTA_n9, hSJ_n9]; dsimp only [num] at habs; omega)
      (by rw [hTA_n9, hSJ_n9]; dsimp only [num] at habs; omega)).trans (by rw [hTA_n9, hSJ_n9])
  have h112_sf : rdW sf (sb + 112) = BitVec.ofNat 64 j := by
    let a := sb + 112
    change rdW sf a = _
    rw [hmemsf.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inl (by omega))),
        show rdW n9 a = rdW mulSt a by simp [rdW, MachineState.getMem, hmn9_mul],
        hmemmul a (by omega) (by dsimp only [a]; simp only [InRange, MulsHdr, hL24] at htb_hdr ⊢; rintro (h|h|h) <;> first | (rcases htb_hdr with h1|h1 <;> omega) | omega),
        show rdW m12 a = rdW dm1St a by simp [rdW, MachineState.getMem, hmm12_dm1], h112_dm1]
  have hDM_sf : getS sf (tb + 31 * (8 * L)) L = bD G j := by
    rw [show getS sf (tb + 31 * (8 * L)) L = getS dj (tb + 31 * (8 * L)) L from getS_congr fun l hl => by
      let a := tb + 31 * (8 * L) + 8 * l
      change rdW sf a = rdW dj a
      rw [hmemsf.rdW_eq (by omega) (Or.inr (by omega)),
          show rdW n9 a = rdW mulSt a by simp [rdW, MachineState.getMem, hmn9_mul],
          hmemmul a (by omega) (by dsimp only [a]; simp only [InRange, MulsHdr, hL24] at htb_hdr ⊢; rintro (h|h|h) <;> first | omega | (rcases htb_hdr with h1|h1 <;> omega)),
          show rdW m12 a = rdW dm1St a by simp [rdW, MachineState.getMem, hmm12_dm1],
          hmemdm1.rdW_eq (by omega) (Or.inl (by omega)),
          show rdW d12 a = rdW dj a by simp [rdW, MachineState.getMem, hmd12_dj]], hDM_val]
  have hDM1_sf : getS sf (tb + 32 * (8 * L)) L = bD G (j + 1) := by
    rw [show getS sf (tb + 32 * (8 * L)) L = getS dm1St (tb + 32 * (8 * L)) L from getS_congr fun l hl => by
      let a := tb + 32 * (8 * L) + 8 * l
      change rdW sf a = rdW dm1St a
      rw [hmemsf.rdW_eq (by omega) (Or.inr (by omega)),
          show rdW n9 a = rdW mulSt a by simp [rdW, MachineState.getMem, hmn9_mul],
          hmemmul a (by omega) (by dsimp only [a]; simp only [InRange, MulsHdr, hL24] at htb_hdr ⊢; rintro (h|h|h) <;> first | omega | (rcases htb_hdr with h1|h1 <;> omega)),
          show rdW m12 a = rdW dm1St a by simp [rdW, MachineState.getMem, hmm12_dm1]], hDM1_val]
  have r1 := ((GuardedRunsLe.of_exact ((((((((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11).thenDo ra12).thenDo ra13)).thenDo rcm).thenDo (GuardedRunsLe.of_exact ra14)
  have r2 := ((r1.thenDo ((GuardedRunsLe.of_exact ((((rz1.thenDo rz2).thenDo rz3).thenDo rz4).thenDo rz5)).thenDo rsz)).thenDo (GuardedRunsLe.of_exact ((ri1.thenDo ri2).thenDo ri3))).thenDo rsj
  have r3 := (r2.thenDo rdj).thenDo ((GuardedRunsLe.of_exact (((((((((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rd7).thenDo rd8).thenDo rd9).thenDo rd10).thenDo rd11).thenDo rd12)).thenDo rdm1)
  have r4 := (r3.thenDo ((GuardedRunsLe.of_exact (((((((((((rm1.thenDo rm2).thenDo rm3).thenDo rm4).thenDo rm5).thenDo rm6).thenDo rm7).thenDo rm8).thenDo rm9).thenDo rm10).thenDo rm11).thenDo rm12)).thenDo rmul)).thenDo
    ((GuardedRunsLe.of_exact ((((((((rn1.thenDo rn2).thenDo rn3).thenDo rn4).thenDo rn5).thenDo rn6).thenDo rn7).thenDo rn8).thenDo rn9)).thenDo radd)
  refine ⟨sf, r4.mono (by unfold cEnTry1; have : (k - (j + 1)) * cEnSjStep L ≤ k * cEnSjStep L := Nat.mul_le_mul_right _ (by omega); omega)
    (by simp only [instructionCycles]; unfold cEnTry1; have : (k - (j + 1)) * cEnSjStep L ≤ k * cEnSjStep L := Nat.mul_le_mul_right _ (by omega); omega),
    hpcf, hcs_sf, hmem_sf_s, h112_sf, hDM_sf, hDM1_sf, hNUM_sf, hnum_bnd⟩

/-- First half of `en_try_part2` (1654..1697): computes `rhs = f_{j+1} * d_j - num^2`, prunes to `1534`, enters leaf `1737` (`j = 0`), or falls through to `1698`. -/
private theorem en_try_part2a {regions : MemoryRegions} {bBase mBase eBase k L sb tb j : Nat}
    {B : Fin k → Fin k → Int} (ctx : EnumCtx regions bBase mBase eBase k L sb tb B)
    (hj : j < k) (hj16 : j < 16) {s : State} {num best0 : Int}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1654))
    (hinv : EnumInv ctx s)
    (h112 : rdW s (sb + 112) = BitVec.ofNat 64 j)
    (hDM : getS s (tb + 31 * (8 * L)) L = bD (gramMat B) j)
    (hDM1 : getS s (tb + 32 * (8 * L)) L = bD (gramMat B) (j + 1))
    (hNUM : getS s (tb + 17 * (8 * L)) L = num)
    (hnum_bnd : |num| < 2 ^ 878)
    (hbest0_ub : best0 ≤ 2 ^ 51)
    (hf_pos : 0 < readE s eBase k L 4 (j + 1))
    (hf_ub : readE s eBase k L 4 (j + 1) ≤ best0 * bD (gramMat B) (j + 1)) :
    let G := gramMat B
    let fjp1 := readE s eBase k L 4 (j + 1)
    let rhs := fjp1 * bD G j - num ^ 2
    ∃ sf : State,
      GuardedRunsLe regions s sf (cEnTry2a L) (cEnTry2a L) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (EnumTry2Mod eBase k L sb tb j) ∧
      (if rhs ≤ 0 then
          sf.pc = BitVec.ofNat 64 (4096 + 4 * 1534) ∧
          rdW sf (sb + 112) = BitVec.ofNat 64 j
       else if j = 0 then
          sf.pc = BitVec.ofNat 64 (4096 + 4 * 1737) ∧
          rdW sf (sb + 112) = BitVec.ofNat 64 j
       else
          sf.pc = BitVec.ofNat 64 (4096 + 4 * 1698) ∧
          rdW sf (sb + 112) = BitVec.ofNat 64 j ∧
          getS sf (tb + 20 * (8 * L)) (2 * L) = rhs ∧
          getS sf (tb + 32 * (8 * L)) L = bD G (j + 1) ∧
          |rhs| < 2 ^ 1757) := by
  let G := gramMat B
  let fjp1 := readE s eBase k L 4 (j + 1)
  let rhs := fjp1 * bD G j - num ^ 2
  have hL24 := ctx.hL24; have hk1 := ctx.hk1; have hk28 := ctx.hk28; have hLpos : 0 < L := by omega
  have he_tb := ctx.he_tb; have he_hdr := ctx.he_hdr; have hm_tb := ctx.hm_tb; have hm_hdr := ctx.hm_hdr; have htb_hdr := ctx.htb_hdr
  have hh_lt := ctx.hhdr.lt_pow64
  have h112r := ctx.hhdr.toRead.word (show 14 < 32 by decide)
  have h112w := ctx.hhdr.word (show 14 < 32 by decide)
  have h240w := ctx.hhdr.word (show 30 < 32 by decide)
  have hhe : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by
    have h := ctx.he.lt_pow64; rwa [show 8 * ((5 * k + 1) * L) = (5 * k + 1) * (8 * L) by ring] at h
  have hta_lt := ctx.h_ta.lt_pow64; have htb_lt := ctx.h_tb.lt_pow64
  have htq_lt := ctx.h_tq.lt_pow64; have hnum_lt := ctx.h_num.lt_pow64
  have hrhs_lt := ctx.h_rhs.lt_pow64; have htdm_lt := ctx.h_tdm.lt_pow64
  have hdm1_lt := ctx.h_dm1.lt_pow64; have htz_lt := ctx.h_tzero.lt_pow64
  have h_tq_L : BufOk regions (tb + 4 * (8 * L)) L true := by simpa using ctx.h_tq.sub (off := 0) (n := L) (by omega)
  have h_tz_L : BufOk regions (tb + 28 * (8 * L)) L false := by simpa using ctx.h_tzero.sub (off := 0) (n := L) (by omega)
  have hd_j_pos : 0 < bD G j := bD_gram_pos B ctx.hdet (by omega)
  have hd_jp1_pos : 0 < bD G (j + 1) := bD_gram_pos B ctx.hdet (by omega)
  have hd_j_le : bD G j ≤ 2 ^ 816 := (enum_bD_le B ctx.hdet ctx.hgs (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hd_jp1_le : bD G (j + 1) ≤ 2 ^ 816 := (enum_bD_le B ctx.hdet ctx.hgs (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hf_le867 : fjp1 ≤ 2 ^ 867 := by
    have h1 : best0 * bD G (j + 1) ≤ 2 ^ 51 * 2 ^ 816 := mul_le_mul hbest0_ub hd_jp1_le hd_jp1_pos.le (by positivity)
    exact hf_ub.trans (h1.trans (by rw [← pow_add]))
  have hprod_pos : 0 < fjp1 * bD G j := mul_pos hf_pos hd_j_pos
  have hprod_le1408 : fjp1 * bD G j ≤ 2 ^ 1683 :=
    (mul_le_mul hf_le867 hd_j_le hd_j_pos.le (by positivity)).trans (by rw [← pow_add])
  have hnum2_lt : num ^ 2 < 2 ^ 1756 := by
    have h1 : num ^ 2 < (2 ^ 878 : Int) ^ 2 := by
      rw [← sq_abs num]; exact pow_lt_pow_left₀ hnum_bnd (abs_nonneg _) (by decide)
    exact h1.trans_eq (by rw [← pow_mul])
  have hrhs_bnd : |rhs| < 2 ^ 1757 := by
    have h1 : (2 : Int) ^ 1683 < 2 ^ 1756 := pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
    have h2 : (2 : Int) ^ 1757 = 2 ^ 1756 + 2 ^ 1756 := by rw [show (1757 : Nat) = 1756 + 1 by decide, pow_succ]; ring
    have hnn : 0 ≤ num ^ 2 := sq_nonneg num
    have hpos : (0 : Int) < 2 ^ 1756 := by positivity
    rw [abs_lt, h2]; dsimp only [rhs]
    constructor
    · calc -(2 ^ 1756 + 2 ^ 1756) < 0 - 2 ^ 1756 := by
            rw [neg_add, sub_eq_add_neg]; exact add_lt_add_left (neg_lt_zero.mpr hpos) _
        _ < fjp1 * bD G j - num ^ 2 := sub_lt_sub hprod_pos hnum2_lt
    · calc fjp1 * bD G j - num ^ 2 ≤ fjp1 * bD G j := sub_le_self _ hnn
        _ ≤ 2 ^ 1683 := hprod_le1408
        _ < 2 ^ 1756 := h1
        _ < 2 ^ 1756 + 2 ^ 1756 := lt_add_of_pos_right _ hpos
  have h1757_lt1535 : (2 : Int) ^ 1757 < 2 ^ (64 * (2 * L) - 1) - 1 := by
    have h1 : (2 : Int) ^ 1758 < 2 ^ (64 * (2 * L) - 1) := by rw [hL24]; exact pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
    have h2 : (2 : Int) ^ 1758 = 2 * 2 ^ 1757 := by rw [show (1758 : Nat) = 1757 + 1 by decide, pow_succ]; ring
    have hp : (1 : Int) < 2 ^ 1757 := by exact_mod_cast Nat.one_lt_pow (by omega : 1757 ≠ 0) (by decide : 1 < 2)
    omega
  -- 1654..1668: bi_mul_s(T_RHS=20, &f_arr[j+1], T_DM=31, L) -> T_RHS = fjp1 * d_j
  obtain ⟨m1, rm1, hpcm1, hmm1, hx5_m1, hrm1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1654) (addr := sb + 112) (by omega) hpc dec_1654 (by rw [hinv.2.2.2.2.1, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
  obtain ⟨m2, rm2, hpcm2, hmm2, hx5_m2, hrm2⟩ := step_alu_ex (regions := regions) (s := m1) (idx := 1655) (rd := .x5) (val := BitVec.ofNat 64 (j + 1)) (by omega) hpcm1 dec_1655 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_m1, h112, bv64_add_one (by omega)]) (by decide)
  obtain ⟨m3, rm3, hpcm3, hmm3, hx28_m3, hrm3⟩ := step_alu_ex (regions := regions) (s := m2) (idx := 1656) (rd := .x28) (val := 4#64) (by omega) hpcm2 dec_1656 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨m4, rm4, hpcm4, hmm4, hx28_m4, hrm4⟩ := step_alu_ex (regions := regions) (s := m3) (idx := 1657) (rd := .x28) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 k) (by omega) hpcm3 dec_1657 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m3, (hrm3 .x8 (by decide)).trans ((hrm2 .x8 (by decide)).trans ((hrm1 .x8 (by decide)).trans hinv.1))]) (by decide)
  obtain ⟨m5, rm5, hpcm5, hmm5, hx28_m5, hrm5⟩ := step_alu_ex (regions := regions) (s := m4) (idx := 1658) (rd := .x28) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 k + BitVec.ofNat 64 (j + 1)) (by omega) hpcm4 dec_1658 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m4, (hrm4 .x5 (by decide)).trans ((hrm3 .x5 (by decide)).trans hx5_m2)]) (by decide)
  obtain ⟨m6, rm6, hpcm6, hmm6, hx28_m6, hrm6⟩ := step_alu_ex (regions := regions) (s := m5) (idx := 1659) (rd := .x28) (val := (BitVec.ofNat 64 4 * BitVec.ofNat 64 k + BitVec.ofNat 64 (j + 1)) * BitVec.ofNat 64 (8 * L)) (by omega) hpcm5 dec_1659 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m5, (hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans hinv.2.2.1))))]) (by decide)
  obtain ⟨m7, rm7, hpcm7, hmm7, hx11_m7, hrm7⟩ := step_alu_ex (regions := regions) (s := m6) (idx := 1660) (rd := .x11) (val := BitVec.ofNat 64 (eAddr eBase k L 4 (j + 1))) (by omega) hpcm6 dec_1660 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm6 .x23 (by decide)).trans ((hrm5 .x23 (by decide)).trans ((hrm4 .x23 (by decide)).trans ((hrm3 .x23 (by decide)).trans ((hrm2 .x23 (by decide)).trans ((hrm1 .x23 (by decide)).trans hinv.2.2.2.2.2.2.1))))), hx28_m6, bv64_eAddr_eq]) (by decide)
  have hcs_m7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m7.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrm7 r hn.2.1).trans ((hrm6 r hn.2.2).trans ((hrm5 r hn.2.2).trans ((hrm4 r hn.2.2).trans ((hrm3 r hn.2.2).trans ((hrm2 r hn.1).trans (hrm1 r hn.1))))))
  obtain ⟨m8, rm8, hpcm8, hmm8, hx10_m8, hrm8⟩ := step_alu_ex (regions := regions) (s := m7) (idx := 1661) (rd := .x10) (val := 20#64) (by omega) hpcm7 dec_1661 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨m9, rm9, hpcm9, hmm9, hx10_m9, hrm9⟩ := step_alu_ex (regions := regions) (s := m8) (idx := 1662) (rd := .x10) (val := BitVec.ofNat 64 (20 * (8 * L))) (by omega) hpcm8 dec_1662 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_m8, (hrm8 .x18 (by decide)).trans ((hcs_m7 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1), show (20#64 : BitVec 64) = BitVec.ofNat 64 20 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨m10, rm10, hpcm10, hmm10, hx10_m10, hrm10⟩ := step_alu_ex (regions := regions) (s := m9) (idx := 1663) (rd := .x10) (val := BitVec.ofNat 64 (tb + 20 * (8 * L))) (by omega) hpcm9 dec_1663 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm9 .x22 (by decide)).trans ((hrm8 .x22 (by decide)).trans ((hcs_m7 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)), hx10_m9, bv64_add]) (by decide)
  obtain ⟨m11, rm11, hpcm11, hmm11, hx12_m11, hrm11⟩ := step_alu_ex (regions := regions) (s := m10) (idx := 1664) (rd := .x12) (val := 31#64) (by omega) hpcm10 dec_1664 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨m12, rm12, hpcm12, hmm12, hx12_m12, hrm12⟩ := step_alu_ex (regions := regions) (s := m11) (idx := 1665) (rd := .x12) (val := BitVec.ofNat 64 (31 * (8 * L))) (by omega) hpcm11 dec_1665 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_m11, (hrm11 .x18 (by decide)).trans ((hrm10 .x18 (by decide)).trans ((hrm9 .x18 (by decide)).trans ((hrm8 .x18 (by decide)).trans ((hcs_m7 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)))), show (31#64 : BitVec 64) = BitVec.ofNat 64 31 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨m13, rm13, hpcm13, hmm13, hx12_m13, hrm13⟩ := step_alu_ex (regions := regions) (s := m12) (idx := 1666) (rd := .x12) (val := BitVec.ofNat 64 (tb + 31 * (8 * L))) (by omega) hpcm12 dec_1666 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm12 .x22 (by decide)).trans ((hrm11 .x22 (by decide)).trans ((hrm10 .x22 (by decide)).trans ((hrm9 .x22 (by decide)).trans ((hrm8 .x22 (by decide)).trans ((hcs_m7 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1))))), hx12_m12, bv64_add]) (by decide)
  obtain ⟨m14, rm14, hpcm14, hmm14, hx13_m14, hrm14⟩ := step_alu_ex (regions := regions) (s := m13) (idx := 1667) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcm13 dec_1667 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm13 .x9 (by decide)).trans ((hrm12 .x9 (by decide)).trans ((hrm11 .x9 (by decide)).trans ((hrm10 .x9 (by decide)).trans ((hrm9 .x9 (by decide)).trans ((hrm8 .x9 (by decide)).trans ((hcs_m7 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1)))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨m15, rm15, hpcm15, hmm15, hx1_m15, hrm15⟩ := step_jal_ex (regions := regions) (s := m14) (idx := 1668) (target := lbl_bi_mul_s) (by omega) hpcm14 dec_1668 (pc_jal_bwd (off := 2091556) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
  have hmm15_s : m15.mem = s.mem := hmm15.trans (hmm14.trans (hmm13.trans (hmm12.trans (hmm11.trans (hmm10.trans (hmm9.trans (hmm8.trans (hmm7.trans (hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1)))))))))))))
  have hcs_m15 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m15.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrm15 r h1).trans ((hrm14 r hn.2.2).trans ((hrm13 r hn.2.1).trans ((hrm12 r hn.2.1).trans ((hrm11 r hn.2.1).trans ((hrm10 r hn.1).trans ((hrm9 r hn.1).trans ((hrm8 r hn.1).trans (hcs_m7 r hr h1))))))))
  obtain ⟨rhs1, rrhs1, hpcrhs1, hregrhs1, hmemrhs1, hSrhs1⟩ :=
    run_bi_mul_s ctx.h_rhs (eAddr_buf ctx.he (show 4 * k + (j + 1) < 5 * k + 1 by omega)).toRead ctx.h_tdm.toRead
      ctx.h_sa ctx.h_sb ctx.hhdr hLpos (by omega) (by omega)
      (Or.inr (by omega))
      (eAddr_disj_slot ctx.he_tb (show 4 * k + (j + 1) < 5 * k + 1 by omega) (slot := 9) (w := 8) (by decide)).symm
      (Or.inl (by omega)) (Or.inl (by omega))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (eAddr_disj_hdr ctx.he_hdr (show 4 * k + (j + 1) < 5 * k + 1 by omega))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      hpcm15 hx1_m15
      ((hrm15 .x10 (by decide)).trans ((hrm14 .x10 (by decide)).trans ((hrm13 .x10 (by decide)).trans ((hrm12 .x10 (by decide)).trans ((hrm11 .x10 (by decide)).trans hx10_m10)))))
      ((hrm15 .x11 (by decide)).trans ((hrm14 .x11 (by decide)).trans ((hrm13 .x11 (by decide)).trans ((hrm12 .x11 (by decide)).trans ((hrm11 .x11 (by decide)).trans ((hrm10 .x11 (by decide)).trans ((hrm9 .x11 (by decide)).trans ((hrm8 .x11 (by decide)).trans hx11_m7))))))))
      ((hrm15 .x12 (by decide)).trans ((hrm14 .x12 (by decide)).trans hx12_m13))
      ((hrm15 .x13 (by decide)).trans hx13_m14)
      ((hcs_m15 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)
      ((hcs_m15 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1)
      ((hcs_m15 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)
  have hcs_rhs1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → rhs1.getReg r = s.getReg r := fun r hr h1 =>
    (hregrhs1 r hr).trans (hcs_m15 r hr h1)
  have hRHS1_val : getS rhs1 (tb + 20 * (8 * L)) (2 * L) = fjp1 * bD G j := by
    rw [hSrhs1,
        show getS m15 (eAddr eBase k L 4 (j + 1)) L = fjp1 from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmm15_s],
        show getS m15 (tb + 31 * (8 * L)) L = bD G j from (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmm15_s]).trans hDM]
  -- 1669..1677: bi_mul_s(T_B=2, T_NUM=17, T_NUM=17, L) -> T_B = num^2
  obtain ⟨q1, rq1, hpcq1, hmq1, hx10_q1, hrq1⟩ := step_alu_ex (regions := regions) (s := rhs1) (idx := 1669) (rd := .x10) (val := 2#64) (by omega) hpcrhs1 dec_1669 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨q2, rq2, hpcq2, hmq2, hx10_q2, hrq2⟩ := step_alu_ex (regions := regions) (s := q1) (idx := 1670) (rd := .x10) (val := BitVec.ofNat 64 (2 * (8 * L))) (by omega) hpcq1 dec_1670 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_q1, (hrq1 .x18 (by decide)).trans ((hcs_rhs1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1), show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨q3, rq3, hpcq3, hmq3, hx10_q3, hrq3⟩ := step_alu_ex (regions := regions) (s := q2) (idx := 1671) (rd := .x10) (val := BitVec.ofNat 64 (tb + 2 * (8 * L))) (by omega) hpcq2 dec_1671 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrq2 .x22 (by decide)).trans ((hrq1 .x22 (by decide)).trans ((hcs_rhs1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)), hx10_q2, bv64_add]) (by decide)
  obtain ⟨q4, rq4, hpcq4, hmq4, hx11_q4, hrq4⟩ := step_alu_ex (regions := regions) (s := q3) (idx := 1672) (rd := .x11) (val := 17#64) (by omega) hpcq3 dec_1672 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨q5, rq5, hpcq5, hmq5, hx11_q5, hrq5⟩ := step_alu_ex (regions := regions) (s := q4) (idx := 1673) (rd := .x11) (val := BitVec.ofNat 64 (17 * (8 * L))) (by omega) hpcq4 dec_1673 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_q4, (hrq4 .x18 (by decide)).trans ((hrq3 .x18 (by decide)).trans ((hrq2 .x18 (by decide)).trans ((hrq1 .x18 (by decide)).trans ((hcs_rhs1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)))), show (17#64 : BitVec 64) = BitVec.ofNat 64 17 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨q6, rq6, hpcq6, hmq6, hx11_q6, hrq6⟩ := step_alu_ex (regions := regions) (s := q5) (idx := 1674) (rd := .x11) (val := BitVec.ofNat 64 (tb + 17 * (8 * L))) (by omega) hpcq5 dec_1674 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrq5 .x22 (by decide)).trans ((hrq4 .x22 (by decide)).trans ((hrq3 .x22 (by decide)).trans ((hrq2 .x22 (by decide)).trans ((hrq1 .x22 (by decide)).trans ((hcs_rhs1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1))))), hx11_q5, bv64_add]) (by decide)
  obtain ⟨q7, rq7, hpcq7, hmq7, hx12_q7, hrq7⟩ := step_alu_ex (regions := regions) (s := q6) (idx := 1675) (rd := .x12) (val := BitVec.ofNat 64 (tb + 17 * (8 * L))) (by omega) hpcq6 dec_1675 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_q6, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨q8, rq8, hpcq8, hmq8, hx13_q8, hrq8⟩ := step_alu_ex (regions := regions) (s := q7) (idx := 1676) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcq7 dec_1676 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrq7 .x9 (by decide)).trans ((hrq6 .x9 (by decide)).trans ((hrq5 .x9 (by decide)).trans ((hrq4 .x9 (by decide)).trans ((hrq3 .x9 (by decide)).trans ((hrq2 .x9 (by decide)).trans ((hrq1 .x9 (by decide)).trans ((hcs_rhs1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨q9, rq9, hpcq9, hmq9, hx1_q9, hrq9⟩ := step_jal_ex (regions := regions) (s := q8) (idx := 1677) (target := lbl_bi_mul_s) (by omega) hpcq8 dec_1677 (pc_jal_bwd (off := 2091520) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
  have hmq9_rhs1 : q9.mem = rhs1.mem := hmq9.trans (hmq8.trans (hmq7.trans (hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans hmq1)))))))
  have hcs_q9 : ∀ r, IsCalleeSaved r → r ≠ .x1 → q9.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrq9 r h1).trans ((hrq8 r hn.2.2.2).trans ((hrq7 r hn.2.2.1).trans ((hrq6 r hn.2.1).trans ((hrq5 r hn.2.1).trans ((hrq4 r hn.2.1).trans ((hrq3 r hn.1).trans ((hrq2 r hn.1).trans ((hrq1 r hn.1).trans (hcs_rhs1 r hr h1)))))))))
  obtain ⟨sqSt, rsq, hpcsq, hregsq, hmemsq, hSsq⟩ :=
    run_bi_mul_s ctx.h_tb ctx.h_num.toRead ctx.h_num.toRead ctx.h_sa ctx.h_sb ctx.hhdr hLpos (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      hpcq9 hx1_q9
      ((hrq9 .x10 (by decide)).trans ((hrq8 .x10 (by decide)).trans ((hrq7 .x10 (by decide)).trans ((hrq6 .x10 (by decide)).trans ((hrq5 .x10 (by decide)).trans ((hrq4 .x10 (by decide)).trans hx10_q3))))))
      ((hrq9 .x11 (by decide)).trans ((hrq8 .x11 (by decide)).trans ((hrq7 .x11 (by decide)).trans hx11_q6)))
      ((hrq9 .x12 (by decide)).trans ((hrq8 .x12 (by decide)).trans hx12_q7))
      ((hrq9 .x13 (by decide)).trans hx13_q8)
      ((hcs_q9 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)
      ((hcs_q9 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1)
      ((hcs_q9 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)
  have hcs_sq : ∀ r, IsCalleeSaved r → r ≠ .x1 → sqSt.getReg r = s.getReg r := fun r hr h1 =>
    (hregsq r hr).trans (hcs_q9 r hr h1)
  have hTB_sq : getS sqSt (tb + 2 * (8 * L)) (2 * L) = num ^ 2 := by
    have hnum_q9 : getS q9 (tb + 17 * (8 * L)) L = num := by
      rw [show getS q9 (tb + 17 * (8 * L)) L = getS s (tb + 17 * (8 * L)) L from getS_congr fun l hl => by
        let a := tb + 17 * (8 * L) + 8 * l
        change rdW q9 a = rdW s a
        rw [show rdW q9 a = rdW rhs1 a by simp [rdW, MachineState.getMem, hmq9_rhs1],
            hmemrhs1 a (by omega) (by dsimp only [a]; simp only [InRange, MulsHdr, hL24] at htb_hdr ⊢; rintro (h|h|h) <;> first | omega | (rcases htb_hdr with h1|h1 <;> omega)),
            show rdW m15 a = rdW s a by simp [rdW, MachineState.getMem, hmm15_s]], hNUM]
    rw [hSsq, hnum_q9, _root_.sq]
  -- 1678..1686: bi_sub(T_RHS=20, T_RHS=20, T_B=2, 2*L) -> T_RHS = rhs
  obtain ⟨u1, ru1, hpcu1, hmu1, hx10_u1, hru1⟩ := step_alu_ex (regions := regions) (s := sqSt) (idx := 1678) (rd := .x10) (val := 20#64) (by omega) hpcsq dec_1678 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx10_u2, hru2⟩ := step_alu_ex (regions := regions) (s := u1) (idx := 1679) (rd := .x10) (val := BitVec.ofNat 64 (20 * (8 * L))) (by omega) hpcu1 dec_1679 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_u1, (hru1 .x18 (by decide)).trans ((hcs_sq .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1), show (20#64 : BitVec 64) = BitVec.ofNat 64 20 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨u3, ru3, hpcu3, hmu3, hx10_u3, hru3⟩ := step_alu_ex (regions := regions) (s := u2) (idx := 1680) (rd := .x10) (val := BitVec.ofNat 64 (tb + 20 * (8 * L))) (by omega) hpcu2 dec_1680 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru2 .x22 (by decide)).trans ((hru1 .x22 (by decide)).trans ((hcs_sq .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)), hx10_u2, bv64_add]) (by decide)
  obtain ⟨u4, ru4, hpcu4, hmu4, hx11_u4, hru4⟩ := step_alu_ex (regions := regions) (s := u3) (idx := 1681) (rd := .x11) (val := BitVec.ofNat 64 (tb + 20 * (8 * L))) (by omega) hpcu3 dec_1681 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_u3, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨u5, ru5, hpcu5, hmu5, hx12_u5, hru5⟩ := step_alu_ex (regions := regions) (s := u4) (idx := 1682) (rd := .x12) (val := 2#64) (by omega) hpcu4 dec_1682 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨u6, ru6, hpcu6, hmu6, hx12_u6, hru6⟩ := step_alu_ex (regions := regions) (s := u5) (idx := 1683) (rd := .x12) (val := BitVec.ofNat 64 (2 * (8 * L))) (by omega) hpcu5 dec_1683 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_u5, (hru5 .x18 (by decide)).trans ((hru4 .x18 (by decide)).trans ((hru3 .x18 (by decide)).trans ((hru2 .x18 (by decide)).trans ((hru1 .x18 (by decide)).trans ((hcs_sq .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1))))), show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨u7, ru7, hpcu7, hmu7, hx12_u7, hru7⟩ := step_alu_ex (regions := regions) (s := u6) (idx := 1684) (rd := .x12) (val := BitVec.ofNat 64 (tb + 2 * (8 * L))) (by omega) hpcu6 dec_1684 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru6 .x22 (by decide)).trans ((hru5 .x22 (by decide)).trans ((hru4 .x22 (by decide)).trans ((hru3 .x22 (by decide)).trans ((hru2 .x22 (by decide)).trans ((hru1 .x22 (by decide)).trans ((hcs_sq .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)))))), hx12_u6, bv64_add]) (by decide)
  obtain ⟨u8, ru8, hpcu8, hmu8, hx13_u8, hru8⟩ := step_alu_ex (regions := regions) (s := u7) (idx := 1685) (rd := .x13) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpcu7 dec_1685 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru7 .x9 (by decide)).trans ((hru6 .x9 (by decide)).trans ((hru5 .x9 (by decide)).trans ((hru4 .x9 (by decide)).trans ((hru3 .x9 (by decide)).trans ((hru2 .x9 (by decide)).trans ((hru1 .x9 (by decide)).trans ((hcs_sq .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1))))))), bv64_slli1_en (by omega)]) (by decide)
  obtain ⟨u9, ru9, hpcu9, hmu9, hx1_u9, hru9⟩ := step_jal_ex (regions := regions) (s := u8) (idx := 1686) (target := lbl_bi_sub) (by omega) hpcu8 dec_1686 (pc_jal_bwd (off := 2091012) (by decide) (by decide) (by omega) (by simp [lbl_bi_sub])) (by decide)
  have hmu9_sq : u9.mem = sqSt.mem := hmu9.trans (hmu8.trans (hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1)))))))
  obtain ⟨subSt, rsub, hpcsub, hregsub, hmemsub, hUsub⟩ :=
    run_bi_sub ctx.h_rhs ctx.h_rhs.toRead ctx.h_tb.toRead (Or.inl rfl) (Or.inr (Or.inr (by omega))) (by omega) (by omega) hpcu9 hx1_u9
      ((hru9 .x10 (by decide)).trans ((hru8 .x10 (by decide)).trans ((hru7 .x10 (by decide)).trans ((hru6 .x10 (by decide)).trans ((hru5 .x10 (by decide)).trans ((hru4 .x10 (by decide)).trans hx10_u3))))))
      ((hru9 .x11 (by decide)).trans ((hru8 .x11 (by decide)).trans ((hru7 .x11 (by decide)).trans ((hru6 .x11 (by decide)).trans ((hru5 .x11 (by decide)).trans hx11_u4)))))
      ((hru9 .x12 (by decide)).trans ((hru8 .x12 (by decide)).trans hx12_u7))
      ((hru9 .x13 (by decide)).trans hx13_u8)
  have hcs_sub : ∀ r, IsCalleeSaved r → r ≠ .x1 → subSt.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregsub r hn.1).trans ((hru9 r h1).trans ((hru8 r hn.2.2.2.2).trans ((hru7 r hn.2.2.2.1).trans ((hru6 r hn.2.2.2.1).trans ((hru5 r hn.2.2.2.1).trans ((hru4 r hn.2.2.1).trans ((hru3 r hn.2.1).trans ((hru2 r hn.2.1).trans ((hru1 r hn.2.1).trans (hcs_sq r hr h1))))))))))
  have hRHS_sub : getS subSt (tb + 20 * (8 * L)) (2 * L) = rhs := by
    have ha : getS u9 (tb + 20 * (8 * L)) (2 * L) = fjp1 * bD G j := by
      rw [show getS u9 (tb + 20 * (8 * L)) (2 * L) = getS rhs1 (tb + 20 * (8 * L)) (2 * L) from getS_congr fun l hl => by
        let a := tb + 20 * (8 * L) + 8 * l
        change rdW u9 a = rdW rhs1 a
        rw [show rdW u9 a = rdW sqSt a by simp [rdW, MachineState.getMem, hmu9_sq],
            hmemsq a (by omega) (by dsimp only [a]; simp only [InRange, MulsHdr, hL24] at htb_hdr ⊢; rintro (h|h|h) <;> first | omega | (rcases htb_hdr with h1|h1 <;> omega)),
            show rdW q9 a = rdW rhs1 a by simp [rdW, MachineState.getMem, hmq9_rhs1]], hRHS1_val]
    have hb : getS u9 (tb + 2 * (8 * L)) (2 * L) = num ^ 2 :=
      (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu9_sq]).trans hTB_sq
    have hr := abs_lt.mp hrhs_bnd
    exact (getS_sub_of_mod (by omega : 0 < 2 * L) hUsub (by rw [ha, hb]; dsimp only [rhs] at hr; omega)
      (by rw [ha, hb]; dsimp only [rhs] at hr; omega)).trans (by rw [ha, hb])
  have hmem_sub_s : MemExcept s subSt (fun a => EnumTmpNoBest L tb a ∨ EnumHdr sb a) := by
    let P : Nat → Prop := fun a => EnumTmpNoBest L tb a ∨ EnumHdr sb a
    have h1 : MemExcept s rhs1 P := (MemExcept.of_mem_eq hmm15_s _).trans (hmemrhs1.mono fun a ha => by
      rcases ha with h|h|h
      · simp only [InRange] at h; exact Or.inl (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact Or.inr (mulsHdr_to_enumHdr h)
      · simp only [InRange] at h; exact Or.inl (Or.inl ⟨by omega, by omega⟩))
    have h2 : MemExcept rhs1 sqSt P := (MemExcept.of_mem_eq hmq9_rhs1 _).trans (hmemsq.mono fun a ha => by
      rcases ha with h|h|h
      · simp only [InRange] at h; exact Or.inl (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (mulsHdr_to_enumHdr h)
      · simp only [InRange] at h; exact Or.inl (Or.inl ⟨by omega, by omega⟩))
    have h3 : MemExcept sqSt subSt P := (MemExcept.of_mem_eq hmu9_sq _).trans (MemExcept.of_memOnlyIn hmemsub fun a h1 h2 => Or.inl (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    exact h1.trans (h2.trans h3)
  have h112_sub : rdW subSt (sb + 112) = BitVec.ofNat 64 j := by
    let a := sb + 112
    change rdW subSt a = _
    rw [hmemsub.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by dsimp only [a]; simp only [hL24] at h ⊢; omega)) (fun h => Or.inl (by dsimp only [a]; omega))),
        show rdW u9 a = rdW sqSt a by simp [rdW, MachineState.getMem, hmu9_sq],
        hmemsq a (by omega) (by dsimp only [a]; simp only [InRange, MulsHdr, hL24] at htb_hdr ⊢; rintro (h|h|h) <;> first | (rcases htb_hdr with h1|h1 <;> omega) | omega),
        show rdW q9 a = rdW rhs1 a by simp [rdW, MachineState.getMem, hmq9_rhs1],
        hmemrhs1 a (by omega) (by dsimp only [a]; simp only [InRange, MulsHdr, hL24] at htb_hdr ⊢; rintro (h|h|h) <;> first | (rcases htb_hdr with h1|h1 <;> omega) | omega),
        show rdW m15 a = rdW s a by simp [rdW, MachineState.getMem, hmm15_s], h112]
  -- 1687..1694: bi_cmp_s(T_RHS=20, T_ZERO=28, 2*L)
  obtain ⟨k1, rk1, hpck1, hmk1, hx10_k1, hrk1⟩ := step_alu_ex (regions := regions) (s := subSt) (idx := 1687) (rd := .x10) (val := 20#64) (by omega) hpcsub dec_1687 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨k2, rk2, hpck2, hmk2, hx10_k2, hrk2⟩ := step_alu_ex (regions := regions) (s := k1) (idx := 1688) (rd := .x10) (val := BitVec.ofNat 64 (20 * (8 * L))) (by omega) hpck1 dec_1688 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_k1, (hrk1 .x18 (by decide)).trans ((hcs_sub .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1), show (20#64 : BitVec 64) = BitVec.ofNat 64 20 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨k3, rk3, hpck3, hmk3, hx10_k3, hrk3⟩ := step_alu_ex (regions := regions) (s := k2) (idx := 1689) (rd := .x10) (val := BitVec.ofNat 64 (tb + 20 * (8 * L))) (by omega) hpck2 dec_1689 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrk2 .x22 (by decide)).trans ((hrk1 .x22 (by decide)).trans ((hcs_sub .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)), hx10_k2, bv64_add]) (by decide)
  obtain ⟨k4, rk4, hpck4, hmk4, hx11_k4, hrk4⟩ := step_alu_ex (regions := regions) (s := k3) (idx := 1690) (rd := .x11) (val := 28#64) (by omega) hpck3 dec_1690 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨k5, rk5, hpck5, hmk5, hx11_k5, hrk5⟩ := step_alu_ex (regions := regions) (s := k4) (idx := 1691) (rd := .x11) (val := BitVec.ofNat 64 (28 * (8 * L))) (by omega) hpck4 dec_1691 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_k4, (hrk4 .x18 (by decide)).trans ((hrk3 .x18 (by decide)).trans ((hrk2 .x18 (by decide)).trans ((hrk1 .x18 (by decide)).trans ((hcs_sub .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)))), show (28#64 : BitVec 64) = BitVec.ofNat 64 28 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨k6, rk6, hpck6, hmk6, hx11_k6, hrk6⟩ := step_alu_ex (regions := regions) (s := k5) (idx := 1692) (rd := .x11) (val := BitVec.ofNat 64 (tb + 28 * (8 * L))) (by omega) hpck5 dec_1692 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrk5 .x22 (by decide)).trans ((hrk4 .x22 (by decide)).trans ((hrk3 .x22 (by decide)).trans ((hrk2 .x22 (by decide)).trans ((hrk1 .x22 (by decide)).trans ((hcs_sub .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1))))), hx11_k5, bv64_add]) (by decide)
  obtain ⟨k7, rk7, hpck7, hmk7, hx12_k7, hrk7⟩ := step_alu_ex (regions := regions) (s := k6) (idx := 1693) (rd := .x12) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpck6 dec_1693 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrk6 .x9 (by decide)).trans ((hrk5 .x9 (by decide)).trans ((hrk4 .x9 (by decide)).trans ((hrk3 .x9 (by decide)).trans ((hrk2 .x9 (by decide)).trans ((hrk1 .x9 (by decide)).trans ((hcs_sub .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1)))))), bv64_slli1_en (by omega)]) (by decide)
  obtain ⟨k8, rk8, hpck8, hmk8, hx1_k8, hrk8⟩ := step_jal_ex (regions := regions) (s := k7) (idx := 1694) (target := lbl_bi_cmp_s) (by omega) hpck7 dec_1694 (pc_jal_bwd (off := 2091100) (by decide) (by decide) (by omega) (by simp [lbl_bi_cmp_s])) (by decide)
  have hmk8_sub : k8.mem = subSt.mem := hmk8.trans (hmk7.trans (hmk6.trans (hmk5.trans (hmk4.trans (hmk3.trans (hmk2.trans hmk1))))))
  obtain ⟨cm, rcm, hpccm, hmcm, hregcm, hx10_cm⟩ :=
    run_bi_cmp_s ctx.h_rhs.toRead ctx.h_tzero (by omega) (by omega) (by omega) hpck8 hx1_k8
      ((hrk8 .x10 (by decide)).trans ((hrk7 .x10 (by decide)).trans ((hrk6 .x10 (by decide)).trans ((hrk5 .x10 (by decide)).trans ((hrk4 .x10 (by decide)).trans hx10_k3)))))
      ((hrk8 .x11 (by decide)).trans ((hrk7 .x11 (by decide)).trans hx11_k6))
      ((hrk8 .x12 (by decide)).trans hx12_k7)
  have hcs_cm : ∀ r, IsCalleeSaved r → r ≠ .x1 → cm.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregcm r hn.1 hn.2.1).trans ((hrk8 r h1).trans ((hrk7 r hn.2.2.2).trans ((hrk6 r hn.2.2.1).trans ((hrk5 r hn.2.2.1).trans ((hrk4 r hn.2.2.1).trans ((hrk3 r hn.2.1).trans ((hrk2 r hn.2.1).trans ((hrk1 r hn.2.1).trans (hcs_sub r hr h1)))))))))
  have hmcm_sub : cm.mem = subSt.mem := hmcm.trans hmk8_sub
  have hx10_cm' : cm.getReg .x10 = (if rhs < 0 then BitVec.ofInt 64 (-1) else if 0 < rhs then 1#64 else 0#64) := by
    have htz_k8 : getS k8 (tb + 28 * (8 * L)) (2 * L) = 0 := by
      rw [show getS k8 (tb + 28 * (8 * L)) (2 * L) = getS s (tb + 28 * (8 * L)) (2 * L) from getS_congr fun l hl => by
        let a := tb + 28 * (8 * L) + 8 * l
        change rdW k8 a = rdW s a
        rw [show rdW k8 a = rdW subSt a by simp [rdW, MachineState.getMem, hmk8_sub]]
        exact hmem_sub_s a (by omega) (by dsimp only [a]; simp only [EnumTmpNoBest, EnumHdr, InRange, hL24] at htb_hdr ⊢; rintro (h|h) <;> [omega; rcases htb_hdr with h1|h1 <;> omega]), hinv.2.2.2.2.2.2.2.2.2.1]
    rw [hx10_cm, show getS k8 (tb + 20 * (8 * L)) (2 * L) = getS subSt (tb + 20 * (8 * L)) (2 * L) from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmk8_sub], hRHS_sub, htz_k8]
  have r_pre := ((((GuardedRunsLe.of_exact ((((((((((((((rm1.thenDo rm2).thenDo rm3).thenDo rm4).thenDo rm5).thenDo rm6).thenDo rm7).thenDo rm8).thenDo rm9).thenDo rm10).thenDo rm11).thenDo rm12).thenDo rm13).thenDo rm14).thenDo rm15)).thenDo rrhs1).thenDo
    ((GuardedRunsLe.of_exact ((((((((rq1.thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6).thenDo rq7).thenDo rq8).thenDo rq9)).thenDo rsq)).thenDo
    ((GuardedRunsLe.of_exact ((((((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7).thenDo ru8).thenDo ru9)).thenDo rsub)).thenDo
    ((GuardedRunsLe.of_exact (((((((rk1.thenDo rk2).thenDo rk3).thenDo rk4).thenDo rk5).thenDo rk6).thenDo rk7).thenDo rk8)).thenDo rcm)
  have hmem_cm_sub : MemExcept s cm (EnumTry2Mod eBase k L sb tb j) :=
    (hmem_sub_s.trans (MemExcept.of_mem_eq hmcm_sub _)).mono fun a ha => by
      rcases ha with h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  -- 1695: BGE x0 x10 7548 -> if rhs ≤ 0, branch to 1534
  by_cases hrhs_le : rhs ≤ 0
  · have hslt : (0#64).slt (cm.getReg .x10) = false := by
      rw [hx10_cm']; split_ifs with h1 h2
      · decide
      · omega
      · decide
    obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ := step_br_ex (regions := regions) (s := cm) (idx := 1695) (target := 1534) (by omega) hpccm dec_1695 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [getReg_x0, hslt]; simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpccm]
          rw [show (7548 : BitVec 13) = BitVec.ofNat 13 7548 from rfl]
          exact congrArg cm.setPC (pc_branch_bwd (idx := 1695) (target := 1534) (off := 7548) (by decide) (by decide) (by omega) (by decide)))
    refine ⟨b1, (r_pre.thenDo (GuardedRunsLe.of_exact rb1)).mono (by unfold cEnTry2a; omega) (by simp only [instructionCycles]; unfold cEnTry2a; omega),
      fun r hr h1 => (hrb1 r).trans (hcs_cm r hr h1), hmem_cm_sub.trans (MemExcept.of_mem_eq hmb1 _),
      by rw [ite_eq_left hrhs_le]; exact ⟨hpcb1, by simp [rdW, MachineState.getMem, hmb1, hmcm_sub]; exact h112_sub⟩⟩
  · have hrhs_pos : 0 < rhs := by omega
    have hcm_1 : cm.getReg .x10 = 1#64 := by rw [hx10_cm', ite_eq_right (by omega), ite_eq_left hrhs_pos]
    obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ := step_br_ex (regions := regions) (s := cm) (idx := 1695) (target := 1696) (by omega) hpccm dec_1695 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [getReg_x0, hcm_1]; simp only [show (0#64).slt 1#64 = true by decide, not_true_eq_false, ite_false, hpccm]; exact congrArg cm.setPC (pc_add4 1695))
    obtain ⟨b2, rb2, hpcb2, hmb2, hx5_b2, hrb2⟩ := step_ld_ex (regions := regions) (s := b1) (idx := 1696) (addr := sb + 112) (by omega) hpcb1 dec_1696 (by rw [(hrb1 .x21).trans ((hcs_cm .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1), show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
    have hmb2_sub : b2.mem = subSt.mem := hmb2.trans (hmb1.trans hmcm_sub)
    have hx5_j : b2.getReg .x5 = BitVec.ofNat 64 j := hx5_b2.trans (by simp [rdW, MachineState.getMem, hmb1, hmcm_sub]; exact h112_sub)
    have hcs_b2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → b2.getReg r = s.getReg r := fun r hr h1 =>
      (hrb2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans ((hrb1 r).trans (hcs_cm r hr h1))
    -- 1697: BEQ x5 x0 160 -> if j = 0, branch to 1737 (en_leaf)
    by_cases hj0 : j = 0
    · obtain ⟨b3, rb3, hpcb3, hmb3, hrb3⟩ := step_br_ex (regions := regions) (s := b2) (idx := 1697) (target := 1737) (by omega) hpcb2 dec_1697 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx5_j, hj0, getReg_x0]; simp only [beq_self_eq_true, ite_true, hpcb2]
            rw [show (160 : BitVec 13) = BitVec.ofNat 13 160 from rfl]
            exact congrArg b2.setPC (pc_branch_fwd (idx := 1697) (target := 1737) (off := 160) (by decide) (by decide)))
      refine ⟨b3, (r_pre.thenDo (GuardedRunsLe.of_exact ((rb1.thenDo rb2).thenDo rb3))).mono (by unfold cEnTry2a; omega) (by simp only [instructionCycles]; unfold cEnTry2a; omega),
        fun r hr h1 => (hrb3 r).trans (hcs_b2 r hr h1), hmem_cm_sub.trans (MemExcept.of_mem_eq (hmb3.trans (hmb2.trans hmb1)) _),
        by rw [ite_eq_right hrhs_le, ite_eq_left hj0]
           exact ⟨hpcb3, by simp [rdW, MachineState.getMem, hmb3, hmb2_sub]; exact h112_sub⟩⟩
    · have hne0 : BitVec.ofNat 64 j ≠ 0#64 := fun h => hj0 (by have := congrArg BitVec.toNat h; rw [bv64_toNat_eq (by omega)] at this; simpa using this)
      obtain ⟨b3, rb3, hpcb3, hmb3, hrb3⟩ := step_br_ex (regions := regions) (s := b2) (idx := 1697) (target := 1698) (by omega) hpcb2 dec_1697 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx5_j, getReg_x0]; simp only [beq_iff_eq, hne0, ite_false, hpcb2]; exact congrArg b2.setPC (pc_add4 1697))
      have hmb3_sub : b3.mem = subSt.mem := hmb3.trans hmb2_sub
      have hDM1_b3 : getS b3 (tb + 32 * (8 * L)) L = bD G (j + 1) := by
        rw [show getS b3 (tb + 32 * (8 * L)) L = getS s (tb + 32 * (8 * L)) L from getS_congr fun l hl => by
          let a := tb + 32 * (8 * L) + 8 * l
          change rdW b3 a = rdW s a
          rw [show rdW b3 a = rdW subSt a by simp [rdW, MachineState.getMem, hmb3_sub],
              hmemsub.rdW_eq (by omega) (Or.inr (by omega)),
              show rdW u9 a = rdW sqSt a by simp [rdW, MachineState.getMem, hmu9_sq],
              hmemsq a (by omega) (by dsimp only [a]; simp only [InRange, MulsHdr, hL24] at htb_hdr ⊢; rintro (h|h|h) <;> first | omega | (rcases htb_hdr with h1|h1 <;> omega)),
              show rdW q9 a = rdW rhs1 a by simp [rdW, MachineState.getMem, hmq9_rhs1],
              hmemrhs1 a (by omega) (by dsimp only [a]; simp only [InRange, MulsHdr, hL24] at htb_hdr ⊢; rintro (h|h|h) <;> first | omega | (rcases htb_hdr with h1|h1 <;> omega)),
              show rdW m15 a = rdW s a by simp [rdW, MachineState.getMem, hmm15_s]], hDM1]
      refine ⟨b3, (r_pre.thenDo (GuardedRunsLe.of_exact ((rb1.thenDo rb2).thenDo rb3))).mono (by unfold cEnTry2a; omega) (by simp only [instructionCycles]; unfold cEnTry2a; omega),
        fun r hr h1 => (hrb3 r).trans (hcs_b2 r hr h1), hmem_cm_sub.trans (MemExcept.of_mem_eq (hmb3.trans (hmb2.trans hmb1)) _),
        by rw [ite_eq_right hrhs_le, ite_eq_right hj0]
           exact ⟨hpcb3, by simp [rdW, MachineState.getMem, hmb3_sub]; exact h112_sub,
             (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmb3_sub]).trans hRHS_sub,
             hDM1_b3, hrhs_bnd⟩⟩

/-- Second half of `en_try_part2` (1698..1736 -> 1270): divides `rhs` by `d_{j+1}`, stores `f_arr[j]`, and descends to `j - 1`. -/
private theorem en_try_part2b {regions : MemoryRegions} {bBase mBase eBase k L sb tb j : Nat}
    {B : Fin k → Fin k → Int} (ctx : EnumCtx regions bBase mBase eBase k L sb tb B)
    (hj : j < k) (hj16 : j < 16) (hj1 : 1 ≤ j) {b3 : State} {rhs best0 : Int}
    (hpcb3 : b3.pc = BitVec.ofNat 64 (4096 + 4 * 1698))
    (hinv : EnumInv ctx b3)
    (h112_b3 : rdW b3 (sb + 112) = BitVec.ofNat 64 j)
    (hRHS_b3 : getS b3 (tb + 20 * (8 * L)) (2 * L) = rhs)
    (hDM1_b3 : getS b3 (tb + 32 * (8 * L)) L = bD (gramMat B) (j + 1))
    (hrhs_pos : 0 < rhs)
    (hrhs_bnd : |rhs| < 2 ^ 1757)
    (hbest0_ub : best0 ≤ 2 ^ 51)
    (hfj_ub : cdiv rhs (bD (gramMat B) (j + 1)) ≤ best0 * bD (gramMat B) j) :
    let G := gramMat B
    ∃ sf : State,
      GuardedRunsLe regions b3 sf (cEnTry2b L) (cEnTry2b L) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = b3.getReg r) ∧
      MemExcept b3 sf (EnumTry2Mod eBase k L sb tb j) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1270) ∧
      rdW sf (sb + 112) = BitVec.ofNat 64 (j - 1) ∧
      rdW sf (sb + 240) = 1#64 ∧
      readE sf eBase k L 4 j = cdiv rhs (bD G (j + 1)) ∧
      0 < readE sf eBase k L 4 j ∧
      readE sf eBase k L 4 j ≤ best0 * bD G j := by
  let s := b3
  let G := gramMat B
  have hL24 := ctx.hL24; have hk28 := ctx.hk28; have hLpos : 0 < L := by omega
  have he_tb := ctx.he_tb; have he_hdr := ctx.he_hdr; have hm_tb := ctx.hm_tb; have hm_hdr := ctx.hm_hdr; have htb_hdr := ctx.htb_hdr
  have hh_lt := ctx.hhdr.lt_pow64
  have h112r := ctx.hhdr.toRead.word (show 14 < 32 by decide)
  have h112w := ctx.hhdr.word (show 14 < 32 by decide)
  have h240w := ctx.hhdr.word (show 30 < 32 by decide)
  have hhe : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by
    have h := ctx.he.lt_pow64; rwa [show 8 * ((5 * k + 1) * L) = (5 * k + 1) * (8 * L) by ring] at h
  have htq_lt := ctx.h_tq.lt_pow64; have hrhs_lt := ctx.h_rhs.lt_pow64
  have hdm1_lt := ctx.h_dm1.lt_pow64; have htz_lt := ctx.h_tzero.lt_pow64
  have h_tq_L : BufOk regions (tb + 4 * (8 * L)) L true := by simpa using ctx.h_tq.sub (off := 0) (n := L) (by omega)
  have h_tz_L : BufOk regions (tb + 28 * (8 * L)) L false := by simpa using ctx.h_tzero.sub (off := 0) (n := L) (by omega)
  have hd_j_pos : 0 < bD G j := bD_gram_pos B ctx.hdet (by omega)
  have hd_jp1_pos : 0 < bD G (j + 1) := bD_gram_pos B ctx.hdet (by omega)
  have hd_j_le : bD G j ≤ 2 ^ 816 := (enum_bD_le B ctx.hdet ctx.hgs (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have h1757_lt1535 : (2 : Int) ^ 1757 < 2 ^ (64 * (2 * L) - 1) - 1 := by
    have h1 : (2 : Int) ^ 1758 < 2 ^ (64 * (2 * L) - 1) := by rw [hL24]; exact pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
    have h2 : (2 : Int) ^ 1758 = 2 * 2 ^ 1757 := by rw [show (1758 : Nat) = 1757 + 1 by decide, pow_succ]; ring
    have hp : (1 : Int) < 2 ^ 1757 := by exact_mod_cast Nat.one_lt_pow (by omega : 1757 ≠ 0) (by decide : 1 < 2)
    omega
  have hcs_b3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → b3.getReg r = s.getReg r := fun _ _ _ => rfl
  -- 1698..1707: bi_cdiv_pos(T_Q=4, T_RHS=20, T_DM1=32) -> T_Q = cdiv rhs d_{j+1}
  obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ := step_alu_ex (regions := regions) (s := b3) (idx := 1698) (rd := .x10) (val := 4#64) (by omega) hpcb3 dec_1698 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx10_c2, hrc2⟩ := step_alu_ex (regions := regions) (s := c1) (idx := 1699) (rd := .x10) (val := BitVec.ofNat 64 (4 * (8 * L))) (by omega) hpcc1 dec_1699 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_c1, (hrc1 .x18 (by decide)).trans ((hcs_b3 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1), show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx10_c3, hrc3⟩ := step_alu_ex (regions := regions) (s := c2) (idx := 1700) (rd := .x10) (val := BitVec.ofNat 64 (tb + 4 * (8 * L))) (by omega) hpcc2 dec_1700 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans ((hcs_b3 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)), hx10_c2, bv64_add]) (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx11_c4, hrc4⟩ := step_alu_ex (regions := regions) (s := c3) (idx := 1701) (rd := .x11) (val := 20#64) (by omega) hpcc3 dec_1701 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨c5, rc5, hpcc5, hmc5, hx11_c5, hrc5⟩ := step_alu_ex (regions := regions) (s := c4) (idx := 1702) (rd := .x11) (val := BitVec.ofNat 64 (20 * (8 * L))) (by omega) hpcc4 dec_1702 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_c4, (hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans ((hcs_b3 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)))), show (20#64 : BitVec 64) = BitVec.ofNat 64 20 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨c6, rc6, hpcc6, hmc6, hx11_c6, hrc6⟩ := step_alu_ex (regions := regions) (s := c5) (idx := 1703) (rd := .x11) (val := BitVec.ofNat 64 (tb + 20 * (8 * L))) (by omega) hpcc5 dec_1703 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc5 .x22 (by decide)).trans ((hrc4 .x22 (by decide)).trans ((hrc3 .x22 (by decide)).trans ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans ((hcs_b3 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1))))), hx11_c5, bv64_add]) (by decide)
  obtain ⟨c7, rc7, hpcc7, hmc7, hx12_c7, hrc7⟩ := step_alu_ex (regions := regions) (s := c6) (idx := 1704) (rd := .x12) (val := 32#64) (by omega) hpcc6 dec_1704 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨c8, rc8, hpcc8, hmc8, hx12_c8, hrc8⟩ := step_alu_ex (regions := regions) (s := c7) (idx := 1705) (rd := .x12) (val := BitVec.ofNat 64 (32 * (8 * L))) (by omega) hpcc7 dec_1705 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_c7, (hrc7 .x18 (by decide)).trans ((hrc6 .x18 (by decide)).trans ((hrc5 .x18 (by decide)).trans ((hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans ((hcs_b3 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1))))))), show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨c9, rc9, hpcc9, hmc9, hx12_c9, hrc9⟩ := step_alu_ex (regions := regions) (s := c8) (idx := 1706) (rd := .x12) (val := BitVec.ofNat 64 (tb + 32 * (8 * L))) (by omega) hpcc8 dec_1706 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc8 .x22 (by decide)).trans ((hrc7 .x22 (by decide)).trans ((hrc6 .x22 (by decide)).trans ((hrc5 .x22 (by decide)).trans ((hrc4 .x22 (by decide)).trans ((hrc3 .x22 (by decide)).trans ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans ((hcs_b3 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)))))))), hx12_c8, bv64_add]) (by decide)
  obtain ⟨c10, rc10, hpcc10, hmc10, hx1_c10, hrc10⟩ := step_jal_ex (regions := regions) (s := c9) (idx := 1707) (target := lbl_bi_cdiv_pos) (by omega) hpcc9 dec_1707 (pc_jal_bwd (off := 2092224) (by decide) (by decide) (by omega) (by simp [lbl_bi_cdiv_pos])) (by decide)
  have hmc10_s : c10.mem = b3.mem := hmc10.trans (hmc9.trans (hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1))))))))
  have hcs_c10 : ∀ r, IsCalleeSaved r → r ≠ .x1 → c10.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrc10 r h1).trans ((hrc9 r hn.2.2).trans ((hrc8 r hn.2.2).trans ((hrc7 r hn.2.2).trans ((hrc6 r hn.2.1).trans ((hrc5 r hn.2.1).trans ((hrc4 r hn.2.1).trans ((hrc3 r hn.1).trans ((hrc2 r hn.1).trans ((hrc1 r hn.1).trans (hcs_b3 r hr h1))))))))))
  have hDM1_c10 : getS c10 (tb + 32 * (8 * L)) L = bD G (j + 1) :=
    (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmc10_s]).trans hDM1_b3
  have hRHS_c10 : getS c10 (tb + 20 * (8 * L)) (2 * L) = rhs :=
    (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmc10_s]).trans hRHS_b3
  obtain ⟨cd, rcd, hpccd, hregcd, hmemcd, hcd_lt, hcd_le⟩ :=
    run_bi_cdiv_pos ctx.h_tq ctx.h_rhs.toRead ctx.h_dm1.toRead ctx.h_tr ctx.h_tsc ctx.hhdr hLpos (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (by rw [hDM1_c10]; exact hd_jp1_pos)
      (by rw [hRHS_c10]; have := abs_lt.mp hrhs_bnd; omega)
      (by rw [hRHS_c10]; have := abs_lt.mp hrhs_bnd; omega)
      hpcc10 hx1_c10
      ((hrc10 .x10 (by decide)).trans ((hrc9 .x10 (by decide)).trans ((hrc8 .x10 (by decide)).trans ((hrc7 .x10 (by decide)).trans ((hrc6 .x10 (by decide)).trans ((hrc5 .x10 (by decide)).trans ((hrc4 .x10 (by decide)).trans hx10_c3)))))))
      ((hrc10 .x11 (by decide)).trans ((hrc9 .x11 (by decide)).trans ((hrc8 .x11 (by decide)).trans ((hrc7 .x11 (by decide)).trans hx11_c6))))
      ((hrc10 .x12 (by decide)).trans hx12_c9)
      ((hcs_c10 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1)
      ((hcs_c10 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)
      ((hcs_c10 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1)
      ((hcs_c10 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)
  have hcs_cd : ∀ r, IsCalleeSaved r → r ≠ .x1 → cd.getReg r = s.getReg r := fun r hr h1 =>
    (hregcd r hr).trans (hcs_c10 r hr h1)
  have hfj_eq : getS cd (tb + 4 * (8 * L)) (2 * L) = cdiv rhs (bD G (j + 1)) := by
    rw [hDM1_c10, hRHS_c10] at hcd_lt hcd_le
    exact getS_cdiv_eq hd_jp1_pos hcd_lt hcd_le
  have hfj_pos : 0 < cdiv rhs (bD G (j + 1)) := by
    by_contra hle; push Not at hle
    have h1 := le_cdiv_mul (a := rhs) hd_jp1_pos
    have h2 : cdiv rhs (bD G (j + 1)) * bD G (j + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) hd_jp1_pos.le
    omega
  have hfj_L : getS cd (tb + 4 * (8 * L)) L = cdiv rhs (bD G (j + 1)) := by
    have hle704 : cdiv rhs (bD G (j + 1)) ≤ 2 ^ 867 :=
      hfj_ub.trans ((mul_le_mul hbest0_ub hd_j_le hd_j_pos.le (by positivity)).trans (by rw [← pow_add]))
    have h704_lt : (2 : Int) ^ 867 < 2 ^ (64 * L - 1) := by rw [hL24]; exact pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
    have hpos767 : (0 : Int) ≤ 2 ^ (64 * L - 1) := by positivity
    exact getS_trunc_eq hLpos hfj_eq (le_trans (neg_nonpos.mpr hpos767) hfj_pos.le) (hle704.trans_lt h704_lt)
  have h112_cd : rdW cd (sb + 112) = BitVec.ofNat 64 j := by
    rw [hmemcd (sb + 112) (by omega) (by simp only [CdivMod, SdivHdr, InRange, hL24] at htb_hdr ⊢; rintro (h|h|h|h|h|h) <;> first | (rcases htb_hdr with h1|h1 <;> omega) | omega),
        show rdW c10 (sb + 112) = rdW b3 (sb + 112) by simp [rdW, MachineState.getMem, hmc10_s], h112_b3]
  -- 1708..1718: bi_copy(&f_arr[j], T_Q, L) -> f_arr[j] = cdiv rhs d_{j+1}
  obtain ⟨e1, re1, hpce1, hme1, hx5_e1, hre1⟩ := step_ld_ex (regions := regions) (s := cd) (idx := 1708) (addr := sb + 112) (by omega) hpccd dec_1708 (by rw [(hcs_cd .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx28_e2, hre2⟩ := step_alu_ex (regions := regions) (s := e1) (idx := 1709) (rd := .x28) (val := 4#64) (by omega) hpce1 dec_1709 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hx28_e3, hre3⟩ := step_alu_ex (regions := regions) (s := e2) (idx := 1710) (rd := .x28) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 k) (by omega) hpce2 dec_1710 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_e2, (hre2 .x8 (by decide)).trans ((hre1 .x8 (by decide)).trans ((hcs_cd .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1))]) (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx28_e4, hre4⟩ := step_alu_ex (regions := regions) (s := e3) (idx := 1711) (rd := .x28) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) (by omega) hpce3 dec_1711 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_e3, (hre3 .x5 (by decide)).trans ((hre2 .x5 (by decide)).trans (hx5_e1.trans h112_cd))]) (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx28_e5, hre5⟩ := step_alu_ex (regions := regions) (s := e4) (idx := 1712) (rd := .x28) (val := (BitVec.ofNat 64 4 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) * BitVec.ofNat 64 (8 * L)) (by omega) hpce4 dec_1712 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_e4, (hre4 .x18 (by decide)).trans ((hre3 .x18 (by decide)).trans ((hre2 .x18 (by decide)).trans ((hre1 .x18 (by decide)).trans ((hcs_cd .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1))))]) (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx10_e6, hre6⟩ := step_alu_ex (regions := regions) (s := e5) (idx := 1713) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 4 j)) (by omega) hpce5 dec_1713 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre5 .x23 (by decide)).trans ((hre4 .x23 (by decide)).trans ((hre3 .x23 (by decide)).trans ((hre2 .x23 (by decide)).trans ((hre1 .x23 (by decide)).trans ((hcs_cd .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1))))), hx28_e5, bv64_eAddr_eq]) (by decide)
  have hcs_e6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → e6.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hre6 r hn.2.1).trans ((hre5 r hn.2.2).trans ((hre4 r hn.2.2).trans ((hre3 r hn.2.2).trans ((hre2 r hn.2.2).trans ((hre1 r hn.1).trans (hcs_cd r hr h1))))))
  obtain ⟨e7, re7, hpce7, hme7, hx11_e7, hre7⟩ := step_alu_ex (regions := regions) (s := e6) (idx := 1714) (rd := .x11) (val := 4#64) (by omega) hpce6 dec_1714 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨e8, re8, hpce8, hme8, hx11_e8, hre8⟩ := step_alu_ex (regions := regions) (s := e7) (idx := 1715) (rd := .x11) (val := BitVec.ofNat 64 (4 * (8 * L))) (by omega) hpce7 dec_1715 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_e7, (hre7 .x18 (by decide)).trans ((hcs_e6 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1), show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨e9, re9, hpce9, hme9, hx11_e9, hre9⟩ := step_alu_ex (regions := regions) (s := e8) (idx := 1716) (rd := .x11) (val := BitVec.ofNat 64 (tb + 4 * (8 * L))) (by omega) hpce8 dec_1716 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre8 .x22 (by decide)).trans ((hre7 .x22 (by decide)).trans ((hcs_e6 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)), hx11_e8, bv64_add]) (by decide)
  obtain ⟨e10, re10, hpce10, hme10, hx12_e10, hre10⟩ := step_alu_ex (regions := regions) (s := e9) (idx := 1717) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpce9 dec_1717 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre9 .x9 (by decide)).trans ((hre8 .x9 (by decide)).trans ((hre7 .x9 (by decide)).trans ((hcs_e6 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨e11, re11, hpce11, hme11, hx1_e11, hre11⟩ := step_jal_ex (regions := regions) (s := e10) (idx := 1718) (target := lbl_bi_copy) (by omega) hpce10 dec_1718 (pc_jal_bwd (off := 2090676) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hme11_cd : e11.mem = cd.mem := hme11.trans (hme10.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))))))
  obtain ⟨fjSt, rfj, hpcfj, hregfj, hmemfj, _, hSfj⟩ :=
    run_bi_copy (eAddr_buf ctx.he (show 4 * k + j < 5 * k + 1 by omega)) h_tq_L.toRead
      (Or.inr (eAddr_disj_slot ctx.he_tb (show 4 * k + j < 5 * k + 1 by omega) (slot := 4) (w := 8) (by decide))) (by omega) (by omega) hpce11 hx1_e11
      ((hre11 .x10 (by decide)).trans ((hre10 .x10 (by decide)).trans ((hre9 .x10 (by decide)).trans ((hre8 .x10 (by decide)).trans ((hre7 .x10 (by decide)).trans hx10_e6)))))
      ((hre11 .x11 (by decide)).trans ((hre10 .x11 (by decide)).trans hx11_e9))
      ((hre11 .x12 (by decide)).trans hx12_e10)
  have hcs_fj : ∀ r, IsCalleeSaved r → r ≠ .x1 → fjSt.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregfj r hn.1).trans ((hre11 r h1).trans ((hre10 r hn.2.2).trans ((hre9 r hn.2.1).trans ((hre8 r hn.2.1).trans ((hre7 r hn.2.1).trans (hcs_e6 r hr h1))))))
  have hFJ_val : readE fjSt eBase k L 4 j = cdiv rhs (bD G (j + 1)) := by
    unfold readE
    rw [hSfj, show getS e11 (tb + 4 * (8 * L)) L = getS cd (tb + 4 * (8 * L)) L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hme11_cd], hfj_L]
  have h112_fj : rdW fjSt (sb + 112) = BitVec.ofNat 64 j := by
    have hdisj := eAddr_disj_hdr ctx.he_hdr (show 4 * k + j < 5 * k + 1 by omega)
    rw [hmemfj.rdW_eq (by omega) (hdisj.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        show rdW e11 (sb + 112) = rdW cd (sb + 112) by simp [rdW, MachineState.getMem, hme11_cd], h112_cd]
  have hmem_fj_s : MemExcept b3 fjSt (EnumTry2Mod eBase k L sb tb j) := by
    let P := EnumTry2Mod eBase k L sb tb j
    have h1 : MemExcept b3 cd P := (MemExcept.of_mem_eq hmc10_s _).trans (hmemcd.mono fun a ha =>
      (cdivMod_to_enumTmpNoBest hLpos ha).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h)))
    have h2 : MemExcept cd fjSt P := (MemExcept.of_mem_eq hme11_cd _).trans (MemExcept.of_memOnlyIn hmemfj fun a h1 h2 => Or.inl ⟨h1, h2⟩)
    exact h1.trans h2
  -- 1719..1730: bi_cmp_s(&f_arr[j], T_ZERO, L) -> 1#64, BGE 1730 NOT taken
  obtain ⟨g1, rg1, hpcg1, hmg1, hx5_g1, hrg1⟩ := step_ld_ex (regions := regions) (s := fjSt) (idx := 1719) (addr := sb + 112) (by omega) hpcfj dec_1719 (by rw [(hcs_fj .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
  obtain ⟨g2, rg2, hpcg2, hmg2, hx28_g2, hrg2⟩ := step_alu_ex (regions := regions) (s := g1) (idx := 1720) (rd := .x28) (val := 4#64) (by omega) hpcg1 dec_1720 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨g3, rg3, hpcg3, hmg3, hx28_g3, hrg3⟩ := step_alu_ex (regions := regions) (s := g2) (idx := 1721) (rd := .x28) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 k) (by omega) hpcg2 dec_1721 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_g2, (hrg2 .x8 (by decide)).trans ((hrg1 .x8 (by decide)).trans ((hcs_fj .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1))]) (by decide)
  obtain ⟨g4, rg4, hpcg4, hmg4, hx28_g4, hrg4⟩ := step_alu_ex (regions := regions) (s := g3) (idx := 1722) (rd := .x28) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) (by omega) hpcg3 dec_1722 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_g3, (hrg3 .x5 (by decide)).trans ((hrg2 .x5 (by decide)).trans (hx5_g1.trans h112_fj))]) (by decide)
  obtain ⟨g5, rg5, hpcg5, hmg5, hx28_g5, hrg5⟩ := step_alu_ex (regions := regions) (s := g4) (idx := 1723) (rd := .x28) (val := (BitVec.ofNat 64 4 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) * BitVec.ofNat 64 (8 * L)) (by omega) hpcg4 dec_1723 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_g4, (hrg4 .x18 (by decide)).trans ((hrg3 .x18 (by decide)).trans ((hrg2 .x18 (by decide)).trans ((hrg1 .x18 (by decide)).trans ((hcs_fj .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1))))]) (by decide)
  obtain ⟨g6, rg6, hpcg6, hmg6, hx10_g6, hrg6⟩ := step_alu_ex (regions := regions) (s := g5) (idx := 1724) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 4 j)) (by omega) hpcg5 dec_1724 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrg5 .x23 (by decide)).trans ((hrg4 .x23 (by decide)).trans ((hrg3 .x23 (by decide)).trans ((hrg2 .x23 (by decide)).trans ((hrg1 .x23 (by decide)).trans ((hcs_fj .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1))))), hx28_g5, bv64_eAddr_eq]) (by decide)
  have hcs_g6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → g6.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrg6 r hn.2.1).trans ((hrg5 r hn.2.2).trans ((hrg4 r hn.2.2).trans ((hrg3 r hn.2.2).trans ((hrg2 r hn.2.2).trans ((hrg1 r hn.1).trans (hcs_fj r hr h1))))))
  obtain ⟨g7, rg7, hpcg7, hmg7, hx11_g7, hrg7⟩ := step_alu_ex (regions := regions) (s := g6) (idx := 1725) (rd := .x11) (val := 28#64) (by omega) hpcg6 dec_1725 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨g8, rg8, hpcg8, hmg8, hx11_g8, hrg8⟩ := step_alu_ex (regions := regions) (s := g7) (idx := 1726) (rd := .x11) (val := BitVec.ofNat 64 (28 * (8 * L))) (by omega) hpcg7 dec_1726 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_g7, (hrg7 .x18 (by decide)).trans ((hcs_g6 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1), show (28#64 : BitVec 64) = BitVec.ofNat 64 28 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨g9, rg9, hpcg9, hmg9, hx11_g9, hrg9⟩ := step_alu_ex (regions := regions) (s := g8) (idx := 1727) (rd := .x11) (val := BitVec.ofNat 64 (tb + 28 * (8 * L))) (by omega) hpcg8 dec_1727 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrg8 .x22 (by decide)).trans ((hrg7 .x22 (by decide)).trans ((hcs_g6 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)), hx11_g8, bv64_add]) (by decide)
  obtain ⟨g10, rg10, hpcg10, hmg10, hx12_g10, hrg10⟩ := step_alu_ex (regions := regions) (s := g9) (idx := 1728) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcg9 dec_1728 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrg9 .x9 (by decide)).trans ((hrg8 .x9 (by decide)).trans ((hrg7 .x9 (by decide)).trans ((hcs_g6 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨g11, rg11, hpcg11, hmg11, hx1_g11, hrg11⟩ := step_jal_ex (regions := regions) (s := g10) (idx := 1729) (target := lbl_bi_cmp_s) (by omega) hpcg10 dec_1729 (pc_jal_bwd (off := 2090960) (by decide) (by decide) (by omega) (by simp [lbl_bi_cmp_s])) (by decide)
  have hmg11_fj : g11.mem = fjSt.mem := hmg11.trans (hmg10.trans (hmg9.trans (hmg8.trans (hmg7.trans (hmg6.trans (hmg5.trans (hmg4.trans (hmg3.trans (hmg2.trans hmg1)))))))))
  obtain ⟨cm2, rcm2, hpccm2, hmcm2, hregcm2, hx10_cm2⟩ :=
    run_bi_cmp_s (eAddr_buf ctx.he (show 4 * k + j < 5 * k + 1 by omega)).toRead h_tz_L (by omega) (by omega) (by omega) hpcg11 hx1_g11
      ((hrg11 .x10 (by decide)).trans ((hrg10 .x10 (by decide)).trans ((hrg9 .x10 (by decide)).trans ((hrg8 .x10 (by decide)).trans ((hrg7 .x10 (by decide)).trans hx10_g6)))))
      ((hrg11 .x11 (by decide)).trans ((hrg10 .x11 (by decide)).trans hx11_g9))
      ((hrg11 .x12 (by decide)).trans hx12_g10)
  have hcm2_1 : cm2.getReg .x10 = 1#64 := by
    have htz_g11 : getS g11 (tb + 28 * (8 * L)) L = 0 := by
      rw [show getS g11 (tb + 28 * (8 * L)) L = getS b3 (tb + 28 * (8 * L)) L from getS_congr fun l hl => by
        let a := tb + 28 * (8 * L) + 8 * l
        change rdW g11 a = rdW b3 a
        rw [show rdW g11 a = rdW fjSt a by simp [rdW, MachineState.getMem, hmg11_fj]]
        exact hmem_fj_s a (by omega) (fun h => not_enumMod_tzero ctx.he_tb ctx.htb_hdr (by omega : l < 2 * L) (enumSubMod_to_enumMod hj (enumSubModNoBest_to_enumSubMod (enumTry2Mod_to_enumSubModNoBest h)))),
        hinv.2.2.2.2.2.2.2.2.2.2.1]
    rw [hx10_cm2, show getS g11 (eAddr eBase k L 4 j) L = readE fjSt eBase k L 4 j from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmg11_fj],
        hFJ_val, htz_g11, ite_eq_right (by omega), ite_eq_left hfj_pos]
  obtain ⟨g12, rg12, hpcg12, hmg12, hrg12⟩ := step_br_ex (regions := regions) (s := cm2) (idx := 1730) (target := 1731) (by omega) hpccm2 dec_1730 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [getReg_x0, hcm2_1]; simp only [show (0#64).slt 1#64 = true by decide, not_true_eq_false, ite_false, hpccm2]; exact congrArg cm2.setPC (pc_add4 1730))
  have hmg12_fj : g12.mem = fjSt.mem := hmg12.trans (hmcm2.trans hmg11_fj)
  have hcs_g12 : ∀ r, IsCalleeSaved r → r ≠ .x1 → g12.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrg12 r).trans ((hregcm2 r hn.1 (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans ((hrg11 r h1).trans ((hrg10 r hn.2.2).trans ((hrg9 r hn.2.1).trans ((hrg8 r hn.2.1).trans ((hrg7 r hn.2.1).trans (hcs_g6 r hr h1)))))))
  -- 1731..1736: sb+112 := j-1; sb+240 := 1; j 1270
  have h21_g12 := (hcs_g12 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1
  obtain ⟨p1, rp1, hpcp1, hmp1, hx5_p1, hrp1⟩ := step_ld_ex (regions := regions) (s := g12) (idx := 1731) (addr := sb + 112) (by omega) hpcg12 dec_1731 (by rw [h21_g12, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
  obtain ⟨p2, rp2, hpcp2, hmp2, hx5_p2, hrp2⟩ := step_alu_ex (regions := regions) (s := p1) (idx := 1732) (rd := .x5) (val := BitVec.ofNat 64 (j - 1)) (by omega) hpcp1 dec_1732 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_p1, show rdW g12 (sb + 112) = rdW fjSt (sb + 112) by simp [rdW, MachineState.getMem, hmg12_fj], h112_fj, bv64_add_4095_en hj1 (by omega)]) (by decide)
  obtain ⟨p3, rp3, hpcp3, hwrp3, hfrp3, hrp3⟩ := step_sd_ex (regions := regions) (s := p2) (idx := 1733) (addr := sb + 112) (by omega) hpcp2 dec_1733 (by rw [(hrp2 .x21 (by decide)).trans ((hrp1 .x21 (by decide)).trans h21_g12), show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112w.1 h112w.2.1 h112w.2.2
  obtain ⟨p4, rp4, hpcp4, hmp4, hx5_p4, hrp4⟩ := step_alu_ex (regions := regions) (s := p3) (idx := 1734) (rd := .x5) (val := 1#64) (by omega) hpcp3 dec_1734 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
  obtain ⟨p5, rp5, hpcp5, hwrp5, hfrp5, hrp5⟩ := step_sd_ex (regions := regions) (s := p4) (idx := 1735) (addr := sb + 240) (by omega) hpcp4 dec_1735 (by rw [(hrp4 .x21 (by decide)).trans ((hrp3 .x21).trans ((hrp2 .x21 (by decide)).trans ((hrp1 .x21 (by decide)).trans h21_g12))), show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (off := 240) (by decide)]) h240w.1 h240w.2.1 h240w.2.2
  obtain ⟨sf, rj, hpcf, hmj, hrj⟩ := step_j_ex (regions := regions) (s := p5) (idx := 1736) (target := 1270) (by omega) hpcp5 dec_1736 (pc_jal_bwd (off := 2095288) (by decide) (by decide) (by omega) (by decide))
  have hcs_sf : ∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = b3.getReg r := fun r hr h1 => by
    have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrj r).trans ((hrp5 r).trans ((hrp4 r h5).trans ((hrp3 r).trans ((hrp2 r h5).trans ((hrp1 r h5).trans (hcs_g12 r hr h1))))))
  have hmem_sf_fj : MemExcept fjSt sf (EnumTry2Mod eBase k L sb tb j) := fun a ha hn => by
    have hne112 : a ≠ sb + 112 := fun heq => hn (by simp [EnumTry2Mod, EnumHdr, heq])
    have hne240 : a ≠ sb + 240 := fun heq => hn (by simp [EnumTry2Mod, EnumHdr, heq])
    rw [show rdW sf a = rdW p5 a by simp [rdW, MachineState.getMem, hmj], hfrp5 a ha hne240,
        show rdW p4 a = rdW p3 a by simp [rdW, MachineState.getMem, hmp4], hfrp3 a ha hne112]
    simp [rdW, MachineState.getMem, hmp2, hmp1, hmg12_fj]
  have hFJ_sf : readE sf eBase k L 4 j = cdiv rhs (bD G (j + 1)) := by
    have hle := eAddr_le_end (eBase := eBase) (L := L) (show 4 * k + j < 5 * k + 1 by omega)
    have hdisj := eAddr_disj_hdr ctx.he_hdr (show 4 * k + j < 5 * k + 1 by omega)
    unfold readE
    rw [show getS sf (eAddr eBase k L 4 j) L = getS fjSt (eAddr eBase k L 4 j) L from getS_congr fun l hl => by
      let a := eAddr eBase k L 4 j + 8 * l
      change rdW sf a = rdW fjSt a
      rw [show rdW sf a = rdW p5 a by simp [rdW, MachineState.getMem, hmj], hfrp5 a (by omega) (by omega),
          show rdW p4 a = rdW p3 a by simp [rdW, MachineState.getMem, hmp4], hfrp3 a (by omega) (by omega)]
      simp [rdW, MachineState.getMem, hmp2, hmp1, hmg12_fj]]
    exact hFJ_val
  have r_cd_s := (GuardedRunsLe.of_exact (((((((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7).thenDo rc8).thenDo rc9).thenDo rc10)).thenDo rcd
  have r_fj_s := (r_cd_s.thenDo ((GuardedRunsLe.of_exact ((((((((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo re9).thenDo re10).thenDo re11)).thenDo rfj)).thenDo
    (((GuardedRunsLe.of_exact ((((((((((rg1.thenDo rg2).thenDo rg3).thenDo rg4).thenDo rg5).thenDo rg6).thenDo rg7).thenDo rg8).thenDo rg9).thenDo rg10).thenDo rg11)).thenDo rcm2).thenDo
      (GuardedRunsLe.of_exact ((((((rg12.thenDo rp1).thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5).thenDo rj)))
  exact ⟨sf, r_fj_s.mono (by unfold cEnTry2b; omega) (by simp only [instructionCycles]; unfold cEnTry2b; omega),
    hcs_sf, hmem_fj_s.trans hmem_sf_fj, hpcf,
    by rw [show rdW sf (sb + 112) = rdW p5 (sb + 112) by simp [rdW, MachineState.getMem, hmj], hfrp5 (sb + 112) (by omega) (by omega), show rdW p4 (sb + 112) = rdW p3 (sb + 112) by simp [rdW, MachineState.getMem, hmp4], hwrp3, hx5_p2],
    by rw [show rdW sf (sb + 240) = rdW p5 (sb + 240) by simp [rdW, MachineState.getMem, hmj], hwrp5, hx5_p4],
    hFJ_sf, by rw [hFJ_sf]; exact hfj_pos, by rw [hFJ_sf]; exact hfj_ub⟩

/-- Second half of `en_try` (1654..1736): prunes to `1534`, enters leaf `1737` (`j = 0`), or descends to `1270` (`j - 1`). -/
theorem en_try_part2 {regions : MemoryRegions} {bBase mBase eBase k L sb tb j : Nat}
    {B : Fin k → Fin k → Int} (ctx : EnumCtx regions bBase mBase eBase k L sb tb B)
    (hj : j < k) (hj16 : j < 16) {s : State} {num best0 : Int}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1654))
    (hinv : EnumInv ctx s)
    (h112 : rdW s (sb + 112) = BitVec.ofNat 64 j)
    (hDM : getS s (tb + 31 * (8 * L)) L = bD (gramMat B) j)
    (hDM1 : getS s (tb + 32 * (8 * L)) L = bD (gramMat B) (j + 1))
    (hNUM : getS s (tb + 17 * (8 * L)) L = num)
    (hnum_bnd : |num| < 2 ^ 878)
    (hbest0_ub : best0 ≤ 2 ^ 51)
    (hf_pos : 0 < readE s eBase k L 4 (j + 1))
    (hf_ub : readE s eBase k L 4 (j + 1) ≤ best0 * bD (gramMat B) (j + 1)) :
    let G := gramMat B
    let fjp1 := readE s eBase k L 4 (j + 1)
    let rhs := fjp1 * bD G j - num ^ 2
    ∃ sf : State,
      GuardedRunsLe regions s sf (cEnTry2 L) (cEnTry2 L) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (EnumTry2Mod eBase k L sb tb j) ∧
      (if rhs ≤ 0 then
          sf.pc = BitVec.ofNat 64 (4096 + 4 * 1534) ∧
          rdW sf (sb + 112) = BitVec.ofNat 64 j
       else if j = 0 then
          sf.pc = BitVec.ofNat 64 (4096 + 4 * 1737) ∧
          rdW sf (sb + 112) = BitVec.ofNat 64 j
       else
          sf.pc = BitVec.ofNat 64 (4096 + 4 * 1270) ∧
          rdW sf (sb + 112) = BitVec.ofNat 64 (j - 1) ∧
          rdW sf (sb + 240) = 1#64 ∧
          readE sf eBase k L 4 j = cdiv rhs (bD G (j + 1)) ∧
          0 < readE sf eBase k L 4 j ∧
          readE sf eBase k L 4 j ≤ best0 * bD G j) := by
  let G := gramMat B
  let fjp1 := readE s eBase k L 4 (j + 1)
  let rhs := fjp1 * bD G j - num ^ 2
  obtain ⟨b3, ra, hreg3, hmem3, hbr3⟩ :=
    en_try_part2a ctx hj hj16 hpc hinv h112 hDM hDM1 hNUM hnum_bnd hbest0_ub hf_pos hf_ub
  by_cases hrhs_le : rhs ≤ 0
  · rw [ite_eq_left hrhs_le] at hbr3
    exact ⟨b3, ra.mono (by unfold cEnTry2; omega) (by unfold cEnTry2; omega), hreg3, hmem3,
      by rw [ite_eq_left hrhs_le]; exact hbr3⟩
  · by_cases hj0 : j = 0
    · rw [ite_eq_right hrhs_le, ite_eq_left hj0] at hbr3
      exact ⟨b3, ra.mono (by unfold cEnTry2; omega) (by unfold cEnTry2; omega), hreg3, hmem3,
        by rw [ite_eq_right hrhs_le, ite_eq_left hj0]; exact hbr3⟩
    · rw [ite_eq_right hrhs_le, ite_eq_right hj0] at hbr3
      have hinv3 : EnumInv ctx b3 := enumInv_preserve hinv hreg3
        (hmem3.mono fun _ h => enumSubMod_to_enumMod hj (enumSubModNoBest_to_enumSubMod (enumTry2Mod_to_enumSubModNoBest h)))
      have hfj_ub : cdiv rhs (bD G (j + 1)) ≤ best0 * bD G j :=
        enum_f_le_best (bD_gram_pos B ctx.hdet (by omega)) (bD_gram_pos B ctx.hdet (by omega)) hf_ub
      obtain ⟨sf, rb, hregf, hmemf, hpcf, h112f, h240f, hfjf, hfjpos, hfjle⟩ :=
        en_try_part2b ctx hj hj16 (by omega) hbr3.1 hinv3 hbr3.2.1 hbr3.2.2.1 hbr3.2.2.2.1
          (lt_of_not_ge hrhs_le) hbr3.2.2.2.2 hbest0_ub hfj_ub
      exact ⟨sf, (ra.thenDo rb).mono (by unfold cEnTry2; omega) (by unfold cEnTry2; omega),
        fun r hr h1 => (hregf r hr h1).trans (hreg3 r hr h1), hmem3.trans hmemf,
        by rw [ite_eq_right hrhs_le, ite_eq_right hj0]; exact ⟨hpcf, h112f, h240f, hfjf, hfjpos, hfjle⟩⟩

-- =====================================================================
-- 6. Recursive DFS subtree with exact ellipsoid cycle bound (1270..1893 -> 1270)
-- =====================================================================

private theorem ellipPoly_nonneg (fresh tryLeaf tryInt tailUp j : Nat) (u : ℝ) :
    0 ≤ ellipPoly fresh tryLeaf tryInt tailUp j u := by
  unfold ellipPoly
  exact Finset.sum_nonneg fun m _ =>
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) m)

private theorem enum_ellip_u_pos {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk1 : 1 ≤ k) {j : Nat} (hj : j < k) {x0 : Fin k → Int} {fjp1 : Int}
    (hf_pos : 0 < fjp1)
    (hf_tail : (fjp1 : ℚ) ≤ ((bD (gramMat B) 1 : ℚ) - enumTailSum B x0 (j + 1)) * (bD (gramMat B) (j + 1) : ℚ)) :
    (0 : ℝ) < ((bD (gramMat B) 1 : ℝ) - (enumTailSum B x0 (j + 1) : ℝ)) / (bD (gramMat B) 1 : ℝ) := by
  have hd1 : (0 : ℚ) < (bD (gramMat B) 1 : ℚ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hd_jp1 : (0 : ℚ) < (bD (gramMat B) (j + 1) : ℚ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hfQ : (0 : ℚ) < (fjp1 : ℚ) := by exact_mod_cast hf_pos
  have hdiffQ : (0 : ℚ) < (bD (gramMat B) 1 : ℚ) - enumTailSum B x0 (j + 1) := by
    nlinarith
  have hdiffR : (0 : ℝ) < (bD (gramMat B) 1 : ℝ) - (enumTailSum B x0 (j + 1) : ℝ) := by
    exact_mod_cast hdiffQ
  have hd1R : (0 : ℝ) < (bD (gramMat B) 1 : ℝ) := by exact_mod_cast hd1
  exact div_pos hdiffR hd1R

private theorem enum_ellip_a_le {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk28 : k ≤ 28) {j : Nat} (hj : j < k) (hj16 : j < 16)
    (hred : ∀ a b, 1 ≤ a → a < k → b < a →
      2 * |minorB (gramMat B) b a b| ≤ bD (gramMat B) (b + 1))
    (hlov : ∀ a, 1 ≤ a → a < k →
      (99 : Int) * bD (gramMat B) a ^ 2 - (100 : Int) * minorB (gramMat B) (a - 1) a (a - 1) ^ 2 ≤
        (100 : Int) * (bD (gramMat B) (a + 1) * bD (gramMat B) (a - 1))) :
    Real.sqrt (((bD (gramMat B) 1 : ℝ) * (bD (gramMat B) j : ℝ)) / (bD (gramMat B) (j + 1) : ℝ)) ≤
      (alphaSqrtNum j : ℝ) / 1000 := by
  let G := gramMat B
  have hd_jQ : (0 : ℚ) < (bD G j : ℚ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hd_jp1Q : (0 : ℚ) < (bD G (j + 1) : ℚ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hbest0_gs : (bD G 1 : ℚ) = gsSqQ B 0 (by omega) := by
    rw [gsSqQ_eq_bD_div B hdet (by omega : 0 < k), bD_zero]; simp [G]
  have hchain : gsSqQ B 0 (by omega) ≤ ((50 : ℚ) / 37) ^ j * gsSqQ B j hj := by
    have hr := gsSqQ_ratio_99 B hdet (Nat.zero_le j) hj
      (fun a ha haj => by have := hred a (a - 1) ha (by omega) (by omega); rwa [show a - 1 + 1 = a by omega] at this)
      (fun a ha haj => hlov a ha (by omega))
    simpa using hr
  have hratioQ : (bD G 1 : ℚ) * (bD G j : ℚ) / (bD G (j + 1) : ℚ) ≤ ((50 : ℚ) / 37) ^ j := by
    have h1 : (bD G 1 : ℚ) ≤ ((50 : ℚ) / 37) ^ j * gsSqQ B j hj := hbest0_gs.le.trans hchain
    rw [gsSqQ_eq_bD_div B hdet hj] at h1
    have h2 : (bD G 1 : ℚ) * (bD G j : ℚ) ≤ ((50 : ℚ) / 37) ^ j * (bD G (j + 1) : ℚ) := by
      have := mul_le_mul_of_nonneg_right h1 hd_jQ.le
      have hcancel : (bD G (j + 1) : ℚ) / (bD G j : ℚ) * (bD G j : ℚ) = (bD G (j + 1) : ℚ) :=
        div_mul_cancel₀ _ hd_jQ.ne'
      rwa [mul_assoc, hcancel] at this
    exact (div_le_iff₀ hd_jp1Q).mpr h2
  have hratioR : ((bD G 1 : ℝ) * (bD G j : ℝ)) / (bD G (j + 1) : ℝ) ≤ ((50 : ℝ) / 37) ^ j := by
    have h : (((bD G 1 : ℚ) * (bD G j : ℚ) / (bD G (j + 1) : ℚ) : ℚ) : ℝ) ≤ ((((50 : ℚ) / 37) ^ j : ℚ) : ℝ) :=
      Rat.cast_le.mpr hratioQ
    simpa using h
  exact (Real.sqrt_le_sqrt hratioR).trans (sqrt_alpha_pow_le hj16)

private theorem enum_ellip_mem_le {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk1 : 1 ≤ k) {j : Nat} (hj : j < k) {x0 : Fin k → Int} {fjp1 : Int}
    (hf_pos : 0 < fjp1)
    (hf_tail : (fjp1 : ℚ) ≤ ((bD (gramMat B) 1 : ℚ) - enumTailSum B x0 (j + 1)) * (bD (gramMat B) (j + 1) : ℚ))
    {t : Int}
    (ht_lo : cdiv (-enumSj (gramMat B) x0 j hj - (Nat.sqrt (fjp1 * bD (gramMat B) j - 1).toNat : Int))
      (bD (gramMat B) (j + 1)) ≤ t)
    (ht_hi : t ≤ (-enumSj (gramMat B) x0 j hj + (Nat.sqrt (fjp1 * bD (gramMat B) j - 1).toNat : Int)) /
      bD (gramMat B) (j + 1)) :
    let G := gramMat B
    let c : ℝ := -(enumSj G x0 j hj : ℝ) / (bD G (j + 1) : ℝ)
    let a : ℝ := Real.sqrt (((bD G 1 : ℝ) * (bD G j : ℝ)) / (bD G (j + 1) : ℝ))
    let u : ℝ := ((bD G 1 : ℝ) - (enumTailSum B x0 (j + 1) : ℝ)) / (bD G 1 : ℝ)
    ((t : ℝ) - c) ^ 2 / a ^ 2 ≤ u := by
  intro G c a u
  let d_j := bD G j
  let d_jp1 := bD G (j + 1)
  let sj := enumSj G x0 j hj
  let rad : Int := (Nat.sqrt (fjp1 * d_j - 1).toNat : Int)
  have hd1 : 0 < bD G 1 := bD_gram_pos B hdet (by omega)
  have hd_j : 0 < d_j := bD_gram_pos B hdet (by omega)
  have hd_jp1 : 0 < d_jp1 := bD_gram_pos B hdet (by omega)
  have h1 : -sj - rad ≤ t * d_jp1 :=
    (le_cdiv_mul (a := -sj - rad) hd_jp1).trans (mul_le_mul_of_nonneg_right ht_lo hd_jp1.le)
  have h2 : t * d_jp1 ≤ -sj + rad := by
    have hdiv := Int.mul_ediv_add_emod (-sj + rad) d_jp1
    have hmod_nn := Int.emod_nonneg (-sj + rad) hd_jp1.ne'
    have hmul : t * d_jp1 ≤ ((-sj + rad) / d_jp1) * d_jp1 := mul_le_mul_of_nonneg_right ht_hi hd_jp1.le
    linarith
  have hrad_nn : 0 ≤ rad := Int.natCast_nonneg _
  have habs_le : |t * d_jp1 + sj| ≤ rad := by rw [abs_le]; constructor <;> omega
  have hsq_rad : (t * d_jp1 + sj) ^ 2 ≤ rad ^ 2 := by
    rw [← sq_abs (t * d_jp1 + sj)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  have hrad_sq_le : rad ^ 2 ≤ fjp1 * d_j := by
    have hnat : (Nat.sqrt (fjp1 * d_j - 1).toNat) ^ 2 ≤ (fjp1 * d_j - 1).toNat := by
      simpa [sq] using Nat.sqrt_le (fjp1 * d_j - 1).toNat
    have hint : rad ^ 2 ≤ ((fjp1 * d_j - 1).toNat : Int) := by dsimp only [rad]; exact_mod_cast hnat
    have hpos_prod : 1 ≤ fjp1 * d_j := by nlinarith
    rw [Int.toNat_of_nonneg (by omega)] at hint
    omega
  have hnum_le_Q : ((t * d_jp1 + sj : Int) : ℚ) ^ 2 ≤
      ((bD G 1 : ℚ) - enumTailSum B x0 (j + 1)) * (d_jp1 : ℚ) * (d_j : ℚ) := by
    have hZ : ((t * d_jp1 + sj : Int) : ℚ) ^ 2 ≤ (fjp1 : ℚ) * (d_j : ℚ) := by
      exact_mod_cast hsq_rad.trans hrad_sq_le
    exact hZ.trans (mul_le_mul_of_nonneg_right hf_tail (by exact_mod_cast hd_j.le))
  have hnum_le_R : ((t : ℝ) * (d_jp1 : ℝ) + (sj : ℝ)) ^ 2 ≤
      ((bD G 1 : ℝ) - (enumTailSum B x0 (j + 1) : ℝ)) * (d_jp1 : ℝ) * (d_j : ℝ) := by
    exact_mod_cast hnum_le_Q
  have hd1R : (0 : ℝ) < (bD G 1 : ℝ) := by exact_mod_cast hd1
  have hd_jR : (0 : ℝ) < (d_j : ℝ) := by exact_mod_cast hd_j
  have hd_jp1R : (0 : ℝ) < (d_jp1 : ℝ) := by exact_mod_cast hd_jp1
  have ha_sq : a ^ 2 = ((bD G 1 : ℝ) * (d_j : ℝ)) / (d_jp1 : ℝ) :=
    Real.sq_sqrt (by positivity)
  have htc : ((t : ℝ) - c) ^ 2 / a ^ 2 =
      ((t : ℝ) * (d_jp1 : ℝ) + (sj : ℝ)) ^ 2 / ((bD G 1 : ℝ) * (d_j : ℝ) * (d_jp1 : ℝ)) := by
    rw [ha_sq]
    have h1 : (bD G 1 : ℝ) ≠ 0 := hd1R.ne'
    have h2 : (bD G j : ℝ) ≠ 0 := hd_jR.ne'
    have h3 : (bD G (j + 1) : ℝ) ≠ 0 := hd_jp1R.ne'
    dsimp only [c, d_j, d_jp1, sj]
    field_simp [h1, h2, h3]
    ring
  rw [htc]
  have hden_pos : (0 : ℝ) < (bD G 1 : ℝ) * (d_j : ℝ) * (d_jp1 : ℝ) := by positivity
  rw [div_le_iff₀ hden_pos]
  dsimp only [u]
  have hrhs_eq : (((bD G 1 : ℝ) - (enumTailSum B x0 (j + 1) : ℝ)) / (bD G 1 : ℝ)) *
      ((bD G 1 : ℝ) * (d_j : ℝ) * (d_jp1 : ℝ)) =
      ((bD G 1 : ℝ) - (enumTailSum B x0 (j + 1) : ℝ)) * (d_jp1 : ℝ) * (d_j : ℝ) := by
    field_simp [hd1R.ne']
  linarith

private theorem enum_ellip_u_step {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk1 : 1 ≤ k) {j : Nat} (hj : j < k) (x0 x1 : Fin k → Int) {cur : Int}
    (hx1_j : x1 ⟨j, hj⟩ = cur) (hx1_tail : ∀ t : Fin k, j < t.val → x1 t = x0 t) :
    let G := gramMat B
    let c : ℝ := -(enumSj G x0 j hj : ℝ) / (bD G (j + 1) : ℝ)
    let a : ℝ := Real.sqrt (((bD G 1 : ℝ) * (bD G j : ℝ)) / (bD G (j + 1) : ℝ))
    let u : ℝ := ((bD G 1 : ℝ) - (enumTailSum B x0 (j + 1) : ℝ)) / (bD G 1 : ℝ)
    ((bD G 1 : ℝ) - (enumTailSum B x1 j : ℝ)) / (bD G 1 : ℝ) = u - ((cur : ℝ) - c) ^ 2 / a ^ 2 := by
  intro G c a u
  have hd1R : (0 : ℝ) < (bD G 1 : ℝ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hd_jR : (0 : ℝ) < (bD G j : ℝ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hd_jp1R : (0 : ℝ) < (bD G (j + 1) : ℝ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have ha_sq : a ^ 2 = ((bD G 1 : ℝ) * (bD G j : ℝ)) / (bD G (j + 1) : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hstepQ : (enumTailSum B x1 j - enumTailSum B x0 (j + 1)) * ((bD G j : ℚ) * (bD G (j + 1) : ℚ)) =
      ((cur * bD G (j + 1) + enumSj G x0 j hj : Int) : ℚ) ^ 2 := by
    have hst := enumTailSum_step B x1 hj
    have hnum := enum_num_sq_eq B hdet x1 hj
    have htail_eq : enumTailSum B x1 (j + 1) = enumTailSum B x0 (j + 1) :=
      enumTailSum_congr_suffix B x0 x1 (j + 1) (fun t ht => hx1_tail t (by omega))
    have hsj_eq : enumSj G x1 j hj = enumSj G x0 j hj := enumSj_congr_suffix G x0 x1 hj hx1_tail
    rw [htail_eq] at hst
    rw [hx1_j, hsj_eq] at hnum
    have hdiff : enumTailSum B x1 j - enumTailSum B x0 (j + 1) =
        gsSqQ B j hj * ((x1 ⟨j, hj⟩ : ℚ) +
          ∑ u ∈ Finset.Ioi (⟨j, hj⟩ : Fin k), (x1 u : ℚ) * gsMuQ B u.val j u.isLt hj) ^ 2 := by
      linarith
    rw [hdiff, hx1_j]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hnum.symm
  have hstepR : ((enumTailSum B x1 j : ℝ) - (enumTailSum B x0 (j + 1) : ℝ)) * ((bD G j : ℝ) * (bD G (j + 1) : ℝ)) =
      ((cur : ℝ) * (bD G (j + 1) : ℝ) + (enumSj G x0 j hj : ℝ)) ^ 2 := by
    exact_mod_cast hstepQ
  rw [ha_sq]; dsimp only [u, c]
  field_simp [hd1R.ne', hd_jR.ne', hd_jp1R.ne']
  nlinarith [hstepR]

/-- Generic inner enumeration loop (`1546..1880`) parameterized by a per-coordinate child cycle bound `childBound : Int → ℝ`. -/
private theorem en_try_loop {regions : MemoryRegions} {bBase mBase eBase k L sb tb j : Nat}
    {B : Fin k → Fin k → Int} (ctx : EnumCtx regions bBase mBase eBase k L sb tb B)
    (hj : j < k) (hj16 : j < 16) {k1 : Nat} {bestSq fjp1 : Int} {x0 : Fin k → Int}
    (childBound : Int → ℝ) (hcb_nn : ∀ t, 0 ≤ childBound t)
    (hf_pos : 0 < fjp1)
    (hf_ub : fjp1 ≤ bD (gramMat B) 1 * bD (gramMat B) (j + 1))
    (hbest_le0 : bestSq ≤ bD (gramMat B) 1)
    (hprev0 : ((bestSq : ℚ) - enumTailSum B x0 (j + 1)) * (bD (gramMat B) (j + 1) : ℚ) ≤ (fjp1 : ℚ))
    (htail0 : ∀ t : Fin k, j < t.val → |x0 t| ≤ 2 ^ (29 + (k - t.val)))
    (hchild : ∀ (t2 : State) (cur curBest : Int),
      let G := gramMat B
      let num := cur * bD G (j + 1) + enumSj G x0 j hj
      let rhs := fjp1 * bD G j - num ^ 2
      0 < rhs →
      (if j = 0 then
          t2.pc = BitVec.ofNat 64 (4096 + 4 * 1737) ∧ rdW t2 (sb + 112) = BitVec.ofNat 64 j
       else
          t2.pc = BitVec.ofNat 64 (4096 + 4 * 1270) ∧
          rdW t2 (sb + 112) = BitVec.ofNat 64 (j - 1) ∧
          rdW t2 (sb + 240) = 1#64 ∧
          readE t2 eBase k L 4 j = cdiv rhs (bD G (j + 1)) ∧
          0 < readE t2 eBase k L 4 j ∧
          readE t2 eBase k L 4 j ≤ bD G 1 * bD G j) →
      EnumInv ctx t2 →
      t2.getReg .x26 = BitVec.ofNat 64 k1 →
      readE t2 eBase k L 0 j = cur →
      readE t2 eBase k L 3 j = (-enumSj G x0 j hj + (Nat.sqrt (fjp1 * bD G j - 1).toNat : Int)) / bD G (j + 1) →
      readE t2 eBase k L 4 (j + 1) = fjp1 →
      (∀ t : Fin k, j < t.val → readXVec t2 eBase k L t = x0 t) →
      |cur| ≤ 2 ^ (29 + (k - j)) →
      getS t2 (tb + 16 * (8 * L)) L = curBest →
      0 < curBest → curBest ≤ bestSq →
      readBestVec t2 eBase k L ≠ 0 →
      qform G (readBestVec t2 eBase k L) = curBest →
      (∀ t : Fin k, |readBestVec t2 eBase k L t| ≤ 2 ^ 57) →
      ∃ (mid : State) (midBest : Int) (cChild : Nat),
        GuardedRunsLe regions t2 mid cChild cChild ∧
        (cChild : ℝ) ≤ childBound cur ∧
        mid.pc = BitVec.ofNat 64 (4096 + 4 * 1534) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → mid.getReg r = t2.getReg r) ∧
        MemExcept t2 mid (EnumSubMod eBase k L sb tb j) ∧
        rdW mid (sb + 112) = BitVec.ofNat 64 j ∧
        readE mid eBase k L 0 j = cur ∧
        readE mid eBase k L 3 j = (-enumSj G x0 j hj + (Nat.sqrt (fjp1 * bD G j - 1).toNat : Int)) / bD G (j + 1) ∧
        readE mid eBase k L 4 (j + 1) = fjp1 ∧
        (∀ t : Fin k, j < t.val → readXVec mid eBase k L t = x0 t) ∧
        getS mid (tb + 16 * (8 * L)) L = midBest ∧
        0 < midBest ∧ midBest ≤ curBest ∧
        readBestVec mid eBase k L ≠ 0 ∧
        qform G (readBestVec mid eBase k L) = midBest ∧
        (∀ t : Fin k, |readBestVec mid eBase k L t| ≤ 2 ^ 57) ∧
        (∀ y : Fin k → Int, y ≠ 0 →
          (∀ t : Fin k, j < t.val → y t = x0 t) → y ⟨j, hj⟩ = cur → midBest ≤ qform G y)) :
    let G := gramMat B
    let sj := enumSj G x0 j hj
    let rad : Int := (Nat.sqrt (fjp1 * bD G j - 1).toNat : Int)
    let lo := cdiv (-sj - rad) (bD G (j + 1))
    let hi := (-sj + rad) / bD G (j + 1)
    ∀ (rem : Nat) (cur : Int) (st : State) (curBest : Int),
      cur + (rem : Int) = hi + 1 →
      lo ≤ cur →
      st.pc = BitVec.ofNat 64 (4096 + 4 * 1546) →
      EnumInv ctx st →
      st.getReg .x26 = BitVec.ofNat 64 k1 →
      rdW st (sb + 112) = BitVec.ofNat 64 j →
      readE st eBase k L 0 j = cur →
      readE st eBase k L 3 j = hi →
      readE st eBase k L 4 (j + 1) = fjp1 →
      (∀ t : Fin k, j < t.val → readXVec st eBase k L t = x0 t) →
      getS st (tb + 16 * (8 * L)) L = curBest →
      0 < curBest → curBest ≤ bestSq →
      readBestVec st eBase k L ≠ 0 →
      qform G (readBestVec st eBase k L) = curBest →
      (∀ t : Fin k, |readBestVec st eBase k L t| ≤ 2 ^ 57) →
      (∀ y : Fin k → Int, y ≠ 0 →
        (∀ t : Fin k, j < t.val → y t = x0 t) → lo ≤ y ⟨j, hj⟩ → y ⟨j, hj⟩ < cur → curBest ≤ qform G y) →
      ∃ (sf : State) (bestSq' : Int) (cLoop : Nat),
        GuardedRunsLe regions st sf cLoop cLoop ∧
        (cLoop : ℝ) ≤
          (∑ t ∈ Finset.Icc cur hi, (((cEnTry1 k L + cEnTry2 L + cEnStep L : Nat) : ℝ) + childBound t)) +
          ((24 + 14 + 10 * L : Nat) : ℝ) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1880) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = st.getReg r) ∧
        MemExcept st sf (EnumSubMod eBase k L sb tb j) ∧
        rdW sf (sb + 112) = BitVec.ofNat 64 j ∧
        getS sf (tb + 16 * (8 * L)) L = bestSq' ∧
        0 < bestSq' ∧ bestSq' ≤ curBest ∧
        readBestVec sf eBase k L ≠ 0 ∧
        qform G (readBestVec sf eBase k L) = bestSq' ∧
        (∀ t : Fin k, |readBestVec sf eBase k L t| ≤ 2 ^ 57) ∧
        (∀ y : Fin k → Int, y ≠ 0 →
          (∀ t : Fin k, j < t.val → y t = x0 t) → lo ≤ y ⟨j, hj⟩ → y ⟨j, hj⟩ ≤ hi → bestSq' ≤ qform G y) := by
  intro G sj rad lo hi rem
  have hL24 := ctx.hL24; have hk1 := ctx.hk1; have hk28 := ctx.hk28
  have he_tb := ctx.he_tb; have he_hdr := ctx.he_hdr; have hm_tb := ctx.hm_tb; have hm_hdr := ctx.hm_hdr; have htb_hdr := ctx.htb_hdr
  have hhe : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by
    have h := ctx.he.lt_pow64; rwa [show 8 * ((5 * k + 1) * L) = (5 * k + 1) * (8 * L) by ring] at h
  have hbest_lt := ctx.h_best.lt_pow64
  have hbest0_ub : bD G 1 ≤ 2 ^ 51 := by
    have h := enum_bD_le B ctx.hdet ctx.hgs (by omega : 1 ≤ k)
    simpa using h
  induction rem with
  | zero =>
    intro cur st curBest hsum hlo_cur hpc hinv hx26_st h112 hxj hhi hf htail hbest hbp hble hbx_ne hbx_qf hbx_bnd hcov
    have hgt : readE st eBase k L 3 j < readE st eBase k L 0 j := by rw [hxj, hhi]; omega
    obtain ⟨sf, rdone, hpcf, hregf, hmf⟩ := en_try_done ctx hj hpc hinv h112 hgt
    have hemp : Finset.Icc cur hi = ∅ := Finset.Icc_eq_empty (by omega)
    refine ⟨sf, curBest, 24 + 14 + 10 * L, rdone.mono (by omega) (by omega),
      by rw [hemp, Finset.sum_empty, zero_add],
      hpcf, hregf, MemExcept.of_mem_eq hmf _,
      by simp [rdW, MachineState.getMem, hmf]; exact h112,
      (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmf]).trans hbest,
      hbp, le_rfl,
      by convert hbx_ne using 1; funext u; exact getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmf],
      by convert hbx_qf using 2; funext u; exact getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmf],
      fun t => by convert hbx_bnd t using 2; exact getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmf],
      fun y hy hmy hylo hyhi => hcov y hy hmy hylo (by omega)⟩
  | succ rem' ih_rem =>
    intro cur st curBest hsum hlo_cur hpc hinv hx26_st h112 hxj hhi hf htail hbest hbp hble hbx_ne hbx_qf hbx_bnd hcov
    have hcur_le_hi : cur ≤ hi := by omega
    have hcur_bnd : |cur| ≤ 2 ^ (29 + (k - j)) :=
      enum_coord_bound B ctx.hdet hk28 hj hj16 ctx.hred ctx.hlov hbest0_ub hf_ub x0
        (fun t ht => (htail0 t ht).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
        (by dsimp only [lo, sj, rad, G] at hlo_cur; exact hlo_cur)
        (by dsimp only [hi, sj, rad, G] at hcur_le_hi; omega)
    have hcur1_bnd : |cur + 1| ≤ 2 ^ (29 + (k - j)) :=
      enum_coord_bound B ctx.hdet hk28 hj hj16 ctx.hred ctx.hlov hbest0_ub hf_ub x0
        (fun t ht => (htail0 t ht).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
        (by dsimp only [lo, sj, rad, G] at hlo_cur; omega)
        (by dsimp only [hi, sj, rad, G] at hcur_le_hi; omega)
    have hcur_le42 : |cur| ≤ 2 ^ 57 := hcur_bnd.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hcur1_lt : |cur + 1| < 2 ^ (64 * L - 1) := by
      have h42 : |cur + 1| ≤ 2 ^ 57 := hcur1_bnd.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      have hlt : (2 : Int) ^ 57 < 2 ^ (64 * L - 1) := by rw [hL24]; exact pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
      exact lt_of_le_of_lt h42 hlt
    have hsj_st : enumSj G (readXVec st eBase k L) j hj = sj := enumSj_congr_suffix G x0 _ hj htail
    -- 1. en_try_part1 (1546..1653 -> 1654)
    obtain ⟨t1, rt1, hpct1, hregt1, hmemt1, h112_t1, hDM_t1, hDM1_t1, hNUM_t1, hnum_bnd⟩ :=
      en_try_part1 ctx hj hj16 hpc hinv h112 (by rw [hxj, hhi]; exact hcur_le_hi) (by rw [hxj]; exact hcur_le42)
        (fun t ht => by rw [htail t ht]; exact htail0 t ht)
    have hinv_t1 : EnumInv ctx t1 := enumInv_preserve hinv hregt1 (hmemt1.mono fun a ha => by
      rcases ha with h|h
      · exact Or.inr (Or.inl (enumTmpNoBest_to_enumTmp h))
      · exact Or.inr (Or.inr h))
    have he_t1 : ∀ bank t, bank * k + t < 5 * k + 1 → readE t1 eBase k L bank t = readE st eBase k L bank t := fun bank t hbi => by
      have hle := eAddr_le_end (eBase := eBase) (L := L) hbi
      exact getS_congr fun l hl => hmemt1 _ (by omega) (not_enumTmpNoBest_e hL24 ctx.he_tb ctx.he_hdr hbi hl)
    have hbest_t1 : getS t1 (tb + 16 * (8 * L)) L = curBest :=
      (getS_congr fun l hl => hmemt1 _ (by omega) (not_enumTmpNoBest_tbest hL24 ctx.htb_hdr hl)).trans hbest
    have hf_t1 : readE t1 eBase k L 4 (j + 1) = fjp1 := (he_t1 4 (j + 1) (by omega)).trans hf
    have hNUM_t1' : getS t1 (tb + 17 * (8 * L)) L = cur * bD G (j + 1) + sj := by
      rwa [hxj, hsj_st] at hNUM_t1
    have hnum_bnd' : |cur * bD G (j + 1) + sj| < 2 ^ 878 := by rwa [hxj, hsj_st] at hnum_bnd
    -- 2. en_try_part2 (1654..1736 -> 1534 | 1737 | 1270)
    obtain ⟨t2, rt2, hregt2, hmemt2, hbr⟩ :=
      en_try_part2 ctx hj hj16 hpct1 hinv_t1 h112_t1 hDM_t1 hDM1_t1 hNUM_t1' hnum_bnd' hbest0_ub
        (by rw [hf_t1]; exact hf_pos) (by rw [hf_t1]; exact hf_ub)
    have hinv_t2 : EnumInv ctx t2 := enumInv_preserve hinv_t1 hregt2
      (hmemt2.mono fun _ h => enumSubMod_to_enumMod hj (enumSubModNoBest_to_enumSubMod (enumTry2Mod_to_enumSubModNoBest h)))
    have hmem_t2_st : MemExcept st t2 (EnumSubMod eBase k L sb tb j) :=
      (hmemt1.mono fun a ha => by
        rcases ha with h|h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (enumTmpNoBest_to_enumTmp h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) |>.trans
        (hmemt2.mono fun _ h => enumSubModNoBest_to_enumSubMod (enumTry2Mod_to_enumSubModNoBest h))
    have hcs_t2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t2.getReg r = st.getReg r := fun r hr h1 =>
      (hregt2 r hr h1).trans (hregt1 r hr h1)
    have he_t2 : ∀ bank t, bank * k + t ≠ 4 * k + j → bank * k + t < 5 * k + 1 →
        readE t2 eBase k L bank t = readE st eBase k L bank t := fun bank t hne hbi => by
      have hle := eAddr_le_end (eBase := eBase) (L := L) hbi
      exact (getS_congr fun l hl => hmemt2 _ (by omega) (not_enumTry2Mod_e hL24 hne hbi ctx.he_tb ctx.he_hdr hl)).trans (he_t1 bank t hbi)
    have hxj_t2 : readE t2 eBase k L 0 j = cur := (he_t2 0 j (by omega) (by omega)).trans hxj
    have hhi_t2 : readE t2 eBase k L 3 j = hi := (he_t2 3 j (by omega) (by omega)).trans hhi
    have hf_t2 : readE t2 eBase k L 4 (j + 1) = fjp1 := (he_t2 4 (j + 1) (by omega) (by omega)).trans hf
    have htail_t2 : ∀ t : Fin k, j < t.val → readXVec t2 eBase k L t = x0 t := fun t ht =>
      (he_t2 0 t.val (by omega) (by omega)).trans (htail t ht)
    have hbest_t2 : getS t2 (tb + 16 * (8 * L)) L = curBest :=
      (getS_congr fun l hl => hmemt2 _ (by omega) (fun h => not_enumSubModNoBest_tbest hL24 hj ctx.he_tb ctx.htb_hdr hl (enumTry2Mod_to_enumSubModNoBest h))).trans hbest_t1
    have hbx_t2 : readBestVec t2 eBase k L = readBestVec st eBase k L := funext fun u =>
      he_t2 1 u.val (by omega) (by omega)
    -- 3. Case split on rhs ≤ 0 vs 0 < rhs to reach `mid` at PC 1534
    let num := cur * bD G (j + 1) + sj
    let rhs := fjp1 * bD G j - num ^ 2
    have hmid_ex : ∃ (mid : State) (midBest : Int) (cChild : Nat),
        GuardedRunsLe regions t2 mid cChild cChild ∧
        (cChild : ℝ) ≤ childBound cur ∧
        mid.pc = BitVec.ofNat 64 (4096 + 4 * 1534) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → mid.getReg r = t2.getReg r) ∧
        MemExcept t2 mid (EnumSubMod eBase k L sb tb j) ∧
        rdW mid (sb + 112) = BitVec.ofNat 64 j ∧
        readE mid eBase k L 0 j = cur ∧
        readE mid eBase k L 3 j = hi ∧
        readE mid eBase k L 4 (j + 1) = fjp1 ∧
        (∀ t : Fin k, j < t.val → readXVec mid eBase k L t = x0 t) ∧
        getS mid (tb + 16 * (8 * L)) L = midBest ∧
        0 < midBest ∧ midBest ≤ curBest ∧
        readBestVec mid eBase k L ≠ 0 ∧
        qform G (readBestVec mid eBase k L) = midBest ∧
        (∀ t : Fin k, |readBestVec mid eBase k L t| ≤ 2 ^ 57) ∧
        (∀ y : Fin k → Int, y ≠ 0 →
          (∀ t : Fin k, j < t.val → y t = x0 t) → y ⟨j, hj⟩ = cur → midBest ≤ qform G y) := by
      by_cases hrhs_le : rhs ≤ 0
      · rw [hf_t1, ite_eq_left hrhs_le] at hbr
        refine ⟨t2, curBest, 0, GuardedRunsLe.zero t2, by simpa using hcb_nn cur,
          hbr.1, fun _ _ _ => rfl, MemExcept.of_mem_eq rfl _, hbr.2, hxj_t2, hhi_t2, hf_t2, htail_t2,
          hbest_t2, hbp, le_rfl, by rw [hbx_t2]; exact hbx_ne, by rw [hbx_t2]; exact hbx_qf,
          by rw [hbx_t2]; exact hbx_bnd, ?_⟩
        intro y _ hmy hyj
        have htail_y : enumTailSum B y (j + 1) = enumTailSum B x0 (j + 1) :=
          enumTailSum_congr_suffix B x0 y (j + 1) (fun t ht => hmy t (by omega))
        have hsj_y : enumSj G y j hj = sj := enumSj_congr_suffix G x0 y hj hmy
        have hprev_y : ((curBest : ℚ) - enumTailSum B y (j + 1)) * (bD G (j + 1) : ℚ) ≤ (fjp1 : ℚ) := by
          rw [htail_y]
          have hd_nn : (0 : ℚ) ≤ (bD G (j + 1) : ℚ) := by exact_mod_cast (bD_gram_pos B ctx.hdet (by omega)).le
          have hleQ : (curBest : ℚ) ≤ (bestSq : ℚ) := by exact_mod_cast hble
          exact (mul_le_mul_of_nonneg_right (by linarith) hd_nn).trans hprev0
        have hge_j : (curBest : ℚ) ≤ enumTailSum B y j := by
          by_contra hlt; push Not at hlt
          have h1 := (enum_descent_sound B ctx.hdet y hj hprev_y).1 hlt
          rw [hyj, hsj_y] at h1
          dsimp only [rhs, num, G] at hrhs_le ⊢; omega
        have hge_0 : (curBest : ℚ) ≤ (qform G y : ℚ) := by
          rw [← enumTailSum_zero B ctx.hdet y]
          exact hge_j.trans (enumTailSum_le_zero B ctx.hdet y j)
        exact_mod_cast hge_0
      · have hrhs_pos : 0 < rhs := by omega
        rw [hf_t1, ite_eq_right hrhs_le] at hbr
        exact hchild t2 cur curBest hrhs_pos hbr hinv_t2 ((hcs_t2 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26_st) hxj_t2 hhi_t2 hf_t2 htail_t2 hcur_bnd
          hbest_t2 hbp hble (by rw [hbx_t2]; exact hbx_ne) (by rw [hbx_t2]; exact hbx_qf) (by rw [hbx_t2]; exact hbx_bnd)
    obtain ⟨mid, midBest, cChild, rmid, hcChild_le, hpcmid, hregmid, hmemmid, h112_mid, hxj_mid, hhi_mid, hf_mid, htail_mid,
      hbest_mid, hmbp, hmble, hbx_ne_mid, hbx_qf_mid, hbx_bnd_mid, hcov_cur⟩ := hmid_ex
    have hinv_mid : EnumInv ctx mid := enumInv_preserve hinv_t2 hregmid (hmemmid.mono fun _ h => enumSubMod_to_enumMod hj h)
    -- 4. en_step_block (1534..1545 -> 1546)
    obtain ⟨nxt, rstep, hpcnxt, hregnxt, hmemnxt, hxj_nxt⟩ :=
      en_step_block ctx hj hpcmid hinv_mid h112_mid (by rw [hxj_mid]; exact hcur1_lt)
    have hmem_nxt_mid : MemExcept mid nxt (EnumSubMod eBase k L sb tb j) :=
      MemExcept.of_memOnlyIn hmemnxt fun a h1 h2 =>
        Or.inl ⟨by unfold eAddr at h1 ⊢; omega, by unfold eAddr at h2 ⊢; linarith [show (0 * k + j + 1) * (8 * L) = (0 * k + (j + 1)) * (8 * L) by ring]⟩
    have hinv_nxt : EnumInv ctx nxt := enumInv_preserve hinv_mid hregnxt (hmem_nxt_mid.mono fun _ h => enumSubMod_to_enumMod hj h)
    have hdisj0_hdr := eAddr_disj_hdr ctx.he_hdr (show 0 * k + j < 5 * k + 1 by omega)
    have hdisj0_tbest := eAddr_disj_slot ctx.he_tb (show 0 * k + j < 5 * k + 1 by omega) (slot := 16) (w := 8) (by decide)
    have h112_nxt : rdW nxt (sb + 112) = BitVec.ofNat 64 j := by
      have hh_lt := ctx.hhdr.lt_pow64
      rw [hmemnxt.rdW_eq (by omega) (hdisj0_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))), h112_mid]
    have hhi_nxt : readE nxt eBase k L 3 j = hi := by
      have hle := eAddr_le_end (eBase := eBase) (L := L) (show 3 * k + j < 5 * k + 1 by omega)
      exact (hmemnxt.getS_eq (by omega) (eAddr_disj_eAddr (show 3 * k + j ≠ 0 * k + j by omega))).trans hhi_mid
    have hf_nxt : readE nxt eBase k L 4 (j + 1) = fjp1 := by
      have hle := eAddr_le_end (eBase := eBase) (L := L) (show 4 * k + (j + 1) < 5 * k + 1 by omega)
      exact (hmemnxt.getS_eq (by omega) (eAddr_disj_eAddr (show 4 * k + (j + 1) ≠ 0 * k + j by omega))).trans hf_mid
    have htail_nxt : ∀ t : Fin k, j < t.val → readXVec nxt eBase k L t = x0 t := fun t ht => by
      have hle := eAddr_le_end (eBase := eBase) (L := L) (show 0 * k + t.val < 5 * k + 1 by omega)
      exact (hmemnxt.getS_eq (by omega) (eAddr_disj_eAddr (show 0 * k + t.val ≠ 0 * k + j by omega))).trans (htail_mid t ht)
    have hbest_nxt : getS nxt (tb + 16 * (8 * L)) L = midBest :=
      (hmemnxt.getS_eq (by omega) (hdisj0_tbest.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))).trans hbest_mid
    have hbx_nxt : readBestVec nxt eBase k L = readBestVec mid eBase k L := funext fun u => by
      have hle := eAddr_le_end (eBase := eBase) (L := L) (show 1 * k + u.val < 5 * k + 1 by omega)
      exact hmemnxt.getS_eq (by omega) (eAddr_disj_eAddr (show 1 * k + u.val ≠ 0 * k + j by omega))
    -- 5. Recursive call `ih_rem` on `rem'` with `cur + 1`
    obtain ⟨sf, bestSq', cRem, rrem, hcRem_le, hpcf, hregf, hmemf, h112_f, hbest_f, hbfp, hbfle, hbx_ne_f, hbx_qf_f, hbx_bnd_f, hcov_f⟩ :=
      ih_rem (cur + 1) nxt midBest (by omega) (by omega) hpcnxt hinv_nxt
        ((hregnxt .x26 (by simp [IsCalleeSaved]) (by decide)).trans ((hregmid .x26 (by simp [IsCalleeSaved]) (by decide)).trans ((hcs_t2 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26_st)))
        h112_nxt
        (by rw [hxj_nxt, hxj_mid]) hhi_nxt hf_nxt htail_nxt hbest_nxt hmbp (hmble.trans hble)
        (by rw [hbx_nxt]; exact hbx_ne_mid) (by rw [hbx_nxt]; exact hbx_qf_mid) (by rw [hbx_nxt]; exact hbx_bnd_mid)
        (fun y hy hmy hylo hycur1 => by
          by_cases heq : y ⟨j, hj⟩ = cur
          · exact hcov_cur y hy hmy heq
          · exact hmble.trans (hcov y hy hmy hylo (by omega)))
    have r_all := (((rt1.thenDo rt2).thenDo rmid).thenDo rstep).thenDo rrem
    have hIcc_ins : Finset.Icc cur hi = insert cur (Finset.Icc (cur + 1) hi) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hcur_not_mem : cur ∉ Finset.Icc (cur + 1) hi := by simp
    have hloop_le : ((cEnTry1 k L + cEnTry2 L + cChild + cEnStep L + cRem : Nat) : ℝ) ≤
        (∑ t ∈ Finset.Icc cur hi, (((cEnTry1 k L + cEnTry2 L + cEnStep L : Nat) : ℝ) + childBound t)) +
        ((24 + 14 + 10 * L : Nat) : ℝ) := by
      rw [hIcc_ins, Finset.sum_insert hcur_not_mem]
      push_cast at hcRem_le ⊢
      linarith [hcChild_le, hcRem_le]
    refine ⟨sf, bestSq', cEnTry1 k L + cEnTry2 L + cChild + cEnStep L + cRem,
      r_all.mono (by omega) (by omega), hloop_le,
      hpcf,
      fun r hr h1 => (hregf r hr h1).trans ((hregnxt r hr h1).trans ((hregmid r hr h1).trans (hcs_t2 r hr h1))),
      hmem_t2_st.trans (hmemmid.trans (hmem_nxt_mid.trans hmemf)),
      h112_f, hbest_f, hbfp, hbfle.trans hmble, hbx_ne_f, hbx_qf_f, hbx_bnd_f, hcov_f⟩

/-- Single level of DFS (`1270` fresh -> `en_fresh` -> `en_try_loop` -> `en_up` -> `1270` up), parameterized by `childBound : Int → ℝ`. -/
private theorem en_subtree_step {regions : MemoryRegions} {bBase mBase eBase k L sb tb j : Nat}
    {B : Fin k → Fin k → Int} (ctx : EnumCtx regions bBase mBase eBase k L sb tb B)
    (hj : j < k) (hj16 : j < 16) {k1 : Nat} (hj_k1 : j < k1) (hk1_le : k1 ≤ k) (hk1_16 : k1 ≤ 16) {s : State} {bestSq : Int}
    (childBound : Int → ℝ) (hcb_nn : ∀ t, 0 ≤ childBound t)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1270))
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 k1)
    (hinv : EnumInv ctx s)
    (h112 : rdW s (sb + 112) = BitVec.ofNat 64 j)
    (h240 : rdW s (sb + 240) = 1#64)
    (hbest_val : getS s (tb + 16 * (8 * L)) L = bestSq)
    (hbest_pos : 0 < bestSq)
    (hbest_le0 : bestSq ≤ bD (gramMat B) 1)
    (hbx_ne : readBestVec s eBase k L ≠ 0)
    (hbx_qf : qform (gramMat B) (readBestVec s eBase k L) = bestSq)
    (hbx_bnd : ∀ t : Fin k, |readBestVec s eBase k L t| ≤ 2 ^ 57)
    (hf_pos : 0 < readE s eBase k L 4 (j + 1))
    (hf_ub : readE s eBase k L 4 (j + 1) ≤ bD (gramMat B) 1 * bD (gramMat B) (j + 1))
    (hprev : ((bestSq : ℚ) - enumTailSum B (readXVec s eBase k L) (j + 1)) * (bD (gramMat B) (j + 1) : ℚ) ≤
      (readE s eBase k L 4 (j + 1) : ℚ))
    (htail : ∀ t : Fin k, j < t.val → |readXVec s eBase k L t| ≤ 2 ^ (29 + (k - t.val)))
    (hchild : ∀ (t2 : State) (cur curBest : Int),
      let G := gramMat B
      let fjp1 := readE s eBase k L 4 (j + 1)
      let x0 := readXVec s eBase k L
      let num := cur * bD G (j + 1) + enumSj G x0 j hj
      let rhs := fjp1 * bD G j - num ^ 2
      0 < rhs →
      (if j = 0 then
          t2.pc = BitVec.ofNat 64 (4096 + 4 * 1737) ∧ rdW t2 (sb + 112) = BitVec.ofNat 64 j
       else
          t2.pc = BitVec.ofNat 64 (4096 + 4 * 1270) ∧
          rdW t2 (sb + 112) = BitVec.ofNat 64 (j - 1) ∧
          rdW t2 (sb + 240) = 1#64 ∧
          readE t2 eBase k L 4 j = cdiv rhs (bD G (j + 1)) ∧
          0 < readE t2 eBase k L 4 j ∧
          readE t2 eBase k L 4 j ≤ bD G 1 * bD G j) →
      EnumInv ctx t2 →
      t2.getReg .x26 = BitVec.ofNat 64 k1 →
      readE t2 eBase k L 0 j = cur →
      readE t2 eBase k L 3 j = (-enumSj G x0 j hj + (Nat.sqrt (fjp1 * bD G j - 1).toNat : Int)) / bD G (j + 1) →
      readE t2 eBase k L 4 (j + 1) = fjp1 →
      (∀ t : Fin k, j < t.val → readXVec t2 eBase k L t = x0 t) →
      |cur| ≤ 2 ^ (29 + (k - j)) →
      getS t2 (tb + 16 * (8 * L)) L = curBest →
      0 < curBest → curBest ≤ bestSq →
      readBestVec t2 eBase k L ≠ 0 →
      qform G (readBestVec t2 eBase k L) = curBest →
      (∀ t : Fin k, |readBestVec t2 eBase k L t| ≤ 2 ^ 57) →
      ∃ (mid : State) (midBest : Int) (cChild : Nat),
        GuardedRunsLe regions t2 mid cChild cChild ∧
        (cChild : ℝ) ≤ childBound cur ∧
        mid.pc = BitVec.ofNat 64 (4096 + 4 * 1534) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → mid.getReg r = t2.getReg r) ∧
        MemExcept t2 mid (EnumSubMod eBase k L sb tb j) ∧
        rdW mid (sb + 112) = BitVec.ofNat 64 j ∧
        readE mid eBase k L 0 j = cur ∧
        readE mid eBase k L 3 j = (-enumSj G x0 j hj + (Nat.sqrt (fjp1 * bD G j - 1).toNat : Int)) / bD G (j + 1) ∧
        readE mid eBase k L 4 (j + 1) = fjp1 ∧
        (∀ t : Fin k, j < t.val → readXVec mid eBase k L t = x0 t) ∧
        getS mid (tb + 16 * (8 * L)) L = midBest ∧
        0 < midBest ∧ midBest ≤ curBest ∧
        readBestVec mid eBase k L ≠ 0 ∧
        qform G (readBestVec mid eBase k L) = midBest ∧
        (∀ t : Fin k, |readBestVec mid eBase k L t| ≤ 2 ^ 57) ∧
        (∀ y : Fin k → Int, y ≠ 0 →
          (∀ t : Fin k, j < t.val → y t = x0 t) → y ⟨j, hj⟩ = cur → midBest ≤ qform G y)) :
    let G := gramMat B
    let fjp1 := readE s eBase k L 4 (j + 1)
    let x0 := readXVec s eBase k L
    let sj := enumSj G x0 j hj
    let rad : Int := (Nat.sqrt (fjp1 * bD G j - 1).toNat : Int)
    let lo := cdiv (-sj - rad) (bD G (j + 1))
    let hi := (-sj + rad) / bD G (j + 1)
    ∃ (sf : State) (bestSq' : Int) (cSub : Nat),
      GuardedRunsLe regions s sf cSub cSub ∧
      (cSub : ℝ) ≤ (cEnFresh k L : ℝ) + (((24 + 14 + 10 * L) + cEnUp L : Nat) : ℝ) +
        ∑ t ∈ Finset.Icc lo hi, (((cEnTry1 k L + cEnTry2 L + cEnStep L : Nat) : ℝ) + childBound t) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1270) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (EnumSubMod eBase k L sb tb j) ∧
      rdW sf (sb + 112) = BitVec.ofNat 64 (j + 1) ∧
      rdW sf (sb + 240) = 0#64 ∧
      getS sf (tb + 16 * (8 * L)) L = bestSq' ∧
      0 < bestSq' ∧ bestSq' ≤ bestSq ∧
      readBestVec sf eBase k L ≠ 0 ∧
      qform (gramMat B) (readBestVec sf eBase k L) = bestSq' ∧
      (∀ t : Fin k, |readBestVec sf eBase k L t| ≤ 2 ^ 57) ∧
      (∀ y : Fin k → Int, y ≠ 0 →
        (∀ t : Fin k, j < t.val → y t = readXVec s eBase k L t) → bestSq' ≤ qform (gramMat B) y) := by
  let G := gramMat B
  let fjp1 := readE s eBase k L 4 (j + 1)
  let x0 := readXVec s eBase k L
  let sj := enumSj G x0 j hj
  let rad : Int := (Nat.sqrt (fjp1 * bD G j - 1).toNat : Int)
  let lo := cdiv (-sj - rad) (bD G (j + 1))
  let hi := (-sj + rad) / bD G (j + 1)
  have hL24 := ctx.hL24; have hk1 := ctx.hk1; have hk28 := ctx.hk28
  have he_tb := ctx.he_tb; have he_hdr := ctx.he_hdr; have hm_tb := ctx.hm_tb; have hm_hdr := ctx.hm_hdr; have htb_hdr := ctx.htb_hdr
  have hhe : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by
    have h := ctx.he.lt_pow64; rwa [show 8 * ((5 * k + 1) * L) = (5 * k + 1) * (8 * L) by ring] at h
  have hbest_lt := ctx.h_best.lt_pow64
  have hd_j_pos : 0 < bD G j := bD_gram_pos B ctx.hdet (by omega)
  have hd_jp1_pos : 0 < bD G (j + 1) := bD_gram_pos B ctx.hdet (by omega)
  have hbest0_ub : bD G 1 ≤ 2 ^ 51 := by simpa using enum_bD_le B ctx.hdet ctx.hgs (by omega : 1 ≤ k)
  have hsj_bnd : |sj| < 2 ^ 877 := enum_sj_bound B ctx.hdet hk28 hj hj16 ctx.hgs ctx.hred x0 htail
  have hrad_nn : 0 ≤ rad := Int.natCast_nonneg _
  have hrad_ub : rad ≤ 2 ^ 842 := by
    have hd_j_le : bD G j ≤ 2 ^ 816 := (enum_bD_le B ctx.hdet ctx.hgs (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hd_jp1_le : bD G (j + 1) ≤ 2 ^ 816 := (enum_bD_le B ctx.hdet ctx.hgs (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hf_le867 : fjp1 ≤ 2 ^ 867 := hf_ub.trans ((mul_le_mul hbest0_ub hd_jp1_le hd_jp1_pos.le (by positivity)).trans (by rw [← pow_add]))
    have hprod_le : fjp1 * bD G j ≤ 2 ^ 1683 := (mul_le_mul hf_le867 hd_j_le hd_j_pos.le (by positivity)).trans (by rw [← pow_add])
    have hnat : (fjp1 * bD G j - 1).toNat ≤ 2 ^ 1684 := by
      have hstep : (fjp1 * bD G j - 1).toNat ≤ 2 ^ 1683 := by omega
      exact hstep.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    dsimp only [rad]; exact_mod_cast nat_sqrt_le_pow842 hnat
  have hlo_le_hi1 : lo ≤ hi + 1 := enum_lo_le_hi_add_one hrad_nn hd_jp1_pos
  -- 1. en_fresh_part1 (1270..1407 -> 1408)
  obtain ⟨s1, rf1, hpc1, hreg1, hmem1, h112_1, hSJ1, hRAD1, hDM1_1⟩ :=
    en_fresh_part1 ctx hj hj16 hj_k1 hk1_le hk1_16 hpc hx26 hinv h112 h240 hbest0_ub hf_pos hf_ub htail
  have hinv1 : EnumInv ctx s1 := enumInv_preserve hinv hreg1 (hmem1.mono fun a ha => by
    rcases ha with h|h
    · exact Or.inr (Or.inl (enumTmpNoBest_to_enumTmp h))
    · exact Or.inr (Or.inr h))
  -- 2. en_fresh_part2 (1408..1533 -> 1546)
  obtain ⟨s2, rf2, hpc2, hreg2, hmem2, h112_2, _, hx2, hhi2⟩ :=
    en_fresh_part2 ctx hj hpc1 hinv1 h112_1 hSJ1 hRAD1 hDM1_1 hsj_bnd hrad_nn hrad_ub hd_jp1_pos
  have hinv2 : EnumInv ctx s2 := enumInv_preserve hinv1 hreg2
    (hmem2.mono fun _ h => enumSubMod_to_enumMod hj (enumSubModNoBest_to_enumSubMod h))
  have hmem_s2_s : MemExcept s s2 (EnumSubModNoBest eBase k L sb tb j) :=
    (hmem1.mono fun a ha => by
      rcases ha with h|h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))) |>.trans hmem2
  have hcs_s2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s2.getReg r = s.getReg r := fun r hr h1 =>
    (hreg2 r hr h1).trans (hreg1 r hr h1)
  have hf2 : readE s2 eBase k L 4 (j + 1) = fjp1 := by
    have hle := eAddr_le_end (eBase := eBase) (L := L) (show 4 * k + (j + 1) < 5 * k + 1 by omega)
    exact getS_congr fun l hl => hmem_s2_s _ (by omega) (fun h =>
      not_enumSubMod_e_gt hL24 hj (Or.inr (Or.inr (Or.inr rfl))) (by omega) (by omega) (Or.inl rfl) ctx.he_tb ctx.he_hdr hl
        (enumSubModNoBest_to_enumSubMod h))
  have htail2 : ∀ t : Fin k, j < t.val → readXVec s2 eBase k L t = x0 t := fun t ht => by
    have hle := eAddr_le_end (eBase := eBase) (L := L) (show 0 * k + t.val < 5 * k + 1 by omega)
    exact getS_congr fun l hl => hmem_s2_s _ (by omega) (fun h =>
      not_enumSubMod_e_gt hL24 hj (Or.inl rfl) ht (by omega) (Or.inr t.isLt) ctx.he_tb ctx.he_hdr hl
        (enumSubModNoBest_to_enumSubMod h))
  have hbest2 : getS s2 (tb + 16 * (8 * L)) L = bestSq :=
    (getS_congr fun l hl => hmem_s2_s _ (by omega) (not_enumSubModNoBest_tbest hL24 hj ctx.he_tb ctx.htb_hdr hl)).trans hbest_val
  have hbx2 : readBestVec s2 eBase k L = readBestVec s eBase k L := funext fun u => by
    have hle := eAddr_le_end (eBase := eBase) (L := L) (show 1 * k + u.val < 5 * k + 1 by omega)
    exact getS_congr fun l hl => hmem_s2_s _ (by omega) (not_enumSubModNoBest_best hL24 hj u.isLt ctx.he_tb ctx.he_hdr hl)
  -- 3. en_try_loop (1546..1880)
  let rem0 : Nat := (hi - lo + 1).toNat
  have hrem0_eq : lo + (rem0 : Int) = hi + 1 := by
    have : (rem0 : Int) = hi - lo + 1 := Int.toNat_of_nonneg (by omega)
    omega
  obtain ⟨s3, bestSq', cLoop, rloop, hcLoop_le, hpc3, hreg3, hmem3, h112_3, hbest3, hbp3, hble3, hbx_ne3, hbx_qf3, hbx_bnd3, hcov3⟩ :=
    en_try_loop ctx hj hj16 (k1 := k1) childBound hcb_nn hf_pos hf_ub hbest_le0 hprev htail hchild rem0 lo s2 bestSq hrem0_eq le_rfl hpc2 hinv2
      ((hcs_s2 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26) h112_2
      hx2 hhi2 hf2 htail2 hbest2 hbest_pos le_rfl (by rw [hbx2]; exact hbx_ne) (by rw [hbx2]; exact hbx_qf)
      (by rw [hbx2]; exact hbx_bnd) (fun _ _ _ h1 h2 => (not_lt_of_ge h1 h2).elim)
  have hinv3 : EnumInv ctx s3 := enumInv_preserve hinv2 hreg3 (hmem3.mono fun _ h => enumSubMod_to_enumMod hj h)
  -- 4. en_up_block (1880..1893 -> 1270)
  obtain ⟨sf, rup, hpcf, hregf, hmemf, h112_f, h240_f, _⟩ := en_up_block ctx hj hpc3 hinv3 h112_3
  have hbest_f : getS sf (tb + 16 * (8 * L)) L = bestSq' :=
    (getS_congr fun l hl => hmemf _ (by omega) (not_enumSubModNoBest_tbest hL24 hj ctx.he_tb ctx.htb_hdr hl)).trans hbest3
  have hbx_f : readBestVec sf eBase k L = readBestVec s3 eBase k L := funext fun u => by
    have hle := eAddr_le_end (eBase := eBase) (L := L) (show 1 * k + u.val < 5 * k + 1 by omega)
    exact getS_congr fun l hl => hmemf _ (by omega) (not_enumSubModNoBest_best hL24 hj u.isLt ctx.he_tb ctx.he_hdr hl)
  have r_all := ((rf1.thenDo rf2).thenDo rloop).thenDo rup
  have htot_le : ((cEnFresh k L + cLoop + cEnUp L : Nat) : ℝ) ≤
      (cEnFresh k L : ℝ) + (((24 + 14 + 10 * L) + cEnUp L : Nat) : ℝ) +
        ∑ t ∈ Finset.Icc lo hi, (((cEnTry1 k L + cEnTry2 L + cEnStep L : Nat) : ℝ) + childBound t) := by
    push_cast at hcLoop_le ⊢
    linarith [hcLoop_le]
  refine ⟨sf, bestSq', cEnFresh k L + cLoop + cEnUp L,
    r_all.mono (by unfold cEnFresh; omega) (by unfold cEnFresh; omega), htot_le,
    hpcf,
    fun r hr h1 => (hregf r hr h1).trans ((hreg3 r hr h1).trans (hcs_s2 r hr h1)),
    (hmem_s2_s.mono fun _ h => enumSubModNoBest_to_enumSubMod h).trans (hmem3.trans (hmemf.mono fun _ h => enumSubModNoBest_to_enumSubMod h)),
    h112_f, h240_f, hbest_f, hbp3, hble3,
    by rw [hbx_f]; exact hbx_ne3, by rw [hbx_f]; exact hbx_qf3, by rw [hbx_f]; exact hbx_bnd3, ?_⟩
  intro y hy hmy
  by_cases hin : lo ≤ y ⟨j, hj⟩ ∧ y ⟨j, hj⟩ ≤ hi
  · exact hcov3 y hy hmy hin.1 hin.2
  · have hout : y ⟨j, hj⟩ < lo ∨ hi < y ⟨j, hj⟩ := by omega
    exact hble3.trans (enum_out_of_range_ge B ctx.hdet x0 y hj hf_pos hprev hmy hout)

private theorem enumTailSum_eq_zero_of_tail_zero {k : Nat} (B : Fin k → Fin k → Int)
    (x : Fin k → Int) (m : Nat) (hzero : ∀ t : Fin k, m ≤ t.val → x t = 0) :
    enumTailSum B x m = 0 := by
  unfold enumTailSum
  refine Finset.sum_eq_zero fun t _ => ?_
  split_ifs with h
  · have ht0 : x t = 0 := hzero t h
    have hsum0 : ∑ u ∈ Finset.Ioi t, (x u : ℚ) * gsMuQ B u.val t.val u.isLt t.isLt = 0 :=
      Finset.sum_eq_zero fun u hu => by
        have htu : t.val < u.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hu)
        rw [hzero u (by omega), Int.cast_zero, zero_mul]
    simp [ht0, hsum0]
  · rfl

/-- Full recursive DFS subtree theorem for any level `j < k` with exact `ellipPoly` cycle bound. -/
theorem en_subtree_run {regions : MemoryRegions} {bBase mBase eBase k L sb tb : Nat}
    {B : Fin k → Fin k → Int} (ctx : EnumCtx regions bBase mBase eBase k L sb tb B)
    {k1 : Nat} (hk1_le : k1 ≤ k) (hk1_16 : k1 ≤ 16) :
    ∀ (j : Nat), j < k1 →
    ∀ (s : State) (bestSq : Int),
      s.pc = BitVec.ofNat 64 (4096 + 4 * 1270) →
      s.getReg .x26 = BitVec.ofNat 64 k1 →
      EnumInv ctx s →
      rdW s (sb + 112) = BitVec.ofNat 64 j →
      rdW s (sb + 240) = 1#64 →
      getS s (tb + 16 * (8 * L)) L = bestSq →
      0 < bestSq →
      bestSq ≤ bD (gramMat B) 1 →
      readBestVec s eBase k L ≠ 0 →
      qform (gramMat B) (readBestVec s eBase k L) = bestSq →
      (∀ t : Fin k, |readBestVec s eBase k L t| ≤ 2 ^ 57) →
      0 < readE s eBase k L 4 (j + 1) →
      readE s eBase k L 4 (j + 1) ≤ bD (gramMat B) 1 * bD (gramMat B) (j + 1) →
      ((bestSq : ℚ) - enumTailSum B (readXVec s eBase k L) (j + 1)) * (bD (gramMat B) (j + 1) : ℚ) ≤
        (readE s eBase k L 4 (j + 1) : ℚ) →
      (readE s eBase k L 4 (j + 1) : ℚ) ≤
        ((bD (gramMat B) 1 : ℚ) - enumTailSum B (readXVec s eBase k L) (j + 1)) * (bD (gramMat B) (j + 1) : ℚ) →
      (∀ t : Fin k, j < t.val → |readXVec s eBase k L t| ≤ 2 ^ (29 + (k - t.val))) →
      ∃ (sf : State) (bestSq' : Int) (cSub : Nat),
        GuardedRunsLe regions s sf cSub cSub ∧
        (cSub : ℝ) ≤
          ellipPoly (cEnFresh k L) (cEnTry1 k L + cEnTry2 L + cEnLeaf k L + cEnStep L)
            (cEnTry1 k L + cEnTry2 L + 8 + cEnStep L) ((24 + 14 + 10 * L) + cEnUp L) j
            (((bD (gramMat B) 1 : ℝ) - (enumTailSum B (readXVec s eBase k L) (j + 1) : ℝ)) /
              (bD (gramMat B) 1 : ℝ)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1270) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (EnumSubMod eBase k L sb tb j) ∧
        rdW sf (sb + 112) = BitVec.ofNat 64 (j + 1) ∧
        rdW sf (sb + 240) = 0#64 ∧
        getS sf (tb + 16 * (8 * L)) L = bestSq' ∧
        0 < bestSq' ∧ bestSq' ≤ bestSq ∧
        readBestVec sf eBase k L ≠ 0 ∧
        qform (gramMat B) (readBestVec sf eBase k L) = bestSq' ∧
        (∀ t : Fin k, |readBestVec sf eBase k L t| ≤ 2 ^ 57) ∧
        (∀ y : Fin k → Int, y ≠ 0 →
          (∀ t : Fin k, j < t.val → y t = readXVec s eBase k L t) → bestSq' ≤ qform (gramMat B) y) := by
  have hL24 := ctx.hL24; have hk1 := ctx.hk1; have hk28 := ctx.hk28
  have he_tb := ctx.he_tb; have he_hdr := ctx.he_hdr; have hm_tb := ctx.hm_tb; have hm_hdr := ctx.hm_hdr; have htb_hdr := ctx.htb_hdr
  have hh_lt := ctx.hhdr.lt_pow64
  have h112r := ctx.hhdr.toRead.word (show 14 < 32 by decide)
  have h240r := ctx.hhdr.toRead.word (show 30 < 32 by decide)
  have hhe : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by
    have h := ctx.he.lt_pow64; rwa [show 8 * ((5 * k + 1) * L) = (5 * k + 1) * (8 * L) by ring] at h
  have hbest0_ub : bD (gramMat B) 1 ≤ 2 ^ 51 := by simpa using enum_bD_le B ctx.hdet ctx.hgs (by omega : 1 ≤ k)
  let fresh := cEnFresh k L
  let tryLeaf := cEnTry1 k L + cEnTry2 L + cEnLeaf k L + cEnStep L
  let tryInt := cEnTry1 k L + cEnTry2 L + 8 + cEnStep L
  let tailUp := (24 + 14 + 10 * L) + cEnUp L
  intro j
  induction j with
  | zero =>
    intro hj s bestSq hpc hx26 hinv h112 h240 hbest hbp hble hbx_ne hbx_qf hbx_bnd hf_pos hf_ub hprev hf_tail htail
    have hjk : 0 < k := Nat.lt_of_lt_of_le hj hk1_le
    obtain ⟨sf, bestSq', cSub, rsub, hcSub_le, hpcf, hregf, hmemf, h112_f, h240_f, hbest_f, hbp_f, hble_f, hbx_ne_f, hbx_qf_f, hbx_bnd_f, hcov_f⟩ :=
      en_subtree_step ctx hjk (Nat.lt_of_lt_of_le hj hk1_16) hj hk1_le hk1_16 (fun _ => (cEnLeaf k L : ℝ)) (fun _ => Nat.cast_nonneg _)
        hpc hx26 hinv h112 h240 hbest hbp hble
        hbx_ne hbx_qf hbx_bnd hf_pos hf_ub hprev htail
        (fun t2 cur curBest _ hbr hinv2 hx26_t2 hxj2 hhi2 hf2 htail2 hcur_bnd hbest2 hbp2 hble2 hbx_ne2 hbx_qf2 hbx_bnd2 => by
          simp only [ite_true] at hbr
          have hxbnd2 : ∀ u : Fin k, |readXVec t2 eBase k L u| ≤ 2 ^ 57 := fun u => by
            by_cases hu0 : u.val = 0
            · have : readXVec t2 eBase k L u = cur := by unfold readXVec; rw [hu0]; exact hxj2
              rw [this]; exact hcur_bnd.trans (pow_le_pow_right₀ (by norm_num) (by omega))
            · rw [htail2 u (by omega)]
              exact (htail u (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
          obtain ⟨mid, rleaf, hpcmid, hregmid, hmemmid, hres⟩ :=
            en_leaf_block ctx.hb ctx.he ctx.h_ta ctx.h_tb ctx.h_sa ctx.h_sb ctx.h_sd ctx.h_best ctx.h_qf ctx.h_bars ctx.hhdr
              hL24 hk28 ctx.hb_tb ctx.hb_hdr ctx.he_tb ctx.he_hdr ctx.htb_hdr
              (fun t r ht hr => enum_entry_lt_2p28 B ht hr (ctx.hrows t ht))
              hbr.1 hinv2.1 hinv2.2.1 hinv2.2.2.1 hinv2.2.2.2.1 hinv2.2.2.2.2.1 hinv2.2.2.2.2.2.1
              hinv2.2.2.2.2.2.2.1 hinv2.2.2.2.2.2.2.2.2.1 hinv2.2.2.2.2.2.2.2.2.2.2.2.2.1 hxbnd2 hbest2 hbp2
              (hble2.trans (hble.trans hbest0_ub))
          have hmem_sub : MemExcept t2 mid (EnumSubMod eBase k L sb tb 0) :=
            hmemmid.mono fun a ha => by
              rcases ha with h|h|h|h|h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mulsHdr_to_enumHdr h))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [EnumHdr, h]))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [EnumHdr, h]))))))
          have he_mid : ∀ bank u, bank ≠ 1 → bank * k + u < 5 * k + 1 → (bank = 4 ∨ u < k) →
              readE mid eBase k L bank u = readE t2 eBase k L bank u := fun bank u hbk hbi hu => by
            have hle := eAddr_le_end (eBase := eBase) (L := L) hbi
            have hge := eAddr_ge eBase k L bank u
            refine getS_congr fun l hl => hmemmid _ (by omega) ?_
            intro h
            rcases h with h|h|h|h|h
            · simp only [InRange, eAddr] at h
              by_cases hlt1 : bank = 0
              · subst hlt1
                have : (0 * k + u + 1) * (8 * L) ≤ (1 * k + 0) * (8 * L) := Nat.mul_le_mul_right _ (by omega)
                have : 8 * l < 8 * L := by omega
                linarith
              · have h2k : 2 * k ≤ bank * k := Nat.mul_le_mul_right k (by omega)
                have : (1 * k + k) * (8 * L) ≤ (bank * k + u) * (8 * L) := Nat.mul_le_mul_right _ (by omega)
                omega
            · simp only [EnumTmp, InRange, hL24] at h he_tb hle hge hl; rcases he_tb with h1|h1 <;> omega
            · simp only [MulsHdr, InRange, hL24] at h he_hdr hle hge hl; rcases he_hdr with h1|h1 <;> omega
            · simp only [hL24] at h he_hdr hle hge hl; rcases he_hdr with h1|h1 <;> omega
            · simp only [hL24] at h he_hdr hle hge hl; rcases he_hdr with h1|h1 <;> omega
          have h112_mid : rdW mid (sb + 112) = BitVec.ofNat 64 0 := by
            have he1_le : eAddr eBase k L 1 k ≤ eBase + (5 * k + 1) * (8 * L) := by
              unfold eAddr; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
            have he1_ge : eBase ≤ eAddr eBase k L 1 0 := eAddr_ge eBase k L 1 0
            rw [hmemmid (sb + 112) (by omega) (by simp only [EnumTmp, MulsHdr, InRange, hL24] at he_hdr htb_hdr he1_le he1_ge ⊢; rintro (h|h|h|h|h) <;> first | (rcases he_hdr with h1|h1 <;> omega) | (rcases htb_hdr with h1|h1 <;> omega) | omega), hbr.2]
          let midBest := if readXVec t2 eBase k L ≠ 0 ∧ qform (gramMat B) (readXVec t2 eBase k L) < curBest then qform (gramMat B) (readXVec t2 eBase k L) else curBest
          have hmid_props : getS mid (tb + 16 * (8 * L)) L = midBest ∧ 0 < midBest ∧ midBest ≤ curBest ∧
              readBestVec mid eBase k L ≠ 0 ∧ qform (gramMat B) (readBestVec mid eBase k L) = midBest ∧
              (∀ t : Fin k, |readBestVec mid eBase k L t| ≤ 2 ^ 57) ∧
              (∀ y : Fin k → Int, y ≠ 0 → (∀ t : Fin k, 0 < t.val → y t = readXVec s eBase k L t) → y ⟨0, hjk⟩ = cur → midBest ≤ qform (gramMat B) y) := by
            have hy_eq : ∀ y : Fin k → Int, (∀ t : Fin k, 0 < t.val → y t = readXVec s eBase k L t) → y ⟨0, hjk⟩ = cur → y = readXVec t2 eBase k L := fun y hmy hy0 => by
              funext u; by_cases hu0 : u.val = 0
              · have : u = ⟨0, hjk⟩ := Fin.ext hu0; rw [this, hy0]; unfold readXVec; rw [← hxj2]
              · rw [hmy u (by omega), htail2 u (by omega)]
            dsimp only [midBest]
            split_ifs at hres ⊢ with hcond
            · refine ⟨hres.1, qform_gram_pos B ctx.hdet _ hcond.1, hcond.2.le,
                by rw [hres.2]; exact hcond.1, by rw [hres.2], by rw [hres.2]; exact hxbnd2,
                fun y _ hmy hy0 => by rw [hy_eq y hmy hy0]⟩
            · refine ⟨hres.1, hbp2, le_rfl,
                by rw [hres.2]; exact hbx_ne2, by rw [hres.2]; exact hbx_qf2, by rw [hres.2]; exact hbx_bnd2,
                fun y hy hmy hy0 => by rw [hy_eq y hmy hy0] at hy ⊢; by_contra hlt; push Not at hlt; exact hcond ⟨hy, hlt⟩⟩
          exact ⟨mid, midBest, cEnLeaf k L, rleaf, le_rfl, hpcmid, hregmid, hmem_sub, h112_mid,
            (he_mid 0 0 (by decide) (by omega) (Or.inr hjk)).trans hxj2,
            (he_mid 3 0 (by decide) (by omega) (Or.inr hjk)).trans hhi2,
            (he_mid 4 1 (by decide) (by omega) (Or.inl rfl)).trans hf2,
            fun t ht => (he_mid 0 t.val (by decide) (by omega) (Or.inr t.isLt)).trans (htail2 t ht),
            hmid_props.1, hmid_props.2.1, hmid_props.2.2.1, hmid_props.2.2.2.1, hmid_props.2.2.2.2.1, hmid_props.2.2.2.2.2.1, hmid_props.2.2.2.2.2.2⟩)
    let G := gramMat B
    let fjp1 := readE s eBase k L 4 1
    let x0 := readXVec s eBase k L
    let sj := enumSj G x0 0 hjk
    let rad : Int := (Nat.sqrt (fjp1 * bD G 0 - 1).toNat : Int)
    let lo := cdiv (-sj - rad) (bD G 1)
    let hi := (-sj + rad) / bD G 1
    let c0 : ℝ := -(sj : ℝ) / (bD G 1 : ℝ)
    let a0 : ℝ := Real.sqrt (((bD G 1 : ℝ) * (bD G 0 : ℝ)) / (bD G 1 : ℝ))
    let u0 : ℝ := ((bD G 1 : ℝ) - (enumTailSum B x0 1 : ℝ)) / (bD G 1 : ℝ)
    have hd1_pos : (0 : ℝ) < (bD G 1 : ℝ) := by exact_mod_cast bD_gram_pos B ctx.hdet (by omega)
    have ha0_eq : a0 = 1 := by
      dsimp only [a0]; rw [bD_zero, Int.cast_one, mul_one, div_self hd1_pos.ne', Real.sqrt_one]
    have hu0_pos : 0 < u0 := enum_ellip_u_pos B ctx.hdet hk1 hjk hf_pos hf_tail
    have hbase := ellipPoly_base_le (fresh := fresh) (tryLeaf := tryLeaf) (tryInt := tryInt) (tailUp := tailUp)
      (c := c0) (a := a0) (u := u0) (by rw [ha0_eq]; norm_num) (by rw [ha0_eq]) hu0_pos (Finset.Icc lo hi)
      (fun t ht => by
        have hmem := Finset.mem_Icc.mp ht
        exact enum_ellip_mem_le B ctx.hdet hk1 hjk hf_pos hf_tail hmem.1 hmem.2)
    have hsum_const : ∑ _t ∈ Finset.Icc lo hi, (((cEnTry1 k L + cEnTry2 L + cEnStep L : Nat) : ℝ) + (cEnLeaf k L : ℝ)) =
        ((Finset.Icc lo hi).card : ℝ) * (tryLeaf : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      dsimp only [tryLeaf]; push_cast; ring
    have hcSub_ellip : (cSub : ℝ) ≤ ellipPoly fresh tryLeaf tryInt tailUp 0 u0 := by
      dsimp only [fresh, tailUp] at hbase ⊢
      linarith [hcSub_le, hsum_const, hbase]
    exact ⟨sf, bestSq', cSub, rsub, hcSub_ellip, hpcf, hregf, hmemf, h112_f, h240_f, hbest_f,
      hbp_f, hble_f, hbx_ne_f, hbx_qf_f, hbx_bnd_f, hcov_f⟩
  | succ j' ih =>
    intro hj s bestSq hpc hx26 hinv h112 h240 hbest hbp hble hbx_ne hbx_qf hbx_bnd hf_pos hf_ub hprev hf_tail htail
    have hjk : j' + 1 < k := Nat.lt_of_lt_of_le hj hk1_le
    let G := gramMat B
    let fjp1 := readE s eBase k L 4 (j' + 1 + 1)
    let x0 := readXVec s eBase k L
    let sj := enumSj G x0 (j' + 1) hjk
    let rad : Int := (Nat.sqrt (fjp1 * bD G (j' + 1) - 1).toNat : Int)
    let lo := cdiv (-sj - rad) (bD G (j' + 1 + 1))
    let hi := (-sj + rad) / bD G (j' + 1 + 1)
    let cJ : ℝ := -(sj : ℝ) / (bD G (j' + 1 + 1) : ℝ)
    let aJ : ℝ := Real.sqrt (((bD G 1 : ℝ) * (bD G (j' + 1) : ℝ)) / (bD G (j' + 1 + 1) : ℝ))
    let uJ : ℝ := ((bD G 1 : ℝ) - (enumTailSum B x0 (j' + 1 + 1) : ℝ)) / (bD G 1 : ℝ)
    let childB : Int → ℝ := fun t =>
      (8 : ℝ) + ellipPoly fresh tryLeaf tryInt tailUp j' (uJ - ((t : ℝ) - cJ) ^ 2 / aJ ^ 2)
    have hchildB_nn : ∀ t, 0 ≤ childB t := fun t => by
      dsimp only [childB]; linarith [ellipPoly_nonneg fresh tryLeaf tryInt tailUp j' (uJ - ((t : ℝ) - cJ) ^ 2 / aJ ^ 2)]
    obtain ⟨sf, bestSq', cSub, rsub, hcSub_le, hpcf, hregf, hmemf, h112_f, h240_f, hbest_f, hbp_f, hble_f, hbx_ne_f, hbx_qf_f, hbx_bnd_f, hcov_f⟩ :=
      en_subtree_step ctx (Nat.lt_of_lt_of_le hj hk1_le) (Nat.lt_of_lt_of_le hj hk1_16) hj hk1_le hk1_16 childB hchildB_nn hpc hx26 hinv h112 h240 hbest hbp hble
        hbx_ne hbx_qf hbx_bnd hf_pos hf_ub hprev htail
        (fun t2 cur curBest _ hbr hinv2 hx26_t2 hxj2 hhi2 hf2 htail2 hcur_bnd hbest2 hbp2 hble2 hbx_ne2 hbx_qf2 hbx_bnd2 => by
          rw [ite_eq_right (Nat.succ_ne_zero j')] at hbr
          have hprev_t2 : ((curBest : ℚ) - enumTailSum B (readXVec t2 eBase k L) (j' + 1 + 1)) * (bD (gramMat B) (j' + 1 + 1) : ℚ) ≤
              (readE s eBase k L 4 (j' + 1 + 1) : ℚ) := by
            rw [enumTailSum_congr_suffix B (readXVec s eBase k L) (readXVec t2 eBase k L) (j' + 1 + 1) (fun t ht => htail2 t (by omega))]
            have hd_nn : (0 : ℚ) ≤ (bD (gramMat B) (j' + 1 + 1) : ℚ) := by exact_mod_cast (bD_gram_pos B ctx.hdet (by omega)).le
            have hleQ : (curBest : ℚ) ≤ (bestSq : ℚ) := by exact_mod_cast hble2
            exact (mul_le_mul_of_nonneg_right (by linarith) hd_nn).trans hprev
          have hprev_child : ((curBest : ℚ) - enumTailSum B (readXVec t2 eBase k L) (j' + 1)) * (bD (gramMat B) (j' + 1) : ℚ) ≤
              (readE t2 eBase k L 4 (j' + 1) : ℚ) := by
            have hdesc := (enum_descent_sound B ctx.hdet (readXVec t2 eBase k L) hjk hprev_t2).2
            have hsj_eq : enumSj (gramMat B) (readXVec t2 eBase k L) (j' + 1) hjk = enumSj (gramMat B) (readXVec s eBase k L) (j' + 1) hjk :=
              enumSj_congr_suffix _ _ _ hjk htail2
            have hxj_eq : readXVec t2 eBase k L ⟨j' + 1, hjk⟩ = cur := hxj2
            rw [hxj_eq, hsj_eq] at hdesc
            rw [hbr.2.2.2.1]; exact hdesc
          have hf_tail_t2 : (readE s eBase k L 4 (j' + 1 + 1) : ℚ) ≤
              ((bD (gramMat B) 1 : ℚ) - enumTailSum B (readXVec t2 eBase k L) (j' + 1 + 1)) * (bD (gramMat B) (j' + 1 + 1) : ℚ) := by
            rw [enumTailSum_congr_suffix B (readXVec s eBase k L) (readXVec t2 eBase k L) (j' + 1 + 1) (fun t ht => htail2 t (by omega))]
            exact hf_tail
          have hf_tail_child : (readE t2 eBase k L 4 (j' + 1) : ℚ) ≤
              ((bD (gramMat B) 1 : ℚ) - enumTailSum B (readXVec t2 eBase k L) (j' + 1)) * (bD (gramMat B) (j' + 1) : ℚ) := by
            have hex := enum_f_le_exact_tail B ctx.hdet (readXVec t2 eBase k L) hjk hf_tail_t2
            have hsj_eq : enumSj (gramMat B) (readXVec t2 eBase k L) (j' + 1) hjk = enumSj (gramMat B) (readXVec s eBase k L) (j' + 1) hjk :=
              enumSj_congr_suffix _ _ _ hjk htail2
            have hxj_eq : readXVec t2 eBase k L ⟨j' + 1, hjk⟩ = cur := hxj2
            rw [hxj_eq, hsj_eq] at hex
            rw [hbr.2.2.2.1]; exact hex
          have htail_child : ∀ t : Fin k, j' < t.val → |readXVec t2 eBase k L t| ≤ 2 ^ (29 + (k - t.val)) := fun t ht => by
            by_cases heq : t.val = j' + 1
            · have : readXVec t2 eBase k L t = cur := by unfold readXVec; rw [heq]; exact hxj2
              rw [this, heq]; exact hcur_bnd
            · rw [htail2 t (by omega)]; exact htail t (by omega)
          obtain ⟨sub, midBest, cChildSub, rsub_c, hcChildSub_le, hpcsub, hregsub, hmemsub, h112_sub, h240_sub, hbest_sub, hmbp, hmble, hbx_ne_sub, hbx_qf_sub, hbx_bnd_sub, hcov_sub⟩ :=
            ih (by omega) t2 curBest hbr.1 hx26_t2 hinv2 (by simpa using hbr.2.1) hbr.2.2.1 hbest2 hbp2 (hble2.trans hble)
              hbx_ne2 hbx_qf2 hbx_bnd2 hbr.2.2.2.2.1 hbr.2.2.2.2.2 hprev_child hf_tail_child htail_child
          have hinv_sub : EnumInv ctx sub := enumInv_preserve hinv2 hregsub (hmemsub.mono fun _ h => enumSubMod_to_enumMod (by omega) h)
          -- 4-step return dispatch: 1270..1273 -> 1534
          obtain ⟨d1, rd1, hpcd1, hmd1, hx5_d1, hrd1⟩ := step_ld_ex (regions := regions) (s := sub) (idx := 1270) (addr := sb + 112) (by omega) hpcsub dec_1270 (by rw [hinv_sub.2.2.2.2.1, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
          obtain ⟨d2, rd2, hpcd2, hmd2, hrd2⟩ := step_br_ex (regions := regions) (s := d1) (idx := 1271) (target := 1272) (by omega) hpcd1 dec_1271 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
            (by dsimp only [execInstrBr]; rw [hx5_d1, h112_sub, (hrd1 .x26 (by decide)).trans ((hregsub .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26_t2), bv64_bge_false_of_lt hj (by omega)]; simp only [not_true_eq_false, ite_false, hpcd1]; exact congrArg d1.setPC (pc_add4 1271))
          obtain ⟨d3, rd3, hpcd3, hmd3, hx6_d3, hrd3⟩ := step_ld_ex (regions := regions) (s := d2) (idx := 1272) (addr := sb + 240) (by omega) hpcd2 dec_1272 (by rw [(hrd2 .x21).trans ((hrd1 .x21 (by decide)).trans hinv_sub.2.2.2.2.1), show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (off := 240) (by decide)]) h240r.1 h240r.2.1 h240r.2.2 (by decide)
          obtain ⟨mid, rd4, hpcmid, hmd4, hrd4⟩ := step_br_ex (regions := regions) (s := d3) (idx := 1273) (target := 1534) (by omega) hpcd3 dec_1273 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
            (by dsimp only [execInstrBr]; rw [hx6_d3, show rdW d2 (sb + 240) = rdW sub (sb + 240) by simp [rdW, MachineState.getMem, hmd2, hmd1], h240_sub, getReg_x0]; simp only [beq_self_eq_true, ite_true, hpcd3]; rw [show (1044 : BitVec 13) = BitVec.ofNat 13 1044 from rfl]; exact congrArg d3.setPC (pc_branch_fwd (idx := 1273) (target := 1534) (off := 1044) (by decide) (by decide)))
          have hmmid_sub : mid.mem = sub.mem := hmd4.trans (hmd3.trans (hmd2.trans hmd1))
          have hcs_mid : ∀ r, IsCalleeSaved r → r ≠ .x1 → mid.getReg r = t2.getReg r := fun r hr h1 => by
            have hn : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
            exact (hrd4 r).trans ((hrd3 r hn.2).trans ((hrd2 r).trans ((hrd1 r hn.1).trans (hregsub r hr h1))))
          have hmem_mid_t2 : MemExcept t2 mid (EnumSubMod eBase k L sb tb (j' + 1)) :=
            (hmemsub.mono fun _ h => enumSubMod_mono (by omega) h).trans (MemExcept.of_mem_eq hmmid_sub _)
          have he_pres : ∀ bank t, (bank = 0 ∨ bank = 2 ∨ bank = 3 ∨ bank = 4) → j' < t → bank * k + t < 5 * k + 1 → (bank = 4 ∨ t < k) →
              readE mid eBase k L bank t = readE t2 eBase k L bank t := fun bank t hbk hjt hbi ht => by
            have hle := eAddr_le_end (eBase := eBase) (L := L) hbi
            exact (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmmid_sub]).trans
              (getS_congr fun l hl => hmemsub _ (by omega) (not_enumSubMod_e_gt hL24 (by omega) hbk hjt hbi ht ctx.he_tb ctx.he_hdr hl))
          have r_disp := GuardedRunsLe.of_exact (((rd1.thenDo rd2).thenDo rd3).thenDo rd4)
          have hu_child_eq := enum_ellip_u_step B ctx.hdet hk1 hjk x0 (readXVec t2 eBase k L) hxj2 htail2
          have hc_le : ((cChildSub + 8 : Nat) : ℝ) ≤ childB cur := by
            dsimp only [childB, fresh, tryLeaf, tryInt, tailUp] at hcChildSub_le ⊢
            rw [hu_child_eq] at hcChildSub_le
            push_cast; linarith
          refine ⟨mid, midBest, cChildSub + 8, (rsub_c.thenDo r_disp).mono (by omega) (by omega), hc_le,
            hpcmid, hcs_mid, hmem_mid_t2,
            by simp [rdW, MachineState.getMem, hmmid_sub]; exact h112_sub,
            (he_pres 0 (j' + 1) (Or.inl rfl) (by omega) (by omega) (Or.inr hjk)).trans hxj2,
            (he_pres 3 (j' + 1) (Or.inr (Or.inr (Or.inl rfl))) (by omega) (by omega) (Or.inr hjk)).trans hhi2,
            (he_pres 4 (j' + 1 + 1) (Or.inr (Or.inr (Or.inr rfl))) (by omega) (by omega) (Or.inl rfl)).trans hf2,
            fun t ht => (he_pres 0 t.val (Or.inl rfl) (by omega) (by omega) (Or.inr t.isLt)).trans (htail2 t ht),
            (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmmid_sub]).trans hbest_sub,
            hmbp, hmble,
            by convert hbx_ne_sub using 1; funext u; exact getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmmid_sub],
            by convert hbx_qf_sub using 2; funext u; exact getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmmid_sub],
            fun t => by convert hbx_bnd_sub t using 2; exact getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmmid_sub],
            fun y hy hmy hyj => hcov_sub y hy (fun t ht => by
              by_cases heq : t.val = j' + 1
              · have : t = ⟨j' + 1, hjk⟩ := Fin.ext heq; rw [this, hyj]; unfold readXVec; exact hxj2.symm
              · rw [hmy t (by omega), htail2 t (by omega)])⟩)
    have haJ_pos : 0 < aJ := by
      have hd1R : (0 : ℝ) < (bD G 1 : ℝ) := by exact_mod_cast bD_gram_pos B ctx.hdet (by omega)
      have hd_jR : (0 : ℝ) < (bD G (j' + 1) : ℝ) := by exact_mod_cast bD_gram_pos B ctx.hdet (by omega)
      have hd_jp1R : (0 : ℝ) < (bD G (j' + 1 + 1) : ℝ) := by exact_mod_cast bD_gram_pos B ctx.hdet (by omega)
      exact Real.sqrt_pos.mpr (by positivity)
    have haJ_le : aJ ≤ (alphaSqrtNum (j' + 1) : ℝ) / 1000 :=
      enum_ellip_a_le B ctx.hdet hk28 hjk (by omega) ctx.hred ctx.hlov
    have huJ_pos : 0 < uJ := enum_ellip_u_pos B ctx.hdet hk1 hjk hf_pos hf_tail
    have hstep_ellip := ellipPoly_step_le (fresh := fresh) (tryLeaf := tryLeaf) (tryInt := tryInt) (tailUp := tailUp)
      (j := j') (by omega : j' + 1 < 16) haJ_pos haJ_le huJ_pos (Finset.Icc lo hi)
      (fun t ht => by
        have hmem := Finset.mem_Icc.mp ht
        exact enum_ellip_mem_le B ctx.hdet hk1 hjk hf_pos hf_tail hmem.1 hmem.2)
    have hsum_eq : ∑ t ∈ Finset.Icc lo hi, (((cEnTry1 k L + cEnTry2 L + cEnStep L : Nat) : ℝ) + childB t) =
        ∑ t ∈ Finset.Icc lo hi, ((tryInt : ℝ) +
          ellipPoly fresh tryLeaf tryInt tailUp j' (uJ - ((t : ℝ) - cJ) ^ 2 / aJ ^ 2)) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [childB, tryInt]; push_cast; ring
    have hcSub_ellip : (cSub : ℝ) ≤ ellipPoly fresh tryLeaf tryInt tailUp (j' + 1) uJ := by
      dsimp only [fresh, tailUp] at hstep_ellip ⊢
      linarith [hcSub_le, hsum_eq, hstep_ellip]
    exact ⟨sf, bestSq', cSub, rsub, hcSub_ellip, hpcf, hregf, hmemf, h112_f, h240_f, hbest_f,
      hbp_f, hble_f, hbx_ne_f, hbx_qf_f, hbx_bnd_f, hcov_f⟩

-- =====================================================================
-- 7. Top-level exact enumeration (`run_enum_run`, 1200..1895)
-- =====================================================================

private theorem qform_e0_eq_bD1 {k : Nat} (B : Fin k → Fin k → Int) (hk : 0 < k) :
    qform (gramMat B) (fun t : Fin k => if t.val = 0 then 1 else 0) = bD (gramMat B) 1 := by
  let e0 : Fin k → Int := fun t => if t.val = 0 then 1 else 0
  have h1 : qform (gramMat B) e0 = (gramMat B) ⟨0, hk⟩ ⟨0, hk⟩ := by
    unfold qform
    rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
    · rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
      · simp [e0]
      · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [e0, this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i _ hi; refine Finset.sum_eq_zero fun j _ => ?_
      have : i.val ≠ 0 := fun h => hi (Fin.ext h); simp [e0, this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [h1, ← minorB_zero (gramMat B) hk hk, minorB_diag (gramMat B) hk]

private theorem not_enumMod_sb {eBase k L sb tb : Nat} (hL24 : L = 24)
    (he_hdr : eBase + (5 * k + 1) * (8 * L) ≤ sb ∨ sb + 256 ≤ eBase)
    (htb_hdr : tb + 48 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb) :
    ¬EnumMod eBase k L sb tb sb := by
  simp only [EnumMod, EnumTmp, EnumHdr, InRange, hL24] at he_hdr htb_hdr ⊢
  rintro (h | h | h)
  · rcases he_hdr with h1 | h1 <;> omega
  · rcases htb_hdr with h1 | h1 <;> omega
  · omega

set_option maxHeartbeats 800000 in
/-- Full top-level exact SVP enumeration (`enum_run`, `1200..1895`): finds a provably shortest nonzero lattice vector! -/
theorem run_enum_run {regions : MemoryRegions} {bBase mBase eBase k L sb tb ret k1 : Nat}
    {B : Fin k → Fin k → Int} (ctx : EnumCtx regions bBase mBase eBase k L sb tb B)
    (hk1_pos : 1 ≤ k1) (hk1_le : k1 ≤ k) (hk1_16 : k1 ≤ 16)
    (hret : 4096 + 4 * ret < 2 ^ 64) {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1200))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 k1)
    (hinv : EnumInv ctx s) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (cEnum k L k1) (cEnum k L k1) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (fun a => EnumMod eBase k L sb tb a ∨ a = sb) ∧
      readBestVec sf eBase k L ≠ 0 ∧
      (∀ y : Fin k → Int, y ≠ 0 → (∀ t : Fin k, k1 ≤ t.val → y t = 0) →
        qform (gramMat B) (readBestVec sf eBase k L) ≤ qform (gramMat B) y) ∧
      (∀ t : Fin k, |readBestVec sf eBase k L t| ≤ 2 ^ 57) := by
  let G := gramMat B
  have hL24 := ctx.hL24; have hk1 := ctx.hk1; have hk28 := ctx.hk28; have hLpos : 0 < L := by omega
  have he_tb := ctx.he_tb; have he_hdr := ctx.he_hdr; have hm_tb := ctx.hm_tb; have hm_hdr := ctx.hm_hdr; have htb_hdr := ctx.htb_hdr
  have hh_lt := ctx.hhdr.lt_pow64
  have h0r := ctx.hhdr.toRead.word (show 0 < 32 by decide)
  have h0w := ctx.hhdr.word (show 0 < 32 by decide)
  have h112r := ctx.hhdr.toRead.word (show 14 < 32 by decide)
  have h112w := ctx.hhdr.word (show 14 < 32 by decide)
  have h240w := ctx.hhdr.word (show 30 < 32 by decide)
  have hhe : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by
    have h := ctx.he.lt_pow64; rwa [show 8 * ((5 * k + 1) * L) = (5 * k + 1) * (8 * L) by ring] at h
  have hhm : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
    have h := ctx.hm.lt_pow64; rwa [show 8 * (k * (k + 1) / 2 * L) = k * (k + 1) / 2 * (8 * L) by ring] at h
  have hta_lt := ctx.h_ta.lt_pow64; have hbest_lt := ctx.h_best.lt_pow64; have hto_lt := ctx.h_tone.lt_pow64
  have h_ta_L : BufOk regions tb L true := by simpa using ctx.h_ta.sub (off := 0) (n := L) (by omega)
  have hd1_pos : 0 < bD G 1 := bD_gram_pos B ctx.hdet (by omega)
  have hdk1_pos : 0 < bD G k1 := bD_gram_pos B ctx.hdet hk1_le
  have hd1_le : bD G 1 ≤ 2 ^ 51 := by simpa using enum_bD_le B ctx.hdet ctx.hgs (by omega : 1 ≤ k)
  have hdk1_le : bD G k1 ≤ 2 ^ 816 := (enum_bD_le B ctx.hdet ctx.hgs hk1_le).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  -- 1200: SD x21 x1 0 -> save return address at sb
  obtain ⟨s0, r0, hpcs0, hwrs0, hfrs0, hrs0⟩ := step_sd_ex (regions := regions) (s := s) (idx := 1200) (addr := sb) (by omega) hpc dec_1200
    (by rw [hinv.2.2.2.2.1, sext12_zero, BitVec.add_zero]) (by simpa using h0w.1) (by simpa using h0w.2.1) (by simpa using h0w.2.2)
  have hsb_s0 : rdW s0 sb = BitVec.ofNat 64 (4096 + 4 * ret) := hwrs0.trans hra
  have hmem_s0 : MemExcept s s0 (fun a => a = sb) := fun a ha hn => hfrs0 a ha hn
  -- 1201..1211: bi_copy(T_BEST=16, M[0][0], L) -> T_BEST = bD G 1
  obtain ⟨a1, ra1, hpca1, hma1, hx28_a1, hra1⟩ := step_alu_ex (regions := regions) (s := s0) (idx := 1201) (rd := .x28) (val := 1#64) (by omega) hpcs0 dec_1201 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx28_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 1202) (rd := .x28) (val := 0#64) (by omega) hpca1 dec_1202 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, hx28_a1]; congr 2) (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx28_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 1203) (rd := .x28) (val := 0#64) (by omega) hpca2 dec_1203 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a2]; congr 2) (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx28_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 1204) (rd := .x28) (val := 0#64) (by omega) hpca3 dec_1204 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a3, getReg_x0]; congr 2) (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx28_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 1205) (rd := .x28) (val := 0#64) (by omega) hpca4 dec_1205 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a4, BitVec.zero_mul]) (by decide)
  obtain ⟨a6, ra6, hpca6, hma6, hx11_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 1206) (rd := .x11) (val := BitVec.ofNat 64 (triAddr mBase L 0 0)) (by omega) hpca5 dec_1206 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra5 .x24 (by decide)).trans ((hra4 .x24 (by decide)).trans ((hra3 .x24 (by decide)).trans ((hra2 .x24 (by decide)).trans ((hra1 .x24 (by decide)).trans ((hrs0 .x24).trans hinv.2.2.2.2.2.2.2.1))))), hx28_a5, BitVec.add_zero]; simp [triAddr, triIdx]) (by decide)
  have hcs_a6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a6.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hra6 r hn.1).trans ((hra5 r hn.2).trans ((hra4 r hn.2).trans ((hra3 r hn.2).trans ((hra2 r hn.2).trans ((hra1 r hn.2).trans (hrs0 r))))))
  obtain ⟨a7, ra7, hpca7, hma7, hx10_a7, hra7⟩ := step_alu_ex (regions := regions) (s := a6) (idx := 1207) (rd := .x10) (val := 16#64) (by omega) hpca6 dec_1207 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨a8, ra8, hpca8, hma8, hx10_a8, hra8⟩ := step_alu_ex (regions := regions) (s := a7) (idx := 1208) (rd := .x10) (val := BitVec.ofNat 64 (16 * (8 * L))) (by omega) hpca7 dec_1208 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a7, (hra7 .x18 (by decide)).trans ((hcs_a6 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1), show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨a9, ra9, hpca9, hma9, hx10_a9, hra9⟩ := step_alu_ex (regions := regions) (s := a8) (idx := 1209) (rd := .x10) (val := BitVec.ofNat 64 (tb + 16 * (8 * L))) (by omega) hpca8 dec_1209 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra8 .x22 (by decide)).trans ((hra7 .x22 (by decide)).trans ((hcs_a6 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)), hx10_a8, bv64_add]) (by decide)
  obtain ⟨a10, ra10, hpca10, hma10, hx12_a10, hra10⟩ := step_alu_ex (regions := regions) (s := a9) (idx := 1210) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpca9 dec_1210 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra9 .x9 (by decide)).trans ((hra8 .x9 (by decide)).trans ((hra7 .x9 (by decide)).trans ((hcs_a6 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨a11, ra11, hpca11, hma11, hx1_a11, hra11⟩ := step_jal_ex (regions := regions) (s := a10) (idx := 1211) (target := lbl_bi_copy) (by omega) hpca10 dec_1211 (pc_jal_bwd (off := 2092704) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hma11_s0 : a11.mem = s0.mem := hma11.trans (hma10.trans (hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))))))
  have hdisj_b0 : tb + 16 * (8 * L) + 8 * L ≤ triAddr mBase L 0 0 ∨ triAddr mBase L 0 0 + 8 * L ≤ tb + 16 * (8 * L) := by
    have hle := triAddr_le_end (mBase := mBase) (L := L) (show 0 < k by omega) le_rfl
    have hge := triAddr_ge mBase L 0 0
    rcases hm_tb with h|h <;> simp only [hL24] at h hle hge ⊢ <;> [right; left] <;> omega
  obtain ⟨bSt, rbSt, hpcbSt, hregbSt, hmembSt, _, hSbSt⟩ :=
    run_bi_copy ctx.h_best (triAddr_buf ctx.hm (by omega : 0 < k) le_rfl) (Or.inr hdisj_b0) (by omega) (by omega) hpca11 hx1_a11
      ((hra11 .x10 (by decide)).trans ((hra10 .x10 (by decide)).trans hx10_a9))
      ((hra11 .x11 (by decide)).trans ((hra10 .x11 (by decide)).trans ((hra9 .x11 (by decide)).trans ((hra8 .x11 (by decide)).trans ((hra7 .x11 (by decide)).trans hx11_a6)))))
      ((hra11 .x12 (by decide)).trans hx12_a10)
  have hcs_bSt : ∀ r, IsCalleeSaved r → r ≠ .x1 → bSt.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregbSt r hn.1).trans ((hra11 r h1).trans ((hra10 r hn.2.2).trans ((hra9 r hn.2.1).trans ((hra8 r hn.2.1).trans ((hra7 r hn.2.1).trans (hcs_a6 r hr h1))))))
  have hbest_bSt : getS bSt (tb + 16 * (8 * L)) L = bD G 1 := by
    have hle := triAddr_le_end (mBase := mBase) (L := L) (show 0 < k by omega) le_rfl
    have hge := triAddr_ge mBase L 0 0
    rw [hSbSt, show getS a11 (triAddr mBase L 0 0) L = getS s (triAddr mBase L 0 0) L from getS_congr fun l hl => by
      let a := triAddr mBase L 0 0 + 8 * l
      change rdW a11 a = rdW s a
      rw [show rdW a11 a = rdW s0 a by simp [rdW, MachineState.getMem, hma11_s0]]
      exact hmem_s0 a (by omega) (by dsimp only [a]; rcases hm_hdr with h|h <;> simp only [hL24] at h hle hge ⊢ <;> omega),
      hinv.2.2.2.2.2.2.2.2.2.2.2.2.2 0 0 (by omega) le_rfl, minorB_diag G (by omega)]
  have hmem_bSt_s0 : MemExcept s0 bSt (EnumMod eBase k L sb tb) :=
    (MemExcept.of_mem_eq hma11_s0 _).trans (MemExcept.of_memOnlyIn hmembSt fun a h1 h2 => Or.inr (Or.inl (Or.inl ⟨by omega, by omega⟩)))
  -- 1212..1234: sb+112 := 0; en_clr_loop
  obtain ⟨c1, rc1, hpcc1, hmc1, hx5_c1, hrc1⟩ := step_alu_ex (regions := regions) (s := bSt) (idx := 1212) (rd := .x5) (val := 0#64) (by omega) hpcbSt dec_1212 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨c2, rc2, hpcc2, hwrc2, hfrc2, hrc2⟩ := step_sd_ex (regions := regions) (s := c1) (idx := 1213) (addr := sb + 112) (by omega) hpcc1 dec_1213 (by rw [(hrc1 .x21 (by decide)).trans ((hcs_bSt .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1), show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112w.1 h112w.2.1 h112w.2.2
  have hcs_c2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → c2.getReg r = s.getReg r := fun r hr h1 =>
    (hrc2 r).trans ((hrc1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans (hcs_bSt r hr h1))
  have hmem_c2_bSt : MemExcept bSt c2 (EnumMod eBase k L sb tb) := fun a ha hn => by
    rw [hfrc2 a ha (fun heq => hn (Or.inr (Or.inr (by simp [EnumHdr, heq]))))]; simp [rdW, MachineState.getMem, hmc1]
  obtain ⟨clSt, rcl, hpccl, hregcl, hmemcl, hcl_zero⟩ :=
    en_clr_loop ctx.he ctx.hhdr (by omega) hk28 ctx.he_hdr k 0 c2 (by omega) hpcc2
      ((hcs_c2 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1)
      ((hcs_c2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1)
      ((hcs_c2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)
      ((hcs_c2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1)
      ((hcs_c2 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1)
      (by rw [hwrc2, hx5_c1]) (fun _ hu => by omega)
  have hcs_cl : ∀ r, IsCalleeSaved r → r ≠ .x1 → clSt.getReg r = s.getReg r := fun r hr h1 =>
    (hregcl r hr h1).trans (hcs_c2 r hr h1)
  have hmem_c2_bSt' : MemExcept bSt c2 (fun a => InRange a eBase (eBase + (2 * k) * (8 * L)) ∨ a = sb + 112) := fun a ha hn => by
    rw [hfrc2 a ha (fun heq => hn (Or.inr heq))]; simp [rdW, MachineState.getMem, hmc1]
  have hmem_cl_bSt : MemExcept bSt clSt (fun a => InRange a eBase (eBase + (2 * k) * (8 * L)) ∨ a = sb + 112) :=
    hmem_c2_bSt'.trans hmemcl
  have hmem_cl_s0 : MemExcept s0 clSt (EnumMod eBase k L sb tb) :=
    hmem_bSt_s0.trans (hmem_cl_bSt.mono fun a ha => by
      rcases ha with h|h
      · exact Or.inl ⟨h.1, h.2.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)⟩
      · exact Or.inr (Or.inr (by simp [EnumHdr, h])))
  -- 1235..1244: bi_copy(&best_x[0], T_ONE, L) -> best_x = e0
  obtain ⟨e1, re1, hpce1, hme1, hx28_e1, hre1⟩ := step_alu_ex (regions := regions) (s := clSt) (idx := 1235) (rd := .x28) (val := 1#64) (by omega) hpccl dec_1235 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx28_e2, hre2⟩ := step_alu_ex (regions := regions) (s := e1) (idx := 1236) (rd := .x28) (val := BitVec.ofNat 64 1 * BitVec.ofNat 64 k) (by omega) hpce1 dec_1236 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_e1, (hre1 .x8 (by decide)).trans ((hcs_cl .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1)]) (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hx28_e3, hre3⟩ := step_alu_ex (regions := regions) (s := e2) (idx := 1237) (rd := .x28) (val := BitVec.ofNat 64 1 * BitVec.ofNat 64 k + BitVec.ofNat 64 0) (by omega) hpce2 dec_1237 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_e2, getReg_x0]) (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx28_e4, hre4⟩ := step_alu_ex (regions := regions) (s := e3) (idx := 1238) (rd := .x28) (val := (BitVec.ofNat 64 1 * BitVec.ofNat 64 k + BitVec.ofNat 64 0) * BitVec.ofNat 64 (8 * L)) (by omega) hpce3 dec_1238 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_e3, (hre3 .x18 (by decide)).trans ((hre2 .x18 (by decide)).trans ((hre1 .x18 (by decide)).trans ((hcs_cl .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)))]) (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx10_e5, hre5⟩ := step_alu_ex (regions := regions) (s := e4) (idx := 1239) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 1 0)) (by omega) hpce4 dec_1239 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre4 .x23 (by decide)).trans ((hre3 .x23 (by decide)).trans ((hre2 .x23 (by decide)).trans ((hre1 .x23 (by decide)).trans ((hcs_cl .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1)))), hx28_e4, bv64_eAddr_eq]) (by decide)
  have hcs_e5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → e5.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x10 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hre5 r hn.1).trans ((hre4 r hn.2).trans ((hre3 r hn.2).trans ((hre2 r hn.2).trans ((hre1 r hn.2).trans (hcs_cl r hr h1)))))
  obtain ⟨e6, re6, hpce6, hme6, hx11_e6, hre6⟩ := step_alu_ex (regions := regions) (s := e5) (idx := 1240) (rd := .x11) (val := 30#64) (by omega) hpce5 dec_1240 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨e7, re7, hpce7, hme7, hx11_e7, hre7⟩ := step_alu_ex (regions := regions) (s := e6) (idx := 1241) (rd := .x11) (val := BitVec.ofNat 64 (30 * (8 * L))) (by omega) hpce6 dec_1241 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_e6, (hre6 .x18 (by decide)).trans ((hcs_e5 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1), show (30#64 : BitVec 64) = BitVec.ofNat 64 30 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨e8, re8, hpce8, hme8, hx11_e8, hre8⟩ := step_alu_ex (regions := regions) (s := e7) (idx := 1242) (rd := .x11) (val := BitVec.ofNat 64 (tb + 30 * (8 * L))) (by omega) hpce7 dec_1242 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre7 .x22 (by decide)).trans ((hre6 .x22 (by decide)).trans ((hcs_e5 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)), hx11_e7, bv64_add]) (by decide)
  obtain ⟨e9, re9, hpce9, hme9, hx12_e9, hre9⟩ := step_alu_ex (regions := regions) (s := e8) (idx := 1243) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpce8 dec_1243 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre8 .x9 (by decide)).trans ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hcs_e5 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨e10, re10, hpce10, hme10, hx1_e10, hre10⟩ := step_jal_ex (regions := regions) (s := e9) (idx := 1244) (target := lbl_bi_copy) (by omega) hpce9 dec_1244 (pc_jal_bwd (off := 2092572) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hme10_cl : e10.mem = clSt.mem := hme10.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1))))))))
  obtain ⟨bxSt, rbxSt, hpcbxSt, hregbxSt, hmembxSt, _, hSbxSt⟩ :=
    run_bi_copy (eAddr_buf ctx.he (show 1 * k + 0 < 5 * k + 1 by omega)) ctx.h_tone
      (Or.inr (eAddr_disj_slot ctx.he_tb (show 1 * k + 0 < 5 * k + 1 by omega) (slot := 30) (w := 8) (by decide))) (by omega) (by omega) hpce10 hx1_e10
      ((hre10 .x10 (by decide)).trans ((hre9 .x10 (by decide)).trans ((hre8 .x10 (by decide)).trans ((hre7 .x10 (by decide)).trans ((hre6 .x10 (by decide)).trans hx10_e5)))))
      ((hre10 .x11 (by decide)).trans ((hre9 .x11 (by decide)).trans hx11_e8))
      ((hre10 .x12 (by decide)).trans hx12_e9)
  have hcs_bxSt : ∀ r, IsCalleeSaved r → r ≠ .x1 → bxSt.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregbxSt r hn.1).trans ((hre10 r h1).trans ((hre9 r hn.2.2).trans ((hre8 r hn.2.1).trans ((hre7 r hn.2.1).trans ((hre6 r hn.2.1).trans (hcs_e5 r hr h1))))))
  have hmem_bxSt_s0 : MemExcept s0 bxSt (EnumMod eBase k L sb tb) :=
    hmem_cl_s0.trans ((MemExcept.of_mem_eq hme10_cl _).trans (MemExcept.of_memOnlyIn hmembxSt fun a h1 h2 =>
      Or.inl ⟨(eAddr_ge eBase k L 1 0).trans h1, h2.trans_le (eAddr_le_end (show 1 * k + 0 < 5 * k + 1 by omega))⟩))
  have hbx_bxSt : readBestVec bxSt eBase k L = fun t => if t.val = 0 then 1 else 0 := by
    funext t
    by_cases ht0 : t.val = 0
    · simp only [ht0, ite_true]; unfold readBestVec readE; rw [ht0, hSbxSt]
      have htone : getS e10 (tb + 30 * (8 * L)) L = 1 := by
        rw [show getS e10 (tb + 30 * (8 * L)) L = getS s (tb + 30 * (8 * L)) L from getS_congr fun l hl => by
          let a := tb + 30 * (8 * L) + 8 * l
          change rdW e10 a = rdW s a
          rw [show rdW e10 a = rdW clSt a by simp [rdW, MachineState.getMem, hme10_cl],
              hmem_cl_s0 a (by omega) (not_enumMod_tone ctx.he_tb ctx.htb_hdr hl)]
          exact hmem_s0 a (by omega) (by dsimp only [a]; rcases htb_hdr with h|h <;> simp only [hL24] at h ⊢ <;> omega), hinv.2.2.2.2.2.2.2.2.2.2.2.1]
      exact htone
    · simp only [ht0, ite_false]; unfold readBestVec readE
      have hle := eAddr_le_end (eBase := eBase) (L := L) (show 1 * k + t.val < 5 * k + 1 by omega)
      rw [hmembxSt.getS_eq (by omega) (eAddr_disj_eAddr (show 1 * k + t.val ≠ 1 * k + 0 by omega)),
          show getS e10 (eAddr eBase k L 1 t.val) L = readE clSt eBase k L 1 t.val from
            getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hme10_cl]]
      exact (hcl_zero t.val t.isLt).2
  have hbest_bxSt : getS bxSt (tb + 16 * (8 * L)) L = bD G 1 := by
    have hdisj := eAddr_disj_slot ctx.he_tb (show 1 * k + 0 < 5 * k + 1 by omega) (slot := 16) (w := 8) (by decide)
    rw [hmembxSt.getS_eq (by omega) (hdisj.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        show getS e10 (tb + 16 * (8 * L)) L = getS bSt (tb + 16 * (8 * L)) L from getS_congr fun l hl => by
          let a := tb + 16 * (8 * L) + 8 * l
          change rdW e10 a = rdW bSt a
          rw [show rdW e10 a = rdW clSt a by simp [rdW, MachineState.getMem, hme10_cl]]
          exact hmem_cl_bSt a (by omega) (by dsimp only [a]; simp only [InRange, hL24] at he_tb htb_hdr ⊢; rintro (h|h) <;> [rcases he_tb with h1|h1 <;> omega; rcases htb_hdr with h1|h1 <;> omega]),
        hbest_bSt]
  -- 1245..1257: bi_mul_s(T_A=0, T_BEST=16, M[k1-1][k1-1], L) -> T_A = bD G 1 * bD G k11
  obtain ⟨m1, rm1, hpcm1, hmm1, hx5_m1, hrm1⟩ := step_alu_ex (regions := regions) (s := bxSt) (idx := 1245) (rd := .x5) (val := BitVec.ofNat 64 (k1 - 1)) (by omega) hpcbxSt dec_1245 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hcs_bxSt .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26, bv64_add_4095_en hk1_pos (by omega)]) (by decide)
  obtain ⟨m2, rm2, hpcm2, hmm2, hx28_m2, hrm2⟩ := step_alu_ex (regions := regions) (s := m1) (idx := 1246) (rd := .x28) (val := BitVec.ofNat 64 (k1 - 1) + 1#64) (by omega) hpcm1 dec_1246 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_m1, sext12_one]) (by decide)
  obtain ⟨m3, rm3, hpcm3, hmm3, hx28_m3, hrm3⟩ := step_alu_ex (regions := regions) (s := m2) (idx := 1247) (rd := .x28) (val := BitVec.ofNat 64 (k1 - 1) * (BitVec.ofNat 64 (k1 - 1) + 1#64)) (by omega) hpcm2 dec_1247 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm2 .x5 (by decide)).trans hx5_m1, hx28_m2]) (by decide)
  obtain ⟨m4, rm4, hpcm4, hmm4, hx28_m4, hrm4⟩ := step_alu_ex (regions := regions) (s := m3) (idx := 1248) (rd := .x28) (val := (BitVec.ofNat 64 (k1 - 1) * (BitVec.ofNat 64 (k1 - 1) + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpcm3 dec_1248 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m3]) (by decide)
  obtain ⟨m5, rm5, hpcm5, hmm5, hx28_m5, hrm5⟩ := step_alu_ex (regions := regions) (s := m4) (idx := 1249) (rd := .x28) (val := (BitVec.ofNat 64 (k1 - 1) * (BitVec.ofNat 64 (k1 - 1) + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 (k1 - 1)) (by omega) hpcm4 dec_1249 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m4, (hrm4 .x5 (by decide)).trans ((hrm3 .x5 (by decide)).trans ((hrm2 .x5 (by decide)).trans hx5_m1))]) (by decide)
  obtain ⟨m6, rm6, hpcm6, hmm6, hx28_m6, hrm6⟩ := step_alu_ex (regions := regions) (s := m5) (idx := 1250) (rd := .x28) (val := BitVec.ofNat 64 (triIdx (k1 - 1) (k1 - 1) * (8 * L))) (by omega) hpcm5 dec_1250 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m5, (hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans ((hcs_bxSt .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1))))), bv64_triIdx_mul8L (by omega) le_rfl (by omega)]) (by decide)
  obtain ⟨m7, rm7, hpcm7, hmm7, hx12_m7, hrm7⟩ := step_alu_ex (regions := regions) (s := m6) (idx := 1251) (rd := .x12) (val := BitVec.ofNat 64 (triAddr mBase L (k1 - 1) (k1 - 1))) (by omega) hpcm6 dec_1251 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm6 .x24 (by decide)).trans ((hrm5 .x24 (by decide)).trans ((hrm4 .x24 (by decide)).trans ((hrm3 .x24 (by decide)).trans ((hrm2 .x24 (by decide)).trans ((hrm1 .x24 (by decide)).trans ((hcs_bxSt .x24 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.1)))))), hx28_m6, bv64_add]; rfl) (by decide)
  have hcs_m7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m7.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x12 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrm7 r hn.2.1).trans ((hrm6 r hn.2.2).trans ((hrm5 r hn.2.2).trans ((hrm4 r hn.2.2).trans ((hrm3 r hn.2.2).trans ((hrm2 r hn.2.2).trans ((hrm1 r hn.1).trans (hcs_bxSt r hr h1)))))))
  obtain ⟨m8, rm8, hpcm8, hmm8, hx10_m8, hrm8⟩ := step_alu_ex (regions := regions) (s := m7) (idx := 1252) (rd := .x10) (val := BitVec.ofNat 64 tb) (by omega) hpcm7 dec_1252 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hcs_m7 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨m9, rm9, hpcm9, hmm9, hx11_m9, hrm9⟩ := step_alu_ex (regions := regions) (s := m8) (idx := 1253) (rd := .x11) (val := 16#64) (by omega) hpcm8 dec_1253 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨m10, rm10, hpcm10, hmm10, hx11_m10, hrm10⟩ := step_alu_ex (regions := regions) (s := m9) (idx := 1254) (rd := .x11) (val := BitVec.ofNat 64 (16 * (8 * L))) (by omega) hpcm9 dec_1254 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_m9, (hrm9 .x18 (by decide)).trans ((hrm8 .x18 (by decide)).trans ((hcs_m7 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)), show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨m11, rm11, hpcm11, hmm11, hx11_m11, hrm11⟩ := step_alu_ex (regions := regions) (s := m10) (idx := 1255) (rd := .x11) (val := BitVec.ofNat 64 (tb + 16 * (8 * L))) (by omega) hpcm10 dec_1255 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm10 .x22 (by decide)).trans ((hrm9 .x22 (by decide)).trans ((hrm8 .x22 (by decide)).trans ((hcs_m7 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1))), hx11_m10, bv64_add]) (by decide)
  obtain ⟨m12, rm12, hpcm12, hmm12, hx13_m12, hrm12⟩ := step_alu_ex (regions := regions) (s := m11) (idx := 1256) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcm11 dec_1256 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm11 .x9 (by decide)).trans ((hrm10 .x9 (by decide)).trans ((hrm9 .x9 (by decide)).trans ((hrm8 .x9 (by decide)).trans ((hcs_m7 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1)))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨m13, rm13, hpcm13, hmm13, hx1_m13, hrm13⟩ := step_jal_ex (regions := regions) (s := m12) (idx := 1257) (target := lbl_bi_mul_s) (by omega) hpcm12 dec_1257 (pc_jal_bwd (off := 2093200) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
  have hmm13_bx : m13.mem = bxSt.mem := hmm13.trans (hmm12.trans (hmm11.trans (hmm10.trans (hmm9.trans (hmm8.trans (hmm7.trans (hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1)))))))))))
  have hcs_m13 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m13.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrm13 r h1).trans ((hrm12 r hn.2.2).trans ((hrm11 r hn.2.1).trans ((hrm10 r hn.2.1).trans ((hrm9 r hn.2.1).trans ((hrm8 r hn.1).trans (hcs_m7 r hr h1))))))
  have hm_le_k1 := triAddr_le_end (mBase := mBase) (L := L) (show k1 - 1 < k by omega) le_rfl
  have hm_ge_k1 := triAddr_ge mBase L (k1 - 1) (k1 - 1)
  obtain ⟨mulSt, rmul, hpcmul, hregmul, hmemmul, hSmul⟩ :=
    run_bi_mul_s ctx.h_ta ctx.h_best.toRead (triAddr_buf ctx.hm (by omega) le_rfl) ctx.h_sa ctx.h_sb ctx.hhdr hLpos (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega))
      (ctx.hm_tb.elim (fun h => Or.inr (by simp only [hL24] at h hm_le_k1 hm_ge_k1 ⊢; omega)) (fun h => Or.inl (by simp only [hL24] at h hm_le_k1 hm_ge_k1 ⊢; omega)))
      (ctx.hm_tb.elim (fun h => Or.inr (by simp only [hL24] at h hm_le_k1 hm_ge_k1 ⊢; omega)) (fun h => Or.inl (by simp only [hL24] at h hm_le_k1 hm_ge_k1 ⊢; omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
      (ctx.hm_hdr.elim (fun h => Or.inl (by simp only [hL24] at h hm_le_k1 hm_ge_k1 ⊢; omega)) (fun h => Or.inr (by simp only [hL24] at h hm_le_k1 hm_ge_k1 ⊢; omega)))
      hpcm13 hx1_m13
      ((hrm13 .x10 (by decide)).trans ((hrm12 .x10 (by decide)).trans ((hrm11 .x10 (by decide)).trans ((hrm10 .x10 (by decide)).trans ((hrm9 .x10 (by decide)).trans hx10_m8)))))
      ((hrm13 .x11 (by decide)).trans ((hrm12 .x11 (by decide)).trans hx11_m11))
      ((hrm13 .x12 (by decide)).trans ((hrm12 .x12 (by decide)).trans ((hrm11 .x12 (by decide)).trans ((hrm10 .x12 (by decide)).trans ((hrm9 .x12 (by decide)).trans ((hrm8 .x12 (by decide)).trans hx12_m7))))))
      ((hrm13 .x13 (by decide)).trans hx13_m12)
      ((hcs_m13 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)
      ((hcs_m13 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1)
      ((hcs_m13 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1)
  have hcs_mul : ∀ r, IsCalleeSaved r → r ≠ .x1 → mulSt.getReg r = s.getReg r := fun r hr h1 =>
    (hregmul r hr).trans (hcs_m13 r hr h1)
  have hTA_mul_2L : getS mulSt tb (2 * L) = bD G 1 * bD G k1 := by
    have h1 : getS m13 (tb + 16 * (8 * L)) L = bD G 1 :=
      (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmm13_bx]).trans hbest_bxSt
    have h2 : getS m13 (triAddr mBase L (k1 - 1) (k1 - 1)) L = bD G k1 := by
      rw [show getS m13 (triAddr mBase L (k1 - 1) (k1 - 1)) L = getS s (triAddr mBase L (k1 - 1) (k1 - 1)) L from getS_congr fun l hl => by
        let a := triAddr mBase L (k1 - 1) (k1 - 1) + 8 * l
        change rdW m13 a = rdW s a
        rw [show rdW m13 a = rdW bxSt a by simp [rdW, MachineState.getMem, hmm13_bx],
            hmem_bxSt_s0 a (by omega) (not_enumMod_triAddr ctx.hm_e ctx.hm_tb ctx.hm_hdr (by omega) le_rfl hl)]
        exact hmem_s0 a (by omega) (by dsimp only [a]; rcases hm_hdr with h|h <;> simp only [hL24] at h hm_le_k1 hm_ge_k1 ⊢ <;> omega),
        hinv.2.2.2.2.2.2.2.2.2.2.2.2.2 (k1 - 1) (k1 - 1) (by omega) le_rfl, minorB_diag G (by omega), show k1 - 1 + 1 = k1 by omega]
    rw [hSmul, h1, h2]
  have hTA_mul_L : getS mulSt tb L = bD G 1 * bD G k1 := by
    have hle867 : bD G 1 * bD G k1 ≤ 2 ^ 867 := (mul_le_mul hd1_le hdk1_le hdk1_pos.le (by positivity)).trans (by rw [← pow_add])
    have h867_lt : (2 : Int) ^ 867 < 2 ^ (64 * L - 1) := by rw [hL24]; exact pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
    have hpos_p : 0 < bD G 1 * bD G k1 := mul_pos hd1_pos hdk1_pos
    have hpos767 : (0 : Int) ≤ 2 ^ (64 * L - 1) := by positivity
    exact getS_trunc_eq hLpos hTA_mul_2L (le_trans (neg_nonpos.mpr hpos767) hpos_p.le) (hle867.trans_lt h867_lt)
  have hmem_mul_bx : MemExcept bxSt mulSt (EnumMod eBase k L sb tb) :=
    (MemExcept.of_mem_eq hmm13_bx _).trans (hmemmul.mono fun a ha => by
      rcases ha with h|h|h
      · simp only [InRange] at h; exact Or.inr (Or.inl (Or.inl ⟨h.1, by omega⟩))
      · exact Or.inr (Or.inr (mulsHdr_to_enumHdr h))
      · simp only [InRange] at h; exact Or.inr (Or.inl (Or.inl ⟨by omega, by omega⟩)))
  -- 1258..1265: bi_copy(&f_arr[k1], T_A=0, L) -> f_arr[k1] = bD G 1 * bD G k1
  obtain ⟨f1, rf1, hpcf1, hmf1, hx28_f1, hrf1⟩ := step_alu_ex (regions := regions) (s := mulSt) (idx := 1258) (rd := .x28) (val := 4#64) (by omega) hpcmul dec_1258 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨f2, rf2, hpcf2, hmf2, hx28_f2, hrf2⟩ := step_alu_ex (regions := regions) (s := f1) (idx := 1259) (rd := .x28) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 k) (by omega) hpcf1 dec_1259 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_f1, (hrf1 .x8 (by decide)).trans ((hcs_mul .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1)]) (by decide)
  obtain ⟨f3, rf3, hpcf3, hmf3, hx28_f3, hrf3⟩ := step_alu_ex (regions := regions) (s := f2) (idx := 1260) (rd := .x28) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 k + BitVec.ofNat 64 k1) (by omega) hpcf2 dec_1260 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_f2, (hrf2 .x26 (by decide)).trans ((hrf1 .x26 (by decide)).trans ((hcs_mul .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26))]) (by decide)
  obtain ⟨f4, rf4, hpcf4, hmf4, hx28_f4, hrf4⟩ := step_alu_ex (regions := regions) (s := f3) (idx := 1261) (rd := .x28) (val := (BitVec.ofNat 64 4 * BitVec.ofNat 64 k + BitVec.ofNat 64 k1) * BitVec.ofNat 64 (8 * L)) (by omega) hpcf3 dec_1261 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_f3, (hrf3 .x18 (by decide)).trans ((hrf2 .x18 (by decide)).trans ((hrf1 .x18 (by decide)).trans ((hcs_mul .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1)))]) (by decide)
  obtain ⟨f5, rf5, hpcf5, hmf5, hx10_f5, hrf5⟩ := step_alu_ex (regions := regions) (s := f4) (idx := 1262) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 4 k1)) (by omega) hpcf4 dec_1262 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrf4 .x23 (by decide)).trans ((hrf3 .x23 (by decide)).trans ((hrf2 .x23 (by decide)).trans ((hrf1 .x23 (by decide)).trans ((hcs_mul .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1)))), hx28_f4, bv64_eAddr_eq]) (by decide)
  have hcs_f5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → f5.getReg r = s.getReg r := fun r hr h1 => by
    have hn : r ≠ .x10 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrf5 r hn.1).trans ((hrf4 r hn.2).trans ((hrf3 r hn.2).trans ((hrf2 r hn.2).trans ((hrf1 r hn.2).trans (hcs_mul r hr h1)))))
  obtain ⟨f6, rf6, hpcf6, hmf6, hx11_f6, hrf6⟩ := step_alu_ex (regions := regions) (s := f5) (idx := 1263) (rd := .x11) (val := BitVec.ofNat 64 tb) (by omega) hpcf5 dec_1263 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hcs_f5 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨f7, rf7, hpcf7, hmf7, hx12_f7, hrf7⟩ := step_alu_ex (regions := regions) (s := f6) (idx := 1264) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcf6 dec_1264 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrf6 .x9 (by decide)).trans ((hcs_f5 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨f8, rf8, hpcf8, hmf8, hx1_f8, hrf8⟩ := step_jal_ex (regions := regions) (s := f7) (idx := 1265) (target := lbl_bi_copy) (by omega) hpcf7 dec_1265 (pc_jal_bwd (off := 2092488) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hmf8_mul : f8.mem = mulSt.mem := hmf8.trans (hmf7.trans (hmf6.trans (hmf5.trans (hmf4.trans (hmf3.trans (hmf2.trans hmf1))))))
  obtain ⟨fkSt, rfk, hpcfk, hregfk, hmemfk, _, hSfk⟩ :=
    run_bi_copy (eAddr_buf ctx.he (show 4 * k + k1 < 5 * k + 1 by omega)) h_ta_L.toRead
      (Or.inr (by have h := eAddr_disj_slot ctx.he_tb (show 4 * k + k1 < 5 * k + 1 by omega) (slot := 0) (w := 8) (by decide); simpa using h)) (by omega) (by omega) hpcf8 hx1_f8
      ((hrf8 .x10 (by decide)).trans ((hrf7 .x10 (by decide)).trans ((hrf6 .x10 (by decide)).trans hx10_f5)))
      ((hrf8 .x11 (by decide)).trans ((hrf7 .x11 (by decide)).trans hx11_f6))
      ((hrf8 .x12 (by decide)).trans hx12_f7)
  have hcs_fk : ∀ r, IsCalleeSaved r → r ≠ .x1 → fkSt.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregfk r hn.1).trans ((hrf8 r h1).trans ((hrf7 r hn.2.2).trans ((hrf6 r hn.2.1).trans (hcs_f5 r hr h1))))
  have hfk_val : readE fkSt eBase k L 4 k1 = bD G 1 * bD G k1 := by
    unfold readE
    rw [hSfk, show getS f8 tb L = getS mulSt tb L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmf8_mul], hTA_mul_L]
  -- 1266..1269: sb+112 := k-1; sb+240 := 1
  obtain ⟨p1, rp1, hpcp1, hmp1, hx5_p1, hrp1⟩ := step_alu_ex (regions := regions) (s := fkSt) (idx := 1266) (rd := .x5) (val := BitVec.ofNat 64 (k1 - 1)) (by omega) hpcfk dec_1266 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hcs_fk .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26, bv64_add_4095_en hk1_pos (by omega)]) (by decide)
  obtain ⟨p2, rp2, hpcp2, hwrp2, hfrp2, hrp2⟩ := step_sd_ex (regions := regions) (s := p1) (idx := 1267) (addr := sb + 112) (by omega) hpcp1 dec_1267 (by rw [(hrp1 .x21 (by decide)).trans ((hcs_fk .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1), show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112w.1 h112w.2.1 h112w.2.2
  obtain ⟨p3, rp3, hpcp3, hmp3, hx5_p3, hrp3⟩ := step_alu_ex (regions := regions) (s := p2) (idx := 1268) (rd := .x5) (val := 1#64) (by omega) hpcp2 dec_1268 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
  obtain ⟨p4, rp4, hpcp4, hwrp4, hfrp4, hrp4⟩ := step_sd_ex (regions := regions) (s := p3) (idx := 1269) (addr := sb + 240) (by omega) hpcp3 dec_1269 (by rw [(hrp3 .x21 (by decide)).trans ((hrp2 .x21).trans ((hrp1 .x21 (by decide)).trans ((hcs_fk .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1))), show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (off := 240) (by decide)]) h240w.1 h240w.2.1 h240w.2.2
  have hcs_p4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → p4.getReg r = s.getReg r := fun r hr h1 => by
    have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrp4 r).trans ((hrp3 r h5).trans ((hrp2 r).trans ((hrp1 r h5).trans (hcs_fk r hr h1))))
  have hmem_p4_fk : MemExcept fkSt p4 (fun a => a = sb + 112 ∨ a = sb + 240) := fun a ha hn => by
    rw [hfrp4 a ha (fun heq => hn (Or.inr heq)), show rdW p3 a = rdW p2 a by simp [rdW, MachineState.getMem, hmp3],
        hfrp2 a ha (fun heq => hn (Or.inl heq))]; simp [rdW, MachineState.getMem, hmp1]
  have hmem_p4_s0 : MemExcept s0 p4 (EnumMod eBase k L sb tb) := by
    have h1 : MemExcept mulSt fkSt (EnumMod eBase k L sb tb) :=
      (MemExcept.of_mem_eq hmf8_mul _).trans (MemExcept.of_memOnlyIn hmemfk fun a h1 h2 =>
        Or.inl ⟨(eAddr_ge eBase k L 4 k1).trans h1, h2.trans_le (eAddr_le_end (show 4 * k + k1 < 5 * k + 1 by omega))⟩)
    have h2 : MemExcept fkSt p4 (EnumMod eBase k L sb tb) :=
      hmem_p4_fk.mono fun a ha => Or.inr (Or.inr (by rcases ha with h|h <;> simp [EnumHdr, h]))
    exact hmem_bxSt_s0.trans (hmem_mul_bx.trans (h1.trans h2))
  have hinv_p4 : EnumInv ctx p4 := by
    have hinv_s0 : EnumInv ctx s0 := by
      refine ⟨(hrs0 .x8).trans hinv.1, (hrs0 .x9).trans hinv.2.1, (hrs0 .x18).trans hinv.2.2.1,
        (hrs0 .x19).trans hinv.2.2.2.1, (hrs0 .x21).trans hinv.2.2.2.2.1, (hrs0 .x22).trans hinv.2.2.2.2.2.1,
        (hrs0 .x23).trans hinv.2.2.2.2.2.2.1, (hrs0 .x24).trans hinv.2.2.2.2.2.2.2.1, (hrs0 .x27).trans hinv.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
      · have htz_lt := ctx.h_tzero.lt_pow64
        exact (getS_congr fun l hl => hmem_s0 _ (by omega) (by rcases htb_hdr with h|h <;> simp only [hL24] at h ⊢ <;> omega)).trans hinv.2.2.2.2.2.2.2.2.2.1
      · have htz_lt := ctx.h_tzero.lt_pow64
        exact (getS_congr fun l hl => hmem_s0 _ (by omega) (by rcases htb_hdr with h|h <;> simp only [hL24] at h ⊢ <;> omega)).trans hinv.2.2.2.2.2.2.2.2.2.2.1
      · exact (getS_congr fun l hl => hmem_s0 _ (by omega) (by rcases htb_hdr with h|h <;> simp only [hL24] at h ⊢ <;> omega)).trans hinv.2.2.2.2.2.2.2.2.2.2.2.1
      · funext r c
        have hhb := ctx.hb.lt_pow64; have hle := bAddr_le_end_en (bBase := bBase) r.isLt c.isLt; have hge : bBase ≤ bAddr bBase k r.val c.val := Nat.le_add_right _ _
        let a := bAddr bBase k r.val c.val; change (rdW s0 a).toInt = _
        rw [hmem_s0 a (by omega) (by dsimp only [a]; rcases ctx.hb_hdr with h|h <;> omega)]
        exact congrFun (congrFun hinv.2.2.2.2.2.2.2.2.2.2.2.2.1 r) c
      · intro r c hr hc
        have hle := triAddr_le_end (mBase := mBase) (L := L) hr hc; have hge := triAddr_ge mBase L r c
        rw [show getS s0 (triAddr mBase L r c) L = getS s (triAddr mBase L r c) L from getS_congr fun l hl => hmem_s0 _ (by omega) (by rcases hm_hdr with h|h <;> simp only [hL24] at h hle hge ⊢ <;> omega)]
        exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2 r c hr hc
    exact enumInv_preserve hinv_s0 (fun r hr h1 => (hcs_p4 r hr h1).trans (hrs0 r).symm) hmem_p4_s0
  have hfk_p4 : readE p4 eBase k L 4 ((k1 - 1) + 1) = bD G 1 * bD G k1 := by
    rw [show k1 - 1 + 1 = k1 by omega]
    have hle := eAddr_le_end (eBase := eBase) (L := L) (show 4 * k + k1 < 5 * k + 1 by omega)
    have hdisj := eAddr_disj_hdr ctx.he_hdr (show 4 * k + k1 < 5 * k + 1 by omega)
    exact (getS_congr fun l hl => hmem_p4_fk _ (by omega) (by rintro (h|h) <;> omega)).trans hfk_val
  have hbest_p4 : getS p4 (tb + 16 * (8 * L)) L = bD G 1 := by
    have hdisj := eAddr_disj_slot ctx.he_tb (show 4 * k + k1 < 5 * k + 1 by omega) (slot := 16) (w := 8) (by decide)
    rw [show getS p4 (tb + 16 * (8 * L)) L = getS bxSt (tb + 16 * (8 * L)) L from getS_congr fun l hl => by
      let a := tb + 16 * (8 * L) + 8 * l
      change rdW p4 a = rdW bxSt a
      rw [hmem_p4_fk a (by omega) (by dsimp only [a]; rcases htb_hdr with h|h <;> simp only [hL24] at h ⊢ <;> omega),
          hmemfk.rdW_eq (by omega) (hdisj.elim (fun h => Or.inr (by dsimp only [a]; omega)) (fun h => Or.inl (by dsimp only [a]; omega))),
          show rdW f8 a = rdW mulSt a by simp [rdW, MachineState.getMem, hmf8_mul],
          hmemmul a (by omega) (by dsimp only [a]; simp only [InRange, MulsHdr, hL24] at htb_hdr ⊢; rintro (h|h|h) <;> first | omega | (rcases htb_hdr with h1|h1 <;> omega)),
          show rdW m13 a = rdW bxSt a by simp [rdW, MachineState.getMem, hmm13_bx]], hbest_bxSt]
  have hbx_p4 : readBestVec p4 eBase k L = fun t => if t.val = 0 then 1 else 0 := by
    rw [← hbx_bxSt]; funext u
    have hle := eAddr_le_end (eBase := eBase) (L := L) (show 1 * k + u.val < 5 * k + 1 by omega)
    have hge := eAddr_ge eBase k L 1 u.val
    have hdisj_h := eAddr_disj_hdr ctx.he_hdr (show 1 * k + u.val < 5 * k + 1 by omega)
    exact getS_congr fun l hl => by
      let a := eAddr eBase k L 1 u.val + 8 * l
      change rdW p4 a = rdW bxSt a
      rw [hmem_p4_fk a (by omega) (by dsimp only [a]; rintro (h|h) <;> omega),
          hmemfk.rdW_eq (by omega) ((eAddr_disj_eAddr (eBase := eBase) (k := k) (L := L) (show 1 * k + u.val ≠ 4 * k + k1 by omega)).elim (fun h => Or.inl (by dsimp only [a]; omega)) (fun h => Or.inr (by dsimp only [a]; omega))),
          show rdW f8 a = rdW mulSt a by simp [rdW, MachineState.getMem, hmf8_mul],
          hmemmul a (by omega) (by dsimp only [a]; simp only [InRange, MulsHdr, hL24] at he_tb he_hdr hle hge ⊢; rintro (h|h|h) <;> first | (rcases he_tb with h1|h1 <;> omega) | (rcases he_hdr with h1|h1 <;> omega)),
          show rdW m13 a = rdW bxSt a by simp [rdW, MachineState.getMem, hmm13_bx]]
  have he0_ne : (fun t : Fin k => if t.val = 0 then (1 : Int) else 0) ≠ 0 := fun h => by
    have := congrFun h ⟨0, by omega⟩; simp at this
  have hxp4_zero : ∀ t : Fin k, k1 ≤ t.val → readXVec p4 eBase k L t = 0 := fun t ht => by
    have hle := eAddr_le_end (eBase := eBase) (L := L) (show 0 * k + t.val < 5 * k + 1 by omega)
    have hge := eAddr_ge eBase k L 0 t.val
    have hdisj_h := eAddr_disj_hdr ctx.he_hdr (show 0 * k + t.val < 5 * k + 1 by omega)
    have hdisj_f := eAddr_disj_eAddr (eBase := eBase) (k := k) (L := L) (show 0 * k + t.val ≠ 4 * k + k1 by omega)
    have h1 : readE p4 eBase k L 0 t.val = readE clSt eBase k L 0 t.val :=
      getS_congr fun l hl => by
        let a := eAddr eBase k L 0 t.val + 8 * l
        change rdW p4 a = rdW clSt a
        rw [hmem_p4_fk a (by omega) (by dsimp only [a]; rintro (h|h) <;> omega),
            hmemfk.rdW_eq (by omega) (hdisj_f.elim (fun h => Or.inl (by dsimp only [a]; omega)) (fun h => Or.inr (by dsimp only [a]; omega))),
            show rdW f8 a = rdW mulSt a by simp [rdW, MachineState.getMem, hmf8_mul],
            hmemmul a (by omega) (by dsimp only [a]; simp only [InRange, MulsHdr, hL24] at he_tb he_hdr hle hge ⊢; rintro (h|h|h) <;> first | (rcases he_tb with h1|h1 <;> omega) | (rcases he_hdr with h1|h1 <;> omega)),
            show rdW m13 a = rdW bxSt a by simp [rdW, MachineState.getMem, hmm13_bx],
            hmembxSt.rdW_eq (by omega) ((eAddr_disj_eAddr (eBase := eBase) (k := k) (L := L) (show 0 * k + t.val ≠ 1 * k + 0 by omega)).elim (fun h => Or.inl (by dsimp only [a]; omega)) (fun h => Or.inr (by dsimp only [a]; omega))),
            show rdW e10 a = rdW clSt a by simp [rdW, MachineState.getMem, hme10_cl]]
    exact h1.trans (hcl_zero t.val t.isLt).1
  have hprev_init : ((bD G 1 : ℚ) - enumTailSum B (readXVec p4 eBase k L) (k1 - 1 + 1)) * (bD G (k1 - 1 + 1) : ℚ) ≤
      (readE p4 eBase k L 4 (k1 - 1 + 1) : ℚ) := by
    rw [hfk_p4, show k1 - 1 + 1 = k1 by omega, enumTailSum_eq_zero_of_tail_zero B (readXVec p4 eBase k L) k1 hxp4_zero, sub_zero, Int.cast_mul]
  have hf_tail_init : (readE p4 eBase k L 4 (k1 - 1 + 1) : ℚ) ≤
      ((bD G 1 : ℚ) - enumTailSum B (readXVec p4 eBase k L) (k1 - 1 + 1)) * (bD G (k1 - 1 + 1) : ℚ) := by
    rw [hfk_p4, show k1 - 1 + 1 = k1 by omega, enumTailSum_eq_zero_of_tail_zero B (readXVec p4 eBase k L) k1 hxp4_zero, sub_zero, Int.cast_mul]
  -- Call en_subtree_run at level k - 1
  obtain ⟨sub, bestSq', cSub, rsub, hcSub_le, hpcsub, hregsub, hmemsub, h112_sub, _, _, _, _, hbx_ne_sub, hbx_qf_sub, hbx_bnd_sub, hcov_sub⟩ :=
    en_subtree_run ctx hk1_le hk1_16 (k1 - 1) (by omega) p4 (bD G 1) hpcp4 ((hcs_p4 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26) hinv_p4
      (by rw [hfrp4 (sb + 112) (by omega) (by omega), show rdW p3 (sb + 112) = rdW p2 (sb + 112) by simp [rdW, MachineState.getMem, hmp3], hwrp2, hx5_p1])
      (by rw [hwrp4, hx5_p3]) hbest_p4 hd1_pos le_rfl
      (by rw [hbx_p4]; exact he0_ne) (by rw [hbx_p4]; exact qform_e0_eq_bD1 B (by omega))
      (fun t => by rw [hbx_p4]; dsimp only; split_ifs <;> norm_num)
      (by rw [hfk_p4]; exact mul_pos hd1_pos hdk1_pos)
      (by rw [hfk_p4, show k1 - 1 + 1 = k1 by omega])
      hprev_init hf_tail_init (fun t ht => by rw [hxp4_zero t (by omega)]; simp)
  have hcSub_nat : cSub ≤ cEnEllip k L (k1 - 1) := by
    have hu_one : (((bD G 1 : ℝ) - (enumTailSum B (readXVec p4 eBase k L) (k1 - 1 + 1) : ℝ)) / (bD G 1 : ℝ)) = 1 := by
      rw [show k1 - 1 + 1 = k1 by omega, enumTailSum_eq_zero_of_tail_zero B (readXVec p4 eBase k L) k1 hxp4_zero, Rat.cast_zero, sub_zero,
        div_self (by exact_mod_cast hd1_pos.ne' : (bD G 1 : ℝ) ≠ 0)]
    rw [hu_one, ellipPoly_one] at hcSub_le
    exact_mod_cast hcSub_le
  have hinv_sub : EnumInv ctx sub := enumInv_preserve hinv_p4 hregsub (hmemsub.mono fun _ h => enumSubMod_to_enumMod (by omega) h)
  have hmem_sub_s0 : MemExcept s0 sub (EnumMod eBase k L sb tb) :=
    hmem_p4_s0.trans (hmemsub.mono fun _ h => enumSubMod_to_enumMod (by omega) h)
  have hsb_sub : rdW sub sb = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hmem_sub_s0 sb (by omega) (not_enumMod_sb hL24 ctx.he_hdr ctx.htb_hdr), hsb_s0]
  -- 1270..1271 -> 1894..1895: exit loop and return
  obtain ⟨z1, rz1, hpcz1, hmz1, hx5_z1, hrz1⟩ := step_ld_ex (regions := regions) (s := sub) (idx := 1270) (addr := sb + 112) (by omega) hpcsub dec_1270 (by rw [hinv_sub.2.2.2.2.1, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
  obtain ⟨z2, rz2, hpcz2, hmz2, hrz2⟩ := step_br_ex (regions := regions) (s := z1) (idx := 1271) (target := 1894) (by omega) hpcz1 dec_1271 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [hx5_z1, h112_sub, show k1 - 1 + 1 = k1 by omega, (hrz1 .x26 (by decide)).trans ((hregsub .x26 (by simp [IsCalleeSaved]) (by decide)).trans ((hcs_p4 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26)), bv64_bge_true_of_ge le_rfl (by omega)]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpcz1]
        rw [show (2492 : BitVec 13) = BitVec.ofNat 13 2492 from rfl]
        exact congrArg z1.setPC (pc_branch_fwd (idx := 1271) (target := 1894) (off := 2492) (by decide) (by decide)))
  obtain ⟨z3, rz3, hpcz3, hmz3, hx1_z3, hrz3⟩ := step_ld_ex (regions := regions) (s := z2) (idx := 1894) (addr := sb) (by omega) hpcz2 dec_1894
    (by rw [(hrz2 .x21).trans ((hrz1 .x21 (by decide)).trans hinv_sub.2.2.2.2.1), sext12_zero, BitVec.add_zero]) (by simpa using h0r.1) (by simpa using h0r.2.1) (by simpa using h0r.2.2) (by decide)
  obtain ⟨sf, rz4, hpcf, hmz4, hrz4⟩ := step_ret_ex (regions := regions) (s := z3) (idx := 1895) (target := ret) (by omega) hpcz3 dec_1895
    (hx1_z3.trans (by simp [rdW, MachineState.getMem, hmz2, hmz1]; exact hsb_sub)) hret
  have hmsf_sub : sf.mem = sub.mem := hmz4.trans (hmz3.trans (hmz2.trans hmz1))
  have hcs_sf : ∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r := fun r hr h1 => by
    have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrz4 r).trans ((hrz3 r h1).trans ((hrz2 r).trans ((hrz1 r h5).trans ((hregsub r hr h1).trans (hcs_p4 r hr h1)))))
  have r_init1 := ((GuardedRunsLe.of_exact (((((((((((r0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11)).thenDo rbSt).thenDo
    ((GuardedRunsLe.of_exact (rc1.thenDo rc2)).thenDo rcl)
  have r_init2 := (r_init1.thenDo ((GuardedRunsLe.of_exact (((((((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo re9).thenDo re10)).thenDo rbxSt)).thenDo
    ((GuardedRunsLe.of_exact ((((((((((((rm1.thenDo rm2).thenDo rm3).thenDo rm4).thenDo rm5).thenDo rm6).thenDo rm7).thenDo rm8).thenDo rm9).thenDo rm10).thenDo rm11).thenDo rm12).thenDo rm13)).thenDo rmul)
  have r_init3 := (r_init2.thenDo ((GuardedRunsLe.of_exact (((((((rf1.thenDo rf2).thenDo rf3).thenDo rf4).thenDo rf5).thenDo rf6).thenDo rf7).thenDo rf8)).thenDo rfk)).thenDo
    (GuardedRunsLe.of_exact (((rp1.thenDo rp2).thenDo rp3).thenDo rp4))
  have r_all := (r_init3.thenDo rsub).thenDo (GuardedRunsLe.of_exact (((rz1.thenDo rz2).thenDo rz3).thenDo rz4))
  have hbx_sf : readBestVec sf eBase k L = readBestVec sub eBase k L := funext fun u =>
    getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmsf_sub]
  refine ⟨sf, r_all.mono (by unfold cEnum; have : k * (32 + 12 * L) ≤ k * (34 + 16 * L) := Nat.mul_le_mul_left k (by omega); omega)
    (by simp only [instructionCycles]; unfold cEnum; have : k * (32 + 12 * L) ≤ k * (34 + 16 * L) := Nat.mul_le_mul_left k (by omega); omega),
    hpcf, hcs_sf,
    (hmem_s0.mono fun _ h => Or.inr h).trans ((hmem_sub_s0.mono fun _ h => Or.inl h).trans (MemExcept.of_mem_eq hmsf_sub _)),
    by rw [hbx_sf]; exact hbx_ne_sub,
    fun y hy hyt => by rw [hbx_sf, hbx_qf_sub]; exact hcov_sub y hy (fun t ht => (hyt t (by omega)).trans (hxp4_zero t (by omega)).symm),
    fun t => by rw [hbx_sf]; exact hbx_bnd_sub t⟩

end HermiteSVP.Gen
