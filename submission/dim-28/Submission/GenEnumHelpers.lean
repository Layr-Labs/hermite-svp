import Submission.GenBareiss
import Submission.EnumBounds

/-!
# Helper Lemmas & Sub-Loops for Exact Ceiling-Recurrence Enumeration (`enum_run`, 1200..1895)

Provides:
- `eAddr`, `readE`, `readXVec`, `readBestVec`, `EnumHdr`, `EnumMod`, `EnumSubMod`
- Pure `L = 24` signed arithmetic & `qform` bridges
- Parameterized verified sub-loops: `en_clr_loop`, `en_m1_loop`, `en_sext_block`,
  `en_sj_loop`, `en_dj_block`, `en_nz_loop`, `en_qft_loop`, `en_qfr_loop`,
  `en_cpb_loop`, and `en_leaf_block`.
-/

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Address of `enum` array entry `(bank, idx)` (`L` limbs each, stride `8 * L`).
Banks: `0 = x`, `1 = best_x`, `2 = lo_b`, `3 = hi_b`, `4 = f_arr[0..k]`. -/
def eAddr (eBase k L bank idx : Nat) : Nat := eBase + (bank * k + idx) * (8 * L)

/-- Signed `L`-limb value at `eAddr eBase k L bank idx`. -/
def readE (s : State) (eBase k L bank idx : Nat) : Int :=
  getS s (eAddr eBase k L bank idx) L

/-- Current enumeration vector `x : Fin k → Int` in bank `0`. -/
def readXVec (s : State) (eBase k L : Nat) : Fin k → Int :=
  fun t => readE s eBase k L 0 t.val

/-- Best found lattice coefficient vector `best_x : Fin k → Int` in bank `1`. -/
def readBestVec (s : State) (eBase k L : Nat) : Fin k → Int :=
  fun t => readE s eBase k L 1 t.val

/-- Header slots modified inside `enum_run` loop body (excludes `sb` = saved `ra`). -/
def EnumHdr (sb a : Nat) : Prop :=
  a = sb + 16 ∨ a = sb + 24 ∨ a = sb + 32 ∨ a = sb + 40 ∨ a = sb + 48 ∨
  a = sb + 56 ∨ a = sb + 80 ∨ a = sb + 112 ∨ a = sb + 120 ∨
  InRange a (sb + 128) (sb + 236) ∨ a = sb + 240 ∨ a = sb + 248

/-- Temp slots modified by `enum_run` (excludes `T_ZERO` `28..29` and `T_ONE` `30`). -/
def EnumTmp (L tb a : Nat) : Prop :=
  InRange a tb (tb + 28 * (8 * L)) ∨
  InRange a (tb + 31 * (8 * L)) (tb + 33 * (8 * L)) ∨
  InRange a (tb + 40 * (8 * L)) (tb + 41 * (8 * L)) ∨
  InRange a (tb + 45 * (8 * L)) (tb + 47 * (8 * L))

/-- Memory footprint modified by `en_subtree_run j` (preserves `x[t], lo_b[t], hi_b[t], f_arr[t]` for `t > j`!). -/
def EnumSubMod (eBase k L sb tb j : Nat) (a : Nat) : Prop :=
  InRange a (eAddr eBase k L 0 0) (eAddr eBase k L 0 (j + 1)) ∨
  InRange a (eAddr eBase k L 1 0) (eAddr eBase k L 1 k) ∨
  InRange a (eAddr eBase k L 2 0) (eAddr eBase k L 2 (j + 1)) ∨
  InRange a (eAddr eBase k L 3 0) (eAddr eBase k L 3 (j + 1)) ∨
  InRange a (eAddr eBase k L 4 0) (eAddr eBase k L 4 (j + 1)) ∨
  EnumTmp L tb a ∨ EnumHdr sb a

/-- Full memory footprint modified by `enum_run` body (excluding `sb`). -/
def EnumMod (eBase k L sb tb : Nat) (a : Nat) : Prop :=
  InRange a eBase (eBase + (5 * k + 1) * (8 * L)) ∨
  EnumTmp L tb a ∨ EnumHdr sb a

theorem enumSubMod_mono {eBase k L sb tb j1 j2 a : Nat} (hj : j1 ≤ j2)
    (h : EnumSubMod eBase k L sb tb j1 a) : EnumSubMod eBase k L sb tb j2 a := by
  have h0 : eAddr eBase k L 0 (j1 + 1) ≤ eAddr eBase k L 0 (j2 + 1) := by
    unfold eAddr; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have h2 : eAddr eBase k L 2 (j1 + 1) ≤ eAddr eBase k L 2 (j2 + 1) := by
    unfold eAddr; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have h3 : eAddr eBase k L 3 (j1 + 1) ≤ eAddr eBase k L 3 (j2 + 1) := by
    unfold eAddr; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have h4 : eAddr eBase k L 4 (j1 + 1) ≤ eAddr eBase k L 4 (j2 + 1) := by
    unfold eAddr; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  simp only [EnumSubMod, InRange] at h ⊢
  rcases h with h | h | h | h | h | h | h
  · left; omega
  · right; left; exact h
  · right; right; left; omega
  · right; right; right; left; omega
  · right; right; right; right; left; omega
  · right; right; right; right; right; left; exact h
  · right; right; right; right; right; right; exact h

theorem enumSubMod_to_enumMod {eBase k L sb tb j a : Nat} (hj : j < k)
    (h : EnumSubMod eBase k L sb tb j a) : EnumMod eBase k L sb tb a := by
  have hle : ∀ bank idx, bank * k + idx ≤ 5 * k + 1 →
      eAddr eBase k L bank idx ≤ eBase + (5 * k + 1) * (8 * L) := fun bank idx hbi => by
    unfold eAddr; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hbi) _
  have hge : ∀ bank idx, eBase ≤ eAddr eBase k L bank idx := fun _ _ => Nat.le_add_right _ _
  simp only [EnumSubMod, EnumMod, InRange] at h ⊢
  rcases h with h | h | h | h | h | h | h
  · left; exact ⟨(hge 0 0).trans h.1, h.2.trans_le (hle 0 (j + 1) (by omega))⟩
  · left; exact ⟨(hge 1 0).trans h.1, h.2.trans_le (hle 1 k (by omega))⟩
  · left; exact ⟨(hge 2 0).trans h.1, h.2.trans_le (hle 2 (j + 1) (by omega))⟩
  · left; exact ⟨(hge 3 0).trans h.1, h.2.trans_le (hle 3 (j + 1) (by omega))⟩
  · left; exact ⟨(hge 4 0).trans h.1, h.2.trans_le (hle 4 (j + 1) (by omega))⟩
  · right; left; exact h
  · right; right; exact h

theorem mulsMod_to_enumSubMod {eBase k L sb tb j dst a : Nat}
    (hdst : tb ≤ dst ∧ dst + 16 * L ≤ tb + 28 * (8 * L))
    (h : InRange a dst (dst + 16 * L) ∨ MulsHdr sb a ∨ InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L))) :
    EnumSubMod eBase k L sb tb j a := by
  simp only [MulsHdr, EnumSubMod, EnumTmp, EnumHdr, InRange] at h ⊢
  rcases h with h | h | h <;> omega

theorem cdivMod_to_enumSubMod {eBase k L sb tb j a : Nat} (hLpos : 0 < L)
    (h : CdivMod (tb + 4 * (8 * L)) L sb tb a) : EnumSubMod eBase k L sb tb j a := by
  simp only [CdivMod, SdivHdr, EnumSubMod, EnumTmp, EnumHdr, InRange] at h ⊢
  rcases h with h | h | h | h | h | h <;> omega

theorem isqrtMod_to_enumSubMod {eBase k L sb tb j a : Nat}
    (h : IsqrtMod (tb + 18 * (8 * L)) L sb tb a) : EnumSubMod eBase k L sb tb j a := by
  simp only [IsqrtMod, EnumSubMod, EnumTmp, EnumHdr, InRange] at h ⊢
  rcases h with h | h | h | h | h | h | h | h <;> omega

theorem eAddr_ge (eBase k L bank idx : Nat) : eBase ≤ eAddr eBase k L bank idx :=
  Nat.le_add_right _ _

theorem eAddr_le_end {eBase k L bank idx : Nat} (hbi : bank * k + idx < 5 * k + 1) :
    eAddr eBase k L bank idx + 8 * L ≤ eBase + (5 * k + 1) * (8 * L) := by
  have h1 : (bank * k + idx + 1) * (8 * L) ≤ (5 * k + 1) * (8 * L) := Nat.mul_le_mul_right _ hbi
  unfold eAddr; linarith

theorem eAddr_buf {regions : MemoryRegions} {eBase k L bank idx : Nat} {w : Bool}
    (he : BufOk regions eBase ((5 * k + 1) * L) w) (hbi : bank * k + idx < 5 * k + 1) :
    BufOk regions (eAddr eBase k L bank idx) L w := by
  have hsub := he.sub (off := (bank * k + idx) * L) (n := L) (by
    have h1 : (bank * k + idx + 1) * L ≤ (5 * k + 1) * L := Nat.mul_le_mul_right L hbi
    linarith)
  have heq : eBase + 8 * ((bank * k + idx) * L) = eAddr eBase k L bank idx := by unfold eAddr; ring
  rwa [heq] at hsub

theorem eAddr_disj_slot {eBase k L tb bank idx slot w : Nat}
    (he_tb : eBase + (5 * k + 1) * (8 * L) ≤ tb ∨ tb + 48 * (8 * L) ≤ eBase)
    (hbi : bank * k + idx < 5 * k + 1) (hw : slot * 8 + w ≤ 48 * 8) :
    eAddr eBase k L bank idx + 8 * L ≤ tb + slot * (8 * L) ∨
      tb + slot * (8 * L) + w * L ≤ eAddr eBase k L bank idx := by
  have hle := eAddr_le_end (eBase := eBase) (L := L) hbi
  have hge := eAddr_ge eBase k L bank idx
  rcases he_tb with h | h
  · left; exact (hle.trans h).trans (Nat.le_add_right _ _)
  · right
    have hmul : slot * (8 * L) + w * L ≤ 48 * (8 * L) := by
      have : (slot * 8 + w) * L ≤ (48 * 8) * L := Nat.mul_le_mul_right L hw
      linarith
    have h1 : tb + slot * (8 * L) + w * L ≤ tb + 48 * (8 * L) := by
      rw [Nat.add_assoc]; exact Nat.add_le_add_left hmul tb
    exact h1.trans (h.trans hge)

theorem eAddr_disj_hdr {eBase k L sb bank idx : Nat}
    (he_hdr : eBase + (5 * k + 1) * (8 * L) ≤ sb ∨ sb + 256 ≤ eBase)
    (hbi : bank * k + idx < 5 * k + 1) :
    eAddr eBase k L bank idx + 8 * L ≤ sb ∨ sb + 256 ≤ eAddr eBase k L bank idx := by
  have hle := eAddr_le_end (eBase := eBase) (L := L) hbi
  have hge := eAddr_ge eBase k L bank idx
  rcases he_hdr with h | h
  · exact Or.inl (hle.trans h)
  · exact Or.inr (h.trans hge)

theorem eAddr_disj_eAddr {eBase k L b1 i1 b2 i2 : Nat}
    (hne : b1 * k + i1 ≠ b2 * k + i2) :
    eAddr eBase k L b1 i1 + 8 * L ≤ eAddr eBase k L b2 i2 ∨
      eAddr eBase k L b2 i2 + 8 * L ≤ eAddr eBase k L b1 i1 := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · left
    have h1 : (b1 * k + i1 + 1) * (8 * L) ≤ (b2 * k + i2) * (8 * L) := Nat.mul_le_mul_right _ h
    unfold eAddr; linarith
  · right
    have h1 : (b2 * k + i2 + 1) * (8 * L) ≤ (b1 * k + i1) * (8 * L) := Nat.mul_le_mul_right _ h
    unfold eAddr; linarith

theorem not_enumSubMod_eAddr {eBase k L sb tb j bank idx : Nat}
    (he_tb : eBase + (5 * k + 1) * (8 * L) ≤ tb ∨ tb + 48 * (8 * L) ≤ eBase)
    (he_hdr : eBase + (5 * k + 1) * (8 * L) ≤ sb ∨ sb + 256 ≤ eBase)
    (hbi : bank * k + idx < 5 * k + 1)
    (hgt : (bank = 0 ∨ bank = 2 ∨ bank = 3 ∨ bank = 4) ∧ j < idx ∧ idx ≤ k)
    (hj : j < k) (hbank : bank = 4 → idx ≤ k) (hbank' : bank ≠ 4 → idx < k)
    (l : Nat) (hl : l < L) :
    ¬EnumSubMod eBase k L sb tb j (eAddr eBase k L bank idx + 8 * l) := by
  intro h
  have hle := eAddr_le_end (eBase := eBase) (L := L) hbi
  have hge := eAddr_ge eBase k L bank idx
  have hlt_a : eAddr eBase k L bank idx + 8 * l + 8 ≤ eAddr eBase k L bank idx + 8 * L := by omega
  have hdisj_rng : ∀ b0 hi0, (bank * k + idx < b0 * k ∨ b0 * k + hi0 ≤ bank * k + idx) →
      ¬InRange (eAddr eBase k L bank idx + 8 * l) (eAddr eBase k L b0 0) (eAddr eBase k L b0 hi0) := by
    intro b0 hi0 hord ⟨h1, h2⟩
    rcases hord with hlt | hge'
    · have hm : (bank * k + idx + 1) * (8 * L) ≤ (b0 * k + 0) * (8 * L) := Nat.mul_le_mul_right _ (by omega)
      unfold eAddr at h1 h2; linarith
    · have hm : (b0 * k + hi0) * (8 * L) ≤ (bank * k + idx) * (8 * L) := Nat.mul_le_mul_right _ hge'
      unfold eAddr at h1 h2; linarith
  rcases h with h | h | h | h | h | h | h
  · exact hdisj_rng 0 (j + 1) (by rcases hgt.1 with rfl|rfl|rfl|rfl <;> [right; right; right; right] <;> nlinarith) h
  · exact hdisj_rng 1 k (by rcases hgt.1 with rfl|rfl|rfl|rfl <;> [left; right; right; right] <;> [have := hbank' (by decide); skip; skip; skip] <;> nlinarith) h
  · exact hdisj_rng 2 (j + 1) (by rcases hgt.1 with rfl|rfl|rfl|rfl <;> [left; right; right; right] <;> [have := hbank' (by decide); skip; skip; skip] <;> nlinarith) h
  · exact hdisj_rng 3 (j + 1) (by rcases hgt.1 with rfl|rfl|rfl|rfl <;> [left; left; right; right] <;> [have := hbank' (by decide); have := hbank' (by decide); skip; skip] <;> nlinarith) h
  · exact hdisj_rng 4 (j + 1) (by rcases hgt.1 with rfl|rfl|rfl|rfl <;> [left; left; left; right] <;> [have := hbank' (by decide); have := hbank' (by decide); have := hbank' (by decide); skip] <;> nlinarith) h
  · simp only [EnumTmp, InRange] at h
    rcases h with h | h | h | h <;> rcases he_tb with h1 | h1 <;> omega
  · simp only [EnumHdr, InRange] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> rcases he_hdr with h1 | h1 <;> omega

theorem not_enumMod_tzero {eBase k L sb tb l : Nat}
    (he_tb : eBase + (5 * k + 1) * (8 * L) ≤ tb ∨ tb + 48 * (8 * L) ≤ eBase)
    (htb_hdr : tb + 48 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    (hl : l < 2 * L) :
    ¬EnumMod eBase k L sb tb (tb + 28 * (8 * L) + 8 * l) := by
  intro h
  simp only [EnumMod, EnumTmp, EnumHdr, InRange] at h
  rcases h with h | h | h
  · rcases he_tb with h1 | h1 <;> omega
  · rcases h with h | h | h | h <;> omega
  · rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> rcases htb_hdr with h1 | h1 <;> omega

theorem not_enumMod_tone {eBase k L sb tb l : Nat}
    (he_tb : eBase + (5 * k + 1) * (8 * L) ≤ tb ∨ tb + 48 * (8 * L) ≤ eBase)
    (htb_hdr : tb + 48 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    (hl : l < L) :
    ¬EnumMod eBase k L sb tb (tb + 30 * (8 * L) + 8 * l) := by
  intro h
  simp only [EnumMod, EnumTmp, EnumHdr, InRange] at h
  rcases h with h | h | h
  · rcases he_tb with h1 | h1 <;> omega
  · rcases h with h | h | h | h <;> omega
  · rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> rcases htb_hdr with h1 | h1 <;> omega

theorem not_enumMod_bAddr {bBase eBase k L sb tb r c : Nat}
    (hb_e : bBase + 8 * (k * k) ≤ eBase ∨ eBase + (5 * k + 1) * (8 * L) ≤ bBase)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 48 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 256 ≤ bBase)
    (hr : r < k) (hc : c < k) :
    ¬EnumMod eBase k L sb tb (bAddr bBase k r c) := by
  intro h
  have hrc : bAddr bBase k r c + 8 ≤ bBase + 8 * (k * k) := by
    have h1 : r * k + c + 1 ≤ k * k := by
      have : r * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
      omega
    have h2 := Nat.mul_le_mul_left 8 h1
    have h3 : bAddr bBase k r c = bBase + 8 * (r * k + c) := by unfold bAddr; ring
    omega
  have hge : bBase ≤ bAddr bBase k r c := Nat.le_add_right _ _
  simp only [EnumMod, EnumTmp, EnumHdr, InRange] at h
  rcases h with h | h | h
  · rcases hb_e with h1 | h1 <;> omega
  · rcases h with h | h | h | h <;> rcases hb_tb with h1 | h1 <;> omega
  · rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> rcases hb_hdr with h1 | h1 <;> omega

theorem not_enumMod_triAddr {eBase mBase k L sb tb r c l : Nat}
    (hm_e : mBase + k * (k + 1) / 2 * (8 * L) ≤ eBase ∨ eBase + (5 * k + 1) * (8 * L) ≤ mBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 48 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 256 ≤ mBase)
    (hr : r < k) (hc : c ≤ r) (hl : l < L) :
    ¬EnumMod eBase k L sb tb (triAddr mBase L r c + 8 * l) := by
  intro h
  have hle := triAddr_le_end (mBase := mBase) (L := L) hr hc
  have hge := triAddr_ge mBase L r c
  simp only [EnumMod, EnumTmp, EnumHdr, InRange] at h
  rcases h with h | h | h
  · rcases hm_e with h1 | h1 <;> omega
  · rcases h with h | h | h | h <;> rcases hm_tb with h1 | h1 <;> omega
  · rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> rcases hm_hdr with h1 | h1 <;> omega

/-- Negative 13-bit branch offset helper (`4096 ≤ off < 8192`). -/
theorem pc_branch_bwd {idx off target : Nat} (hlo : 4096 ≤ off) (hhi : off < 8192)
    (hidx : 4096 + 4 * idx < 2 ^ 64)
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
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hse]
  omega

theorem bv64_eAddr_eq {eBase k L bank idx : Nat} :
    BitVec.ofNat 64 eBase +
        ((BitVec.ofNat 64 bank * BitVec.ofNat 64 k + BitVec.ofNat 64 idx) *
          BitVec.ofNat 64 (8 * L)) =
      BitVec.ofNat 64 (eAddr eBase k L bank idx) := by
  rw [← BitVec.ofNat_mul, bv64_add, ← BitVec.ofNat_mul, bv64_add]; rfl

theorem bv64_slli1_en {n : Nat} (hn : 2 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< (1 : BitVec 6).toNat = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq hn,
      show (1 : BitVec 6).toNat = 1 by decide, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

theorem bv64_add_4095_en {n : Nat} (h1 : 1 ≤ n) (h2 : n < 2 ^ 64) :
    BitVec.ofNat 64 n + signExtend12 (4095 : BitVec 12) = BitVec.ofNat 64 (n - 1) := by
  have hse : signExtend12 (4095 : BitVec 12) = BitVec.ofInt 64 (-1) := by decide
  rw [hse]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_toNat_eq h2, bv64_toNat_eq (by omega),
      show (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 by decide]
  omega

theorem getS_neg_of_getU {s s' : State} {dst src L : Nat} (hLpos : 0 < L)
    (hu : getU s' dst L = (2 ^ (64 * L) - getU s src L) % 2 ^ (64 * L))
    (hlo : -(2 ^ (64 * L - 1) : Int) < getS s src L) :
    getS s' dst L = -getS s src L := by
  have hlt := getU_lt s src L
  have hhi : -getS s src L < 2 ^ (64 * L - 1) := by omega
  have hlo' : -(2 ^ (64 * L - 1) : Int) ≤ -getS s src L := by
    have hlt_s : getS s src L < 2 ^ (64 * L - 1) := by
      have hpos : (0 : Int) < 2 ^ (64 * L - 1) := by positivity
      have hlt_i : (getU s src L : Int) < 2 ^ (64 * L) := by exact_mod_cast hlt
      unfold getS; dsimp only; split_ifs with h
      · exact_mod_cast h
      · omega
    omega
  apply getS_eq_val_of_getU hLpos hlo' hhi
  have hs : (getU s src L : Int) % (2 ^ (64 * L) : Int) = getS s src L % (2 ^ (64 * L) : Int) := by
    unfold getS; dsimp only; split_ifs <;> simp [Int.sub_emod]
  have hcast : (getU s' dst L : Int) = ((2 ^ (64 * L) : Int) - (getU s src L : Int)) % (2 ^ (64 * L) : Int) := by
    rw [hu, Int.natCast_emod, Nat.cast_sub hlt.le]; push_cast; rfl
  rw [hcast]
  have h1 : ((2 ^ (64 * L) : Int) - (getU s src L : Int)) % (2 ^ (64 * L) : Int) =
      (-getS s src L) % (2 ^ (64 * L) : Int) := by
    rw [Int.sub_emod, Int.emod_self, ← Int.zero_emod (2 ^ (64 * L) : Int), hs, ← Int.sub_emod, zero_sub]
  rw [h1]; simp [Int.sub_emod]

theorem getS_sub_of_mod {s s' : State} {dst pa pb L : Nat} (hLpos : 0 < L)
    (hmod : ((getU s' dst L : Int) - ((getU s pa L : Int) - (getU s pb L : Int))) % (2 ^ (64 * L) : Int) = 0)
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ getS s pa L - getS s pb L)
    (hhi : getS s pa L - getS s pb L < 2 ^ (64 * L - 1)) :
    getS s' dst L = getS s pa L - getS s pb L := by
  apply getS_eq_val_of_getU hLpos hlo hhi
  have ha : (getU s pa L : Int) % (2 ^ (64 * L) : Int) = getS s pa L % (2 ^ (64 * L) : Int) := by
    unfold getS; dsimp only; split_ifs <;> simp [Int.sub_emod]
  have hb : (getU s pb L : Int) % (2 ^ (64 * L) : Int) = getS s pb L % (2 ^ (64 * L) : Int) := by
    unfold getS; dsimp only; split_ifs <;> simp [Int.sub_emod]
  have heq1 : (getU s' dst L : Int) % (2 ^ (64 * L) : Int) =
      ((getU s pa L : Int) - (getU s pb L : Int)) % (2 ^ (64 * L) : Int) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hmod
  have heq2 : ((getU s pa L : Int) - (getU s pb L : Int)) % (2 ^ (64 * L) : Int) =
      (getS s pa L - getS s pb L) % (2 ^ (64 * L) : Int) := by
    rw [Int.sub_emod, ha, hb, ← Int.sub_emod]
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (heq1.trans heq2)

theorem getS_cdiv_eq {a b q : Int} (hb : 0 < b) (h1 : b * (q - 1) < a) (h2 : a ≤ b * q) :
    q = cdiv a b := by
  have hle1 : cdiv a b ≤ q := cdiv_le_of_le_mul hb (by linarith)
  have hle2 : q ≤ cdiv a b := by
    by_contra hlt; push Not at hlt
    have hq1 : cdiv a b ≤ q - 1 := by omega
    have hm := mul_le_mul_of_nonneg_left hq1 hb.le
    have hcd := le_cdiv_mul (a := a) hb
    linarith
  omega

theorem getS_fdiv_eq {a b q : Int} (hb : 0 < b) (h1 : b * q ≤ a) (h2 : a < b * (q + 1)) :
    q = a / b := by
  have hdiv := Int.mul_ediv_add_emod a b
  have hmod_nn : 0 ≤ a % b := Int.emod_nonneg a hb.ne'
  have hmod_lt : a % b < b := Int.emod_lt_of_pos a hb
  have hlt1 : b * q < b * (a / b + 1) := by linarith
  have hlt2 : b * (a / b) < b * (q + 1) := by linarith
  have hq1 : q < a / b + 1 := lt_of_mul_lt_mul_left hlt1 hb.le
  have hq2 : a / b < q + 1 := lt_of_mul_lt_mul_left hlt2 hb.le
  omega

theorem getS_of_getU_nonneg {s : State} {ptr L : Nat} (hLpos : 0 < L)
    (hlt : getU s ptr L < 2 ^ (64 * L - 1)) :
    getS s ptr L = (getU s ptr L : Int) := by
  unfold getS; dsimp only; rw [ite_eq_left hlt]

theorem getU_of_getS_nonneg {s : State} {ptr L : Nat} (hLpos : 0 < L)
    (hnn : 0 ≤ getS s ptr L) :
    (getU s ptr L : Int) = getS s ptr L := by
  have hlt := getU_lt s ptr L
  have hp : 2 ^ (64 * L) = 2 * 2 ^ (64 * L - 1) := by
    conv_lhs => rw [show 64 * L = (64 * L - 1) + 1 by omega, Nat.pow_succ]
    omega
  unfold getS at hnn ⊢; dsimp only at hnn ⊢
  split_ifs at hnn ⊢ with h
  · rfl
  · omega

theorem qform_eq_sum_sq {k : Nat} (B : Fin k → Fin k → Int) (x : Fin k → Int) :
    qform (gramMat B) x = ∑ r : Fin k, (∑ t : Fin k, x t * B t r) ^ 2 := by
  unfold qform gramMat; simp only [Matrix.of_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  calc ∑ i : Fin k, ∑ j : Fin k, ∑ r : Fin k, x i * (B i r * B j r) * x j
      = ∑ i : Fin k, ∑ r : Fin k, ∑ j : Fin k, x i * (B i r * B j r) * x j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k, x i * (B i r * B j r) * x j := Finset.sum_comm
    _ = ∑ r : Fin k, (∑ i : Fin k, x i * B i r) ^ 2 :=
        Finset.sum_congr rfl fun r _ => by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

/-- Pack of exact `L = 24` signed magnitude bounds for `enum_run` (`k ≤ 28`). -/
theorem enum_bD_le {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 51) {m : Nat} (hm : m ≤ k) :
    bD (gramMat B) m ≤ 2 ^ (51 * m) := by
  have hQ : (bD (gramMat B) m : ℚ) ≤ (2 : ℚ) ^ (51 * m) := by
    calc (bD (gramMat B) m : ℚ) ≤ ((2 : ℚ) ^ 51) ^ m := bD_le_pow B hdet (by norm_num) hgs hm
      _ = (2 : ℚ) ^ (51 * m) := by rw [← pow_mul]
  exact_mod_cast hQ

theorem enum_entry_lt_2p28 {k : Nat} (B : Fin k → Fin k → Int) {r c : Nat} (hr : r < k) (hc : c < k)
    (hrow : rowSqQ B r hr ≤ 8 * (2 : ℚ) ^ 51) : |B ⟨r, hr⟩ ⟨c, hc⟩| < 2 ^ 28 := by
  have h1 : (B ⟨r, hr⟩ ⟨c, hc⟩ : ℚ) ^ 2 ≤ rowSqQ B r hr := by
    rw [rowSqQ_eq_sum]
    exact Finset.single_le_sum (f := fun i : Fin k => (B ⟨r, hr⟩ i : ℚ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨c, hc⟩ : Fin k))
  have h2 : (B ⟨r, hr⟩ ⟨c, hc⟩ : ℚ) ^ 2 < ((2 : ℚ) ^ 28) ^ 2 := by
    have : 8 * (2 : ℚ) ^ 51 < ((2 : ℚ) ^ 28) ^ 2 := by norm_num
    linarith
  have h3 : (|B ⟨r, hr⟩ ⟨c, hc⟩| : ℚ) < (2 : ℚ) ^ 28 := by
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 2 ^ 28) hge 2
    rw [sq_abs] at this; linarith
  exact_mod_cast h3

-- =====================================================================
-- 1. en_clr_loop (1214..1234): zero x[t..k-1] and best_x[t..k-1]
-- =====================================================================
theorem en_clr_loop {regions : MemoryRegions} {eBase k L sb : Nat}
    (he : BufOk regions eBase ((5 * k + 1) * L) true)
    (hhdr : HdrOk regions sb)
    (hL : L < 2 ^ 50) (hk : k ≤ 28)
    (he_hdr : eBase + (5 * k + 1) * (8 * L) ≤ sb ∨ sb + 256 ≤ eBase) :
    ∀ (rem t : Nat) (s : State),
      t + rem = k →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 1214) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x9 = BitVec.ofNat 64 L →
      s.getReg .x18 = BitVec.ofNat 64 (8 * L) →
      s.getReg .x21 = BitVec.ofNat 64 sb →
      s.getReg .x23 = BitVec.ofNat 64 eBase →
      rdW s (sb + 112) = BitVec.ofNat 64 t →
      (∀ u, u < t → readE s eBase k L 0 u = 0 ∧ readE s eBase k L 1 u = 0) →
      ∃ sf : State,
        GuardedRunsLe regions s sf (2 + rem * (32 + 12 * L)) (2 + rem * (32 + 12 * L)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1235) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (fun a => InRange a eBase (eBase + (2 * k) * (8 * L)) ∨ a = sb + 112) ∧
        (∀ u, u < k → readE sf eBase k L 0 u = 0 ∧ readE sf eBase k L 1 u = 0) := by
  have hh_lt := hhdr.lt_pow64; have he_lt := he.lt_pow64
  have he_end : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by
    have h := he_lt; rwa [show 8 * ((5 * k + 1) * L) = (5 * k + 1) * (8 * L) by ring] at h
  have h112r := hhdr.toRead.word (show 14 < 32 by decide)
  have h112w := hhdr.word (show 14 < 32 by decide)
  intro rem
  induction rem with
  | zero =>
    intro t s hsum hpc hx8 _ _ hx21 _ h112 hinv
    have ht : t = k := by omega
    subst t
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1214) (addr := sb + 112) (by omega) hpc dec_1214 (by rw [hx21, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 1215) (target := 1235) (by omega) hpc1 dec_1215 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h112, (hr1 .x8 (by decide)).trans hx8, bv64_bge_true_of_ge le_rfl (by omega)]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc1]
          rw [show (80 : BitVec 13) = BitVec.ofNat 13 80 from rfl]
          exact congrArg s1.setPC (pc_branch_fwd (idx := 1215) (target := 1235) (off := 80) (by decide) (by decide)))
    have hmeq : s2.mem = s.mem := hm2.trans hm1
    refine ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by omega) (by omega), hpc2,
      fun r hr h1 => (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)),
      MemExcept.of_mem_eq hmeq _,
      fun u hu => by
        have h0 := (hinv u hu).1; have h1' := (hinv u hu).2
        exact ⟨(getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmeq]).trans h0,
               (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmeq]).trans h1'⟩⟩
  | succ rem ih =>
    intro t s hsum hpc hx8 hx9 hx18 hx21 hx23 h112 hinv
    have ht_lt : t < k := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1214) (addr := sb + 112) (by omega) hpc dec_1214 (by rw [hx21, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 1215) (target := 1216) (by omega) hpc1 dec_1215 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h112, (hr1 .x8 (by decide)).trans hx8, bv64_bge_false_of_lt ht_lt (by omega)]
          simp only [not_true_eq_false, ite_false, hpc1]; exact congrArg s1.setPC (pc_add4 1215))
    have hcs2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s2.getReg r = s.getReg r := fun r hr h1 =>
      (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))
    -- 1216..1222: bi_zero(&x[t], L)
    obtain ⟨a1, ra1, hpca1, hma1, hx28_a1, hra1⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 1216) (rd := .x28) (val := 0#64) (by omega) hpc2 dec_1216 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨a2, ra2, hpca2, hma2, hx28_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 1217) (rd := .x28) (val := BitVec.ofNat 64 0 * BitVec.ofNat 64 k) (by omega) hpca1 dec_1217 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a1, (hra1 .x8 (by decide)).trans ((hcs2 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)]) (by decide)
    obtain ⟨a3, ra3, hpca3, hma3, hx28_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 1218) (rd := .x28) (val := BitVec.ofNat 64 0 * BitVec.ofNat 64 k + BitVec.ofNat 64 t) (by omega) hpca2 dec_1218 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a2, (hra2 .x5 (by decide)).trans ((hra1 .x5 (by decide)).trans ((hr2 .x5).trans (hx5_1.trans h112)))]) (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx28_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 1219) (rd := .x28) (val := (BitVec.ofNat 64 0 * BitVec.ofNat 64 k + BitVec.ofNat 64 t) * BitVec.ofNat 64 (8 * L)) (by omega) hpca3 dec_1219 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a3, (hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans ((hcs2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)))]) (by decide)
    obtain ⟨a5, ra5, hpca5, hma5, hx10_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 1220) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 0 t)) (by omega) hpca4 dec_1220 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra4 .x23 (by decide)).trans ((hra3 .x23 (by decide)).trans ((hra2 .x23 (by decide)).trans ((hra1 .x23 (by decide)).trans ((hcs2 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hx23)))), hx28_a4, bv64_eAddr_eq]) (by decide)
    obtain ⟨a6, ra6, hpca6, hma6, hx11_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 1221) (rd := .x11) (val := BitVec.ofNat 64 L) (by omega) hpca5 dec_1221 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra5 .x9 (by decide)).trans ((hra4 .x9 (by decide)).trans ((hra3 .x9 (by decide)).trans ((hra2 .x9 (by decide)).trans ((hra1 .x9 (by decide)).trans ((hcs2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨a7, ra7, hpca7, hma7, hx1_a7, hra7⟩ := step_jal_ex (regions := regions) (s := a6) (idx := 1222) (target := lbl_bi_zero) (by omega) hpca6 dec_1222 (pc_jal_bwd (off := 2092628) (by decide) (by decide) (by omega) (by simp [lbl_bi_zero])) (by decide)
    have hma7_s : a7.mem = s.mem := hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans (hm2.trans hm1)))))))
    obtain ⟨z0, rz0, hpcz0, hregz0, hmemz0, hUz0⟩ :=
      run_bi_zero (eAddr_buf he (show 0 * k + t < 5 * k + 1 by omega)) (by omega) (by omega) hpca7 hx1_a7
        ((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans hx10_a5))
        ((hra7 .x11 (by decide)).trans hx11_a6)
    have hcs_z0 : ∀ r, IsCalleeSaved r → r ≠ .x1 → z0.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregz0 r hn.1).trans ((hra7 r h1).trans ((hra6 r hn.2.2.1).trans ((hra5 r hn.2.1).trans ((hra4 r hn.2.2.2).trans ((hra3 r hn.2.2.2).trans ((hra2 r hn.2.2.2).trans ((hra1 r hn.2.2.2).trans (hcs2 r hr h1))))))))
    have h112_z0 : rdW z0 (sb + 112) = BitVec.ofNat 64 t := by
      have hdisj := eAddr_disj_hdr he_hdr (show 0 * k + t < 5 * k + 1 by omega)
      rw [hmemz0.rdW_eq (by omega) (hdisj.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))]
      simpa [rdW, MachineState.getMem, hma7_s] using h112
    -- 1223..1230: bi_zero(&best_x[t], L)
    obtain ⟨b0, rb0, hpcb0, hmb0, hx5_b0, hrb0⟩ := step_ld_ex (regions := regions) (s := z0) (idx := 1223) (addr := sb + 112) (by omega) hpcz0 dec_1223 (by rw [(hcs_z0 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
    obtain ⟨b1, rb1, hpcb1, hmb1, hx28_b1, hrb1⟩ := step_alu_ex (regions := regions) (s := b0) (idx := 1224) (rd := .x28) (val := 1#64) (by omega) hpcb0 dec_1224 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
    obtain ⟨b2, rb2, hpcb2, hmb2, hx28_b2, hrb2⟩ := step_alu_ex (regions := regions) (s := b1) (idx := 1225) (rd := .x28) (val := BitVec.ofNat 64 1 * BitVec.ofNat 64 k) (by omega) hpcb1 dec_1225 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_b1, (hrb1 .x8 (by decide)).trans ((hrb0 .x8 (by decide)).trans ((hcs_z0 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8))]) (by decide)
    obtain ⟨b3, rb3, hpcb3, hmb3, hx28_b3, hrb3⟩ := step_alu_ex (regions := regions) (s := b2) (idx := 1226) (rd := .x28) (val := BitVec.ofNat 64 1 * BitVec.ofNat 64 k + BitVec.ofNat 64 t) (by omega) hpcb2 dec_1226 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_b2, (hrb2 .x5 (by decide)).trans ((hrb1 .x5 (by decide)).trans (hx5_b0.trans h112_z0))]) (by decide)
    obtain ⟨b4, rb4, hpcb4, hmb4, hx28_b4, hrb4⟩ := step_alu_ex (regions := regions) (s := b3) (idx := 1227) (rd := .x28) (val := (BitVec.ofNat 64 1 * BitVec.ofNat 64 k + BitVec.ofNat 64 t) * BitVec.ofNat 64 (8 * L)) (by omega) hpcb3 dec_1227 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_b3, (hrb3 .x18 (by decide)).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans ((hrb0 .x18 (by decide)).trans ((hcs_z0 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18))))]) (by decide)
    obtain ⟨b5, rb5, hpcb5, hmb5, hx10_b5, hrb5⟩ := step_alu_ex (regions := regions) (s := b4) (idx := 1228) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 1 t)) (by omega) hpcb4 dec_1228 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb4 .x23 (by decide)).trans ((hrb3 .x23 (by decide)).trans ((hrb2 .x23 (by decide)).trans ((hrb1 .x23 (by decide)).trans ((hrb0 .x23 (by decide)).trans ((hcs_z0 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hx23))))), hx28_b4, bv64_eAddr_eq]) (by decide)
    obtain ⟨b6, rb6, hpcb6, hmb6, hx11_b6, hrb6⟩ := step_alu_ex (regions := regions) (s := b5) (idx := 1229) (rd := .x11) (val := BitVec.ofNat 64 L) (by omega) hpcb5 dec_1229 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb5 .x9 (by decide)).trans ((hrb4 .x9 (by decide)).trans ((hrb3 .x9 (by decide)).trans ((hrb2 .x9 (by decide)).trans ((hrb1 .x9 (by decide)).trans ((hrb0 .x9 (by decide)).trans ((hcs_z0 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨b7, rb7, hpcb7, hmb7, hx1_b7, hrb7⟩ := step_jal_ex (regions := regions) (s := b6) (idx := 1230) (target := lbl_bi_zero) (by omega) hpcb6 dec_1230 (pc_jal_bwd (off := 2092596) (by decide) (by decide) (by omega) (by simp [lbl_bi_zero])) (by decide)
    have hmb7_z0 : b7.mem = z0.mem := hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans hmb0))))))
    obtain ⟨z1, rz1, hpcz1, hregz1, hmemz1, hUz1⟩ :=
      run_bi_zero (eAddr_buf he (show 1 * k + t < 5 * k + 1 by omega)) (by omega) (by omega) hpcb7 hx1_b7
        ((hrb7 .x10 (by decide)).trans ((hrb6 .x10 (by decide)).trans hx10_b5))
        ((hrb7 .x11 (by decide)).trans hx11_b6)
    have hcs_z1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → z1.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x28 ∧ r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregz1 r hn.1).trans ((hrb7 r h1).trans ((hrb6 r hn.2.2.1).trans ((hrb5 r hn.2.1).trans ((hrb4 r hn.2.2.2.1).trans ((hrb3 r hn.2.2.2.1).trans ((hrb2 r hn.2.2.2.1).trans ((hrb1 r hn.2.2.2.1).trans ((hrb0 r hn.2.2.2.2).trans (hcs_z0 r hr h1)))))))))
    have h112_z1 : rdW z1 (sb + 112) = BitVec.ofNat 64 t := by
      have hdisj := eAddr_disj_hdr he_hdr (show 1 * k + t < 5 * k + 1 by omega)
      rw [hmemz1.rdW_eq (by omega) (hdisj.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))]
      simpa [rdW, MachineState.getMem, hmb7_z0] using h112_z0
    -- 1231..1234: t := t + 1; j 1214
    obtain ⟨c1, rc1, hpcc1, hmc1, hx5_c1, hrc1⟩ := step_ld_ex (regions := regions) (s := z1) (idx := 1231) (addr := sb + 112) (by omega) hpcz1 dec_1231 (by rw [(hcs_z1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
    obtain ⟨c2, rc2, hpcc2, hmc2, hx5_c2, hrc2⟩ := step_alu_ex (regions := regions) (s := c1) (idx := 1232) (rd := .x5) (val := BitVec.ofNat 64 (t + 1)) (by omega) hpcc1 dec_1232 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_c1, h112_z1, bv64_add_one (by omega)]) (by decide)
    obtain ⟨c3, rc3, hpcc3, hwrc3, hfrc3, hrc3⟩ := step_sd_ex (regions := regions) (s := c2) (idx := 1233) (addr := sb + 112) (by omega) hpcc2 dec_1233 (by rw [(hrc2 .x21 (by decide)).trans ((hrc1 .x21 (by decide)).trans ((hcs_z1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)), show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112w.1 h112w.2.1 h112w.2.2
    obtain ⟨c4, rc4, hpcc4, hmc4, hrc4⟩ := step_j_ex (regions := regions) (s := c3) (idx := 1234) (target := 1214) (by omega) hpcc3 dec_1234 (pc_jal_bwd (off := 2097072) (by decide) (by decide) (by omega) (by decide))
    have hcs_c4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → c4.getReg r = s.getReg r := fun r hr h1 => by
      have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrc4 r).trans ((hrc3 r).trans ((hrc2 r h5).trans ((hrc1 r h5).trans (hcs_z1 r hr h1))))
    have hmem_step : MemExcept s c4 (fun a => InRange a eBase (eBase + (2 * k) * (8 * L)) ∨ a = sb + 112) := by
      have h0e : eAddr eBase k L 0 t + 8 * L ≤ eBase + (2 * k) * (8 * L) := by
        have := Nat.mul_le_mul_right (8 * L) (show 0 * k + t + 1 ≤ 2 * k by omega); unfold eAddr; linarith
      have h1e : eAddr eBase k L 1 t + 8 * L ≤ eBase + (2 * k) * (8 * L) := by
        have := Nat.mul_le_mul_right (8 * L) (show 1 * k + t + 1 ≤ 2 * k by omega); unfold eAddr; linarith
      have hz0_s : MemExcept s z0 (fun a => InRange a eBase (eBase + (2 * k) * (8 * L)) ∨ a = sb + 112) :=
        (MemExcept.of_mem_eq hma7_s _).trans (MemExcept.of_memOnlyIn hmemz0 fun a h1 h2 => Or.inl ⟨(eAddr_ge eBase k L 0 t).trans h1, h2.trans_le h0e⟩)
      have hz1_z0 : MemExcept z0 z1 (fun a => InRange a eBase (eBase + (2 * k) * (8 * L)) ∨ a = sb + 112) :=
        (MemExcept.of_mem_eq hmb7_z0 _).trans (MemExcept.of_memOnlyIn hmemz1 fun a h1 h2 => Or.inl ⟨(eAddr_ge eBase k L 1 t).trans h1, h2.trans_le h1e⟩)
      have hc4_z1 : MemExcept z1 c4 (fun a => InRange a eBase (eBase + (2 * k) * (8 * L)) ∨ a = sb + 112) := fun a ha hn => by
        rw [show rdW c4 a = rdW c3 a by simp [rdW, MachineState.getMem, hmc4], hfrc3 a ha (by intro heq; exact hn (Or.inr heq))]
        simp [rdW, MachineState.getMem, hmc2, hmc1]
      exact hz0_s.trans (hz1_z0.trans hc4_z1)
    have hinv' : ∀ u, u < t + 1 → readE c4 eBase k L 0 u = 0 ∧ readE c4 eBase k L 1 u = 0 := by
      intro u hu
      have hnot_112 : ∀ bank, bank * k + u < 5 * k + 1 → ∀ l, l < L → eAddr eBase k L bank u + 8 * l ≠ sb + 112 := fun bank hbi l hl => by
        have hd := eAddr_disj_hdr he_hdr hbi; omega
      have hc4_z1_e : ∀ bank, bank * k + u < 5 * k + 1 → readE c4 eBase k L bank u = readE z1 eBase k L bank u := fun bank hbi => by
        have hle := eAddr_le_end (eBase := eBase) (L := L) hbi
        exact getS_congr fun l hl => by
          let a := eAddr eBase k L bank u + 8 * l
          change rdW c4 a = rdW z1 a
          rw [show rdW c4 a = rdW c3 a by simp [rdW, MachineState.getMem, hmc4], hfrc3 a (by omega) (hnot_112 bank hbi l hl)]
          simp [rdW, MachineState.getMem, hmc2, hmc1]
      by_cases hut : u = t
      · subst u
        have h0_z1 : getU z1 (eAddr eBase k L 0 t) L = 0 := by
          have hle := eAddr_le_end (eBase := eBase) (L := L) (show 0 * k + t < 5 * k + 1 by omega)
          have hdisj := eAddr_disj_eAddr (eBase := eBase) (k := k) (L := L) (show 0 * k + t ≠ 1 * k + t by omega)
          rw [hmemz1.getU_eq (by omega) hdisj,
              show getU b7 (eAddr eBase k L 0 t) L = getU z0 (eAddr eBase k L 0 t) L from
                getU_congr fun _ _ => by simp [rdW, MachineState.getMem, hmb7_z0], hUz0]
        constructor
        · rw [hc4_z1_e 0 (by omega)]; unfold readE getS; rw [h0_z1]; simp
        · rw [hc4_z1_e 1 (by omega)]; unfold readE getS; rw [hUz1]; simp
      · have hu_lt : u < t := by omega
        have hle0 := eAddr_le_end (eBase := eBase) (L := L) (show 0 * k + u < 5 * k + 1 by omega)
        have hle1 := eAddr_le_end (eBase := eBase) (L := L) (show 1 * k + u < 5 * k + 1 by omega)
        constructor
        · rw [hc4_z1_e 0 (by omega)]; unfold readE
          rw [hmemz1.getS_eq (by omega) (eAddr_disj_eAddr (show 0 * k + u ≠ 1 * k + t by omega)),
              show getS b7 (eAddr eBase k L 0 u) L = getS z0 (eAddr eBase k L 0 u) L from
                getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmb7_z0],
              hmemz0.getS_eq (by omega) (eAddr_disj_eAddr (show 0 * k + u ≠ 0 * k + t by omega)),
              show getS a7 (eAddr eBase k L 0 u) L = getS s (eAddr eBase k L 0 u) L from
                getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma7_s]]
          exact (hinv u hu_lt).1
        · rw [hc4_z1_e 1 (by omega)]; unfold readE
          rw [hmemz1.getS_eq (by omega) (eAddr_disj_eAddr (show 1 * k + u ≠ 1 * k + t by omega)),
              show getS b7 (eAddr eBase k L 1 u) L = getS z0 (eAddr eBase k L 1 u) L from
                getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmb7_z0],
              hmemz0.getS_eq (by omega) (eAddr_disj_eAddr (show 1 * k + u ≠ 0 * k + t by omega)),
              show getS a7 (eAddr eBase k L 1 u) L = getS s (eAddr eBase k L 1 u) L from
                getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma7_s]]
          exact (hinv u hu_lt).2
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hfin⟩ :=
      ih (t + 1) c4 (by omega) hpcc4
        ((hcs_c4 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
        ((hcs_c4 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
        ((hcs_c4 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs_c4 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs_c4 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hx23)
        (by rw [show rdW c4 (sb + 112) = rdW c3 (sb + 112) by simp [rdW, MachineState.getMem, hmc4], hwrc3, hx5_c2])
        hinv'
    have r_step := ((((GuardedRunsLe.of_exact ((((((((r1.thenDo r2).thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7)).thenDo rz0).thenDo
      (GuardedRunsLe.of_exact (((((((rb0.thenDo rb1).thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7))).thenDo rz1).thenDo
      (GuardedRunsLe.of_exact (((rc1.thenDo rc2).thenDo rc3).thenDo rc4))
    refine ⟨sf, (r_step.thenDo rf).mono (by simp only [Nat.succ_mul]; omega) (by simp only [instructionCycles, Nat.succ_mul]; omega),
      hpcf, fun r hr h1 => (hregf r hr h1).trans (hcs_c4 r hr h1), hmem_step.trans hmemf, hfin⟩

-- =====================================================================
-- 2. en_m1_loop (1381..1390): T_A[2L] := T_A[2L] - 1 (exact when T_A > 0)
-- =====================================================================
theorem en_m1_loop {regions : MemoryRegions} {ptr N : Nat}
    (hbuf : BufOk regions ptr N true) (hN : N < 2 ^ 60) :
    ∀ (rem i b : Nat) (s0 s : State),
      i + rem = N → b ≤ 1 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 1381) →
      s.getReg .x5 = BitVec.ofNat 64 ptr →
      s.getReg .x6 = BitVec.ofNat 64 N →
      s.getReg .x7 = BitVec.ofNat 64 b →
      s.getReg .x28 = BitVec.ofNat 64 i →
      (∀ t, i ≤ t → t < N → rdW s (ptr + 8 * t) = rdW s0 (ptr + 8 * t)) →
      getU s ptr i + 1 = getU s0 ptr i + b * 2 ^ (64 * i) →
      ∃ sf : State,
        GuardedRunsLe regions s sf (1 + rem * 10) (1 + rem * 10) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1391) ∧
        (∀ r, r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → sf.getReg r = s.getReg r) ∧
        MemOnlyIn s sf (ptr + 8 * i) (ptr + 8 * N) ∧
        (∃ bf : Nat, bf ≤ 1 ∧ getU sf ptr N + 1 = getU s0 ptr N + bf * 2 ^ (64 * N)) := by
  have hp_lt := hbuf.lt_pow64
  intro rem
  induction rem with
  | zero =>
    intro i b s0 s hsum hb hpc _ hx6 _ hx28 _ hinv
    have hi : i = N := by omega
    subst i
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 1381) (target := 1391) (by omega) hpc dec_1381 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx28, hx6, bv64_bge_true_of_ge le_rfl (by omega)]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc]
          rw [show (40 : BitVec 13) = BitVec.ofNat 13 40 from rfl]
          exact congrArg s.setPC (pc_branch_fwd (idx := 1381) (target := 1391) (off := 40) (by decide) (by decide)))
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      fun r _ _ _ _ _ => hr1 r, MemOnlyIn.of_mem_eq hm1 _ _,
      ⟨b, hb, by rw [show getU s1 ptr N = getU s ptr N from getU_congr fun _ _ => by simp [rdW, MachineState.getMem, hm1]]; exact hinv⟩⟩
  | succ rem ih =>
    intro i b s0 s hsum hb hpc hx5 hx6 hx7 hx28 hrest hinv
    have hi_lt : i < N := by omega
    have hw := hbuf.word hi_lt
    have hwr := hbuf.toRead.word hi_lt
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := 1381) (target := 1382) (by omega) hpc dec_1381 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx28, hx6, bv64_bge_false_of_lt hi_lt (by omega)]
          simp only [not_true_eq_false, ite_false, hpc]; exact congrArg s.setPC (pc_add4 1381))
    obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 1382) (rd := .x29) (val := BitVec.ofNat 64 (8 * i)) (by omega) hpc1 dec_1382 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr1 .x28).trans hx28, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 1383) (rd := .x29) (val := BitVec.ofNat 64 (ptr + 8 * i)) (by omega) hpc2 dec_1383 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5), hx29_2, bv64_add]) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx30_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3) (idx := 1384) (addr := ptr + 8 * i) (by omega) hpc3 dec_1384 (by rw [hx29_3, sext12_zero, BitVec.add_zero]) hwr.1 hwr.2.1 hwr.2.2 (by decide)
    have hms3 : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    let w := rdW s0 (ptr + 8 * i)
    have hx30_w : s4.getReg .x30 = w := by
      rw [hx30_4]; dsimp only [w]
      rw [show rdW s3 (ptr + 8 * i) = rdW s (ptr + 8 * i) by simp [rdW, MachineState.getMem, hms3], hrest i le_rfl hi_lt]
    let b' : Nat := if w.toNat < b then 1 else 0
    obtain ⟨s5, r5, hpc5, hm5, hx31_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := 1385) (rd := .x31) (val := BitVec.ofNat 64 b') (by omega) hpc4 dec_1385 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx30_w, (hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7)))]
          have hult : w.ult (BitVec.ofNat 64 b) = decide (w.toNat < b) := by
            simp [BitVec.ult, bv64_toNat_eq (by omega : b < 2 ^ 64)]
          by_cases hlt : w.toNat < b <;> simp [b', hult, hlt]) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx30_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := 1386) (rd := .x30) (val := w - BitVec.ofNat 64 b) (by omega) hpc5 dec_1386 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr5 .x30 (by decide)).trans hx30_w, (hr5 .x7 (by decide)).trans ((hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7))))]) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := 1387) (rd := .x7) (val := BitVec.ofNat 64 b') (by omega) hpc6 dec_1387 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr6 .x31 (by decide)).trans hx31_5, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ := step_sd_ex (regions := regions) (s := s7) (idx := 1388) (addr := ptr + 8 * i) (by omega) hpc7 dec_1388 (by rw [(hr7 .x29 (by decide)).trans ((hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans hx29_3))), sext12_zero, BitVec.add_zero]) hw.1 hw.2.1 hw.2.2
    obtain ⟨s9, r9, hpc9, hm9, hx28_9, hr9⟩ := step_alu_ex (regions := regions) (s := s8) (idx := 1389) (rd := .x28) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpc8 dec_1389 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr8 .x28).trans ((hr7 .x28 (by decide)).trans ((hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28))))))), bv64_add_one (by omega)]) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_j_ex (regions := regions) (s := s9) (idx := 1390) (target := 1381) (by omega) hpc9 dec_1390 (pc_jal_bwd (off := 2097116) (by decide) (by decide) (by omega) (by decide))
    have hms7 : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans hms3)))
    have hmem_step : MemOnlyIn s s10 (ptr + 8 * i) (ptr + 8 * (i + 1)) := fun a ha hdisj => by
      rw [show rdW s10 a = rdW s8 a by simp [rdW, MachineState.getMem, hm10, hm9], hfr8 a ha (by omega)]
      simp [rdW, MachineState.getMem, hms7]
    have hkeep : ∀ r, r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s10.getReg r = s.getReg r := fun r h7 h28 h29 h30 h31 =>
      (hr10 r).trans ((hr9 r h28).trans ((hr8 r).trans ((hr7 r h7).trans ((hr6 r h30).trans ((hr5 r h31).trans ((hr4 r h30).trans ((hr3 r h29).trans ((hr2 r h29).trans (hr1 r)))))))))
    have hword_eq : (w - BitVec.ofNat 64 b).toNat + b = w.toNat + b' * 2 ^ 64 := by
      have hwlt := w.isLt
      rw [BitVec.toNat_sub, bv64_toNat_eq (by omega : b < 2 ^ 64)]
      dsimp only [b']; split_ifs <;> omega
    have hinv' : getU s10 ptr (i + 1) + 1 = getU s0 ptr (i + 1) + b' * 2 ^ (64 * (i + 1)) := by
      rw [getU_succ, getU_succ, hmem_step.getU_eq (by omega) (Or.inl le_rfl)]
      have hwi : rdW s10 (ptr + 8 * i) = w - BitVec.ofNat 64 b := by
        rw [show rdW s10 (ptr + 8 * i) = rdW s8 (ptr + 8 * i) by simp [rdW, MachineState.getMem, hm10, hm9], hwr8, (hr7 .x30 (by decide)).trans hx30_6]
      rw [hwi]
      have hp : 2 ^ (64 * (i + 1)) = 2 ^ 64 * 2 ^ (64 * i) := by rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
      have hmul := congrArg (· * 2 ^ (64 * i)) hword_eq
      have h1 : (w - BitVec.ofNat 64 b).toNat * 2 ^ (64 * i) + b * 2 ^ (64 * i) =
          w.toNat * 2 ^ (64 * i) + b' * (2 ^ 64 * 2 ^ (64 * i)) := by linarith [hmul]
      dsimp only [w] at h1
      rw [hp]; linarith [hinv, h1]
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hbf⟩ :=
      ih (i + 1) b' s0 s10 (by omega) (by dsimp only [b']; split_ifs <;> omega) hpc10
        ((hkeep .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx5)
        ((hkeep .x6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx6)
        ((hr10 .x7).trans ((hr9 .x7 (by decide)).trans ((hr8 .x7).trans hx7_7)))
        ((hr10 .x28).trans hx28_9)
        (fun t ht1 ht2 => (hmem_step.rdW_eq (by omega) (Or.inr (by omega))).trans (hrest t (by omega) ht2))
        hinv'
    have r_step := GuardedRunsLe.of_exact (((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10)
    refine ⟨sf, (r_step.thenDo rf).mono (by simp only [Nat.succ_mul]; omega) (by simp only [instructionCycles, Nat.succ_mul]; omega),
      hpcf, fun r h7 h28 h29 h30 h31 => (hregf r h7 h28 h29 h30 h31).trans (hkeep r h7 h28 h29 h30 h31),
      (hmem_step.mono le_rfl (by omega)).trans (hmemf.mono (by omega) le_rfl), hbf⟩

-- =====================================================================
-- 3. Parameterized sign-extension block (1431..1444 and 1500..1513):
--    sign-extends T_A[0..L-1] into T_A[0..2L-1]
-- =====================================================================
private theorem en_sx_loop {regions : MemoryRegions} {ptr L lp idxEnd : Nat}
    (hbuf : BufOk regions ptr (2 * L) true) (hL : L < 2 ^ 59)
    (hlp : lp + 8 < 2 ^ 40)
    (hd0 : (image.code[lp]?).bind decodeInstruction = some (.base (.BGE .x7 .x28 (24 : BitVec 13))))
    (hd1 : (image.code[lp + 1]?).bind decodeInstruction = some (.base (.SLLI .x29 .x7 (3 : BitVec 6))))
    (hd2 : (image.code[lp + 2]?).bind decodeInstruction = some (.base (.ADD .x29 .x5 .x29)))
    (hd3 : (image.code[lp + 3]?).bind decodeInstruction = some (.base (.SD .x29 .x6 (0 : BitVec 12))))
    (hd4 : (image.code[lp + 4]?).bind decodeInstruction = some (.base (.ADDI .x7 .x7 (1 : BitVec 12))))
    (hd5 : (image.code[lp + 5]?).bind decodeInstruction = some (.base (.JAL .x0 (2097132 : BitVec 21))))
    (hend : lp + 6 = idxEnd) :
    ∀ (rem i : Nat) (fill : BitVec 64) (s : State),
      L ≤ i → i + rem = 2 * L →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lp) →
      s.getReg .x5 = BitVec.ofNat 64 ptr →
      s.getReg .x6 = fill →
      s.getReg .x7 = BitVec.ofNat 64 i →
      s.getReg .x28 = BitVec.ofNat 64 (2 * L) →
      (∀ t, L ≤ t → t < i → rdW s (ptr + 8 * t) = fill) →
      ∃ sf : State,
        GuardedRunsLe regions s sf (1 + rem * 6) (1 + rem * 6) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * idxEnd) ∧
        (∀ r, r ≠ .x7 → r ≠ .x29 → sf.getReg r = s.getReg r) ∧
        MemOnlyIn s sf (ptr + 8 * i) (ptr + 8 * (2 * L)) ∧
        (∀ t, L ≤ t → t < 2 * L → rdW sf (ptr + 8 * t) = fill) := by
  have hp_lt := hbuf.lt_pow64
  intro rem
  induction rem with
  | zero =>
    intro i fill s _ hsum hpc _ _ hx7 hx28 hinv
    have hi : i = 2 * L := by omega
    subst i
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := lp) (target := idxEnd) (by omega) hpc hd0 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx7, hx28, bv64_bge_true_of_ge le_rfl (by omega)]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc]
          rw [show (24 : BitVec 13) = BitVec.ofNat 13 24 from rfl]
          exact congrArg s.setPC (pc_branch_fwd (idx := lp) (target := idxEnd) (off := 24) (by decide) (by omega)))
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      fun r _ _ => hr1 r, MemOnlyIn.of_mem_eq hm1 _ _,
      fun t ht1 ht2 => by simp [rdW, MachineState.getMem, hm1]; exact hinv t ht1 ht2⟩
  | succ rem ih =>
    intro i fill s hiL hsum hpc hx5 hx6 hx7 hx28 hinv
    have hi_lt : i < 2 * L := by omega
    have hw := hbuf.word hi_lt
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s) (idx := lp) (target := lp + 1) (by omega) hpc hd0 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx7, hx28, bv64_bge_false_of_lt hi_lt (by omega)]
          simp only [not_true_eq_false, ite_false, hpc]; exact congrArg s.setPC (pc_add4 lp))
    obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := lp + 1) (rd := .x29) (val := BitVec.ofNat 64 (8 * i)) (by omega) hpc1 hd1 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr1 .x7).trans hx7, slli3_eq_mul8 (by omega)]) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := lp + 2) (rd := .x29) (val := BitVec.ofNat 64 (ptr + 8 * i)) (by omega) hpc2 hd2 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5), hx29_2, bv64_add]) (by decide)
    obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3) (idx := lp + 3) (addr := ptr + 8 * i) (by omega) hpc3 hd3 (by rw [hx29_3, sext12_zero, BitVec.add_zero]) hw.1 hw.2.1 hw.2.2
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4) (idx := lp + 4) (rd := .x7) (val := BitVec.ofNat 64 (i + 1)) (by omega) hpc4 hd4 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr4 .x7).trans ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7))), bv64_add_one (by omega)]) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_j_ex (regions := regions) (s := s5) (idx := lp + 5) (target := lp) (by omega) hpc5 hd5 (pc_jal_bwd (off := 2097132) (by decide) (by decide) (by omega) (by omega))
    have hms3 : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hmem_step : MemOnlyIn s s6 (ptr + 8 * i) (ptr + 8 * (i + 1)) := fun a ha hdisj => by
      rw [show rdW s6 a = rdW s4 a by simp [rdW, MachineState.getMem, hm6, hm5], hfr4 a ha (by omega)]
      simp [rdW, MachineState.getMem, hms3]
    have hinv' : ∀ t, L ≤ t → t < i + 1 → rdW s6 (ptr + 8 * t) = fill := fun t ht1 ht2 => by
      by_cases hti : t = i
      · subst t; rw [show rdW s6 (ptr + 8 * i) = rdW s4 (ptr + 8 * i) by simp [rdW, MachineState.getMem, hm6, hm5], hwr4]
        exact (hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans ((hr1 .x6).trans hx6))
      · rw [hmem_step.rdW_eq (by omega) (Or.inl (by omega))]; exact hinv t ht1 (by omega)
    have hkeep : ∀ r, r ≠ .x7 → r ≠ .x29 → s6.getReg r = s.getReg r := fun r h7 h29 =>
      (hr6 r).trans ((hr5 r h7).trans ((hr4 r).trans ((hr3 r h29).trans ((hr2 r h29).trans (hr1 r)))))
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hfin⟩ :=
      ih (i + 1) fill s6 (by omega) (by omega) hpc6
        ((hkeep .x5 (by decide) (by decide)).trans hx5)
        ((hkeep .x6 (by decide) (by decide)).trans hx6)
        ((hr6 .x7).trans hx7_5)
        ((hkeep .x28 (by decide) (by decide)).trans hx28) hinv'
    have r_step := GuardedRunsLe.of_exact (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6)
    refine ⟨sf, (r_step.thenDo rf).mono (by simp only [Nat.succ_mul]; omega) (by simp only [instructionCycles, Nat.succ_mul]; omega),
      hpcf, fun r h7 h29 => (hregf r h7 h29).trans (hkeep r h7 h29),
      (hmem_step.mono le_rfl (by omega)).trans (hmemf.mono (by omega) le_rfl), hfin⟩

theorem en_sext_block {regions : MemoryRegions} {tb L base : Nat}
    (h_ta : BufOk regions tb (2 * L) true) (hLpos : 0 < L) (hL : L < 2 ^ 59)
    (hbase : base + 16 < 2 ^ 40)
    (hd0 : (image.code[base]?).bind decodeInstruction = some (.base (.ADDI .x5 .x22 (0 : BitVec 12))))
    (hd1 : (image.code[base + 1]?).bind decodeInstruction = some (.base (.ADDI .x6 .x9 (4095 : BitVec 12))))
    (hd2 : (image.code[base + 2]?).bind decodeInstruction = some (.base (.SLLI .x6 .x6 (3 : BitVec 6))))
    (hd3 : (image.code[base + 3]?).bind decodeInstruction = some (.base (.ADD .x6 .x5 .x6)))
    (hd4 : (image.code[base + 4]?).bind decodeInstruction = some (.base (.LD .x6 .x6 (0 : BitVec 12))))
    (hd5 : (image.code[base + 5]?).bind decodeInstruction = some (.base (.SRAI .x6 .x6 (63 : BitVec 6))))
    (hd6 : (image.code[base + 6]?).bind decodeInstruction = some (.base (.ADDI .x7 .x9 (0 : BitVec 12))))
    (hd7 : (image.code[base + 7]?).bind decodeInstruction = some (.base (.SLLI .x28 .x9 (1 : BitVec 6))))
    (hd8 : (image.code[base + 8]?).bind decodeInstruction = some (.base (.BGE .x7 .x28 (24 : BitVec 13))))
    (hd9 : (image.code[base + 9]?).bind decodeInstruction = some (.base (.SLLI .x29 .x7 (3 : BitVec 6))))
    (hd10 : (image.code[base + 10]?).bind decodeInstruction = some (.base (.ADD .x29 .x5 .x29)))
    (hd11 : (image.code[base + 11]?).bind decodeInstruction = some (.base (.SD .x29 .x6 (0 : BitVec 12))))
    (hd12 : (image.code[base + 12]?).bind decodeInstruction = some (.base (.ADDI .x7 .x7 (1 : BitVec 12))))
    (hd13 : (image.code[base + 13]?).bind decodeInstruction = some (.base (.JAL .x0 (2097132 : BitVec 21))))
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * base))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (9 + 6 * L) (9 + 6 * L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * (base + 14)) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
      MemOnlyIn s sf (tb + 8 * L) (tb + 8 * (2 * L)) ∧
      getS sf tb (2 * L) = getS s tb L := by
  have hta_lt := h_ta.lt_pow64
  have htop_r := h_ta.toRead.word (show L - 1 < 2 * L by omega)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_alu_ex (regions := regions) (s := s) (idx := base) (rd := .x5) (val := BitVec.ofNat 64 tb) (by omega) hpc hd0 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx22, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_alu_ex (regions := regions) (s := s1) (idx := base + 1) (rd := .x6) (val := BitVec.ofNat 64 (L - 1)) (by omega) hpc1 hd1 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr1 .x9 (by decide)).trans hx9, bv64_add_4095_en hLpos (by omega)]) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_alu_ex (regions := regions) (s := s2) (idx := base + 2) (rd := .x6) (val := BitVec.ofNat 64 (8 * (L - 1))) (by omega) hpc2 hd2 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx6_2, slli3_eq_mul8 (by omega)]) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3) (idx := base + 3) (rd := .x6) (val := BitVec.ofNat 64 (tb + 8 * (L - 1))) (by omega) hpc3 hd3 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1), hx6_3, bv64_add]) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4) (idx := base + 4) (addr := tb + 8 * (L - 1)) (by omega) hpc4 hd4 (by rw [hx6_4, sext12_zero, BitVec.add_zero]) htop_r.1 htop_r.2.1 htop_r.2.2 (by decide)
  let topW := rdW s (tb + 8 * (L - 1))
  have hms4 : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hx6_w : s5.getReg .x6 = topW := by rw [hx6_5]; simp [topW, rdW, MachineState.getMem, hms4]
  let fill : BitVec 64 := topW.sshiftRight 63
  obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5) (idx := base + 5) (rd := .x6) (val := fill) (by omega) hpc5 hd5 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx6_w]; rfl) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6) (idx := base + 6) (rd := .x7) (val := BitVec.ofNat 64 L) (by omega) hpc6 hd6 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hx9))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx28_8, hr8⟩ := step_alu_ex (regions := regions) (s := s7) (idx := base + 7) (rd := .x28) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpc7 hd7 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hx9)))))), bv64_slli1_en (by omega)]) (by decide)
  have hms8 : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans hms4)))
  have hcs8 : ∀ r, IsCalleeSaved r → s8.getReg r = s.getReg r := fun r hr => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr8 r hn.2.2.2).trans ((hr7 r hn.2.2.1).trans ((hr6 r hn.2.1).trans ((hr5 r hn.2.1).trans ((hr4 r hn.2.1).trans ((hr3 r hn.2.1).trans ((hr2 r hn.2.1).trans (hr1 r hn.1)))))))
  obtain ⟨sf, rf, hpcf, hregf, hmemf, hhi⟩ :=
    en_sx_loop (lp := base + 8) (idxEnd := base + 14) h_ta hL (by omega) hd8 hd9 hd10 hd11 hd12 hd13 (by omega) L L fill s8 le_rfl (by omega) hpc8
      ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1)))))))
      ((hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans hx6_6))
      ((hr8 .x7 (by decide)).trans hx7_7) hx28_8 (fun _ h1 h2 => by omega)
  have hsext : getS sf tb (2 * L) = getS s tb L := by
    have hlo : ∀ t, t < L → rdW sf (tb + 8 * t) = rdW s (tb + 8 * t) := fun t ht => by
      rw [hmemf.rdW_eq (by omega) (Or.inl (by omega))]; simp [rdW, MachineState.getMem, hms8]
    exact getS_sign_extend_2L (s := s) (s' := sf) (src := tb) (dst := tb) hLpos hlo hhi
  have r_pre := GuardedRunsLe.of_exact (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8)
  refine ⟨sf, (r_pre.thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega), hpcf,
    fun r hr => (hregf r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hcs8 r hr),
    (MemOnlyIn.of_mem_eq hms8 _ _).trans hmemf, hsext⟩

-- =====================================================================
-- 4. Parameterized en_sj_loop (1294..1322 and 1568..1596):
--    accumulates T_SJ := T_SJ + ∑_{t=cur}^{k-1} M[t][j] * x[t]
-- =====================================================================
def cEnSjStep (L : Nat) : Nat := 40 + (120 + 64 * L + L * (13 + 21 * L)) + (4 + 15 * L)

theorem en_sj_loop {regions : MemoryRegions} {eBase mBase k L sb tb j lp offMul offAdd : Nat}
    {B : Fin k → Fin k → Int}
    (he : BufOk regions eBase ((5 * k + 1) * L) true)
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) false)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_sa : BufOk regions (tb + 9 * (8 * L)) L true)
    (h_sb : BufOk regions (tb + 10 * (8 * L)) L true)
    (h_sj : BufOk regions (tb + 19 * (8 * L)) L true)
    (hhdr : HdrOk regions sb)
    (hL24 : L = 24) (hj : j < k) (hj16 : j < 16) (hk28 : k ≤ 28)
    (he_tb : eBase + (5 * k + 1) * (8 * L) ≤ tb ∨ tb + 48 * (8 * L) ≤ eBase)
    (he_hdr : eBase + (5 * k + 1) * (8 * L) ≤ sb ∨ sb + 256 ≤ eBase)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 48 * (8 * L) ≤ mBase)
    (hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 256 ≤ mBase)
    (htb_hdr : tb + 48 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    (hdet : (Matrix.of B).det ≠ 0)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 51)
    (hred : ∀ a b, 1 ≤ a → a < k → b < a →
      2 * |minorB (gramMat B) b a b| ≤ bD (gramMat B) (b + 1))
    (hlp : lp + 32 < 2 ^ 40)
    (hmul_off : 1048576 ≤ offMul ∧ offMul < 2097152 ∧
      4096 + 4 * lbl_bi_mul_s + (2097152 - offMul) = 4096 + 4 * (lp + 17))
    (hadd_off : 1048576 ≤ offAdd ∧ offAdd < 2097152 ∧
      4096 + 4 * lbl_bi_add + (2097152 - offAdd) = 4096 + 4 * (lp + 24))
    (hd0 : (image.code[lp]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (120 : BitVec 12))))
    (hd1 : (image.code[lp + 1]?).bind decodeInstruction = some (.base (.BGE .x5 .x8 (112 : BitVec 13))))
    (hd2 : (image.code[lp + 2]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (112 : BitVec 12))))
    (hd3 : (image.code[lp + 3]?).bind decodeInstruction = some (.base (.ADDI .x28 .x5 (1 : BitVec 12))))
    (hd4 : (image.code[lp + 4]?).bind decodeInstruction = some (.base (.MUL .x28 .x5 .x28)))
    (hd5 : (image.code[lp + 5]?).bind decodeInstruction = some (.base (.SRLI .x28 .x28 (1 : BitVec 6))))
    (hd6 : (image.code[lp + 6]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x6)))
    (hd7 : (image.code[lp + 7]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x18)))
    (hd8 : (image.code[lp + 8]?).bind decodeInstruction = some (.base (.ADD .x11 .x24 .x28)))
    (hd9 : (image.code[lp + 9]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (120 : BitVec 12))))
    (hd10 : (image.code[lp + 10]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (0 : BitVec 12))))
    (hd11 : (image.code[lp + 11]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x8)))
    (hd12 : (image.code[lp + 12]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x5)))
    (hd13 : (image.code[lp + 13]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x18)))
    (hd14 : (image.code[lp + 14]?).bind decodeInstruction = some (.base (.ADD .x12 .x23 .x28)))
    (hd15 : (image.code[lp + 15]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))))
    (hd16 : (image.code[lp + 16]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))))
    (hd17 : (image.code[lp + 17]?).bind decodeInstruction = some (.base (.JAL .x1 (BitVec.ofNat 21 offMul))))
    (hd18 : (image.code[lp + 18]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (19 : BitVec 12))))
    (hd19 : (image.code[lp + 19]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)))
    (hd20 : (image.code[lp + 20]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)))
    (hd21 : (image.code[lp + 21]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))))
    (hd22 : (image.code[lp + 22]?).bind decodeInstruction = some (.base (.ADDI .x12 .x22 (0 : BitVec 12))))
    (hd23 : (image.code[lp + 23]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))))
    (hd24 : (image.code[lp + 24]?).bind decodeInstruction = some (.base (.JAL .x1 (BitVec.ofNat 21 offAdd))))
    (hd25 : (image.code[lp + 25]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (120 : BitVec 12))))
    (hd26 : (image.code[lp + 26]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))))
    (hd27 : (image.code[lp + 27]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (120 : BitVec 12))))
    (hd28 : (image.code[lp + 28]?).bind decodeInstruction = some (.base (.JAL .x0 (2097040 : BitVec 21)))) :
    ∀ (rem t : Nat) (s0 s : State),
      j < t → t + rem = k →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lp) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x9 = BitVec.ofNat 64 L →
      s.getReg .x18 = BitVec.ofNat 64 (8 * L) →
      s.getReg .x21 = BitVec.ofNat 64 sb →
      s.getReg .x22 = BitVec.ofNat 64 tb →
      s.getReg .x23 = BitVec.ofNat 64 eBase →
      s.getReg .x24 = BitVec.ofNat 64 mBase →
      rdW s (sb + 112) = BitVec.ofNat 64 j →
      rdW s (sb + 120) = BitVec.ofNat 64 t →
      (∀ u, t ≤ u → u < k → readE s eBase k L 0 u = readE s0 eBase k L 0 u ∧
        |readE s0 eBase k L 0 u| ≤ 2 ^ 57) →
      (∀ u, t ≤ u → u < k → getS s (triAddr mBase L u j) L = minorB (gramMat B) j u j) →
      (getS s (tb + 19 * (8 * L)) L =
        ∑ u : Fin k, if j < u.val ∧ u.val < t then minorB (gramMat B) j u.val j * readE s0 eBase k L 0 u.val else 0) →
      (|getS s (tb + 19 * (8 * L)) L| ≤ ((t - (j + 1) : Nat) : Int) * 2 ^ 872) →
      ∃ sf : State,
        GuardedRunsLe regions s sf (2 + rem * cEnSjStep L) (2 + rem * cEnSjStep L) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * (lp + 29)) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (fun a => InRange a tb (tb + 2 * (8 * L)) ∨
          InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L)) ∨
          InRange a (tb + 19 * (8 * L)) (tb + 20 * (8 * L)) ∨
          MulsHdr sb a ∨ a = sb + 120) ∧
        getS sf (tb + 19 * (8 * L)) L = enumSj (gramMat B) (readXVec s0 eBase k L) j hj := by
  have hh_lt := hhdr.lt_pow64; have he_lt := he.lt_pow64; have hm_lt := hm.lt_pow64
  have htb_lt : tb + 20 * (8 * L) ≤ 2 ^ 64 := by have := h_sj.lt_pow64; omega
  have he_end : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by
    have h := he_lt; rwa [show 8 * ((5 * k + 1) * L) = (5 * k + 1) * (8 * L) by ring] at h
  have hm_end : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by
    have h := hm_lt; rwa [show 8 * (k * (k + 1) / 2 * L) = k * (k + 1) / 2 * (8 * L) by ring] at h
  have h112r := hhdr.toRead.word (show 14 < 32 by decide)
  have h120r := hhdr.toRead.word (show 15 < 32 by decide)
  have h120w := hhdr.word (show 15 < 32 by decide)
  have hLpos : 0 < L := by omega
  intro rem
  induction rem with
  | zero =>
    intro t s0 s hjt hsum hpc hx8 _ _ hx21 _ _ _ _ h120 _ _ hacc _
    have ht : t = k := by omega
    subst t
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := lp) (addr := sb + 120) (by omega) hpc hd0 (by rw [hx21, show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (off := 120) (by decide)]) h120r.1 h120r.2.1 h120r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := lp + 1) (target := lp + 29) (by omega) hpc1 hd1 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h120, (hr1 .x8 (by decide)).trans hx8, bv64_bge_true_of_ge le_rfl (by omega)]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc1]
          rw [show (112 : BitVec 13) = BitVec.ofNat 13 112 from rfl]
          exact congrArg s1.setPC (pc_branch_fwd (idx := lp + 1) (target := lp + 29) (off := 112) (by decide) (by omega)))
    have hmeq : s2.mem = s.mem := hm2.trans hm1
    refine ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by omega) (by omega), hpc2,
      fun r hr h1 => (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)),
      MemExcept.of_mem_eq hmeq _, ?_⟩
    rw [show getS s2 (tb + 19 * (8 * L)) L = getS s (tb + 19 * (8 * L)) L from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmeq], hacc]
    unfold enumSj readXVec
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u; simp [Finset.mem_Ioi, Fin.lt_def, u.isLt]
  | succ rem ih =>
    intro t s0 s hjt hsum hpc hx8 hx9 hx18 hx21 hx22 hx23 hx24 h112 h120 hx_inv hM_inv hacc hacc_bnd
    have ht_lt : t < k := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := lp) (addr := sb + 120) (by omega) hpc hd0 (by rw [hx21, show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (off := 120) (by decide)]) h120r.1 h120r.2.1 h120r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := lp + 1) (target := lp + 2) (by omega) hpc1 hd1 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h120, (hr1 .x8 (by decide)).trans hx8, bv64_bge_false_of_lt ht_lt (by omega)]
          simp only [not_true_eq_false, ite_false, hpc1]; exact congrArg s1.setPC (pc_add4 (lp + 1)))
    have hcs2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s2.getReg r = s.getReg r := fun r hr h1 =>
      (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))
    have hms2 : s2.mem = s.mem := hm2.trans hm1
    have hx5_2 : s2.getReg .x5 = BitVec.ofNat 64 t := (hr2 .x5).trans (hx5_1.trans h120)
    -- lp+2..lp+17: bi_mul_s(T_A, &M[t][j], &x[t], L)
    obtain ⟨a1, ra1, hpca1, hma1, hx6_a1, hra1⟩ := step_ld_ex (regions := regions) (s := s2) (idx := lp + 2) (addr := sb + 112) (by omega) hpc2 hd2 (by rw [(hcs2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
    obtain ⟨a2, ra2, hpca2, hma2, hx28_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := lp + 3) (rd := .x28) (val := BitVec.ofNat 64 t + 1#64) (by omega) hpca1 hd3 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra1 .x5 (by decide)).trans hx5_2, sext12_one]) (by decide)
    obtain ⟨a3, ra3, hpca3, hma3, hx28_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := lp + 4) (rd := .x28) (val := BitVec.ofNat 64 t * (BitVec.ofNat 64 t + 1#64)) (by omega) hpca2 hd4 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra2 .x5 (by decide)).trans ((hra1 .x5 (by decide)).trans hx5_2), hx28_a2]) (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx28_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := lp + 5) (rd := .x28) (val := (BitVec.ofNat 64 t * (BitVec.ofNat 64 t + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpca3 hd5 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a3]) (by decide)
    obtain ⟨a5, ra5, hpca5, hma5, hx28_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := lp + 6) (rd := .x28) (val := (BitVec.ofNat 64 t * (BitVec.ofNat 64 t + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 j) (by omega) hpca4 hd6 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a4, (hra4 .x6 (by decide)).trans ((hra3 .x6 (by decide)).trans ((hra2 .x6 (by decide)).trans (hx6_a1.trans (by simpa [rdW, MachineState.getMem, hms2] using h112))))]) (by decide)
    obtain ⟨a6, ra6, hpca6, hma6, hx28_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := lp + 7) (rd := .x28) (val := BitVec.ofNat 64 (triIdx t j * (8 * L))) (by omega) hpca5 hd7 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a5, (hra5 .x18 (by decide)).trans ((hra4 .x18 (by decide)).trans ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans ((hcs2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18))))), bv64_triIdx_mul8L (by omega) (by omega) (by omega)]) (by decide)
    obtain ⟨a7, ra7, hpca7, hma7, hx11_a7, hra7⟩ := step_alu_ex (regions := regions) (s := a6) (idx := lp + 8) (rd := .x11) (val := BitVec.ofNat 64 (triAddr mBase L t j)) (by omega) hpca6 hd8 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra6 .x24 (by decide)).trans ((hra5 .x24 (by decide)).trans ((hra4 .x24 (by decide)).trans ((hra3 .x24 (by decide)).trans ((hra2 .x24 (by decide)).trans ((hra1 .x24 (by decide)).trans ((hcs2 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)))))), hx28_a6, bv64_add]; rfl) (by decide)
    have hcs_a7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a7.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x6 ∧ r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hra7 r hn.2.1).trans ((hra6 r hn.2.2).trans ((hra5 r hn.2.2).trans ((hra4 r hn.2.2).trans ((hra3 r hn.2.2).trans ((hra2 r hn.2.2).trans ((hra1 r hn.1).trans (hcs2 r hr h1)))))))
    have hma7_s : a7.mem = s.mem := hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans hms2))))))
    obtain ⟨a8, ra8, hpca8, hma8, hx5_a8, hra8⟩ := step_ld_ex (regions := regions) (s := a7) (idx := lp + 9) (addr := sb + 120) (by omega) hpca7 hd9 (by rw [(hcs_a7 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21, show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (off := 120) (by decide)]) h120r.1 h120r.2.1 h120r.2.2 (by decide)
    obtain ⟨a9, ra9, hpca9, hma9, hx28_a9, hra9⟩ := step_alu_ex (regions := regions) (s := a8) (idx := lp + 10) (rd := .x28) (val := 0#64) (by omega) hpca8 hd10 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨a10, ra10, hpca10, hma10, hx28_a10, hra10⟩ := step_alu_ex (regions := regions) (s := a9) (idx := lp + 11) (rd := .x28) (val := BitVec.ofNat 64 0 * BitVec.ofNat 64 k) (by omega) hpca9 hd11 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a9, (hra9 .x8 (by decide)).trans ((hra8 .x8 (by decide)).trans ((hcs_a7 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8))]) (by decide)
    obtain ⟨a11, ra11, hpca11, hma11, hx28_a11, hra11⟩ := step_alu_ex (regions := regions) (s := a10) (idx := lp + 12) (rd := .x28) (val := BitVec.ofNat 64 0 * BitVec.ofNat 64 k + BitVec.ofNat 64 t) (by omega) hpca10 hd12 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a10, (hra10 .x5 (by decide)).trans ((hra9 .x5 (by decide)).trans (hx5_a8.trans (by simpa [rdW, MachineState.getMem, hma7_s] using h120)))]) (by decide)
    obtain ⟨a12, ra12, hpca12, hma12, hx28_a12, hra12⟩ := step_alu_ex (regions := regions) (s := a11) (idx := lp + 13) (rd := .x28) (val := (BitVec.ofNat 64 0 * BitVec.ofNat 64 k + BitVec.ofNat 64 t) * BitVec.ofNat 64 (8 * L)) (by omega) hpca11 hd13 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a11, (hra11 .x18 (by decide)).trans ((hra10 .x18 (by decide)).trans ((hra9 .x18 (by decide)).trans ((hra8 .x18 (by decide)).trans ((hcs_a7 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18))))]) (by decide)
    obtain ⟨a13, ra13, hpca13, hma13, hx12_a13, hra13⟩ := step_alu_ex (regions := regions) (s := a12) (idx := lp + 14) (rd := .x12) (val := BitVec.ofNat 64 (eAddr eBase k L 0 t)) (by omega) hpca12 hd14 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra12 .x23 (by decide)).trans ((hra11 .x23 (by decide)).trans ((hra10 .x23 (by decide)).trans ((hra9 .x23 (by decide)).trans ((hra8 .x23 (by decide)).trans ((hcs_a7 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hx23))))), hx28_a12, bv64_eAddr_eq]) (by decide)
    obtain ⟨a14, ra14, hpca14, hma14, hx10_a14, hra14⟩ := step_alu_ex (regions := regions) (s := a13) (idx := lp + 15) (rd := .x10) (val := BitVec.ofNat 64 tb) (by omega) hpca13 hd15 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra13 .x22 (by decide)).trans ((hra12 .x22 (by decide)).trans ((hra11 .x22 (by decide)).trans ((hra10 .x22 (by decide)).trans ((hra9 .x22 (by decide)).trans ((hra8 .x22 (by decide)).trans ((hcs_a7 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨a15, ra15, hpca15, hma15, hx13_a15, hra15⟩ := step_alu_ex (regions := regions) (s := a14) (idx := lp + 16) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpca14 hd16 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra14 .x9 (by decide)).trans ((hra13 .x9 (by decide)).trans ((hra12 .x9 (by decide)).trans ((hra11 .x9 (by decide)).trans ((hra10 .x9 (by decide)).trans ((hra9 .x9 (by decide)).trans ((hra8 .x9 (by decide)).trans ((hcs_a7 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨a16, ra16, hpca16, hma16, hx1_a16, hra16⟩ := step_jal_ex (regions := regions) (s := a15) (idx := lp + 17) (target := lbl_bi_mul_s) (by omega) hpca15 hd17 (pc_jal_bwd hmul_off.1 hmul_off.2.1 (by omega) hmul_off.2.2) (by decide)
    have hma16_s : a16.mem = s.mem := (hma16.trans (hma15.trans (hma14.trans (hma13.trans (hma12.trans (hma11.trans (hma10.trans (hma9.trans hma8)))))))).trans hma7_s
    have hcs_a16 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a16.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hra16 r h1).trans ((hra15 r hn.2.2.2.1).trans ((hra14 r hn.2.1).trans ((hra13 r hn.2.2.1).trans ((hra12 r hn.2.2.2.2).trans ((hra11 r hn.2.2.2.2).trans ((hra10 r hn.2.2.2.2).trans ((hra9 r hn.2.2.2.2).trans ((hra8 r hn.1).trans (hcs_a7 r hr h1)))))))))
    have hdisj_m_sa : tb + 9 * (8 * L) + 8 * L ≤ triAddr mBase L t j ∨ triAddr mBase L t j + 8 * L ≤ tb + 9 * (8 * L) := by
      have hle := triAddr_le_end (mBase := mBase) (L := L) ht_lt (by omega : j ≤ t)
      have hge := triAddr_ge mBase L t j
      rcases hm_tb with h | h <;> simp only [hL24] at h hle hge ⊢ <;> [right; left] <;> omega
    have hdisj_m_hdr : triAddr mBase L t j + 8 * L ≤ sb ∨ sb + 256 ≤ triAddr mBase L t j := by
      have hle := triAddr_le_end (mBase := mBase) (L := L) ht_lt (by omega : j ≤ t)
      have hge := triAddr_ge mBase L t j
      rcases hm_hdr with h | h <;> [left; right] <;> omega
    obtain ⟨m1, rm1, hpcm1, hregm1, hmemm1, hSm1⟩ :=
      run_bi_mul_s h_ta (triAddr_buf hm ht_lt (by omega : j ≤ t)) (eAddr_buf he (show 0 * k + t < 5 * k + 1 by omega)).toRead h_sa h_sb hhdr hLpos (by omega) (by omega)
        (Or.inl (by omega)) hdisj_m_sa
        (eAddr_disj_slot he_tb (show 0 * k + t < 5 * k + 1 by omega) (slot := 10) (w := 8) (by decide)).symm
        (eAddr_disj_slot he_tb (show 0 * k + t < 5 * k + 1 by omega) (slot := 9) (w := 8) (by decide)).symm
        (htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
        (htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
        (htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) Or.inr)
        hdisj_m_hdr (eAddr_disj_hdr he_hdr (show 0 * k + t < 5 * k + 1 by omega))
        hpca16 hx1_a16
        ((hra16 .x10 (by decide)).trans ((hra15 .x10 (by decide)).trans hx10_a14))
        ((hra16 .x11 (by decide)).trans ((hra15 .x11 (by decide)).trans ((hra14 .x11 (by decide)).trans ((hra13 .x11 (by decide)).trans ((hra12 .x11 (by decide)).trans ((hra11 .x11 (by decide)).trans ((hra10 .x11 (by decide)).trans ((hra9 .x11 (by decide)).trans ((hra8 .x11 (by decide)).trans hx11_a7)))))))))
        ((hra16 .x12 (by decide)).trans ((hra15 .x12 (by decide)).trans ((hra14 .x12 (by decide)).trans hx12_a13)))
        ((hra16 .x13 (by decide)).trans hx13_a15)
        ((hcs_a16 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs_a16 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs_a16 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
    have hcs_m1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m1.getReg r = s.getReg r := fun r hr h1 =>
      (hregm1 r hr).trans (hcs_a16 r hr h1)
    have hprod_bnd : |minorB (gramMat B) j t j * readE s0 eBase k L 0 t| ≤ 2 ^ 872 := by
      have hmin := hred t j (by omega) ht_lt hjt
      have hbd := enum_bD_le B hdet hgs (m := j + 1) (by omega)
      have hbd_le : bD (gramMat B) (j + 1) ≤ 2 ^ 816 :=
        hbd.trans (pow_le_pow_right₀ (by norm_num) (by omega : 51 * (j + 1) ≤ 816))
      have hmin_le : |minorB (gramMat B) j t j| ≤ 2 ^ 815 := by
        have h2 : (2 : Int) * 2 ^ 815 = 2 ^ 816 := by rw [← pow_succ']
        omega
      have hx_le := (hx_inv t le_rfl ht_lt).2
      rw [abs_mul]
      calc |minorB (gramMat B) j t j| * |readE s0 eBase k L 0 t|
          ≤ 2 ^ 815 * 2 ^ 57 := mul_le_mul hmin_le hx_le (abs_nonneg _) (by positivity)
        _ = 2 ^ 872 := by rw [← pow_add]
    have hTA_val : getS m1 tb L = minorB (gramMat B) j t j * readE s0 eBase k L 0 t := by
      have h2L : getS m1 tb (2 * L) = minorB (gramMat B) j t j * readE s0 eBase k L 0 t := by
        rw [hSm1,
            show getS a16 (triAddr mBase L t j) L = getS s (triAddr mBase L t j) L from
              getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma16_s],
            show getS a16 (eAddr eBase k L 0 t) L = getS s (eAddr eBase k L 0 t) L from
              getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma16_s],
            hM_inv t le_rfl ht_lt]; congr 1; exact (hx_inv t le_rfl ht_lt).1
      have h872_lt : (2 : Int) ^ 872 < 2 ^ (64 * L - 1) := by
        rw [hL24]; exact pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
      exact getS_trunc_eq hLpos h2L (by have := abs_le.mp hprod_bnd; omega) (by have := abs_le.mp hprod_bnd; omega)
    -- lp+18..lp+24: bi_add(T_SJ, T_SJ, T_A, L)
    obtain ⟨b1, rb1, hpcb1, hmb1, hx10_b1, hrb1⟩ := step_alu_ex (regions := regions) (s := m1) (idx := lp + 18) (rd := .x10) (val := 19#64) (by omega) hpcm1 hd18 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨b2, rb2, hpcb2, hmb2, hx10_b2, hrb2⟩ := step_alu_ex (regions := regions) (s := b1) (idx := lp + 19) (rd := .x10) (val := BitVec.ofNat 64 (19 * (8 * L))) (by omega) hpcb1 hd19 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_b1, (hrb1 .x18 (by decide)).trans ((hcs_m1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (19#64 : BitVec 64) = BitVec.ofNat 64 19 from rfl, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨b3, rb3, hpcb3, hmb3, hx10_b3, hrb3⟩ := step_alu_ex (regions := regions) (s := b2) (idx := lp + 20) (rd := .x10) (val := BitVec.ofNat 64 (tb + 19 * (8 * L))) (by omega) hpcb2 hd20 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans ((hcs_m1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_b2, bv64_add]) (by decide)
    obtain ⟨b4, rb4, hpcb4, hmb4, hx11_b4, hrb4⟩ := step_alu_ex (regions := regions) (s := b3) (idx := lp + 21) (rd := .x11) (val := BitVec.ofNat 64 (tb + 19 * (8 * L))) (by omega) hpcb3 hd21 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_b3, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨b5, rb5, hpcb5, hmb5, hx12_b5, hrb5⟩ := step_alu_ex (regions := regions) (s := b4) (idx := lp + 22) (rd := .x12) (val := BitVec.ofNat 64 tb) (by omega) hpcb4 hd22 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb4 .x22 (by decide)).trans ((hrb3 .x22 (by decide)).trans ((hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans ((hcs_m1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨b6, rb6, hpcb6, hmb6, hx13_b6, hrb6⟩ := step_alu_ex (regions := regions) (s := b5) (idx := lp + 23) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcb5 hd23 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb5 .x9 (by decide)).trans ((hrb4 .x9 (by decide)).trans ((hrb3 .x9 (by decide)).trans ((hrb2 .x9 (by decide)).trans ((hrb1 .x9 (by decide)).trans ((hcs_m1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨b7, rb7, hpcb7, hmb7, hx1_b7, hrb7⟩ := step_jal_ex (regions := regions) (s := b6) (idx := lp + 24) (target := lbl_bi_add) (by omega) hpcb6 hd24 (pc_jal_bwd hadd_off.1 hadd_off.2.1 (by omega) hadd_off.2.2) (by decide)
    have hmb7_m1 : b7.mem = m1.mem := hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1)))))
    have h_ta_L : BufOk regions tb L true := by simpa using h_ta.sub (off := 0) (n := L) (by omega)
    obtain ⟨ad, rad, hpcad, hregad, hmemad, hUad⟩ :=
      run_bi_add h_sj h_sj.toRead h_ta_L.toRead (Or.inl rfl) (Or.inr (Or.inr (by omega))) (by omega) (by omega) hpcb7 hx1_b7
        ((hrb7 .x10 (by decide)).trans ((hrb6 .x10 (by decide)).trans ((hrb5 .x10 (by decide)).trans ((hrb4 .x10 (by decide)).trans hx10_b3))))
        ((hrb7 .x11 (by decide)).trans ((hrb6 .x11 (by decide)).trans ((hrb5 .x11 (by decide)).trans hx11_b4)))
        ((hrb7 .x12 (by decide)).trans ((hrb6 .x12 (by decide)).trans hx12_b5))
        ((hrb7 .x13 (by decide)).trans hx13_b6)
    have hcs_ad : ∀ r, IsCalleeSaved r → r ≠ .x1 → ad.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregad r hn.1).trans ((hrb7 r h1).trans ((hrb6 r hn.2.2.2.2).trans ((hrb5 r hn.2.2.2.1).trans ((hrb4 r hn.2.2.1).trans ((hrb3 r hn.2.1).trans ((hrb2 r hn.2.1).trans ((hrb1 r hn.2.1).trans (hcs_m1 r hr h1))))))))
    have hSJ_b7 : getS b7 (tb + 19 * (8 * L)) L = getS s (tb + 19 * (8 * L)) L := by
      refine getS_congr fun l hl => ?_
      let a := tb + 19 * (8 * L) + 8 * l
      change rdW b7 a = rdW s a
      rw [show rdW b7 a = rdW m1 a by simp [rdW, MachineState.getMem, hmb7_m1],
          hmemm1 a (by omega) (by simp only [InRange, MulsHdr, hL24] at htb_hdr ⊢; rintro (h | h | h) <;> [omega; (rcases htb_hdr with h1|h1 <;> omega); omega]),
          show rdW a16 a = rdW s a by simp [rdW, MachineState.getMem, hma16_s]]
    have hTA_b7 : getS b7 tb L = minorB (gramMat B) j t j * readE s0 eBase k L 0 t := by
      rw [show getS b7 tb L = getS m1 tb L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmb7_m1], hTA_val]
    have hsum_bnd : |getS s (tb + 19 * (8 * L)) L + minorB (gramMat B) j t j * readE s0 eBase k L 0 t| ≤
        ((t + 1 - (j + 1) : Nat) : Int) * 2 ^ 872 := by
      have htri := abs_add_le (getS s (tb + 19 * (8 * L)) L) (minorB (gramMat B) j t j * readE s0 eBase k L 0 t)
      have hcast : (((t + 1 - (j + 1) : Nat) : Int)) = ((t - (j + 1) : Nat) : Int) + 1 := by omega
      rw [hcast, add_mul, one_mul]; linarith
    have hSJ_ad : getS ad (tb + 19 * (8 * L)) L =
        getS s (tb + 19 * (8 * L)) L + minorB (gramMat B) j t j * readE s0 eBase k L 0 t := by
      have h8_lt : ((t + 1 - (j + 1) : Nat) : Int) * 2 ^ 872 < 2 ^ (64 * L - 1) := by
        have hle16 : ((t + 1 - (j + 1) : Nat) : Int) ≤ 32 := by omega
        have h1 : ((t + 1 - (j + 1) : Nat) : Int) * 2 ^ 872 ≤ 32 * 2 ^ 872 :=
          mul_le_mul_of_nonneg_right hle16 (by positivity)
        have h2 : (32 : Int) * 2 ^ 872 = 2 ^ 877 := by rw [show (32 : Int) = 2 ^ 5 by norm_num, ← pow_add]
        have h3 : (2 : Int) ^ 877 < 2 ^ (64 * L - 1) := by rw [hL24]; exact pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
        exact (h1.trans h2.le).trans_lt h3
      have habs := abs_le.mp hsum_bnd
      have hres := getS_add_of_getU hLpos hUad (by rw [hSJ_b7, hTA_b7]; omega) (by rw [hSJ_b7, hTA_b7]; omega)
      rwa [hSJ_b7, hTA_b7] at hres
    -- lp+25..lp+28: t := t + 1; j lp
    have h120_ad : rdW ad (sb + 120) = BitVec.ofNat 64 t := by
      let a := sb + 120
      change rdW ad a = _
      rw [hmemad.rdW_eq (by omega) (htb_hdr.elim (fun h => Or.inr (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inl (by omega))),
          show rdW b7 a = rdW m1 a by simp [rdW, MachineState.getMem, hmb7_m1],
          hmemm1 a (by omega) (by simp only [InRange, MulsHdr, hL24] at htb_hdr ⊢; rintro (h | h | h) <;> [rcases htb_hdr with h1|h1 <;> omega; omega; rcases htb_hdr with h1|h1 <;> omega]),
          show rdW a16 a = rdW s a by simp [rdW, MachineState.getMem, hma16_s], h120]
    obtain ⟨c1, rc1, hpcc1, hmc1, hx5_c1, hrc1⟩ := step_ld_ex (regions := regions) (s := ad) (idx := lp + 25) (addr := sb + 120) (by omega) hpcad hd25 (by rw [(hcs_ad .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21, show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (off := 120) (by decide)]) h120r.1 h120r.2.1 h120r.2.2 (by decide)
    obtain ⟨c2, rc2, hpcc2, hmc2, hx5_c2, hrc2⟩ := step_alu_ex (regions := regions) (s := c1) (idx := lp + 26) (rd := .x5) (val := BitVec.ofNat 64 (t + 1)) (by omega) hpcc1 hd26 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_c1, h120_ad, bv64_add_one (by omega)]) (by decide)
    obtain ⟨c3, rc3, hpcc3, hwrc3, hfrc3, hrc3⟩ := step_sd_ex (regions := regions) (s := c2) (idx := lp + 27) (addr := sb + 120) (by omega) hpcc2 hd27 (by rw [(hrc2 .x21 (by decide)).trans ((hrc1 .x21 (by decide)).trans ((hcs_ad .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)), show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (off := 120) (by decide)]) h120w.1 h120w.2.1 h120w.2.2
    obtain ⟨c4, rc4, hpcc4, hmc4, hrc4⟩ := step_j_ex (regions := regions) (s := c3) (idx := lp + 28) (target := lp) (by omega) hpcc3 hd28 (pc_jal_bwd (off := 2097040) (by decide) (by decide) (by omega) (by omega))
    have hcs_c4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → c4.getReg r = s.getReg r := fun r hr h1 => by
      have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrc4 r).trans ((hrc3 r).trans ((hrc2 r h5).trans ((hrc1 r h5).trans (hcs_ad r hr h1))))
    have hmem_step : MemExcept s c4 (fun a => InRange a tb (tb + 2 * (8 * L)) ∨
        InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L)) ∨
        InRange a (tb + 19 * (8 * L)) (tb + 20 * (8 * L)) ∨ MulsHdr sb a ∨ a = sb + 120) := by
      let P : Nat → Prop := fun a => InRange a tb (tb + 2 * (8 * L)) ∨
        InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L)) ∨
        InRange a (tb + 19 * (8 * L)) (tb + 20 * (8 * L)) ∨ MulsHdr sb a ∨ a = sb + 120
      have hm1_s : MemExcept s m1 P := (MemExcept.of_mem_eq hma16_s _).trans (hmemm1.mono fun a ha => by
        simp only [P, InRange] at ha ⊢
        rcases ha with h | h | h
        · left; omega
        · right; right; right; left; exact h
        · right; left; exact h)
      have had_m1 : MemExcept m1 ad P := (MemExcept.of_mem_eq hmb7_m1 _).trans (MemExcept.of_memOnlyIn hmemad fun a h1 h2 => Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩)))
      have hc4_ad : MemExcept ad c4 P := fun a ha hn => by
        rw [show rdW c4 a = rdW c3 a by simp [rdW, MachineState.getMem, hmc4], hfrc3 a ha (by intro heq; exact hn (Or.inr (Or.inr (Or.inr (Or.inr heq)))))]
        simp [rdW, MachineState.getMem, hmc2, hmc1]
      exact hm1_s.trans (had_m1.trans hc4_ad)
    have hSJ_c4 : getS c4 (tb + 19 * (8 * L)) L =
        getS s (tb + 19 * (8 * L)) L + minorB (gramMat B) j t j * readE s0 eBase k L 0 t := by
      rw [show getS c4 (tb + 19 * (8 * L)) L = getS ad (tb + 19 * (8 * L)) L from getS_congr fun l hl => by
        let a := tb + 19 * (8 * L) + 8 * l
        change rdW c4 a = rdW ad a
        rw [show rdW c4 a = rdW c3 a by simp [rdW, MachineState.getMem, hmc4],
            hfrc3 a (by omega) (by dsimp only [a]; rcases htb_hdr with h|h <;> simp only [hL24] at h ⊢ <;> omega)]
        simp [rdW, MachineState.getMem, hmc2, hmc1], hSJ_ad]
    have hacc' : getS c4 (tb + 19 * (8 * L)) L =
        ∑ u : Fin k, if j < u.val ∧ u.val < t + 1 then minorB (gramMat B) j u.val j * readE s0 eBase k L 0 u.val else 0 := by
      rw [hSJ_c4, hacc]
      have hsplit := (Finset.add_sum_erase Finset.univ
        (fun u : Fin k => if j < u.val ∧ u.val < t + 1 then minorB (gramMat B) j u.val j * readE s0 eBase k L 0 u.val else 0)
        (Finset.mem_univ (⟨t, ht_lt⟩ : Fin k))).symm
      rw [hsplit, ite_eq_left (by simp [hjt])]
      have hsplit2 := (Finset.add_sum_erase Finset.univ
        (fun u : Fin k => if j < u.val ∧ u.val < t then minorB (gramMat B) j u.val j * readE s0 eBase k L 0 u.val else 0)
        (Finset.mem_univ (⟨t, ht_lt⟩ : Fin k))).symm
      rw [hsplit2, ite_eq_right (by simp), zero_add, add_comm]; congr 1
      refine Finset.sum_congr rfl fun u hu => ?_
      have hne : u.val ≠ t := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
      have hiff : (j < u.val ∧ u.val < t) ↔ (j < u.val ∧ u.val < t + 1) := by omega
      simp [hiff]
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hfin⟩ :=
      ih (t + 1) s0 c4 (by omega) (by omega) hpcc4
        ((hcs_c4 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
        ((hcs_c4 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
        ((hcs_c4 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs_c4 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs_c4 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
        ((hcs_c4 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hx23)
        ((hcs_c4 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24)
        (by rw [hmem_step _ (by omega) (by simp only [InRange, MulsHdr, hL24] at htb_hdr ⊢; rintro (h|h|h|h|h) <;> first | (rcases htb_hdr with h1|h1 <;> omega) | omega)]; exact h112)
        (by rw [show rdW c4 (sb + 120) = rdW c3 (sb + 120) by simp [rdW, MachineState.getMem, hmc4], hwrc3, hx5_c2])
        (fun u hu1 hu2 => ⟨by
          have hle := eAddr_le_end (eBase := eBase) (L := L) (show 0 * k + u < 5 * k + 1 by omega)
          have hge := eAddr_ge eBase k L 0 u
          rw [show readE c4 eBase k L 0 u = readE s eBase k L 0 u from getS_congr fun l hl =>
            hmem_step _ (by omega) (by
              simp only [InRange, MulsHdr, hL24] at he_tb he_hdr hle hge ⊢
              rintro (h|h|h|h|h) <;> first | (rcases he_tb with h1|h1 <;> omega) | (rcases he_hdr with h1|h1 <;> omega))]
          exact (hx_inv u (by omega) hu2).1, (hx_inv u (by omega) hu2).2⟩)
        (fun u hu1 hu2 => by
          have hle := triAddr_le_end (mBase := mBase) (L := L) hu2 (by omega : j ≤ u)
          have hge := triAddr_ge mBase L u j
          rw [show getS c4 (triAddr mBase L u j) L = getS s (triAddr mBase L u j) L from getS_congr fun l hl =>
            hmem_step _ (by omega) (by
              simp only [InRange, MulsHdr, hL24] at hm_tb hm_hdr hle hge ⊢
              rintro (h|h|h|h|h) <;> first | (rcases hm_tb with h1|h1 <;> omega) | (rcases hm_hdr with h1|h1 <;> omega))]
          exact hM_inv u (by omega) hu2)
        hacc' (by rw [hSJ_c4]; exact hsum_bnd)
    have r_pre_m1 := GuardedRunsLe.of_exact (((((((((((((((((r1.thenDo r2).thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11).thenDo ra12).thenDo ra13).thenDo ra14).thenDo ra15).thenDo ra16)
    have r_pre_ad := GuardedRunsLe.of_exact ((((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7)
    have r_step := ((((r_pre_m1.thenDo rm1).thenDo r_pre_ad).thenDo rad).thenDo (GuardedRunsLe.of_exact (((rc1.thenDo rc2).thenDo rc3).thenDo rc4)))
    have hc_sj : cEnSjStep L = 40 + (120 + 64 * L + L * (13 + 21 * L)) + (4 + 15 * L) := rfl
    refine ⟨sf, (r_step.thenDo rf).mono (by rw [Nat.add_mul, one_mul, hc_sj]; omega) (by simp only [instructionCycles]; rw [Nat.add_mul, one_mul, hc_sj]; omega),
      hpcf, fun r hr h1 => (hregf r hr h1).trans (hcs_c4 r hr h1), hmem_step.trans hmemf, hfin⟩

-- =====================================================================
-- 5. Parameterized en_dj_block (1323..1346 and 1597..1620):
--    sets T_DM := (j == 0 ? 1 : M[j-1][j-1]) = bD G j
-- =====================================================================
theorem en_dj_block {regions : MemoryRegions} {mBase k L sb tb j lp offCp0 offCp1 : Nat}
    {G : Matrix (Fin k) (Fin k) Int}
    (hm : BufOk regions mBase (k * (k + 1) / 2 * L) false)
    (h_tone : BufOk regions (tb + 30 * (8 * L)) L false)
    (h_tdm : BufOk regions (tb + 31 * (8 * L)) L true)
    (hhdr : HdrOk regions sb)
    (hL24 : L = 24) (hj : j < k) (hj16 : j < 16) (hk28 : k ≤ 28)
    (hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 48 * (8 * L) ≤ mBase)
    (hlp : lp + 26 < 2 ^ 40)
    (hcp0 : 1048576 ≤ offCp0 ∧ offCp0 < 2097152 ∧
      4096 + 4 * lbl_bi_copy + (2097152 - offCp0) = 4096 + 4 * (lp + 9))
    (hcp1 : 1048576 ≤ offCp1 ∧ offCp1 < 2097152 ∧
      4096 + 4 * lbl_bi_copy + (2097152 - offCp1) = 4096 + 4 * (lp + 23))
    (hd0 : (image.code[lp]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (112 : BitVec 12))))
    (hd1 : (image.code[lp + 1]?).bind decodeInstruction = some (.base (.BNE .x5 .x0 (40 : BitVec 13))))
    (hd2 : (image.code[lp + 2]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (31 : BitVec 12))))
    (hd3 : (image.code[lp + 3]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)))
    (hd4 : (image.code[lp + 4]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)))
    (hd5 : (image.code[lp + 5]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (30 : BitVec 12))))
    (hd6 : (image.code[lp + 6]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)))
    (hd7 : (image.code[lp + 7]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)))
    (hd8 : (image.code[lp + 8]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))))
    (hd9 : (image.code[lp + 9]?).bind decodeInstruction = some (.base (.JAL .x1 (BitVec.ofNat 21 offCp0))))
    (hd10 : (image.code[lp + 10]?).bind decodeInstruction = some (.base (.JAL .x0 (56 : BitVec 21))))
    (hd11 : (image.code[lp + 11]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (112 : BitVec 12))))
    (hd12 : (image.code[lp + 12]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))))
    (hd13 : (image.code[lp + 13]?).bind decodeInstruction = some (.base (.ADDI .x28 .x5 (1 : BitVec 12))))
    (hd14 : (image.code[lp + 14]?).bind decodeInstruction = some (.base (.MUL .x28 .x5 .x28)))
    (hd15 : (image.code[lp + 15]?).bind decodeInstruction = some (.base (.SRLI .x28 .x28 (1 : BitVec 6))))
    (hd16 : (image.code[lp + 16]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x5)))
    (hd17 : (image.code[lp + 17]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x18)))
    (hd18 : (image.code[lp + 18]?).bind decodeInstruction = some (.base (.ADD .x11 .x24 .x28)))
    (hd19 : (image.code[lp + 19]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (31 : BitVec 12))))
    (hd20 : (image.code[lp + 20]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)))
    (hd21 : (image.code[lp + 21]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)))
    (hd22 : (image.code[lp + 22]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))))
    (hd23 : (image.code[lp + 23]?).bind decodeInstruction = some (.base (.JAL .x1 (BitVec.ofNat 21 offCp1))))
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lp))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 mBase)
    (h112 : rdW s (sb + 112) = BitVec.ofNat 64 j)
    (htone : getS s (tb + 30 * (8 * L)) L = 1)
    (hM : ∀ r, r < k → getS s (triAddr mBase L r r) L = minorB G r r r) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (24 + 8 * L) (24 + 8 * L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * (lp + 24)) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemOnlyIn s sf (tb + 31 * (8 * L)) (tb + 32 * (8 * L)) ∧
      getS sf (tb + 31 * (8 * L)) L = bD G j := by
  have hh_lt := hhdr.lt_pow64; have h112r := hhdr.toRead.word (show 14 < 32 by decide)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := lp) (addr := sb + 112) (by omega) hpc hd0 (by rw [hx21, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
  by_cases hj0 : j = 0
  · subst j
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := lp + 1) (target := lp + 2) (by omega) hpc1 hd1 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h112, getReg_x0]; simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, bne_self_eq_false, Bool.false_eq_true, ite_false, hpc1]; exact congrArg s1.setPC (pc_add4 (lp + 1)))
    have hcs2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s2.getReg r = s.getReg r := fun r hr h1 =>
      (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))
    obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ := step_alu_ex (regions := regions) (s := s2) (idx := lp + 2) (rd := .x10) (val := 31#64) (by omega) hpc2 hd2 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨a2, ra2, hpca2, hma2, hx10_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := lp + 3) (rd := .x10) (val := BitVec.ofNat 64 (31 * (8 * L))) (by omega) hpca1 hd3 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a1, (hra1 .x18 (by decide)).trans ((hcs2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (31#64 : BitVec 64) = BitVec.ofNat 64 31 from rfl, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨a3, ra3, hpca3, hma3, hx10_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := lp + 4) (rd := .x10) (val := BitVec.ofNat 64 (tb + 31 * (8 * L))) (by omega) hpca2 hd4 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans ((hcs2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_a2, bv64_add]) (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx11_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := lp + 5) (rd := .x11) (val := 30#64) (by omega) hpca3 hd5 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨a5, ra5, hpca5, hma5, hx11_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := lp + 6) (rd := .x11) (val := BitVec.ofNat 64 (30 * (8 * L))) (by omega) hpca4 hd6 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_a4, (hra4 .x18 (by decide)).trans ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans ((hcs2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)))), show (30#64 : BitVec 64) = BitVec.ofNat 64 30 from rfl, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨a6, ra6, hpca6, hma6, hx11_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := lp + 7) (rd := .x11) (val := BitVec.ofNat 64 (tb + 30 * (8 * L))) (by omega) hpca5 hd7 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra5 .x22 (by decide)).trans ((hra4 .x22 (by decide)).trans ((hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans ((hcs2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))))), hx11_a5, bv64_add]) (by decide)
    obtain ⟨a7, ra7, hpca7, hma7, hx12_a7, hra7⟩ := step_alu_ex (regions := regions) (s := a6) (idx := lp + 8) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpca6 hd8 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra6 .x9 (by decide)).trans ((hra5 .x9 (by decide)).trans ((hra4 .x9 (by decide)).trans ((hra3 .x9 (by decide)).trans ((hra2 .x9 (by decide)).trans ((hra1 .x9 (by decide)).trans ((hcs2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨a8, ra8, hpca8, hma8, hx1_a8, hra8⟩ := step_jal_ex (regions := regions) (s := a7) (idx := lp + 9) (target := lbl_bi_copy) (by omega) hpca7 hd9 (pc_jal_bwd hcp0.1 hcp0.2.1 (by omega) hcp0.2.2) (by decide)
    have hma8_s : a8.mem = s.mem := hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans (hm2.trans hm1))))))))
    obtain ⟨cp, rcp, hpc_cp, hreg_cp, hmem_cp, _, hS_cp⟩ :=
      run_bi_copy h_tdm h_tone (Or.inr (Or.inr (by omega))) (by omega) (by omega) hpca8 hx1_a8
        ((hra8 .x10 (by decide)).trans ((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans hx10_a3)))))
        ((hra8 .x11 (by decide)).trans ((hra7 .x11 (by decide)).trans hx11_a6))
        ((hra8 .x12 (by decide)).trans hx12_a7)
    obtain ⟨ej, rej, hpcej, hmej, hrej⟩ := step_j_ex (regions := regions) (s := cp) (idx := lp + 10) (target := lp + 24) (by omega) hpc_cp hd10 (pc_jal_fwd (off := 56) (by decide) (by omega))
    refine ⟨ej, ((GuardedRunsLe.of_exact (((((((((r1.thenDo r2).thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8)).thenDo (rcp.thenDo (GuardedRunsLe.of_exact rej))).mono (by omega) (by simp only [instructionCycles]; omega),
      hpcej, fun r hr h1 => by
        have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
        exact (hrej r).trans ((hreg_cp r hn.1).trans ((hra8 r h1).trans ((hra7 r hn.2.2.2).trans ((hra6 r hn.2.2.1).trans ((hra5 r hn.2.2.1).trans ((hra4 r hn.2.2.1).trans ((hra3 r hn.2.1).trans ((hra2 r hn.2.1).trans ((hra1 r hn.2.1).trans (hcs2 r hr h1)))))))))),
      (MemOnlyIn.of_mem_eq hma8_s _ _).trans ((hmem_cp.mono le_rfl (by omega)).trans (MemOnlyIn.of_mem_eq hmej _ _)),
      by rw [show getS ej (tb + 31 * (8 * L)) L = getS cp (tb + 31 * (8 * L)) L from
               getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmej], hS_cp,
             show getS a8 (tb + 30 * (8 * L)) L = getS s (tb + 30 * (8 * L)) L from
               getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma8_s], htone, bD_zero]⟩
  · have hj1 : 1 ≤ j := by omega
    have hne0 : BitVec.ofNat 64 j ≠ 0#64 := fun h => hj0 (by have := congrArg BitVec.toNat h; rw [bv64_toNat_eq (by omega)] at this; simpa using this)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := lp + 1) (target := lp + 11) (by omega) hpc1 hd1 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h112, getReg_x0]; simp only [bne_iff_ne, ne_eq, hne0, not_false_eq_true, ite_true, hpc1]
          rw [show (40 : BitVec 13) = BitVec.ofNat 13 40 from rfl]
          exact congrArg s1.setPC (pc_branch_fwd (idx := lp + 1) (target := lp + 11) (off := 40) (by decide) (by omega)))
    have hcs2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s2.getReg r = s.getReg r := fun r hr h1 =>
      (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))
    obtain ⟨a1, ra1, hpca1, hma1, hx5_a1, hra1⟩ := step_ld_ex (regions := regions) (s := s2) (idx := lp + 11) (addr := sb + 112) (by omega) hpc2 hd11 (by rw [(hcs2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (off := 112) (by decide)]) h112r.1 h112r.2.1 h112r.2.2 (by decide)
    obtain ⟨a2, ra2, hpca2, hma2, hx5_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := lp + 12) (rd := .x5) (val := BitVec.ofNat 64 (j - 1)) (by omega) hpca1 hd12 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_a1, show rdW s2 (sb + 112) = rdW s (sb + 112) by simp [rdW, MachineState.getMem, hm2, hm1], h112, bv64_add_4095_en hj1 (by omega)]) (by decide)
    obtain ⟨a3, ra3, hpca3, hma3, hx28_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := lp + 13) (rd := .x28) (val := BitVec.ofNat 64 (j - 1) + 1#64) (by omega) hpca2 hd13 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_a2, sext12_one]) (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx28_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := lp + 14) (rd := .x28) (val := BitVec.ofNat 64 (j - 1) * (BitVec.ofNat 64 (j - 1) + 1#64)) (by omega) hpca3 hd14 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra3 .x5 (by decide)).trans hx5_a2, hx28_a3]) (by decide)
    obtain ⟨a5, ra5, hpca5, hma5, hx28_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := lp + 15) (rd := .x28) (val := (BitVec.ofNat 64 (j - 1) * (BitVec.ofNat 64 (j - 1) + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpca4 hd15 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a4]) (by decide)
    obtain ⟨a6, ra6, hpca6, hma6, hx28_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := lp + 16) (rd := .x28) (val := (BitVec.ofNat 64 (j - 1) * (BitVec.ofNat 64 (j - 1) + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 (j - 1)) (by omega) hpca5 hd16 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a5, (hra5 .x5 (by decide)).trans ((hra4 .x5 (by decide)).trans ((hra3 .x5 (by decide)).trans hx5_a2))]) (by decide)
    obtain ⟨a7, ra7, hpca7, hma7, hx28_a7, hra7⟩ := step_alu_ex (regions := regions) (s := a6) (idx := lp + 17) (rd := .x28) (val := BitVec.ofNat 64 (triIdx (j - 1) (j - 1) * (8 * L))) (by omega) hpca6 hd17 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a6, (hra6 .x18 (by decide)).trans ((hra5 .x18 (by decide)).trans ((hra4 .x18 (by decide)).trans ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans ((hcs2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)))))), bv64_triIdx_mul8L (by omega) le_rfl (by omega)]) (by decide)
    obtain ⟨a8, ra8, hpca8, hma8, hx11_a8, hra8⟩ := step_alu_ex (regions := regions) (s := a7) (idx := lp + 18) (rd := .x11) (val := BitVec.ofNat 64 (triAddr mBase L (j - 1) (j - 1))) (by omega) hpca7 hd18 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra7 .x24 (by decide)).trans ((hra6 .x24 (by decide)).trans ((hra5 .x24 (by decide)).trans ((hra4 .x24 (by decide)).trans ((hra3 .x24 (by decide)).trans ((hra2 .x24 (by decide)).trans ((hra1 .x24 (by decide)).trans ((hcs2 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24))))))), hx28_a7, bv64_add]; rfl) (by decide)
    have hcs_a8 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a8.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x5 ∧ r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hra8 r hn.2.1).trans ((hra7 r hn.2.2).trans ((hra6 r hn.2.2).trans ((hra5 r hn.2.2).trans ((hra4 r hn.2.2).trans ((hra3 r hn.2.2).trans ((hra2 r hn.1).trans ((hra1 r hn.1).trans (hcs2 r hr h1))))))))
    obtain ⟨a9, ra9, hpca9, hma9, hx10_a9, hra9⟩ := step_alu_ex (regions := regions) (s := a8) (idx := lp + 19) (rd := .x10) (val := 31#64) (by omega) hpca8 hd19 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨a10, ra10, hpca10, hma10, hx10_a10, hra10⟩ := step_alu_ex (regions := regions) (s := a9) (idx := lp + 20) (rd := .x10) (val := BitVec.ofNat 64 (31 * (8 * L))) (by omega) hpca9 hd20 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a9, (hra9 .x18 (by decide)).trans ((hcs_a8 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (31#64 : BitVec 64) = BitVec.ofNat 64 31 from rfl, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨a11, ra11, hpca11, hma11, hx10_a11, hra11⟩ := step_alu_ex (regions := regions) (s := a10) (idx := lp + 21) (rd := .x10) (val := BitVec.ofNat 64 (tb + 31 * (8 * L))) (by omega) hpca10 hd21 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra10 .x22 (by decide)).trans ((hra9 .x22 (by decide)).trans ((hcs_a8 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_a10, bv64_add]) (by decide)
    obtain ⟨a12, ra12, hpca12, hma12, hx12_a12, hra12⟩ := step_alu_ex (regions := regions) (s := a11) (idx := lp + 22) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpca11 hd22 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra11 .x9 (by decide)).trans ((hra10 .x9 (by decide)).trans ((hra9 .x9 (by decide)).trans ((hcs_a8 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨a13, ra13, hpca13, hma13, hx1_a13, hra13⟩ := step_jal_ex (regions := regions) (s := a12) (idx := lp + 23) (target := lbl_bi_copy) (by omega) hpca12 hd23 (pc_jal_bwd hcp1.1 hcp1.2.1 (by omega) hcp1.2.2) (by decide)
    have hma13_s : a13.mem = s.mem := hma13.trans (hma12.trans (hma11.trans (hma10.trans (hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans (hm2.trans hm1)))))))))))))
    have hdisj : tb + 31 * (8 * L) + 8 * L ≤ triAddr mBase L (j - 1) (j - 1) ∨
        triAddr mBase L (j - 1) (j - 1) + 8 * L ≤ tb + 31 * (8 * L) := by
      have hle := triAddr_le_end (mBase := mBase) (L := L) (show j - 1 < k by omega) le_rfl
      have hge := triAddr_ge mBase L (j - 1) (j - 1)
      rcases hm_tb with h | h <;> simp only [hL24] at h hle hge ⊢ <;> [right; left] <;> omega
    obtain ⟨cp, rcp, hpc_cp, hreg_cp, hmem_cp, _, hS_cp⟩ :=
      run_bi_copy h_tdm (triAddr_buf hm (show j - 1 < k by omega) le_rfl) (Or.inr hdisj) (by omega) (by omega) hpca13 hx1_a13
        ((hra13 .x10 (by decide)).trans ((hra12 .x10 (by decide)).trans hx10_a11))
        ((hra13 .x11 (by decide)).trans ((hra12 .x11 (by decide)).trans ((hra11 .x11 (by decide)).trans ((hra10 .x11 (by decide)).trans ((hra9 .x11 (by decide)).trans hx11_a8)))))
        ((hra13 .x12 (by decide)).trans hx12_a12)
    refine ⟨cp, ((GuardedRunsLe.of_exact ((((((((((((((r1.thenDo r2).thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11).thenDo ra12).thenDo ra13)).thenDo rcp).mono (by omega) (by simp only [instructionCycles]; omega),
      hpc_cp, fun r hr h1 => by
        have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
        exact (hreg_cp r hn.1).trans ((hra13 r h1).trans ((hra12 r hn.2.2).trans ((hra11 r hn.2.1).trans ((hra10 r hn.2.1).trans ((hra9 r hn.2.1).trans (hcs_a8 r hr h1)))))),
      (MemOnlyIn.of_mem_eq hma13_s _ _).trans (hmem_cp.mono le_rfl (by omega)),
      by rw [hS_cp,
             show getS a13 (triAddr mBase L (j - 1) (j - 1)) L = getS s (triAddr mBase L (j - 1) (j - 1)) L from
               getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma13_s],
             hM (j - 1) (by omega), minorB_diag G (by omega : j - 1 < k), show j - 1 + 1 = j by omega]⟩

-- =====================================================================
-- 6. Leaf sub-loops: en_nz_loop (1739..1752), en_qft_loop (1769..1810),
--    en_qfr_loop (1760..1828), en_cpb_loop (1862..1879), en_leaf_block (1737..1879)
-- =====================================================================
theorem en_nz_loop {regions : MemoryRegions} {eBase k L sb : Nat}
    (he : BufOk regions eBase ((5 * k + 1) * L) false)
    (hhdr : HdrOk regions sb) (hLpos : 0 < L) (hL : L < 2 ^ 50) (hk : k ≤ 28)
    (he_hdr : eBase + (5 * k + 1) * (8 * L) ≤ sb ∨ sb + 256 ≤ eBase) :
    ∀ (rem t : Nat) (s : State),
      t + rem = k →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 1739) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x9 = BitVec.ofNat 64 L →
      s.getReg .x18 = BitVec.ofNat 64 (8 * L) →
      s.getReg .x21 = BitVec.ofNat 64 sb →
      s.getReg .x23 = BitVec.ofNat 64 eBase →
      rdW s (sb + 120) = BitVec.ofNat 64 t →
      (∀ u, u < t → readE s eBase k L 0 u = 0) →
      ∃ (sf : State) (isZero : Bool),
        GuardedRunsLe regions s sf (2 + rem * (22 + 8 * L)) (2 + rem * (22 + 8 * L)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * (if isZero then 1534 else 1753)) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (fun a => a = sb + 120) ∧
        (isZero = true ↔ readXVec s eBase k L = 0) := by
  have hh_lt := hhdr.lt_pow64; have h120r := hhdr.toRead.word (show 15 < 32 by decide); have h120w := hhdr.word (show 15 < 32 by decide)
  have hhe : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by
    have h := he.lt_pow64; rwa [show 8 * ((5 * k + 1) * L) = (5 * k + 1) * (8 * L) by ring] at h
  intro rem
  induction rem with
  | zero =>
    intro t s hsum hpc hx8 _ _ hx21 _ h120 hinv
    have ht : t = k := by omega
    subst t
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1739) (addr := sb + 120) (by omega) hpc dec_1739 (by rw [hx21, show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (off := 120) (by decide)]) h120r.1 h120r.2.1 h120r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 1740) (target := 1534) (by omega) hpc1 dec_1740 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h120, (hr1 .x8 (by decide)).trans hx8, bv64_bge_true_of_ge le_rfl (by omega)]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc1]
          rw [show (7368 : BitVec 13) = BitVec.ofNat 13 7368 from rfl]
          exact congrArg s1.setPC (pc_branch_bwd (idx := 1740) (target := 1534) (off := 7368) (by decide) (by decide) (by omega) (by decide)))
    refine ⟨s2, true, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by omega) (by omega), hpc2,
      fun r hr h1 => (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)),
      MemExcept.of_mem_eq (hm2.trans hm1) _, by simp; funext u; exact hinv u.val u.isLt⟩
  | succ rem ih =>
    intro t s hsum hpc hx8 hx9 hx18 hx21 hx23 h120 hinv
    have ht_lt : t < k := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1739) (addr := sb + 120) (by omega) hpc dec_1739 (by rw [hx21, show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (off := 120) (by decide)]) h120r.1 h120r.2.1 h120r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 1740) (target := 1741) (by omega) hpc1 dec_1740 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h120, (hr1 .x8 (by decide)).trans hx8, bv64_bge_false_of_lt ht_lt (by omega)]
          simp only [not_true_eq_false, ite_false, hpc1]; exact congrArg s1.setPC (pc_add4 1740))
    have hcs2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s2.getReg r = s.getReg r := fun r hr h1 =>
      (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))
    obtain ⟨a1, ra1, hpca1, hma1, hx28_a1, hra1⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 1741) (rd := .x28) (val := 0#64) (by omega) hpc2 dec_1741 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨a2, ra2, hpca2, hma2, hx28_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 1742) (rd := .x28) (val := BitVec.ofNat 64 0 * BitVec.ofNat 64 k) (by omega) hpca1 dec_1742 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a1, (hra1 .x8 (by decide)).trans ((hcs2 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)]) (by decide)
    obtain ⟨a3, ra3, hpca3, hma3, hx28_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 1743) (rd := .x28) (val := BitVec.ofNat 64 0 * BitVec.ofNat 64 k + BitVec.ofNat 64 t) (by omega) hpca2 dec_1743 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a2, (hra2 .x5 (by decide)).trans ((hra1 .x5 (by decide)).trans ((hr2 .x5).trans (hx5_1.trans h120)))]) (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx28_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 1744) (rd := .x28) (val := (BitVec.ofNat 64 0 * BitVec.ofNat 64 k + BitVec.ofNat 64 t) * BitVec.ofNat 64 (8 * L)) (by omega) hpca3 dec_1744 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a3, (hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans ((hcs2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)))]) (by decide)
    obtain ⟨a5, ra5, hpca5, hma5, hx10_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 1745) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 0 t)) (by omega) hpca4 dec_1745 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra4 .x23 (by decide)).trans ((hra3 .x23 (by decide)).trans ((hra2 .x23 (by decide)).trans ((hra1 .x23 (by decide)).trans ((hcs2 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hx23)))), hx28_a4, bv64_eAddr_eq]) (by decide)
    obtain ⟨a6, ra6, hpca6, hma6, hx11_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 1746) (rd := .x11) (val := BitVec.ofNat 64 L) (by omega) hpca5 dec_1746 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra5 .x9 (by decide)).trans ((hra4 .x9 (by decide)).trans ((hra3 .x9 (by decide)).trans ((hra2 .x9 (by decide)).trans ((hra1 .x9 (by decide)).trans ((hcs2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨a7, ra7, hpca7, hma7, hx1_a7, hra7⟩ := step_jal_ex (regions := regions) (s := a6) (idx := 1747) (target := lbl_bi_is_zero) (by omega) hpca6 dec_1747 (pc_jal_bwd (off := 2090840) (by decide) (by decide) (by omega) (by simp [lbl_bi_is_zero])) (by decide)
    have hma7_s : a7.mem = s.mem := hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans (hm2.trans hm1)))))))
    obtain ⟨iz, riz, hpciz, hmiz, hregiz, hx10_iz⟩ :=
      run_bi_is_zero (eAddr_buf he (show 0 * k + t < 5 * k + 1 by omega)) (by omega) (by omega) hpca7 hx1_a7
        ((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans hx10_a5))
        ((hra7 .x11 (by decide)).trans hx11_a6)
    have hcs_iz : ∀ r, IsCalleeSaved r → r ≠ .x1 → iz.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregiz r hn.1 hn.2.1).trans ((hra7 r h1).trans ((hra6 r hn.2.2.1).trans ((hra5 r hn.2.1).trans ((hra4 r hn.2.2.2).trans ((hra3 r hn.2.2.2).trans ((hra2 r hn.2.2.2).trans ((hra1 r hn.2.2.2).trans (hcs2 r hr h1))))))))
    have hiz_s : iz.mem = s.mem := hmiz.trans hma7_s
    have hzero_iff : getU a7 (eAddr eBase k L 0 t) L = 0 ↔ readE s eBase k L 0 t = 0 := by
      have hu_eq : getU a7 (eAddr eBase k L 0 t) L = getU s (eAddr eBase k L 0 t) L := getU_congr fun _ _ => by simp [rdW, MachineState.getMem, hma7_s]
      rw [hu_eq]; unfold readE getS; dsimp only
      have hlt := getU_lt s (eAddr eBase k L 0 t) L
      have hpos : 0 < 2 ^ (64 * L - 1) := Nat.pow_pos (by decide)
      split_ifs <;> omega
    have r_pre := (GuardedRunsLe.of_exact ((((((((r1.thenDo r2).thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7)).thenDo riz
    by_cases hzt : readE s eBase k L 0 t = 0
    · obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ := step_br_ex (regions := regions) (s := iz) (idx := 1748) (target := 1749) (by omega) hpciz dec_1748 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx10_iz, ite_eq_left (hzero_iff.mpr hzt), getReg_x0]; simp only [show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ite_false, hpciz]; exact congrArg iz.setPC (pc_add4 1748))
      obtain ⟨c1, rc1, hpcc1, hmc1, hx5_c1, hrc1⟩ := step_ld_ex (regions := regions) (s := b1) (idx := 1749) (addr := sb + 120) (by omega) hpcb1 dec_1749 (by rw [(hrb1 .x21).trans ((hcs_iz .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21), show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (off := 120) (by decide)]) h120r.1 h120r.2.1 h120r.2.2 (by decide)
      obtain ⟨c2, rc2, hpcc2, hmc2, hx5_c2, hrc2⟩ := step_alu_ex (regions := regions) (s := c1) (idx := 1750) (rd := .x5) (val := BitVec.ofNat 64 (t + 1)) (by omega) hpcc1 dec_1750 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_c1, show rdW b1 (sb + 120) = rdW s (sb + 120) by simp [rdW, MachineState.getMem, hmb1, hiz_s], h120, bv64_add_one (by omega)]) (by decide)
      obtain ⟨c3, rc3, hpcc3, hwrc3, hfrc3, hrc3⟩ := step_sd_ex (regions := regions) (s := c2) (idx := 1751) (addr := sb + 120) (by omega) hpcc2 dec_1751 (by rw [(hrc2 .x21 (by decide)).trans ((hrc1 .x21 (by decide)).trans ((hrb1 .x21).trans ((hcs_iz .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21))), show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (off := 120) (by decide)]) h120w.1 h120w.2.1 h120w.2.2
      obtain ⟨c4, rc4, hpcc4, hmc4, hrc4⟩ := step_j_ex (regions := regions) (s := c3) (idx := 1752) (target := 1739) (by omega) hpcc3 dec_1752 (pc_jal_bwd (off := 2097100) (by decide) (by decide) (by omega) (by decide))
      have hcs_c4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → c4.getReg r = s.getReg r := fun r hr h1 => by
        have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
        exact (hrc4 r).trans ((hrc3 r).trans ((hrc2 r h5).trans ((hrc1 r h5).trans ((hrb1 r).trans (hcs_iz r hr h1)))))
      have hmem_step : MemExcept s c4 (fun a => a = sb + 120) := fun a ha hn => by
        rw [show rdW c4 a = rdW c3 a by simp [rdW, MachineState.getMem, hmc4], hfrc3 a ha hn]
        simp [rdW, MachineState.getMem, hmc2, hmc1, hmb1, hiz_s]
      have hread_c4 : ∀ u, u < k → readE c4 eBase k L 0 u = readE s eBase k L 0 u := fun u hu => by
        have hle := eAddr_le_end (eBase := eBase) (L := L) (show 0 * k + u < 5 * k + 1 by omega)
        have hdisj := eAddr_disj_hdr he_hdr (show 0 * k + u < 5 * k + 1 by omega)
        exact getS_congr fun l hl => hmem_step _ (by omega) (by omega)
      have hxvec_eq : readXVec c4 eBase k L = readXVec s eBase k L := by
        funext u; exact hread_c4 u.val u.isLt
      obtain ⟨sf, isZero, rf, hpcf, hregf, hmemf, hiff⟩ :=
        ih (t + 1) c4 (by omega) hpcc4
          ((hcs_c4 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
          ((hcs_c4 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
          ((hcs_c4 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
          ((hcs_c4 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
          ((hcs_c4 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hx23)
          (by rw [show rdW c4 (sb + 120) = rdW c3 (sb + 120) by simp [rdW, MachineState.getMem, hmc4], hwrc3, hx5_c2])
          (fun u hu => by
            rw [hread_c4 u (by omega)]
            by_cases hut : u = t
            · subst u; exact hzt
            · exact hinv u (by omega))
      have r_step := r_pre.thenDo (GuardedRunsLe.of_exact ((((rb1.thenDo rc1).thenDo rc2).thenDo rc3).thenDo rc4))
      refine ⟨sf, isZero, (r_step.thenDo rf).mono (by rw [Nat.add_mul, one_mul]; omega) (by simp only [instructionCycles]; rw [Nat.add_mul, one_mul]; omega),
        hpcf, fun r hr h1 => (hregf r hr h1).trans (hcs_c4 r hr h1), hmem_step.trans hmemf, by rwa [hxvec_eq] at hiff⟩
    · obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ := step_br_ex (regions := regions) (s := iz) (idx := 1748) (target := 1753) (by omega) hpciz dec_1748 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx10_iz, ite_eq_right (fun h => hzt (hzero_iff.mp h)), getReg_x0]; simp only [beq_self_eq_true, ite_true, hpciz]
            rw [show (20 : BitVec 13) = BitVec.ofNat 13 20 from rfl]
            exact congrArg iz.setPC (pc_branch_fwd (idx := 1748) (target := 1753) (off := 20) (by decide) (by decide)))
      refine ⟨b1, false, (r_pre.thenDo (GuardedRunsLe.of_exact rb1)).mono (by rw [Nat.add_mul, one_mul]; omega) (by simp only [instructionCycles]; rw [Nat.add_mul, one_mul]; omega), hpcb1,
        fun r hr h1 => (hrb1 r).trans (hcs_iz r hr h1), MemExcept.of_mem_eq (hmb1.trans hiz_s) _, by
          simp; intro h0; exact hzt (congrFun h0 ⟨t, ht_lt⟩)⟩

theorem bv64_slli3 {n : Nat} (hn : n < 2 ^ 60) :
    (BitVec.ofNat 64 n) <<< (3 : BitVec 6).toNat = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  simp [Nat.shiftLeft_eq]; omega

theorem bAddr_le_end_en {bBase k r c : Nat} (hr : r < k) (hc : c < k) :
    bAddr bBase k r c + 8 ≤ bBase + 8 * (k * k) := by
  have h1 : r * k + c + 1 ≤ k * k := by
    have : r * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
    omega
  have h2 := Nat.mul_le_mul_left 8 h1
  have h3 : bAddr bBase k r c = bBase + 8 * (r * k + c) := by unfold bAddr; ring
  omega

theorem bAddr_word_en {regions : MemoryRegions} {bBase k r c : Nat} {w : Bool}
    (hb : BufOk regions bBase (k * k) w) (hr : r < k) (hc : c < k) :
    bAddr bBase k r c + 8 ≤ MEMORY_BYTES ∧ bAddr bBase k r c % 8 = 0 ∧
    regions.permits image (bAddr bBase k r c) 8 w = true := by
  have h1 : r * k + c < k * k := by
    have : r * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
    omega
  have hw := hb.word h1
  have heq : bBase + 8 * (r * k + c) = bAddr bBase k r c := by unfold bAddr; ring
  rwa [heq] at hw

theorem getS_zext_2L {s s' : State} {dst src L : Nat} (hLpos : 0 < L)
    (hlo : getU s' dst L = getU s src L)
    (hhi : getU s' (dst + 8 * L) L = 0)
    (hnn : 0 ≤ getS s src L) :
    getS s' dst (2 * L) = getS s src L := by
  have hu_split : ∀ m, getU s' dst (L + m) = getU s' dst L + 2 ^ (64 * L) * getU s' (dst + 8 * L) m := by
    intro m; induction m with
    | zero => simp [getU]
    | succ m ih =>
      rw [show L + (m + 1) = (L + m) + 1 by omega, getU_succ, getU_succ, ih,
          show dst + 8 * (L + m) = dst + 8 * L + 8 * m by ring,
          show 64 * (L + m) = 64 * L + 64 * m by ring, Nat.pow_add]; ring
  have hu_eq : getU s' dst (2 * L) = getU s src L := by
    have h1 := hu_split L
    rw [show L + L = 2 * L by omega, hhi, mul_zero, add_zero, hlo] at h1
    exact h1
  have hlt_src : getU s src L < 2 ^ (64 * L - 1) := by
    unfold getS at hnn; dsimp only at hnn; split_ifs at hnn with h
    · exact h
    · have := getU_lt s src L; omega
  have hlt_2L : getU s' dst (2 * L) < 2 ^ (64 * (2 * L) - 1) := by
    rw [hu_eq]
    exact hlt_src.trans (Nat.pow_lt_pow_right (by omega) (by omega))
  unfold getS; dsimp only; rw [ite_eq_left hlt_2L, ite_eq_left hlt_src, hu_eq]

def cEnQftStep (L : Nat) : Nat :=
  50 + (5 + 6 * L) + (120 + 64 * L + L * (13 + 21 * L)) + (4 + 15 * L)

/-- Inner leaf coordinate loop `en_qft` (1769..1810): computes `T_BARS += ∑_{t=cur}^{k-1} x[t] * B[t][r]`. -/
theorem en_qft_loop {regions : MemoryRegions} {bBase eBase k L sb tb r : Nat}
    {B : Fin k → Fin k → Int}
    (hb : BufOk regions bBase (k * k) false)
    (he : BufOk regions eBase ((5 * k + 1) * L) false)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_sa : BufOk regions (tb + 9 * (8 * L)) L true)
    (h_sb : BufOk regions (tb + 10 * (8 * L)) L true)
    (h_sd : BufOk regions (tb + 13 * (8 * L)) L true)
    (h_bars : BufOk regions (tb + 40 * (8 * L)) L true)
    (hhdr : HdrOk regions sb)
    (hL24 : L = 24) (hr : r < k) (hk28 : k ≤ 28)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 48 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 256 ≤ bBase)
    (he_tb : eBase + (5 * k + 1) * (8 * L) ≤ tb ∨ tb + 48 * (8 * L) ≤ eBase)
    (he_hdr : eBase + (5 * k + 1) * (8 * L) ≤ sb ∨ sb + 256 ≤ eBase)
    (htb_hdr : tb + 48 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    (hB_bnd : ∀ t (ht : t < k), |B ⟨t, ht⟩ ⟨r, hr⟩| < 2 ^ 28) :
    ∀ (rem t : Nat) (s0 s : State),
      t + rem = k →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 1769) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x9 = BitVec.ofNat 64 L →
      s.getReg .x18 = BitVec.ofNat 64 (8 * L) →
      s.getReg .x19 = BitVec.ofNat 64 bBase →
      s.getReg .x21 = BitVec.ofNat 64 sb →
      s.getReg .x22 = BitVec.ofNat 64 tb →
      s.getReg .x23 = BitVec.ofNat 64 eBase →
      s.getReg .x27 = BitVec.ofNat 64 (8 * k) →
      rdW s (sb + 120) = BitVec.ofNat 64 r →
      rdW s (sb + 80) = BitVec.ofNat 64 t →
      readB s bBase k = B →
      readXVec s eBase k L = readXVec s0 eBase k L →
      (∀ u : Fin k, |readXVec s0 eBase k L u| ≤ 2 ^ 57) →
      (getS s (tb + 40 * (8 * L)) L =
        ∑ u : Fin k, if u.val < t then readXVec s0 eBase k L u * B u ⟨r, hr⟩ else 0) →
      |getS s (tb + 40 * (8 * L)) L| ≤ (t : Int) * 2 ^ 85 →
      ∃ sf : State,
        GuardedRunsLe regions s sf (2 + rem * cEnQftStep L) (2 + rem * cEnQftStep L) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1811) ∧
        (∀ reg, IsCalleeSaved reg → reg ≠ .x1 → sf.getReg reg = s.getReg reg) ∧
        MemExcept s sf (fun a =>
          InRange a tb (tb + 2 * (8 * L)) ∨
          InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L)) ∨
          InRange a (tb + 13 * (8 * L)) (tb + 14 * (8 * L)) ∨
          InRange a (tb + 40 * (8 * L)) (tb + 41 * (8 * L)) ∨
          MulsHdr sb a ∨ a = sb + 80) ∧
        getS sf (tb + 40 * (8 * L)) L = ∑ u : Fin k, readXVec s0 eBase k L u * B u ⟨r, hr⟩ ∧
        |getS sf (tb + 40 * (8 * L)) L| ≤ (k : Int) * 2 ^ 85 := by
  have hh_lt := hhdr.lt_pow64
  have h80r := hhdr.toRead.word (show 10 < 32 by decide)
  have h80w := hhdr.word (show 10 < 32 by decide)
  have h120r := hhdr.toRead.word (show 15 < 32 by decide)
  have hLpos : 0 < L := by omega
  have hhb : bBase + 8 * (k * k) ≤ 2 ^ 64 := hb.lt_pow64
  have hhe : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by
    have h := he.lt_pow64; rwa [show 8 * ((5 * k + 1) * L) = (5 * k + 1) * (8 * L) by ring] at h
  have hta_lt := h_ta.lt_pow64
  have hsd_lt := h_sd.lt_pow64
  have hbars_lt := h_bars.lt_pow64
  intro rem
  induction rem with
  | zero =>
    intro t s0 s hsum hpc hx8 _ _ _ hx21 _ _ _ _ h80 _ _ _ hacc hbnd
    have ht : t = k := by omega
    subst t
    obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1769) (addr := sb + 80) (by omega) hpc dec_1769 (by rw [hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (off := 80) (by decide)]) h80r.1 h80r.2.1 h80r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 1770) (target := 1811) (by omega) hpc1 dec_1770 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx6_1, h80, (hr1 .x8 (by decide)).trans hx8, bv64_bge_true_of_ge le_rfl (by omega)]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc1]
          rw [show (164 : BitVec 13) = BitVec.ofNat 13 164 from rfl]
          exact congrArg s1.setPC (pc_branch_fwd (idx := 1770) (target := 1811) (off := 164) (by decide) (by decide)))
    have hms : s2.mem = s.mem := hm2.trans hm1
    have hsum_eq : getS s2 (tb + 40 * (8 * L)) L = ∑ u : Fin k, readXVec s0 eBase k L u * B u ⟨r, hr⟩ := by
      rw [show getS s2 (tb + 40 * (8 * L)) L = getS s (tb + 40 * (8 * L)) L from
            getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hms], hacc]
      refine Finset.sum_congr rfl fun u _ => by simp [u.isLt]
    refine ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by omega) (by omega), hpc2,
      fun reg hreg h1 => (hr2 reg).trans (hr1 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)),
      MemExcept.of_mem_eq hms _, hsum_eq,
      by rw [show getS s2 (tb + 40 * (8 * L)) L = getS s (tb + 40 * (8 * L)) L from
               getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hms]]; exact hbnd⟩
  | succ rem ih =>
    intro t s0 s hsum hpc hx8 hx9 hx18 hx19 hx21 hx22 hx23 hx27 h120 h80 hB hxvec hxbnd hacc hbnd
    have ht_lt : t < k := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1769) (addr := sb + 80) (by omega) hpc dec_1769 (by rw [hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (off := 80) (by decide)]) h80r.1 h80r.2.1 h80r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 1770) (target := 1771) (by omega) hpc1 dec_1770 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx6_1, h80, (hr1 .x8 (by decide)).trans hx8, bv64_bge_false_of_lt ht_lt (by omega)]
          simp only [not_true_eq_false, ite_false, hpc1]; exact congrArg s1.setPC (pc_add4 1770))
    have hcs2 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → s2.getReg reg = s.getReg reg := fun reg hreg h1 =>
      (hr2 reg).trans (hr1 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))
    -- 1771..1775: dead x11 calc
    obtain ⟨d1, rd1, hpcd1, hmd1, _, hrd1⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 1771) (rd := .x28) (val := 0#64) (by omega) hpc2 dec_1771 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨d2, rd2, hpcd2, hmd2, _, hrd2⟩ := step_alu_ex (regions := regions) (s := d1) (idx := 1772) (rd := .x28) (val := d1.getReg .x28 * d1.getReg .x8) (by omega) hpcd1 dec_1772 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]) (by decide)
    obtain ⟨d3, rd3, hpcd3, hmd3, _, hrd3⟩ := step_alu_ex (regions := regions) (s := d2) (idx := 1773) (rd := .x28) (val := d2.getReg .x28 + d2.getReg .x6) (by omega) hpcd2 dec_1773 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]) (by decide)
    obtain ⟨d4, rd4, hpcd4, hmd4, _, hrd4⟩ := step_alu_ex (regions := regions) (s := d3) (idx := 1774) (rd := .x28) (val := d3.getReg .x28 * d3.getReg .x18) (by omega) hpcd3 dec_1774 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]) (by decide)
    obtain ⟨d5, rd5, hpcd5, hmd5, _, hrd5⟩ := step_alu_ex (regions := regions) (s := d4) (idx := 1775) (rd := .x11) (val := d4.getReg .x23 + d4.getReg .x28) (by omega) hpcd4 dec_1775 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]) (by decide)
    have hmd5_s : d5.mem = s.mem := hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans (hm2.trans hm1)))))
    have hcs_d5 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → d5.getReg reg = s.getReg reg := fun reg hreg h1 => by
      have hn : reg ≠ .x11 ∧ reg ≠ .x28 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrd5 reg hn.1).trans ((hrd4 reg hn.2).trans ((hrd3 reg hn.2).trans ((hrd2 reg hn.2).trans ((hrd1 reg hn.2).trans (hcs2 reg hreg h1)))))
    -- 1776..1787: load B[t][r] and bi_set_i64(T_SD, B[t][r], L)
    obtain ⟨e1, re1, hpce1, hme1, hx5_e1, hre1⟩ := step_ld_ex (regions := regions) (s := d5) (idx := 1776) (addr := sb + 120) (by omega) hpcd5 dec_1776 (by rw [(hcs_d5 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21, show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (off := 120) (by decide)]) h120r.1 h120r.2.1 h120r.2.2 (by decide)
    obtain ⟨e2, re2, hpce2, hme2, hx6_e2, hre2⟩ := step_ld_ex (regions := regions) (s := e1) (idx := 1777) (addr := sb + 80) (by omega) hpce1 dec_1777 (by rw [(hre1 .x21 (by decide)).trans ((hcs_d5 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21), show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (off := 80) (by decide)]) h80r.1 h80r.2.1 h80r.2.2 (by decide)
    have hx5_e2 : e2.getReg .x5 = BitVec.ofNat 64 r := (hre2 .x5 (by decide)).trans (hx5_e1.trans (by simp [rdW, MachineState.getMem, hmd5_s]; exact h120))
    have hx6_e2' : e2.getReg .x6 = BitVec.ofNat 64 t := hx6_e2.trans (by simp [rdW, MachineState.getMem, hme1, hmd5_s]; exact h80)
    obtain ⟨e3, re3, hpce3, hme3, hx7_e3, hre3⟩ := step_alu_ex (regions := regions) (s := e2) (idx := 1778) (rd := .x7) (val := BitVec.ofNat 64 (t * (8 * k))) (by omega) hpce2 dec_1778 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx6_e2', (hre2 .x27 (by decide)).trans ((hre1 .x27 (by decide)).trans ((hcs_d5 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)), ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨e4, re4, hpce4, hme4, hx28_e4, hre4⟩ := step_alu_ex (regions := regions) (s := e3) (idx := 1779) (rd := .x28) (val := BitVec.ofNat 64 (8 * r)) (by omega) hpce3 dec_1779 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre3 .x5 (by decide)).trans hx5_e2, bv64_slli3 (by omega)]) (by decide)
    obtain ⟨e5, re5, hpce5, hme5, hx7_e5, hre5⟩ := step_alu_ex (regions := regions) (s := e4) (idx := 1780) (rd := .x7) (val := BitVec.ofNat 64 (t * (8 * k) + 8 * r)) (by omega) hpce4 dec_1780 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre4 .x7 (by decide)).trans hx7_e3, hx28_e4, bv64_add]) (by decide)
    obtain ⟨e6, re6, hpce6, hme6, hx7_e6, hre6⟩ := step_alu_ex (regions := regions) (s := e5) (idx := 1781) (rd := .x7) (val := BitVec.ofNat 64 (bAddr bBase k t r)) (by omega) hpce5 dec_1781 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre5 .x19 (by decide)).trans ((hre4 .x19 (by decide)).trans ((hre3 .x19 (by decide)).trans ((hre2 .x19 (by decide)).trans ((hre1 .x19 (by decide)).trans ((hcs_d5 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19))))), hx7_e5, bv64_add]; rfl) (by decide)
    have hbw := bAddr_word_en hb ht_lt hr
    obtain ⟨e7, re7, hpce7, hme7, hx11_e7, hre7⟩ := step_ld_ex (regions := regions) (s := e6) (idx := 1782) (addr := bAddr bBase k t r) (by omega) hpce6 dec_1782 (by rw [hx7_e6, sext12_zero, BitVec.add_zero]) hbw.1 hbw.2.1 hbw.2.2 (by decide)
    have hcs_e7 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → e7.getReg reg = s.getReg reg := fun reg hreg h1 => by
      have hn : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x11 ∧ reg ≠ .x28 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hre7 reg hn.2.2.2.1).trans ((hre6 reg hn.2.2.1).trans ((hre5 reg hn.2.2.1).trans ((hre4 reg hn.2.2.2.2).trans ((hre3 reg hn.2.2.1).trans ((hre2 reg hn.2.1).trans ((hre1 reg hn.1).trans (hcs_d5 reg hreg h1)))))))
    obtain ⟨e8, re8, hpce8, hme8, hx10_e8, hre8⟩ := step_alu_ex (regions := regions) (s := e7) (idx := 1783) (rd := .x10) (val := 13#64) (by omega) hpce7 dec_1783 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨e9, re9, hpce9, hme9, hx10_e9, hre9⟩ := step_alu_ex (regions := regions) (s := e8) (idx := 1784) (rd := .x10) (val := BitVec.ofNat 64 (13 * (8 * L))) (by omega) hpce8 dec_1784 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_e8, (hre8 .x18 (by decide)).trans ((hcs_e7 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (13#64 : BitVec 64) = BitVec.ofNat 64 13 from rfl, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨e10, re10, hpce10, hme10, hx10_e10, hre10⟩ := step_alu_ex (regions := regions) (s := e9) (idx := 1785) (rd := .x10) (val := BitVec.ofNat 64 (tb + 13 * (8 * L))) (by omega) hpce9 dec_1785 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre9 .x22 (by decide)).trans ((hre8 .x22 (by decide)).trans ((hcs_e7 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_e9, bv64_add]) (by decide)
    obtain ⟨e11, re11, hpce11, hme11, hx12_e11, hre11⟩ := step_alu_ex (regions := regions) (s := e10) (idx := 1786) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpce10 dec_1786 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre10 .x9 (by decide)).trans ((hre9 .x9 (by decide)).trans ((hre8 .x9 (by decide)).trans ((hcs_e7 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨e12, re12, hpce12, hme12, hx1_e12, hre12⟩ := step_jal_ex (regions := regions) (s := e11) (idx := 1787) (target := lbl_bi_set_i64) (by omega) hpce11 dec_1787 (pc_jal_bwd (off := 2090440) (by decide) (by decide) (by omega) (by simp [lbl_bi_set_i64])) (by decide)
    have hme12_s : e12.mem = s.mem := hme12.trans (hme11.trans (hme10.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans (hme1.trans hmd5_s)))))))))))
    have hx11_val : e12.getReg .x11 = rdW s (bAddr bBase k t r) := by
      have hme6_s : e6.mem = s.mem := hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans (hme1.trans hmd5_s)))))
      rw [(hre12 .x11 (by decide)).trans ((hre11 .x11 (by decide)).trans ((hre10 .x11 (by decide)).trans ((hre9 .x11 (by decide)).trans ((hre8 .x11 (by decide)).trans hx11_e7))))]
      simp [rdW, MachineState.getMem, hme6_s]
    obtain ⟨sd, rsd, hpcsd, hregsd, hmemsd, hS_sd⟩ :=
      run_bi_set_i64 h_sd hLpos (by omega) (by omega) hpce12 hx1_e12
        ((hre12 .x10 (by decide)).trans ((hre11 .x10 (by decide)).trans hx10_e10))
        hx11_val ((hre12 .x12 (by decide)).trans hx12_e11)
    have hSD_val : getS sd (tb + 13 * (8 * L)) L = B ⟨t, ht_lt⟩ ⟨r, hr⟩ := by
      rw [hS_sd]; exact congrFun (congrFun hB ⟨t, ht_lt⟩) ⟨r, hr⟩
    have hcs_sd : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → sd.getReg reg = s.getReg reg := fun reg hreg h1 => by
      have hn : IsNotLeafTemp reg ∧ reg ≠ .x10 ∧ reg ≠ .x12 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregsd reg hn.1).trans ((hre12 reg h1).trans ((hre11 reg hn.2.2).trans ((hre10 reg hn.2.1).trans ((hre9 reg hn.2.1).trans ((hre8 reg hn.2.1).trans (hcs_e7 reg hreg h1))))))
    -- 1788..1799: bi_mul_s(T_A, &x[t], T_SD, L)
    have h80_sd : rdW sd (sb + 80) = BitVec.ofNat 64 t := by
      rw [hmemsd.rdW_eq (by omega) (htb_hdr.elim (fun h => Or.inr (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inl (by omega)))]
      simpa [rdW, MachineState.getMem, hme12_s] using h80
    obtain ⟨f1, rf1, hpcf1, hmf1, hx6_f1, hrf1⟩ := step_ld_ex (regions := regions) (s := sd) (idx := 1788) (addr := sb + 80) (by omega) hpcsd dec_1788 (by rw [(hcs_sd .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (off := 80) (by decide)]) h80r.1 h80r.2.1 h80r.2.2 (by decide)
    obtain ⟨f2, rf2, hpcf2, hmf2, hx28_f2, hrf2⟩ := step_alu_ex (regions := regions) (s := f1) (idx := 1789) (rd := .x28) (val := 0#64) (by omega) hpcf1 dec_1789 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨f3, rf3, hpcf3, hmf3, hx28_f3, hrf3⟩ := step_alu_ex (regions := regions) (s := f2) (idx := 1790) (rd := .x28) (val := BitVec.ofNat 64 0 * BitVec.ofNat 64 k) (by omega) hpcf2 dec_1790 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_f2, (hrf2 .x8 (by decide)).trans ((hrf1 .x8 (by decide)).trans ((hcs_sd .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8))]) (by decide)
    obtain ⟨f4, rf4, hpcf4, hmf4, hx28_f4, hrf4⟩ := step_alu_ex (regions := regions) (s := f3) (idx := 1791) (rd := .x28) (val := BitVec.ofNat 64 0 * BitVec.ofNat 64 k + BitVec.ofNat 64 t) (by omega) hpcf3 dec_1791 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_f3, (hrf3 .x6 (by decide)).trans ((hrf2 .x6 (by decide)).trans (hx6_f1.trans h80_sd))]) (by decide)
    obtain ⟨f5, rf5, hpcf5, hmf5, hx28_f5, hrf5⟩ := step_alu_ex (regions := regions) (s := f4) (idx := 1792) (rd := .x28) (val := (BitVec.ofNat 64 0 * BitVec.ofNat 64 k + BitVec.ofNat 64 t) * BitVec.ofNat 64 (8 * L)) (by omega) hpcf4 dec_1792 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_f4, (hrf4 .x18 (by decide)).trans ((hrf3 .x18 (by decide)).trans ((hrf2 .x18 (by decide)).trans ((hrf1 .x18 (by decide)).trans ((hcs_sd .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18))))]) (by decide)
    obtain ⟨f6, rf6, hpcf6, hmf6, hx11_f6, hrf6⟩ := step_alu_ex (regions := regions) (s := f5) (idx := 1793) (rd := .x11) (val := BitVec.ofNat 64 (eAddr eBase k L 0 t)) (by omega) hpcf5 dec_1793 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrf5 .x23 (by decide)).trans ((hrf4 .x23 (by decide)).trans ((hrf3 .x23 (by decide)).trans ((hrf2 .x23 (by decide)).trans ((hrf1 .x23 (by decide)).trans ((hcs_sd .x23 (by simp [IsCalleeSaved]) (by decide)).trans hx23))))), hx28_f5, bv64_eAddr_eq]) (by decide)
    have hcs_f6 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → f6.getReg reg = s.getReg reg := fun reg hreg h1 => by
      have hn : reg ≠ .x6 ∧ reg ≠ .x11 ∧ reg ≠ .x28 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrf6 reg hn.2.1).trans ((hrf5 reg hn.2.2).trans ((hrf4 reg hn.2.2).trans ((hrf3 reg hn.2.2).trans ((hrf2 reg hn.2.2).trans ((hrf1 reg hn.1).trans (hcs_sd reg hreg h1))))))
    obtain ⟨f7, rf7, hpcf7, hmf7, hx10_f7, hrf7⟩ := step_alu_ex (regions := regions) (s := f6) (idx := 1794) (rd := .x10) (val := BitVec.ofNat 64 tb) (by omega) hpcf6 dec_1794 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hcs_f6 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨f8, rf8, hpcf8, hmf8, hx12_f8, hrf8⟩ := step_alu_ex (regions := regions) (s := f7) (idx := 1795) (rd := .x12) (val := 13#64) (by omega) hpcf7 dec_1795 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨f9, rf9, hpcf9, hmf9, hx12_f9, hrf9⟩ := step_alu_ex (regions := regions) (s := f8) (idx := 1796) (rd := .x12) (val := BitVec.ofNat 64 (13 * (8 * L))) (by omega) hpcf8 dec_1796 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_f8, (hrf8 .x18 (by decide)).trans ((hrf7 .x18 (by decide)).trans ((hcs_f6 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)), show (13#64 : BitVec 64) = BitVec.ofNat 64 13 from rfl, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨f10, rf10, hpcf10, hmf10, hx12_f10, hrf10⟩ := step_alu_ex (regions := regions) (s := f9) (idx := 1797) (rd := .x12) (val := BitVec.ofNat 64 (tb + 13 * (8 * L))) (by omega) hpcf9 dec_1797 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrf9 .x22 (by decide)).trans ((hrf8 .x22 (by decide)).trans ((hrf7 .x22 (by decide)).trans ((hcs_f6 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))), hx12_f9, bv64_add]) (by decide)
    obtain ⟨f11, rf11, hpcf11, hmf11, hx13_f11, hrf11⟩ := step_alu_ex (regions := regions) (s := f10) (idx := 1798) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcf10 dec_1798 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrf10 .x9 (by decide)).trans ((hrf9 .x9 (by decide)).trans ((hrf8 .x9 (by decide)).trans ((hrf7 .x9 (by decide)).trans ((hcs_f6 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨f12, rf12, hpcf12, hmf12, hx1_f12, hrf12⟩ := step_jal_ex (regions := regions) (s := f11) (idx := 1799) (target := lbl_bi_mul_s) (by omega) hpcf11 dec_1799 (pc_jal_bwd (off := 2091032) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
    have hmf12_sd : f12.mem = sd.mem := hmf12.trans (hmf11.trans (hmf10.trans (hmf9.trans (hmf8.trans (hmf7.trans (hmf6.trans (hmf5.trans (hmf4.trans (hmf3.trans (hmf2.trans hmf1))))))))))
    have hcs_f12 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → f12.getReg reg = s.getReg reg := fun reg hreg h1 => by
      have hn : reg ≠ .x10 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrf12 reg h1).trans ((hrf11 reg hn.2.2).trans ((hrf10 reg hn.2.1).trans ((hrf9 reg hn.2.1).trans ((hrf8 reg hn.2.1).trans ((hrf7 reg hn.1).trans (hcs_f6 reg hreg h1))))))
    obtain ⟨m1, rm1, hpcm1, hregm1, hmemm1, hSm1⟩ :=
      run_bi_mul_s h_ta (eAddr_buf he (show 0 * k + t < 5 * k + 1 by omega)) h_sd.toRead h_sa h_sb hhdr hLpos (by omega) (by omega)
        (Or.inl (by omega))
        (eAddr_disj_slot he_tb (show 0 * k + t < 5 * k + 1 by omega) (slot := 9) (w := 8) (by decide)).symm
        (Or.inl (by omega))
        (Or.inl (by omega))
        (htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
        (htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
        (htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) Or.inr)
        (eAddr_disj_hdr he_hdr (show 0 * k + t < 5 * k + 1 by omega))
        (htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
        hpcf12 hx1_f12
        ((hrf12 .x10 (by decide)).trans ((hrf11 .x10 (by decide)).trans ((hrf10 .x10 (by decide)).trans ((hrf9 .x10 (by decide)).trans ((hrf8 .x10 (by decide)).trans hx10_f7)))))
        ((hrf12 .x11 (by decide)).trans ((hrf11 .x11 (by decide)).trans ((hrf10 .x11 (by decide)).trans ((hrf9 .x11 (by decide)).trans ((hrf8 .x11 (by decide)).trans ((hrf7 .x11 (by decide)).trans hx11_f6))))))
        ((hrf12 .x12 (by decide)).trans ((hrf11 .x12 (by decide)).trans hx12_f10))
        ((hrf12 .x13 (by decide)).trans hx13_f11)
        ((hcs_f12 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs_f12 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs_f12 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
    have hcs_m1 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → m1.getReg reg = s.getReg reg := fun reg hreg h1 =>
      (hregm1 reg hreg).trans (hcs_f12 reg hreg h1)
    have hprod_bnd : |readXVec s0 eBase k L ⟨t, ht_lt⟩ * B ⟨t, ht_lt⟩ ⟨r, hr⟩| < 2 ^ 85 := by
      rw [abs_mul]
      have h1 := hxbnd ⟨t, ht_lt⟩
      have h2 := hB_bnd t ht_lt
      calc |readXVec s0 eBase k L ⟨t, ht_lt⟩| * |B ⟨t, ht_lt⟩ ⟨r, hr⟩|
          ≤ 2 ^ 57 * |B ⟨t, ht_lt⟩ ⟨r, hr⟩| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ < 2 ^ 57 * 2 ^ 28 := mul_lt_mul_of_pos_left h2 (by positivity)
        _ = 2 ^ 85 := by norm_num
    have hTA_val : getS m1 tb L = readXVec s0 eBase k L ⟨t, ht_lt⟩ * B ⟨t, ht_lt⟩ ⟨r, hr⟩ := by
      have hx_f12 : getS f12 (eAddr eBase k L 0 t) L = readXVec s0 eBase k L ⟨t, ht_lt⟩ := by
        have hle := eAddr_le_end (eBase := eBase) (L := L) (show 0 * k + t < 5 * k + 1 by omega)
        have hdisj := eAddr_disj_slot he_tb (show 0 * k + t < 5 * k + 1 by omega) (slot := 13) (w := 8) (by decide)
        rw [show getS f12 (eAddr eBase k L 0 t) L = getS s (eAddr eBase k L 0 t) L from getS_congr fun l hl => by
              let a := eAddr eBase k L 0 t + 8 * l
              change rdW f12 a = rdW s a
              rw [show rdW f12 a = rdW sd a by simp [rdW, MachineState.getMem, hmf12_sd],
                  hmemsd.rdW_eq (by omega) (hdisj.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))),
                  show rdW e12 a = rdW s a by simp [rdW, MachineState.getMem, hme12_s]]]
        exact congrFun hxvec ⟨t, ht_lt⟩
      have hsd_f12 : getS f12 (tb + 13 * (8 * L)) L = B ⟨t, ht_lt⟩ ⟨r, hr⟩ := by
        rw [show getS f12 (tb + 13 * (8 * L)) L = getS sd (tb + 13 * (8 * L)) L from
              getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmf12_sd], hSD_val]
      rw [hx_f12, hsd_f12] at hSm1
      have hlt767 : |readXVec s0 eBase k L ⟨t, ht_lt⟩ * B ⟨t, ht_lt⟩ ⟨r, hr⟩| < 2 ^ (64 * L - 1) := by
        have : (2 : Int) ^ 85 < 2 ^ (64 * L - 1) := by rw [hL24]; exact pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
        linarith
      exact getS_trunc_eq hLpos hSm1 (abs_lt.mp hlt767).1.le (abs_lt.mp hlt767).2
    -- 1800..1806: bi_add(T_BARS, T_BARS, T_A, L)
    obtain ⟨g1, rg1, hpcg1, hmg1, hx10_g1, hrg1⟩ := step_alu_ex (regions := regions) (s := m1) (idx := 1800) (rd := .x10) (val := 40#64) (by omega) hpcm1 dec_1800 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨g2, rg2, hpcg2, hmg2, hx10_g2, hrg2⟩ := step_alu_ex (regions := regions) (s := g1) (idx := 1801) (rd := .x10) (val := BitVec.ofNat 64 (40 * (8 * L))) (by omega) hpcg1 dec_1801 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_g1, (hrg1 .x18 (by decide)).trans ((hcs_m1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨g3, rg3, hpcg3, hmg3, hx10_g3, hrg3⟩ := step_alu_ex (regions := regions) (s := g2) (idx := 1802) (rd := .x10) (val := BitVec.ofNat 64 (tb + 40 * (8 * L))) (by omega) hpcg2 dec_1802 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrg2 .x22 (by decide)).trans ((hrg1 .x22 (by decide)).trans ((hcs_m1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_g2, bv64_add]) (by decide)
    obtain ⟨g4, rg4, hpcg4, hmg4, hx11_g4, hrg4⟩ := step_alu_ex (regions := regions) (s := g3) (idx := 1803) (rd := .x11) (val := BitVec.ofNat 64 (tb + 40 * (8 * L))) (by omega) hpcg3 dec_1803 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_g3, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨g5, rg5, hpcg5, hmg5, hx12_g5, hrg5⟩ := step_alu_ex (regions := regions) (s := g4) (idx := 1804) (rd := .x12) (val := BitVec.ofNat 64 tb) (by omega) hpcg4 dec_1804 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrg4 .x22 (by decide)).trans ((hrg3 .x22 (by decide)).trans ((hrg2 .x22 (by decide)).trans ((hrg1 .x22 (by decide)).trans ((hcs_m1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨g6, rg6, hpcg6, hmg6, hx13_g6, hrg6⟩ := step_alu_ex (regions := regions) (s := g5) (idx := 1805) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcg5 dec_1805 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrg5 .x9 (by decide)).trans ((hrg4 .x9 (by decide)).trans ((hrg3 .x9 (by decide)).trans ((hrg2 .x9 (by decide)).trans ((hrg1 .x9 (by decide)).trans ((hcs_m1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨g7, rg7, hpcg7, hmg7, hx1_g7, hrg7⟩ := step_jal_ex (regions := regions) (s := g6) (idx := 1806) (target := lbl_bi_add) (by omega) hpcg6 dec_1806 (pc_jal_bwd (off := 2090460) (by decide) (by decide) (by omega) (by simp [lbl_bi_add])) (by decide)
    have hmg7_m1 : g7.mem = m1.mem := hmg7.trans (hmg6.trans (hmg5.trans (hmg4.trans (hmg3.trans (hmg2.trans hmg1)))))
    have h_ta_L : BufOk regions tb L true := by simpa using h_ta.sub (off := 0) (n := L) (by omega)
    obtain ⟨ad, rad, hpcad, hregad, hmemad, hUad⟩ :=
      run_bi_add h_bars h_bars.toRead h_ta_L.toRead
        (Or.inl rfl) (Or.inr (Or.inr (by omega))) (by omega) (by omega) hpcg7 hx1_g7
        ((hrg7 .x10 (by decide)).trans ((hrg6 .x10 (by decide)).trans ((hrg5 .x10 (by decide)).trans ((hrg4 .x10 (by decide)).trans hx10_g3))))
        ((hrg7 .x11 (by decide)).trans ((hrg6 .x11 (by decide)).trans ((hrg5 .x11 (by decide)).trans hx11_g4)))
        ((hrg7 .x12 (by decide)).trans ((hrg6 .x12 (by decide)).trans hx12_g5))
        ((hrg7 .x13 (by decide)).trans hx13_g6)
    have hcs_ad : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → ad.getReg reg = s.getReg reg := fun reg hreg h1 => by
      have hn : IsNotLeafTemp reg ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregad reg hn.1).trans ((hrg7 reg h1).trans ((hrg6 reg hn.2.2.2.2).trans ((hrg5 reg hn.2.2.2.1).trans ((hrg4 reg hn.2.2.1).trans ((hrg3 reg hn.2.1).trans ((hrg2 reg hn.2.1).trans ((hrg1 reg hn.2.1).trans (hcs_m1 reg hreg h1))))))))
    have hBARS_g7 : getS g7 (tb + 40 * (8 * L)) L = getS s (tb + 40 * (8 * L)) L := by
      refine getS_congr fun l hl => ?_
      let a := tb + 40 * (8 * L) + 8 * l
      change rdW g7 a = rdW s a
      rw [show rdW g7 a = rdW m1 a by simp [rdW, MachineState.getMem, hmg7_m1],
          hmemm1 a (by omega) (by simp only [InRange, MulsHdr, hL24] at htb_hdr ⊢; rintro (h|h|h) <;> [omega; (rcases htb_hdr with h1|h1 <;> omega); omega]),
          show rdW f12 a = rdW sd a by simp [rdW, MachineState.getMem, hmf12_sd],
          hmemsd.rdW_eq (by omega) (Or.inr (by omega)),
          show rdW e12 a = rdW s a by simp [rdW, MachineState.getMem, hme12_s]]
    have hTA_g7 : getS g7 tb L = readXVec s0 eBase k L ⟨t, ht_lt⟩ * B ⟨t, ht_lt⟩ ⟨r, hr⟩ := by
      rw [show getS g7 tb L = getS m1 tb L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmg7_m1], hTA_val]
    have hsum_bnd : |getS s (tb + 40 * (8 * L)) L + readXVec s0 eBase k L ⟨t, ht_lt⟩ * B ⟨t, ht_lt⟩ ⟨r, hr⟩| ≤
        ((t + 1 : Nat) : Int) * 2 ^ 85 := by
      have htri := abs_add_le (getS s (tb + 40 * (8 * L)) L) (readXVec s0 eBase k L ⟨t, ht_lt⟩ * B ⟨t, ht_lt⟩ ⟨r, hr⟩)
      push_cast; linarith
    have hBARS_ad : getS ad (tb + 40 * (8 * L)) L =
        getS s (tb + 40 * (8 * L)) L + readXVec s0 eBase k L ⟨t, ht_lt⟩ * B ⟨t, ht_lt⟩ ⟨r, hr⟩ := by
      have hlt383 : ((t + 1 : Nat) : Int) * 2 ^ 85 < 2 ^ (64 * L - 1) := by
        have h1 : ((t + 1 : Nat) : Int) * 2 ^ 85 ≤ 32 * 2 ^ 85 := mul_le_mul_of_nonneg_right (by omega) (by positivity)
        have h2 : (32 : Int) * 2 ^ 85 = 2 ^ 90 := by rw [show (32 : Int) = 2 ^ 5 by norm_num, ← pow_add]
        have h3 : (2 : Int) ^ 90 < 2 ^ (64 * L - 1) := by rw [hL24]; exact pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
        linarith
      have habs := abs_le.mp hsum_bnd
      have hres := getS_add_of_getU hLpos hUad (by rw [hBARS_g7, hTA_g7]; omega) (by rw [hBARS_g7, hTA_g7]; omega)
      rwa [hBARS_g7, hTA_g7] at hres
    -- 1807..1810: t := t + 1; j 1769
    have h80_ad : rdW ad (sb + 80) = BitVec.ofNat 64 t := by
      let a := sb + 80
      change rdW ad a = _
      rw [hmemad.rdW_eq (by omega) (htb_hdr.elim (fun h => Or.inr (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inl (by omega))),
          show rdW g7 a = rdW m1 a by simp [rdW, MachineState.getMem, hmg7_m1],
          hmemm1 a (by omega) (by simp only [InRange, MulsHdr, hL24] at htb_hdr ⊢; rintro (h|h|h) <;> [rcases htb_hdr with h1|h1 <;> omega; omega; rcases htb_hdr with h1|h1 <;> omega]),
          show rdW f12 a = rdW sd a by simp [rdW, MachineState.getMem, hmf12_sd], h80_sd]
    obtain ⟨c1, rc1, hpcc1, hmc1, hx6_c1, hrc1⟩ := step_ld_ex (regions := regions) (s := ad) (idx := 1807) (addr := sb + 80) (by omega) hpcad dec_1807 (by rw [(hcs_ad .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (off := 80) (by decide)]) h80r.1 h80r.2.1 h80r.2.2 (by decide)
    obtain ⟨c2, rc2, hpcc2, hmc2, hx6_c2, hrc2⟩ := step_alu_ex (regions := regions) (s := c1) (idx := 1808) (rd := .x6) (val := BitVec.ofNat 64 (t + 1)) (by omega) hpcc1 dec_1808 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx6_c1, h80_ad, bv64_add_one (by omega)]) (by decide)
    obtain ⟨c3, rc3, hpcc3, hwrc3, hfrc3, hrc3⟩ := step_sd_ex (regions := regions) (s := c2) (idx := 1809) (addr := sb + 80) (by omega) hpcc2 dec_1809 (by rw [(hrc2 .x21 (by decide)).trans ((hrc1 .x21 (by decide)).trans ((hcs_ad .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)), show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (off := 80) (by decide)]) h80w.1 h80w.2.1 h80w.2.2
    obtain ⟨c4, rc4, hpcc4, hmc4, hrc4⟩ := step_j_ex (regions := regions) (s := c3) (idx := 1810) (target := 1769) (by omega) hpcc3 dec_1810 (pc_jal_bwd (off := 2096988) (by decide) (by decide) (by omega) (by decide))
    have hcs_c4 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → c4.getReg reg = s.getReg reg := fun reg hreg h1 => by
      have h6 : reg ≠ .x6 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrc4 reg).trans ((hrc3 reg).trans ((hrc2 reg h6).trans ((hrc1 reg h6).trans (hcs_ad reg hreg h1))))
    have hmem_step : MemExcept s c4 (fun a =>
        InRange a tb (tb + 2 * (8 * L)) ∨
        InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L)) ∨
        InRange a (tb + 13 * (8 * L)) (tb + 14 * (8 * L)) ∨
        InRange a (tb + 40 * (8 * L)) (tb + 41 * (8 * L)) ∨
        MulsHdr sb a ∨ a = sb + 80) := by
      let P : Nat → Prop := fun a =>
        InRange a tb (tb + 2 * (8 * L)) ∨
        InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L)) ∨
        InRange a (tb + 13 * (8 * L)) (tb + 14 * (8 * L)) ∨
        InRange a (tb + 40 * (8 * L)) (tb + 41 * (8 * L)) ∨
        MulsHdr sb a ∨ a = sb + 80
      have hsd_s : MemExcept s sd P := (MemExcept.of_mem_eq hme12_s _).trans (MemExcept.of_memOnlyIn hmemsd fun a h1 h2 => Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩)))
      have hm1_sd : MemExcept sd m1 P := (MemExcept.of_mem_eq hmf12_sd _).trans (hmemm1.mono fun a ha => by
        simp only [P, InRange] at ha ⊢
        rcases ha with h | h | h
        · left; omega
        · right; right; right; right; left; exact h
        · right; left; exact h)
      have had_m1 : MemExcept m1 ad P := (MemExcept.of_mem_eq hmg7_m1 _).trans (MemExcept.of_memOnlyIn hmemad fun a h1 h2 => Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩))))
      have hc4_ad : MemExcept ad c4 P := fun a ha hn => by
        rw [show rdW c4 a = rdW c3 a by simp [rdW, MachineState.getMem, hmc4], hfrc3 a ha (by intro heq; exact hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr heq))))))]
        simp [rdW, MachineState.getMem, hmc2, hmc1]
      exact hsd_s.trans (hm1_sd.trans (had_m1.trans hc4_ad))
    have hBARS_c4 : getS c4 (tb + 40 * (8 * L)) L =
        getS s (tb + 40 * (8 * L)) L + readXVec s0 eBase k L ⟨t, ht_lt⟩ * B ⟨t, ht_lt⟩ ⟨r, hr⟩ := by
      rw [show getS c4 (tb + 40 * (8 * L)) L = getS ad (tb + 40 * (8 * L)) L from getS_congr fun l hl => by
        let a := tb + 40 * (8 * L) + 8 * l
        change rdW c4 a = rdW ad a
        rw [show rdW c4 a = rdW c3 a by simp [rdW, MachineState.getMem, hmc4],
            hfrc3 a (by omega) (by dsimp only [a]; rcases htb_hdr with h|h <;> simp only [hL24] at h ⊢ <;> omega)]
        simp [rdW, MachineState.getMem, hmc2, hmc1], hBARS_ad]
    have hacc' : getS c4 (tb + 40 * (8 * L)) L =
        ∑ u : Fin k, if u.val < t + 1 then readXVec s0 eBase k L u * B u ⟨r, hr⟩ else 0 := by
      rw [hBARS_c4, hacc]
      have hsplit := (Finset.add_sum_erase Finset.univ
        (fun u : Fin k => if u.val < t + 1 then readXVec s0 eBase k L u * B u ⟨r, hr⟩ else 0)
        (Finset.mem_univ (⟨t, ht_lt⟩ : Fin k))).symm
      rw [hsplit, ite_eq_left (by simp)]
      have hsplit2 := (Finset.add_sum_erase Finset.univ
        (fun u : Fin k => if u.val < t then readXVec s0 eBase k L u * B u ⟨r, hr⟩ else 0)
        (Finset.mem_univ (⟨t, ht_lt⟩ : Fin k))).symm
      rw [hsplit2, ite_eq_right (by simp), zero_add, add_comm]; congr 1
      refine Finset.sum_congr rfl fun u hu => ?_
      have hne : u.val ≠ t := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
      have hiff : (u.val < t) ↔ (u.val < t + 1) := by omega
      simp [hiff]
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hfin, hfbnd⟩ :=
      ih (t + 1) s0 c4 (by omega) hpcc4
        ((hcs_c4 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
        ((hcs_c4 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
        ((hcs_c4 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs_c4 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
        ((hcs_c4 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs_c4 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
        ((hcs_c4 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hx23)
        ((hcs_c4 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
        (by rw [hmem_step (sb + 120) (by omega) (by simp only [InRange, MulsHdr, hL24] at htb_hdr ⊢; rintro (h|h|h|h|h|h) <;> first | (rcases htb_hdr with h1|h1 <;> omega) | omega)]; exact h120)
        (by rw [show rdW c4 (sb + 80) = rdW c3 (sb + 80) by simp [rdW, MachineState.getMem, hmc4], hwrc3, hx6_c2])
        (by funext u v
            have hle := bAddr_le_end_en (bBase := bBase) u.isLt v.isLt
            have hge : bBase ≤ bAddr bBase k u.val v.val := Nat.le_add_right _ _
            let a := bAddr bBase k u.val v.val
            change (rdW c4 a).toInt = _
            rw [hmem_step a (by omega) (by simp only [InRange, MulsHdr, hL24] at hb_tb hb_hdr ⊢; rintro (h|h|h|h|h|h) <;> first | (rcases hb_tb with h1|h1 <;> omega) | (rcases hb_hdr with h1|h1 <;> omega))]
            exact congrFun (congrFun hB u) v)
        (by funext u
            have hle := eAddr_le_end (eBase := eBase) (L := L) (show 0 * k + u.val < 5 * k + 1 by omega)
            have hge := eAddr_ge eBase k L 0 u.val
            unfold readXVec
            rw [show readE c4 eBase k L 0 u.val = readE s eBase k L 0 u.val from getS_congr fun l hl =>
              hmem_step _ (by omega) (by simp only [InRange, MulsHdr, hL24] at he_tb he_hdr hle hge ⊢; rintro (h|h|h|h|h|h) <;> first | (rcases he_tb with h1|h1 <;> omega) | (rcases he_hdr with h1|h1 <;> omega))]
            exact congrFun hxvec u)
        hxbnd hacc' (by rw [hBARS_c4]; exact hsum_bnd)
    have r_pre_sd := GuardedRunsLe.of_exact ((((((((((((((((((r1.thenDo r2).thenDo rd1).thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo re1).thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo re9).thenDo re10).thenDo re11).thenDo re12)
    have r_pre_m1 := GuardedRunsLe.of_exact (((((((((((rf1.thenDo rf2).thenDo rf3).thenDo rf4).thenDo rf5).thenDo rf6).thenDo rf7).thenDo rf8).thenDo rf9).thenDo rf10).thenDo rf11).thenDo rf12)
    have r_pre_ad := GuardedRunsLe.of_exact ((((((rg1.thenDo rg2).thenDo rg3).thenDo rg4).thenDo rg5).thenDo rg6).thenDo rg7)
    have r_step := ((((((r_pre_sd.thenDo rsd).thenDo r_pre_m1).thenDo rm1).thenDo r_pre_ad).thenDo rad).thenDo (GuardedRunsLe.of_exact (((rc1.thenDo rc2).thenDo rc3).thenDo rc4)))
    have hc_qft : cEnQftStep L = 50 + (5 + 6 * L) + (120 + 64 * L + L * (13 + 21 * L)) + (4 + 15 * L) := rfl
    refine ⟨sf, (r_step.thenDo rf).mono (by rw [Nat.add_mul, one_mul, hc_qft]; omega) (by simp only [instructionCycles]; rw [Nat.add_mul, one_mul, hc_qft]; omega),
      hpcf, fun reg hreg h1 => (hregf reg hreg h1).trans (hcs_c4 reg hreg h1), hmem_step.trans hmemf, hfin, hfbnd⟩

def cEnQfrStep (k L : Nat) : Nat :=
  45 + (3 + 8 * L) + (2 + k * cEnQftStep L) + (120 + 64 * L + L * (13 + 21 * L)) + (4 + 15 * (2 * L))

/-- Outer leaf norm-squared loop `en_qfr` (1760..1828): computes `T_QF = qform (gramMat B) x`. -/
theorem en_qfr_loop {regions : MemoryRegions} {bBase eBase k L sb tb : Nat}
    {B : Fin k → Fin k → Int}
    (hb : BufOk regions bBase (k * k) false)
    (he : BufOk regions eBase ((5 * k + 1) * L) false)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_sa : BufOk regions (tb + 9 * (8 * L)) L true)
    (h_sb : BufOk regions (tb + 10 * (8 * L)) L true)
    (h_sd : BufOk regions (tb + 13 * (8 * L)) L true)
    (h_qf : BufOk regions (tb + 22 * (8 * L)) (2 * L) true)
    (h_bars : BufOk regions (tb + 40 * (8 * L)) L true)
    (hhdr : HdrOk regions sb)
    (hL24 : L = 24) (hk28 : k ≤ 28)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 48 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 256 ≤ bBase)
    (he_tb : eBase + (5 * k + 1) * (8 * L) ≤ tb ∨ tb + 48 * (8 * L) ≤ eBase)
    (he_hdr : eBase + (5 * k + 1) * (8 * L) ≤ sb ∨ sb + 256 ≤ eBase)
    (htb_hdr : tb + 48 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    (hB_bnd : ∀ t r (ht : t < k) (hr : r < k), |B ⟨t, ht⟩ ⟨r, hr⟩| < 2 ^ 28) :
    ∀ (rem r : Nat) (s0 s : State),
      r + rem = k →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 1760) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x9 = BitVec.ofNat 64 L →
      s.getReg .x18 = BitVec.ofNat 64 (8 * L) →
      s.getReg .x19 = BitVec.ofNat 64 bBase →
      s.getReg .x21 = BitVec.ofNat 64 sb →
      s.getReg .x22 = BitVec.ofNat 64 tb →
      s.getReg .x23 = BitVec.ofNat 64 eBase →
      s.getReg .x27 = BitVec.ofNat 64 (8 * k) →
      rdW s (sb + 120) = BitVec.ofNat 64 r →
      readB s bBase k = B →
      readXVec s eBase k L = readXVec s0 eBase k L →
      (∀ u : Fin k, |readXVec s0 eBase k L u| ≤ 2 ^ 57) →
      (getS s (tb + 22 * (8 * L)) (2 * L) =
        ∑ u : Fin k, if u.val < r then (∑ t : Fin k, readXVec s0 eBase k L t * B t u) ^ 2 else 0) →
      0 ≤ getS s (tb + 22 * (8 * L)) (2 * L) →
      getS s (tb + 22 * (8 * L)) (2 * L) ≤ (r : Int) * 2 ^ 180 →
      ∃ sf : State,
        GuardedRunsLe regions s sf (2 + rem * cEnQfrStep k L) (2 + rem * cEnQfrStep k L) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1829) ∧
        (∀ reg, IsCalleeSaved reg → reg ≠ .x1 → sf.getReg reg = s.getReg reg) ∧
        MemExcept s sf (fun a =>
          InRange a tb (tb + 2 * (8 * L)) ∨
          InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L)) ∨
          InRange a (tb + 13 * (8 * L)) (tb + 14 * (8 * L)) ∨
          InRange a (tb + 22 * (8 * L)) (tb + 24 * (8 * L)) ∨
          InRange a (tb + 40 * (8 * L)) (tb + 41 * (8 * L)) ∨
          MulsHdr sb a ∨ a = sb + 80 ∨ a = sb + 120) ∧
        getS sf (tb + 22 * (8 * L)) (2 * L) = qform (gramMat B) (readXVec s0 eBase k L) ∧
        0 ≤ getS sf (tb + 22 * (8 * L)) (2 * L) ∧
        getS sf (tb + 22 * (8 * L)) (2 * L) ≤ (k : Int) * 2 ^ 180 := by
  have hh_lt := hhdr.lt_pow64
  have h80w := hhdr.word (show 10 < 32 by decide)
  have h120r := hhdr.toRead.word (show 15 < 32 by decide)
  have h120w := hhdr.word (show 15 < 32 by decide)
  have hLpos : 0 < L := by omega
  have hhb : bBase + 8 * (k * k) ≤ 2 ^ 64 := hb.lt_pow64
  have hhe : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by
    have h := he.lt_pow64; rwa [show 8 * ((5 * k + 1) * L) = (5 * k + 1) * (8 * L) by ring] at h
  have hqf_lt := h_qf.lt_pow64
  have hbars_lt := h_bars.lt_pow64
  intro rem
  induction rem with
  | zero =>
    intro r s0 s hsum hpc hx8 _ _ _ hx21 _ _ _ h120 _ _ _ hacc hnn hbnd
    have hr : r = k := by omega
    subst r
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1760) (addr := sb + 120) (by omega) hpc dec_1760 (by rw [hx21, show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (off := 120) (by decide)]) h120r.1 h120r.2.1 h120r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 1761) (target := 1829) (by omega) hpc1 dec_1761 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h120, (hr1 .x8 (by decide)).trans hx8, bv64_bge_true_of_ge le_rfl (by omega)]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc1]
          rw [show (272 : BitVec 13) = BitVec.ofNat 13 272 from rfl]
          exact congrArg s1.setPC (pc_branch_fwd (idx := 1761) (target := 1829) (off := 272) (by decide) (by decide)))
    have hms : s2.mem = s.mem := hm2.trans hm1
    have hqf_eq : getS s2 (tb + 22 * (8 * L)) (2 * L) = qform (gramMat B) (readXVec s0 eBase k L) := by
      rw [show getS s2 (tb + 22 * (8 * L)) (2 * L) = getS s (tb + 22 * (8 * L)) (2 * L) from
            getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hms], hacc, qform_eq_sum_sq]
      refine Finset.sum_congr rfl fun u _ => by simp [u.isLt]
    refine ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by omega) (by omega), hpc2,
      fun reg hreg h1 => (hr2 reg).trans (hr1 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)),
      MemExcept.of_mem_eq hms _, hqf_eq,
      by rw [show getS s2 (tb + 22 * (8 * L)) (2 * L) = getS s (tb + 22 * (8 * L)) (2 * L) from
               getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hms]]; exact hnn,
      by rw [show getS s2 (tb + 22 * (8 * L)) (2 * L) = getS s (tb + 22 * (8 * L)) (2 * L) from
               getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hms]]; exact hbnd⟩
  | succ rem ih =>
    intro r s0 s hsum hpc hx8 hx9 hx18 hx19 hx21 hx22 hx23 hx27 h120 hB hxvec hxbnd hacc hnn hbnd
    have hr_lt : r < k := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1760) (addr := sb + 120) (by omega) hpc dec_1760 (by rw [hx21, show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (off := 120) (by decide)]) h120r.1 h120r.2.1 h120r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 1761) (target := 1762) (by omega) hpc1 dec_1761 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h120, (hr1 .x8 (by decide)).trans hx8, bv64_bge_false_of_lt hr_lt (by omega)]
          simp only [not_true_eq_false, ite_false, hpc1]; exact congrArg s1.setPC (pc_add4 1761))
    have hcs2 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → s2.getReg reg = s.getReg reg := fun reg hreg h1 =>
      (hr2 reg).trans (hr1 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))
    -- 1762..1766: bi_zero(T_BARS, L)
    obtain ⟨z1, rz1, hpcz1, hmz1, hx10_z1, hrz1⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 1762) (rd := .x10) (val := 40#64) (by omega) hpc2 dec_1762 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨z2, rz2, hpcz2, hmz2, hx10_z2, hrz2⟩ := step_alu_ex (regions := regions) (s := z1) (idx := 1763) (rd := .x10) (val := BitVec.ofNat 64 (40 * (8 * L))) (by omega) hpcz1 dec_1763 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_z1, (hrz1 .x18 (by decide)).trans ((hcs2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨z3, rz3, hpcz3, hmz3, hx10_z3, hrz3⟩ := step_alu_ex (regions := regions) (s := z2) (idx := 1764) (rd := .x10) (val := BitVec.ofNat 64 (tb + 40 * (8 * L))) (by omega) hpcz2 dec_1764 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrz2 .x22 (by decide)).trans ((hrz1 .x22 (by decide)).trans ((hcs2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_z2, bv64_add]) (by decide)
    obtain ⟨z4, rz4, hpcz4, hmz4, hx11_z4, hrz4⟩ := step_alu_ex (regions := regions) (s := z3) (idx := 1765) (rd := .x11) (val := BitVec.ofNat 64 L) (by omega) hpcz3 dec_1765 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrz3 .x9 (by decide)).trans ((hrz2 .x9 (by decide)).trans ((hrz1 .x9 (by decide)).trans ((hcs2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨z5, rz5, hpcz5, hmz5, hx1_z5, hrz5⟩ := step_jal_ex (regions := regions) (s := z4) (idx := 1766) (target := lbl_bi_zero) (by omega) hpcz4 dec_1766 (pc_jal_bwd (off := 2090452) (by decide) (by decide) (by omega) (by simp [lbl_bi_zero])) (by decide)
    have hmz5_s : z5.mem = s.mem := hmz5.trans (hmz4.trans (hmz3.trans (hmz2.trans (hmz1.trans (hm2.trans hm1)))))
    obtain ⟨bz, rbz, hpcbz, hregbz, hmembz, hUbz⟩ :=
      run_bi_zero h_bars (by omega) (by omega) hpcz5 hx1_z5
        ((hrz5 .x10 (by decide)).trans ((hrz4 .x10 (by decide)).trans hx10_z3))
        ((hrz5 .x11 (by decide)).trans hx11_z4)
    have hcs_bz : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → bz.getReg reg = s.getReg reg := fun reg hreg h1 => by
      have hn : IsNotLeafTemp reg ∧ reg ≠ .x10 ∧ reg ≠ .x11 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregbz reg hn.1).trans ((hrz5 reg h1).trans ((hrz4 reg hn.2.2).trans ((hrz3 reg hn.2.1).trans ((hrz2 reg hn.2.1).trans ((hrz1 reg hn.2.1).trans (hcs2 reg hreg h1))))))
    -- 1767..1768: sb + 80 := 0
    obtain ⟨t1, rt1, hpct1, hmt1, hx6_t1, hrt1⟩ := step_alu_ex (regions := regions) (s := bz) (idx := 1767) (rd := .x6) (val := 0#64) (by omega) hpcbz dec_1767 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨t2, rt2, hpct2, hwrt2, hfrt2, hrt2⟩ := step_sd_ex (regions := regions) (s := t1) (idx := 1768) (addr := sb + 80) (by omega) hpct1 dec_1768 (by rw [(hrt1 .x21 (by decide)).trans ((hcs_bz .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21), show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (off := 80) (by decide)]) h80w.1 h80w.2.1 h80w.2.2
    have hcs_t2 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → t2.getReg reg = s.getReg reg := fun reg hreg h1 =>
      (hrt2 reg).trans ((hrt1 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans (hcs_bz reg hreg h1))
    have hmem_t2_s : MemExcept s t2 (fun a => InRange a (tb + 40 * (8 * L)) (tb + 41 * (8 * L)) ∨ a = sb + 80) :=
      ((MemExcept.of_mem_eq hmz5_s _).trans (MemExcept.of_memOnlyIn hmembz fun a h1 h2 => Or.inl ⟨h1, by omega⟩)).trans
        (fun a ha hn => by rw [hfrt2 a ha (fun heq => hn (Or.inr heq))]; simp [rdW, MachineState.getMem, hmt1])
    -- 1769..1810: en_qft_loop
    have hBARS_t2 : getS t2 (tb + 40 * (8 * L)) L = 0 := by
      have hu : getU t2 (tb + 40 * (8 * L)) L = 0 := by
        rw [show getU t2 (tb + 40 * (8 * L)) L = getU bz (tb + 40 * (8 * L)) L from getU_congr fun l hl => by
          let a := tb + 40 * (8 * L) + 8 * l
          change rdW t2 a = rdW bz a
          rw [hfrt2 a (by omega) (by dsimp only [a]; rcases htb_hdr with h|h <;> simp only [hL24] at h ⊢ <;> omega)]
          simp [rdW, MachineState.getMem, hmt1], hUbz]
      unfold getS; dsimp only; rw [hu]; simp
    obtain ⟨qt, rqt, hpcqt, hregqt, hmemqt, hBARS_qt, hBARS_bnd⟩ :=
      en_qft_loop (B := B) hb he h_ta h_sa h_sb h_sd h_bars hhdr hL24 hr_lt hk28 hb_tb hb_hdr he_tb he_hdr htb_hdr
        (fun t ht => hB_bnd t r ht hr_lt) k 0 s0 t2 (by omega) hpct2
        ((hcs_t2 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
        ((hcs_t2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
        ((hcs_t2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs_t2 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
        ((hcs_t2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs_t2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
        ((hcs_t2 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hx23)
        ((hcs_t2 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
        (by rw [hmem_t2_s (sb + 120) (by omega) (by simp only [InRange, hL24] at htb_hdr ⊢; rintro (h|h) <;> [rcases htb_hdr with h1|h1 <;> omega; omega])]; exact h120)
        (by rw [hwrt2, hx6_t1])
        (by funext u v
            have hle := bAddr_le_end_en (bBase := bBase) u.isLt v.isLt
            have hge : bBase ≤ bAddr bBase k u.val v.val := Nat.le_add_right _ _
            let a := bAddr bBase k u.val v.val
            change (rdW t2 a).toInt = _
            rw [hmem_t2_s a (by omega) (by simp only [InRange, hL24] at hb_tb hb_hdr ⊢; rintro (h|h) <;> [rcases hb_tb with h1|h1 <;> omega; rcases hb_hdr with h1|h1 <;> omega])]
            exact congrFun (congrFun hB u) v)
        (by funext u
            have hle := eAddr_le_end (eBase := eBase) (L := L) (show 0 * k + u.val < 5 * k + 1 by omega)
            have hge := eAddr_ge eBase k L 0 u.val
            unfold readXVec
            rw [show readE t2 eBase k L 0 u.val = readE s eBase k L 0 u.val from getS_congr fun l hl =>
              hmem_t2_s _ (by omega) (by simp only [InRange, hL24] at he_tb he_hdr hle hge ⊢; rintro (h|h) <;> [rcases he_tb with h1|h1 <;> omega; rcases he_hdr with h1|h1 <;> omega])]
            exact congrFun hxvec u)
        hxbnd (by rw [hBARS_t2]; simp) (by rw [hBARS_t2]; simp)
    have hcs_qt : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → qt.getReg reg = s.getReg reg := fun reg hreg h1 =>
      (hregqt reg hreg h1).trans (hcs_t2 reg hreg h1)
    -- 1811..1817: bi_mul_s(T_A, T_BARS, T_BARS, L)
    obtain ⟨m1, rm1, hpcm1, hmm1, hx10_m1, hrm1⟩ := step_alu_ex (regions := regions) (s := qt) (idx := 1811) (rd := .x10) (val := BitVec.ofNat 64 tb) (by omega) hpcqt dec_1811 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hcs_qt .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨m2, rm2, hpcm2, hmm2, hx11_m2, hrm2⟩ := step_alu_ex (regions := regions) (s := m1) (idx := 1812) (rd := .x11) (val := 40#64) (by omega) hpcm1 dec_1812 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨m3, rm3, hpcm3, hmm3, hx11_m3, hrm3⟩ := step_alu_ex (regions := regions) (s := m2) (idx := 1813) (rd := .x11) (val := BitVec.ofNat 64 (40 * (8 * L))) (by omega) hpcm2 dec_1813 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_m2, (hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans ((hcs_qt .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)), show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨m4, rm4, hpcm4, hmm4, hx11_m4, hrm4⟩ := step_alu_ex (regions := regions) (s := m3) (idx := 1814) (rd := .x11) (val := BitVec.ofNat 64 (tb + 40 * (8 * L))) (by omega) hpcm3 dec_1814 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans ((hcs_qt .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))), hx11_m3, bv64_add]) (by decide)
    obtain ⟨m5, rm5, hpcm5, hmm5, hx12_m5, hrm5⟩ := step_alu_ex (regions := regions) (s := m4) (idx := 1815) (rd := .x12) (val := BitVec.ofNat 64 (tb + 40 * (8 * L))) (by omega) hpcm4 dec_1815 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_m4, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨m6, rm6, hpcm6, hmm6, hx13_m6, hrm6⟩ := step_alu_ex (regions := regions) (s := m5) (idx := 1816) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcm5 dec_1816 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm5 .x9 (by decide)).trans ((hrm4 .x9 (by decide)).trans ((hrm3 .x9 (by decide)).trans ((hrm2 .x9 (by decide)).trans ((hrm1 .x9 (by decide)).trans ((hcs_qt .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨m7, rm7, hpcm7, hmm7, hx1_m7, hrm7⟩ := step_jal_ex (regions := regions) (s := m6) (idx := 1817) (target := lbl_bi_mul_s) (by omega) hpcm6 dec_1817 (pc_jal_bwd (off := 2090960) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
    have hmm7_qt : m7.mem = qt.mem := hmm7.trans (hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1)))))
    have hcs_m7 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → m7.getReg reg = s.getReg reg := fun reg hreg h1 => by
      have hn : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrm7 reg h1).trans ((hrm6 reg hn.2.2.2).trans ((hrm5 reg hn.2.2.1).trans ((hrm4 reg hn.2.1).trans ((hrm3 reg hn.2.1).trans ((hrm2 reg hn.2.1).trans ((hrm1 reg hn.1).trans (hcs_qt reg hreg h1)))))))
    obtain ⟨sq, rsq, hpcsq, hregsq, hmemsq, hSsq⟩ :=
      run_bi_mul_s h_ta h_bars.toRead h_bars.toRead h_sa h_sb hhdr hLpos (by omega) (by omega)
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
        (htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
        (htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) Or.inr)
        (htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
        (htb_hdr.elim (fun h => Or.inl (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inr (by omega)))
        hpcm7 hx1_m7
        ((hrm7 .x10 (by decide)).trans ((hrm6 .x10 (by decide)).trans ((hrm5 .x10 (by decide)).trans ((hrm4 .x10 (by decide)).trans ((hrm3 .x10 (by decide)).trans ((hrm2 .x10 (by decide)).trans hx10_m1))))))
        ((hrm7 .x11 (by decide)).trans ((hrm6 .x11 (by decide)).trans ((hrm5 .x11 (by decide)).trans hx11_m4)))
        ((hrm7 .x12 (by decide)).trans ((hrm6 .x12 (by decide)).trans hx12_m5))
        ((hrm7 .x13 (by decide)).trans hx13_m6)
        ((hcs_m7 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs_m7 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs_m7 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
    have hcs_sq : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → sq.getReg reg = s.getReg reg := fun reg hreg h1 =>
      (hregsq reg hreg).trans (hcs_m7 reg hreg h1)
    let vr : Int := ∑ t : Fin k, readXVec s0 eBase k L t * B t ⟨r, hr_lt⟩
    have hsq_val : getS sq tb (2 * L) = vr ^ 2 := by
      have h1 : getS m7 (tb + 40 * (8 * L)) L = vr := by
        rw [show getS m7 (tb + 40 * (8 * L)) L = getS qt (tb + 40 * (8 * L)) L from
              getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmm7_qt], hBARS_qt]
      rw [hSsq, h1, _root_.sq]
    have hsq_bnd : vr ^ 2 ≤ 2 ^ 180 := by
      have h1 : |vr| ≤ 2 ^ 90 := by
        have hle32 : (k : Int) * 2 ^ 85 ≤ 32 * 2 ^ 85 := mul_le_mul_of_nonneg_right (by omega) (by positivity)
        have h2 : (32 : Int) * 2 ^ 85 = 2 ^ 90 := by rw [show (32 : Int) = 2 ^ 5 by norm_num, ← pow_add]
        dsimp only [vr]; rw [← hBARS_qt]; linarith
      have h2 := pow_le_pow_left₀ (abs_nonneg vr) h1 2
      rw [sq_abs, ← pow_mul] at h2; exact h2
    -- 1818..1824: bi_add(T_QF, T_QF, T_A, 2 * L)
    obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ := step_alu_ex (regions := regions) (s := sq) (idx := 1818) (rd := .x10) (val := 22#64) (by omega) hpcsq dec_1818 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨a2, ra2, hpca2, hma2, hx10_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 1819) (rd := .x10) (val := BitVec.ofNat 64 (22 * (8 * L))) (by omega) hpca1 dec_1819 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a1, (hra1 .x18 (by decide)).trans ((hcs_sq .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (22#64 : BitVec 64) = BitVec.ofNat 64 22 from rfl, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨a3, ra3, hpca3, hma3, hx10_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 1820) (rd := .x10) (val := BitVec.ofNat 64 (tb + 22 * (8 * L))) (by omega) hpca2 dec_1820 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans ((hcs_sq .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_a2, bv64_add]) (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx11_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 1821) (rd := .x11) (val := BitVec.ofNat 64 (tb + 22 * (8 * L))) (by omega) hpca3 dec_1821 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a3, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨a5, ra5, hpca5, hma5, hx12_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 1822) (rd := .x12) (val := BitVec.ofNat 64 tb) (by omega) hpca4 dec_1822 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra4 .x22 (by decide)).trans ((hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans ((hcs_sq .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨a6, ra6, hpca6, hma6, hx13_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 1823) (rd := .x13) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpca5 dec_1823 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra5 .x9 (by decide)).trans ((hra4 .x9 (by decide)).trans ((hra3 .x9 (by decide)).trans ((hra2 .x9 (by decide)).trans ((hra1 .x9 (by decide)).trans ((hcs_sq .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))))), bv64_slli1_en (by omega)]) (by decide)
    obtain ⟨a7, ra7, hpca7, hma7, hx1_a7, hra7⟩ := step_jal_ex (regions := regions) (s := a6) (idx := 1824) (target := lbl_bi_add) (by omega) hpca6 dec_1824 (pc_jal_bwd (off := 2090388) (by decide) (by decide) (by omega) (by simp [lbl_bi_add])) (by decide)
    have hma7_sq : a7.mem = sq.mem := hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))
    obtain ⟨ad, rad, hpcad, hregad, hmemad, hUad⟩ :=
      run_bi_add h_qf h_qf.toRead h_ta.toRead (Or.inl rfl) (Or.inr (Or.inr (by omega))) (by omega) (by omega) hpca7 hx1_a7
        ((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans hx10_a3))))
        ((hra7 .x11 (by decide)).trans ((hra6 .x11 (by decide)).trans ((hra5 .x11 (by decide)).trans hx11_a4)))
        ((hra7 .x12 (by decide)).trans ((hra6 .x12 (by decide)).trans hx12_a5))
        ((hra7 .x13 (by decide)).trans hx13_a6)
    have hcs_ad : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → ad.getReg reg = s.getReg reg := fun reg hreg h1 => by
      have hn : IsNotLeafTemp reg ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregad reg hn.1).trans ((hra7 reg h1).trans ((hra6 reg hn.2.2.2.2).trans ((hra5 reg hn.2.2.2.1).trans ((hra4 reg hn.2.2.1).trans ((hra3 reg hn.2.1).trans ((hra2 reg hn.2.1).trans ((hra1 reg hn.2.1).trans (hcs_sq reg hreg h1))))))))
    have hmem_sq_s : MemExcept s sq (fun a =>
        InRange a tb (tb + 2 * (8 * L)) ∨
        InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L)) ∨
        InRange a (tb + 13 * (8 * L)) (tb + 14 * (8 * L)) ∨
        InRange a (tb + 22 * (8 * L)) (tb + 24 * (8 * L)) ∨
        InRange a (tb + 40 * (8 * L)) (tb + 41 * (8 * L)) ∨
        MulsHdr sb a ∨ a = sb + 80 ∨ a = sb + 120) := by
      let P : Nat → Prop := fun a =>
        InRange a tb (tb + 2 * (8 * L)) ∨
        InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L)) ∨
        InRange a (tb + 13 * (8 * L)) (tb + 14 * (8 * L)) ∨
        InRange a (tb + 22 * (8 * L)) (tb + 24 * (8 * L)) ∨
        InRange a (tb + 40 * (8 * L)) (tb + 41 * (8 * L)) ∨
        MulsHdr sb a ∨ a = sb + 80 ∨ a = sb + 120
      have h1 : MemExcept s t2 P := hmem_t2_s.mono fun a ha => by
        rcases ha with h|h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      have h2 : MemExcept t2 qt P := hmemqt.mono fun a ha => by
        rcases ha with h|h|h|h|h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      have h3 : MemExcept qt sq P := (MemExcept.of_mem_eq hmm7_qt _).trans (hmemsq.mono fun a ha => by
        simp only [P, InRange] at ha ⊢; rcases ha with h|h|h
        · left; omega
        · right; right; right; right; right; left; exact h
        · right; left; exact h)
      exact h1.trans (h2.trans h3)
    have hQF_a7 : getS a7 (tb + 22 * (8 * L)) (2 * L) = getS s (tb + 22 * (8 * L)) (2 * L) := by
      refine getS_congr fun l hl => ?_
      let a := tb + 22 * (8 * L) + 8 * l
      change rdW a7 a = rdW s a
      rw [show rdW a7 a = rdW sq a by simp [rdW, MachineState.getMem, hma7_sq],
          hmemsq a (by omega) (by simp only [InRange, MulsHdr, hL24] at htb_hdr ⊢; rintro (h|h|h) <;> [omega; (rcases htb_hdr with h1|h1 <;> omega); omega]),
          show rdW m7 a = rdW qt a by simp [rdW, MachineState.getMem, hmm7_qt],
          hmemqt a (by omega) (by simp only [InRange, MulsHdr, hL24] at htb_hdr ⊢; rintro (h|h|h|h|h|h) <;> first | omega | (rcases htb_hdr with h1|h1 <;> omega)),
          hmem_t2_s a (by omega) (by simp only [InRange, hL24] at htb_hdr ⊢; rintro (h|h) <;> [omega; rcases htb_hdr with h1|h1 <;> omega])]
    have hTA_a7 : getS a7 tb (2 * L) = vr ^ 2 := by
      rw [show getS a7 tb (2 * L) = getS sq tb (2 * L) from
            getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma7_sq], hsq_val]
    have hqf_nn' : 0 ≤ getS s (tb + 22 * (8 * L)) (2 * L) + vr ^ 2 := add_nonneg hnn (sq_nonneg vr)
    have hqf_ub' : getS s (tb + 22 * (8 * L)) (2 * L) + vr ^ 2 ≤ ((r + 1 : Nat) : Int) * 2 ^ 180 := by
      push_cast; linarith
    have hQF_ad : getS ad (tb + 22 * (8 * L)) (2 * L) = getS s (tb + 22 * (8 * L)) (2 * L) + vr ^ 2 := by
      have hlt767 : ((r + 1 : Nat) : Int) * 2 ^ 180 < 2 ^ (64 * (2 * L) - 1) := by
        have h1 : ((r + 1 : Nat) : Int) * 2 ^ 180 ≤ 32 * 2 ^ 180 := mul_le_mul_of_nonneg_right (by omega) (by positivity)
        have h2 : (32 : Int) * 2 ^ 180 = 2 ^ 185 := by rw [show (32 : Int) = 2 ^ 5 by norm_num, ← pow_add]
        have h3 : (2 : Int) ^ 185 < 2 ^ (64 * (2 * L) - 1) := by rw [hL24]; exact pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
        linarith
      have hpos767 : (0 : Int) ≤ 2 ^ (64 * (2 * L) - 1) := by positivity
      have hres := getS_add_of_getU (by omega : 0 < 2 * L) hUad
        (by rw [hQF_a7, hTA_a7]; linarith)
        (by rw [hQF_a7, hTA_a7]; linarith)
      rwa [hQF_a7, hTA_a7] at hres
    -- 1825..1828: r := r + 1; j 1760
    have h120_ad : rdW ad (sb + 120) = BitVec.ofNat 64 r := by
      let a := sb + 120
      change rdW ad a = _
      rw [hmemad.rdW_eq (by omega) (htb_hdr.elim (fun h => Or.inr (by simp only [hL24] at h ⊢; omega)) (fun h => Or.inl (by omega))),
          show rdW a7 a = rdW sq a by simp [rdW, MachineState.getMem, hma7_sq],
          hmemsq a (by omega) (by simp only [InRange, MulsHdr, hL24] at htb_hdr ⊢; rintro (h|h|h) <;> [rcases htb_hdr with h1|h1 <;> omega; omega; rcases htb_hdr with h1|h1 <;> omega]),
          show rdW m7 a = rdW qt a by simp [rdW, MachineState.getMem, hmm7_qt],
          hmemqt a (by omega) (by simp only [InRange, MulsHdr, hL24] at htb_hdr ⊢; rintro (h|h|h|h|h|h) <;> first | (rcases htb_hdr with h1|h1 <;> omega) | omega),
          hmem_t2_s a (by omega) (by simp only [InRange, hL24] at htb_hdr ⊢; rintro (h|h) <;> [rcases htb_hdr with h1|h1 <;> omega; omega]), h120]
    obtain ⟨c1, rc1, hpcc1, hmc1, hx5_c1, hrc1⟩ := step_ld_ex (regions := regions) (s := ad) (idx := 1825) (addr := sb + 120) (by omega) hpcad dec_1825 (by rw [(hcs_ad .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21, show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (off := 120) (by decide)]) h120r.1 h120r.2.1 h120r.2.2 (by decide)
    obtain ⟨c2, rc2, hpcc2, hmc2, hx5_c2, hrc2⟩ := step_alu_ex (regions := regions) (s := c1) (idx := 1826) (rd := .x5) (val := BitVec.ofNat 64 (r + 1)) (by omega) hpcc1 dec_1826 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_c1, h120_ad, bv64_add_one (by omega)]) (by decide)
    obtain ⟨c3, rc3, hpcc3, hwrc3, hfrc3, hrc3⟩ := step_sd_ex (regions := regions) (s := c2) (idx := 1827) (addr := sb + 120) (by omega) hpcc2 dec_1827 (by rw [(hrc2 .x21 (by decide)).trans ((hrc1 .x21 (by decide)).trans ((hcs_ad .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)), show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (off := 120) (by decide)]) h120w.1 h120w.2.1 h120w.2.2
    obtain ⟨c4, rc4, hpcc4, hmc4, hrc4⟩ := step_j_ex (regions := regions) (s := c3) (idx := 1828) (target := 1760) (by omega) hpcc3 dec_1828 (pc_jal_bwd (off := 2096880) (by decide) (by decide) (by omega) (by decide))
    have hcs_c4 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → c4.getReg reg = s.getReg reg := fun reg hreg h1 => by
      have h5 : reg ≠ .x5 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrc4 reg).trans ((hrc3 reg).trans ((hrc2 reg h5).trans ((hrc1 reg h5).trans (hcs_ad reg hreg h1))))
    have hmem_step : MemExcept s c4 (fun a =>
        InRange a tb (tb + 2 * (8 * L)) ∨
        InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L)) ∨
        InRange a (tb + 13 * (8 * L)) (tb + 14 * (8 * L)) ∨
        InRange a (tb + 22 * (8 * L)) (tb + 24 * (8 * L)) ∨
        InRange a (tb + 40 * (8 * L)) (tb + 41 * (8 * L)) ∨
        MulsHdr sb a ∨ a = sb + 80 ∨ a = sb + 120) :=
      hmem_sq_s.trans ((MemExcept.of_mem_eq hma7_sq _).trans ((MemExcept.of_memOnlyIn hmemad fun a h1 h2 => Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩)))).trans
        (fun a ha hn => by
          rw [show rdW c4 a = rdW c3 a by simp [rdW, MachineState.getMem, hmc4],
              hfrc3 a ha (fun heq => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr heq))))))))]
          simp [rdW, MachineState.getMem, hmc2, hmc1])))
    have hQF_c4 : getS c4 (tb + 22 * (8 * L)) (2 * L) = getS s (tb + 22 * (8 * L)) (2 * L) + vr ^ 2 := by
      rw [show getS c4 (tb + 22 * (8 * L)) (2 * L) = getS ad (tb + 22 * (8 * L)) (2 * L) from getS_congr fun l hl => by
        let a := tb + 22 * (8 * L) + 8 * l
        change rdW c4 a = rdW ad a
        rw [show rdW c4 a = rdW c3 a by simp [rdW, MachineState.getMem, hmc4],
            hfrc3 a (by omega) (by dsimp only [a]; rcases htb_hdr with h|h <;> simp only [hL24] at h ⊢ <;> omega)]
        simp [rdW, MachineState.getMem, hmc2, hmc1], hQF_ad]
    have hacc' : getS c4 (tb + 22 * (8 * L)) (2 * L) =
        ∑ u : Fin k, if u.val < r + 1 then (∑ t : Fin k, readXVec s0 eBase k L t * B t u) ^ 2 else 0 := by
      rw [hQF_c4, hacc]
      have hsplit := (Finset.add_sum_erase Finset.univ
        (fun u : Fin k => if u.val < r + 1 then (∑ t : Fin k, readXVec s0 eBase k L t * B t u) ^ 2 else 0)
        (Finset.mem_univ (⟨r, hr_lt⟩ : Fin k))).symm
      rw [hsplit, ite_eq_left (by simp)]
      have hsplit2 := (Finset.add_sum_erase Finset.univ
        (fun u : Fin k => if u.val < r then (∑ t : Fin k, readXVec s0 eBase k L t * B t u) ^ 2 else 0)
        (Finset.mem_univ (⟨r, hr_lt⟩ : Fin k))).symm
      rw [hsplit2, ite_eq_right (by simp), zero_add, add_comm]; congr 1
      refine Finset.sum_congr rfl fun u hu => ?_
      have hne : u.val ≠ r := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
      have hiff : (u.val < r) ↔ (u.val < r + 1) := by omega
      simp [hiff]
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hfin, hfn, hfb⟩ :=
      ih (r + 1) s0 c4 (by omega) hpcc4
        ((hcs_c4 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
        ((hcs_c4 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
        ((hcs_c4 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs_c4 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
        ((hcs_c4 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs_c4 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
        ((hcs_c4 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hx23)
        ((hcs_c4 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
        (by rw [show rdW c4 (sb + 120) = rdW c3 (sb + 120) by simp [rdW, MachineState.getMem, hmc4], hwrc3, hx5_c2])
        (by funext u v
            have hle := bAddr_le_end_en (bBase := bBase) u.isLt v.isLt
            have hge : bBase ≤ bAddr bBase k u.val v.val := Nat.le_add_right _ _
            let a := bAddr bBase k u.val v.val
            change (rdW c4 a).toInt = _
            rw [hmem_step a (by omega) (by simp only [InRange, MulsHdr, hL24] at hb_tb hb_hdr ⊢; rintro (h|h|h|h|h|h|h|h) <;> first | (rcases hb_tb with h1|h1 <;> omega) | (rcases hb_hdr with h1|h1 <;> omega))]
            exact congrFun (congrFun hB u) v)
        (by funext u
            have hle := eAddr_le_end (eBase := eBase) (L := L) (show 0 * k + u.val < 5 * k + 1 by omega)
            have hge := eAddr_ge eBase k L 0 u.val
            unfold readXVec
            rw [show readE c4 eBase k L 0 u.val = readE s eBase k L 0 u.val from getS_congr fun l hl =>
              hmem_step _ (by omega) (by simp only [InRange, MulsHdr, hL24] at he_tb he_hdr hle hge ⊢; rintro (h|h|h|h|h|h|h|h) <;> first | (rcases he_tb with h1|h1 <;> omega) | (rcases he_hdr with h1|h1 <;> omega))]
            exact congrFun hxvec u)
        hxbnd hacc' (by rw [hQF_c4]; exact hqf_nn') (by rw [hQF_c4]; exact hqf_ub')
    have r_pre_bz := (GuardedRunsLe.of_exact ((((((r1.thenDo r2).thenDo rz1).thenDo rz2).thenDo rz3).thenDo rz4).thenDo rz5)).thenDo rbz
    have r_pre_qt := (r_pre_bz.thenDo (GuardedRunsLe.of_exact (rt1.thenDo rt2))).thenDo rqt
    have r_pre_sq := (r_pre_qt.thenDo (GuardedRunsLe.of_exact ((((((rm1.thenDo rm2).thenDo rm3).thenDo rm4).thenDo rm5).thenDo rm6).thenDo rm7))).thenDo rsq
    have r_step := ((r_pre_sq.thenDo (GuardedRunsLe.of_exact ((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7))).thenDo rad).thenDo (GuardedRunsLe.of_exact (((rc1.thenDo rc2).thenDo rc3).thenDo rc4))
    have hc_qfr : cEnQfrStep k L = 45 + (3 + 8 * L) + (2 + k * cEnQftStep L) + (120 + 64 * L + L * (13 + 21 * L)) + (4 + 15 * (2 * L)) := rfl
    refine ⟨sf, (r_step.thenDo rf).mono (by rw [Nat.add_mul, one_mul, hc_qfr]; omega) (by simp only [instructionCycles]; rw [Nat.add_mul, one_mul, hc_qfr]; omega),
      hpcf, fun reg hreg h1 => (hregf reg hreg h1).trans (hcs_c4 reg hreg h1), hmem_step.trans hmemf, hfin, hfn, hfb⟩

/-- Copy `x[0..k-1]` to `best_x[0..k-1]` loop `en_cpb` (1862..1879, exits at 1534). -/
theorem en_cpb_loop {regions : MemoryRegions} {eBase k L sb : Nat}
    (he : BufOk regions eBase ((5 * k + 1) * L) true)
    (hhdr : HdrOk regions sb) (hLpos : 0 < L) (hL : L < 2 ^ 50) (hk : k ≤ 28)
    (he_hdr : eBase + (5 * k + 1) * (8 * L) ≤ sb ∨ sb + 256 ≤ eBase) :
    ∀ (rem t : Nat) (s0 s : State),
      t + rem = k →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 1862) →
      s.getReg .x8 = BitVec.ofNat 64 k →
      s.getReg .x9 = BitVec.ofNat 64 L →
      s.getReg .x18 = BitVec.ofNat 64 (8 * L) →
      s.getReg .x21 = BitVec.ofNat 64 sb →
      s.getReg .x23 = BitVec.ofNat 64 eBase →
      rdW s (sb + 120) = BitVec.ofNat 64 t →
      readXVec s eBase k L = readXVec s0 eBase k L →
      (∀ u, u < t → readE s eBase k L 1 u = readE s0 eBase k L 0 u) →
      ∃ sf : State,
        GuardedRunsLe regions s sf (2 + rem * (26 + 10 * L)) (2 + rem * (26 + 10 * L)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1534) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (fun a => InRange a (eAddr eBase k L 1 0) (eAddr eBase k L 1 k) ∨ a = sb + 120) ∧
        readBestVec sf eBase k L = readXVec s0 eBase k L := by
  have hh_lt := hhdr.lt_pow64
  have h120r := hhdr.toRead.word (show 15 < 32 by decide)
  have h120w := hhdr.word (show 15 < 32 by decide)
  have hhe : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by
    have h := he.lt_pow64; rwa [show 8 * ((5 * k + 1) * L) = (5 * k + 1) * (8 * L) by ring] at h
  intro rem
  induction rem with
  | zero =>
    intro t s0 s hsum hpc hx8 _ _ hx21 _ h120 _ hinv
    have ht : t = k := by omega
    subst t
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1862) (addr := sb + 120) (by omega) hpc dec_1862 (by rw [hx21, show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (off := 120) (by decide)]) h120r.1 h120r.2.1 h120r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 1863) (target := 1534) (by omega) hpc1 dec_1863 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h120, (hr1 .x8 (by decide)).trans hx8, bv64_bge_true_of_ge le_rfl (by omega)]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc1]
          rw [show (6876 : BitVec 13) = BitVec.ofNat 13 6876 from rfl]
          exact congrArg s1.setPC (pc_branch_bwd (idx := 1863) (target := 1534) (off := 6876) (by decide) (by decide) (by omega) (by decide)))
    have hms : s2.mem = s.mem := hm2.trans hm1
    refine ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by omega) (by omega), hpc2,
      fun r hr h1 => (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)),
      MemExcept.of_mem_eq hms _, by
        funext u; unfold readBestVec readXVec readE
        rw [show getS s2 (eAddr eBase k L 1 u.val) L = getS s (eAddr eBase k L 1 u.val) L from
              getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hms]]; exact hinv u.val u.isLt⟩
  | succ rem ih =>
    intro t s0 s hsum hpc hx8 hx9 hx18 hx21 hx23 h120 hxvec hinv
    have ht_lt : t < k := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1862) (addr := sb + 120) (by omega) hpc dec_1862 (by rw [hx21, show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (off := 120) (by decide)]) h120r.1 h120r.2.1 h120r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 1863) (target := 1864) (by omega) hpc1 dec_1863 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h120, (hr1 .x8 (by decide)).trans hx8, bv64_bge_false_of_lt ht_lt (by omega)]
          simp only [not_true_eq_false, ite_false, hpc1]; exact congrArg s1.setPC (pc_add4 1863))
    have hcs2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s2.getReg r = s.getReg r := fun r hr h1 =>
      (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))
    have hx5_s2 : s2.getReg .x5 = BitVec.ofNat 64 t := (hr2 .x5).trans (hx5_1.trans h120)
    -- 1864..1868: x10 = eAddr 1 t
    obtain ⟨a1, ra1, hpca1, hma1, hx28_a1, hra1⟩ := step_alu_ex (regions := regions) (s := s2) (idx := 1864) (rd := .x28) (val := 1#64) (by omega) hpc2 dec_1864 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
    obtain ⟨a2, ra2, hpca2, hma2, hx28_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 1865) (rd := .x28) (val := BitVec.ofNat 64 1 * BitVec.ofNat 64 k) (by omega) hpca1 dec_1865 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a1, (hra1 .x8 (by decide)).trans ((hcs2 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)]) (by decide)
    obtain ⟨a3, ra3, hpca3, hma3, hx28_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 1866) (rd := .x28) (val := BitVec.ofNat 64 1 * BitVec.ofNat 64 k + BitVec.ofNat 64 t) (by omega) hpca2 dec_1866 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a2, (hra2 .x5 (by decide)).trans ((hra1 .x5 (by decide)).trans hx5_s2)]) (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx28_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 1867) (rd := .x28) (val := (BitVec.ofNat 64 1 * BitVec.ofNat 64 k + BitVec.ofNat 64 t) * BitVec.ofNat 64 (8 * L)) (by omega) hpca3 dec_1867 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a3, (hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans ((hcs2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)))]) (by decide)
    obtain ⟨a5, ra5, hpca5, hma5, hx10_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 1868) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 1 t)) (by omega) hpca4 dec_1868 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra4 .x23 (by decide)).trans ((hra3 .x23 (by decide)).trans ((hra2 .x23 (by decide)).trans ((hra1 .x23 (by decide)).trans ((hcs2 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hx23)))), hx28_a4, bv64_eAddr_eq]) (by decide)
    have hcs_a5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a5.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x10 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hra5 r hn.1).trans ((hra4 r hn.2).trans ((hra3 r hn.2).trans ((hra2 r hn.2).trans ((hra1 r hn.2).trans (hcs2 r hr h1)))))
    have hx5_a5 : a5.getReg .x5 = BitVec.ofNat 64 t :=
      (hra5 .x5 (by decide)).trans ((hra4 .x5 (by decide)).trans ((hra3 .x5 (by decide)).trans ((hra2 .x5 (by decide)).trans ((hra1 .x5 (by decide)).trans hx5_s2))))
    -- 1869..1875: x11 = eAddr 0 t; bi_copy
    obtain ⟨b1, rb1, hpcb1, hmb1, hx29_b1, hrb1⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 1869) (rd := .x29) (val := 0#64) (by omega) hpca5 dec_1869 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨b2, rb2, hpcb2, hmb2, hx29_b2, hrb2⟩ := step_alu_ex (regions := regions) (s := b1) (idx := 1870) (rd := .x29) (val := BitVec.ofNat 64 0 * BitVec.ofNat 64 k) (by omega) hpcb1 dec_1870 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx29_b1, (hrb1 .x8 (by decide)).trans ((hcs_a5 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)]) (by decide)
    obtain ⟨b3, rb3, hpcb3, hmb3, hx29_b3, hrb3⟩ := step_alu_ex (regions := regions) (s := b2) (idx := 1871) (rd := .x29) (val := BitVec.ofNat 64 0 * BitVec.ofNat 64 k + BitVec.ofNat 64 t) (by omega) hpcb2 dec_1871 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx29_b2, (hrb2 .x5 (by decide)).trans ((hrb1 .x5 (by decide)).trans hx5_a5)]) (by decide)
    obtain ⟨b4, rb4, hpcb4, hmb4, hx29_b4, hrb4⟩ := step_alu_ex (regions := regions) (s := b3) (idx := 1872) (rd := .x29) (val := (BitVec.ofNat 64 0 * BitVec.ofNat 64 k + BitVec.ofNat 64 t) * BitVec.ofNat 64 (8 * L)) (by omega) hpcb3 dec_1872 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx29_b3, (hrb3 .x18 (by decide)).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans ((hcs_a5 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)))]) (by decide)
    obtain ⟨b5, rb5, hpcb5, hmb5, hx11_b5, hrb5⟩ := step_alu_ex (regions := regions) (s := b4) (idx := 1873) (rd := .x11) (val := BitVec.ofNat 64 (eAddr eBase k L 0 t)) (by omega) hpcb4 dec_1873 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb4 .x23 (by decide)).trans ((hrb3 .x23 (by decide)).trans ((hrb2 .x23 (by decide)).trans ((hrb1 .x23 (by decide)).trans ((hcs_a5 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hx23)))), hx29_b4, bv64_eAddr_eq]) (by decide)
    obtain ⟨b6, rb6, hpcb6, hmb6, hx12_b6, hrb6⟩ := step_alu_ex (regions := regions) (s := b5) (idx := 1874) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcb5 dec_1874 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb5 .x9 (by decide)).trans ((hrb4 .x9 (by decide)).trans ((hrb3 .x9 (by decide)).trans ((hrb2 .x9 (by decide)).trans ((hrb1 .x9 (by decide)).trans ((hcs_a5 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨b7, rb7, hpcb7, hmb7, hx1_b7, hrb7⟩ := step_jal_ex (regions := regions) (s := b6) (idx := 1875) (target := lbl_bi_copy) (by omega) hpcb6 dec_1875 (pc_jal_bwd (off := 2090048) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
    have hmb7_s : b7.mem = s.mem := hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans (hm2.trans hm1))))))))))))
    obtain ⟨cp, rcp, hpccp, hregcp, hmemcp, _, hScp⟩ :=
      run_bi_copy (eAddr_buf he (show 1 * k + t < 5 * k + 1 by omega)) (eAddr_buf he (show 0 * k + t < 5 * k + 1 by omega)).toRead
        (Or.inr (eAddr_disj_eAddr (show 1 * k + t ≠ 0 * k + t by omega))) (by omega) (by omega) hpcb7 hx1_b7
        ((hrb7 .x10 (by decide)).trans ((hrb6 .x10 (by decide)).trans ((hrb5 .x10 (by decide)).trans ((hrb4 .x10 (by decide)).trans ((hrb3 .x10 (by decide)).trans ((hrb2 .x10 (by decide)).trans ((hrb1 .x10 (by decide)).trans hx10_a5)))))))
        ((hrb7 .x11 (by decide)).trans ((hrb6 .x11 (by decide)).trans hx11_b5))
        ((hrb7 .x12 (by decide)).trans hx12_b6)
    have hcs_cp : ∀ r, IsCalleeSaved r → r ≠ .x1 → cp.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregcp r hn.1).trans ((hrb7 r h1).trans ((hrb6 r hn.2.2.1).trans ((hrb5 r hn.2.1).trans ((hrb4 r hn.2.2.2).trans ((hrb3 r hn.2.2.2).trans ((hrb2 r hn.2.2.2).trans ((hrb1 r hn.2.2.2).trans (hcs_a5 r hr h1))))))))
    -- 1876..1879: t := t + 1; j 1862
    have h120_cp : rdW cp (sb + 120) = BitVec.ofNat 64 t := by
      have hdisj := eAddr_disj_hdr he_hdr (show 1 * k + t < 5 * k + 1 by omega)
      rw [hmemcp.rdW_eq (by omega) (hdisj.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))]
      simpa [rdW, MachineState.getMem, hmb7_s] using h120
    obtain ⟨c1, rc1, hpcc1, hmc1, hx5_c1, hrc1⟩ := step_ld_ex (regions := regions) (s := cp) (idx := 1876) (addr := sb + 120) (by omega) hpccp dec_1876 (by rw [(hcs_cp .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21, show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (off := 120) (by decide)]) h120r.1 h120r.2.1 h120r.2.2 (by decide)
    obtain ⟨c2, rc2, hpcc2, hmc2, hx5_c2, hrc2⟩ := step_alu_ex (regions := regions) (s := c1) (idx := 1877) (rd := .x5) (val := BitVec.ofNat 64 (t + 1)) (by omega) hpcc1 dec_1877 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_c1, h120_cp, bv64_add_one (by omega)]) (by decide)
    obtain ⟨c3, rc3, hpcc3, hwrc3, hfrc3, hrc3⟩ := step_sd_ex (regions := regions) (s := c2) (idx := 1878) (addr := sb + 120) (by omega) hpcc2 dec_1878 (by rw [(hrc2 .x21 (by decide)).trans ((hrc1 .x21 (by decide)).trans ((hcs_cp .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)), show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (off := 120) (by decide)]) h120w.1 h120w.2.1 h120w.2.2
    obtain ⟨c4, rc4, hpcc4, hmc4, hrc4⟩ := step_j_ex (regions := regions) (s := c3) (idx := 1879) (target := 1862) (by omega) hpcc3 dec_1879 (pc_jal_bwd (off := 2097084) (by decide) (by decide) (by omega) (by decide))
    have hcs_c4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → c4.getReg r = s.getReg r := fun r hr h1 => by
      have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrc4 r).trans ((hrc3 r).trans ((hrc2 r h5).trans ((hrc1 r h5).trans (hcs_cp r hr h1))))
    have hmem_step : MemExcept s c4 (fun a => InRange a (eAddr eBase k L 1 0) (eAddr eBase k L 1 k) ∨ a = sb + 120) := by
      have hge1 : eAddr eBase k L 1 0 ≤ eAddr eBase k L 1 t := by
        unfold eAddr; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      have hle1 : eAddr eBase k L 1 t + 8 * L ≤ eAddr eBase k L 1 k := by
        have := Nat.mul_le_mul_right (8 * L) (show 1 * k + t + 1 ≤ 1 * k + k by omega); unfold eAddr; linarith
      exact ((MemExcept.of_mem_eq hmb7_s _).trans (MemExcept.of_memOnlyIn hmemcp fun a h1 h2 => Or.inl ⟨hge1.trans h1, h2.trans_le hle1⟩)).trans
        (fun a ha hn => by
          rw [show rdW c4 a = rdW c3 a by simp [rdW, MachineState.getMem, hmc4], hfrc3 a ha (fun heq => hn (Or.inr heq))]
          simp [rdW, MachineState.getMem, hmc2, hmc1])
    have hx_c4 : readXVec c4 eBase k L = readXVec s0 eBase k L := by
      funext u
      have hle := eAddr_le_end (eBase := eBase) (L := L) (show 0 * k + u.val < 5 * k + 1 by omega)
      have hdisj_h := eAddr_disj_hdr he_hdr (show 0 * k + u.val < 5 * k + 1 by omega)
      have hlt1 : eAddr eBase k L 0 u.val + 8 * L ≤ eAddr eBase k L 1 0 := by
        have := Nat.mul_le_mul_right (8 * L) (show 0 * k + u.val + 1 ≤ 1 * k + 0 by omega); unfold eAddr; linarith
      unfold readXVec
      rw [show readE c4 eBase k L 0 u.val = readE s eBase k L 0 u.val from getS_congr fun l hl =>
        hmem_step _ (by omega) (by simp only [InRange]; rintro (h|h) <;> omega)]
      exact congrFun hxvec u
    have hinv' : ∀ u, u < t + 1 → readE c4 eBase k L 1 u = readE s0 eBase k L 0 u := fun u hu => by
      have hle := eAddr_le_end (eBase := eBase) (L := L) (show 1 * k + u < 5 * k + 1 by omega)
      have hdisj_h := eAddr_disj_hdr he_hdr (show 1 * k + u < 5 * k + 1 by omega)
      have hc4_cp : readE c4 eBase k L 1 u = readE cp eBase k L 1 u := getS_congr fun l hl => by
        let a := eAddr eBase k L 1 u + 8 * l
        change rdW c4 a = rdW cp a
        rw [show rdW c4 a = rdW c3 a by simp [rdW, MachineState.getMem, hmc4], hfrc3 a (by omega) (by omega)]
        simp [rdW, MachineState.getMem, hmc2, hmc1]
      rw [hc4_cp]
      by_cases hut : u = t
      · subst u; unfold readE
        rw [hScp, show getS b7 (eAddr eBase k L 0 t) L = getS s (eAddr eBase k L 0 t) L from
              getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmb7_s]]
        exact congrFun hxvec ⟨t, ht_lt⟩
      · unfold readE
        rw [hmemcp.getS_eq (by omega) (eAddr_disj_eAddr (show 1 * k + u ≠ 1 * k + t by omega)),
            show getS b7 (eAddr eBase k L 1 u) L = getS s (eAddr eBase k L 1 u) L from
              getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmb7_s]]
        exact hinv u (by omega)
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hfin⟩ :=
      ih (t + 1) s0 c4 (by omega) hpcc4
        ((hcs_c4 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
        ((hcs_c4 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
        ((hcs_c4 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs_c4 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs_c4 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hx23)
        (by rw [show rdW c4 (sb + 120) = rdW c3 (sb + 120) by simp [rdW, MachineState.getMem, hmc4], hwrc3, hx5_c2])
        hx_c4 hinv'
    have r_pre_cp := (GuardedRunsLe.of_exact (((((((((((((r1.thenDo r2).thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo rb1).thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7)).thenDo rcp
    have r_step := r_pre_cp.thenDo (GuardedRunsLe.of_exact (((rc1.thenDo rc2).thenDo rc3).thenDo rc4))
    refine ⟨sf, (r_step.thenDo rf).mono (by rw [Nat.add_mul, one_mul]; omega) (by simp only [instructionCycles]; rw [Nat.add_mul, one_mul]; omega),
      hpcf, fun r hr h1 => (hregf r hr h1).trans (hcs_c4 r hr h1), hmem_step.trans hmemf, hfin⟩

def cEnLeaf (k L : Nat) : Nat :=
  80 + (2 + k * (22 + 8 * L)) + (3 + 8 * (2 * L)) + (2 + k * cEnQfrStep k L) +
    2 * (4 + 10 * L) + (3 + 8 * L) + (14 + 10 * (2 * L)) + (2 + k * (26 + 10 * L))

/-- Full leaf evaluator `en_leaf` (1737..1879, exits at 1534). -/
theorem en_leaf_block {regions : MemoryRegions} {bBase eBase k L sb tb : Nat}
    {B : Fin k → Fin k → Int} {bestSq : Int}
    (hb : BufOk regions bBase (k * k) false)
    (he : BufOk regions eBase ((5 * k + 1) * L) true)
    (h_ta : BufOk regions tb (2 * L) true)
    (h_tb : BufOk regions (tb + 2 * (8 * L)) (2 * L) true)
    (h_sa : BufOk regions (tb + 9 * (8 * L)) L true)
    (h_sb : BufOk regions (tb + 10 * (8 * L)) L true)
    (h_sd : BufOk regions (tb + 13 * (8 * L)) L true)
    (h_best : BufOk regions (tb + 16 * (8 * L)) L true)
    (h_qf : BufOk regions (tb + 22 * (8 * L)) (2 * L) true)
    (h_bars : BufOk regions (tb + 40 * (8 * L)) L true)
    (hhdr : HdrOk regions sb)
    (hL24 : L = 24) (hk28 : k ≤ 28)
    (hb_tb : bBase + 8 * (k * k) ≤ tb ∨ tb + 48 * (8 * L) ≤ bBase)
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 256 ≤ bBase)
    (he_tb : eBase + (5 * k + 1) * (8 * L) ≤ tb ∨ tb + 48 * (8 * L) ≤ eBase)
    (he_hdr : eBase + (5 * k + 1) * (8 * L) ≤ sb ∨ sb + 256 ≤ eBase)
    (htb_hdr : tb + 48 * (8 * L) ≤ sb ∨ sb + 256 ≤ tb)
    (hB_bnd : ∀ t r (ht : t < k) (hr : r < k), |B ⟨t, ht⟩ ⟨r, hr⟩| < 2 ^ 28)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1737))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 bBase)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 eBase)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (8 * k))
    (hB : readB s bBase k = B)
    (hxbnd : ∀ u : Fin k, |readXVec s eBase k L u| ≤ 2 ^ 57)
    (hbest_val : getS s (tb + 16 * (8 * L)) L = bestSq)
    (hbest_pos : 0 < bestSq) (hbest_ub : bestSq ≤ 2 ^ 51) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (cEnLeaf k L) (cEnLeaf k L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1534) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (fun a =>
        InRange a (eAddr eBase k L 1 0) (eAddr eBase k L 1 k) ∨
        EnumTmp L tb a ∨ MulsHdr sb a ∨ a = sb + 80 ∨ a = sb + 120) ∧
      (if readXVec s eBase k L ≠ 0 ∧ qform (gramMat B) (readXVec s eBase k L) < bestSq then
          getS sf (tb + 16 * (8 * L)) L = qform (gramMat B) (readXVec s eBase k L) ∧
          readBestVec sf eBase k L = readXVec s eBase k L
       else
          getS sf (tb + 16 * (8 * L)) L = bestSq ∧
          readBestVec sf eBase k L = readBestVec s eBase k L) := by
  have hh_lt := hhdr.lt_pow64
  have h120w := hhdr.word (show 15 < 32 by decide)
  have hLpos : 0 < L := by omega
  have hhb : bBase + 8 * (k * k) ≤ 2 ^ 64 := hb.lt_pow64
  have hhe : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by
    have h := he.lt_pow64; rwa [show 8 * ((5 * k + 1) * L) = (5 * k + 1) * (8 * L) by ring] at h
  have hbest_lt := h_best.lt_pow64
  have hqf_lt := h_qf.lt_pow64
  have htb_lt := h_tb.lt_pow64
  -- 1737..1738: sb + 120 := 0
  obtain ⟨p1, rp1, hpcp1, hmp1, hx5_p1, hrp1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 1737) (rd := .x5) (val := 0#64) (by omega) hpc dec_1737 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨p2, rp2, hpcp2, hwrp2, hfrp2, hrp2⟩ := step_sd_ex (regions := regions) (s := p1) (idx := 1738) (addr := sb + 120) (by omega) hpcp1 dec_1738 (by rw [(hrp1 .x21 (by decide)).trans hx21, show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (off := 120) (by decide)]) h120w.1 h120w.2.1 h120w.2.2
  have hcs_p2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → p2.getReg r = s.getReg r := fun r hr h1 =>
    (hrp2 r).trans (hrp1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))
  have hmem_p2 : MemExcept s p2 (fun a => a = sb + 120) := fun a ha hn => by
    rw [hfrp2 a ha hn]; simp [rdW, MachineState.getMem, hmp1]
  have hxvec_p2 : readXVec p2 eBase k L = readXVec s eBase k L := by
    funext u
    have hle := eAddr_le_end (eBase := eBase) (L := L) (show 0 * k + u.val < 5 * k + 1 by omega)
    have hdisj := eAddr_disj_hdr he_hdr (show 0 * k + u.val < 5 * k + 1 by omega)
    exact getS_congr fun l hl => hmem_p2 _ (by omega) (by omega)
  -- 1739..1752: en_nz_loop
  obtain ⟨nz, isZero, rnz, hpcnz, hregnz, hmemnz, hnz_iff⟩ :=
    en_nz_loop he.toRead hhdr hLpos (by omega) hk28 he_hdr k 0 p2 (by omega) hpcp2
      ((hcs_p2 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
      ((hcs_p2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
      ((hcs_p2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
      ((hcs_p2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
      ((hcs_p2 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hx23)
      (by rw [hwrp2, hx5_p1]) (fun _ hu => by omega)
  have hcs_nz : ∀ r, IsCalleeSaved r → r ≠ .x1 → nz.getReg r = s.getReg r := fun r hr h1 =>
    (hregnz r hr h1).trans (hcs_p2 r hr h1)
  have hmem_nz_s : MemExcept s nz (fun a => a = sb + 120) := hmem_p2.trans hmemnz
  have r_pre_nz := (GuardedRunsLe.of_exact (rp1.thenDo rp2)).thenDo rnz
  cases isZero with
  | true =>
    have hx0 : readXVec s eBase k L = 0 := by rw [← hxvec_p2]; exact hnz_iff.mp rfl
    refine ⟨nz, r_pre_nz.mono (by unfold cEnLeaf; omega) (by simp only [instructionCycles]; unfold cEnLeaf; omega),
      by simpa using hpcnz, hcs_nz,
      hmem_nz_s.mono fun a ha => Or.inr (Or.inr (Or.inr (Or.inr ha))),
      by simp only [hx0, ne_eq, not_true_eq_false, false_and, ite_false]
         refine ⟨?_, ?_⟩
         · rw [show getS nz (tb + 16 * (8 * L)) L = getS s (tb + 16 * (8 * L)) L from
                 getS_congr fun l hl => hmem_nz_s _ (by omega) (by rcases htb_hdr with h|h <;> simp only [hL24] at h ⊢ <;> omega), hbest_val]
         · funext u
           have hle := eAddr_le_end (eBase := eBase) (L := L) (show 1 * k + u.val < 5 * k + 1 by omega)
           have hdisj := eAddr_disj_hdr he_hdr (show 1 * k + u.val < 5 * k + 1 by omega)
           exact getS_congr fun l hl => hmem_nz_s _ (by omega) (by omega)⟩
  | false =>
    have hx_ne : readXVec s eBase k L ≠ 0 := by
      intro h0; rw [← hxvec_p2] at h0; exact Bool.false_ne_true (hnz_iff.mpr h0)
    have hpcnz' : nz.pc = BitVec.ofNat 64 (4096 + 4 * 1753) := by simpa using hpcnz
    -- 1753..1757: bi_zero(T_QF, 2*L)
    obtain ⟨z1, rz1, hpcz1, hmz1, hx10_z1, hrz1⟩ := step_alu_ex (regions := regions) (s := nz) (idx := 1753) (rd := .x10) (val := 22#64) (by omega) hpcnz' dec_1753 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨z2, rz2, hpcz2, hmz2, hx10_z2, hrz2⟩ := step_alu_ex (regions := regions) (s := z1) (idx := 1754) (rd := .x10) (val := BitVec.ofNat 64 (22 * (8 * L))) (by omega) hpcz1 dec_1754 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_z1, (hrz1 .x18 (by decide)).trans ((hcs_nz .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (22#64 : BitVec 64) = BitVec.ofNat 64 22 from rfl, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨z3, rz3, hpcz3, hmz3, hx10_z3, hrz3⟩ := step_alu_ex (regions := regions) (s := z2) (idx := 1755) (rd := .x10) (val := BitVec.ofNat 64 (tb + 22 * (8 * L))) (by omega) hpcz2 dec_1755 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrz2 .x22 (by decide)).trans ((hrz1 .x22 (by decide)).trans ((hcs_nz .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_z2, bv64_add]) (by decide)
    obtain ⟨z4, rz4, hpcz4, hmz4, hx11_z4, hrz4⟩ := step_alu_ex (regions := regions) (s := z3) (idx := 1756) (rd := .x11) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpcz3 dec_1756 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrz3 .x9 (by decide)).trans ((hrz2 .x9 (by decide)).trans ((hrz1 .x9 (by decide)).trans ((hcs_nz .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9))), bv64_slli1_en (by omega)]) (by decide)
    obtain ⟨z5, rz5, hpcz5, hmz5, hx1_z5, hrz5⟩ := step_jal_ex (regions := regions) (s := z4) (idx := 1757) (target := lbl_bi_zero) (by omega) hpcz4 dec_1757 (pc_jal_bwd (off := 2090488) (by decide) (by decide) (by omega) (by simp [lbl_bi_zero])) (by decide)
    have hmz5_nz : z5.mem = nz.mem := hmz5.trans (hmz4.trans (hmz3.trans (hmz2.trans hmz1)))
    obtain ⟨qz, rqz, hpcqz, hregqz, hmemqz, hUqz⟩ :=
      run_bi_zero h_qf (by omega) (by omega) hpcz5 hx1_z5
        ((hrz5 .x10 (by decide)).trans ((hrz4 .x10 (by decide)).trans hx10_z3))
        ((hrz5 .x11 (by decide)).trans hx11_z4)
    have hcs_qz : ∀ r, IsCalleeSaved r → r ≠ .x1 → qz.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregqz r hn.1).trans ((hrz5 r h1).trans ((hrz4 r hn.2.2).trans ((hrz3 r hn.2.1).trans ((hrz2 r hn.2.1).trans ((hrz1 r hn.2.1).trans (hcs_nz r hr h1))))))
    -- 1758..1759: sb + 120 := 0
    obtain ⟨q1, rq1, hpcq1, hmq1, hx5_q1, hrq1⟩ := step_alu_ex (regions := regions) (s := qz) (idx := 1758) (rd := .x5) (val := 0#64) (by omega) hpcqz dec_1758 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨q2, rq2, hpcq2, hwrq2, hfrq2, hrq2⟩ := step_sd_ex (regions := regions) (s := q1) (idx := 1759) (addr := sb + 120) (by omega) hpcq1 dec_1759 (by rw [(hrq1 .x21 (by decide)).trans ((hcs_qz .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21), show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (off := 120) (by decide)]) h120w.1 h120w.2.1 h120w.2.2
    have hcs_q2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → q2.getReg r = s.getReg r := fun r hr h1 =>
      (hrq2 r).trans ((hrq1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans (hcs_qz r hr h1))
    have hmem_q2_s : MemExcept s q2 (fun a => InRange a (tb + 22 * (8 * L)) (tb + 24 * (8 * L)) ∨ a = sb + 120) :=
      (hmem_nz_s.mono fun _ h => Or.inr h).trans
        (((MemExcept.of_mem_eq hmz5_nz _).trans (MemExcept.of_memOnlyIn hmemqz fun a h1 h2 => Or.inl ⟨h1, by omega⟩)).trans
          (fun a ha hn => by rw [hfrq2 a ha (fun heq => hn (Or.inr heq))]; simp [rdW, MachineState.getMem, hmq1]))
    have hQF_q2 : getS q2 (tb + 22 * (8 * L)) (2 * L) = 0 := by
      have hu : getU q2 (tb + 22 * (8 * L)) (2 * L) = 0 := by
        rw [show getU q2 (tb + 22 * (8 * L)) (2 * L) = getU qz (tb + 22 * (8 * L)) (2 * L) from getU_congr fun l hl => by
          let a := tb + 22 * (8 * L) + 8 * l
          change rdW q2 a = rdW qz a
          rw [hfrq2 a (by omega) (by dsimp only [a]; rcases htb_hdr with h|h <;> simp only [hL24] at h ⊢ <;> omega)]
          simp [rdW, MachineState.getMem, hmq1], hUqz]
      unfold getS; dsimp only; rw [hu]; simp
    -- 1760..1828: en_qfr_loop -> T_QF = qform (gramMat B) x
    obtain ⟨qr, rqr, hpcqr, hregqr, hmemqr, hQF_qr, hQF_nn, hQF_ub⟩ :=
      en_qfr_loop (B := B) hb he.toRead h_ta h_sa h_sb h_sd h_qf h_bars hhdr hL24 hk28 hb_tb hb_hdr he_tb he_hdr htb_hdr hB_bnd
        k 0 s q2 (by omega) hpcq2
        ((hcs_q2 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
        ((hcs_q2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
        ((hcs_q2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
        ((hcs_q2 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19)
        ((hcs_q2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
        ((hcs_q2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)
        ((hcs_q2 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hx23)
        ((hcs_q2 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27)
        (by rw [hwrq2, hx5_q1])
        (by funext u v
            have hle := bAddr_le_end_en (bBase := bBase) u.isLt v.isLt
            have hge : bBase ≤ bAddr bBase k u.val v.val := Nat.le_add_right _ _
            let a := bAddr bBase k u.val v.val
            change (rdW q2 a).toInt = _
            rw [hmem_q2_s a (by omega) (by simp only [InRange, hL24] at hb_tb hb_hdr ⊢; rintro (h|h) <;> [rcases hb_tb with h1|h1 <;> omega; rcases hb_hdr with h1|h1 <;> omega])]
            exact congrFun (congrFun hB u) v)
        (by funext u
            have hle := eAddr_le_end (eBase := eBase) (L := L) (show 0 * k + u.val < 5 * k + 1 by omega)
            have hge := eAddr_ge eBase k L 0 u.val
            exact getS_congr fun l hl => hmem_q2_s _ (by omega) (by simp only [InRange, hL24] at he_tb he_hdr hle hge ⊢; rintro (h|h) <;> [rcases he_tb with h1|h1 <;> omega; rcases he_hdr with h1|h1 <;> omega]))
        hxbnd (by rw [hQF_q2]; simp) (by rw [hQF_q2]) (by rw [hQF_q2]; simp)
    have hcs_qr : ∀ r, IsCalleeSaved r → r ≠ .x1 → qr.getReg r = s.getReg r := fun r hr h1 =>
      (hregqr r hr h1).trans (hcs_q2 r hr h1)
    have hmem_qr_s : MemExcept s qr (fun a =>
        InRange a tb (tb + 2 * (8 * L)) ∨
        InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L)) ∨
        InRange a (tb + 13 * (8 * L)) (tb + 14 * (8 * L)) ∨
        InRange a (tb + 22 * (8 * L)) (tb + 24 * (8 * L)) ∨
        InRange a (tb + 40 * (8 * L)) (tb + 41 * (8 * L)) ∨
        MulsHdr sb a ∨ a = sb + 80 ∨ a = sb + 120) := by
      have hq2' : MemExcept s q2 (fun a =>
          InRange a tb (tb + 2 * (8 * L)) ∨
          InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L)) ∨
          InRange a (tb + 13 * (8 * L)) (tb + 14 * (8 * L)) ∨
          InRange a (tb + 22 * (8 * L)) (tb + 24 * (8 * L)) ∨
          InRange a (tb + 40 * (8 * L)) (tb + 41 * (8 * L)) ∨
          MulsHdr sb a ∨ a = sb + 80 ∨ a = sb + 120) :=
        hmem_q2_s.mono fun _ h => by
          rcases h with h|h
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
      exact hq2'.trans hmemqr
    have hbest_qr : getS qr (tb + 16 * (8 * L)) L = bestSq := by
      rw [show getS qr (tb + 16 * (8 * L)) L = getS s (tb + 16 * (8 * L)) L from
            getS_congr fun l hl => hmem_qr_s _ (by omega) (by simp only [InRange, MulsHdr, hL24] at htb_hdr ⊢; rintro (h|h|h|h|h|h|h|h) <;> first | omega | (rcases htb_hdr with h1|h1 <;> omega)), hbest_val]
    -- 1829..1836: bi_copy(T_B, T_BEST, L)
    obtain ⟨b1, rb1, hpcb1, hmb1, hx10_b1, hrb1⟩ := step_alu_ex (regions := regions) (s := qr) (idx := 1829) (rd := .x10) (val := 2#64) (by omega) hpcqr dec_1829 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨b2, rb2, hpcb2, hmb2, hx10_b2, hrb2⟩ := step_alu_ex (regions := regions) (s := b1) (idx := 1830) (rd := .x10) (val := BitVec.ofNat 64 (2 * (8 * L))) (by omega) hpcb1 dec_1830 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_b1, (hrb1 .x18 (by decide)).trans ((hcs_qr .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨b3, rb3, hpcb3, hmb3, hx10_b3, hrb3⟩ := step_alu_ex (regions := regions) (s := b2) (idx := 1831) (rd := .x10) (val := BitVec.ofNat 64 (tb + 2 * (8 * L))) (by omega) hpcb2 dec_1831 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans ((hcs_qr .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_b2, bv64_add]) (by decide)
    obtain ⟨b4, rb4, hpcb4, hmb4, hx11_b4, hrb4⟩ := step_alu_ex (regions := regions) (s := b3) (idx := 1832) (rd := .x11) (val := 16#64) (by omega) hpcb3 dec_1832 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨b5, rb5, hpcb5, hmb5, hx11_b5, hrb5⟩ := step_alu_ex (regions := regions) (s := b4) (idx := 1833) (rd := .x11) (val := BitVec.ofNat 64 (16 * (8 * L))) (by omega) hpcb4 dec_1833 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_b4, (hrb4 .x18 (by decide)).trans ((hrb3 .x18 (by decide)).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans ((hcs_qr .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)))), show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨b6, rb6, hpcb6, hmb6, hx11_b6, hrb6⟩ := step_alu_ex (regions := regions) (s := b5) (idx := 1834) (rd := .x11) (val := BitVec.ofNat 64 (tb + 16 * (8 * L))) (by omega) hpcb5 dec_1834 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb5 .x22 (by decide)).trans ((hrb4 .x22 (by decide)).trans ((hrb3 .x22 (by decide)).trans ((hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans ((hcs_qr .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))))), hx11_b5, bv64_add]) (by decide)
    obtain ⟨b7, rb7, hpcb7, hmb7, hx12_b7, hrb7⟩ := step_alu_ex (regions := regions) (s := b6) (idx := 1835) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcb6 dec_1835 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb6 .x9 (by decide)).trans ((hrb5 .x9 (by decide)).trans ((hrb4 .x9 (by decide)).trans ((hrb3 .x9 (by decide)).trans ((hrb2 .x9 (by decide)).trans ((hrb1 .x9 (by decide)).trans ((hcs_qr .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨b8, rb8, hpcb8, hmb8, hx1_b8, hrb8⟩ := step_jal_ex (regions := regions) (s := b7) (idx := 1836) (target := lbl_bi_copy) (by omega) hpcb7 dec_1836 (pc_jal_bwd (off := 2090204) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
    have hmb8_qr : b8.mem = qr.mem := hmb8.trans (hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1))))))
    obtain ⟨bc1, rbc1, hpcbc1, hregbc1, hmembc1, hUbc1, _⟩ :=
      run_bi_copy (h_tb.sub (off := 0) (n := L) (by omega) |> fun h => by simpa using h) h_best.toRead
        (Or.inr (Or.inl (by omega))) (by omega) (by omega) hpcb8 hx1_b8
        ((hrb8 .x10 (by decide)).trans ((hrb7 .x10 (by decide)).trans ((hrb6 .x10 (by decide)).trans ((hrb5 .x10 (by decide)).trans ((hrb4 .x10 (by decide)).trans hx10_b3)))))
        ((hrb8 .x11 (by decide)).trans ((hrb7 .x11 (by decide)).trans hx11_b6))
        ((hrb8 .x12 (by decide)).trans hx12_b7)
    have hcs_bc1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → bc1.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregbc1 r hn.1).trans ((hrb8 r h1).trans ((hrb7 r hn.2.2.2).trans ((hrb6 r hn.2.2.1).trans ((hrb5 r hn.2.2.1).trans ((hrb4 r hn.2.2.1).trans ((hrb3 r hn.2.1).trans ((hrb2 r hn.2.1).trans ((hrb1 r hn.2.1).trans (hcs_qr r hr h1)))))))))
    -- 1837..1842: bi_zero(T_B + 8*L, L)
    obtain ⟨u1, ru1, hpcu1, hmu1, hx10_u1, hru1⟩ := step_alu_ex (regions := regions) (s := bc1) (idx := 1837) (rd := .x10) (val := 2#64) (by omega) hpcbc1 dec_1837 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨u2, ru2, hpcu2, hmu2, hx10_u2, hru2⟩ := step_alu_ex (regions := regions) (s := u1) (idx := 1838) (rd := .x10) (val := BitVec.ofNat 64 (2 * (8 * L))) (by omega) hpcu1 dec_1838 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_u1, (hru1 .x18 (by decide)).trans ((hcs_bc1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨u3, ru3, hpcu3, hmu3, hx10_u3, hru3⟩ := step_alu_ex (regions := regions) (s := u2) (idx := 1839) (rd := .x10) (val := BitVec.ofNat 64 (tb + 2 * (8 * L))) (by omega) hpcu2 dec_1839 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru2 .x22 (by decide)).trans ((hru1 .x22 (by decide)).trans ((hcs_bc1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_u2, bv64_add]) (by decide)
    obtain ⟨u4, ru4, hpcu4, hmu4, hx10_u4, hru4⟩ := step_alu_ex (regions := regions) (s := u3) (idx := 1840) (rd := .x10) (val := BitVec.ofNat 64 (tb + 2 * (8 * L) + 8 * L)) (by omega) hpcu3 dec_1840 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_u3, (hru3 .x18 (by decide)).trans ((hru2 .x18 (by decide)).trans ((hru1 .x18 (by decide)).trans ((hcs_bc1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18))), bv64_add]) (by decide)
    obtain ⟨u5, ru5, hpcu5, hmu5, hx11_u5, hru5⟩ := step_alu_ex (regions := regions) (s := u4) (idx := 1841) (rd := .x11) (val := BitVec.ofNat 64 L) (by omega) hpcu4 dec_1841 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hru4 .x9 (by decide)).trans ((hru3 .x9 (by decide)).trans ((hru2 .x9 (by decide)).trans ((hru1 .x9 (by decide)).trans ((hcs_bc1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨u6, ru6, hpcu6, hmu6, hx1_u6, hru6⟩ := step_jal_ex (regions := regions) (s := u5) (idx := 1842) (target := lbl_bi_zero) (by omega) hpcu5 dec_1842 (pc_jal_bwd (off := 2090148) (by decide) (by decide) (by omega) (by simp [lbl_bi_zero])) (by decide)
    have hmu6_bc1 : u6.mem = bc1.mem := hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1))))
    have h_tb_hi : BufOk regions (tb + 2 * (8 * L) + 8 * L) L true :=
      h_tb.sub (off := L) (n := L) (by omega)
    obtain ⟨bz2, rbz2, hpcbz2, hregbz2, hmembz2, hUbz2⟩ :=
      run_bi_zero h_tb_hi (by omega) (by omega) hpcu6 hx1_u6
        ((hru6 .x10 (by decide)).trans ((hru5 .x10 (by decide)).trans hx10_u4))
        ((hru6 .x11 (by decide)).trans hx11_u5)
    have hcs_bz2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → bz2.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregbz2 r hn.1).trans ((hru6 r h1).trans ((hru5 r hn.2.2).trans ((hru4 r hn.2.1).trans ((hru3 r hn.2.1).trans ((hru2 r hn.2.1).trans ((hru1 r hn.2.1).trans (hcs_bc1 r hr h1)))))))
    have hTB_bz2 : getS bz2 (tb + 2 * (8 * L)) (2 * L) = bestSq := by
      have hlo : getU bz2 (tb + 2 * (8 * L)) L = getU qr (tb + 16 * (8 * L)) L := by
        rw [hmembz2.getU_eq (by omega) (Or.inl (by omega)),
            show getU u6 (tb + 2 * (8 * L)) L = getU bc1 (tb + 2 * (8 * L)) L from
              getU_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu6_bc1],
            hUbc1, show getU b8 (tb + 16 * (8 * L)) L = getU qr (tb + 16 * (8 * L)) L from
              getU_congr fun _ _ => by simp [rdW, MachineState.getMem, hmb8_qr]]
      rw [getS_zext_2L hLpos hlo hUbz2 (by rw [hbest_qr]; exact hbest_pos.le), hbest_qr]
    -- 1843..1850: bi_cmp_s(T_QF, T_B, 2*L)
    obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ := step_alu_ex (regions := regions) (s := bz2) (idx := 1843) (rd := .x10) (val := 22#64) (by omega) hpcbz2 dec_1843 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨c2, rc2, hpcc2, hmc2, hx10_c2, hrc2⟩ := step_alu_ex (regions := regions) (s := c1) (idx := 1844) (rd := .x10) (val := BitVec.ofNat 64 (22 * (8 * L))) (by omega) hpcc1 dec_1844 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_c1, (hrc1 .x18 (by decide)).trans ((hcs_bz2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (22#64 : BitVec 64) = BitVec.ofNat 64 22 from rfl, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨c3, rc3, hpcc3, hmc3, hx10_c3, hrc3⟩ := step_alu_ex (regions := regions) (s := c2) (idx := 1845) (rd := .x10) (val := BitVec.ofNat 64 (tb + 22 * (8 * L))) (by omega) hpcc2 dec_1845 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans ((hcs_bz2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_c2, bv64_add]) (by decide)
    obtain ⟨c4, rc4, hpcc4, hmc4, hx11_c4, hrc4⟩ := step_alu_ex (regions := regions) (s := c3) (idx := 1846) (rd := .x11) (val := 2#64) (by omega) hpcc3 dec_1846 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨c5, rc5, hpcc5, hmc5, hx11_c5, hrc5⟩ := step_alu_ex (regions := regions) (s := c4) (idx := 1847) (rd := .x11) (val := BitVec.ofNat 64 (2 * (8 * L))) (by omega) hpcc4 dec_1847 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_c4, (hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans ((hcs_bz2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)))), show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨c6, rc6, hpcc6, hmc6, hx11_c6, hrc6⟩ := step_alu_ex (regions := regions) (s := c5) (idx := 1848) (rd := .x11) (val := BitVec.ofNat 64 (tb + 2 * (8 * L))) (by omega) hpcc5 dec_1848 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc5 .x22 (by decide)).trans ((hrc4 .x22 (by decide)).trans ((hrc3 .x22 (by decide)).trans ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans ((hcs_bz2 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))))), hx11_c5, bv64_add]) (by decide)
    obtain ⟨c7, rc7, hpcc7, hmc7, hx12_c7, hrc7⟩ := step_alu_ex (regions := regions) (s := c6) (idx := 1849) (rd := .x12) (val := BitVec.ofNat 64 (2 * L)) (by omega) hpcc6 dec_1849 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc6 .x9 (by decide)).trans ((hrc5 .x9 (by decide)).trans ((hrc4 .x9 (by decide)).trans ((hrc3 .x9 (by decide)).trans ((hrc2 .x9 (by decide)).trans ((hrc1 .x9 (by decide)).trans ((hcs_bz2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)))))), bv64_slli1_en (by omega)]) (by decide)
    obtain ⟨c8, rc8, hpcc8, hmc8, hx1_c8, hrc8⟩ := step_jal_ex (regions := regions) (s := c7) (idx := 1850) (target := lbl_bi_cmp_s) (by omega) hpcc7 dec_1850 (pc_jal_bwd (off := 2090476) (by decide) (by decide) (by omega) (by simp [lbl_bi_cmp_s])) (by decide)
    have hmc8_bz2 : c8.mem = bz2.mem := hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1))))))
    obtain ⟨cmp, rcmp, hpccmp, hmcmp, hregcmp, hx10_cmp⟩ :=
      run_bi_cmp_s h_qf.toRead h_tb.toRead (by omega) (by omega) (by omega) hpcc8 hx1_c8
        ((hrc8 .x10 (by decide)).trans ((hrc7 .x10 (by decide)).trans ((hrc6 .x10 (by decide)).trans ((hrc5 .x10 (by decide)).trans ((hrc4 .x10 (by decide)).trans hx10_c3)))))
        ((hrc8 .x11 (by decide)).trans ((hrc7 .x11 (by decide)).trans hx11_c6))
        ((hrc8 .x12 (by decide)).trans hx12_c7)
    have hcs_cmp : ∀ r, IsCalleeSaved r → r ≠ .x1 → cmp.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregcmp r hn.1 hn.2.1).trans ((hrc8 r h1).trans ((hrc7 r hn.2.2.2).trans ((hrc6 r hn.2.2.1).trans ((hrc5 r hn.2.2.1).trans ((hrc4 r hn.2.2.1).trans ((hrc3 r hn.2.1).trans ((hrc2 r hn.2.1).trans ((hrc1 r hn.2.1).trans (hcs_bz2 r hr h1)))))))))
    have hmcmp_bz2 : cmp.mem = bz2.mem := hmcmp.trans hmc8_bz2
    have hmem_cmp_s : MemExcept s cmp (fun a =>
        InRange a (eAddr eBase k L 1 0) (eAddr eBase k L 1 k) ∨
        EnumTmp L tb a ∨ MulsHdr sb a ∨ a = sb + 80 ∨ a = sb + 120) := by
      let P : Nat → Prop := fun a =>
        InRange a (eAddr eBase k L 1 0) (eAddr eBase k L 1 k) ∨
        EnumTmp L tb a ∨ MulsHdr sb a ∨ a = sb + 80 ∨ a = sb + 120
      have h1 : MemExcept s qr P := hmem_qr_s.mono fun a ha => by
        simp only [P, EnumTmp, InRange] at ha ⊢
        rcases ha with h|h|h|h|h|h|h|h
        · exact Or.inr (Or.inl (Or.inl ⟨h.1, by omega⟩))
        · exact Or.inr (Or.inl (Or.inl ⟨by omega, by omega⟩))
        · exact Or.inr (Or.inl (Or.inl ⟨by omega, by omega⟩))
        · exact Or.inr (Or.inl (Or.inl ⟨by omega, by omega⟩))
        · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      have h2 : MemExcept qr bc1 P := (MemExcept.of_mem_eq hmb8_qr _).trans (MemExcept.of_memOnlyIn hmembc1 fun a h1 h2 => Or.inr (Or.inl (Or.inl ⟨by omega, by omega⟩)))
      have h3 : MemExcept bc1 bz2 P := (MemExcept.of_mem_eq hmu6_bc1 _).trans (MemExcept.of_memOnlyIn hmembz2 fun a h1 h2 => Or.inr (Or.inl (Or.inl ⟨by omega, by omega⟩)))
      exact h1.trans (h2.trans (h3.trans (MemExcept.of_mem_eq hmcmp_bz2 _)))
    have hQF_c8 : getS c8 (tb + 22 * (8 * L)) (2 * L) = qform (gramMat B) (readXVec s eBase k L) := by
      rw [show getS c8 (tb + 22 * (8 * L)) (2 * L) = getS qr (tb + 22 * (8 * L)) (2 * L) from getS_congr fun l hl => by
        let a := tb + 22 * (8 * L) + 8 * l
        change rdW c8 a = rdW qr a
        rw [show rdW c8 a = rdW bz2 a by simp [rdW, MachineState.getMem, hmc8_bz2],
            hmembz2.rdW_eq (by omega) (Or.inr (by omega)),
            show rdW u6 a = rdW bc1 a by simp [rdW, MachineState.getMem, hmu6_bc1],
            hmembc1.rdW_eq (by omega) (Or.inr (by omega)),
            show rdW b8 a = rdW qr a by simp [rdW, MachineState.getMem, hmb8_qr]], hQF_qr]
    have hTB_c8 : getS c8 (tb + 2 * (8 * L)) (2 * L) = bestSq := by
      rw [show getS c8 (tb + 2 * (8 * L)) (2 * L) = getS bz2 (tb + 2 * (8 * L)) (2 * L) from
            getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmc8_bz2], hTB_bz2]
    have hx10_cmp' : cmp.getReg .x10 = (if qform (gramMat B) (readXVec s eBase k L) < bestSq then BitVec.ofInt 64 (-1) else if bestSq < qform (gramMat B) (readXVec s eBase k L) then 1#64 else 0#64) := by
      rw [hx10_cmp, hQF_c8, hTB_c8]
    have r_pre_cmp := (((((r_pre_nz.thenDo ((GuardedRunsLe.of_exact ((((rz1.thenDo rz2).thenDo rz3).thenDo rz4).thenDo rz5)).thenDo rqz)).thenDo
      (GuardedRunsLe.of_exact (rq1.thenDo rq2))).thenDo rqr).thenDo
      ((GuardedRunsLe.of_exact (((((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8)).thenDo rbc1)).thenDo
      ((GuardedRunsLe.of_exact (((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6)).thenDo rbz2)).thenDo
      ((GuardedRunsLe.of_exact (((((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7).thenDo rc8)).thenDo rcmp)
    -- 1851: BGE x10 x0 6924 -> if qf >= best, jump to 1534
    by_cases hlt : qform (gramMat B) (readXVec s eBase k L) < bestSq
    · -- Better vector found! Fall through to 1852..1879
      have hslt : (cmp.getReg .x10).slt 0#64 = true := by rw [hx10_cmp', ite_eq_left hlt]; decide
      obtain ⟨d1, rd1, hpcd1, hmd1, hrd1⟩ := step_br_ex (regions := regions) (s := cmp) (idx := 1851) (target := 1852) (by omega) hpccmp dec_1851 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [getReg_x0, hslt]; simp only [not_true_eq_false, ite_false, hpccmp]; exact congrArg cmp.setPC (pc_add4 1851))
      have hcs_d1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → d1.getReg r = s.getReg r := fun r hr h1 => (hrd1 r).trans (hcs_cmp r hr h1)
      -- 1852..1859: bi_copy(T_BEST, T_QF, L)
      obtain ⟨e1, re1, hpce1, hme1, hx10_e1, hre1⟩ := step_alu_ex (regions := regions) (s := d1) (idx := 1852) (rd := .x10) (val := 16#64) (by omega) hpcd1 dec_1852 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
      obtain ⟨e2, re2, hpce2, hme2, hx10_e2, hre2⟩ := step_alu_ex (regions := regions) (s := e1) (idx := 1853) (rd := .x10) (val := BitVec.ofNat 64 (16 * (8 * L))) (by omega) hpce1 dec_1853 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_e1, (hre1 .x18 (by decide)).trans ((hcs_d1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18), show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_mul]) (by decide)
      obtain ⟨e3, re3, hpce3, hme3, hx10_e3, hre3⟩ := step_alu_ex (regions := regions) (s := e2) (idx := 1854) (rd := .x10) (val := BitVec.ofNat 64 (tb + 16 * (8 * L))) (by omega) hpce2 dec_1854 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre2 .x22 (by decide)).trans ((hre1 .x22 (by decide)).trans ((hcs_d1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22)), hx10_e2, bv64_add]) (by decide)
      obtain ⟨e4, re4, hpce4, hme4, hx11_e4, hre4⟩ := step_alu_ex (regions := regions) (s := e3) (idx := 1855) (rd := .x11) (val := 22#64) (by omega) hpce3 dec_1855 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
      obtain ⟨e5, re5, hpce5, hme5, hx11_e5, hre5⟩ := step_alu_ex (regions := regions) (s := e4) (idx := 1856) (rd := .x11) (val := BitVec.ofNat 64 (22 * (8 * L))) (by omega) hpce4 dec_1856 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_e4, (hre4 .x18 (by decide)).trans ((hre3 .x18 (by decide)).trans ((hre2 .x18 (by decide)).trans ((hre1 .x18 (by decide)).trans ((hcs_d1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)))), show (22#64 : BitVec 64) = BitVec.ofNat 64 22 from rfl, ← BitVec.ofNat_mul]) (by decide)
      obtain ⟨e6, re6, hpce6, hme6, hx11_e6, hre6⟩ := step_alu_ex (regions := regions) (s := e5) (idx := 1857) (rd := .x11) (val := BitVec.ofNat 64 (tb + 22 * (8 * L))) (by omega) hpce5 dec_1857 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre5 .x22 (by decide)).trans ((hre4 .x22 (by decide)).trans ((hre3 .x22 (by decide)).trans ((hre2 .x22 (by decide)).trans ((hre1 .x22 (by decide)).trans ((hcs_d1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22))))), hx11_e5, bv64_add]) (by decide)
      obtain ⟨e7, re7, hpce7, hme7, hx12_e7, hre7⟩ := step_alu_ex (regions := regions) (s := e6) (idx := 1858) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpce6 dec_1858 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hcs_d1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)))))), sext12_zero, BitVec.add_zero]) (by decide)
      obtain ⟨e8, re8, hpce8, hme8, hx1_e8, hre8⟩ := step_jal_ex (regions := regions) (s := e7) (idx := 1859) (target := lbl_bi_copy) (by omega) hpce7 dec_1859 (pc_jal_bwd (off := 2090112) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
      have hme8_cmp : e8.mem = cmp.mem := hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans (hme1.trans hmd1)))))))
      have h_qf_L : BufOk regions (tb + 22 * (8 * L)) L true := by simpa using h_qf.sub (off := 0) (n := L) (by omega)
      obtain ⟨bc2, rbc2, hpcbc2, hregbc2, hmembc2, _, hSbc2⟩ :=
        run_bi_copy h_best h_qf_L.toRead
          (Or.inr (Or.inl (by omega))) (by omega) (by omega) hpce8 hx1_e8
          ((hre8 .x10 (by decide)).trans ((hre7 .x10 (by decide)).trans ((hre6 .x10 (by decide)).trans ((hre5 .x10 (by decide)).trans ((hre4 .x10 (by decide)).trans hx10_e3)))))
          ((hre8 .x11 (by decide)).trans ((hre7 .x11 (by decide)).trans hx11_e6))
          ((hre8 .x12 (by decide)).trans hx12_e7)
      have hcs_bc2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → bc2.getReg r = s.getReg r := fun r hr h1 => by
        have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
        exact (hregbc2 r hn.1).trans ((hre8 r h1).trans ((hre7 r hn.2.2.2).trans ((hre6 r hn.2.2.1).trans ((hre5 r hn.2.2.1).trans ((hre4 r hn.2.2.1).trans ((hre3 r hn.2.1).trans ((hre2 r hn.2.1).trans ((hre1 r hn.2.1).trans (hcs_d1 r hr h1)))))))))
      have hbest_bc2 : getS bc2 (tb + 16 * (8 * L)) L = qform (gramMat B) (readXVec s eBase k L) := by
        have hqf_e8 : getS e8 (tb + 22 * (8 * L)) (2 * L) = qform (gramMat B) (readXVec s eBase k L) := by
          rw [show getS e8 (tb + 22 * (8 * L)) (2 * L) = getS c8 (tb + 22 * (8 * L)) (2 * L) from
                getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hme8_cmp, hmcmp], hQF_c8]
        have hlt383 : qform (gramMat B) (readXVec s eBase k L) < 2 ^ (64 * L - 1) := by
          have : (2 : Int) ^ 51 < 2 ^ (64 * L - 1) := by rw [hL24]; exact pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num)
          linarith
        have hnn_qf : 0 ≤ qform (gramMat B) (readXVec s eBase k L) := by rw [← hQF_qr]; exact hQF_nn
        have hpos383 : (0 : Int) ≤ 2 ^ (64 * L - 1) := by positivity
        rw [hSbc2, getS_trunc_eq hLpos hqf_e8 (by linarith) hlt383]
      -- 1860..1861: sb + 120 := 0
      obtain ⟨f1, rf1, hpcf1, hmf1, hx5_f1, hrf1⟩ := step_alu_ex (regions := regions) (s := bc2) (idx := 1860) (rd := .x5) (val := 0#64) (by omega) hpcbc2 dec_1860 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_zero, BitVec.add_zero]) (by decide)
      obtain ⟨f2, rf2, hpcf2, hwrf2, hfrf2, hrf2⟩ := step_sd_ex (regions := regions) (s := f1) (idx := 1861) (addr := sb + 120) (by omega) hpcf1 dec_1861 (by rw [(hrf1 .x21 (by decide)).trans ((hcs_bc2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21), show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (off := 120) (by decide)]) h120w.1 h120w.2.1 h120w.2.2
      have hcs_f2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → f2.getReg r = s.getReg r := fun r hr h1 =>
        (hrf2 r).trans ((hrf1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans (hcs_bc2 r hr h1))
      have hmem_f2_cmp : MemExcept cmp f2 (fun a => InRange a (tb + 16 * (8 * L)) (tb + 17 * (8 * L)) ∨ a = sb + 120) :=
        ((MemExcept.of_mem_eq hme8_cmp _).trans (MemExcept.of_memOnlyIn hmembc2 fun a h1 h2 => Or.inl ⟨h1, by omega⟩)).trans
          (fun a ha hn => by rw [hfrf2 a ha (fun heq => hn (Or.inr heq))]; simp [rdW, MachineState.getMem, hmf1])
      have hmem_f2_s : MemExcept s f2 (fun a =>
          InRange a (eAddr eBase k L 1 0) (eAddr eBase k L 1 k) ∨
          EnumTmp L tb a ∨ MulsHdr sb a ∨ a = sb + 80 ∨ a = sb + 120) := by
        have h1 : MemExcept cmp f2 (fun a =>
            InRange a (eAddr eBase k L 1 0) (eAddr eBase k L 1 k) ∨
            EnumTmp L tb a ∨ MulsHdr sb a ∨ a = sb + 80 ∨ a = sb + 120) :=
          hmem_f2_cmp.mono fun a ha => by
            simp only [EnumTmp, InRange] at ha ⊢
            rcases ha with h|h
            · exact Or.inr (Or.inl (Or.inl ⟨by omega, by omega⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        exact hmem_cmp_s.trans h1
      -- 1862..1879: en_cpb_loop
      obtain ⟨sf, rcpb, hpcf, hregf, hmemcpb, hbestx_f⟩ :=
        en_cpb_loop he hhdr hLpos (by omega) hk28 he_hdr k 0 s f2 (by omega) hpcf2
          ((hcs_f2 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8)
          ((hcs_f2 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9)
          ((hcs_f2 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18)
          ((hcs_f2 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21)
          ((hcs_f2 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hx23)
          (by rw [hwrf2, hx5_f1])
          (by funext u
              have hle := eAddr_le_end (eBase := eBase) (L := L) (show 0 * k + u.val < 5 * k + 1 by omega)
              have hge := eAddr_ge eBase k L 0 u.val
              have hlt1 : eAddr eBase k L 0 u.val + 8 * L ≤ eAddr eBase k L 1 0 := by
                have := Nat.mul_le_mul_right (8 * L) (show 0 * k + u.val + 1 ≤ 1 * k + 0 by omega); unfold eAddr; linarith
              exact getS_congr fun l hl => hmem_f2_s _ (by omega)
                (by simp only [EnumTmp, MulsHdr, InRange, hL24] at he_tb he_hdr hle hge hlt1 ⊢
                    rintro (h|h|h|h|h) <;> first | omega | (rcases he_tb with h1|h1 <;> omega) | (rcases he_hdr with h1|h1 <;> omega)))
          (fun _ hu => by omega)
      have hmem_sf_s : MemExcept s sf (fun a =>
          InRange a (eAddr eBase k L 1 0) (eAddr eBase k L 1 k) ∨
          EnumTmp L tb a ∨ MulsHdr sb a ∨ a = sb + 80 ∨ a = sb + 120) := by
        have hcpb' : MemExcept f2 sf (fun a =>
            InRange a (eAddr eBase k L 1 0) (eAddr eBase k L 1 k) ∨
            EnumTmp L tb a ∨ MulsHdr sb a ∨ a = sb + 80 ∨ a = sb + 120) :=
          hmemcpb.mono fun a ha => by
            rcases ha with h|h
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        exact hmem_f2_s.trans hcpb'
      have hbest_sf : getS sf (tb + 16 * (8 * L)) L = qform (gramMat B) (readXVec s eBase k L) := by
        rw [show getS sf (tb + 16 * (8 * L)) L = getS bc2 (tb + 16 * (8 * L)) L from getS_congr fun l hl => by
          let a := tb + 16 * (8 * L) + 8 * l
          change rdW sf a = rdW bc2 a
          have he1_le : eAddr eBase k L 1 k ≤ eBase + (5 * k + 1) * (8 * L) := by
            unfold eAddr; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
          have he1_ge : eBase ≤ eAddr eBase k L 1 0 := eAddr_ge eBase k L 1 0
          rw [hmemcpb a (by omega) (by dsimp only [a]; simp only [InRange, hL24] at he_tb htb_hdr he1_le he1_ge ⊢; rintro (h|h) <;> [rcases he_tb with h1|h1 <;> omega; rcases htb_hdr with h1|h1 <;> omega]),
              hfrf2 a (by omega) (by dsimp only [a]; rcases htb_hdr with h1|h1 <;> simp only [hL24] at h1 ⊢ <;> omega)]
          simp [rdW, MachineState.getMem, hmf1], hbest_bc2]
      have r_tail := ((((GuardedRunsLe.of_exact ((((((((rd1.thenDo re1).thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8)).thenDo rbc2).thenDo
        (GuardedRunsLe.of_exact (rf1.thenDo rf2))).thenDo rcpb)
      refine ⟨sf, (r_pre_cmp.thenDo r_tail).mono (by unfold cEnLeaf; omega) (by simp only [instructionCycles]; unfold cEnLeaf; omega),
        hpcf, fun r hr h1 => (hregf r hr h1).trans (hcs_f2 r hr h1), hmem_sf_s,
        by rw [ite_eq_left ⟨hx_ne, hlt⟩]; exact ⟨hbest_sf, hbestx_f⟩⟩
    · -- Not better: branch directly to 1534
      have hslt : (cmp.getReg .x10).slt 0#64 = false := by rw [hx10_cmp', ite_eq_right hlt]; split_ifs <;> decide
      obtain ⟨d1, rd1, hpcd1, hmd1, hrd1⟩ := step_br_ex (regions := regions) (s := cmp) (idx := 1851) (target := 1534) (by omega) hpccmp dec_1851 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [getReg_x0, hslt]; simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpccmp]
            rw [show (6924 : BitVec 13) = BitVec.ofNat 13 6924 from rfl]
            exact congrArg cmp.setPC (pc_branch_bwd (idx := 1851) (target := 1534) (off := 6924) (by decide) (by decide) (by omega) (by decide)))
      refine ⟨d1, (r_pre_cmp.thenDo (GuardedRunsLe.of_exact rd1)).mono (by unfold cEnLeaf; omega) (by simp only [instructionCycles]; unfold cEnLeaf; omega),
        hpcd1, fun r hr h1 => (hrd1 r).trans (hcs_cmp r hr h1), hmem_cmp_s.trans (MemExcept.of_mem_eq hmd1 _),
        by rw [ite_eq_right (fun h => hlt h.2)]
           refine ⟨?_, ?_⟩
           · rw [show getS d1 (tb + 16 * (8 * L)) L = getS qr (tb + 16 * (8 * L)) L from getS_congr fun l hl => by
               let a := tb + 16 * (8 * L) + 8 * l
               change rdW d1 a = rdW qr a
               rw [show rdW d1 a = rdW bz2 a by simp [rdW, MachineState.getMem, hmd1, hmcmp_bz2],
                   hmembz2.rdW_eq (by omega) (Or.inr (by omega)),
                   show rdW u6 a = rdW bc1 a by simp [rdW, MachineState.getMem, hmu6_bc1],
                   hmembc1.rdW_eq (by omega) (Or.inr (by omega)),
                   show rdW b8 a = rdW qr a by simp [rdW, MachineState.getMem, hmb8_qr]], hbest_qr]
           · funext u
             have hle := eAddr_le_end (eBase := eBase) (L := L) (show 1 * k + u.val < 5 * k + 1 by omega)
             have hge := eAddr_ge eBase k L 1 u.val
             exact getS_congr fun l hl => by
               let a := eAddr eBase k L 1 u.val + 8 * l
               change rdW d1 a = rdW s a
               rw [show rdW d1 a = rdW bz2 a by simp [rdW, MachineState.getMem, hmd1, hmcmp_bz2],
                   hmembz2.rdW_eq (by omega) (he_tb.elim (fun h => Or.inl (by dsimp only [a]; simp only [hL24] at h hle hge ⊢; omega)) (fun h => Or.inr (by dsimp only [a]; simp only [hL24] at h hle hge ⊢; omega))),
                   show rdW u6 a = rdW bc1 a by simp [rdW, MachineState.getMem, hmu6_bc1],
                   hmembc1.rdW_eq (by omega) (he_tb.elim (fun h => Or.inl (by dsimp only [a]; simp only [hL24] at h hle hge ⊢; omega)) (fun h => Or.inr (by dsimp only [a]; simp only [hL24] at h hle hge ⊢; omega))),
                   show rdW b8 a = rdW qr a by simp [rdW, MachineState.getMem, hmb8_qr],
                   hmem_qr_s a (by omega) (by dsimp only [a]; simp only [InRange, MulsHdr, hL24] at he_tb he_hdr hle hge ⊢; rintro (h|h|h|h|h|h|h|h) <;> first | (rcases he_tb with h1|h1 <;> omega) | (rcases he_hdr with h1|h1 <;> omega))]⟩

end HermiteSVP.Gen
