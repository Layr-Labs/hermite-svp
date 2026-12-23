import Submission.EnumBase
import Submission.BlockLLLDefs
import Submission.BigIntIsqrt
import Submission.BigIntOps2

/-!
# Verified Windowed Primal Block Enumeration (`primal_block_enum`, 1209..1798)

Window-parameterized port of `GenEnum.lean` for `dim-33` DP-Tree AEPS:
- `L = 30`, `k ≤ 33`, window `[a, c)` with `0 ≤ a < c ≤ k` and `d = c - a ≤ 16`.
- `H_CUR_A = sb + 264`, `H_CUR_C = sb + 272`, `H_DREF_PTR = sb + 312`.
- `H_EN_RA = sb + 400`, `H_EN_J = sb + 408`, `H_EN_FRESH = sb + 416`, `H_EN_TMP = sb + 424`.
- Reuses `EnumCommon` (`AepsHdrOk`, `EnumHdr`, `EnumTmp`, `EnumMod`, `eAddr`, `run_sext_ta`),
  `EnumBounds` (`primal_block_partial_step`, `primal_block_width_99`), and
  `EllipsoidBound` (`primal_block_f_le_exact_tail`, `primal_ellip_a_le`, `ellipBoundNat`).
- Outputs nonzero `best_x[a..c-1]` in `eBase` bank `1` minimizing `primalBlockTail B c x a`
  (≤ `gsSqQ B a`), preserving `bBase`, `mBase`, `nBase`, `euBuf`, `T_ZERO(28..29)`,
  `T_ONE(30)`, and all control header slots.
-/

set_option autoImplicit false

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Negative 13-bit branch offset helper (`4096 ≤ off < 8192`). -/
theorem pe_pc_branch_bwd {idx off target : Nat} (hlo : 4096 ≤ off) (hhi : off < 8192)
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
  rw [BitVec.toNat_add, hse, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem pe_getS_eq_getU_mod (s : State) (ptr L : Nat) :
    getS s ptr L % (2 ^ (64 * L) : Int) = (getU s ptr L : Int) % (2 ^ (64 * L) : Int) := by
  unfold getS; dsimp only
  split_ifs
  · rfl
  · simp [Int.sub_emod]

theorem pe_getS_range (s : State) (ptr L : Nat) (hL : 0 < L) :
    -(2 ^ (64 * L - 1) : Int) ≤ getS s ptr L ∧ getS s ptr L < (2 ^ (64 * L - 1) : Int) := by
  unfold getS; dsimp only
  have hu : getU s ptr L < 2 ^ (64 * L) := getU_lt s ptr L
  have hp : (2 ^ (64 * L) : Int) = 2 * (2 ^ (64 * L - 1) : Int) := by
    have h1 : 64 * L = (64 * L - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ, mul_comm]
  have hpos : (0 : Int) ≤ (2 ^ (64 * L - 1) : Int) := by positivity
  have huI : (getU s ptr L : Int) < (2 ^ (64 * L) : Int) := by exact_mod_cast hu
  split_ifs with h
  · have hI : (getU s ptr L : Int) < (2 ^ (64 * L - 1) : Int) := by exact_mod_cast h
    exact ⟨by omega, hI⟩
  · have hI : (2 ^ (64 * L - 1) : Int) ≤ (getU s ptr L : Int) := by exact_mod_cast Nat.le_of_not_lt h
    have hpow_eq : ((2 ^ (64 * L) : Nat) : Int) = (2 ^ (64 * L) : Int) := by push_cast; rfl
    rw [hpow_eq]
    exact ⟨by omega, by omega⟩

theorem pe_getU_split (s : State) (ptr a b : Nat) :
    getU s ptr (a + b) = getU s ptr a + 2 ^ (64 * a) * getU s (ptr + 8 * a) b := by
  induction b with
  | zero => simp [getU_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, getU_succ, ih, getU_succ, mul_add]
    have haddr : ptr + (8 * a + 8 * b) = ptr + 8 * a + 8 * b := by omega
    have hpow : 2 ^ (64 * (a + b)) = 2 ^ (64 * a) * 2 ^ (64 * b) := by
      rw [← pow_add]; congr 1; omega
    rw [haddr, hpow]; ring

/-! ## 1. Context, Invariant, Footprints, and Bounds -/

/-- Read signed `L`-limb value from `eBase` slot `(bank, idx)`. -/
def peReadE (s : State) (eBase k L bank idx : Nat) : Int :=
  getS s (eAddr eBase k L bank idx) L

/-- Static context for `primal_block_enum` on window `[a, c)` (`0 ≤ a < c ≤ k ≤ 33`, `L = 30`). -/
structure PrimalEnumCtx (regions : MemoryRegions) (bBase mBase eBase k L sb tb a c : Nat)
    (B : Fin k → Fin k → Int) : Prop where
  hb : BufOk regions bBase (k * k) false
  hm : BufOk regions mBase (k * (k + 1) / 2 * L) false
  he : BufOk regions eBase ((5 * k + 1) * L) true
  htb : BufOk regions tb (47 * L) true
  h_tone : BufOk regions (tb + 30 * (8 * L)) L false
  hhdr : AepsHdrOk regions sb
  hL30 : L = 30
  hac : a < c
  hck : c ≤ k
  hd16 : c - a ≤ 16
  hk33 : k ≤ 33
  he_tb : eBase + (5 * k + 1) * (8 * L) ≤ tb ∨ tb + 47 * (8 * L) ≤ eBase
  he_hdr : eBase + (5 * k + 1) * (8 * L) ≤ sb ∨ sb + 512 ≤ eBase
  hm_e : mBase + k * (k + 1) / 2 * (8 * L) ≤ eBase ∨ eBase + (5 * k + 1) * (8 * L) ≤ mBase
  hm_tb : mBase + k * (k + 1) / 2 * (8 * L) ≤ tb ∨ tb + 47 * (8 * L) ≤ mBase
  hm_hdr : mBase + k * (k + 1) / 2 * (8 * L) ≤ sb ∨ sb + 512 ≤ mBase
  htb_hdr : tb + 47 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb
  hdet : (Matrix.of B).det ≠ 0
  hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 59
  hrows : BlllBdBounds B ∧ ∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 108
  hred_win : ∀ t, a + 1 ≤ t → t < c →
    2 * |minorB (gramMat B) (t - 1) t (t - 1)| ≤ bD (gramMat B) t
  hred_all : ∀ r l, a ≤ l → l < r → r < c →
    2 * |minorB (gramMat B) l r l| ≤ bD (gramMat B) (l + 1)
  hlov_win : ∀ t, a + 1 ≤ t → t < c →
    (99 : Int) * bD (gramMat B) t ^ 2 - (100 : Int) * minorB (gramMat B) (t - 1) t (t - 1) ^ 2 ≤
      (100 : Int) * (bD (gramMat B) (t + 1) * bD (gramMat B) (t - 1))

/-- Loop-invariant register, header, and read-only matrix state for `primal_block_enum`. -/
def PrimalEnumInv {regions : MemoryRegions} {bBase mBase eBase k L sb tb a c : Nat}
    {B : Fin k → Fin k → Int}
    (ctx : PrimalEnumCtx regions bBase mBase eBase k L sb tb a c B) (s : State) : Prop :=
  s.getReg .x8 = BitVec.ofNat 64 k ∧
  s.getReg .x9 = BitVec.ofNat 64 L ∧
  s.getReg .x18 = BitVec.ofNat 64 (8 * L) ∧
  s.getReg .x19 = BitVec.ofNat 64 bBase ∧
  s.getReg .x21 = BitVec.ofNat 64 sb ∧
  s.getReg .x22 = BitVec.ofNat 64 tb ∧
  s.getReg .x23 = BitVec.ofNat 64 eBase ∧
  s.getReg .x24 = BitVec.ofNat 64 mBase ∧
  rdW s (sb + 264) = BitVec.ofNat 64 a ∧
  rdW s (sb + 272) = BitVec.ofNat 64 c ∧
  rdW s (sb + 312) = BitVec.ofNat 64 (if a = 0 then tb + 30 * (8 * L) else triAddr mBase L (a - 1) (a - 1)) ∧
  getS s (tb + 30 * (8 * L)) L = 1 ∧
  (∀ r col, r < k → col ≤ r → getS s (triAddr mBase L r col) L = minorB (gramMat B) col r col)

/-- Memory footprint inside the `primal_block_enum` loop (excludes `H_DREF_PTR` at `sb + 312`,
which is written only once at entry `1223`). -/
def PrimalEnumLoopMod (eBase k L sb tb a : Nat) : Prop :=
  EnumMod eBase k L sb tb a ∧ (a = sb + 312 ∨ a = sb + 400 → False)

theorem peInv_preserve {regions : MemoryRegions} {bBase mBase eBase k L sb tb a c : Nat}
    {B : Fin k → Fin k → Int}
    (ctx : PrimalEnumCtx regions bBase mBase eBase k L sb tb a c B)
    {s sf : State} (hinv : PrimalEnumInv ctx s)
    (hreg : ∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r)
    (hmem : MemExcept s sf (PrimalEnumLoopMod eBase k L sb tb)) :
    PrimalEnumInv ctx sf := by
  have hh_lt := ctx.hhdr.lt_pow64
  have hL30 := ctx.hL30
  have htb_lt : tb + 47 * (8 * L) ≤ 2 ^ 64 := by have := ctx.htb.lt_pow64; nlinarith
  have hm_lt : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by have := ctx.hm.lt_pow64; nlinarith
  obtain ⟨h8, h9, h18, h19, h21, h22, h23, h24, h264, h272, h312, htone, hM⟩ := hinv
  have hmem_312 : rdW sf (sb + 312) = rdW s (sb + 312) :=
    hmem (sb + 312) (by omega) (fun h => h.2 (Or.inl rfl))
  refine ⟨(hreg .x8 (by simp [IsCalleeSaved]) (by decide)).trans h8,
    (hreg .x9 (by simp [IsCalleeSaved]) (by decide)).trans h9,
    (hreg .x18 (by simp [IsCalleeSaved]) (by decide)).trans h18,
    (hreg .x19 (by simp [IsCalleeSaved]) (by decide)).trans h19,
    (hreg .x21 (by simp [IsCalleeSaved]) (by decide)).trans h21,
    (hreg .x22 (by simp [IsCalleeSaved]) (by decide)).trans h22,
    (hreg .x23 (by simp [IsCalleeSaved]) (by decide)).trans h23,
    (hreg .x24 (by simp [IsCalleeSaved]) (by decide)).trans h24,
    (hmem (sb + 264) (by omega) (fun h => by
      rcases h.1 with h|h|h
      · rcases ctx.he_hdr with h1|h1 <;> simp only [InRange] at h <;> omega
      · rcases ctx.htb_hdr with h2|h2 <;> simp only [EnumTmp, InRange] at h <;> omega
      · exact enumHdr_disj_ctrl (Or.inr (Or.inl rfl)) h)).trans h264,
    (hmem (sb + 272) (by omega) (fun h => by
      rcases h.1 with h|h|h
      · rcases ctx.he_hdr with h1|h1 <;> simp only [InRange] at h <;> omega
      · rcases ctx.htb_hdr with h2|h2 <;> simp only [EnumTmp, InRange] at h <;> omega
      · exact enumHdr_disj_ctrl (Or.inr (Or.inr (Or.inl rfl))) h)).trans h272,
    hmem_312.trans h312,
    (getS_congr fun l hl => hmem _ (by omega) (fun h => not_enumMod_zero_one ctx.he_tb ctx.htb_hdr ⟨by omega, by omega⟩ h.1)).trans htone,
    fun r col hr hcol => by
      have hle := triAddr_le_end (mBase := mBase) (L := L) hr hcol
      have hge := triAddr_ge mBase L r col
      rw [show getS sf _ L = getS s _ L from getS_congr fun l hl => hmem _ (by omega)
        (fun h => not_enumMod_of_disj (ctx.hm_e.elim (fun h1 => Or.inl (by omega)) (fun h1 => Or.inr (by omega)))
          (ctx.hm_tb.elim (fun h1 => Or.inl (by omega)) (fun h1 => Or.inr (by omega)))
          (ctx.hm_hdr.elim (fun h1 => Or.inl (by omega)) (fun h1 => Or.inr (by omega))) h.1)]
      exact hM r col hr hcol⟩

/-- Helper: `bv64` address lemma for `eAddr`. -/
theorem pe_bv64_eAddr_eq {eBase k L bank idx : Nat}
    (h : eBase + (bank * k + idx) * (8 * L) < 2 ^ 64) :
    BitVec.ofNat 64 eBase +
      (BitVec.ofNat 64 bank * BitVec.ofNat 64 k + BitVec.ofNat 64 idx) * BitVec.ofNat 64 (8 * L) =
      BitVec.ofNat 64 (eAddr eBase k L bank idx) := by
  rw [← BitVec.ofNat_mul, bv64_add, ← BitVec.ofNat_mul, bv64_add]; rfl

theorem pe_bv64_eAddr0_eq {eBase k L idx : Nat}
    (h : eBase + idx * (8 * L) < 2 ^ 64) :
    BitVec.ofNat 64 eBase + BitVec.ofNat 64 idx * BitVec.ofNat 64 (8 * L) =
      BitVec.ofNat 64 (eAddr eBase k L 0 idx) := by
  rw [← BitVec.ofNat_mul, bv64_add]; simp [eAddr]

theorem pe_slot_buf {regions : MemoryRegions} {tb L slot w : Nat}
    (htb : BufOk regions tb (47 * L) true) (hw : slot * 8 + w * 8 ≤ 47 * 8) :
    BufOk regions (tb + slot * (8 * L)) (w * L) true := by
  have h1 : slot * L + w * L ≤ 47 * L := by
    have : (slot * 8 + w * 8) * L ≤ (47 * 8) * L := Nat.mul_le_mul_right L hw
    linarith
  have hsub := htb.sub (off := slot * L) (n := w * L) h1
  have heq : tb + 8 * (slot * L) = tb + slot * (8 * L) := by ring
  rwa [heq] at hsub

theorem pe_slot_buf1 {regions : MemoryRegions} {tb L slot : Nat}
    (htb : BufOk regions tb (47 * L) true) (hw : slot * 8 + 8 ≤ 47 * 8) :
    BufOk regions (tb + slot * (8 * L)) L true := by
  simpa only [one_mul] using pe_slot_buf htb (slot := slot) (w := 1) hw

theorem pe_rdW_of_mem_eq {s1 s2 : State} (h : s1.mem = s2.mem) (addr : Nat) :
    rdW s1 addr = rdW s2 addr := by
  simp [rdW, MachineState.getMem, h]

theorem pe_enumHdr_bounds {sb a : Nat} (h : EnumHdr sb a) : sb ≤ a ∧ a < sb + 512 := by
  simp only [EnumHdr, InRange] at h; omega

theorem pe_mulsHdr_bounds {sb a : Nat} (h : MulsHdr sb a) : sb ≤ a ∧ a < sb + 256 := by
  simp only [MulsHdr, InRange] at h; omega

theorem pe_sdivHdr_bounds {sb a : Nat} (h : SdivHdr sb a) : sb ≤ a ∧ a < sb + 256 := by
  simp only [SdivHdr, InRange] at h; omega

theorem pe_mulsHdr_enumHdr {sb a : Nat} (h : MulsHdr sb a) : EnumHdr sb a := by
  rcases h with rfl | rfl | ⟨h1, h2⟩ | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))

theorem pe_sdivHdr_enumHdr {sb a : Nat} (h : SdivHdr sb a) : EnumHdr sb a := by
  rcases h with rfl | rfl | ⟨h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩)))))

theorem pe_bD_le {k : Nat} (B : Fin k → Fin k → Int) (hk33 : k ≤ 33)
    (hbd : BlllBdBounds B) {t : Nat} (ht : t ≤ k) : bD (gramMat B) t ≤ 2 ^ 1848 := by
  have hQ : (bD (gramMat B) t : ℚ) ≤ (2 : ℚ) ^ 1848 := by
    by_cases h33 : t = 33
    · subst h33; exact hbd.2.2 ht
    · exact (hbd.le_32 ht (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  exact_mod_cast hQ

theorem pe_tb_loopMod0 {eBase k L sb tb a : Nat}
    (htb_hdr : tb + 47 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    (h1 : tb ≤ a) (h2 : a < tb + 28 * (8 * L)) : PrimalEnumLoopMod eBase k L sb tb a :=
  ⟨Or.inr (Or.inl (Or.inl ⟨h1, h2⟩)), by rcases htb_hdr with h | h <;> omega⟩

theorem pe_tb_loopMod33 {eBase k L sb tb a : Nat}
    (htb_hdr : tb + 47 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    (h1 : tb + 33 * (8 * L) ≤ a) (h2 : a < tb + 36 * (8 * L)) : PrimalEnumLoopMod eBase k L sb tb a :=
  ⟨Or.inr (Or.inl (Or.inr (Or.inl ⟨h1, h2⟩))), by rcases htb_hdr with h | h <;> omega⟩

theorem pe_tb_loopMod44 {eBase k L sb tb a : Nat}
    (htb_hdr : tb + 47 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    (h1 : tb + 44 * (8 * L) ≤ a) (h2 : a < tb + 47 * (8 * L)) : PrimalEnumLoopMod eBase k L sb tb a :=
  ⟨Or.inr (Or.inl (Or.inr (Or.inr ⟨h1, h2⟩))), by rcases htb_hdr with h | h <;> omega⟩

theorem pe_two_pow_add_lt {a b c : Nat} (hab : a < b) (hbc : b + 1 ≤ c) :
    (2 : Int) ^ a + 2 ^ b < 2 ^ c := by
  have h1 : (2 : Int) ^ a < 2 ^ b := pow_lt_pow_right₀ (by norm_num) hab
  have h2 : (2 : Int) ^ (b + 1) ≤ 2 ^ c := pow_le_pow_right₀ (by norm_num) hbc
  have h3 : (2 : Int) ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
  linarith

theorem pe_slot0_buf1 {regions : MemoryRegions} {tb L : Nat}
    (htb : BufOk regions tb (47 * L) true) :
    BufOk regions tb L true := by
  simpa only [zero_mul, add_zero] using pe_slot_buf1 htb (slot := 0) (by decide)

theorem pe_slot0_buf2 {regions : MemoryRegions} {tb L : Nat}
    (htb : BufOk regions tb (47 * L) true) :
    BufOk regions tb (2 * L) true := by
  simpa only [zero_mul, add_zero] using pe_slot_buf htb (slot := 0) (w := 2) (by decide)

theorem pe_two_pow_add_one_lt {b c : Nat} (hb : 0 < b) (hbc : b + 1 ≤ c) :
    (2 : Int) ^ b + 1 < 2 ^ c := by
  have h := pe_two_pow_add_lt (a := 0) (b := b) (c := c) hb hbc
  rw [pow_zero, add_comm] at h; exact h

theorem pe_eAddr_disj_eAddr {eBase k L b1 i1 b2 i2 : Nat}
    (hne : b1 * k + i1 ≠ b2 * k + i2) :
    eAddr eBase k L b1 i1 + 8 * L ≤ eAddr eBase k L b2 i2 ∨
    eAddr eBase k L b2 i2 + 8 * L ≤ eAddr eBase k L b1 i1 := by
  unfold eAddr
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · left; have : (b1 * k + i1 + 1) * (8 * L) ≤ (b2 * k + i2) * (8 * L) := Nat.mul_le_mul_right _ h; nlinarith
  · right; have : (b2 * k + i2 + 1) * (8 * L) ≤ (b1 * k + i1) * (8 * L) := Nat.mul_le_mul_right _ h; nlinarith

/-- Loop-body footprint without touching `eBase` or `tb[16]` (`T_BEST`). -/
def PrimalEnumTmpMod (L sb tb a : Nat) : Prop :=
  (EnumTmp tb L a ∨ EnumHdr sb a) ∧ (a = sb + 312 ∨ a = sb + 400 → False) ∧ ¬InRange a (tb + 16 * (8 * L)) (tb + 17 * (8 * L))

theorem pe_tmpMod_loopMod {eBase k L sb tb a : Nat}
    (h : PrimalEnumTmpMod L sb tb a) : PrimalEnumLoopMod eBase k L sb tb a :=
  ⟨h.1.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => Or.inr (Or.inr h2)), h.2.1⟩

theorem not_tmpMod_best {L sb tb a : Nat}
    (h1 : tb + 16 * (8 * L) ≤ a) (h2 : a < tb + 17 * (8 * L)) :
    ¬PrimalEnumTmpMod L sb tb a :=
  fun h => h.2.2 ⟨h1, h2⟩

theorem peInv_preserve_tmp {regions : MemoryRegions} {bBase mBase eBase k L sb tb a c : Nat}
    {B : Fin k → Fin k → Int}
    (ctx : PrimalEnumCtx regions bBase mBase eBase k L sb tb a c B)
    {s sf : State} (hinv : PrimalEnumInv ctx s)
    (hreg : ∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r)
    (hmem : MemExcept s sf (PrimalEnumTmpMod L sb tb)) :
    PrimalEnumInv ctx sf :=
  peInv_preserve ctx hinv hreg (hmem.mono fun _ h => pe_tmpMod_loopMod h)

theorem not_tmpMod_eBase {eBase k L sb tb a : Nat}
    (he_tb : eBase + (5 * k + 1) * (8 * L) ≤ tb ∨ tb + 47 * (8 * L) ≤ eBase)
    (he_hdr : eBase + (5 * k + 1) * (8 * L) ≤ sb ∨ sb + 512 ≤ eBase)
    (h1 : eBase ≤ a) (h2 : a < eBase + (5 * k + 1) * (8 * L)) :
    ¬PrimalEnumTmpMod L sb tb a := by
  rintro ⟨h | h, _⟩
  · rcases he_tb with h' | h' <;> simp only [EnumTmp, InRange] at h <;> omega
  · have ⟨_, _⟩ := pe_enumHdr_bounds h; rcases he_hdr with h' | h' <;> omega

theorem pe_tb_tmpMod0 {L sb tb a : Nat}
    (htb_hdr : tb + 47 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    (h1 : tb ≤ a) (h2 : a < tb + 28 * (8 * L))
    (h16 : ¬InRange a (tb + 16 * (8 * L)) (tb + 17 * (8 * L))) : PrimalEnumTmpMod L sb tb a :=
  ⟨Or.inl (Or.inl ⟨h1, h2⟩), by rcases htb_hdr with h | h <;> omega, h16⟩

theorem pe_tb_tmpMod33 {L sb tb a : Nat}
    (htb_hdr : tb + 47 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    (h1 : tb + 33 * (8 * L) ≤ a) (h2 : a < tb + 36 * (8 * L)) : PrimalEnumTmpMod L sb tb a :=
  ⟨Or.inl (Or.inr (Or.inl ⟨h1, h2⟩)), by rcases htb_hdr with h | h <;> omega, by simp only [InRange]; omega⟩

theorem pe_tb_tmpMod44 {L sb tb a : Nat}
    (htb_hdr : tb + 47 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    (h1 : tb + 44 * (8 * L) ≤ a) (h2 : a < tb + 47 * (8 * L)) : PrimalEnumTmpMod L sb tb a :=
  ⟨Or.inl (Or.inr (Or.inr ⟨h1, h2⟩)), by rcases htb_hdr with h | h <;> omega, by simp only [InRange]; omega⟩

theorem pe_cdiv_unique {a d q : Int} (hd : 0 < d)
    (hlo : d * (q - 1) < a) (hhi : a ≤ d * q) :
    q = (a + d - 1) / d := by
  have hmod := Int.mul_ediv_add_emod (a + d - 1) d
  have hr0 := Int.emod_nonneg (a + d - 1) (ne_of_gt hd)
  have hr1 := Int.emod_lt_of_pos (a + d - 1) hd
  nlinarith

theorem pe_fdiv_unique {a d q : Int} (hd : 0 < d)
    (hlo : d * q ≤ a) (hhi : a < d * (q + 1)) :
    q = a / d := by
  have hmod := Int.mul_ediv_add_emod a d
  have hr0 := Int.emod_nonneg a (ne_of_gt hd)
  have hr1 := Int.emod_lt_of_pos a hd
  nlinarith

theorem pe_cdiv_abs_lt {a d B : Int} (hd : 0 < d) (hB : 0 < B) (ha : |a| < B) :
    |(a + d - 1) / d| < B := by
  have hmod := Int.mul_ediv_add_emod (a + d - 1) d
  have hr0 := Int.emod_nonneg (a + d - 1) (ne_of_gt hd)
  have hr1 := Int.emod_lt_of_pos (a + d - 1) hd
  have ⟨ha1, ha2⟩ := abs_lt.mp ha
  rw [abs_lt]; constructor <;> nlinarith

theorem pe_fdiv_abs_lt {a d B : Int} (hd : 0 < d) (hB : 0 < B) (ha : |a| < B) :
    |a / d| < B := by
  have hmod := Int.mul_ediv_add_emod a d
  have hr0 := Int.emod_nonneg a (ne_of_gt hd)
  have hr1 := Int.emod_lt_of_pos a hd
  have ⟨ha1, ha2⟩ := abs_lt.mp ha
  rw [abs_lt]; constructor <;> nlinarith

/-! ## 2. Cycle Cost Definitions -/

def cPeUp (L : Nat) : Nat := 24 + (3 + 8 * L)
def cPeStep (L : Nat) : Nat := 44 + 25 * L
def cPeSjStep (L : Nat) : Nat := 40 + (120 + 64 * L + L * (13 + 21 * L)) + (4 + 15 * L)
def cPeClr (L : Nat) : Nat := 2 + 16 * (30 + 2 * (3 + 8 * L))
def cPeInit (L : Nat) : Nat := 100 + 2 * (4 + 10 * L) + (3 + 8 * L) + cPeClr L

def cPeFresh1 (d L : Nat) : Nat :=
  160 + 2 * (120 + 64 * L + L * (13 + 21 * L)) +
    (180 + 180 * L + 128 * L * (76 + 40 * L)) +
    (4 + 10 * L) + (4 + 15 * L) + (14 + 10 * L) +
    (3 + 8 * L) + (2 + d * cPeSjStep L) +
    (14 + 10 * (2 * L)) + (4 + 10 * (2 * L)) + (4 + 15 * (2 * L)) +
    (15 + 6 * L + 64 * L * (100 + 66 * L + L * (13 + 21 * L))) +
    cExactRhs L

def cPeFresh2 (L : Nat) : Nat :=
  160 + 2 * (4 + 11 * L) + 2 * (4 + 15 * L) + 5 * (4 + 10 * L) + 2 * (9 + 6 * L) +
    2 * (180 + 180 * L + 128 * L * (76 + 40 * L)) + (14 + 10 * L)

def cPeFresh (d L : Nat) : Nat := cPeFresh1 d L + cPeFresh2 L

def cPeTry (d L : Nat) : Nat :=
  220 + (3 + 8 * L) + (2 + d * cPeSjStep L) +
    5 * (120 + 64 * L + L * (13 + 21 * L)) +
    2 * (4 + 15 * L) + (4 + 15 * (2 * L)) +
    (180 + 180 * L + 128 * L * (76 + 40 * L)) +
    2 * (4 + 10 * L) + (14 + 10 * (2 * L))

def cPeLeaf (d L : Nat) : Nat :=
  32 + d * (14 + 8 * L) + (4 + 10 * L) + d * (16 + 4 * 10 * L)

def cPeEllip (d L : Nat) : Nat :=
  ∑ m ∈ Finset.range (d + 1),
    ellipCoeff (cPeFresh d L) (cPeTry d L + cPeLeaf d L + cPeStep L)
      (cPeTry d L + 8 + cPeStep L) (24 + cPeUp L) (d - 1) m

def cPrimalBlockEnum (d L : Nat) : Nat := cPeInit L + cPeEllip d L

/-! ## 3. Small Verified Leaf Blocks -/

/-- `pe_up` (`1787..1796 → 1281`): `x[j] := 0`, `j := j + 1`, `fresh := 0`. -/
theorem pe_up_block {regions : MemoryRegions} {bBase mBase eBase k L sb tb a c j : Nat}
    {B : Fin k → Fin k → Int}
    (ctx : PrimalEnumCtx regions bBase mBase eBase k L sb tb a c B)
    (hj : j < c) {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1787))
    (hinv : PrimalEnumInv ctx s)
    (h408 : rdW s (sb + 408) = BitVec.ofNat 64 j) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (cPeUp L) (cPeUp L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1281) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (fun addr => InRange addr (eAddr eBase k L 0 j) (eAddr eBase k L 0 j + 8 * L) ∨
        addr = sb + 408 ∨ addr = sb + 416) ∧
      rdW sf (sb + 408) = BitVec.ofNat 64 (j + 1) ∧
      rdW sf (sb + 416) = 0#64 ∧
      peReadE sf eBase k L 0 j = 0 := by
  have hjk : j < k := lt_of_lt_of_le hj ctx.hck
  have hL30 := ctx.hL30; have hk33 := ctx.hk33
  have hh_lt := ctx.hhdr.lt_pow64
  have h408r := ctx.hhdr.slot (off := 51) (by decide)
  have h408w := ctx.hhdr.slot (off := 51) (by decide)
  have h416w := ctx.hhdr.slot (off := 52) (by decide)
  have he_lt : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by have := ctx.he.lt_pow64; nlinarith
  have hej_le := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, hjk⟩)
  have h21 := hinv.2.2.2.2.1
  have h23 := hinv.2.2.2.2.2.2.1
  have h18 := hinv.2.2.1
  have h9 := hinv.2.1
  obtain ⟨a1, ra1, hpca1, hma1, hx5_a1, hra1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1787) (addr := sb + 408) (by omega) hpc dec_1787 (by rw [h21, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx28_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 1788) (rd := .x28) (val := BitVec.ofNat 64 j * BitVec.ofNat 64 (8 * L)) (by omega) hpca1 dec_1788 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_a1, h408, (hra1 .x18 (by decide)).trans h18]) (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx10_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 1789) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 0 j)) (by omega) hpca2 dec_1789 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra2 .x23 (by decide)).trans ((hra1 .x23 (by decide)).trans h23), hx28_a2, pe_bv64_eAddr0_eq (by unfold eAddr at hej_le; simp only [zero_mul, zero_add] at hej_le; omega)]) (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx11_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 1790) (rd := .x11) (val := BitVec.ofNat 64 L) (by omega) hpca3 dec_1790 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra3 .x9 (by decide)).trans ((hra2 .x9 (by decide)).trans ((hra1 .x9 (by decide)).trans h9)), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx1_a5, hra5⟩ := step_jal_ex (regions := regions) (s := a4) (idx := 1791) (target := lbl_bi_zero) (by omega) hpca4 dec_1791 (pc_jal_bwd (off := 2090352) (by decide) (by decide) (by omega) (by simp [lbl_bi_zero])) (by decide)
  have hma5_s : a5.mem = s.mem := hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))
  obtain ⟨z, rz, hpcz, hregz, hmemz, hUz⟩ :=
    run_bi_zero (eAddr_buf ctx.he (Or.inl ⟨by decide, hjk⟩)) (by omega) (by omega) hpca5 hx1_a5
      ((hra5 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans hx10_a3))
      ((hra5 .x11 (by decide)).trans hx11_a4)
  have hcs_z : ∀ r, IsCalleeSaved r → r ≠ .x1 → z.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregz r hn.1).trans ((hra5 r h1).trans ((hra4 r hn.2.2.2.1).trans ((hra3 r hn.2.2.1).trans ((hra2 r hn.2.2.2.2).trans (hra1 r hn.2.1)))))
  have h408_z : rdW z (sb + 408) = BitVec.ofNat 64 j := by
    have hge := eAddr_ge eBase k L 0 j
    rw [hmemz.rdW_eq (by omega) (ctx.he_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))]
    simpa [rdW, MachineState.getMem, hma5_s] using h408
  have h21_z := (hcs_z .x21 (by simp [IsCalleeSaved]) (by decide)).trans h21
  obtain ⟨b1, rb1, hpcb1, hmb1, hx5_b1, hrb1⟩ := step_ld_ex (regions := regions) (s := z) (idx := 1792) (addr := sb + 408) (by omega) hpcz dec_1792 (by rw [h21_z, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
  obtain ⟨b2, rb2, hpcb2, hmb2, hx5_b2, hrb2⟩ := step_alu_ex (regions := regions) (s := b1) (idx := 1793) (rd := .x5) (val := BitVec.ofNat 64 (j + 1)) (by omega) hpcb1 dec_1793 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_b1, h408_z, bv64_add_one (by omega)]) (by decide)
  obtain ⟨b3, rb3, hpcb3, hwrb3, hfrb3, hrb3⟩ := step_sd_ex (regions := regions) (s := b2) (idx := 1794) (addr := sb + 408) (by omega) hpcb2 dec_1794 (by rw [(hrb2 .x21 (by decide)).trans ((hrb1 .x21 (by decide)).trans h21_z), show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408w.1 h408w.2.1 h408w.2.2.1
  obtain ⟨b4, rb4, hpcb4, hwrb4, hfrb4, hrb4⟩ := step_sd_ex (regions := regions) (s := b3) (idx := 1795) (addr := sb + 416) (by omega) hpcb3 dec_1795 (by rw [(hrb3 .x21).trans ((hrb2 .x21 (by decide)).trans ((hrb1 .x21 (by decide)).trans h21_z)), show (416 : BitVec 12) = BitVec.ofNat 12 416 from rfl, bv64_add_sext12_nat (off := 416) (by decide)]) h416w.1 h416w.2.1 h416w.2.2.1
  obtain ⟨b5, rb5, hpcb5, hmb5, hrb5⟩ := step_j_ex (regions := regions) (s := b4) (idx := 1796) (target := 1281) (by omega) hpcb4 dec_1796 (pc_jal_bwd (off := 2095092) (by decide) (by decide) (by omega) (by decide))
  have hcs_b5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → b5.getReg r = s.getReg r := fun r hr h1 => by
    have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrb5 r).trans ((hrb4 r).trans ((hrb3 r).trans ((hrb2 r h5).trans ((hrb1 r h5).trans (hcs_z r hr h1)))))
  have hmem_sf : MemExcept s b5 (fun addr => InRange addr (eAddr eBase k L 0 j) (eAddr eBase k L 0 j + 8 * L) ∨
      addr = sb + 408 ∨ addr = sb + 416) :=
    ((MemExcept.of_mem_eq hma5_s _).trans (MemExcept.of_memOnlyIn hmemz fun addr h1 h2 => Or.inl ⟨h1, h2⟩)).trans
      (fun addr ha hn => by
        rw [show rdW b5 addr = rdW b4 addr by simp [rdW, MachineState.getMem, hmb5],
            hfrb4 addr ha (by omega), hfrb3 addr ha (by omega)]
        simp [rdW, MachineState.getMem, hmb2, hmb1])
  have hr_all := ((GuardedRunsLe.of_exact ((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5)).thenDo rz).thenDo
    (GuardedRunsLe.of_exact ((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5))
  refine ⟨b5, hr_all.mono (by unfold cPeUp; omega) (by simp only [instructionCycles]; unfold cPeUp; omega),
    hpcb5, hcs_b5, hmem_sf,
    by rw [show rdW b5 (sb + 408) = rdW b4 (sb + 408) by simp [rdW, MachineState.getMem, hmb5],
           hfrb4 (sb + 408) (by omega) (by omega), hwrb3, hx5_b2],
    by rw [show rdW b5 (sb + 416) = rdW b4 (sb + 416) by simp [rdW, MachineState.getMem, hmb5], hwrb4, getReg_x0],
    by have hu : getU b5 (eAddr eBase k L 0 j) L = 0 := by
         have hge := eAddr_ge eBase k L 0 j
         rw [show getU b5 (eAddr eBase k L 0 j) L = getU z (eAddr eBase k L 0 j) L from getU_congr fun l hl => by
           rw [show rdW b5 (eAddr eBase k L 0 j + 8 * l) = rdW b4 (eAddr eBase k L 0 j + 8 * l) by simp [rdW, MachineState.getMem, hmb5],
               hfrb4 (eAddr eBase k L 0 j + 8 * l) (by omega) (ctx.he_hdr.elim (fun h => by omega) (fun h => by omega)),
               hfrb3 (eAddr eBase k L 0 j + 8 * l) (by omega) (ctx.he_hdr.elim (fun h => by omega) (fun h => by omega))]
           simp [rdW, MachineState.getMem, hmb2, hmb1], hUz]
       unfold peReadE getS; dsimp only; rw [hu]; simp⟩

/-- `pe_clr` loop (`1238..1256 → 1257`): zeros `x[t]` and `best_x[t]` for `t = cur..c-1`. -/
theorem pe_clear_loop {regions : MemoryRegions} {bBase mBase eBase k L sb tb a c : Nat}
    {B : Fin k → Fin k → Int}
    (ctx : PrimalEnumCtx regions bBase mBase eBase k L sb tb a c B) :
    ∀ (rem t : Nat) (s : State),
      t + rem = c →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 1238) →
      PrimalEnumInv ctx s →
      rdW s (sb + 408) = BitVec.ofNat 64 t →
      (∀ u, a ≤ u → u < t → peReadE s eBase k L 0 u = 0 ∧ peReadE s eBase k L 1 u = 0) →
      ∃ sf : State,
        GuardedRunsLe regions s sf (3 + rem * (30 + 2 * (3 + 8 * L))) (3 + rem * (30 + 2 * (3 + 8 * L))) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1257) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (fun addr => InRange addr eBase (eBase + (5 * k + 1) * (8 * L)) ∨ addr = sb + 408) ∧
        (∀ u, a ≤ u → u < c → peReadE sf eBase k L 0 u = 0 ∧ peReadE sf eBase k L 1 u = 0) := by
  have hL30 := ctx.hL30; have hk33 := ctx.hk33; have hck := ctx.hck
  have hh_lt := ctx.hhdr.lt_pow64
  have he_lt : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by have := ctx.he.lt_pow64; nlinarith
  have h408r := ctx.hhdr.slot (off := 51) (by decide)
  have h408w := ctx.hhdr.slot (off := 51) (by decide)
  have h272r := ctx.hhdr.slot (off := 34) (by decide)
  intro rem
  induction rem with
  | zero =>
    intro t s hsum hpc hinv h408 hclr
    have ht_eq : t = c := by omega
    subst t
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1238) (addr := sb + 408) (by omega) hpc dec_1238 (by rw [hinv.2.2.2.2.1, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 1239) (addr := sb + 272) (by omega) hpc1 dec_1239 (by rw [(hr1 .x21 (by decide)).trans hinv.2.2.2.2.1, show (272 : BitVec 12) = BitVec.ofNat 12 272 from rfl, bv64_add_sext12_nat (off := 272) (by decide)]) h272r.1 h272r.2.1 h272r.2.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2) (idx := 1240) (target := 1257) (by omega) hpc2 dec_1240 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h408), hx6_2, show rdW s1 (sb + 272) = rdW s (sb + 272) by simp [rdW, MachineState.getMem, hm1], hinv.2.2.2.2.2.2.2.2.2.1, enum_bv64_slt_false le_rfl (by omega)]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc2]
          rw [show (68 : BitVec 13) = BitVec.ofNat 13 68 from rfl]
          exact congrArg s2.setPC (pc_branch_fwd (idx := 1240) (target := 1257) (off := 68) (by decide) (by decide)))
    have hmeq : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    refine ⟨s3, (GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).mono (by omega) (by omega), hpc3,
      fun r hr h1 => (hr3 r).trans ((hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))),
      MemExcept.of_mem_eq hmeq _,
      fun u hu1 hu2 => by
        rw [show peReadE s3 eBase k L 0 u = peReadE s eBase k L 0 u from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmeq],
            show peReadE s3 eBase k L 1 u = peReadE s eBase k L 1 u from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmeq]]
        exact hclr u hu1 hu2⟩
  | succ rem ih =>
    intro t s hsum hpc hinv h408 hclr
    have ht_lt : t < c := by omega
    have htk : t < k := lt_of_lt_of_le ht_lt hck
    have he0_le := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, htk⟩)
    have he1_le := eAddr_le_end (eBase := eBase) (L := L) (bank := 1) (Or.inl ⟨by decide, htk⟩)
    have h21 := hinv.2.2.2.2.1; have h23 := hinv.2.2.2.2.2.2.1
    have h18 := hinv.2.2.1; have h9 := hinv.2.1; have h8 := hinv.1
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1238) (addr := sb + 408) (by omega) hpc dec_1238 (by rw [h21, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 1239) (addr := sb + 272) (by omega) hpc1 dec_1239 (by rw [(hr1 .x21 (by decide)).trans h21, show (272 : BitVec 12) = BitVec.ofNat 12 272 from rfl, bv64_add_sext12_nat (off := 272) (by decide)]) h272r.1 h272r.2.1 h272r.2.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2) (idx := 1240) (target := 1241) (by omega) hpc2 dec_1240 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h408), hx6_2, show rdW s1 (sb + 272) = rdW s (sb + 272) by simp [rdW, MachineState.getMem, hm1], hinv.2.2.2.2.2.2.2.2.2.1, enum_bv64_slt_true ht_lt (by omega)]
          simp only [not_true_eq_false, ite_false, hpc2]; exact congrArg s2.setPC (pc_add4 1240))
    -- 1241..1244: bi_zero(&x[t], L)
    obtain ⟨a1, ra1, hpca1, hma1, hx28_a1, hra1⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 1241) (rd := .x28) (val := BitVec.ofNat 64 t * BitVec.ofNat 64 (8 * L)) (by omega) hpc3 dec_1241 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr3 .x5).trans ((hr2 .x5 (by decide)).trans (hx5_1.trans h408)), (hr3 .x18).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans h18))]) (by decide)
    obtain ⟨a2, ra2, hpca2, hma2, hx10_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 1242) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 0 t)) (by omega) hpca1 dec_1242 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra1 .x23 (by decide)).trans ((hr3 .x23).trans ((hr2 .x23 (by decide)).trans ((hr1 .x23 (by decide)).trans h23))), hx28_a1, pe_bv64_eAddr0_eq (by unfold eAddr at he0_le; simp only [zero_mul, zero_add] at he0_le; omega)]) (by decide)
    obtain ⟨a3, ra3, hpca3, hma3, hx11_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 1243) (rd := .x11) (val := BitVec.ofNat 64 L) (by omega) hpca2 dec_1243 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra2 .x9 (by decide)).trans ((hra1 .x9 (by decide)).trans ((hr3 .x9).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans h9)))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx1_a4, hra4⟩ := step_jal_ex (regions := regions) (s := a3) (idx := 1244) (target := lbl_bi_zero) (by omega) hpca3 dec_1244 (pc_jal_bwd (off := 2092540) (by decide) (by decide) (by omega) (by simp [lbl_bi_zero])) (by decide)
    have hma4_s : a4.mem = s.mem := hma4.trans (hma3.trans (hma2.trans (hma1.trans (hm3.trans (hm2.trans hm1)))))
    obtain ⟨z0, rz0, hpcz0, hregz0, hmemz0, hUz0⟩ :=
      run_bi_zero (eAddr_buf ctx.he (Or.inl ⟨by decide, htk⟩)) (by omega) (by omega) hpca4 hx1_a4
        ((hra4 .x10 (by decide)).trans ((hra3 .x10 (by decide)).trans hx10_a2))
        ((hra4 .x11 (by decide)).trans hx11_a3)
    have hcs_z0 : ∀ r, IsCalleeSaved r → r ≠ .x1 → z0.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregz0 r hn.1).trans ((hra4 r h1).trans ((hra3 r hn.2.2.2.2.1).trans ((hra2 r hn.2.2.2.1).trans ((hra1 r hn.2.2.2.2.2).trans ((hr3 r).trans ((hr2 r hn.2.2.1).trans (hr1 r hn.2.1)))))))
    have h408_z0 : rdW z0 (sb + 408) = BitVec.ofNat 64 t := by
      have hge := eAddr_ge eBase k L 0 t
      rw [hmemz0.rdW_eq (by omega) (ctx.he_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))]
      simpa [rdW, MachineState.getMem, hma4_s] using h408
    -- 1245..1252: bi_zero(&best_x[t], L)
    obtain ⟨b1, rb1, hpcb1, hmb1, hx5_b1, hrb1⟩ := step_ld_ex (regions := regions) (s := z0) (idx := 1245) (addr := sb + 408) (by omega) hpcz0 dec_1245 (by rw [(hcs_z0 .x21 (by simp [IsCalleeSaved]) (by decide)).trans h21, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
    obtain ⟨b2, rb2, hpcb2, hmb2, hx28_b2, hrb2⟩ := step_alu_ex (regions := regions) (s := b1) (idx := 1246) (rd := .x28) (val := 1#64) (by omega) hpcb1 dec_1246 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
    obtain ⟨b3, rb3, hpcb3, hmb3, hx28_b3, hrb3⟩ := step_alu_ex (regions := regions) (s := b2) (idx := 1247) (rd := .x28) (val := BitVec.ofNat 64 1 * BitVec.ofNat 64 k) (by omega) hpcb2 dec_1247 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_b2, (hrb2 .x8 (by decide)).trans ((hrb1 .x8 (by decide)).trans ((hcs_z0 .x8 (by simp [IsCalleeSaved]) (by decide)).trans h8))]) (by decide)
    obtain ⟨b4, rb4, hpcb4, hmb4, hx28_b4, hrb4⟩ := step_alu_ex (regions := regions) (s := b3) (idx := 1248) (rd := .x28) (val := BitVec.ofNat 64 1 * BitVec.ofNat 64 k + BitVec.ofNat 64 t) (by omega) hpcb3 dec_1248 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_b3, (hrb3 .x5 (by decide)).trans ((hrb2 .x5 (by decide)).trans (hx5_b1.trans h408_z0))]) (by decide)
    obtain ⟨b5, rb5, hpcb5, hmb5, hx28_b5, hrb5⟩ := step_alu_ex (regions := regions) (s := b4) (idx := 1249) (rd := .x28) (val := (BitVec.ofNat 64 1 * BitVec.ofNat 64 k + BitVec.ofNat 64 t) * BitVec.ofNat 64 (8 * L)) (by omega) hpcb4 dec_1249 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_b4, (hrb4 .x18 (by decide)).trans ((hrb3 .x18 (by decide)).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans ((hcs_z0 .x18 (by simp [IsCalleeSaved]) (by decide)).trans h18))))]) (by decide)
    obtain ⟨b6, rb6, hpcb6, hmb6, hx10_b6, hrb6⟩ := step_alu_ex (regions := regions) (s := b5) (idx := 1250) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 1 t)) (by omega) hpcb5 dec_1250 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb5 .x23 (by decide)).trans ((hrb4 .x23 (by decide)).trans ((hrb3 .x23 (by decide)).trans ((hrb2 .x23 (by decide)).trans ((hrb1 .x23 (by decide)).trans ((hcs_z0 .x23 (by simp [IsCalleeSaved]) (by decide)).trans h23))))), hx28_b5, pe_bv64_eAddr_eq (by unfold eAddr at he1_le; omega)]) (by decide)
    obtain ⟨b7, rb7, hpcb7, hmb7, hx11_b7, hrb7⟩ := step_alu_ex (regions := regions) (s := b6) (idx := 1251) (rd := .x11) (val := BitVec.ofNat 64 L) (by omega) hpcb6 dec_1251 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrb6 .x9 (by decide)).trans ((hrb5 .x9 (by decide)).trans ((hrb4 .x9 (by decide)).trans ((hrb3 .x9 (by decide)).trans ((hrb2 .x9 (by decide)).trans ((hrb1 .x9 (by decide)).trans ((hcs_z0 .x9 (by simp [IsCalleeSaved]) (by decide)).trans h9)))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨b8, rb8, hpcb8, hmb8, hx1_b8, hrb8⟩ := step_jal_ex (regions := regions) (s := b7) (idx := 1252) (target := lbl_bi_zero) (by omega) hpcb7 dec_1252 (pc_jal_bwd (off := 2092508) (by decide) (by decide) (by omega) (by simp [lbl_bi_zero])) (by decide)
    have hmb8_z0 : b8.mem = z0.mem := hmb8.trans (hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1))))))
    obtain ⟨z1, rz1, hpcz1, hregz1, hmemz1, hUz1⟩ :=
      run_bi_zero (eAddr_buf ctx.he (Or.inl ⟨by decide, htk⟩)) (by omega) (by omega) hpcb8 hx1_b8
        ((hrb8 .x10 (by decide)).trans ((hrb7 .x10 (by decide)).trans hx10_b6))
        ((hrb8 .x11 (by decide)).trans hx11_b7)
    have hcs_z1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → z1.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregz1 r hn.1).trans ((hrb8 r h1).trans ((hrb7 r hn.2.2.2.1).trans ((hrb6 r hn.2.2.1).trans ((hrb5 r hn.2.2.2.2).trans ((hrb4 r hn.2.2.2.2).trans ((hrb3 r hn.2.2.2.2).trans ((hrb2 r hn.2.2.2.2).trans ((hrb1 r hn.2.1).trans (hcs_z0 r hr h1)))))))))
    have h408_z1 : rdW z1 (sb + 408) = BitVec.ofNat 64 t := by
      have hge := eAddr_ge eBase k L 1 t
      rw [hmemz1.rdW_eq (by omega) (ctx.he_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))]
      simpa [rdW, MachineState.getMem, hmb8_z0] using h408_z0
    -- 1253..1256: t := t + 1; j 1238
    have h21_z1 := (hcs_z1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans h21
    obtain ⟨c1, rc1, hpcc1, hmc1, hx5_c1, hrc1⟩ := step_ld_ex (regions := regions) (s := z1) (idx := 1253) (addr := sb + 408) (by omega) hpcz1 dec_1253 (by rw [h21_z1, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
    obtain ⟨c2, rc2, hpcc2, hmc2, hx5_c2, hrc2⟩ := step_alu_ex (regions := regions) (s := c1) (idx := 1254) (rd := .x5) (val := BitVec.ofNat 64 (t + 1)) (by omega) hpcc1 dec_1254 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_c1, h408_z1, bv64_add_one (by omega)]) (by decide)
    obtain ⟨c3, rc3, hpcc3, hwrc3, hfrc3, hrc3⟩ := step_sd_ex (regions := regions) (s := c2) (idx := 1255) (addr := sb + 408) (by omega) hpcc2 dec_1255 (by rw [(hrc2 .x21 (by decide)).trans ((hrc1 .x21 (by decide)).trans h21_z1), show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408w.1 h408w.2.1 h408w.2.2.1
    obtain ⟨c4, rc4, hpcc4, hmc4, hrc4⟩ := step_j_ex (regions := regions) (s := c3) (idx := 1256) (target := 1238) (by omega) hpcc3 dec_1256 (pc_jal_bwd (off := 2097080) (by decide) (by decide) (by omega) (by decide))
    have hcs_c4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → c4.getReg r = s.getReg r := fun r hr h1 => by
      have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrc4 r).trans ((hrc3 r).trans ((hrc2 r h5).trans ((hrc1 r h5).trans (hcs_z1 r hr h1))))
    have hmem_c4_s : MemExcept s c4 (fun addr => InRange addr eBase (eBase + (5 * k + 1) * (8 * L)) ∨ addr = sb + 408) :=
      ((MemExcept.of_mem_eq hma4_s _).trans (MemExcept.of_memOnlyIn hmemz0 fun addr h1 h2 => Or.inl ⟨(eAddr_ge eBase k L 0 t).trans h1, h2.trans_le he0_le⟩)).trans
        ((MemExcept.of_mem_eq hmb8_z0 _).trans ((MemExcept.of_memOnlyIn hmemz1 fun addr h1 h2 => Or.inl ⟨(eAddr_ge eBase k L 1 t).trans h1, h2.trans_le he1_le⟩).trans
          (fun addr ha hn => by rw [show rdW c4 addr = rdW c3 addr by simp [rdW, MachineState.getMem, hmc4], hfrc3 addr ha (by omega)]; simp [rdW, MachineState.getMem, hmc2, hmc1])))
    have hinv_c4 : PrimalEnumInv ctx c4 :=
      peInv_preserve ctx hinv hcs_c4 (hmem_c4_s.mono fun addr ha =>
        ⟨ha.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (by simp [EnumHdr, h]))),
         ha.elim (fun h => ctx.he_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)) (fun h => by omega)⟩)
    have hclr_c4 : ∀ u, a ≤ u → u < t + 1 → peReadE c4 eBase k L 0 u = 0 ∧ peReadE c4 eBase k L 1 u = 0 := by
      intro u hu1 hu2
      by_cases heq : u = t
      · subst u
        constructor
        · have hu0 : getU c4 (eAddr eBase k L 0 t) L = 0 := by
            have hd := eAddr_disj (eBase := eBase) (L := L) (b1 := 0) (b2 := 1) (Or.inl ⟨by decide, htk⟩) (Or.inl ⟨by decide, htk⟩) (Or.inl (by decide))
            have hge := eAddr_ge eBase k L 0 t
            rw [show getU c4 (eAddr eBase k L 0 t) L = getU z0 (eAddr eBase k L 0 t) L from getU_congr fun l hl => by
              rw [show rdW c4 (eAddr eBase k L 0 t + 8 * l) = rdW c3 (eAddr eBase k L 0 t + 8 * l) by simp [rdW, MachineState.getMem, hmc4],
                  hfrc3 (eAddr eBase k L 0 t + 8 * l) (by omega) (ctx.he_hdr.elim (fun h => by omega) (fun h => by omega)),
                  show rdW c2 (eAddr eBase k L 0 t + 8 * l) = rdW z1 (eAddr eBase k L 0 t + 8 * l) by simp [rdW, MachineState.getMem, hmc2, hmc1],
                  hmemz1.rdW_eq (by omega) (by omega)]
              simp [rdW, MachineState.getMem, hmb8_z0], hUz0]
          unfold peReadE getS; dsimp only; rw [hu0]; simp
        · have hu1' : getU c4 (eAddr eBase k L 1 t) L = 0 := by
            have hge := eAddr_ge eBase k L 1 t
            rw [show getU c4 (eAddr eBase k L 1 t) L = getU z1 (eAddr eBase k L 1 t) L from getU_congr fun l hl => by
              rw [show rdW c4 (eAddr eBase k L 1 t + 8 * l) = rdW c3 (eAddr eBase k L 1 t + 8 * l) by simp [rdW, MachineState.getMem, hmc4],
                  hfrc3 (eAddr eBase k L 1 t + 8 * l) (by omega) (ctx.he_hdr.elim (fun h => by omega) (fun h => by omega))]
              simp [rdW, MachineState.getMem, hmc2, hmc1], hUz1]
          unfold peReadE getS; dsimp only; rw [hu1']; simp
      · have hlt : u < t := by omega
        have huk : u < k := by omega
        have hprev := hclr u hu1 hlt
        constructor
        · rw [show peReadE c4 eBase k L 0 u = peReadE s eBase k L 0 u from getS_congr fun l hl => by
            have hd0 := eAddr_disj (eBase := eBase) (L := L) (b1 := 0) (b2 := 0) (Or.inl ⟨by decide, huk⟩) (Or.inl ⟨by decide, htk⟩) (Or.inr (by omega))
            have hd1 := eAddr_disj (eBase := eBase) (L := L) (b1 := 0) (b2 := 1) (Or.inl ⟨by decide, huk⟩) (Or.inl ⟨by decide, htk⟩) (Or.inl (by decide))
            have hge := eAddr_ge eBase k L 0 u; have hle := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, huk⟩)
            rw [show rdW c4 (eAddr eBase k L 0 u + 8 * l) = rdW c3 (eAddr eBase k L 0 u + 8 * l) by simp [rdW, MachineState.getMem, hmc4],
                hfrc3 (eAddr eBase k L 0 u + 8 * l) (by omega) (ctx.he_hdr.elim (fun h => by omega) (fun h => by omega)),
                show rdW c2 (eAddr eBase k L 0 u + 8 * l) = rdW z1 (eAddr eBase k L 0 u + 8 * l) by simp [rdW, MachineState.getMem, hmc2, hmc1],
                hmemz1.rdW_eq (by omega) (by omega),
                show rdW b8 (eAddr eBase k L 0 u + 8 * l) = rdW z0 (eAddr eBase k L 0 u + 8 * l) by simp [rdW, MachineState.getMem, hmb8_z0],
                hmemz0.rdW_eq (by omega) (by omega)]
            simp [rdW, MachineState.getMem, hma4_s]]; exact hprev.1
        · rw [show peReadE c4 eBase k L 1 u = peReadE s eBase k L 1 u from getS_congr fun l hl => by
            have hd0 := eAddr_disj (eBase := eBase) (L := L) (b1 := 1) (b2 := 0) (Or.inl ⟨by decide, huk⟩) (Or.inl ⟨by decide, htk⟩) (Or.inl (by decide))
            have hd1 := eAddr_disj (eBase := eBase) (L := L) (b1 := 1) (b2 := 1) (Or.inl ⟨by decide, huk⟩) (Or.inl ⟨by decide, htk⟩) (Or.inr (by omega))
            have hge := eAddr_ge eBase k L 1 u; have hle := eAddr_le_end (eBase := eBase) (L := L) (bank := 1) (Or.inl ⟨by decide, huk⟩)
            rw [show rdW c4 (eAddr eBase k L 1 u + 8 * l) = rdW c3 (eAddr eBase k L 1 u + 8 * l) by simp [rdW, MachineState.getMem, hmc4],
                hfrc3 (eAddr eBase k L 1 u + 8 * l) (by omega) (ctx.he_hdr.elim (fun h => by omega) (fun h => by omega)),
                show rdW c2 (eAddr eBase k L 1 u + 8 * l) = rdW z1 (eAddr eBase k L 1 u + 8 * l) by simp [rdW, MachineState.getMem, hmc2, hmc1],
                hmemz1.rdW_eq (by omega) (by omega),
                show rdW b8 (eAddr eBase k L 1 u + 8 * l) = rdW z0 (eAddr eBase k L 1 u + 8 * l) by simp [rdW, MachineState.getMem, hmb8_z0],
                hmemz0.rdW_eq (by omega) (by omega)]
            simp [rdW, MachineState.getMem, hma4_s]]; exact hprev.2
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hclrf⟩ :=
      ih (t + 1) c4 (by omega) hpcc4 hinv_c4
        (by rw [show rdW c4 (sb + 408) = rdW c3 (sb + 408) by simp [rdW, MachineState.getMem, hmc4], hwrc3, hx5_c2])
        hclr_c4
    have r_step := (((GuardedRunsLe.of_exact ((((((r1.thenDo r2).thenDo r3).thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4)).thenDo rz0).thenDo
      ((GuardedRunsLe.of_exact (((((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8)).thenDo rz1)).thenDo
      (GuardedRunsLe.of_exact (((rc1.thenDo rc2).thenDo rc3).thenDo rc4))
    exact ⟨sf, (r_step.thenDo rf).mono (by rw [Nat.succ_mul, hL30]; omega) (by simp only [instructionCycles]; rw [Nat.succ_mul, hL30]; omega),
      hpcf, fun r hr h1 => (hregf r hr h1).trans (hcs_c4 r hr h1), hmem_c4_s.trans hmemf, hclrf⟩

/-- `pe_step` (`1548..1567`): increments `x[j]` by `1` and branches to `1568` if `x[j] ≤ hi[j]`,
else jumps to `pe_up` (`1787`). -/
theorem pe_step_block {regions : MemoryRegions} {bBase mBase eBase k L sb tb a c j : Nat}
    {B : Fin k → Fin k → Int}
    (ctx : PrimalEnumCtx regions bBase mBase eBase k L sb tb a c B)
    (hj : j < c) {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1548))
    (hinv : PrimalEnumInv ctx s)
    (h408 : rdW s (sb + 408) = BitVec.ofNat 64 j)
    (hfit : |peReadE s eBase k L 0 j + 1| < 2 ^ (64 * L - 1)) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (cPeStep L) (cPeStep L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * (if peReadE s eBase k L 3 j < peReadE s eBase k L 0 j + 1 then 1787 else 1568)) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemOnlyIn s sf (eAddr eBase k L 0 j) (eAddr eBase k L 0 j + 8 * L) ∧
      peReadE sf eBase k L 0 j = peReadE s eBase k L 0 j + 1 := by
  have hjk : j < k := lt_of_lt_of_le hj ctx.hck
  have hL30 := ctx.hL30; have hk33 := ctx.hk33
  have hh_lt := ctx.hhdr.lt_pow64
  have h408r := ctx.hhdr.slot (off := 51) (by decide)
  have he_lt : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by have := ctx.he.lt_pow64; nlinarith
  have he0_le := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, hjk⟩)
  have he3_le := eAddr_le_end (eBase := eBase) (L := L) (bank := 3) (Or.inl ⟨by decide, hjk⟩)
  have h21 := hinv.2.2.2.2.1; have h23 := hinv.2.2.2.2.2.2.1
  have h22 := hinv.2.2.2.2.2.1; have h18 := hinv.2.2.1; have h9 := hinv.2.1; have h8 := hinv.1
  -- 1548..1556: bi_add(&x[j], &x[j], &T_ONE, L)
  obtain ⟨a1, ra1, hpca1, hma1, hx5_a1, hra1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1548) (addr := sb + 408) (by omega) hpc dec_1548 (by rw [h21, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx28_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 1549) (rd := .x28) (val := BitVec.ofNat 64 j * BitVec.ofNat 64 (8 * L)) (by omega) hpca1 dec_1549 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_a1, h408, (hra1 .x18 (by decide)).trans h18]) (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx10_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 1550) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 0 j)) (by omega) hpca2 dec_1550 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra2 .x23 (by decide)).trans ((hra1 .x23 (by decide)).trans h23), hx28_a2, pe_bv64_eAddr0_eq (by unfold eAddr at he0_le; simp only [zero_mul, zero_add] at he0_le; omega)]) (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx11_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 1551) (rd := .x11) (val := BitVec.ofNat 64 (eAddr eBase k L 0 j)) (by omega) hpca3 dec_1551 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a3, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx12_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 1552) (rd := .x12) (val := 30#64) (by omega) hpca4 dec_1552 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨a6, ra6, hpca6, hma6, hx12_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 1553) (rd := .x12) (val := BitVec.ofNat 64 (30 * (8 * L))) (by omega) hpca5 dec_1553 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx12_a5, (hra5 .x18 (by decide)).trans ((hra4 .x18 (by decide)).trans ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans h18)))), show (30#64 : BitVec 64) = BitVec.ofNat 64 30 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨a7, ra7, hpca7, hma7, hx12_a7, hra7⟩ := step_alu_ex (regions := regions) (s := a6) (idx := 1554) (rd := .x12) (val := BitVec.ofNat 64 (tb + 30 * (8 * L))) (by omega) hpca6 dec_1554 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra6 .x22 (by decide)).trans ((hra5 .x22 (by decide)).trans ((hra4 .x22 (by decide)).trans ((hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans h22))))), hx12_a6, bv64_add]) (by decide)
  obtain ⟨a8, ra8, hpca8, hma8, hx13_a8, hra8⟩ := step_alu_ex (regions := regions) (s := a7) (idx := 1555) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpca7 dec_1555 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra7 .x9 (by decide)).trans ((hra6 .x9 (by decide)).trans ((hra5 .x9 (by decide)).trans ((hra4 .x9 (by decide)).trans ((hra3 .x9 (by decide)).trans ((hra2 .x9 (by decide)).trans ((hra1 .x9 (by decide)).trans h9)))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨a9, ra9, hpca9, hma9, hx1_a9, hra9⟩ := step_jal_ex (regions := regions) (s := a8) (idx := 1556) (target := lbl_bi_add) (by omega) hpca8 dec_1556 (pc_jal_bwd (off := 2091460) (by decide) (by decide) (by omega) (by simp [lbl_bi_add])) (by decide)
  have hma9_s : a9.mem = s.mem := hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))))
  have hdisj_t1 : eAddr eBase k L 0 j + 8 * L ≤ tb + 30 * (8 * L) ∨ tb + 30 * (8 * L) + 8 * L ≤ eAddr eBase k L 0 j := by
    have hge := eAddr_ge eBase k L 0 j
    rcases ctx.he_tb with h1|h1
    · left; omega
    · right; omega
  obtain ⟨ad, rad, hpcad, hregad, hmemad, hUad⟩ :=
    run_bi_add (eAddr_buf ctx.he (Or.inl ⟨by decide, hjk⟩)) (eAddr_buf ctx.he (Or.inl ⟨by decide, hjk⟩)).toRead ctx.h_tone
      (Or.inl rfl) (Or.inr hdisj_t1) (by omega) (by omega) hpca9 hx1_a9
      ((hra9 .x10 (by decide)).trans ((hra8 .x10 (by decide)).trans ((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans hx10_a3))))))
      ((hra9 .x11 (by decide)).trans ((hra8 .x11 (by decide)).trans ((hra7 .x11 (by decide)).trans ((hra6 .x11 (by decide)).trans ((hra5 .x11 (by decide)).trans hx11_a4)))))
      ((hra9 .x12 (by decide)).trans ((hra8 .x12 (by decide)).trans hx12_a7))
      ((hra9 .x13 (by decide)).trans hx13_a8)
  have hcs_ad : ∀ r, IsCalleeSaved r → r ≠ .x1 → ad.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregad r hn.1).trans ((hra9 r h1).trans ((hra8 r hn.2.2.2.2.2.1).trans ((hra7 r hn.2.2.2.2.1).trans ((hra6 r hn.2.2.2.2.1).trans ((hra5 r hn.2.2.2.2.1).trans ((hra4 r hn.2.2.2.1).trans ((hra3 r hn.2.2.1).trans ((hra2 r hn.2.2.2.2.2.2).trans (hra1 r hn.2.1)))))))))
  have hval : peReadE ad eBase k L 0 j = peReadE s eBase k L 0 j + 1 := by
    have ha : getS a9 (eAddr eBase k L 0 j) L = peReadE s eBase k L 0 j := getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma9_s]
    have hb : getS a9 (tb + 30 * (8 * L)) L = 1 := (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma9_s]).trans hinv.2.2.2.2.2.2.2.2.2.2.2.1
    have habs := abs_lt.mp hfit
    have hres := getS_add_of_getU (by omega : 0 < L) hUad (by rw [ha, hb]; exact habs.1.le) (by rw [ha, hb]; exact habs.2)
    unfold peReadE; rwa [ha, hb] at hres
  -- 1557..1567: bi_cmp_s(&x[j], &hi[j], L); BLT x0, x10, 1787
  have h21_ad := (hcs_ad .x21 (by simp [IsCalleeSaved]) (by decide)).trans h21
  have h23_ad := (hcs_ad .x23 (by simp [IsCalleeSaved]) (by decide)).trans h23
  have h18_ad := (hcs_ad .x18 (by simp [IsCalleeSaved]) (by decide)).trans h18
  have h9_ad := (hcs_ad .x9 (by simp [IsCalleeSaved]) (by decide)).trans h9
  have h8_ad := (hcs_ad .x8 (by simp [IsCalleeSaved]) (by decide)).trans h8
  have h408_ad : rdW ad (sb + 408) = BitVec.ofNat 64 j := by
    have hge := eAddr_ge eBase k L 0 j
    rw [hmemad.rdW_eq (by omega) (ctx.he_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))]
    simpa [rdW, MachineState.getMem, hma9_s] using h408
  obtain ⟨c1, rc1, hpcc1, hmc1, hx5_c1, hrc1⟩ := step_ld_ex (regions := regions) (s := ad) (idx := 1557) (addr := sb + 408) (by omega) hpcad dec_1557 (by rw [h21_ad, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx28_c2, hrc2⟩ := step_alu_ex (regions := regions) (s := c1) (idx := 1558) (rd := .x28) (val := BitVec.ofNat 64 j * BitVec.ofNat 64 (8 * L)) (by omega) hpcc1 dec_1558 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_c1, h408_ad, (hrc1 .x18 (by decide)).trans h18_ad]) (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx10_c3, hrc3⟩ := step_alu_ex (regions := regions) (s := c2) (idx := 1559) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 0 j)) (by omega) hpcc2 dec_1559 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc2 .x23 (by decide)).trans ((hrc1 .x23 (by decide)).trans h23_ad), hx28_c2, pe_bv64_eAddr0_eq (by unfold eAddr at he0_le; simp only [zero_mul, zero_add] at he0_le; omega)]) (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx28_c4, hrc4⟩ := step_alu_ex (regions := regions) (s := c3) (idx := 1560) (rd := .x28) (val := 3#64) (by omega) hpcc3 dec_1560 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨c5, rc5, hpcc5, hmc5, hx28_c5, hrc5⟩ := step_alu_ex (regions := regions) (s := c4) (idx := 1561) (rd := .x28) (val := BitVec.ofNat 64 3 * BitVec.ofNat 64 k) (by omega) hpcc4 dec_1561 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_c4, (hrc4 .x8 (by decide)).trans ((hrc3 .x8 (by decide)).trans ((hrc2 .x8 (by decide)).trans ((hrc1 .x8 (by decide)).trans h8_ad)))]) (by decide)
  obtain ⟨c6, rc6, hpcc6, hmc6, hx28_c6, hrc6⟩ := step_alu_ex (regions := regions) (s := c5) (idx := 1562) (rd := .x28) (val := BitVec.ofNat 64 3 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) (by omega) hpcc5 dec_1562 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_c5, (hrc5 .x5 (by decide)).trans ((hrc4 .x5 (by decide)).trans ((hrc3 .x5 (by decide)).trans ((hrc2 .x5 (by decide)).trans (hx5_c1.trans h408_ad))))]) (by decide)
  obtain ⟨c7, rc7, hpcc7, hmc7, hx28_c7, hrc7⟩ := step_alu_ex (regions := regions) (s := c6) (idx := 1563) (rd := .x28) (val := (BitVec.ofNat 64 3 * BitVec.ofNat 64 k + BitVec.ofNat 64 j) * BitVec.ofNat 64 (8 * L)) (by omega) hpcc6 dec_1563 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_c6, (hrc6 .x18 (by decide)).trans ((hrc5 .x18 (by decide)).trans ((hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans h18_ad)))))]) (by decide)
  obtain ⟨c8, rc8, hpcc8, hmc8, hx11_c8, hrc8⟩ := step_alu_ex (regions := regions) (s := c7) (idx := 1564) (rd := .x11) (val := BitVec.ofNat 64 (eAddr eBase k L 3 j)) (by omega) hpcc7 dec_1564 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc7 .x23 (by decide)).trans ((hrc6 .x23 (by decide)).trans ((hrc5 .x23 (by decide)).trans ((hrc4 .x23 (by decide)).trans ((hrc3 .x23 (by decide)).trans ((hrc2 .x23 (by decide)).trans ((hrc1 .x23 (by decide)).trans h23_ad)))))), hx28_c7, pe_bv64_eAddr_eq (by unfold eAddr at he3_le; omega)]) (by decide)
  obtain ⟨c9, rc9, hpcc9, hmc9, hx12_c9, hrc9⟩ := step_alu_ex (regions := regions) (s := c8) (idx := 1565) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcc8 dec_1565 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc8 .x9 (by decide)).trans ((hrc7 .x9 (by decide)).trans ((hrc6 .x9 (by decide)).trans ((hrc5 .x9 (by decide)).trans ((hrc4 .x9 (by decide)).trans ((hrc3 .x9 (by decide)).trans ((hrc2 .x9 (by decide)).trans ((hrc1 .x9 (by decide)).trans h9_ad))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨c10, rc10, hpcc10, hmc10, hx1_c10, hrc10⟩ := step_jal_ex (regions := regions) (s := c9) (idx := 1566) (target := lbl_bi_cmp_s) (by omega) hpcc9 dec_1566 (pc_jal_bwd (off := 2091612) (by decide) (by decide) (by omega) (by simp [lbl_bi_cmp_s])) (by decide)
  have hmc10_ad : c10.mem = ad.mem := hmc10.trans (hmc9.trans (hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1))))))))
  obtain ⟨cmp, rcmp, hpccmp, hmemcmp, hregcmp, hx10_cmp⟩ :=
    run_bi_cmp_s (eAddr_buf ctx.he (bank := 0) (Or.inl ⟨by decide, hjk⟩)).toRead (eAddr_buf ctx.he (bank := 3) (Or.inl ⟨by decide, hjk⟩)).toRead
      (by omega) (by omega) (by omega) hpcc10 hx1_c10
      ((hrc10 .x10 (by decide)).trans ((hrc9 .x10 (by decide)).trans ((hrc8 .x10 (by decide)).trans ((hrc7 .x10 (by decide)).trans ((hrc6 .x10 (by decide)).trans ((hrc5 .x10 (by decide)).trans ((hrc4 .x10 (by decide)).trans hx10_c3)))))))
      ((hrc10 .x11 (by decide)).trans ((hrc9 .x11 (by decide)).trans hx11_c8))
      ((hrc10 .x12 (by decide)).trans hx12_c9)
  have hcs_cmp : ∀ r, IsCalleeSaved r → r ≠ .x1 → cmp.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregcmp r hn.1 hn.2.2.1).trans ((hrc10 r h1).trans ((hrc9 r hn.2.2.2.2.1).trans ((hrc8 r hn.2.2.2.1).trans ((hrc7 r hn.2.2.2.2.2).trans ((hrc6 r hn.2.2.2.2.2).trans ((hrc5 r hn.2.2.2.2.2).trans ((hrc4 r hn.2.2.2.2.2).trans ((hrc3 r hn.2.2.1).trans ((hrc2 r hn.2.2.2.2.2).trans ((hrc1 r hn.2.1).trans (hcs_ad r hr h1)))))))))))
  have hhi_eq : getS c10 (eAddr eBase k L 3 j) L = peReadE s eBase k L 3 j := by
    have hd := eAddr_disj (eBase := eBase) (L := L) (b1 := 0) (b2 := 3) (Or.inl ⟨by decide, hjk⟩) (Or.inl ⟨by decide, hjk⟩) (Or.inl (by decide))
    exact getS_congr fun l hl => by
      rw [pe_rdW_of_mem_eq hmc10_ad, hmemad.rdW_eq (by omega) (hd.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))]
      simp [rdW, MachineState.getMem, hma9_s]
  have hx_eq : getS c10 (eAddr eBase k L 0 j) L = peReadE s eBase k L 0 j + 1 := by
    rw [show getS c10 _ L = getS ad _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmc10_ad]]; exact hval
  have r_pre := (((GuardedRunsLe.of_exact ((((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9)).thenDo rad).thenDo
    (GuardedRunsLe.of_exact (((((((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7).thenDo rc8).thenDo rc9).thenDo rc10))).thenDo rcmp
  have hmem_cmp : MemOnlyIn s cmp (eAddr eBase k L 0 j) (eAddr eBase k L 0 j + 8 * L) :=
    (MemOnlyIn.of_mem_eq hma9_s _ _).trans (hmemad.trans (MemOnlyIn.of_mem_eq (hmemcmp.trans hmc10_ad) _ _))
  by_cases hgt : peReadE s eBase k L 3 j < peReadE s eBase k L 0 j + 1
  · have hx10_pos : cmp.getReg .x10 = 1#64 := by rw [hx10_cmp, hx_eq, hhi_eq, ite_eq_right (by omega), ite_eq_left hgt]
    obtain ⟨e1, re1, hpce1, hme1, hre1⟩ := step_br_ex (regions := regions) (s := cmp) (idx := 1567) (target := 1787) (by omega) hpccmp dec_1567 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [getReg_x0, hx10_pos, show (0#64 : BitVec 64).slt 1#64 = true by decide]
          simp only [ite_true, hpccmp]
          rw [show (880 : BitVec 13) = BitVec.ofNat 13 880 from rfl]
          exact congrArg cmp.setPC (pc_branch_fwd (idx := 1567) (target := 1787) (off := 880) (by decide) (by decide)))
    refine ⟨e1, (r_pre.thenDo (GuardedRunsLe.of_exact re1)).mono (by unfold cPeStep; omega) (by simp only [instructionCycles]; unfold cPeStep; omega),
      by simp [hgt, hpce1], fun r hr h1 => (hre1 r).trans (hcs_cmp r hr h1),
      hmem_cmp.trans (MemOnlyIn.of_mem_eq hme1 _ _),
      by rw [show peReadE e1 eBase k L 0 j = peReadE ad eBase k L 0 j from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hme1, hmemcmp, hmc10_ad], hval]⟩
  · have hx10_le : cmp.getReg .x10 = (if peReadE s eBase k L 0 j + 1 < peReadE s eBase k L 3 j then BitVec.ofInt 64 (-1) else 0#64) := by
      rw [hx10_cmp, hx_eq, hhi_eq]; split_ifs with h1 h2 <;> first | rfl | omega
    obtain ⟨e1, re1, hpce1, hme1, hre1⟩ := step_br_ex (regions := regions) (s := cmp) (idx := 1567) (target := 1568) (by omega) hpccmp dec_1567 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [getReg_x0, hx10_le]; by_cases hlt : peReadE s eBase k L 0 j + 1 < peReadE s eBase k L 3 j <;> simp only [hlt, ite_true, ite_false, show (0#64 : BitVec 64).slt (BitVec.ofInt 64 (-1)) = false by decide, show (0#64 : BitVec 64).slt 0#64 = false by decide, Bool.false_eq_true, hpccmp]; all_goals exact congrArg cmp.setPC (pc_add4 1567))
    exact ⟨e1, (r_pre.thenDo (GuardedRunsLe.of_exact re1)).mono (by unfold cPeStep; omega) (by simp only [instructionCycles]; unfold cPeStep; omega),
      by simp [hgt, hpce1], fun r hr h1 => (hre1 r).trans (hcs_cmp r hr h1),
      hmem_cmp.trans (MemOnlyIn.of_mem_eq hme1 _ _),
      by rw [show peReadE e1 eBase k L 0 j = peReadE ad eBase k L 0 j from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hme1, hmemcmp, hmc10_ad], hval]⟩

open Classical in
/-- `pe_leaf` nonzero check loop (`1746..1757`): branches to `1758` on first `x[t] ≠ 0`,
else falls through to `1548` (`pe_step`) when `t = c`. -/
theorem pe_nz_loop {regions : MemoryRegions} {bBase mBase eBase k L sb tb a c : Nat}
    {B : Fin k → Fin k → Int}
    (ctx : PrimalEnumCtx regions bBase mBase eBase k L sb tb a c B) :
    ∀ (rem t : Nat) (s : State),
      t + rem = c →
      a ≤ t →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 1746) →
      PrimalEnumInv ctx s →
      rdW s (sb + 424) = BitVec.ofNat 64 t →
      (∀ u, a ≤ u → u < t → peReadE s eBase k L 0 u = 0) →
      ∃ sf : State,
        GuardedRunsLe regions s sf (3 + rem * (18 + 8 * L)) (3 + rem * (18 + 8 * L)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * (if ∃ u, a ≤ u ∧ u < c ∧ peReadE s eBase k L 0 u ≠ 0 then 1758 else 1548)) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (fun addr => addr = sb + 424) := by
  have hL30 := ctx.hL30; have hk33 := ctx.hk33; have hck := ctx.hck
  have hh_lt := ctx.hhdr.lt_pow64
  have he_lt : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by have := ctx.he.lt_pow64; nlinarith
  have h424r := ctx.hhdr.slot (off := 53) (by decide)
  have h424w := ctx.hhdr.slot (off := 53) (by decide)
  have h272r := ctx.hhdr.slot (off := 34) (by decide)
  intro rem
  induction rem with
  | zero =>
    intro t s hsum hat hpc hinv h424 hprev
    have ht_eq : t = c := by omega
    subst t
    have hnone : ¬∃ u, a ≤ u ∧ u < c ∧ peReadE s eBase k L 0 u ≠ 0 := fun ⟨u, h1, h2, h3⟩ => h3 (hprev u h1 h2)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1746) (addr := sb + 424) (by omega) hpc dec_1746 (by rw [hinv.2.2.2.2.1, show (424 : BitVec 12) = BitVec.ofNat 12 424 from rfl, bv64_add_sext12_nat (off := 424) (by decide)]) h424r.1 h424r.2.1 h424r.2.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 1747) (addr := sb + 272) (by omega) hpc1 dec_1747 (by rw [(hr1 .x21 (by decide)).trans hinv.2.2.2.2.1, show (272 : BitVec 12) = BitVec.ofNat 12 272 from rfl, bv64_add_sext12_nat (off := 272) (by decide)]) h272r.1 h272r.2.1 h272r.2.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2) (idx := 1748) (target := 1548) (by omega) hpc2 dec_1748 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h424), hx6_2, show rdW s1 (sb + 272) = rdW s (sb + 272) by simp [rdW, MachineState.getMem, hm1], hinv.2.2.2.2.2.2.2.2.2.1, enum_bv64_slt_false le_rfl (by omega)]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc2]
          rw [show (7392 : BitVec 13) = BitVec.ofNat 13 7392 from rfl]
          exact congrArg s2.setPC (pe_pc_branch_bwd (idx := 1748) (target := 1548) (off := 7392) (by decide) (by decide) (by omega) (by decide)))
    exact ⟨s3, (GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).mono (by omega) (by omega),
      by simp [hnone, hpc3],
      fun r hr h1 => (hr3 r).trans ((hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))),
      MemExcept.of_mem_eq (hm3.trans (hm2.trans hm1)) _⟩
  | succ rem ih =>
    intro t s hsum hat hpc hinv h424 hprev
    have ht_lt : t < c := by omega
    have htk : t < k := lt_of_lt_of_le ht_lt hck
    have he0_le := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, htk⟩)
    have h21 := hinv.2.2.2.2.1; have h23 := hinv.2.2.2.2.2.2.1
    have h18 := hinv.2.2.1; have h9 := hinv.2.1
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1746) (addr := sb + 424) (by omega) hpc dec_1746 (by rw [h21, show (424 : BitVec 12) = BitVec.ofNat 12 424 from rfl, bv64_add_sext12_nat (off := 424) (by decide)]) h424r.1 h424r.2.1 h424r.2.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 1747) (addr := sb + 272) (by omega) hpc1 dec_1747 (by rw [(hr1 .x21 (by decide)).trans h21, show (272 : BitVec 12) = BitVec.ofNat 12 272 from rfl, bv64_add_sext12_nat (off := 272) (by decide)]) h272r.1 h272r.2.1 h272r.2.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2) (idx := 1748) (target := 1749) (by omega) hpc2 dec_1748 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h424), hx6_2, show rdW s1 (sb + 272) = rdW s (sb + 272) by simp [rdW, MachineState.getMem, hm1], hinv.2.2.2.2.2.2.2.2.2.1, enum_bv64_slt_true ht_lt (by omega)]
          simp only [not_true_eq_false, ite_false, hpc2]; exact congrArg s2.setPC (pc_add4 1748))
    obtain ⟨a1, ra1, hpca1, hma1, hx28_a1, hra1⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 1749) (rd := .x28) (val := BitVec.ofNat 64 t * BitVec.ofNat 64 (8 * L)) (by omega) hpc3 dec_1749 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hr3 .x5).trans ((hr2 .x5 (by decide)).trans (hx5_1.trans h424)), (hr3 .x18).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans h18))]) (by decide)
    obtain ⟨a2, ra2, hpca2, hma2, hx10_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 1750) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 0 t)) (by omega) hpca1 dec_1750 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra1 .x23 (by decide)).trans ((hr3 .x23).trans ((hr2 .x23 (by decide)).trans ((hr1 .x23 (by decide)).trans h23))), hx28_a1, pe_bv64_eAddr0_eq (by unfold eAddr at he0_le; simp only [zero_mul, zero_add] at he0_le; omega)]) (by decide)
    obtain ⟨a3, ra3, hpca3, hma3, hx11_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 1751) (rd := .x11) (val := BitVec.ofNat 64 L) (by omega) hpca2 dec_1751 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra2 .x9 (by decide)).trans ((hra1 .x9 (by decide)).trans ((hr3 .x9).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans h9)))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx1_a4, hra4⟩ := step_jal_ex (regions := regions) (s := a3) (idx := 1752) (target := lbl_bi_is_zero) (by omega) hpca3 dec_1752 (pc_jal_bwd (off := 2090820) (by decide) (by decide) (by omega) (by simp [lbl_bi_is_zero])) (by decide)
    have hma4_s : a4.mem = s.mem := hma4.trans (hma3.trans (hma2.trans (hma1.trans (hm3.trans (hm2.trans hm1)))))
    obtain ⟨iz, riz, hpciz, hmemiz, hregiz, hx10_iz⟩ :=
      run_bi_is_zero (eAddr_buf ctx.he (Or.inl ⟨by decide, htk⟩)).toRead (by omega) (by omega) hpca4 hx1_a4
        ((hra4 .x10 (by decide)).trans ((hra3 .x10 (by decide)).trans hx10_a2))
        ((hra4 .x11 (by decide)).trans hx11_a3)
    have hcs_iz : ∀ r, IsCalleeSaved r → r ≠ .x1 → iz.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregiz r hn.1 hn.2.2.2.1).trans ((hra4 r h1).trans ((hra3 r hn.2.2.2.2.1).trans ((hra2 r hn.2.2.2.1).trans ((hra1 r hn.2.2.2.2.2).trans ((hr3 r).trans ((hr2 r hn.2.2.1).trans (hr1 r hn.2.1)))))))
    have hmem_iz : iz.mem = s.mem := hmemiz.trans hma4_s
    have hz_iff : getU a4 (eAddr eBase k L 0 t) L = 0 ↔ peReadE s eBase k L 0 t = 0 := by
      have heq : getU a4 (eAddr eBase k L 0 t) L = getU s (eAddr eBase k L 0 t) L :=
        getU_congr fun _ _ => by simp [rdW, MachineState.getMem, hma4_s]
      rw [heq]; unfold peReadE getS; dsimp only
      have hlt := getU_lt s (eAddr eBase k L 0 t) L
      constructor
      · intro h0; rw [h0]; simp
      · intro hs0; split_ifs at hs0 <;> omega
    have r_pre := (GuardedRunsLe.of_exact ((((((r1.thenDo r2).thenDo r3).thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4)).thenDo riz
    by_cases hnz : peReadE s eBase k L 0 t ≠ 0
    · have hex : ∃ u, a ≤ u ∧ u < c ∧ peReadE s eBase k L 0 u ≠ 0 := ⟨t, hat, ht_lt, hnz⟩
      have hx10_0 : iz.getReg .x10 = 0#64 := by rw [hx10_iz, ite_eq_right (fun h => hnz (hz_iff.mp h))]
      obtain ⟨e1, re1, hpce1, hme1, hre1⟩ := step_br_ex (regions := regions) (s := iz) (idx := 1753) (target := 1758) (by omega) hpciz dec_1753 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx10_0, getReg_x0]; simp only [beq_self_eq_true, ite_true, hpciz]
            rw [show (20 : BitVec 13) = BitVec.ofNat 13 20 from rfl]
            exact congrArg iz.setPC (pc_branch_fwd (idx := 1753) (target := 1758) (off := 20) (by decide) (by decide)))
      exact ⟨e1, (r_pre.thenDo (GuardedRunsLe.of_exact re1)).mono (by rw [Nat.succ_mul, hL30]; omega) (by simp only [instructionCycles]; rw [Nat.succ_mul, hL30]; omega),
        by simp [hex, hpce1], fun r hr h1 => (hre1 r).trans (hcs_iz r hr h1),
        MemExcept.of_mem_eq (hme1.trans hmem_iz) _⟩
    · push Not at hnz
      have hx10_1 : iz.getReg .x10 = 1#64 := by rw [hx10_iz, ite_eq_left (hz_iff.mpr hnz)]
      obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ := step_br_ex (regions := regions) (s := iz) (idx := 1753) (target := 1754) (by omega) hpciz dec_1753 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx10_1, getReg_x0]; simp [hpciz, pc_add4])
      have h21_b1 := (hrb1 .x21).trans ((hcs_iz .x21 (by simp [IsCalleeSaved]) (by decide)).trans h21)
      obtain ⟨b2, rb2, hpcb2, hmb2, hx5_b2, hrb2⟩ := step_ld_ex (regions := regions) (s := b1) (idx := 1754) (addr := sb + 424) (by omega) hpcb1 dec_1754 (by rw [h21_b1, show (424 : BitVec 12) = BitVec.ofNat 12 424 from rfl, bv64_add_sext12_nat (off := 424) (by decide)]) h424r.1 h424r.2.1 h424r.2.2.2 (by decide)
      obtain ⟨b3, rb3, hpcb3, hmb3, hx5_b3, hrb3⟩ := step_alu_ex (regions := regions) (s := b2) (idx := 1755) (rd := .x5) (val := BitVec.ofNat 64 (t + 1)) (by omega) hpcb2 dec_1755 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_b2, show rdW b1 (sb + 424) = rdW s (sb + 424) by simp [rdW, MachineState.getMem, hmb1, hmem_iz], h424, bv64_add_one (by omega)]) (by decide)
      obtain ⟨b4, rb4, hpcb4, hwrb4, hfrb4, hrb4⟩ := step_sd_ex (regions := regions) (s := b3) (idx := 1756) (addr := sb + 424) (by omega) hpcb3 dec_1756 (by rw [(hrb3 .x21 (by decide)).trans ((hrb2 .x21 (by decide)).trans h21_b1), show (424 : BitVec 12) = BitVec.ofNat 12 424 from rfl, bv64_add_sext12_nat (off := 424) (by decide)]) h424w.1 h424w.2.1 h424w.2.2.1
      obtain ⟨b5, rb5, hpcb5, hmb5, hrb5⟩ := step_j_ex (regions := regions) (s := b4) (idx := 1757) (target := 1746) (by omega) hpcb4 dec_1757 (pc_jal_bwd (off := 2097108) (by decide) (by decide) (by omega) (by decide))
      have hcs_b5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → b5.getReg r = s.getReg r := fun r hr h1 => by
        have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
        exact (hrb5 r).trans ((hrb4 r).trans ((hrb3 r h5).trans ((hrb2 r h5).trans ((hrb1 r).trans (hcs_iz r hr h1)))))
      have hmem_b5 : MemExcept s b5 (fun addr => addr = sb + 424) := fun addr ha hn => by
        rw [show rdW b5 addr = rdW b4 addr by simp [rdW, MachineState.getMem, hmb5], hfrb4 addr ha (by omega)]
        simp [rdW, MachineState.getMem, hmb3, hmb2, hmb1, hmem_iz]
      have hinv_b5 := peInv_preserve ctx hinv hcs_b5 (hmem_b5.mono fun addr ha => ⟨Or.inr (Or.inr (by simp [EnumHdr, ha])), by omega⟩)
      have hprev_b5 : ∀ u, a ≤ u → u < t + 1 → peReadE b5 eBase k L 0 u = 0 := fun u hu1 hu2 => by
        have h_eq : peReadE b5 eBase k L 0 u = peReadE s eBase k L 0 u := getS_congr fun l hl => by
          have huk : u < k := by omega
          have hge := eAddr_ge eBase k L 0 u; have hle := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, huk⟩)
          exact hmem_b5 _ (by omega) (ctx.he_hdr.elim (fun h => by omega) (fun h => by omega))
        rw [h_eq]; by_cases heq : u = t
        · subst u; exact hnz
        · exact hprev u hu1 (by omega)
      obtain ⟨sf, rf, hpcf, hregf, hmemf⟩ :=
        ih (t + 1) b5 (by omega) (by omega) hpcb5 hinv_b5
          (by rw [show rdW b5 (sb + 424) = rdW b4 (sb + 424) by simp [rdW, MachineState.getMem, hmb5], hwrb4, hx5_b3])
          hprev_b5
      have hex_eq : (∃ u, a ≤ u ∧ u < c ∧ peReadE b5 eBase k L 0 u ≠ 0) ↔ (∃ u, a ≤ u ∧ u < c ∧ peReadE s eBase k L 0 u ≠ 0) := by
        constructor <;> rintro ⟨u, h1, h2, h3⟩ <;> refine ⟨u, h1, h2, ?_⟩
        · have h_eq : peReadE b5 eBase k L 0 u = peReadE s eBase k L 0 u := getS_congr fun l hl => by
            have hge := eAddr_ge eBase k L 0 u
            have hle := eAddr_le_end (eBase := eBase) (k := k) (L := L) (bank := 0) (idx := u) (Or.inl ⟨by decide, by omega⟩)
            exact hmem_b5 _ (by omega) (ctx.he_hdr.elim (fun h => by omega) (fun h => by omega))
          rwa [← h_eq]
        · have h_eq : peReadE b5 eBase k L 0 u = peReadE s eBase k L 0 u := getS_congr fun l hl => by
            have hge := eAddr_ge eBase k L 0 u
            have hle := eAddr_le_end (eBase := eBase) (k := k) (L := L) (bank := 0) (idx := u) (Or.inl ⟨by decide, by omega⟩)
            exact hmem_b5 _ (by omega) (ctx.he_hdr.elim (fun h => by omega) (fun h => by omega))
          rwa [h_eq]
      refine ⟨sf, ((r_pre.thenDo (GuardedRunsLe.of_exact ((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5))).thenDo rf).mono
          (by rw [Nat.succ_mul, hL30]; omega) (by simp only [instructionCycles]; rw [Nat.succ_mul, hL30]; omega),
        by simp [hex_eq] at hpcf ⊢; exact hpcf,
        fun r hr h1 => (hregf r hr h1).trans (hcs_b5 r hr h1),
        hmem_b5.trans hmemf⟩

/-- `pe_cpb` copy loop (`1771..1786 → 1548`): copies `x[t]` to `best_x[t]` for `t = cur..c-1`. -/
theorem pe_cpb_loop {regions : MemoryRegions} {bBase mBase eBase k L sb tb a c : Nat}
    {B : Fin k → Fin k → Int}
    (ctx : PrimalEnumCtx regions bBase mBase eBase k L sb tb a c B) :
    ∀ (rem t : Nat) (s : State),
      t + rem = c →
      a ≤ t →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 1771) →
      PrimalEnumInv ctx s →
      rdW s (sb + 424) = BitVec.ofNat 64 t →
      (∀ u, a ≤ u → u < t → peReadE s eBase k L 1 u = peReadE s eBase k L 0 u) →
      ∃ sf : State,
        GuardedRunsLe regions s sf (3 + rem * (16 + 4 + 10 * L)) (3 + rem * (16 + 4 + 10 * L)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1548) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (fun addr => InRange addr (eBase + k * (8 * L)) (eBase + 2 * k * (8 * L)) ∨ addr = sb + 424) ∧
        (∀ u, a ≤ u → u < c → peReadE sf eBase k L 1 u = peReadE s eBase k L 0 u) := by
  have hL30 := ctx.hL30; have hk33 := ctx.hk33; have hck := ctx.hck
  have hh_lt := ctx.hhdr.lt_pow64
  have he_lt : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by have := ctx.he.lt_pow64; nlinarith
  have h424r := ctx.hhdr.slot (off := 53) (by decide)
  have h424w := ctx.hhdr.slot (off := 53) (by decide)
  have h272r := ctx.hhdr.slot (off := 34) (by decide)
  intro rem
  induction rem with
  | zero =>
    intro t s hsum hat hpc hinv h424 hprev
    have ht_eq : t = c := by omega
    subst t
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1771) (addr := sb + 424) (by omega) hpc dec_1771 (by rw [hinv.2.2.2.2.1, show (424 : BitVec 12) = BitVec.ofNat 12 424 from rfl, bv64_add_sext12_nat (off := 424) (by decide)]) h424r.1 h424r.2.1 h424r.2.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 1772) (addr := sb + 272) (by omega) hpc1 dec_1772 (by rw [(hr1 .x21 (by decide)).trans hinv.2.2.2.2.1, show (272 : BitVec 12) = BitVec.ofNat 12 272 from rfl, bv64_add_sext12_nat (off := 272) (by decide)]) h272r.1 h272r.2.1 h272r.2.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2) (idx := 1773) (target := 1548) (by omega) hpc2 dec_1773 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h424), hx6_2, show rdW s1 (sb + 272) = rdW s (sb + 272) by simp [rdW, MachineState.getMem, hm1], hinv.2.2.2.2.2.2.2.2.2.1, enum_bv64_slt_false le_rfl (by omega)]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc2]
          rw [show (7292 : BitVec 13) = BitVec.ofNat 13 7292 from rfl]
          exact congrArg s2.setPC (pe_pc_branch_bwd (idx := 1773) (target := 1548) (off := 7292) (by decide) (by decide) (by omega) (by decide)))
    have hmeq : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    exact ⟨s3, (GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).mono (by omega) (by omega), hpc3,
      fun r hr h1 => (hr3 r).trans ((hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))),
      MemExcept.of_mem_eq hmeq _,
      fun u hu1 hu2 => by
        rw [show peReadE s3 eBase k L 1 u = peReadE s eBase k L 1 u from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmeq]]
        exact hprev u hu1 hu2⟩
  | succ rem ih =>
    intro t s hsum hat hpc hinv h424 hprev
    have ht_lt : t < c := by omega
    have htk : t < k := lt_of_lt_of_le ht_lt hck
    have he0_le := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, htk⟩)
    have he1_le := eAddr_le_end (eBase := eBase) (L := L) (bank := 1) (Or.inl ⟨by decide, htk⟩)
    have h21 := hinv.2.2.2.2.1; have h23 := hinv.2.2.2.2.2.2.1
    have h18 := hinv.2.2.1; have h9 := hinv.2.1; have h8 := hinv.1
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1771) (addr := sb + 424) (by omega) hpc dec_1771 (by rw [h21, show (424 : BitVec 12) = BitVec.ofNat 12 424 from rfl, bv64_add_sext12_nat (off := 424) (by decide)]) h424r.1 h424r.2.1 h424r.2.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 1772) (addr := sb + 272) (by omega) hpc1 dec_1772 (by rw [(hr1 .x21 (by decide)).trans h21, show (272 : BitVec 12) = BitVec.ofNat 12 272 from rfl, bv64_add_sext12_nat (off := 272) (by decide)]) h272r.1 h272r.2.1 h272r.2.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2) (idx := 1773) (target := 1774) (by omega) hpc2 dec_1773 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h424), hx6_2, show rdW s1 (sb + 272) = rdW s (sb + 272) by simp [rdW, MachineState.getMem, hm1], hinv.2.2.2.2.2.2.2.2.2.1, enum_bv64_slt_true ht_lt (by omega)]
          simp only [not_true_eq_false, ite_false, hpc2]; exact congrArg s2.setPC (pc_add4 1773))
    obtain ⟨a1, ra1, hpca1, hma1, hx28_a1, hra1⟩ := step_alu_ex (regions := regions) (s := s3) (idx := 1774) (rd := .x28) (val := 1#64) (by omega) hpc3 dec_1774 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
    obtain ⟨a2, ra2, hpca2, hma2, hx28_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 1775) (rd := .x28) (val := BitVec.ofNat 64 1 * BitVec.ofNat 64 k) (by omega) hpca1 dec_1775 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a1, (hra1 .x8 (by decide)).trans ((hr3 .x8).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans h8)))]) (by decide)
    obtain ⟨a3, ra3, hpca3, hma3, hx28_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 1776) (rd := .x28) (val := BitVec.ofNat 64 1 * BitVec.ofNat 64 k + BitVec.ofNat 64 t) (by omega) hpca2 dec_1776 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a2, (hra2 .x5 (by decide)).trans ((hra1 .x5 (by decide)).trans ((hr3 .x5).trans ((hr2 .x5 (by decide)).trans (hx5_1.trans h424))))]) (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx28_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 1777) (rd := .x28) (val := (BitVec.ofNat 64 1 * BitVec.ofNat 64 k + BitVec.ofNat 64 t) * BitVec.ofNat 64 (8 * L)) (by omega) hpca3 dec_1777 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_a3, (hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans ((hr3 .x18).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans h18)))))]) (by decide)
    obtain ⟨a5, ra5, hpca5, hma5, hx10_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 1778) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 1 t)) (by omega) hpca4 dec_1778 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra4 .x23 (by decide)).trans ((hra3 .x23 (by decide)).trans ((hra2 .x23 (by decide)).trans ((hra1 .x23 (by decide)).trans ((hr3 .x23).trans ((hr2 .x23 (by decide)).trans ((hr1 .x23 (by decide)).trans h23)))))), hx28_a4, pe_bv64_eAddr_eq (by unfold eAddr at he1_le; omega)]) (by decide)
    obtain ⟨a6, ra6, hpca6, hma6, hx28_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 1779) (rd := .x28) (val := BitVec.ofNat 64 t * BitVec.ofNat 64 (8 * L)) (by omega) hpca5 dec_1779 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra5 .x5 (by decide)).trans ((hra4 .x5 (by decide)).trans ((hra3 .x5 (by decide)).trans ((hra2 .x5 (by decide)).trans ((hra1 .x5 (by decide)).trans ((hr3 .x5).trans ((hr2 .x5 (by decide)).trans (hx5_1.trans h424))))))), (hra5 .x18 (by decide)).trans ((hra4 .x18 (by decide)).trans ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans ((hr3 .x18).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans h18)))))))]) (by decide)
    obtain ⟨a7, ra7, hpca7, hma7, hx11_a7, hra7⟩ := step_alu_ex (regions := regions) (s := a6) (idx := 1780) (rd := .x11) (val := BitVec.ofNat 64 (eAddr eBase k L 0 t)) (by omega) hpca6 dec_1780 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra6 .x23 (by decide)).trans ((hra5 .x23 (by decide)).trans ((hra4 .x23 (by decide)).trans ((hra3 .x23 (by decide)).trans ((hra2 .x23 (by decide)).trans ((hra1 .x23 (by decide)).trans ((hr3 .x23).trans ((hr2 .x23 (by decide)).trans ((hr1 .x23 (by decide)).trans h23)))))))), hx28_a6, pe_bv64_eAddr0_eq (by unfold eAddr at he0_le; simp only [zero_mul, zero_add] at he0_le; omega)]) (by decide)
    obtain ⟨a8, ra8, hpca8, hma8, hx12_a8, hra8⟩ := step_alu_ex (regions := regions) (s := a7) (idx := 1781) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpca7 dec_1781 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra7 .x9 (by decide)).trans ((hra6 .x9 (by decide)).trans ((hra5 .x9 (by decide)).trans ((hra4 .x9 (by decide)).trans ((hra3 .x9 (by decide)).trans ((hra2 .x9 (by decide)).trans ((hra1 .x9 (by decide)).trans ((hr3 .x9).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans h9))))))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨a9, ra9, hpca9, hma9, hx1_a9, hra9⟩ := step_jal_ex (regions := regions) (s := a8) (idx := 1782) (target := lbl_bi_copy) (by omega) hpca8 dec_1782 (pc_jal_bwd (off := 2090420) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
    have hma9_s : a9.mem = s.mem := hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans (hm3.trans (hm2.trans hm1))))))))))
    have hd10 := eAddr_disj (eBase := eBase) (L := L) (b1 := 1) (b2 := 0) (Or.inl ⟨by decide, htk⟩) (Or.inl ⟨by decide, htk⟩) (Or.inl (by decide))
    obtain ⟨cp, rcp, hpccp, hregcp, hmemcp, _, hScp⟩ :=
      run_bi_copy (eAddr_buf ctx.he (Or.inl ⟨by decide, htk⟩)) (eAddr_buf ctx.he (Or.inl ⟨by decide, htk⟩)).toRead
        (Or.inr hd10) (by omega) (by omega) hpca9 hx1_a9
        ((hra9 .x10 (by decide)).trans ((hra8 .x10 (by decide)).trans ((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans hx10_a5))))
        ((hra9 .x11 (by decide)).trans ((hra8 .x11 (by decide)).trans hx11_a7))
        ((hra9 .x12 (by decide)).trans hx12_a8)
    have hcs_cp : ∀ r, IsCalleeSaved r → r ≠ .x1 → cp.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregcp r hn.1).trans ((hra9 r h1).trans ((hra8 r hn.2.2.2.2.2.1).trans ((hra7 r hn.2.2.2.2.1).trans ((hra6 r hn.2.2.2.2.2.2).trans ((hra5 r hn.2.2.2.1).trans ((hra4 r hn.2.2.2.2.2.2).trans ((hra3 r hn.2.2.2.2.2.2).trans ((hra2 r hn.2.2.2.2.2.2).trans ((hra1 r hn.2.2.2.2.2.2).trans ((hr3 r).trans ((hr2 r hn.2.2.1).trans (hr1 r hn.2.1))))))))))))
    have h21_cp := (hcs_cp .x21 (by simp [IsCalleeSaved]) (by decide)).trans h21
    have h424_cp : rdW cp (sb + 424) = BitVec.ofNat 64 t := by
      have hge := eAddr_ge eBase k L 1 t
      rw [hmemcp.rdW_eq (by omega) (ctx.he_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))]
      simpa [rdW, MachineState.getMem, hma9_s] using h424
    obtain ⟨b1, rb1, hpcb1, hmb1, hx5_b1, hrb1⟩ := step_ld_ex (regions := regions) (s := cp) (idx := 1783) (addr := sb + 424) (by omega) hpccp dec_1783 (by rw [h21_cp, show (424 : BitVec 12) = BitVec.ofNat 12 424 from rfl, bv64_add_sext12_nat (off := 424) (by decide)]) h424r.1 h424r.2.1 h424r.2.2.2 (by decide)
    obtain ⟨b2, rb2, hpcb2, hmb2, hx5_b2, hrb2⟩ := step_alu_ex (regions := regions) (s := b1) (idx := 1784) (rd := .x5) (val := BitVec.ofNat 64 (t + 1)) (by omega) hpcb1 dec_1784 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_b1, h424_cp, bv64_add_one (by omega)]) (by decide)
    obtain ⟨b3, rb3, hpcb3, hwrb3, hfrb3, hrb3⟩ := step_sd_ex (regions := regions) (s := b2) (idx := 1785) (addr := sb + 424) (by omega) hpcb2 dec_1785 (by rw [(hrb2 .x21 (by decide)).trans ((hrb1 .x21 (by decide)).trans h21_cp), show (424 : BitVec 12) = BitVec.ofNat 12 424 from rfl, bv64_add_sext12_nat (off := 424) (by decide)]) h424w.1 h424w.2.1 h424w.2.2.1
    obtain ⟨b4, rb4, hpcb4, hmb4, hrb4⟩ := step_j_ex (regions := regions) (s := b3) (idx := 1786) (target := 1771) (by omega) hpcb3 dec_1786 (pc_jal_bwd (off := 2097092) (by decide) (by decide) (by omega) (by decide))
    have hcs_b4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → b4.getReg r = s.getReg r := fun r hr h1 => by
      have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrb4 r).trans ((hrb3 r).trans ((hrb2 r h5).trans ((hrb1 r h5).trans (hcs_cp r hr h1))))
    have hmem_b4 : MemExcept s b4 (fun addr => InRange addr (eBase + k * (8 * L)) (eBase + 2 * k * (8 * L)) ∨ addr = sb + 424) :=
      ((MemExcept.of_mem_eq hma9_s _).trans (MemExcept.of_memOnlyIn hmemcp fun addr h1 h2 => Or.inl ⟨by unfold eAddr at h1; nlinarith, by unfold eAddr at h2; nlinarith⟩)).trans
        (fun addr ha hn => by rw [show rdW b4 addr = rdW b3 addr by simp [rdW, MachineState.getMem, hmb4], hfrb3 addr ha (by omega)]; simp [rdW, MachineState.getMem, hmb2, hmb1])
    have hinv_b4 := peInv_preserve ctx hinv hcs_b4 (hmem_b4.mono fun addr ha => by
      have h2k : 2 * k * (8 * L) ≤ (5 * k + 1) * (8 * L) := Nat.mul_le_mul_right _ (by omega)
      exact ⟨ha.elim (fun h => Or.inl ⟨by have := h.1; omega, by simp only [InRange] at h; omega⟩) (fun h => Or.inr (Or.inr (by simp [EnumHdr, h]))),
       ha.elim (fun h => ctx.he_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)) (fun h => by omega)⟩)
    have h0_eq : ∀ u, u < k → peReadE b4 eBase k L 0 u = peReadE s eBase k L 0 u := fun u hu =>
      getS_congr fun l hl => hmem_b4 _ (by have := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, hu⟩); omega)
        (by rintro (h|h)
            · simp only [InRange, eAddr] at h; nlinarith
            · exact ctx.he_hdr.elim (fun h1 => by have := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, hu⟩); omega) (fun h1 => by have := eAddr_ge eBase k L 0 u; omega))
    have hprev_b4 : ∀ u, a ≤ u → u < t + 1 → peReadE b4 eBase k L 1 u = peReadE b4 eBase k L 0 u := fun u hu1 hu2 => by
      rw [h0_eq u (by omega)]
      by_cases heq : u = t
      · subst u
        have h1_eq : peReadE b4 eBase k L 1 t = peReadE cp eBase k L 1 t := getS_congr fun l hl => by
          have hge := eAddr_ge eBase k L 1 t
          rw [show rdW b4 (eAddr eBase k L 1 t + 8 * l) = rdW b3 (eAddr eBase k L 1 t + 8 * l) by simp [rdW, MachineState.getMem, hmb4],
              hfrb3 (eAddr eBase k L 1 t + 8 * l) (by omega) (ctx.he_hdr.elim (fun h => by omega) (fun h => by omega))]
          simp [rdW, MachineState.getMem, hmb2, hmb1]
        rw [h1_eq]; unfold peReadE; rw [hScp]
        exact getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hma9_s]
      · have huk : u < k := by omega
        have h_eq : peReadE b4 eBase k L 1 u = peReadE s eBase k L 1 u := getS_congr fun l hl => by
          have hd := eAddr_disj (eBase := eBase) (L := L) (b1 := 1) (b2 := 1) (Or.inl ⟨by decide, huk⟩) (Or.inl ⟨by decide, htk⟩) (Or.inr (by omega))
          have hge := eAddr_ge eBase k L 1 u; have hle := eAddr_le_end (eBase := eBase) (L := L) (bank := 1) (Or.inl ⟨by decide, huk⟩)
          rw [show rdW b4 (eAddr eBase k L 1 u + 8 * l) = rdW b3 (eAddr eBase k L 1 u + 8 * l) by simp [rdW, MachineState.getMem, hmb4],
              hfrb3 (eAddr eBase k L 1 u + 8 * l) (by omega) (ctx.he_hdr.elim (fun h => by omega) (fun h => by omega)),
              show rdW b2 (eAddr eBase k L 1 u + 8 * l) = rdW cp (eAddr eBase k L 1 u + 8 * l) by simp [rdW, MachineState.getMem, hmb2, hmb1],
              hmemcp.rdW_eq (by omega) (hd.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))]
          simp [rdW, MachineState.getMem, hma9_s]
        rw [h_eq]; exact hprev u hu1 (by omega)
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hcpf⟩ :=
      ih (t + 1) b4 (by omega) (by omega) hpcb4 hinv_b4
        (by rw [show rdW b4 (sb + 424) = rdW b3 (sb + 424) by simp [rdW, MachineState.getMem, hmb4], hwrb3, hx5_b2])
        hprev_b4
    have r_step := ((GuardedRunsLe.of_exact (((((((((((r1.thenDo r2).thenDo r3).thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9)).thenDo rcp).thenDo
      (GuardedRunsLe.of_exact (((rb1.thenDo rb2).thenDo rb3).thenDo rb4))
    exact ⟨sf, (r_step.thenDo rf).mono (by rw [Nat.succ_mul, hL30]; omega) (by simp only [instructionCycles]; rw [Nat.succ_mul, hL30]; omega),
      hpcf, fun r hr h1 => (hregf r hr h1).trans (hcs_b4 r hr h1),
      hmem_b4.trans hmemf, fun u hu1 hu2 => (hcpf u hu1 hu2).trans (h0_eq u (by omega))⟩

open Classical in
/-- `pe_leaf` (`1744..1786 → 1548`): checks if `x[a..c-1]` is nonzero; if so, updates
`T_BEST(16) := P[a]` and copies `x[a..c-1]` into `best_x[a..c-1]`. -/
theorem pe_leaf_block {regions : MemoryRegions} {bBase mBase eBase k L sb tb a c : Nat}
    {B : Fin k → Fin k → Int}
    (ctx : PrimalEnumCtx regions bBase mBase eBase k L sb tb a c B)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1744))
    (hinv : PrimalEnumInv ctx s) :
    let nz := ∃ u, a ≤ u ∧ u < c ∧ peReadE s eBase k L 0 u ≠ 0
    ∃ sf : State,
      GuardedRunsLe regions s sf (cPeLeaf (c - a) L) (cPeLeaf (c - a) L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1548) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (fun addr =>
        InRange addr (tb + 16 * (8 * L)) (tb + 17 * (8 * L)) ∨
        InRange addr (eBase + k * (8 * L)) (eBase + 2 * k * (8 * L)) ∨
        addr = sb + 424) ∧
      (if nz then
        getS sf (tb + 16 * (8 * L)) L = peReadE s eBase k L 4 a ∧
        (∀ u, a ≤ u → u < c → peReadE sf eBase k L 1 u = peReadE s eBase k L 0 u)
       else
        getS sf (tb + 16 * (8 * L)) L = getS s (tb + 16 * (8 * L)) L ∧
        (∀ u, a ≤ u → u < c → peReadE sf eBase k L 1 u = peReadE s eBase k L 1 u)) := by
  have hL30 := ctx.hL30; have hk33 := ctx.hk33; have hac := ctx.hac; have hck := ctx.hck
  have hh_lt := ctx.hhdr.lt_pow64
  have htb_lt : tb + 47 * (8 * L) ≤ 2 ^ 64 := by have := ctx.htb.lt_pow64; omega
  have he_lt : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by have := ctx.he.lt_pow64; rw [show (5 * k + 1) * (8 * L) = 8 * ((5 * k + 1) * L) by ring]; omega
  have h264r := ctx.hhdr.slot (off := 33) (by decide)
  have h424w := ctx.hhdr.slot (off := 53) (by decide)
  have h21 := hinv.2.2.2.2.1; have h22 := hinv.2.2.2.2.2.1; have h23 := hinv.2.2.2.2.2.2.1
  have h18 := hinv.2.2.1; have h9 := hinv.2.1; have h8 := hinv.1
  -- 1744..1745: sb[424] := a
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1744) (addr := sb + 264) (by omega) hpc dec_1744 (by rw [h21, show (264 : BitVec 12) = BitVec.ofNat 12 264 from rfl, bv64_add_sext12_nat (off := 264) (by decide)]) h264r.1 h264r.2.1 h264r.2.2.2 (by decide)
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1) (idx := 1745) (addr := sb + 424) (by omega) hpc1 dec_1745 (by rw [(hr1 .x21 (by decide)).trans h21, show (424 : BitVec 12) = BitVec.ofNat 12 424 from rfl, bv64_add_sext12_nat (off := 424) (by decide)]) h424w.1 h424w.2.1 h424w.2.2.1
  have hcs2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s2.getReg r = s.getReg r := fun r hr h1 =>
    (hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))
  have hmem2 : MemExcept s s2 (fun addr => addr = sb + 424) := fun addr ha hn => by
    rw [hfr2 addr ha (by omega)]; simp [rdW, MachineState.getMem, hm1]
  have hinv2 := peInv_preserve ctx hinv hcs2 (hmem2.mono fun addr ha => ⟨Or.inr (Or.inr (by simp [EnumHdr, ha])), by omega⟩)
  have h0_eq2 : ∀ u, u < k → peReadE s2 eBase k L 0 u = peReadE s eBase k L 0 u := fun u hu =>
    getS_congr fun l hl => by
      have hge := eAddr_ge eBase k L 0 u; have hle := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, hu⟩)
      exact hmem2 _ (by omega) (ctx.he_hdr.elim (fun h => by omega) (fun h => by omega))
  obtain ⟨nzs, rnz, hpcnz, hcsnz, hmemnz⟩ :=
    pe_nz_loop ctx (c - a) a s2 (by omega) le_rfl hpc2 hinv2 (hwr2.trans (hx5_1.trans hinv.2.2.2.2.2.2.2.2.1)) (fun _ h1 h2 => by omega)
  have hmem_nz_s : MemExcept s nzs (fun addr => addr = sb + 424) := hmem2.trans hmemnz
  have hcs_nz : ∀ r, IsCalleeSaved r → r ≠ .x1 → nzs.getReg r = s.getReg r := fun r hr h1 =>
    (hcsnz r hr h1).trans (hcs2 r hr h1)
  have hnz_iff : (∃ u, a ≤ u ∧ u < c ∧ peReadE s2 eBase k L 0 u ≠ 0) ↔
      (∃ u, a ≤ u ∧ u < c ∧ peReadE s eBase k L 0 u ≠ 0) := by
    constructor <;> rintro ⟨u, h1, h2, h3⟩ <;> refine ⟨u, h1, h2, ?_⟩
    · rwa [← h0_eq2 u (by omega)]
    · rwa [h0_eq2 u (by omega)]
  by_cases hnz : ∃ u, a ≤ u ∧ u < c ∧ peReadE s eBase k L 0 u ≠ 0
  · have hpc_u : nzs.pc = BitVec.ofNat 64 (4096 + 4 * 1758) := by
      have := hnz_iff.mpr hnz; simpa [this] using hpcnz
    have hinv_nz := peInv_preserve ctx hinv hcs_nz (hmem_nz_s.mono fun addr ha => ⟨Or.inr (Or.inr (by simp [EnumHdr, ha])), by omega⟩)
    -- 1758..1768: bi_copy(&T_BEST(16), &P[a], L)
    have h21_nz := (hcs_nz .x21 (by simp [IsCalleeSaved]) (by decide)).trans h21
    have h22_nz := (hcs_nz .x22 (by simp [IsCalleeSaved]) (by decide)).trans h22
    have h23_nz := (hcs_nz .x23 (by simp [IsCalleeSaved]) (by decide)).trans h23
    have h18_nz := (hcs_nz .x18 (by simp [IsCalleeSaved]) (by decide)).trans h18
    have h9_nz := (hcs_nz .x9 (by simp [IsCalleeSaved]) (by decide)).trans h9
    have h8_nz := (hcs_nz .x8 (by simp [IsCalleeSaved]) (by decide)).trans h8
    have hpa_le := eAddr_le_end (eBase := eBase) (L := L) (bank := 4) (Or.inl ⟨by decide, (by omega : a < k)⟩)
    obtain ⟨p1, rp1, hpcp1, hmp1, hx5_p1, hrp1⟩ := step_ld_ex (regions := regions) (s := nzs) (idx := 1758) (addr := sb + 264) (by omega) hpc_u dec_1758 (by rw [h21_nz, show (264 : BitVec 12) = BitVec.ofNat 12 264 from rfl, bv64_add_sext12_nat (off := 264) (by decide)]) h264r.1 h264r.2.1 h264r.2.2.2 (by decide)
    obtain ⟨p2, rp2, hpcp2, hmp2, hx28_p2, hrp2⟩ := step_alu_ex (regions := regions) (s := p1) (idx := 1759) (rd := .x28) (val := 4#64) (by omega) hpcp1 dec_1759 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨p3, rp3, hpcp3, hmp3, hx28_p3, hrp3⟩ := step_alu_ex (regions := regions) (s := p2) (idx := 1760) (rd := .x28) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 k) (by omega) hpcp2 dec_1760 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_p2, (hrp2 .x8 (by decide)).trans ((hrp1 .x8 (by decide)).trans h8_nz)]) (by decide)
    obtain ⟨p4, rp4, hpcp4, hmp4, hx28_p4, hrp4⟩ := step_alu_ex (regions := regions) (s := p3) (idx := 1761) (rd := .x28) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 k + BitVec.ofNat 64 a) (by omega) hpcp3 dec_1761 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_p3, (hrp3 .x5 (by decide)).trans ((hrp2 .x5 (by decide)).trans (hx5_p1.trans hinv_nz.2.2.2.2.2.2.2.2.1))]) (by decide)
    obtain ⟨p5, rp5, hpcp5, hmp5, hx28_p5, hrp5⟩ := step_alu_ex (regions := regions) (s := p4) (idx := 1762) (rd := .x28) (val := (BitVec.ofNat 64 4 * BitVec.ofNat 64 k + BitVec.ofNat 64 a) * BitVec.ofNat 64 (8 * L)) (by omega) hpcp4 dec_1762 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_p4, (hrp4 .x18 (by decide)).trans ((hrp3 .x18 (by decide)).trans ((hrp2 .x18 (by decide)).trans ((hrp1 .x18 (by decide)).trans h18_nz)))]) (by decide)
    obtain ⟨p6, rp6, hpcp6, hmp6, hx11_p6, hrp6⟩ := step_alu_ex (regions := regions) (s := p5) (idx := 1763) (rd := .x11) (val := BitVec.ofNat 64 (eAddr eBase k L 4 a)) (by omega) hpcp5 dec_1763 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrp5 .x23 (by decide)).trans ((hrp4 .x23 (by decide)).trans ((hrp3 .x23 (by decide)).trans ((hrp2 .x23 (by decide)).trans ((hrp1 .x23 (by decide)).trans h23_nz)))), hx28_p5, pe_bv64_eAddr_eq (by unfold eAddr at hpa_le; omega)]) (by decide)
    obtain ⟨p7, rp7, hpcp7, hmp7, hx10_p7, hrp7⟩ := step_alu_ex (regions := regions) (s := p6) (idx := 1764) (rd := .x10) (val := 16#64) (by omega) hpcp6 dec_1764 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨p8, rp8, hpcp8, hmp8, hx10_p8, hrp8⟩ := step_alu_ex (regions := regions) (s := p7) (idx := 1765) (rd := .x10) (val := BitVec.ofNat 64 (16 * (8 * L))) (by omega) hpcp7 dec_1765 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_p7, (hrp7 .x18 (by decide)).trans ((hrp6 .x18 (by decide)).trans ((hrp5 .x18 (by decide)).trans ((hrp4 .x18 (by decide)).trans ((hrp3 .x18 (by decide)).trans ((hrp2 .x18 (by decide)).trans ((hrp1 .x18 (by decide)).trans h18_nz)))))), show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_mul]) (by decide)
    obtain ⟨p9, rp9, hpcp9, hmp9, hx10_p9, hrp9⟩ := step_alu_ex (regions := regions) (s := p8) (idx := 1766) (rd := .x10) (val := BitVec.ofNat 64 (tb + 16 * (8 * L))) (by omega) hpcp8 dec_1766 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrp8 .x22 (by decide)).trans ((hrp7 .x22 (by decide)).trans ((hrp6 .x22 (by decide)).trans ((hrp5 .x22 (by decide)).trans ((hrp4 .x22 (by decide)).trans ((hrp3 .x22 (by decide)).trans ((hrp2 .x22 (by decide)).trans ((hrp1 .x22 (by decide)).trans h22_nz))))))), hx10_p8, bv64_add]) (by decide)
    obtain ⟨p10, rp10, hpcp10, hmp10, hx12_p10, hrp10⟩ := step_alu_ex (regions := regions) (s := p9) (idx := 1767) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcp9 dec_1767 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrp9 .x9 (by decide)).trans ((hrp8 .x9 (by decide)).trans ((hrp7 .x9 (by decide)).trans ((hrp6 .x9 (by decide)).trans ((hrp5 .x9 (by decide)).trans ((hrp4 .x9 (by decide)).trans ((hrp3 .x9 (by decide)).trans ((hrp2 .x9 (by decide)).trans ((hrp1 .x9 (by decide)).trans h9_nz)))))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨p11, rp11, hpcp11, hmp11, hx1_p11, hrp11⟩ := step_jal_ex (regions := regions) (s := p10) (idx := 1768) (target := lbl_bi_copy) (by omega) hpcp10 dec_1768 (pc_jal_bwd (off := 2090476) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
    have hmp11_nz : p11.mem = nzs.mem := hmp11.trans (hmp10.trans (hmp9.trans (hmp8.trans (hmp7.trans (hmp6.trans (hmp5.trans (hmp4.trans (hmp3.trans (hmp2.trans hmp1)))))))))
    have hdisj_bp : tb + 16 * (8 * L) + 8 * L ≤ eAddr eBase k L 4 a ∨ eAddr eBase k L 4 a + 8 * L ≤ tb + 16 * (8 * L) := by
      have hge := eAddr_ge eBase k L 4 a
      rcases ctx.he_tb with h1|h1
      · right; omega
      · left; omega
    obtain ⟨cpb, rcpb, hpccpb, hregcpb, hmemcpb, _, hScpb⟩ :=
      run_bi_copy (pe_slot_buf1 ctx.htb (slot := 16) (by decide))
        (eAddr_buf ctx.he (Or.inl ⟨by decide, (by omega : a < k)⟩)).toRead
        (Or.inr hdisj_bp) (by omega) (by omega) hpcp11 hx1_p11
        ((hrp11 .x10 (by decide)).trans ((hrp10 .x10 (by decide)).trans hx10_p9))
        ((hrp11 .x11 (by decide)).trans ((hrp10 .x11 (by decide)).trans ((hrp9 .x11 (by decide)).trans ((hrp8 .x11 (by decide)).trans ((hrp7 .x11 (by decide)).trans hx11_p6)))))
        ((hrp11 .x12 (by decide)).trans hx12_p10)
    have hcs_cpb : ∀ r, IsCalleeSaved r → r ≠ .x1 → cpb.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregcpb r hn.1).trans ((hrp11 r h1).trans ((hrp10 r hn.2.2.2.2.1).trans ((hrp9 r hn.2.2.1).trans ((hrp8 r hn.2.2.1).trans ((hrp7 r hn.2.2.1).trans ((hrp6 r hn.2.2.2.1).trans ((hrp5 r hn.2.2.2.2.2).trans ((hrp4 r hn.2.2.2.2.2).trans ((hrp3 r hn.2.2.2.2.2).trans ((hrp2 r hn.2.2.2.2.2).trans ((hrp1 r hn.2.1).trans (hcs_nz r hr h1))))))))))))
    -- 1769..1770: sb[424] := a; pe_cpb_loop (1771..1786)
    have h21_cpb := (hcs_cpb .x21 (by simp [IsCalleeSaved]) (by decide)).trans h21
    obtain ⟨q1, rq1, hpcq1, hmq1, hx5_q1, hrq1⟩ := step_ld_ex (regions := regions) (s := cpb) (idx := 1769) (addr := sb + 264) (by omega) hpccpb dec_1769 (by rw [h21_cpb, show (264 : BitVec 12) = BitVec.ofNat 12 264 from rfl, bv64_add_sext12_nat (off := 264) (by decide)]) h264r.1 h264r.2.1 h264r.2.2.2 (by decide)
    obtain ⟨q2, rq2, hpcq2, hwrq2, hfrq2, hrq2⟩ := step_sd_ex (regions := regions) (s := q1) (idx := 1770) (addr := sb + 424) (by omega) hpcq1 dec_1770 (by rw [(hrq1 .x21 (by decide)).trans h21_cpb, show (424 : BitVec 12) = BitVec.ofNat 12 424 from rfl, bv64_add_sext12_nat (off := 424) (by decide)]) h424w.1 h424w.2.1 h424w.2.2.1
    have hcs_q2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → q2.getReg r = s.getReg r := fun r hr h1 =>
      (hrq2 r).trans ((hrq1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans (hcs_cpb r hr h1))
    have hmem_q2_s : MemExcept s q2 (fun addr => InRange addr (tb + 16 * (8 * L)) (tb + 17 * (8 * L)) ∨ addr = sb + 424) :=
      (hmem_nz_s.mono fun _ h => Or.inr h).trans
        ((MemExcept.of_mem_eq hmp11_nz _).trans
          ((MemExcept.of_memOnlyIn hmemcpb fun addr h1 h2 => Or.inl ⟨h1, by omega⟩).trans
            (fun addr ha hn => by rw [hfrq2 addr ha (by omega)]; simp [rdW, MachineState.getMem, hmq1])))
    have hinv_q2 := peInv_preserve ctx hinv hcs_q2 (hmem_q2_s.mono fun addr ha =>
      ⟨ha.elim (fun h => Or.inr (Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩))) (fun h => Or.inr (Or.inr (by simp [EnumHdr, h]))),
       ha.elim (fun h => ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)) (fun h => by omega)⟩)
    have h264_cpb : rdW cpb (sb + 264) = BitVec.ofNat 64 a := by
      rw [hmemcpb.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
          show rdW p11 (sb + 264) = rdW nzs (sb + 264) by simp [rdW, MachineState.getMem, hmp11_nz]]
      exact hinv_nz.2.2.2.2.2.2.2.2.1
    obtain ⟨sf, rsf, hpcsf, hcssf, hmemsf, hcpf⟩ :=
      pe_cpb_loop ctx (c - a) a q2 (by omega) le_rfl hpcq2 hinv_q2
        (hwrq2.trans (hx5_q1.trans h264_cpb))
        (fun _ h1 h2 => by omega)
    have hbest_sf : getS sf (tb + 16 * (8 * L)) L = peReadE s eBase k L 4 a := by
      rw [show getS sf (tb + 16 * (8 * L)) L = getS cpb (tb + 16 * (8 * L)) L from getS_congr fun l hl => by
            rw [hmemsf (tb + 16 * (8 * L) + 8 * l) (by omega) (fun h => h.elim (fun h => by rcases ctx.he_tb with h1|h1 <;> simp only [InRange] at h <;> nlinarith) (fun h => by rcases ctx.htb_hdr with h2|h2 <;> omega)),
                hfrq2 (tb + 16 * (8 * L) + 8 * l) (by omega) (ctx.htb_hdr.elim (fun h => by omega) (fun h => by omega))]
            simp [rdW, MachineState.getMem, hmq1],
          hScpb,
          show getS p11 (eAddr eBase k L 4 a) L = getS s (eAddr eBase k L 4 a) L from getS_congr fun l hl => by
            have hge := eAddr_ge eBase k L 4 a
            rw [show rdW p11 (eAddr eBase k L 4 a + 8 * l) = rdW nzs (eAddr eBase k L 4 a + 8 * l) by simp [rdW, MachineState.getMem, hmp11_nz]]
            exact hmem_nz_s _ (by omega) (ctx.he_hdr.elim (fun h => by omega) (fun h => by omega))]
      rfl
    have h0_q2 : ∀ u, u < k → peReadE q2 eBase k L 0 u = peReadE s eBase k L 0 u := fun u hu =>
      getS_congr fun l hl => hmem_q2_s _ (by have := eAddr_le_end (eBase := eBase) (k := k) (L := L) (bank := 0) (idx := u) (Or.inl ⟨by decide, hu⟩); omega)
        (by rintro (h|h)
            · rcases ctx.he_tb with h1|h1 <;> have := eAddr_ge eBase k L 0 u <;> have := eAddr_le_end (eBase := eBase) (k := k) (L := L) (bank := 0) (idx := u) (Or.inl ⟨by decide, hu⟩) <;> simp only [InRange] at h <;> omega
            · exact ctx.he_hdr.elim (fun h1 => by have := eAddr_le_end (eBase := eBase) (k := k) (L := L) (bank := 0) (idx := u) (Or.inl ⟨by decide, hu⟩); omega) (fun h1 => by have := eAddr_ge eBase k L 0 u; omega))
    have r_all := (((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rnz).thenDo
      ((GuardedRunsLe.of_exact ((((((((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5).thenDo rp6).thenDo rp7).thenDo rp8).thenDo rp9).thenDo rp10).thenDo rp11)).thenDo rcpb)).thenDo
      ((GuardedRunsLe.of_exact (rq1.thenDo rq2)).thenDo rsf)
    refine ⟨sf, r_all.mono (by simp only [cPeLeaf]; rw [hL30]; omega) (by simp only [instructionCycles, cPeLeaf]; rw [hL30]; omega),
      hpcsf, fun r hr h1 => (hcssf r hr h1).trans (hcs_q2 r hr h1),
      (hmem_q2_s.mono fun _ h => h.elim (fun h1 => Or.inl h1) (fun h2 => Or.inr (Or.inr h2))).trans (hmemsf.mono fun _ h => h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => Or.inr (Or.inr h2))),
      by rw [ite_eq_left hnz]; exact ⟨hbest_sf, fun u hu1 hu2 => (hcpf u hu1 hu2).trans (h0_q2 u (by omega))⟩⟩
  · have hpc_s : nzs.pc = BitVec.ofNat 64 (4096 + 4 * 1548) := by
      have := mt hnz_iff.mp hnz; simpa [this] using hpcnz
    refine ⟨nzs, ((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rnz).mono (by simp only [cPeLeaf]; rw [hL30]; omega) (by simp only [cPeLeaf]; rw [hL30]; omega),
      hpc_s, hcs_nz, hmem_nz_s.mono fun _ h => Or.inr (Or.inr h),
      by rw [ite_eq_right hnz]
         exact ⟨getS_congr fun l hl => hmem_nz_s _ (by omega) (ctx.htb_hdr.elim (fun h => by omega) (fun h => by omega)),
                fun u hu1 hu2 => getS_congr fun l hl => by
                  have hge := eAddr_ge eBase k L 1 u; have hle := eAddr_le_end (eBase := eBase) (k := k) (L := L) (bank := 1) (idx := u) (Or.inl ⟨by decide, by omega⟩)
                  exact hmem_nz_s _ (by omega) (ctx.he_hdr.elim (fun h => by omega) (fun h => by omega))⟩⟩

set_option maxHeartbeats 800000 in
/-- `pe_init` (`1209..1280 → 1281`): saves `ra` at `sb + 400`, sets `H_DREF_PTR(312)` to
`d_a` (`T_ONE` if `a = 0` else `&M[a-1][a-1]`), copies `T_BEST(16) := M[a][a]`, clears
`x[a..c-1]` and `best_x[a..c-1]`, sets `best_x[a] := 1`, `P[c] := 0`, `j := c - 1`, `fresh := 1`. -/
theorem pe_init_block {regions : MemoryRegions} {bBase mBase eBase k L sb tb a c ret : Nat}
    {B : Fin k → Fin k → Int}
    (ctx : PrimalEnumCtx regions bBase mBase eBase k L sb tb a c B)
    (hret : 4096 + 4 * ret < 2 ^ 64) {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_primal_block_enum))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 bBase)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 eBase)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 mBase)
    (h264_v : rdW s (sb + 264) = BitVec.ofNat 64 a)
    (h272_v : rdW s (sb + 272) = BitVec.ofNat 64 c)
    (htone : getS s (tb + 30 * (8 * L)) L = 1)
    (hM : ∀ r col, r < k → col ≤ r → getS s (triAddr mBase L r col) L = minorB (gramMat B) col r col) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (cPeInit L) (cPeInit L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1281) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (EnumMod eBase k L sb tb) ∧
      PrimalEnumInv ctx sf ∧
      rdW sf (sb + 400) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      rdW sf (sb + 408) = BitVec.ofNat 64 (c - 1) ∧
      rdW sf (sb + 416) = 1#64 ∧
      getS sf (tb + 16 * (8 * L)) L = bD (gramMat B) (a + 1) ∧
      peReadE sf eBase k L 4 c = 0 ∧
      peReadE sf eBase k L 1 a = 1 ∧
      (∀ u, a < u → u < c → peReadE sf eBase k L 1 u = 0) ∧
      (∀ u, a ≤ u → u < c → peReadE sf eBase k L 0 u = 0) := by
  have hL30 := ctx.hL30; have hk33 := ctx.hk33; have hac := ctx.hac; have hck := ctx.hck; have hd16 := ctx.hd16
  have hh_lt := ctx.hhdr.lt_pow64
  have htb_lt : tb + 47 * (8 * L) ≤ 2 ^ 64 := by have := ctx.htb.lt_pow64; omega
  have he_lt : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by have := ctx.he.lt_pow64; rw [show (5 * k + 1) * (8 * L) = 8 * ((5 * k + 1) * L) by ring]; omega
  have hm_lt : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by have := ctx.hm.lt_pow64; nlinarith
  have h264r := ctx.hhdr.slot (off := 33) (by decide)
  have h272r := ctx.hhdr.slot (off := 34) (by decide)
  have h312w := ctx.hhdr.slot (off := 39) (by decide)
  have h400w := ctx.hhdr.slot (off := 50) (by decide)
  have h408w := ctx.hhdr.slot (off := 51) (by decide)
  have h416w := ctx.hhdr.slot (off := 52) (by decide)
  let drefAddr := if a = 0 then tb + 30 * (8 * L) else triAddr mBase L (a - 1) (a - 1)
  -- 1209: save ra at sb+400
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s) (idx := 1209) (addr := sb + 400) (by omega) hpc dec_1209 (by rw [hx21, show (400 : BitVec 12) = BitVec.ofNat 12 400 from rfl, bv64_add_sext12_nat (off := 400) (by decide)]) h400w.1 h400w.2.1 h400w.2.2.1
  -- 1210..1223: compute drefAddr into sb+312
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 1210) (addr := sb + 264) (by omega) hpc1 dec_1210 (by rw [(hr1 .x21).trans hx21, show (264 : BitVec 12) = BitVec.ofNat 12 264 from rfl, bv64_add_sext12_nat (off := 264) (by decide)]) h264r.1 h264r.2.1 h264r.2.2.2 (by decide)
  have hx5_2' : s2.getReg .x5 = BitVec.ofNat 64 a := hx5_2.trans (by rw [hfr1 (sb + 264) (by omega) (by omega)]; exact h264_v)
  have hdref_run : ∃ d : State, GuardedRunsLe regions s2 d 13 13 ∧
      d.pc = BitVec.ofNat 64 (4096 + 4 * 1223) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → d.getReg r = s.getReg r) ∧
      d.mem = s1.mem ∧ d.getReg .x6 = BitVec.ofNat 64 drefAddr := by
    by_cases ha0 : a = 0
    · subst a
      obtain ⟨d1, rd1, hpcd1, hmd1, hrd1⟩ := step_br_ex (regions := regions) (s := s2) (idx := 1211) (target := 1212) (by omega) hpc2 dec_1211 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx5_2', getReg_x0]; simp [hpc2, pc_add4])
      obtain ⟨d2, rd2, hpcd2, hmd2, hx6_d2, hrd2⟩ := step_alu_ex (regions := regions) (s := d1) (idx := 1212) (rd := .x6) (val := 30#64) (by omega) hpcd1 dec_1212 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
      obtain ⟨d3, rd3, hpcd3, hmd3, hx6_d3, hrd3⟩ := step_alu_ex (regions := regions) (s := d2) (idx := 1213) (rd := .x6) (val := BitVec.ofNat 64 (30 * (8 * L))) (by omega) hpcd2 dec_1213 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx6_d2, (hrd2 .x18 (by decide)).trans ((hrd1 .x18).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18).trans hx18))), show (30#64 : BitVec 64) = BitVec.ofNat 64 30 from rfl, ← BitVec.ofNat_mul]) (by decide)
      obtain ⟨d4, rd4, hpcd4, hmd4, hx6_d4, hrd4⟩ := step_alu_ex (regions := regions) (s := d3) (idx := 1214) (rd := .x6) (val := BitVec.ofNat 64 (tb + 30 * (8 * L))) (by omega) hpcd3 dec_1214 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd3 .x22 (by decide)).trans ((hrd2 .x22 (by decide)).trans ((hrd1 .x22).trans ((hr2 .x22 (by decide)).trans ((hr1 .x22).trans hx22)))), hx6_d3, bv64_add]) (by decide)
      obtain ⟨d5, rd5, hpcd5, hmd5, hrd5⟩ := step_j_ex (regions := regions) (s := d4) (idx := 1215) (target := 1223) (by omega) hpcd4 dec_1215 (pc_jal_fwd (off := 32) (by decide) (by decide))
      refine ⟨d5, (GuardedRunsLe.of_exact ((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5)).mono (by omega) (by simp only [instructionCycles]; omega),
        hpcd5, fun r hr h1 => by
          have hn : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
          exact (hrd5 r).trans ((hrd4 r hn.2).trans ((hrd3 r hn.2).trans ((hrd2 r hn.2).trans ((hrd1 r).trans ((hr2 r hn.1).trans (hr1 r)))))),
        hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans hm2)))),
        by simp [drefAddr]; exact (hrd5 .x6).trans hx6_d4⟩
    · have hne0 : BitVec.ofNat 64 a ≠ 0#64 := fun h => ha0 (by have := congrArg BitVec.toNat h; rw [bv64_toNat_eq (by omega)] at this; simpa using this)
      obtain ⟨d1, rd1, hpcd1, hmd1, hrd1⟩ := step_br_ex (regions := regions) (s := s2) (idx := 1211) (target := 1216) (by omega) hpc2 dec_1211 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx5_2', getReg_x0]; simp only [bne_iff_ne, ne_eq, hne0, not_false_eq_true, ite_true, hpc2]
            rw [show (20 : BitVec 13) = BitVec.ofNat 13 20 from rfl]
            exact congrArg s2.setPC (pc_branch_fwd (idx := 1211) (target := 1216) (off := 20) (by decide) (by decide)))
      obtain ⟨d2, rd2, hpcd2, hmd2, hx28_d2, hrd2⟩ := step_alu_ex (regions := regions) (s := d1) (idx := 1216) (rd := .x28) (val := BitVec.ofNat 64 (a - 1)) (by omega) hpcd1 dec_1216 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd1 .x5).trans hx5_2', enum_bv64_add_neg1 (by omega) (by omega)]) (by decide)
      obtain ⟨d3, rd3, hpcd3, hmd3, hx6_d3, hrd3⟩ := step_alu_ex (regions := regions) (s := d2) (idx := 1217) (rd := .x6) (val := BitVec.ofNat 64 (a - 1) + 1#64) (by omega) hpcd2 dec_1217 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_d2, sext12_one]) (by decide)
      obtain ⟨d4, rd4, hpcd4, hmd4, hx6_d4, hrd4⟩ := step_alu_ex (regions := regions) (s := d3) (idx := 1218) (rd := .x6) (val := BitVec.ofNat 64 (a - 1) * (BitVec.ofNat 64 (a - 1) + 1#64)) (by omega) hpcd3 dec_1218 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd3 .x28 (by decide)).trans hx28_d2, hx6_d3]) (by decide)
      obtain ⟨d5, rd5, hpcd5, hmd5, hx6_d5, hrd5⟩ := step_alu_ex (regions := regions) (s := d4) (idx := 1219) (rd := .x6) (val := (BitVec.ofNat 64 (a - 1) * (BitVec.ofNat 64 (a - 1) + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpcd4 dec_1219 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx6_d4]) (by decide)
      obtain ⟨d6, rd6, hpcd6, hmd6, hx6_d6, hrd6⟩ := step_alu_ex (regions := regions) (s := d5) (idx := 1220) (rd := .x6) (val := (BitVec.ofNat 64 (a - 1) * (BitVec.ofNat 64 (a - 1) + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 (a - 1)) (by omega) hpcd5 dec_1220 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx6_d5, (hrd5 .x28 (by decide)).trans ((hrd4 .x28 (by decide)).trans ((hrd3 .x28 (by decide)).trans hx28_d2))]) (by decide)
      obtain ⟨d7, rd7, hpcd7, hmd7, hx6_d7, hrd7⟩ := step_alu_ex (regions := regions) (s := d6) (idx := 1221) (rd := .x6) (val := BitVec.ofNat 64 (triIdx (a - 1) (a - 1) * (8 * L))) (by omega) hpcd6 dec_1221 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx6_d6, (hrd6 .x18 (by decide)).trans ((hrd5 .x18 (by decide)).trans ((hrd4 .x18 (by decide)).trans ((hrd3 .x18 (by decide)).trans ((hrd2 .x18 (by decide)).trans ((hrd1 .x18).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18).trans hx18))))))), bv64_triIdx_mul8L (by omega) le_rfl (by omega)]) (by decide)
      obtain ⟨d8, rd8, hpcd8, hmd8, hx6_d8, hrd8⟩ := step_alu_ex (regions := regions) (s := d7) (idx := 1222) (rd := .x6) (val := BitVec.ofNat 64 (triAddr mBase L (a - 1) (a - 1))) (by omega) hpcd7 dec_1222 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrd7 .x24 (by decide)).trans ((hrd6 .x24 (by decide)).trans ((hrd5 .x24 (by decide)).trans ((hrd4 .x24 (by decide)).trans ((hrd3 .x24 (by decide)).trans ((hrd2 .x24 (by decide)).trans ((hrd1 .x24).trans ((hr2 .x24 (by decide)).trans ((hr1 .x24).trans hx24)))))))), hx6_d7, bv64_add]; rfl) (by decide)
      refine ⟨d8, (GuardedRunsLe.of_exact (((((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rd7).thenDo rd8)).mono (by omega) (by simp only [instructionCycles]; omega),
        hpcd8, fun r hr h1 => by
          have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
          exact (hrd8 r hn.2.1).trans ((hrd7 r hn.2.1).trans ((hrd6 r hn.2.1).trans ((hrd5 r hn.2.1).trans ((hrd4 r hn.2.1).trans ((hrd3 r hn.2.1).trans ((hrd2 r hn.2.2).trans ((hrd1 r).trans ((hr2 r hn.1).trans (hr1 r))))))))),
        hmd8.trans (hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans hm2))))))),
        by simp [drefAddr, ha0]; exact hx6_d8⟩
  obtain ⟨dr, rdr, hpcdr, hcsdr, hmdr_s1, hx6_dr⟩ := hdref_run
  -- 1223: sd sb[312], drefAddr
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (regions := regions) (s := dr) (idx := 1223) (addr := sb + 312) (by omega) hpcdr dec_1223 (by rw [(hcsdr .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21, show (312 : BitVec 12) = BitVec.ofNat 12 312 from rfl, bv64_add_sext12_nat (off := 312) (by decide)]) h312w.1 h312w.2.1 h312w.2.2.1
  have hcs3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s3.getReg r = s.getReg r := fun r hr h1 => (hr3 r).trans (hcsdr r hr h1)
  have hmem3 : MemExcept s s3 (fun addr => addr = sb + 400 ∨ addr = sb + 312) := fun addr ha hn => by
    rw [hfr3 addr ha (by omega), show rdW dr addr = rdW s1 addr by simp [rdW, MachineState.getMem, hmdr_s1], hfr1 addr ha (by omega)]
  -- 1224..1235: bi_copy(&T_BEST(16), &M[a][a], L)
  have h21_3 := (hcs3 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  have h22_3 := (hcs3 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
  have h24_3 := (hcs3 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24
  have h18_3 := (hcs3 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
  have h9_3 := (hcs3 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
  have h264_3 : rdW s3 (sb + 264) = BitVec.ofNat 64 a := (hmem3 _ (by omega) (by omega)).trans h264_v
  obtain ⟨c1, rc1, hpcc1, hmc1, hx5_c1, hrc1⟩ := step_ld_ex (regions := regions) (s := s3) (idx := 1224) (addr := sb + 264) (by omega) hpc3 dec_1224 (by rw [h21_3, show (264 : BitVec 12) = BitVec.ofNat 12 264 from rfl, bv64_add_sext12_nat (off := 264) (by decide)]) h264r.1 h264r.2.1 h264r.2.2.2 (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx28_c2, hrc2⟩ := step_alu_ex (regions := regions) (s := c1) (idx := 1225) (rd := .x28) (val := BitVec.ofNat 64 a + 1#64) (by omega) hpcc1 dec_1225 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_c1, h264_3, sext12_one]) (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx28_c3, hrc3⟩ := step_alu_ex (regions := regions) (s := c2) (idx := 1226) (rd := .x28) (val := BitVec.ofNat 64 a * (BitVec.ofNat 64 a + 1#64)) (by omega) hpcc2 dec_1226 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc2 .x5 (by decide)).trans (hx5_c1.trans h264_3), hx28_c2]) (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx28_c4, hrc4⟩ := step_alu_ex (regions := regions) (s := c3) (idx := 1227) (rd := .x28) (val := (BitVec.ofNat 64 a * (BitVec.ofNat 64 a + 1#64)) >>> (1 : BitVec 6).toNat) (by omega) hpcc3 dec_1227 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_c3]) (by decide)
  obtain ⟨c5, rc5, hpcc5, hmc5, hx28_c5, hrc5⟩ := step_alu_ex (regions := regions) (s := c4) (idx := 1228) (rd := .x28) (val := (BitVec.ofNat 64 a * (BitVec.ofNat 64 a + 1#64)) >>> (1 : BitVec 6).toNat + BitVec.ofNat 64 a) (by omega) hpcc4 dec_1228 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_c4, (hrc4 .x5 (by decide)).trans ((hrc3 .x5 (by decide)).trans ((hrc2 .x5 (by decide)).trans (hx5_c1.trans h264_3)))]) (by decide)
  obtain ⟨c6, rc6, hpcc6, hmc6, hx28_c6, hrc6⟩ := step_alu_ex (regions := regions) (s := c5) (idx := 1229) (rd := .x28) (val := BitVec.ofNat 64 (triIdx a a * (8 * L))) (by omega) hpcc5 dec_1229 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_c5, (hrc5 .x18 (by decide)).trans ((hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans h18_3)))), bv64_triIdx_mul8L (by omega) le_rfl (by omega)]) (by decide)
  obtain ⟨c7, rc7, hpcc7, hmc7, hx11_c7, hrc7⟩ := step_alu_ex (regions := regions) (s := c6) (idx := 1230) (rd := .x11) (val := BitVec.ofNat 64 (triAddr mBase L a a)) (by omega) hpcc6 dec_1230 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc6 .x24 (by decide)).trans ((hrc5 .x24 (by decide)).trans ((hrc4 .x24 (by decide)).trans ((hrc3 .x24 (by decide)).trans ((hrc2 .x24 (by decide)).trans ((hrc1 .x24 (by decide)).trans h24_3))))), hx28_c6, bv64_add]; rfl) (by decide)
  obtain ⟨c8, rc8, hpcc8, hmc8, hx10_c8, hrc8⟩ := step_alu_ex (regions := regions) (s := c7) (idx := 1231) (rd := .x10) (val := 16#64) (by omega) hpcc7 dec_1231 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨c9, rc9, hpcc9, hmc9, hx10_c9, hrc9⟩ := step_alu_ex (regions := regions) (s := c8) (idx := 1232) (rd := .x10) (val := BitVec.ofNat 64 (16 * (8 * L))) (by omega) hpcc8 dec_1232 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_c8, (hrc8 .x18 (by decide)).trans ((hrc7 .x18 (by decide)).trans ((hrc6 .x18 (by decide)).trans ((hrc5 .x18 (by decide)).trans ((hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans h18_3))))))), show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨c10, rc10, hpcc10, hmc10, hx10_c10, hrc10⟩ := step_alu_ex (regions := regions) (s := c9) (idx := 1233) (rd := .x10) (val := BitVec.ofNat 64 (tb + 16 * (8 * L))) (by omega) hpcc9 dec_1233 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc9 .x22 (by decide)).trans ((hrc8 .x22 (by decide)).trans ((hrc7 .x22 (by decide)).trans ((hrc6 .x22 (by decide)).trans ((hrc5 .x22 (by decide)).trans ((hrc4 .x22 (by decide)).trans ((hrc3 .x22 (by decide)).trans ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans h22_3)))))))), hx10_c9, bv64_add]) (by decide)
  obtain ⟨c11, rc11, hpcc11, hmc11, hx12_c11, hrc11⟩ := step_alu_ex (regions := regions) (s := c10) (idx := 1234) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpcc10 dec_1234 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrc10 .x9 (by decide)).trans ((hrc9 .x9 (by decide)).trans ((hrc8 .x9 (by decide)).trans ((hrc7 .x9 (by decide)).trans ((hrc6 .x9 (by decide)).trans ((hrc5 .x9 (by decide)).trans ((hrc4 .x9 (by decide)).trans ((hrc3 .x9 (by decide)).trans ((hrc2 .x9 (by decide)).trans ((hrc1 .x9 (by decide)).trans h9_3))))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨c12, rc12, hpcc12, hmc12, hx1_c12, hrc12⟩ := step_jal_ex (regions := regions) (s := c11) (idx := 1235) (target := lbl_bi_copy) (by omega) hpcc11 dec_1235 (pc_jal_bwd (off := 2092608) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hmc12_s3 : c12.mem = s3.mem := hmc12.trans (hmc11.trans (hmc10.trans (hmc9.trans (hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1))))))))))
  have hdisj_bm : tb + 16 * (8 * L) + 8 * L ≤ triAddr mBase L a a ∨ triAddr mBase L a a + 8 * L ≤ tb + 16 * (8 * L) := by
    have hle := triAddr_le_end (mBase := mBase) (L := L) (show a < k by omega) le_rfl
    have hge := triAddr_ge mBase L a a
    rcases ctx.hm_tb with h1|h1
    · right; omega
    · left; omega
  obtain ⟨cb, rcb, hpccb, hregcb, hmemcb, _, hScb⟩ :=
    run_bi_copy (pe_slot_buf1 ctx.htb (slot := 16) (by decide))
      (triAddr_buf ctx.hm (show a < k by omega) le_rfl)
      (Or.inr hdisj_bm) (by omega) (by omega) hpcc12 hx1_c12
      ((hrc12 .x10 (by decide)).trans ((hrc11 .x10 (by decide)).trans hx10_c10))
      ((hrc12 .x11 (by decide)).trans ((hrc11 .x11 (by decide)).trans ((hrc10 .x11 (by decide)).trans ((hrc9 .x11 (by decide)).trans ((hrc8 .x11 (by decide)).trans hx11_c7)))))
      ((hrc12 .x12 (by decide)).trans hx12_c11)
  have hcs_cb : ∀ r, IsCalleeSaved r → r ≠ .x1 → cb.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregcb r hn.1).trans ((hrc12 r h1).trans ((hrc11 r hn.2.2.2.2.1).trans ((hrc10 r hn.2.2.1).trans ((hrc9 r hn.2.2.1).trans ((hrc8 r hn.2.2.1).trans ((hrc7 r hn.2.2.2.1).trans ((hrc6 r hn.2.2.2.2.2).trans ((hrc5 r hn.2.2.2.2.2).trans ((hrc4 r hn.2.2.2.2.2).trans ((hrc3 r hn.2.2.2.2.2).trans ((hrc2 r hn.2.2.2.2.2).trans ((hrc1 r hn.2.1).trans (hcs3 r hr h1)))))))))))))
  -- 1236..1237: sb[408] := a; 1238..1256: pe_clear_loop
  have h21_cb := (hcs_cb .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  have hmem_cb_s : MemExcept s cb (fun addr => addr = sb + 400 ∨ addr = sb + 312 ∨ InRange addr (tb + 16 * (8 * L)) (tb + 17 * (8 * L))) :=
    (hmem3.mono fun _ h => h.elim (fun h1 => Or.inl h1) (fun h2 => Or.inr (Or.inl h2))).trans
      ((MemExcept.of_mem_eq hmc12_s3 _).trans (MemExcept.of_memOnlyIn hmemcb fun addr h1 h2 => Or.inr (Or.inr ⟨h1, by omega⟩)))
  have hinv_cb : PrimalEnumInv ctx cb := by
    refine ⟨(hcs_cb .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8,
      (hcs_cb .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9,
      (hcs_cb .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18,
      (hcs_cb .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19,
      h21_cb,
      (hcs_cb .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22,
      (hcs_cb .x23 (by simp [IsCalleeSaved]) (by decide)).trans hx23,
      (hcs_cb .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24,
      (hmem_cb_s _ (by omega) (by rintro (h|h|h); omega; omega; exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega))).trans h264_v,
      (hmem_cb_s _ (by omega) (by rintro (h|h|h); omega; omega; exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega))).trans h272_v,
      by rw [hmemcb.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
             pe_rdW_of_mem_eq (s1 := c12) (s2 := s3) (by simp [hmc12_s3]), hwr3, hx6_dr],
      (getS_congr fun l hl => hmem_cb_s _ (by have := ctx.h_tone.lt_pow64; omega) (by rintro (h|h|h) <;> [exact ctx.htb_hdr.elim (fun h1 => by omega) (fun h1 => by omega); exact ctx.htb_hdr.elim (fun h1 => by omega) (fun h1 => by omega); (simp only [InRange] at h; omega)])).trans htone,
      fun r col hr hcol => by
        have hle := triAddr_le_end (mBase := mBase) (L := L) hr hcol
        have hge := triAddr_ge mBase L r col
        rw [show getS cb _ L = getS s _ L from getS_congr fun l hl => hmem_cb_s _ (by omega)
          (by rintro (h|h|h) <;> [exact ctx.hm_hdr.elim (fun h1 => by omega) (fun h1 => by omega); exact ctx.hm_hdr.elim (fun h1 => by omega) (fun h1 => by omega); exact ctx.hm_tb.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)])]
        exact hM r col hr hcol⟩
  obtain ⟨j1, rj1, hpcj1, hmj1, hx5_j1, hrj1⟩ := step_ld_ex (regions := regions) (s := cb) (idx := 1236) (addr := sb + 264) (by omega) hpccb dec_1236 (by rw [h21_cb, show (264 : BitVec 12) = BitVec.ofNat 12 264 from rfl, bv64_add_sext12_nat (off := 264) (by decide)]) h264r.1 h264r.2.1 h264r.2.2.2 (by decide)
  obtain ⟨j2, rj2, hpcj2, hwrj2, hfrj2, hrj2⟩ := step_sd_ex (regions := regions) (s := j1) (idx := 1237) (addr := sb + 408) (by omega) hpcj1 dec_1237 (by rw [(hrj1 .x21 (by decide)).trans h21_cb, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408w.1 h408w.2.1 h408w.2.2.1
  have hcs_j2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → j2.getReg r = s.getReg r := fun r hr h1 =>
    (hrj2 r).trans ((hrj1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans (hcs_cb r hr h1))
  have hmem_j2_cb : MemExcept cb j2 (fun addr => addr = sb + 408) := fun addr ha hn => by
    rw [hfrj2 addr ha (by omega)]; simp [rdW, MachineState.getMem, hmj1]
  have hinv_j2 := peInv_preserve ctx hinv_cb (fun r hr h1 => (hrj2 r).trans (hrj1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)))
    (hmem_j2_cb.mono fun addr ha => ⟨Or.inr (Or.inr (by simp [EnumHdr, ha])), by omega⟩)
  obtain ⟨cl, rcl, hpccl, hcscl, hmemcl, hclrcl⟩ :=
    pe_clear_loop ctx (c - a) a j2 (by omega) hpcj2 hinv_j2
      (hwrj2.trans (hx5_j1.trans hinv_cb.2.2.2.2.2.2.2.2.1)) (fun _ h1 h2 => by omega)
  have hcs_cl : ∀ r, IsCalleeSaved r → r ≠ .x1 → cl.getReg r = s.getReg r := fun r hr h1 =>
    (hcscl r hr h1).trans (hcs_j2 r hr h1)
  have hinv_cl := peInv_preserve ctx hinv_j2 hcscl (hmemcl.mono fun addr ha =>
    ⟨ha.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (by simp [EnumHdr, h]))),
     ha.elim (fun h => ctx.he_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)) (fun h => by omega)⟩)
  -- 1257..1267: bi_copy(&best_x[a], &T_ONE(30), L)
  have h21_cl := (hcs_cl .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  have h22_cl := (hcs_cl .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22
  have h23_cl := (hcs_cl .x23 (by simp [IsCalleeSaved]) (by decide)).trans hx23
  have h18_cl := (hcs_cl .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
  have h9_cl := (hcs_cl .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
  have h8_cl := (hcs_cl .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8
  have hbxa_le := eAddr_le_end (eBase := eBase) (L := L) (bank := 1) (Or.inl ⟨by decide, (by omega : a < k)⟩)
  obtain ⟨e1, re1, hpce1, hme1, hx5_e1, hre1⟩ := step_ld_ex (regions := regions) (s := cl) (idx := 1257) (addr := sb + 264) (by omega) hpccl dec_1257 (by rw [h21_cl, show (264 : BitVec 12) = BitVec.ofNat 12 264 from rfl, bv64_add_sext12_nat (off := 264) (by decide)]) h264r.1 h264r.2.1 h264r.2.2.2 (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx28_e2, hre2⟩ := step_alu_ex (regions := regions) (s := e1) (idx := 1258) (rd := .x28) (val := 1#64) (by omega) hpce1 dec_1258 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hx28_e3, hre3⟩ := step_alu_ex (regions := regions) (s := e2) (idx := 1259) (rd := .x28) (val := BitVec.ofNat 64 1 * BitVec.ofNat 64 k) (by omega) hpce2 dec_1259 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_e2, (hre2 .x8 (by decide)).trans ((hre1 .x8 (by decide)).trans h8_cl)]) (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx28_e4, hre4⟩ := step_alu_ex (regions := regions) (s := e3) (idx := 1260) (rd := .x28) (val := BitVec.ofNat 64 1 * BitVec.ofNat 64 k + BitVec.ofNat 64 a) (by omega) hpce3 dec_1260 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_e3, (hre3 .x5 (by decide)).trans ((hre2 .x5 (by decide)).trans (hx5_e1.trans hinv_cl.2.2.2.2.2.2.2.2.1))]) (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx28_e5, hre5⟩ := step_alu_ex (regions := regions) (s := e4) (idx := 1261) (rd := .x28) (val := (BitVec.ofNat 64 1 * BitVec.ofNat 64 k + BitVec.ofNat 64 a) * BitVec.ofNat 64 (8 * L)) (by omega) hpce4 dec_1261 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_e4, (hre4 .x18 (by decide)).trans ((hre3 .x18 (by decide)).trans ((hre2 .x18 (by decide)).trans ((hre1 .x18 (by decide)).trans h18_cl)))]) (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx10_e6, hre6⟩ := step_alu_ex (regions := regions) (s := e5) (idx := 1262) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 1 a)) (by omega) hpce5 dec_1262 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre5 .x23 (by decide)).trans ((hre4 .x23 (by decide)).trans ((hre3 .x23 (by decide)).trans ((hre2 .x23 (by decide)).trans ((hre1 .x23 (by decide)).trans h23_cl)))), hx28_e5, pe_bv64_eAddr_eq (by unfold eAddr at hbxa_le; omega)]) (by decide)
  obtain ⟨e7, re7, hpce7, hme7, hx11_e7, hre7⟩ := step_alu_ex (regions := regions) (s := e6) (idx := 1263) (rd := .x11) (val := 30#64) (by omega) hpce6 dec_1263 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨e8, re8, hpce8, hme8, hx11_e8, hre8⟩ := step_alu_ex (regions := regions) (s := e7) (idx := 1264) (rd := .x11) (val := BitVec.ofNat 64 (30 * (8 * L))) (by omega) hpce7 dec_1264 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx11_e7, (hre7 .x18 (by decide)).trans ((hre6 .x18 (by decide)).trans ((hre5 .x18 (by decide)).trans ((hre4 .x18 (by decide)).trans ((hre3 .x18 (by decide)).trans ((hre2 .x18 (by decide)).trans ((hre1 .x18 (by decide)).trans h18_cl)))))), show (30#64 : BitVec 64) = BitVec.ofNat 64 30 from rfl, ← BitVec.ofNat_mul]) (by decide)
  obtain ⟨e9, re9, hpce9, hme9, hx11_e9, hre9⟩ := step_alu_ex (regions := regions) (s := e8) (idx := 1265) (rd := .x11) (val := BitVec.ofNat 64 (tb + 30 * (8 * L))) (by omega) hpce8 dec_1265 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre8 .x22 (by decide)).trans ((hre7 .x22 (by decide)).trans ((hre6 .x22 (by decide)).trans ((hre5 .x22 (by decide)).trans ((hre4 .x22 (by decide)).trans ((hre3 .x22 (by decide)).trans ((hre2 .x22 (by decide)).trans ((hre1 .x22 (by decide)).trans h22_cl))))))), hx11_e8, bv64_add]) (by decide)
  obtain ⟨e10, re10, hpce10, hme10, hx12_e10, hre10⟩ := step_alu_ex (regions := regions) (s := e9) (idx := 1266) (rd := .x12) (val := BitVec.ofNat 64 L) (by omega) hpce9 dec_1266 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hre9 .x9 (by decide)).trans ((hre8 .x9 (by decide)).trans ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans h9_cl)))))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨e11, re11, hpce11, hme11, hx1_e11, hre11⟩ := step_jal_ex (regions := regions) (s := e10) (idx := 1267) (target := lbl_bi_copy) (by omega) hpce10 dec_1267 (pc_jal_bwd (off := 2092480) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hme11_cl : e11.mem = cl.mem := hme11.trans (hme10.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))))))
  have hdisj_bx1 : eAddr eBase k L 1 a + 8 * L ≤ tb + 30 * (8 * L) ∨ tb + 30 * (8 * L) + 8 * L ≤ eAddr eBase k L 1 a := by
    have hge := eAddr_ge eBase k L 1 a
    rcases ctx.he_tb with h1|h1
    · left; omega
    · right; omega
  obtain ⟨bx1, rbx1, hpcbx1, hregbx1, hmembx1, _, hSbx1⟩ :=
    run_bi_copy (eAddr_buf ctx.he (bank := 1) (Or.inl ⟨by decide, (by omega : a < k)⟩)) ctx.h_tone (Or.inr hdisj_bx1) (by omega) (by omega) hpce11 hx1_e11
      ((hre11 .x10 (by decide)).trans ((hre10 .x10 (by decide)).trans ((hre9 .x10 (by decide)).trans ((hre8 .x10 (by decide)).trans ((hre7 .x10 (by decide)).trans hx10_e6)))))
      ((hre11 .x11 (by decide)).trans ((hre10 .x11 (by decide)).trans hx11_e9))
      ((hre11 .x12 (by decide)).trans hx12_e10)
  have hcs_bx1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → bx1.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregbx1 r hn.1).trans ((hre11 r h1).trans ((hre10 r hn.2.2.2.2.1).trans ((hre9 r hn.2.2.2.1).trans ((hre8 r hn.2.2.2.1).trans ((hre7 r hn.2.2.2.1).trans ((hre6 r hn.2.2.1).trans ((hre5 r hn.2.2.2.2.2).trans ((hre4 r hn.2.2.2.2.2).trans ((hre3 r hn.2.2.2.2.2).trans ((hre2 r hn.2.2.2.2.2).trans ((hre1 r hn.2.1).trans (hcs_cl r hr h1))))))))))))
  -- 1268..1275: bi_zero(&P[c], L)
  have h21_bx1 := (hcs_bx1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  have h23_bx1 := (hcs_bx1 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hx23
  have h18_bx1 := (hcs_bx1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18
  have h9_bx1 := (hcs_bx1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9
  have h8_bx1 := (hcs_bx1 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8
  have h272_bx1 : rdW bx1 (sb + 272) = BitVec.ofNat 64 c := by
    have hge := eAddr_ge eBase k L 1 a
    rw [hmembx1.rdW_eq (by omega) (ctx.he_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        pe_rdW_of_mem_eq (s1 := e11) (s2 := cl) (by simp [hme11_cl])]
    exact hinv_cl.2.2.2.2.2.2.2.2.2.1
  have hpc_idx : (4 < 5 ∧ c < k) ∨ (4 = 4 ∧ c = k) := by
    by_cases hceq : c = k
    · exact Or.inr ⟨rfl, hceq⟩
    · exact Or.inl ⟨by decide, by omega⟩
  have hpc_le := eAddr_le_end (eBase := eBase) (L := L) hpc_idx
  obtain ⟨z1, rz1, hpcz1, hmz1, hx5_z1, hrz1⟩ := step_ld_ex (regions := regions) (s := bx1) (idx := 1268) (addr := sb + 272) (by omega) hpcbx1 dec_1268 (by rw [h21_bx1, show (272 : BitVec 12) = BitVec.ofNat 12 272 from rfl, bv64_add_sext12_nat (off := 272) (by decide)]) h272r.1 h272r.2.1 h272r.2.2.2 (by decide)
  obtain ⟨z2, rz2, hpcz2, hmz2, hx28_z2, hrz2⟩ := step_alu_ex (regions := regions) (s := z1) (idx := 1269) (rd := .x28) (val := 4#64) (by omega) hpcz1 dec_1269 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
  obtain ⟨z3, rz3, hpcz3, hmz3, hx28_z3, hrz3⟩ := step_alu_ex (regions := regions) (s := z2) (idx := 1270) (rd := .x28) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 k) (by omega) hpcz2 dec_1270 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_z2, (hrz2 .x8 (by decide)).trans ((hrz1 .x8 (by decide)).trans h8_bx1)]) (by decide)
  obtain ⟨z4, rz4, hpcz4, hmz4, hx28_z4, hrz4⟩ := step_alu_ex (regions := regions) (s := z3) (idx := 1271) (rd := .x28) (val := BitVec.ofNat 64 4 * BitVec.ofNat 64 k + BitVec.ofNat 64 c) (by omega) hpcz3 dec_1271 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_z3, (hrz3 .x5 (by decide)).trans ((hrz2 .x5 (by decide)).trans (hx5_z1.trans h272_bx1))]) (by decide)
  obtain ⟨z5, rz5, hpcz5, hmz5, hx28_z5, hrz5⟩ := step_alu_ex (regions := regions) (s := z4) (idx := 1272) (rd := .x28) (val := (BitVec.ofNat 64 4 * BitVec.ofNat 64 k + BitVec.ofNat 64 c) * BitVec.ofNat 64 (8 * L)) (by omega) hpcz4 dec_1272 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_z4, (hrz4 .x18 (by decide)).trans ((hrz3 .x18 (by decide)).trans ((hrz2 .x18 (by decide)).trans ((hrz1 .x18 (by decide)).trans h18_bx1)))]) (by decide)
  obtain ⟨z6, rz6, hpcz6, hmz6, hx10_z6, hrz6⟩ := step_alu_ex (regions := regions) (s := z5) (idx := 1273) (rd := .x10) (val := BitVec.ofNat 64 (eAddr eBase k L 4 c)) (by omega) hpcz5 dec_1273 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrz5 .x23 (by decide)).trans ((hrz4 .x23 (by decide)).trans ((hrz3 .x23 (by decide)).trans ((hrz2 .x23 (by decide)).trans ((hrz1 .x23 (by decide)).trans h23_bx1)))), hx28_z5, pe_bv64_eAddr_eq (by unfold eAddr at hpc_le; omega)]) (by decide)
  obtain ⟨z7, rz7, hpcz7, hmz7, hx11_z7, hrz7⟩ := step_alu_ex (regions := regions) (s := z6) (idx := 1274) (rd := .x11) (val := BitVec.ofNat 64 L) (by omega) hpcz6 dec_1274 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrz6 .x9 (by decide)).trans ((hrz5 .x9 (by decide)).trans ((hrz4 .x9 (by decide)).trans ((hrz3 .x9 (by decide)).trans ((hrz2 .x9 (by decide)).trans ((hrz1 .x9 (by decide)).trans h9_bx1))))), sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨z8, rz8, hpcz8, hmz8, hx1_z8, hrz8⟩ := step_jal_ex (regions := regions) (s := z7) (idx := 1275) (target := lbl_bi_zero) (by omega) hpcz7 dec_1275 (pc_jal_bwd (off := 2092416) (by decide) (by decide) (by omega) (by simp [lbl_bi_zero])) (by decide)
  have hmz8_bx1 : z8.mem = bx1.mem := hmz8.trans (hmz7.trans (hmz6.trans (hmz5.trans (hmz4.trans (hmz3.trans (hmz2.trans hmz1))))))
  obtain ⟨pz, rpz, hpcpz, hregpz, hmempz, hUpz⟩ :=
    run_bi_zero (eAddr_buf ctx.he hpc_idx) (by omega) (by omega) hpcz8 hx1_z8
      ((hrz8 .x10 (by decide)).trans ((hrz7 .x10 (by decide)).trans hx10_z6))
      ((hrz8 .x11 (by decide)).trans hx11_z7)
  have hcs_pz : ∀ r, IsCalleeSaved r → r ≠ .x1 → pz.getReg r = s.getReg r := fun r hr h1 => by
    have hn : IsNotLeafTemp r ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hregpz r hn.1).trans ((hrz8 r h1).trans ((hrz7 r hn.2.2.2.1).trans ((hrz6 r hn.2.2.1).trans ((hrz5 r hn.2.2.2.2).trans ((hrz4 r hn.2.2.2.2).trans ((hrz3 r hn.2.2.2.2).trans ((hrz2 r hn.2.2.2.2).trans ((hrz1 r hn.2.1).trans (hcs_bx1 r hr h1)))))))))
  -- 1276..1280: j := c - 1; fresh := 1
  have h21_pz := (hcs_pz .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21
  have h272_pz : rdW pz (sb + 272) = BitVec.ofNat 64 c := by
    have hge := eAddr_ge eBase k L 4 c
    rw [hmempz.rdW_eq (by omega) (ctx.he_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
        pe_rdW_of_mem_eq (s1 := z8) (s2 := bx1) (by simp [hmz8_bx1]), h272_bx1]
  obtain ⟨f1, rf1, hpcf1, hmf1, hx5_f1, hrf1⟩ := step_ld_ex (regions := regions) (s := pz) (idx := 1276) (addr := sb + 272) (by omega) hpcpz dec_1276 (by rw [h21_pz, show (272 : BitVec 12) = BitVec.ofNat 12 272 from rfl, bv64_add_sext12_nat (off := 272) (by decide)]) h272r.1 h272r.2.1 h272r.2.2.2 (by decide)
  obtain ⟨f2, rf2, hpcf2, hmf2, hx5_f2, hrf2⟩ := step_alu_ex (regions := regions) (s := f1) (idx := 1277) (rd := .x5) (val := BitVec.ofNat 64 (c - 1)) (by omega) hpcf1 dec_1277 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_f1, h272_pz, enum_bv64_add_neg1 (by omega) (by omega)]) (by decide)
  obtain ⟨f3, rf3, hpcf3, hwrf3, hfrf3, hrf3⟩ := step_sd_ex (regions := regions) (s := f2) (idx := 1278) (addr := sb + 408) (by omega) hpcf2 dec_1278 (by rw [(hrf2 .x21 (by decide)).trans ((hrf1 .x21 (by decide)).trans h21_pz), show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408w.1 h408w.2.1 h408w.2.2.1
  obtain ⟨f4, rf4, hpcf4, hmf4, hx5_f4, hrf4⟩ := step_alu_ex (regions := regions) (s := f3) (idx := 1279) (rd := .x5) (val := 1#64) (by omega) hpcf3 dec_1279 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0, sext12_one, BitVec.zero_add]) (by decide)
  obtain ⟨f5, rf5, hpcf5, hwrf5, hfrf5, hrf5⟩ := step_sd_ex (regions := regions) (s := f4) (idx := 1280) (addr := sb + 416) (by omega) hpcf4 dec_1280 (by rw [(hrf4 .x21 (by decide)).trans ((hrf3 .x21).trans ((hrf2 .x21 (by decide)).trans ((hrf1 .x21 (by decide)).trans h21_pz))), show (416 : BitVec 12) = BitVec.ofNat 12 416 from rfl, bv64_add_sext12_nat (off := 416) (by decide)]) h416w.1 h416w.2.1 h416w.2.2.1
  have hcs_f5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → f5.getReg r = s.getReg r := fun r hr h1 => by
    have h5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrf5 r).trans ((hrf4 r h5).trans ((hrf3 r).trans ((hrf2 r h5).trans ((hrf1 r h5).trans (hcs_pz r hr h1)))))
  have hmem_f5_pz : MemExcept pz f5 (fun addr => addr = sb + 408 ∨ addr = sb + 416) := fun addr ha hn => by
    rw [hfrf5 addr ha (by omega), pe_rdW_of_mem_eq hmf4, hfrf3 addr ha (by omega), pe_rdW_of_mem_eq (hmf2.trans hmf1)]
  have hmem_all : MemExcept s f5 (EnumMod eBase k L sb tb) :=
    (hmem_cb_s.mono fun _ h => by rcases h with h|h|h <;> [exact Or.inr (Or.inr (by simp [EnumHdr, h])); exact Or.inr (Or.inr (by simp [EnumHdr, h])); exact Or.inr (Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩))]).trans
      ((hmem_j2_cb.mono fun _ h => Or.inr (Or.inr (by simp [EnumHdr, h]))).trans
        ((hmemcl.mono fun _ h => h.elim (fun h1 => Or.inl h1) (fun h2 => Or.inr (Or.inr (by simp [EnumHdr, h2])))).trans
          ((MemExcept.of_mem_eq hme11_cl _).trans
            ((MemExcept.of_memOnlyIn hmembx1 fun addr h1 h2 => Or.inl ⟨(eAddr_ge eBase k L 1 a).trans h1, h2.trans_le hbxa_le⟩).trans
              ((MemExcept.of_mem_eq hmz8_bx1 _).trans
                ((MemExcept.of_memOnlyIn hmempz fun addr h1 h2 => Or.inl ⟨(eAddr_ge eBase k L 4 c).trans h1, h2.trans_le hpc_le⟩).trans
                  (hmem_f5_pz.mono fun _ h => Or.inr (Or.inr (by rcases h with h|h <;> simp [EnumHdr, h])))))))))
  have hinv_f5 : PrimalEnumInv ctx f5 :=
    peInv_preserve ctx
      (peInv_preserve ctx hinv_cl
        (fun r hr h1 => (hregbx1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans
          ((hre11 r h1).trans ((hre10 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans ((hre9 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans ((hre8 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans ((hre7 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans ((hre6 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans ((hre5 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans ((hre4 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans ((hre3 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans ((hre2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans (hre1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)))))))))))))
        ((MemExcept.of_mem_eq hme11_cl _).trans (MemExcept.of_memOnlyIn hmembx1 fun addr h1 h2 =>
          ⟨Or.inl ⟨(eAddr_ge eBase k L 1 a).trans h1, h2.trans_le hbxa_le⟩,
           ctx.he_hdr.elim (fun h => by have := h2.trans_le hbxa_le; omega) (fun h => by have := (eAddr_ge eBase k L 1 a).trans h1; omega)⟩)))
      (fun r hr h1 => (hrf5 r).trans ((hrf4 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans ((hrf3 r).trans ((hrf2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans ((hrf1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans ((hregpz r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans ((hrz8 r h1).trans ((hrz7 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans ((hrz6 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans ((hrz5 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans ((hrz4 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans ((hrz3 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans ((hrz2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans (hrz1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)))))))))))))))
      ((MemExcept.of_mem_eq hmz8_bx1 _).trans ((MemExcept.of_memOnlyIn hmempz fun addr h1 h2 =>
        ⟨Or.inl ⟨(eAddr_ge eBase k L 4 c).trans h1, h2.trans_le hpc_le⟩,
         ctx.he_hdr.elim (fun h => by have := h2.trans_le hpc_le; omega) (fun h => by have := (eAddr_ge eBase k L 4 c).trans h1; omega)⟩).trans
        (hmem_f5_pz.mono fun _ h => ⟨Or.inr (Or.inr (by rcases h with h|h <;> simp [EnumHdr, h])), by omega⟩)))
  have r_all :=
    ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo rdr).thenDo
      ((GuardedRunsLe.of_exact (r3.thenDo (((((((((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7).thenDo rc8).thenDo rc9).thenDo rc10).thenDo rc11).thenDo rc12))).thenDo rcb)).thenDo
      ((((GuardedRunsLe.of_exact (rj1.thenDo rj2)).thenDo rcl).thenDo
        ((GuardedRunsLe.of_exact ((((((((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo re9).thenDo re10).thenDo re11)).thenDo rbx1)).thenDo
        (((GuardedRunsLe.of_exact ((((((((rz1.thenDo rz2).thenDo rz3).thenDo rz4).thenDo rz5).thenDo rz6).thenDo rz7).thenDo rz8))).thenDo rpz).thenDo
          (GuardedRunsLe.of_exact ((((rf1.thenDo rf2).thenDo rf3).thenDo rf4).thenDo rf5))))
  refine ⟨f5, r_all.mono (by simp only [cPeInit, cPeClr]; have : (c - a) * (30 + 2 * (3 + 8 * L)) ≤ 16 * (30 + 2 * (3 + 8 * L)) := Nat.mul_le_mul_right _ hd16; omega)
      (by simp only [instructionCycles, cPeInit, cPeClr]; have : (c - a) * (30 + 2 * (3 + 8 * L)) ≤ 16 * (30 + 2 * (3 + 8 * L)) := Nat.mul_le_mul_right _ hd16; omega),
    hpcf5, hcs_f5, hmem_all, hinv_f5,
    by have hge4c := eAddr_ge eBase k L 4 c; have hge1a := eAddr_ge eBase k L 1 a
       rw [hmem_f5_pz _ (by omega) (by omega), hmempz.rdW_eq (by omega) (ctx.he_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
           pe_rdW_of_mem_eq (s1 := z8) (s2 := bx1) (by simp [hmz8_bx1]),
           hmembx1.rdW_eq (by omega) (ctx.he_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
           pe_rdW_of_mem_eq (s1 := e11) (s2 := cl) (by simp [hme11_cl]),
           hmemcl _ (by omega) (by rintro (h|h) <;> [exact ctx.he_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); omega]),
           hmem_j2_cb _ (by omega) (by omega),
           hmemcb.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
           pe_rdW_of_mem_eq (s1 := c12) (s2 := s3) (by simp [hmc12_s3]),
           hfr3 _ (by omega) (by omega), pe_rdW_of_mem_eq hmdr_s1, hwr1, hra],
    by rw [hfrf5 _ (by omega) (by omega), pe_rdW_of_mem_eq hmf4, hwrf3, hx5_f2],
    by rw [hwrf5, hx5_f4],
    by rw [show getS f5 _ L = getS cb _ L from getS_congr fun l hl => by
          have hge4c := eAddr_ge eBase k L 4 c; have hge1a := eAddr_ge eBase k L 1 a
          rw [hmem_f5_pz _ (by omega) (ctx.htb_hdr.elim (fun h => by omega) (fun h => by omega)),
              hmempz.rdW_eq (by omega) (ctx.he_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
              pe_rdW_of_mem_eq (s1 := z8) (s2 := bx1) (by simp [hmz8_bx1]),
              hmembx1.rdW_eq (by omega) (ctx.he_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
              pe_rdW_of_mem_eq (s1 := e11) (s2 := cl) (by simp [hme11_cl]),
              hmemcl _ (by omega) (by rintro (h|h) <;> [exact ctx.he_tb.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); exact ctx.htb_hdr.elim (fun h1 => by omega) (fun h1 => by omega)]),
              hmem_j2_cb _ (by omega) (ctx.htb_hdr.elim (fun h => by omega) (fun h => by omega))],
          hScb, show getS c12 _ L = getS s _ L from getS_congr fun l hl => by
            have hle := triAddr_le_end (mBase := mBase) (L := L) (show a < k by omega) le_rfl
            have hge := triAddr_ge mBase L a a
            rw [pe_rdW_of_mem_eq (s1 := c12) (s2 := s3) (by simp [hmc12_s3])]
            exact hmem3 _ (by omega) (ctx.hm_hdr.elim (fun h => by omega) (fun h => by omega)),
          hM a a (by omega) le_rfl, minorB_diag (gramMat B) (by omega)],
    by have hu : getU f5 (eAddr eBase k L 4 c) L = 0 := by
         have hge := eAddr_ge eBase k L 4 c
         rw [show getU f5 _ L = getU pz _ L from getU_congr fun l hl => hmem_f5_pz _ (by omega) (ctx.he_hdr.elim (fun h => by omega) (fun h => by omega)), hUpz]
       unfold peReadE getS; dsimp only; rw [hu]; simp,
    by rw [show peReadE f5 eBase k L 1 a = peReadE bx1 eBase k L 1 a from getS_congr fun l hl => by
          have hd := eAddr_disj (eBase := eBase) (L := L) (b1 := 1) (b2 := 4) (Or.inl ⟨by decide, (by omega : a < k)⟩) hpc_idx (Or.inl (by decide))
          have hge := eAddr_ge eBase k L 1 a
          rw [hmem_f5_pz _ (by omega) (ctx.he_hdr.elim (fun h => by omega) (fun h => by omega)),
              hmempz.rdW_eq (by omega) (hd.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))), pe_rdW_of_mem_eq (s1 := z8) (s2 := bx1) (by simp [hmz8_bx1])]]
       unfold peReadE
       rw [hSbx1, show getS e11 _ L = getS cl _ L from getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hme11_cl],
          hinv_cl.2.2.2.2.2.2.2.2.2.2.2.1],
    fun u hu1 hu2 => by
      have huk : u < k := by omega
      have hge := eAddr_ge eBase k L 1 u; have hle := eAddr_le_end (eBase := eBase) (L := L) (bank := 1) (Or.inl ⟨by decide, huk⟩)
      have hd1 := eAddr_disj (eBase := eBase) (L := L) (b1 := 1) (b2 := 4) (Or.inl ⟨by decide, huk⟩) hpc_idx (Or.inl (by decide))
      have hd2 := eAddr_disj (eBase := eBase) (L := L) (b1 := 1) (b2 := 1) (Or.inl ⟨by decide, huk⟩) (Or.inl ⟨by decide, (by omega : a < k)⟩) (Or.inr (by omega))
      rw [show peReadE f5 eBase k L 1 u = peReadE cl eBase k L 1 u from getS_congr fun l hl => by
        rw [hmem_f5_pz _ (by omega) (ctx.he_hdr.elim (fun h => by omega) (fun h => by omega)),
            hmempz.rdW_eq (by omega) (hd1.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))), pe_rdW_of_mem_eq (s1 := z8) (s2 := bx1) (by simp [hmz8_bx1]),
            hmembx1.rdW_eq (by omega) (hd2.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))), pe_rdW_of_mem_eq (s1 := e11) (s2 := cl) (by simp [hme11_cl])]]
      exact (hclrcl u hu1.le hu2).2,
    fun u hu1 hu2 => by
      have huk : u < k := by omega
      have hge := eAddr_ge eBase k L 0 u; have hle := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, huk⟩)
      have hd1 := eAddr_disj (eBase := eBase) (L := L) (b1 := 0) (b2 := 4) (Or.inl ⟨by decide, huk⟩) hpc_idx (Or.inl (by decide))
      have hd2 := eAddr_disj (eBase := eBase) (L := L) (b1 := 0) (b2 := 1) (Or.inl ⟨by decide, huk⟩) (Or.inl ⟨by decide, (by omega : a < k)⟩) (Or.inl (by decide))
      rw [show peReadE f5 eBase k L 0 u = peReadE cl eBase k L 0 u from getS_congr fun l hl => by
        rw [hmem_f5_pz _ (by omega) (ctx.he_hdr.elim (fun h => by omega) (fun h => by omega)),
            hmempz.rdW_eq (by omega) (hd1.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))), pe_rdW_of_mem_eq (s1 := z8) (s2 := bx1) (by simp [hmz8_bx1]),
            hmembx1.rdW_eq (by omega) (hd2.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))), pe_rdW_of_mem_eq (s1 := e11) (s2 := cl) (by simp [hme11_cl])]]
      exact (hclrcl u hu1 hu2).1⟩

/-! ## 4. Signed Helpers and `sj` Accumulation Loops (`1349..1375`, `1576..1602`) -/

theorem pe_int_eq_of_emod_zero {a b m : Int} (hm : 0 < m)
    (hmod : (a - b) % (2 * m) = 0) (ha1 : -m ≤ a) (ha2 : a < m) (hb1 : -m ≤ b) (hb2 : b < m) :
    a = b := by
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod
  have h1 : -2 * m < a - b := by omega
  have h2 : a - b < 2 * m := by omega
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq
  omega

/-- Exact signed `L`-limb addition when the sum fits in `[-2^(64L-1), 2^(64L-1)-1]`. -/
theorem pe_getS_add_eq {s s' : State} {dst pa pb L : Nat} (hL : 0 < L)
    (hu : getU s' dst L = (getU s pa L + getU s pb L) % 2 ^ (64 * L))
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ getS s pa L + getS s pb L)
    (hhi : getS s pa L + getS s pb L < (2 ^ (64 * L - 1) : Int)) :
    getS s' dst L = getS s pa L + getS s pb L := by
  have hmod : (getS s' dst L - (getS s pa L + getS s pb L)) % (2 ^ (64 * L) : Int) = 0 := by
    have h1 := pe_getS_eq_getU_mod s' dst L
    have h2 := pe_getS_eq_getU_mod s pa L
    have h3 := pe_getS_eq_getU_mod s pb L
    have h4 : (getU s' dst L : Int) % (2 ^ (64 * L) : Int) =
        ((getU s pa L : Int) + (getU s pb L : Int)) % (2 ^ (64 * L) : Int) := by
      rw [hu]; push_cast; simp
    rw [Int.sub_emod, h1, h4, Int.add_emod (getS s pa L), h2, h3, ← Int.add_emod, sub_self, Int.zero_emod]
  have hr := pe_getS_range s' dst L hL
  have hp : (2 ^ (64 * L) : Int) = 2 * (2 ^ (64 * L - 1) : Int) := by
    have h1 : 64 * L = (64 * L - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ, mul_comm]
  rw [hp] at hmod
  exact pe_int_eq_of_emod_zero (by positivity) hmod hr.1 hr.2 hlo hhi

/-- Exact signed `L`-limb subtraction when the difference fits in `[-2^(64L-1), 2^(64L-1)-1]`. -/
theorem pe_getS_sub_eq {s s' : State} {dst pa pb L : Nat} (hL : 0 < L)
    (hu : ((getU s' dst L : Int) - ((getU s pa L : Int) - (getU s pb L : Int))) % (2 ^ (64 * L) : Int) = 0)
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ getS s pa L - getS s pb L)
    (hhi : getS s pa L - getS s pb L < (2 ^ (64 * L - 1) : Int)) :
    getS s' dst L = getS s pa L - getS s pb L := by
  have hmod : (getS s' dst L - (getS s pa L - getS s pb L)) % (2 ^ (64 * L) : Int) = 0 := by
    have h1 := pe_getS_eq_getU_mod s' dst L
    have h2 := pe_getS_eq_getU_mod s pa L
    have h3 := pe_getS_eq_getU_mod s pb L
    rw [Int.sub_emod, h1, Int.sub_emod (getS s pa L), h2, h3, ← Int.sub_emod (getU s pa L : Int), ← Int.sub_emod]
    exact hu
  have hr := pe_getS_range s' dst L hL
  have hp : (2 ^ (64 * L) : Int) = 2 * (2 ^ (64 * L - 1) : Int) := by
    have h1 : 64 * L = (64 * L - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ, mul_comm]
  rw [hp] at hmod
  exact pe_int_eq_of_emod_zero (by positivity) hmod hr.1 hr.2 hlo hhi

/-- Exact signed truncation from `2*L` limbs to `L` limbs when value fits in `L` limbs. -/
theorem pe_getS_trunc_eq {s : State} {ptr L : Nat} (hL : 0 < L)
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ getS s ptr (2 * L))
    (hhi : getS s ptr (2 * L) < (2 ^ (64 * L - 1) : Int)) :
    getS s ptr L = getS s ptr (2 * L) := by
  have hu : getU s ptr (2 * L) % 2 ^ (64 * L) = getU s ptr L := by
    have hsplit : getU s ptr (2 * L) = getU s ptr L + 2 ^ (64 * L) * getU s (ptr + 8 * L) L := by
      have := pe_getU_split s ptr L L
      simpa [two_mul] using this
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (getU_lt s ptr L)]
  have hpow : (2 ^ (64 * L) : Int) ∣ (2 ^ (64 * (2 * L)) : Int) := by
    refine ⟨2 ^ (64 * L), ?_⟩
    rw [← pow_add]; congr 1; omega
  have hmod : (getS s ptr L - getS s ptr (2 * L)) % (2 ^ (64 * L) : Int) = 0 := by
    have h1 := pe_getS_eq_getU_mod s ptr L
    have h2 : getS s ptr (2 * L) % (2 ^ (64 * L) : Int) = (getU s ptr (2 * L) : Int) % (2 ^ (64 * L) : Int) := by
      have h2' := pe_getS_eq_getU_mod s ptr (2 * L)
      have := congrArg (· % (2 ^ (64 * L) : Int)) h2'
      simpa only [Int.emod_emod_of_dvd _ hpow] using this
    have h3 : (getU s ptr (2 * L) : Int) % (2 ^ (64 * L) : Int) = (getU s ptr L : Int) % (2 ^ (64 * L) : Int) := by
      have huI : (getU s ptr (2 * L) : Int) % (2 ^ (64 * L) : Int) = (getU s ptr L : Int) := by exact_mod_cast hu
      rw [huI, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast getU_lt s ptr L)]
    rw [Int.sub_emod, h1, h2, h3, sub_self, Int.zero_emod]
  have hr := pe_getS_range s ptr L hL
  have hp : (2 ^ (64 * L) : Int) = 2 * (2 ^ (64 * L - 1) : Int) := by
    have h1 : 64 * L = (64 * L - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ, mul_comm]
  rw [hp] at hmod
  exact pe_int_eq_of_emod_zero (by positivity) hmod hr.1 hr.2 hlo hhi

/-- Exact `bv64` computation for `m * (m + 1) / 2` via `(m * (m + 1)) >>> 1`. -/
theorem pe_bv64_tri_idx {m : Nat} (hm : m < 40) :
    ((BitVec.ofNat 64 m * (BitVec.ofNat 64 m + 1#64)).ushiftRight 1) =
      BitVec.ofNat 64 (m * (m + 1) / 2) := by
  have h1 : BitVec.ofNat 64 m + 1#64 = BitVec.ofNat 64 (m + 1) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add]
  rw [h1, ← BitVec.ofNat_mul]
  apply BitVec.eq_of_toNat_eq
  have hlt : m * (m + 1) < 2 ^ 64 := by nlinarith
  change (BitVec.ofNat 64 (m * (m + 1)) >>> 1).toNat = (BitVec.ofNat 64 (m * (m + 1) / 2)).toNat
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.pow_one]
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]

/-- Exact `bv64` address for `triAddr mBase L m j`. -/
theorem pe_bv64_tri_addr {mBase L m j : Nat} (h : mBase + (m * (m + 1) / 2 + j) * (8 * L) < 2 ^ 64) :
    BitVec.ofNat 64 mBase + (BitVec.ofNat 64 (m * (m + 1) / 2) + BitVec.ofNat 64 j) * BitVec.ofNat 64 (8 * L) =
      BitVec.ofNat 64 (triAddr mBase L m j) := by
  rw [bv64_add, ← BitVec.ofNat_mul, bv64_add]; rfl

/-- Exact `bi_mul_s` footprint is contained in `PrimalEnumLoopMod`. -/
theorem pe_muls_tmpMod {L sb tb dst a : Nat}
    (htb_hdr : tb + 47 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    (hdst : (tb ≤ dst ∧ dst + 16 * L ≤ tb + 16 * (8 * L)) ∨
      (tb + 17 * (8 * L) ≤ dst ∧ dst + 16 * L ≤ tb + 28 * (8 * L)) ∨
      (tb + 33 * (8 * L) ≤ dst ∧ dst + 16 * L ≤ tb + 36 * (8 * L)))
    (ha : InRange a dst (dst + 16 * L) ∨ MulsHdr sb a ∨
      InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L))) :
    PrimalEnumTmpMod L sb tb a := by
  refine ⟨?_, ?_, ?_⟩
  · rcases ha with h | h | h
    · rcases hdst with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
      · exact Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩)
      · exact Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩))
    · exact Or.inr (pe_mulsHdr_enumHdr h)
    · exact Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩)
  · rcases ha with h | h | h
    · rcases hdst with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ <;> (simp only [InRange] at h; rcases htb_hdr with h1 | h1 <;> omega)
    · have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega
    · simp only [InRange] at h; rcases htb_hdr with h1 | h1 <;> omega
  · rcases ha with h | h | h
    · rcases hdst with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ <;> (simp only [InRange] at h ⊢; omega)
    · have ⟨_, _⟩ := pe_mulsHdr_bounds h; rcases htb_hdr with h1 | h1 <;> (simp only [InRange]; omega)
    · simp only [InRange] at h ⊢; omega

theorem pe_muls_mod {eBase k L sb tb dst a : Nat}
    (htb_hdr : tb + 47 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    (hdst : (tb ≤ dst ∧ dst + 16 * L ≤ tb + 28 * (8 * L)) ∨
      (tb + 33 * (8 * L) ≤ dst ∧ dst + 16 * L ≤ tb + 36 * (8 * L)))
    (ha : InRange a dst (dst + 16 * L) ∨ MulsHdr sb a ∨
      InRange a (tb + 9 * (8 * L)) (tb + 11 * (8 * L))) :
    PrimalEnumLoopMod eBase k L sb tb a := by
  refine ⟨?_, ?_⟩
  · rcases ha with h | h | h
    · rcases hdst with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
      · exact Or.inr (Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩))
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩)))
    · exact Or.inr (Or.inr (pe_mulsHdr_enumHdr h))
    · exact Or.inr (Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩))
  · rcases ha with h | h | h
    · rcases hdst with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ <;> (simp only [InRange] at h; rcases htb_hdr with h1 | h1 <;> omega)
    · have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega
    · simp only [InRange] at h; rcases htb_hdr with h1 | h1 <;> omega

/-- Helper: partial `sj` sum `∑_{m=m0}^{c-1} M[m][j] * x[m]`. -/
def peSjSum {k : Nat} (B : Fin k → Fin k → Int) (x : Nat → Int) (j m0 c : Nat) : Int :=
  ∑ m ∈ Finset.Ico m0 c, minorB (gramMat B) j m j * x m

/-- `pe_sj_loop_1` (`1349..1375 → 1376`): accumulate `tb[19] += ∑_{m=m0}^{c-1} M[m][j] * x[m]`. -/
theorem pe_sj_loop_1 {regions : MemoryRegions} {bBase mBase eBase k L sb tb a c j : Nat}
    {B : Fin k → Fin k → Int}
    (ctx : PrimalEnumCtx regions bBase mBase eBase k L sb tb a c B)
    (hj : j < c) :
    ∀ m0, j + 1 ≤ m0 → m0 ≤ c → ∀ (x : Nat → Int) (acc : Int),
      (∀ m, m0 ≤ m → m ≤ c → |acc + peSjSum B x j m0 m| < (2 ^ (64 * L - 1) : Int)) →
      ∀ (s : State),
        s.pc = BitVec.ofNat 64 (4096 + 4 * 1349) →
        PrimalEnumInv ctx s →
        rdW s (sb + 408) = BitVec.ofNat 64 j →
        rdW s (sb + 424) = BitVec.ofNat 64 m0 →
        getS s (tb + 19 * (8 * L)) L = acc →
        (∀ m, m0 ≤ m → m < c → peReadE s eBase k L 0 m = x m) →
        (∀ m, m0 ≤ m → m < c → |minorB (gramMat B) j m j * x m| < (2 ^ (64 * L - 1) : Int)) →
        ∃ sf : State,
          GuardedRunsLe regions s sf (3 + (c - m0) * cPeSjStep L) (3 + (c - m0) * cPeSjStep L) ∧
          sf.pc = BitVec.ofNat 64 (4096 + 4 * 1376) ∧
          (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
          MemExcept s sf (fun addr =>
            InRange addr tb (tb + 2 * (8 * L)) ∨
            InRange addr (tb + 9 * (8 * L)) (tb + 11 * (8 * L)) ∨
            InRange addr (tb + 19 * (8 * L)) (tb + 20 * (8 * L)) ∨
            MulsHdr sb addr ∨ addr = sb + 424) ∧
          getS sf (tb + 19 * (8 * L)) L = acc + peSjSum B x j m0 c := by
  intro m0 hm0_lo hm0_hi
  induction hd : c - m0 generalizing m0 with
  | zero =>
    have hm0_eq : m0 = c := by omega
    subst hm0_eq
    intro x acc _ s hpc hinv _ h424 hsj _ _
    have hL30 := ctx.hL30; have h21 := hinv.2.2.2.2.1; have h272 := hinv.2.2.2.2.2.2.2.2.2.1
    have h424r := ctx.hhdr.slot (off := 53) (by decide)
    have h272r := ctx.hhdr.slot (off := 34) (by decide)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1349) (addr := sb + 424) (by omega) hpc dec_1349 (by rw [h21, show (424 : BitVec 12) = BitVec.ofNat 12 424 from rfl, bv64_add_sext12_nat (off := 424) (by decide)]) h424r.1 h424r.2.1 h424r.2.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 1350) (addr := sb + 272) (by omega) hpc1 dec_1350 (by rw [(hr1 .x21 (by decide)).trans h21, show (272 : BitVec 12) = BitVec.ofNat 12 272 from rfl, bv64_add_sext12_nat (off := 272) (by decide)]) h272r.1 h272r.2.1 h272r.2.2.2 (by decide)
    have hge : ((s2.getReg .x5).slt (s2.getReg .x6)) = false := by
      rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h424), hx6_2.trans (by simpa [rdW, MachineState.getMem, hm1] using h272)]; exact enum_bv64_slt_false le_rfl (by have := ctx.hck; have := ctx.hk33; omega)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2) (idx := 1351) (target := 1376) (by omega) hpc2 dec_1351 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hge]; simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc2]
          rw [show (100 : BitVec 13) = BitVec.ofNat 13 100 from rfl]
          exact congrArg s2.setPC (pc_branch_fwd (idx := 1351) (target := 1376) (off := 100) (by decide) (by decide)))
    have hmem3 : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    refine ⟨s3, ?_, hpc3,
      fun r hr h1 => (hr3 r).trans ((hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))),
      fun addr _ _ => by simp [rdW, MachineState.getMem, hmem3],
      by rw [peSjSum, Finset.Ico_self, Finset.sum_empty, add_zero, show getS s3 (tb + 19 * (8 * L)) L = getS s (tb + 19 * (8 * L)) L from getS_congr (fun _ _ => by simp [rdW, MachineState.getMem, hmem3]), hsj]⟩
    exact (GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).mono (by omega) (by omega)
  | succ d ih =>
    intro x acc hsum_fit s hpc hinv h408 h424 hsj hx hterm
    have hm0_lt : m0 < c := by omega
    have hm0_k : m0 < k := lt_of_lt_of_le hm0_lt ctx.hck
    have hjk : j < k := lt_of_lt_of_le hj ctx.hck
    have hL30 := ctx.hL30; have hk33 := ctx.hk33
    have h21 := hinv.2.2.2.2.1; have h22 := hinv.2.2.2.2.2.1
    have h23 := hinv.2.2.2.2.2.2.1; have h24 := hinv.2.2.2.2.2.2.2.1
    have h9 := hinv.2.1; have h18 := hinv.2.2.1
    have h272 := hinv.2.2.2.2.2.2.2.2.2.1; have hM := hinv.2.2.2.2.2.2.2.2.2.2.2.2
    have h408r := ctx.hhdr.slot (off := 51) (by decide)
    have h424r := ctx.hhdr.slot (off := 53) (by decide)
    have h424w := ctx.hhdr.slot (off := 53) (by decide)
    have h272r := ctx.hhdr.slot (off := 34) (by decide)
    have hh_lt := ctx.hhdr.lt_pow64
    have htb_lt : tb + 47 * (8 * L) ≤ 2 ^ 64 := by have := ctx.htb.lt_pow64; nlinarith
    have hm_lt : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by have := ctx.hm.lt_pow64; nlinarith
    have he_lt : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by have := ctx.he.lt_pow64; nlinarith
    -- 1349..1351: m < c (not taken)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1349) (addr := sb + 424) (by omega) hpc dec_1349 (by rw [h21, show (424 : BitVec 12) = BitVec.ofNat 12 424 from rfl, bv64_add_sext12_nat (off := 424) (by decide)]) h424r.1 h424r.2.1 h424r.2.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 1350) (addr := sb + 272) (by omega) hpc1 dec_1350 (by rw [(hr1 .x21 (by decide)).trans h21, show (272 : BitVec 12) = BitVec.ofNat 12 272 from rfl, bv64_add_sext12_nat (off := 272) (by decide)]) h272r.1 h272r.2.1 h272r.2.2.2 (by decide)
    have hlt : ((s2.getReg .x5).slt (s2.getReg .x6)) = true := by
      rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h424), hx6_2.trans (by simpa [rdW, MachineState.getMem, hm1] using h272)]; exact enum_bv64_slt_true hm0_lt (by have := ctx.hck; have := ctx.hk33; omega)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2) (idx := 1351) (target := 1352) (by omega) hpc2 dec_1351 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hlt]; simp only [not_true_eq_false, ite_false, hpc2]; exact congrArg s2.setPC (pc_add4 1351))
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hcs3 : ∀ r, r ≠ .x5 → r ≠ .x6 → s3.getReg r = s.getReg r := fun r h5 h6 => (hr3 r).trans ((hr2 r h6).trans (hr1 r h5))
    -- 1352..1364: bi_mul_s(tb+0, triAddr m0 j, eAddr 0 m0, L)
    obtain ⟨m1, rm1, hpcm1, hmm1, hx6_m1, hrm1⟩ := step_ld_ex (regions := regions) (s := s3) (idx := 1352) (addr := sb + 408) (by omega) hpc3 dec_1352 (by rw [hcs3 .x21 (by decide) (by decide), h21, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
    have h5_m1 : m1.getReg .x5 = BitVec.ofNat 64 m0 := (hrm1 .x5 (by decide)).trans ((hr3 .x5).trans ((hr2 .x5 (by decide)).trans (hx5_1.trans h424)))
    obtain ⟨m2, rm2, hpcm2, hmm2, hx28_m2, hrm2⟩ := step_alu_ex (regions := regions) (s := m1) (idx := 1353) (rd := .x28) (val := BitVec.ofNat 64 m0 + 1#64) (by omega) hpcm1 dec_1353 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h5_m1]; rfl) (by decide)
    obtain ⟨m3, rm3, hpcm3, hmm3, hx28_m3, hrm3⟩ := step_alu_ex (regions := regions) (s := m2) (idx := 1354) (rd := .x28) (val := BitVec.ofNat 64 m0 * (BitVec.ofNat 64 m0 + 1#64)) (by omega) hpcm2 dec_1354 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm2 .x5 (by decide)).trans h5_m1, hx28_m2]) (by decide)
    obtain ⟨m4, rm4, hpcm4, hmm4, hx28_m4, hrm4⟩ := step_alu_ex (regions := regions) (s := m3) (idx := 1355) (rd := .x28) (val := BitVec.ofNat 64 (m0 * (m0 + 1) / 2)) (by omega) hpcm3 dec_1355 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m3]; rw [show BitVec.toNat (1 : BitVec 6) = 1 by decide]; congr 2; exact pe_bv64_tri_idx (m := m0) (by omega)) (by decide)
    obtain ⟨m5, rm5, hpcm5, hmm5, hx28_m5, hrm5⟩ := step_alu_ex (regions := regions) (s := m4) (idx := 1356) (rd := .x28) (val := BitVec.ofNat 64 (m0 * (m0 + 1) / 2) + BitVec.ofNat 64 j) (by omega) hpcm4 dec_1356 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m4, (hrm4 .x6 (by decide)).trans ((hrm3 .x6 (by decide)).trans ((hrm2 .x6 (by decide)).trans (hx6_m1.trans (by simpa [rdW, MachineState.getMem, hm3_s] using h408))))]) (by decide)
    obtain ⟨m6, rm6, hpcm6, hmm6, hx28_m6, hrm6⟩ := step_alu_ex (regions := regions) (s := m5) (idx := 1357) (rd := .x28) (val := (BitVec.ofNat 64 (m0 * (m0 + 1) / 2) + BitVec.ofNat 64 j) * BitVec.ofNat 64 (8 * L)) (by omega) hpcm5 dec_1357 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m5, (hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans ((hcs3 .x18 (by decide) (by decide)).trans h18)))))]) (by decide)
    have htri_le := triAddr_le_end (mBase := mBase) (L := L) hm0_k (by omega : j ≤ m0)
    have htri_ge := triAddr_ge mBase L m0 j
    obtain ⟨m7, rm7, hpcm7, hmm7, hx11_m7, hrm7⟩ := step_alu_ex (regions := regions) (s := m6) (idx := 1358) (rd := .x11) (val := BitVec.ofNat 64 (triAddr mBase L m0 j)) (by omega) hpcm6 dec_1358 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm6 .x24 (by decide)).trans ((hrm5 .x24 (by decide)).trans ((hrm4 .x24 (by decide)).trans ((hrm3 .x24 (by decide)).trans ((hrm2 .x24 (by decide)).trans ((hrm1 .x24 (by decide)).trans ((hcs3 .x24 (by decide) (by decide)).trans h24)))))), hx28_m6, pe_bv64_tri_addr (by unfold triAddr triIdx at htri_le; omega)]) (by decide)
    obtain ⟨m8, rm8, hpcm8, hmm8, hx5_m8, hrm8⟩ := step_ld_ex (regions := regions) (s := m7) (idx := 1359) (addr := sb + 424) (by omega) hpcm7 dec_1359 (by rw [(hrm7 .x21 (by decide)).trans ((hrm6 .x21 (by decide)).trans ((hrm5 .x21 (by decide)).trans ((hrm4 .x21 (by decide)).trans ((hrm3 .x21 (by decide)).trans ((hrm2 .x21 (by decide)).trans ((hrm1 .x21 (by decide)).trans ((hcs3 .x21 (by decide) (by decide)).trans h21))))))), show (424 : BitVec 12) = BitVec.ofNat 12 424 from rfl, bv64_add_sext12_nat (off := 424) (by decide)]) h424r.1 h424r.2.1 h424r.2.2.2 (by decide)
    have h424_m7 : m7.mem = s.mem := hmm7.trans (hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans (hmm1.trans hm3_s))))))
    obtain ⟨m9, rm9, hpcm9, hmm9, hx28_m9, hrm9⟩ := step_alu_ex (regions := regions) (s := m8) (idx := 1360) (rd := .x28) (val := BitVec.ofNat 64 m0 * BitVec.ofNat 64 (8 * L)) (by omega) hpcm8 dec_1360 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_m8, show rdW m7 (sb + 424) = rdW s (sb + 424) by simp [rdW, MachineState.getMem, h424_m7], h424, (hrm8 .x18 (by decide)).trans ((hrm7 .x18 (by decide)).trans ((hrm6 .x18 (by decide)).trans ((hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans ((hcs3 .x18 (by decide) (by decide)).trans h18))))))))]) (by decide)
    have hem_le := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, hm0_k⟩)
    have hem_ge := eAddr_ge eBase k L 0 m0
    obtain ⟨m10, rm10, hpcm10, hmm10, hx12_m10, hrm10⟩ := step_alu_ex (regions := regions) (s := m9) (idx := 1361) (rd := .x12) (val := BitVec.ofNat 64 (eAddr eBase k L 0 m0)) (by omega) hpcm9 dec_1361 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm9 .x23 (by decide)).trans ((hrm8 .x23 (by decide)).trans ((hrm7 .x23 (by decide)).trans ((hrm6 .x23 (by decide)).trans ((hrm5 .x23 (by decide)).trans ((hrm4 .x23 (by decide)).trans ((hrm3 .x23 (by decide)).trans ((hrm2 .x23 (by decide)).trans ((hrm1 .x23 (by decide)).trans ((hcs3 .x23 (by decide) (by decide)).trans h23))))))))), hx28_m9, pe_bv64_eAddr0_eq (by unfold eAddr at hem_le; simp only [zero_mul, zero_add] at hem_le; omega)]) (by decide)
    obtain ⟨m11, rm11, hpcm11, hmm11, hx10_m11, hrm11⟩ := step_alu_ex (regions := regions) (s := m10) (idx := 1362) (rd := .x10) (val := BitVec.ofNat 64 tb) (by omega) hpcm10 dec_1362 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm10 .x22 (by decide)).trans ((hrm9 .x22 (by decide)).trans ((hrm8 .x22 (by decide)).trans ((hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans ((hcs3 .x22 (by decide) (by decide)).trans h22)))))))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨m12, rm12, hpcm12, hmm12, hx13_m12, hrm12⟩ := step_alu_ex (regions := regions) (s := m11) (idx := 1363) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcm11 dec_1363 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm11 .x9 (by decide)).trans ((hrm10 .x9 (by decide)).trans ((hrm9 .x9 (by decide)).trans ((hrm8 .x9 (by decide)).trans ((hrm7 .x9 (by decide)).trans ((hrm6 .x9 (by decide)).trans ((hrm5 .x9 (by decide)).trans ((hrm4 .x9 (by decide)).trans ((hrm3 .x9 (by decide)).trans ((hrm2 .x9 (by decide)).trans ((hrm1 .x9 (by decide)).trans ((hcs3 .x9 (by decide) (by decide)).trans h9))))))))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨m13, rm13, hpcm13, hmm13, hx1_m13, hrm13⟩ := step_jal_ex (regions := regions) (s := m12) (idx := 1364) (target := lbl_bi_mul_s) (by omega) hpcm12 dec_1364 (pc_jal_bwd (off := 2092772) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
    have hmm13_s : m13.mem = s.mem := hmm13.trans (hmm12.trans (hmm11.trans (hmm10.trans (hmm9.trans (hmm8.trans h424_m7)))))
    have hcs_m13 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m13.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrm13 r h1).trans ((hrm12 r hn.2.2.2.2.2.1).trans ((hrm11 r hn.2.2.1).trans ((hrm10 r hn.2.2.2.2.1).trans ((hrm9 r hn.2.2.2.2.2.2).trans ((hrm8 r hn.1).trans ((hrm7 r hn.2.2.2.1).trans ((hrm6 r hn.2.2.2.2.2.2).trans ((hrm5 r hn.2.2.2.2.2.2).trans ((hrm4 r hn.2.2.2.2.2.2).trans ((hrm3 r hn.2.2.2.2.2.2).trans ((hrm2 r hn.2.2.2.2.2.2).trans ((hrm1 r hn.2.1).trans (hcs3 r hn.1 hn.2.1)))))))))))))
    obtain ⟨pm, rpm, hpcpm, hregpm, hmempm, hmulpm⟩ :=
      run_bi_mul_s (pe_slot0_buf2 ctx.htb)
        (triAddr_buf ctx.hm hm0_k (by omega)) (eAddr_buf ctx.he (bank := 0) (Or.inl ⟨by decide, hm0_k⟩)).toRead
        (pe_slot_buf1 ctx.htb (slot := 9) (by omega))
        (pe_slot_buf1 ctx.htb (slot := 10) (by omega))
        ctx.hhdr.toHdrOk (by omega) (by omega) (by omega)
        (Or.inl (by omega))
        (ctx.hm_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
        (ctx.he_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
        (ctx.he_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
        (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (ctx.hm_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (ctx.he_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        hpcm13 hx1_m13
        ((hrm13 .x10 (by decide)).trans ((hrm12 .x10 (by decide)).trans hx10_m11))
        ((hrm13 .x11 (by decide)).trans ((hrm12 .x11 (by decide)).trans ((hrm11 .x11 (by decide)).trans ((hrm10 .x11 (by decide)).trans ((hrm9 .x11 (by decide)).trans ((hrm8 .x11 (by decide)).trans hx11_m7))))))
        ((hrm13 .x12 (by decide)).trans ((hrm12 .x12 (by decide)).trans ((hrm11 .x12 (by decide)).trans hx12_m10)))
        ((hrm13 .x13 (by decide)).trans hx13_m12)
        ((hcs_m13 .x18 (by simp [IsCalleeSaved]) (by decide)).trans h18)
        ((hcs_m13 .x21 (by simp [IsCalleeSaved]) (by decide)).trans h21)
        ((hcs_m13 .x22 (by simp [IsCalleeSaved]) (by decide)).trans h22)
    have hcs_pm : ∀ r, IsCalleeSaved r → r ≠ .x1 → pm.getReg r = s.getReg r := fun r hr h1 => (hregpm r hr).trans (hcs_m13 r hr h1)
    have hprod_val : getS pm tb (2 * L) = minorB (gramMat B) j m0 j * x m0 := by
      rw [hmulpm, show getS m13 (triAddr mBase L m0 j) L = getS s (triAddr mBase L m0 j) L from getS_congr (fun _ _ => by simp [rdW, MachineState.getMem, hmm13_s]),
          show getS m13 (eAddr eBase k L 0 m0) L = peReadE s eBase k L 0 m0 from getS_congr (fun _ _ => by simp [rdW, MachineState.getMem, hmm13_s]),
          hM m0 j hm0_k (by omega), hx m0 le_rfl hm0_lt]
    have hprod_fit := hterm m0 le_rfl hm0_lt
    have hprod_trunc : getS pm tb L = minorB (gramMat B) j m0 j * x m0 :=
      (pe_getS_trunc_eq (by omega) (by rw [hprod_val]; have := abs_lt.mp hprod_fit; omega) (by rw [hprod_val]; have := abs_lt.mp hprod_fit; omega)).trans hprod_val
    -- 1365..1371: bi_add(tb+19, tb+19, tb+0, L)
    obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ := step_alu_ex (regions := regions) (s := pm) (idx := 1365) (rd := .x10) (val := BitVec.ofNat 64 19) (by omega) hpcpm dec_1365 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨a2, ra2, hpca2, hma2, hx10_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 1366) (rd := .x10) (val := BitVec.ofNat 64 19 * BitVec.ofNat 64 (8 * L)) (by omega) hpca1 dec_1366 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a1, (hra1 .x18 (by decide)).trans ((hcs_pm .x18 (by simp [IsCalleeSaved]) (by decide)).trans h18)]) (by decide)
    obtain ⟨a3, ra3, hpca3, hma3, hx10_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 1367) (rd := .x10) (val := BitVec.ofNat 64 (tb + 19 * (8 * L))) (by omega) hpca2 dec_1367 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans ((hcs_pm .x22 (by simp [IsCalleeSaved]) (by decide)).trans h22)), hx10_a2, ← BitVec.ofNat_mul, bv64_add]) (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx11_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 1368) (rd := .x11) (val := BitVec.ofNat 64 (tb + 19 * (8 * L))) (by omega) hpca3 dec_1368 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a3, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨a5, ra5, hpca5, hma5, hx12_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 1369) (rd := .x12) (val := BitVec.ofNat 64 tb) (by omega) hpca4 dec_1369 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra4 .x22 (by decide)).trans ((hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans ((hcs_pm .x22 (by simp [IsCalleeSaved]) (by decide)).trans h22)))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨a6, ra6, hpca6, hma6, hx13_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 1370) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpca5 dec_1370 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra5 .x9 (by decide)).trans ((hra4 .x9 (by decide)).trans ((hra3 .x9 (by decide)).trans ((hra2 .x9 (by decide)).trans ((hra1 .x9 (by decide)).trans ((hcs_pm .x9 (by simp [IsCalleeSaved]) (by decide)).trans h9))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨a7, ra7, hpca7, hma7, hx1_a7, hra7⟩ := step_jal_ex (regions := regions) (s := a6) (idx := 1371) (target := lbl_bi_add) (by omega) hpca6 dec_1371 (pc_jal_bwd (off := 2092200) (by decide) (by decide) (by omega) (by simp [lbl_bi_add])) (by decide)
    have hma7_pm : a7.mem = pm.mem := hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))
    obtain ⟨pa, rpa, hpcpa, hregpa, hmempa, hUpa⟩ :=
      run_bi_add (pe_slot_buf1 ctx.htb (slot := 19) (by omega))
        (pe_slot_buf1 ctx.htb (slot := 19) (by omega)).toRead
        (pe_slot0_buf1 ctx.htb).toRead
        (Or.inl rfl) (Or.inr (Or.inr (by omega))) (by omega) (by omega)
        hpca7 hx1_a7
        ((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans hx10_a3))))
        ((hra7 .x11 (by decide)).trans ((hra6 .x11 (by decide)).trans ((hra5 .x11 (by decide)).trans hx11_a4)))
        ((hra7 .x12 (by decide)).trans ((hra6 .x12 (by decide)).trans hx12_a5))
        ((hra7 .x13 (by decide)).trans hx13_a6)
    have hsj_pa : getS pa (tb + 19 * (8 * L)) L = acc + minorB (gramMat B) j m0 j * x m0 := by
      have hsj_prev : getS a7 (tb + 19 * (8 * L)) L = acc := by
        rw [show getS a7 _ L = getS pm _ L from getS_congr (fun _ _ => by simp [rdW, MachineState.getMem, hma7_pm]),
            show getS pm _ L = getS s _ L from getS_congr fun l hl => by
              rw [hmempm _ (by omega) (by rintro (h|h|h) <;> [exact (by simp only [InRange] at h; omega); exact ctx.htb_hdr.elim (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega) (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega); exact (by simp only [InRange] at h; omega)]),
                  pe_rdW_of_mem_eq (s1 := m13) (s2 := s) (by simp [hmm13_s])],
            hsj]
      have hprod_a7 : getS a7 tb L = minorB (gramMat B) j m0 j * x m0 := by
        rw [show getS a7 tb L = getS pm tb L from getS_congr (fun _ _ => by simp [rdW, MachineState.getMem, hma7_pm]), hprod_trunc]
      have hf := hsum_fit (m0 + 1) (by omega) (by omega)
      have hstep : peSjSum B x j m0 (m0 + 1) = minorB (gramMat B) j m0 j * x m0 := by
        simp [peSjSum, Finset.sum_Ico_succ_top]
      have hbound := abs_lt.mp (by rw [hstep] at hf; exact hf)
      exact pe_getS_add_eq (by omega) hUpa (by rw [hsj_prev, hprod_a7]; omega) (by rw [hsj_prev, hprod_a7]; omega) |>.trans (by rw [hsj_prev, hprod_a7])
    -- 1372..1375: m := m + 1; goto 1349
    have hcs_pa : ∀ r, IsCalleeSaved r → r ≠ .x1 → pa.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregpa r hn.1).trans ((hra7 r h1).trans ((hra6 r hn.2.2.2.2).trans ((hra5 r hn.2.2.2.1).trans ((hra4 r hn.2.2.1).trans ((hra3 r hn.2.1).trans ((hra2 r hn.2.1).trans ((hra1 r hn.2.1).trans (hcs_pm r hr h1))))))))
    have h424_pa : rdW pa (sb + 424) = BitVec.ofNat 64 m0 := by
      rw [hmempa.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
          pe_rdW_of_mem_eq (s1 := a7) (s2 := pm) (by simp [hma7_pm]),
          hmempm _ (by omega) (by rintro (h|h|h) <;> [exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); (have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega); exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)]),
          pe_rdW_of_mem_eq (s1 := m13) (s2 := s) (by simp [hmm13_s]), h424]
    obtain ⟨n1, rn1, hpcn1, hmn1, hx5_n1, hrn1⟩ := step_ld_ex (regions := regions) (s := pa) (idx := 1372) (addr := sb + 424) (by omega) hpcpa dec_1372 (by rw [hcs_pa .x21 (by simp [IsCalleeSaved]) (by decide), h21, show (424 : BitVec 12) = BitVec.ofNat 12 424 from rfl, bv64_add_sext12_nat (off := 424) (by decide)]) h424r.1 h424r.2.1 h424r.2.2.2 (by decide)
    obtain ⟨n2, rn2, hpcn2, hmn2, hx5_n2, hrn2⟩ := step_alu_ex (regions := regions) (s := n1) (idx := 1373) (rd := .x5) (val := BitVec.ofNat 64 (m0 + 1)) (by omega) hpcn1 dec_1373 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_n1, h424_pa, bv64_add_one (by omega)]) (by decide)
    obtain ⟨n3, rn3, hpcn3, hwrn3, hfrn3, hrn3⟩ := step_sd_ex (regions := regions) (s := n2) (idx := 1374) (addr := sb + 424) (by omega) hpcn2 dec_1374 (by rw [(hrn2 .x21 (by decide)).trans ((hrn1 .x21 (by decide)).trans ((hcs_pa .x21 (by simp [IsCalleeSaved]) (by decide)).trans h21)), show (424 : BitVec 12) = BitVec.ofNat 12 424 from rfl, bv64_add_sext12_nat (off := 424) (by decide)]) h424w.1 h424w.2.1 h424w.2.2.1
    obtain ⟨n4, rn4, hpcn4, hmn4, hrn4⟩ := step_j_ex (regions := regions) (s := n3) (idx := 1375) (target := 1349) (by omega) hpcn3 dec_1375 (pc_jal_bwd (off := 2097048) (by decide) (by decide) (by omega) (by omega))
    have hmem_n4_s : MemExcept s n4 (fun addr =>
        InRange addr tb (tb + 2 * (8 * L)) ∨
        InRange addr (tb + 9 * (8 * L)) (tb + 11 * (8 * L)) ∨
        InRange addr (tb + 19 * (8 * L)) (tb + 20 * (8 * L)) ∨
        MulsHdr sb addr ∨ addr = sb + 424) := fun addr ha hnot => by
      have hne424 : addr ≠ sb + 424 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr h))))
      have hne19 : ¬InRange addr (tb + 19 * (8 * L)) (tb + 20 * (8 * L)) := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
      rw [pe_rdW_of_mem_eq hmn4, hfrn3 addr ha hne424,
          pe_rdW_of_mem_eq (hmn2.trans hmn1),
          hmempa.rdW_eq ha (by simp only [InRange] at hne19; omega), pe_rdW_of_mem_eq hma7_pm,
          hmempm addr ha (by rintro (h|h|h) <;> [exact hnot (Or.inl ⟨h.1, by have := h.2; omega⟩); exact hnot (Or.inr (Or.inr (Or.inr (Or.inl h)))); exact hnot (Or.inr (Or.inl h))]),
          pe_rdW_of_mem_eq hmm13_s]
    have hloop_n4 : MemExcept s n4 (PrimalEnumLoopMod eBase k L sb tb) := fun addr ha hnot =>
      hmem_n4_s addr ha (fun h => hnot (by
        rcases h with h|h|h|h|h
        · exact ⟨Or.inr (Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩)), ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)⟩
        · exact ⟨Or.inr (Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩)), ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)⟩
        · exact ⟨Or.inr (Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩)), ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)⟩
        · exact ⟨Or.inr (Or.inr (by exact pe_mulsHdr_enumHdr h)), by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega⟩
        · exact ⟨Or.inr (Or.inr (by simp [EnumHdr, h])), by omega⟩))
    have hcs_n4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → n4.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrn4 r).trans ((hrn3 r).trans ((hrn2 r hn).trans ((hrn1 r hn).trans (hcs_pa r hr h1))))
    have hinv_n4 := peInv_preserve ctx hinv hcs_n4 hloop_n4
    have hsj_n4 : getS n4 (tb + 19 * (8 * L)) L = acc + minorB (gramMat B) j m0 j * x m0 := by
      rw [show getS n4 _ L = getS pa _ L from getS_congr fun l hl => by
        rw [pe_rdW_of_mem_eq hmn4, hfrn3 _ (by omega) (ctx.htb_hdr.elim (fun h => by omega) (fun h => by omega)), pe_rdW_of_mem_eq (hmn2.trans hmn1)], hsj_pa]
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hsjf⟩ :=
      ih (m0 + 1) (by omega) (by omega) (by omega) x (acc + minorB (gramMat B) j m0 j * x m0)
        (fun m hm1 hm2 => by
          have := hsum_fit m (by omega) hm2
          have hsp : peSjSum B x j m0 m = minorB (gramMat B) j m0 j * x m0 + peSjSum B x j (m0 + 1) m := by
            simp only [peSjSum]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_Ico.mpr ⟨le_refl _, by omega⟩)]
            congr 1; apply Finset.sum_congr _ (fun _ _ => rfl)
            ext u; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
          rw [hsp] at this; convert this using 2; ring)
        n4 hpcn4 hinv_n4
        ((hmem_n4_s (sb + 408) (by omega) (by rintro (h|h|h|h|h) <;> [exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); (have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega); omega])).trans h408)
        (by rw [pe_rdW_of_mem_eq (s1 := n4) (s2 := n3) (by simp [hmn4]), hwrn3, hx5_n2])
        hsj_n4
        (fun m hm1 hm2 => by
          have hge := eAddr_ge eBase k L 0 m; have hle := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, lt_of_lt_of_le hm2 ctx.hck⟩)
          rw [show peReadE n4 eBase k L 0 m = peReadE s eBase k L 0 m from getS_congr fun l hl =>
            hmem_n4_s _ (by omega) (by rintro (h|h|h|h|h) <;> [exact ctx.he_tb.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); exact ctx.he_tb.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); exact ctx.he_tb.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); exact ctx.he_hdr.elim (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega) (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega); exact ctx.he_hdr.elim (fun h1 => by omega) (fun h1 => by omega)])]
          exact hx m (by omega) hm2)
        (fun m hm1 hm2 => hterm m (by omega) hm2)
    have hsp : peSjSum B x j m0 c = minorB (gramMat B) j m0 j * x m0 + peSjSum B x j (m0 + 1) c := by
      simp only [peSjSum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_Ico.mpr ⟨le_refl _, by omega⟩)]
      congr 1; apply Finset.sum_congr _ (fun _ _ => rfl)
      ext u; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
    have r_pre := r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo rm1 |>.thenDo rm2 |>.thenDo rm3 |>.thenDo rm4 |>.thenDo rm5 |>.thenDo rm6 |>.thenDo rm7 |>.thenDo rm8 |>.thenDo rm9 |>.thenDo rm10 |>.thenDo rm11 |>.thenDo rm12 |>.thenDo rm13
    have r_mid := ra1 |>.thenDo ra2 |>.thenDo ra3 |>.thenDo ra4 |>.thenDo ra5 |>.thenDo ra6 |>.thenDo ra7
    have r_post := rn1 |>.thenDo rn2 |>.thenDo rn3 |>.thenDo rn4
    have r_all := ((((GuardedRunsLe.of_exact r_pre).thenDo rpm).thenDo (GuardedRunsLe.of_exact r_mid)).thenDo rpa).thenDo ((GuardedRunsLe.of_exact r_post).thenDo rf)
    exact ⟨sf, r_all.mono (by simp only [cPeSjStep, Nat.add_mul, one_mul]; omega) (by simp only [instructionCycles, cPeSjStep, Nat.add_mul, one_mul]; omega), hpcf,
      fun r hr h1 => (hregf r hr h1).trans (hcs_n4 r hr h1),
      fun addr ha hnot => (hmemf addr ha hnot).trans (hmem_n4_s addr ha hnot),
      by rw [hsjf, hsp]; ring⟩

/-- `pe_sj_loop_2` (`1576..1602 → 1603`): accumulate `tb[19] += ∑_{m=m0}^{c-1} M[m][j] * x[m]`. -/
theorem pe_sj_loop_2 {regions : MemoryRegions} {bBase mBase eBase k L sb tb a c j : Nat}
    {B : Fin k → Fin k → Int}
    (ctx : PrimalEnumCtx regions bBase mBase eBase k L sb tb a c B)
    (hj : j < c) :
    ∀ m0, j + 1 ≤ m0 → m0 ≤ c → ∀ (x : Nat → Int) (acc : Int),
      (∀ m, m0 ≤ m → m ≤ c → |acc + peSjSum B x j m0 m| < (2 ^ (64 * L - 1) : Int)) →
      ∀ (s : State),
        s.pc = BitVec.ofNat 64 (4096 + 4 * 1576) →
        PrimalEnumInv ctx s →
        rdW s (sb + 408) = BitVec.ofNat 64 j →
        rdW s (sb + 424) = BitVec.ofNat 64 m0 →
        getS s (tb + 19 * (8 * L)) L = acc →
        (∀ m, m0 ≤ m → m < c → peReadE s eBase k L 0 m = x m) →
        (∀ m, m0 ≤ m → m < c → |minorB (gramMat B) j m j * x m| < (2 ^ (64 * L - 1) : Int)) →
        ∃ sf : State,
          GuardedRunsLe regions s sf (3 + (c - m0) * cPeSjStep L) (3 + (c - m0) * cPeSjStep L) ∧
          sf.pc = BitVec.ofNat 64 (4096 + 4 * 1603) ∧
          (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
          MemExcept s sf (fun addr =>
            InRange addr tb (tb + 2 * (8 * L)) ∨
            InRange addr (tb + 9 * (8 * L)) (tb + 11 * (8 * L)) ∨
            InRange addr (tb + 19 * (8 * L)) (tb + 20 * (8 * L)) ∨
            MulsHdr sb addr ∨ addr = sb + 424) ∧
          getS sf (tb + 19 * (8 * L)) L = acc + peSjSum B x j m0 c := by
  intro m0 hm0_lo hm0_hi
  induction hd : c - m0 generalizing m0 with
  | zero =>
    have hm0_eq : m0 = c := by omega
    subst hm0_eq
    intro x acc _ s hpc hinv _ h424 hsj _ _
    have hL30 := ctx.hL30; have h21 := hinv.2.2.2.2.1; have h272 := hinv.2.2.2.2.2.2.2.2.2.1
    have h424r := ctx.hhdr.slot (off := 53) (by decide)
    have h272r := ctx.hhdr.slot (off := 34) (by decide)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1576) (addr := sb + 424) (by omega) hpc dec_1576 (by rw [h21, show (424 : BitVec 12) = BitVec.ofNat 12 424 from rfl, bv64_add_sext12_nat (off := 424) (by decide)]) h424r.1 h424r.2.1 h424r.2.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 1577) (addr := sb + 272) (by omega) hpc1 dec_1577 (by rw [(hr1 .x21 (by decide)).trans h21, show (272 : BitVec 12) = BitVec.ofNat 12 272 from rfl, bv64_add_sext12_nat (off := 272) (by decide)]) h272r.1 h272r.2.1 h272r.2.2.2 (by decide)
    have hge : ((s2.getReg .x5).slt (s2.getReg .x6)) = false := by
      rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h424), hx6_2.trans (by simpa [rdW, MachineState.getMem, hm1] using h272)]; exact enum_bv64_slt_false le_rfl (by have := ctx.hck; have := ctx.hk33; omega)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2) (idx := 1578) (target := 1603) (by omega) hpc2 dec_1578 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hge]; simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc2]
          rw [show (100 : BitVec 13) = BitVec.ofNat 13 100 from rfl]
          exact congrArg s2.setPC (pc_branch_fwd (idx := 1578) (target := 1603) (off := 100) (by decide) (by decide)))
    have hmem3 : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    refine ⟨s3, ?_, hpc3,
      fun r hr h1 => (hr3 r).trans ((hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))),
      fun addr _ _ => by simp [rdW, MachineState.getMem, hmem3],
      by rw [peSjSum, Finset.Ico_self, Finset.sum_empty, add_zero, show getS s3 (tb + 19 * (8 * L)) L = getS s (tb + 19 * (8 * L)) L from getS_congr (fun _ _ => by simp [rdW, MachineState.getMem, hmem3]), hsj]⟩
    exact (GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).mono (by omega) (by omega)
  | succ d ih =>
    intro x acc hsum_fit s hpc hinv h408 h424 hsj hx hterm
    have hm0_lt : m0 < c := by omega
    have hm0_k : m0 < k := lt_of_lt_of_le hm0_lt ctx.hck
    have hjk : j < k := lt_of_lt_of_le hj ctx.hck
    have hL30 := ctx.hL30; have hk33 := ctx.hk33
    have h21 := hinv.2.2.2.2.1; have h22 := hinv.2.2.2.2.2.1
    have h23 := hinv.2.2.2.2.2.2.1; have h24 := hinv.2.2.2.2.2.2.2.1
    have h9 := hinv.2.1; have h18 := hinv.2.2.1
    have h272 := hinv.2.2.2.2.2.2.2.2.2.1; have hM := hinv.2.2.2.2.2.2.2.2.2.2.2.2
    have h408r := ctx.hhdr.slot (off := 51) (by decide)
    have h424r := ctx.hhdr.slot (off := 53) (by decide)
    have h424w := ctx.hhdr.slot (off := 53) (by decide)
    have h272r := ctx.hhdr.slot (off := 34) (by decide)
    have hh_lt := ctx.hhdr.lt_pow64
    have htb_lt : tb + 47 * (8 * L) ≤ 2 ^ 64 := by have := ctx.htb.lt_pow64; nlinarith
    have hm_lt : mBase + k * (k + 1) / 2 * (8 * L) ≤ 2 ^ 64 := by have := ctx.hm.lt_pow64; nlinarith
    have he_lt : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by have := ctx.he.lt_pow64; nlinarith
    -- 1576..1578: m < c (not taken)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1576) (addr := sb + 424) (by omega) hpc dec_1576 (by rw [h21, show (424 : BitVec 12) = BitVec.ofNat 12 424 from rfl, bv64_add_sext12_nat (off := 424) (by decide)]) h424r.1 h424r.2.1 h424r.2.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 1577) (addr := sb + 272) (by omega) hpc1 dec_1577 (by rw [(hr1 .x21 (by decide)).trans h21, show (272 : BitVec 12) = BitVec.ofNat 12 272 from rfl, bv64_add_sext12_nat (off := 272) (by decide)]) h272r.1 h272r.2.1 h272r.2.2.2 (by decide)
    have hlt : ((s2.getReg .x5).slt (s2.getReg .x6)) = true := by
      rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h424), hx6_2.trans (by simpa [rdW, MachineState.getMem, hm1] using h272)]; exact enum_bv64_slt_true hm0_lt (by have := ctx.hck; have := ctx.hk33; omega)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2) (idx := 1578) (target := 1579) (by omega) hpc2 dec_1578 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hlt]; simp only [not_true_eq_false, ite_false, hpc2]; exact congrArg s2.setPC (pc_add4 1578))
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hcs3 : ∀ r, r ≠ .x5 → r ≠ .x6 → s3.getReg r = s.getReg r := fun r h5 h6 => (hr3 r).trans ((hr2 r h6).trans (hr1 r h5))
    -- 1579..1591: bi_mul_s(tb+0, triAddr m0 j, eAddr 0 m0, L)
    obtain ⟨m1, rm1, hpcm1, hmm1, hx6_m1, hrm1⟩ := step_ld_ex (regions := regions) (s := s3) (idx := 1579) (addr := sb + 408) (by omega) hpc3 dec_1579 (by rw [hcs3 .x21 (by decide) (by decide), h21, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
    have h5_m1 : m1.getReg .x5 = BitVec.ofNat 64 m0 := (hrm1 .x5 (by decide)).trans ((hr3 .x5).trans ((hr2 .x5 (by decide)).trans (hx5_1.trans h424)))
    obtain ⟨m2, rm2, hpcm2, hmm2, hx28_m2, hrm2⟩ := step_alu_ex (regions := regions) (s := m1) (idx := 1580) (rd := .x28) (val := BitVec.ofNat 64 m0 + 1#64) (by omega) hpcm1 dec_1580 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [h5_m1]; rfl) (by decide)
    obtain ⟨m3, rm3, hpcm3, hmm3, hx28_m3, hrm3⟩ := step_alu_ex (regions := regions) (s := m2) (idx := 1581) (rd := .x28) (val := BitVec.ofNat 64 m0 * (BitVec.ofNat 64 m0 + 1#64)) (by omega) hpcm2 dec_1581 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm2 .x5 (by decide)).trans h5_m1, hx28_m2]) (by decide)
    obtain ⟨m4, rm4, hpcm4, hmm4, hx28_m4, hrm4⟩ := step_alu_ex (regions := regions) (s := m3) (idx := 1582) (rd := .x28) (val := BitVec.ofNat 64 (m0 * (m0 + 1) / 2)) (by omega) hpcm3 dec_1582 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m3]; rw [show BitVec.toNat (1 : BitVec 6) = 1 by decide]; congr 2; exact pe_bv64_tri_idx (m := m0) (by omega)) (by decide)
    obtain ⟨m5, rm5, hpcm5, hmm5, hx28_m5, hrm5⟩ := step_alu_ex (regions := regions) (s := m4) (idx := 1583) (rd := .x28) (val := BitVec.ofNat 64 (m0 * (m0 + 1) / 2) + BitVec.ofNat 64 j) (by omega) hpcm4 dec_1583 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m4, (hrm4 .x6 (by decide)).trans ((hrm3 .x6 (by decide)).trans ((hrm2 .x6 (by decide)).trans (hx6_m1.trans (by simpa [rdW, MachineState.getMem, hm3_s] using h408))))]) (by decide)
    obtain ⟨m6, rm6, hpcm6, hmm6, hx28_m6, hrm6⟩ := step_alu_ex (regions := regions) (s := m5) (idx := 1584) (rd := .x28) (val := (BitVec.ofNat 64 (m0 * (m0 + 1) / 2) + BitVec.ofNat 64 j) * BitVec.ofNat 64 (8 * L)) (by omega) hpcm5 dec_1584 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx28_m5, (hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans ((hcs3 .x18 (by decide) (by decide)).trans h18)))))]) (by decide)
    have htri_le := triAddr_le_end (mBase := mBase) (L := L) hm0_k (by omega : j ≤ m0)
    have htri_ge := triAddr_ge mBase L m0 j
    obtain ⟨m7, rm7, hpcm7, hmm7, hx11_m7, hrm7⟩ := step_alu_ex (regions := regions) (s := m6) (idx := 1585) (rd := .x11) (val := BitVec.ofNat 64 (triAddr mBase L m0 j)) (by omega) hpcm6 dec_1585 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm6 .x24 (by decide)).trans ((hrm5 .x24 (by decide)).trans ((hrm4 .x24 (by decide)).trans ((hrm3 .x24 (by decide)).trans ((hrm2 .x24 (by decide)).trans ((hrm1 .x24 (by decide)).trans ((hcs3 .x24 (by decide) (by decide)).trans h24)))))), hx28_m6, pe_bv64_tri_addr (by unfold triAddr triIdx at htri_le; omega)]) (by decide)
    obtain ⟨m8, rm8, hpcm8, hmm8, hx5_m8, hrm8⟩ := step_ld_ex (regions := regions) (s := m7) (idx := 1586) (addr := sb + 424) (by omega) hpcm7 dec_1586 (by rw [(hrm7 .x21 (by decide)).trans ((hrm6 .x21 (by decide)).trans ((hrm5 .x21 (by decide)).trans ((hrm4 .x21 (by decide)).trans ((hrm3 .x21 (by decide)).trans ((hrm2 .x21 (by decide)).trans ((hrm1 .x21 (by decide)).trans ((hcs3 .x21 (by decide) (by decide)).trans h21))))))), show (424 : BitVec 12) = BitVec.ofNat 12 424 from rfl, bv64_add_sext12_nat (off := 424) (by decide)]) h424r.1 h424r.2.1 h424r.2.2.2 (by decide)
    have h424_m7 : m7.mem = s.mem := hmm7.trans (hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans (hmm1.trans hm3_s))))))
    obtain ⟨m9, rm9, hpcm9, hmm9, hx28_m9, hrm9⟩ := step_alu_ex (regions := regions) (s := m8) (idx := 1587) (rd := .x28) (val := BitVec.ofNat 64 m0 * BitVec.ofNat 64 (8 * L)) (by omega) hpcm8 dec_1587 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_m8, show rdW m7 (sb + 424) = rdW s (sb + 424) by simp [rdW, MachineState.getMem, h424_m7], h424, (hrm8 .x18 (by decide)).trans ((hrm7 .x18 (by decide)).trans ((hrm6 .x18 (by decide)).trans ((hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans ((hcs3 .x18 (by decide) (by decide)).trans h18))))))))]) (by decide)
    have hem_le := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, hm0_k⟩)
    have hem_ge := eAddr_ge eBase k L 0 m0
    obtain ⟨m10, rm10, hpcm10, hmm10, hx12_m10, hrm10⟩ := step_alu_ex (regions := regions) (s := m9) (idx := 1588) (rd := .x12) (val := BitVec.ofNat 64 (eAddr eBase k L 0 m0)) (by omega) hpcm9 dec_1588 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm9 .x23 (by decide)).trans ((hrm8 .x23 (by decide)).trans ((hrm7 .x23 (by decide)).trans ((hrm6 .x23 (by decide)).trans ((hrm5 .x23 (by decide)).trans ((hrm4 .x23 (by decide)).trans ((hrm3 .x23 (by decide)).trans ((hrm2 .x23 (by decide)).trans ((hrm1 .x23 (by decide)).trans ((hcs3 .x23 (by decide) (by decide)).trans h23))))))))), hx28_m9, pe_bv64_eAddr0_eq (by unfold eAddr at hem_le; simp only [zero_mul, zero_add] at hem_le; omega)]) (by decide)
    obtain ⟨m11, rm11, hpcm11, hmm11, hx10_m11, hrm11⟩ := step_alu_ex (regions := regions) (s := m10) (idx := 1589) (rd := .x10) (val := BitVec.ofNat 64 tb) (by omega) hpcm10 dec_1589 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm10 .x22 (by decide)).trans ((hrm9 .x22 (by decide)).trans ((hrm8 .x22 (by decide)).trans ((hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans ((hcs3 .x22 (by decide) (by decide)).trans h22)))))))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨m12, rm12, hpcm12, hmm12, hx13_m12, hrm12⟩ := step_alu_ex (regions := regions) (s := m11) (idx := 1590) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpcm11 dec_1590 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hrm11 .x9 (by decide)).trans ((hrm10 .x9 (by decide)).trans ((hrm9 .x9 (by decide)).trans ((hrm8 .x9 (by decide)).trans ((hrm7 .x9 (by decide)).trans ((hrm6 .x9 (by decide)).trans ((hrm5 .x9 (by decide)).trans ((hrm4 .x9 (by decide)).trans ((hrm3 .x9 (by decide)).trans ((hrm2 .x9 (by decide)).trans ((hrm1 .x9 (by decide)).trans ((hcs3 .x9 (by decide) (by decide)).trans h9))))))))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨m13, rm13, hpcm13, hmm13, hx1_m13, hrm13⟩ := step_jal_ex (regions := regions) (s := m12) (idx := 1591) (target := lbl_bi_mul_s) (by omega) hpcm12 dec_1591 (pc_jal_bwd (off := 2091864) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
    have hmm13_s : m13.mem = s.mem := hmm13.trans (hmm12.trans (hmm11.trans (hmm10.trans (hmm9.trans (hmm8.trans h424_m7)))))
    have hcs_m13 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m13.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrm13 r h1).trans ((hrm12 r hn.2.2.2.2.2.1).trans ((hrm11 r hn.2.2.1).trans ((hrm10 r hn.2.2.2.2.1).trans ((hrm9 r hn.2.2.2.2.2.2).trans ((hrm8 r hn.1).trans ((hrm7 r hn.2.2.2.1).trans ((hrm6 r hn.2.2.2.2.2.2).trans ((hrm5 r hn.2.2.2.2.2.2).trans ((hrm4 r hn.2.2.2.2.2.2).trans ((hrm3 r hn.2.2.2.2.2.2).trans ((hrm2 r hn.2.2.2.2.2.2).trans ((hrm1 r hn.2.1).trans (hcs3 r hn.1 hn.2.1)))))))))))))
    obtain ⟨pm, rpm, hpcpm, hregpm, hmempm, hmulpm⟩ :=
      run_bi_mul_s (pe_slot0_buf2 ctx.htb)
        (triAddr_buf ctx.hm hm0_k (by omega)) (eAddr_buf ctx.he (bank := 0) (Or.inl ⟨by decide, hm0_k⟩)).toRead
        (pe_slot_buf1 ctx.htb (slot := 9) (by omega))
        (pe_slot_buf1 ctx.htb (slot := 10) (by omega))
        ctx.hhdr.toHdrOk (by omega) (by omega) (by omega)
        (Or.inl (by omega))
        (ctx.hm_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
        (ctx.he_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
        (ctx.he_tb.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
        (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (ctx.hm_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (ctx.he_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        hpcm13 hx1_m13
        ((hrm13 .x10 (by decide)).trans ((hrm12 .x10 (by decide)).trans hx10_m11))
        ((hrm13 .x11 (by decide)).trans ((hrm12 .x11 (by decide)).trans ((hrm11 .x11 (by decide)).trans ((hrm10 .x11 (by decide)).trans ((hrm9 .x11 (by decide)).trans ((hrm8 .x11 (by decide)).trans hx11_m7))))))
        ((hrm13 .x12 (by decide)).trans ((hrm12 .x12 (by decide)).trans ((hrm11 .x12 (by decide)).trans hx12_m10)))
        ((hrm13 .x13 (by decide)).trans hx13_m12)
        ((hcs_m13 .x18 (by simp [IsCalleeSaved]) (by decide)).trans h18)
        ((hcs_m13 .x21 (by simp [IsCalleeSaved]) (by decide)).trans h21)
        ((hcs_m13 .x22 (by simp [IsCalleeSaved]) (by decide)).trans h22)
    have hcs_pm : ∀ r, IsCalleeSaved r → r ≠ .x1 → pm.getReg r = s.getReg r := fun r hr h1 => (hregpm r hr).trans (hcs_m13 r hr h1)
    have hprod_val : getS pm tb (2 * L) = minorB (gramMat B) j m0 j * x m0 := by
      rw [hmulpm, show getS m13 (triAddr mBase L m0 j) L = getS s (triAddr mBase L m0 j) L from getS_congr (fun _ _ => by simp [rdW, MachineState.getMem, hmm13_s]),
          show getS m13 (eAddr eBase k L 0 m0) L = peReadE s eBase k L 0 m0 from getS_congr (fun _ _ => by simp [rdW, MachineState.getMem, hmm13_s]),
          hM m0 j hm0_k (by omega), hx m0 le_rfl hm0_lt]
    have hprod_fit := hterm m0 le_rfl hm0_lt
    have hprod_trunc : getS pm tb L = minorB (gramMat B) j m0 j * x m0 :=
      (pe_getS_trunc_eq (by omega) (by rw [hprod_val]; have := abs_lt.mp hprod_fit; omega) (by rw [hprod_val]; have := abs_lt.mp hprod_fit; omega)).trans hprod_val
    -- 1592..1598: bi_add(tb+19, tb+19, tb+0, L)
    obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ := step_alu_ex (regions := regions) (s := pm) (idx := 1592) (rd := .x10) (val := BitVec.ofNat 64 19) (by omega) hpcpm dec_1592 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [getReg_x0]; congr 2) (by decide)
    obtain ⟨a2, ra2, hpca2, hma2, hx10_a2, hra2⟩ := step_alu_ex (regions := regions) (s := a1) (idx := 1593) (rd := .x10) (val := BitVec.ofNat 64 19 * BitVec.ofNat 64 (8 * L)) (by omega) hpca1 dec_1593 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a1, (hra1 .x18 (by decide)).trans ((hcs_pm .x18 (by simp [IsCalleeSaved]) (by decide)).trans h18)]) (by decide)
    obtain ⟨a3, ra3, hpca3, hma3, hx10_a3, hra3⟩ := step_alu_ex (regions := regions) (s := a2) (idx := 1594) (rd := .x10) (val := BitVec.ofNat 64 (tb + 19 * (8 * L))) (by omega) hpca2 dec_1594 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans ((hcs_pm .x22 (by simp [IsCalleeSaved]) (by decide)).trans h22)), hx10_a2, ← BitVec.ofNat_mul, bv64_add]) (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx11_a4, hra4⟩ := step_alu_ex (regions := regions) (s := a3) (idx := 1595) (rd := .x11) (val := BitVec.ofNat 64 (tb + 19 * (8 * L))) (by omega) hpca3 dec_1595 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx10_a3, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨a5, ra5, hpca5, hma5, hx12_a5, hra5⟩ := step_alu_ex (regions := regions) (s := a4) (idx := 1596) (rd := .x12) (val := BitVec.ofNat 64 tb) (by omega) hpca4 dec_1596 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra4 .x22 (by decide)).trans ((hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans ((hcs_pm .x22 (by simp [IsCalleeSaved]) (by decide)).trans h22)))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨a6, ra6, hpca6, hma6, hx13_a6, hra6⟩ := step_alu_ex (regions := regions) (s := a5) (idx := 1597) (rd := .x13) (val := BitVec.ofNat 64 L) (by omega) hpca5 dec_1597 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [(hra5 .x9 (by decide)).trans ((hra4 .x9 (by decide)).trans ((hra3 .x9 (by decide)).trans ((hra2 .x9 (by decide)).trans ((hra1 .x9 (by decide)).trans ((hcs_pm .x9 (by simp [IsCalleeSaved]) (by decide)).trans h9))))), sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨a7, ra7, hpca7, hma7, hx1_a7, hra7⟩ := step_jal_ex (regions := regions) (s := a6) (idx := 1598) (target := lbl_bi_add) (by omega) hpca6 dec_1598 (pc_jal_bwd (off := 2091292) (by decide) (by decide) (by omega) (by simp [lbl_bi_add])) (by decide)
    have hma7_pm : a7.mem = pm.mem := hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))
    obtain ⟨pa, rpa, hpcpa, hregpa, hmempa, hUpa⟩ :=
      run_bi_add (pe_slot_buf1 ctx.htb (slot := 19) (by omega))
        (pe_slot_buf1 ctx.htb (slot := 19) (by omega)).toRead
        (pe_slot0_buf1 ctx.htb).toRead
        (Or.inl rfl) (Or.inr (Or.inr (by omega))) (by omega) (by omega)
        hpca7 hx1_a7
        ((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans hx10_a3))))
        ((hra7 .x11 (by decide)).trans ((hra6 .x11 (by decide)).trans ((hra5 .x11 (by decide)).trans hx11_a4)))
        ((hra7 .x12 (by decide)).trans ((hra6 .x12 (by decide)).trans hx12_a5))
        ((hra7 .x13 (by decide)).trans hx13_a6)
    have hsj_pa : getS pa (tb + 19 * (8 * L)) L = acc + minorB (gramMat B) j m0 j * x m0 := by
      have hsj_prev : getS a7 (tb + 19 * (8 * L)) L = acc := by
        rw [show getS a7 _ L = getS pm _ L from getS_congr (fun _ _ => by simp [rdW, MachineState.getMem, hma7_pm]),
            show getS pm _ L = getS s _ L from getS_congr fun l hl => by
              rw [hmempm _ (by omega) (by rintro (h|h|h) <;> [exact (by simp only [InRange] at h; omega); exact ctx.htb_hdr.elim (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega) (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega); exact (by simp only [InRange] at h; omega)]),
                  pe_rdW_of_mem_eq (s1 := m13) (s2 := s) (by simp [hmm13_s])],
            hsj]
      have hprod_a7 : getS a7 tb L = minorB (gramMat B) j m0 j * x m0 := by
        rw [show getS a7 tb L = getS pm tb L from getS_congr (fun _ _ => by simp [rdW, MachineState.getMem, hma7_pm]), hprod_trunc]
      have hf := hsum_fit (m0 + 1) (by omega) (by omega)
      have hstep : peSjSum B x j m0 (m0 + 1) = minorB (gramMat B) j m0 j * x m0 := by
        simp [peSjSum, Finset.sum_Ico_succ_top]
      have hbound := abs_lt.mp (by rw [hstep] at hf; exact hf)
      exact pe_getS_add_eq (by omega) hUpa (by rw [hsj_prev, hprod_a7]; omega) (by rw [hsj_prev, hprod_a7]; omega) |>.trans (by rw [hsj_prev, hprod_a7])
    -- 1599..1602: m := m + 1; goto 1576
    have hcs_pa : ∀ r, IsCalleeSaved r → r ≠ .x1 → pa.getReg r = s.getReg r := fun r hr h1 => by
      have hn : IsNotLeafTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hregpa r hn.1).trans ((hra7 r h1).trans ((hra6 r hn.2.2.2.2).trans ((hra5 r hn.2.2.2.1).trans ((hra4 r hn.2.2.1).trans ((hra3 r hn.2.1).trans ((hra2 r hn.2.1).trans ((hra1 r hn.2.1).trans (hcs_pm r hr h1))))))))
    have h424_pa : rdW pa (sb + 424) = BitVec.ofNat 64 m0 := by
      rw [hmempa.rdW_eq (by omega) (ctx.htb_hdr.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
          pe_rdW_of_mem_eq (s1 := a7) (s2 := pm) (by simp [hma7_pm]),
          hmempm _ (by omega) (by rintro (h|h|h) <;> [exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); (have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega); exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)]),
          pe_rdW_of_mem_eq (s1 := m13) (s2 := s) (by simp [hmm13_s]), h424]
    obtain ⟨n1, rn1, hpcn1, hmn1, hx5_n1, hrn1⟩ := step_ld_ex (regions := regions) (s := pa) (idx := 1599) (addr := sb + 424) (by omega) hpcpa dec_1599 (by rw [hcs_pa .x21 (by simp [IsCalleeSaved]) (by decide), h21, show (424 : BitVec 12) = BitVec.ofNat 12 424 from rfl, bv64_add_sext12_nat (off := 424) (by decide)]) h424r.1 h424r.2.1 h424r.2.2.2 (by decide)
    obtain ⟨n2, rn2, hpcn2, hmn2, hx5_n2, hrn2⟩ := step_alu_ex (regions := regions) (s := n1) (idx := 1600) (rd := .x5) (val := BitVec.ofNat 64 (m0 + 1)) (by omega) hpcn1 dec_1600 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hx5_n1, h424_pa, bv64_add_one (by omega)]) (by decide)
    obtain ⟨n3, rn3, hpcn3, hwrn3, hfrn3, hrn3⟩ := step_sd_ex (regions := regions) (s := n2) (idx := 1601) (addr := sb + 424) (by omega) hpcn2 dec_1601 (by rw [(hrn2 .x21 (by decide)).trans ((hrn1 .x21 (by decide)).trans ((hcs_pa .x21 (by simp [IsCalleeSaved]) (by decide)).trans h21)), show (424 : BitVec 12) = BitVec.ofNat 12 424 from rfl, bv64_add_sext12_nat (off := 424) (by decide)]) h424w.1 h424w.2.1 h424w.2.2.1
    obtain ⟨n4, rn4, hpcn4, hmn4, hrn4⟩ := step_j_ex (regions := regions) (s := n3) (idx := 1602) (target := 1576) (by omega) hpcn3 dec_1602 (pc_jal_bwd (off := 2097048) (by decide) (by decide) (by omega) (by omega))
    have hmem_n4_s : MemExcept s n4 (fun addr =>
        InRange addr tb (tb + 2 * (8 * L)) ∨
        InRange addr (tb + 9 * (8 * L)) (tb + 11 * (8 * L)) ∨
        InRange addr (tb + 19 * (8 * L)) (tb + 20 * (8 * L)) ∨
        MulsHdr sb addr ∨ addr = sb + 424) := fun addr ha hnot => by
      have hne424 : addr ≠ sb + 424 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr h))))
      have hne19 : ¬InRange addr (tb + 19 * (8 * L)) (tb + 20 * (8 * L)) := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
      rw [pe_rdW_of_mem_eq hmn4, hfrn3 addr ha hne424,
          pe_rdW_of_mem_eq (hmn2.trans hmn1),
          hmempa.rdW_eq ha (by simp only [InRange] at hne19; omega), pe_rdW_of_mem_eq hma7_pm,
          hmempm addr ha (by rintro (h|h|h) <;> [exact hnot (Or.inl ⟨h.1, by have := h.2; omega⟩); exact hnot (Or.inr (Or.inr (Or.inr (Or.inl h)))); exact hnot (Or.inr (Or.inl h))]),
          pe_rdW_of_mem_eq hmm13_s]
    have hloop_n4 : MemExcept s n4 (PrimalEnumLoopMod eBase k L sb tb) := fun addr ha hnot =>
      hmem_n4_s addr ha (fun h => hnot (by
        rcases h with h|h|h|h|h
        · exact ⟨Or.inr (Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩)), ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)⟩
        · exact ⟨Or.inr (Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩)), ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)⟩
        · exact ⟨Or.inr (Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩)), ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega)⟩
        · exact ⟨Or.inr (Or.inr (by exact pe_mulsHdr_enumHdr h)), by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega⟩
        · exact ⟨Or.inr (Or.inr (by simp [EnumHdr, h])), by omega⟩))
    have hcs_n4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → n4.getReg r = s.getReg r := fun r hr h1 => by
      have hn : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
      exact (hrn4 r).trans ((hrn3 r).trans ((hrn2 r hn).trans ((hrn1 r hn).trans (hcs_pa r hr h1))))
    have hinv_n4 := peInv_preserve ctx hinv hcs_n4 hloop_n4
    have hsj_n4 : getS n4 (tb + 19 * (8 * L)) L = acc + minorB (gramMat B) j m0 j * x m0 := by
      rw [show getS n4 _ L = getS pa _ L from getS_congr fun l hl => by
        rw [pe_rdW_of_mem_eq hmn4, hfrn3 _ (by omega) (ctx.htb_hdr.elim (fun h => by omega) (fun h => by omega)), pe_rdW_of_mem_eq (hmn2.trans hmn1)], hsj_pa]
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hsjf⟩ :=
      ih (m0 + 1) (by omega) (by omega) (by omega) x (acc + minorB (gramMat B) j m0 j * x m0)
        (fun m hm1 hm2 => by
          have := hsum_fit m (by omega) hm2
          have hsp : peSjSum B x j m0 m = minorB (gramMat B) j m0 j * x m0 + peSjSum B x j (m0 + 1) m := by
            simp only [peSjSum]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_Ico.mpr ⟨le_refl _, by omega⟩)]
            congr 1; apply Finset.sum_congr _ (fun _ _ => rfl)
            ext u; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
          rw [hsp] at this; convert this using 2; ring)
        n4 hpcn4 hinv_n4
        ((hmem_n4_s (sb + 408) (by omega) (by rintro (h|h|h|h|h) <;> [exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); exact ctx.htb_hdr.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); (have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega); omega])).trans h408)
        (by rw [pe_rdW_of_mem_eq (s1 := n4) (s2 := n3) (by simp [hmn4]), hwrn3, hx5_n2])
        hsj_n4
        (fun m hm1 hm2 => by
          have hge := eAddr_ge eBase k L 0 m; have hle := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, lt_of_lt_of_le hm2 ctx.hck⟩)
          rw [show peReadE n4 eBase k L 0 m = peReadE s eBase k L 0 m from getS_congr fun l hl =>
            hmem_n4_s _ (by omega) (by rintro (h|h|h|h|h) <;> [exact ctx.he_tb.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); exact ctx.he_tb.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); exact ctx.he_tb.elim (fun h1 => by simp only [InRange] at h; omega) (fun h1 => by simp only [InRange] at h; omega); exact ctx.he_hdr.elim (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega) (fun h1 => by have ⟨_, _⟩ := pe_mulsHdr_bounds h; omega); exact ctx.he_hdr.elim (fun h1 => by omega) (fun h1 => by omega)])]
          exact hx m (by omega) hm2)
        (fun m hm1 hm2 => hterm m (by omega) hm2)
    have hsp : peSjSum B x j m0 c = minorB (gramMat B) j m0 j * x m0 + peSjSum B x j (m0 + 1) c := by
      simp only [peSjSum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_Ico.mpr ⟨le_refl _, by omega⟩)]
      congr 1; apply Finset.sum_congr _ (fun _ _ => rfl)
      ext u; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
    have r_pre := r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo rm1 |>.thenDo rm2 |>.thenDo rm3 |>.thenDo rm4 |>.thenDo rm5 |>.thenDo rm6 |>.thenDo rm7 |>.thenDo rm8 |>.thenDo rm9 |>.thenDo rm10 |>.thenDo rm11 |>.thenDo rm12 |>.thenDo rm13
    have r_mid := ra1 |>.thenDo ra2 |>.thenDo ra3 |>.thenDo ra4 |>.thenDo ra5 |>.thenDo ra6 |>.thenDo ra7
    have r_post := rn1 |>.thenDo rn2 |>.thenDo rn3 |>.thenDo rn4
    have r_all := ((((GuardedRunsLe.of_exact r_pre).thenDo rpm).thenDo (GuardedRunsLe.of_exact r_mid)).thenDo rpa).thenDo ((GuardedRunsLe.of_exact r_post).thenDo rf)
    exact ⟨sf, r_all.mono (by simp only [cPeSjStep, Nat.add_mul, one_mul]; omega) (by simp only [instructionCycles, cPeSjStep, Nat.add_mul, one_mul]; omega), hpcf,
      fun r hr h1 => (hregf r hr h1).trans (hcs_n4 r hr h1),
      fun addr ha hnot => (hmemf addr ha hnot).trans (hmem_n4_s addr ha hnot),
      by rw [hsjf, hsp]; ring⟩

/-! ## 5. Footprint Bridges and `pe_fresh` (`1286..1547`) -/

theorem pe_cdivMod_tmpMod {L sb tb a : Nat}
    (hL : 1 ≤ L) (htb_hdr : tb + 47 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    (ha : CdivMod (tb + 4 * (8 * L)) L sb tb a) : PrimalEnumTmpMod L sb tb a := by
  refine ⟨?_, ?_, by rcases ha with h|h|h|h|h|h <;> first | (simp only [InRange] at h ⊢; omega) | (have ⟨_, _⟩ := pe_sdivHdr_bounds h; rcases htb_hdr with h1|h1 <;> (simp only [InRange]; omega)) | (rcases htb_hdr with h1|h1 <;> (simp only [InRange]; omega))⟩
  · rcases ha with h|h|h|h|h|h
    · exact Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩)
    · exact Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩)
    · exact Or.inr (pe_sdivHdr_enumHdr h)
    · exact Or.inr (by simp [EnumHdr, h])
    · exact Or.inr (by simp [EnumHdr, h])
    · exact Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩)
  · rcases ha with h|h|h|h|h|h
    · simp only [InRange] at h; rcases htb_hdr with h1|h1 <;> omega
    · simp only [InRange] at h; rcases htb_hdr with h1|h1 <;> omega
    · have ⟨_, _⟩ := pe_sdivHdr_bounds h; omega
    · omega
    · omega
    · simp only [InRange] at h; rcases htb_hdr with h1|h1 <;> omega

theorem pe_sdivMod_tmpMod {L sb tb a : Nat}
    (hL : 1 ≤ L) (htb_hdr : tb + 47 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    (ha : SdivMod (tb + 4 * (8 * L)) (tb + 6 * (8 * L)) L sb tb a) : PrimalEnumTmpMod L sb tb a := by
  refine ⟨?_, ?_, by rcases ha with h|h|h|h <;> first | (simp only [InRange] at h ⊢; omega) | (have ⟨_, _⟩ := pe_sdivHdr_bounds h; rcases htb_hdr with h1|h1 <;> (simp only [InRange]; omega))⟩
  · rcases ha with h|h|h|h
    · exact Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩)
    · exact Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩)
    · exact Or.inr (pe_sdivHdr_enumHdr h)
    · exact Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩)
  · rcases ha with h|h|h|h
    · simp only [InRange] at h; rcases htb_hdr with h1|h1 <;> omega
    · simp only [InRange] at h; rcases htb_hdr with h1|h1 <;> omega
    · have ⟨_, _⟩ := pe_sdivHdr_bounds h; omega
    · simp only [InRange] at h; rcases htb_hdr with h1|h1 <;> omega

theorem pe_isqrtMod_tmpMod {L sb tb a : Nat}
    (hL : 1 ≤ L) (htb_hdr : tb + 47 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    (ha : IsqrtMod (tb + 18 * (8 * L)) L sb tb a) : PrimalEnumTmpMod L sb tb a := by
  refine ⟨?_, ?_, by rcases ha with h|h|h|h|h|h|h|h <;> first | (simp only [InRange] at h ⊢; omega) | (rcases htb_hdr with h1|h1 <;> (simp only [InRange] at h ⊢; omega)) | (rcases htb_hdr with h1|h1 <;> (simp only [InRange]; omega))⟩
  · rcases ha with h|h|h|h|h|h|h|h
    · exact Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩)
    · exact Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩)
    · exact Or.inr (by simp [EnumHdr, h])
    · exact Or.inr (by simp [EnumHdr, h])
    · exact Or.inr (by simp only [EnumHdr, InRange] at h ⊢; omega)
    · exact Or.inr (by simp only [EnumHdr, InRange]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
    · exact Or.inr (by simp only [EnumHdr, InRange]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
    · exact Or.inr (by simp only [EnumHdr, InRange]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
  · rcases ha with h|h|h|h|h|h|h|h
    · simp only [InRange] at h; rcases htb_hdr with h1|h1 <;> omega
    · simp only [InRange] at h; rcases htb_hdr with h1|h1 <;> omega
    · omega
    · omega
    · simp only [InRange] at h; omega
    · omega
    · omega
    · omega

theorem pe_cdivMod_loopMod {eBase k L sb tb a : Nat}
    (hL : 1 ≤ L) (htb_hdr : tb + 47 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    (ha : CdivMod (tb + 4 * (8 * L)) L sb tb a) : PrimalEnumLoopMod eBase k L sb tb a := by
  refine ⟨?_, ?_⟩
  · rcases ha with h|h|h|h|h|h
    · exact Or.inr (Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩))
    · exact Or.inr (Or.inr (pe_sdivHdr_enumHdr h))
    · exact Or.inr (Or.inr (by simp [EnumHdr, h]))
    · exact Or.inr (Or.inr (by simp [EnumHdr, h]))
    · exact Or.inr (Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩))
  · rcases ha with h|h|h|h|h|h
    · simp only [InRange] at h; rcases htb_hdr with h1|h1 <;> omega
    · simp only [InRange] at h; rcases htb_hdr with h1|h1 <;> omega
    · have ⟨_, _⟩ := pe_sdivHdr_bounds h; omega
    · omega
    · omega
    · simp only [InRange] at h; rcases htb_hdr with h1|h1 <;> omega

theorem pe_sdivMod_loopMod {eBase k L sb tb a : Nat}
    (hL : 1 ≤ L) (htb_hdr : tb + 47 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    (ha : SdivMod (tb + 4 * (8 * L)) (tb + 6 * (8 * L)) L sb tb a) : PrimalEnumLoopMod eBase k L sb tb a := by
  refine ⟨?_, ?_⟩
  · rcases ha with h|h|h|h
    · exact Or.inr (Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩))
    · exact Or.inr (Or.inr (pe_sdivHdr_enumHdr h))
    · exact Or.inr (Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩))
  · rcases ha with h|h|h|h
    · simp only [InRange] at h; rcases htb_hdr with h1|h1 <;> omega
    · simp only [InRange] at h; rcases htb_hdr with h1|h1 <;> omega
    · have ⟨_, _⟩ := pe_sdivHdr_bounds h; omega
    · simp only [InRange] at h; rcases htb_hdr with h1|h1 <;> omega

theorem pe_isqrtMod_loopMod {eBase k L sb tb a : Nat}
    (hL : 1 ≤ L) (htb_hdr : tb + 47 * (8 * L) ≤ sb ∨ sb + 512 ≤ tb)
    (ha : IsqrtMod (tb + 18 * (8 * L)) L sb tb a) : PrimalEnumLoopMod eBase k L sb tb a := by
  refine ⟨?_, ?_⟩
  · rcases ha with h|h|h|h|h|h|h|h
    · exact Or.inr (Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩))
    · exact Or.inr (Or.inr (by simp [EnumHdr, h]))
    · exact Or.inr (Or.inr (by simp [EnumHdr, h]))
    · exact Or.inr (Or.inr (by simp only [EnumHdr, InRange] at h ⊢; omega))
    · exact Or.inr (Or.inr (by simp only [EnumHdr, InRange]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))
    · exact Or.inr (Or.inr (by simp only [EnumHdr, InRange]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))
    · exact Or.inr (Or.inr (by simp only [EnumHdr, InRange]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))
  · rcases ha with h|h|h|h|h|h|h|h
    · simp only [InRange] at h; rcases htb_hdr with h1|h1 <;> omega
    · simp only [InRange] at h; rcases htb_hdr with h1|h1 <;> omega
    · omega
    · omega
    · simp only [InRange] at h; omega
    · omega
    · omega
    · omega

/-- Exact `bv64` computation for `j * (j + 1) / 2 + j`. -/
theorem pe_bv64_diag_idx {j : Nat} (hj : j < 40) :
    ((BitVec.ofNat 64 j * (BitVec.ofNat 64 j + 1#64)).ushiftRight 1) + BitVec.ofNat 64 j =
      BitVec.ofNat 64 (j * (j + 1) / 2 + j) := by
  rw [pe_bv64_tri_idx hj, bv64_add]


end HermiteSVP.Gen
