import Submission.Compressor.Common.MemLib

/-!
# Project 1: Primal Basis Compression — Parameterized Config & Memory Layout

Defines clean, 100% relocatable configuration and memory-layout structures for:
1. `CompRoundCfg` / `CompRoundMem`: the shared division-free High/Low-split
   `comp_round_tri` kernel (reused by Primal, Dual Mode A, and Dual Mode B).
2. `PrimalCompressCfg` / `PrimalMemLayout`: the full Primal Basis Compression
   pipeline (`prefix_select` → `isqrt` → `diag_floor` → `diag_scale` →
   `comp_round_tri` → `tri_backsub` / `primal_lift_vec`).

Zero hardcoded addresses, zero hardcoded PCs, zero global `image`.
-/

namespace Compressor.Primal

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common

-- =====================================================================
-- Section 0: Fast Relocatable PC & Shift Helpers (Shared Across Primal)
-- =====================================================================

theorem pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

theorem pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

theorem slli3_eq_mul8' {n : Nat} (hn : n < 2 ^ 61) :
    BitVec.ofNat 64 n <<< (3#6).toNat = BitVec.ofNat 64 (8 * n) :=
  slli3_eq_mul8 hn

theorem slli1_eq_mul2' {n : Nat} (hn : n < 2 ^ 63) :
    BitVec.ofNat 64 n <<< (1#6).toNat = BitVec.ofNat 64 (2 * n) :=
  slli1_eq_mul2 hn

theorem slli6_eq_mul64' {n : Nat} (hn : n < 2 ^ 58) :
    BitVec.ofNat 64 n <<< (6#6).toNat = BitVec.ofNat 64 (64 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
      show (6#6).toNat = 6 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  ring

theorem srli6_eq_div64' {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> (6#6).toNat = BitVec.ofNat 64 (n / 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv64_toNat_eq hn, bv64_toNat_eq (by omega),
      show (6#6).toNat = 6 from rfl, Nat.shiftRight_eq_div_pow]

theorem bv64_srli63_msb' (w : BitVec 64) :
    w >>> (63#6).toNat = (if w.toNat < 2 ^ 63 then 0#64 else 1#64) :=
  bv64_srli63_msb w

/-- `getU` agrees across different pointers if all `L` limbs match. -/
theorem getU_congr_ptr {s1 s2 : State} {p1 p2 L : Nat}
    (h : ∀ j, j < L → rdW s1 (p1 + 8 * j) = rdW s2 (p2 + 8 * j)) :
    getU s1 p1 L = getU s2 p2 L := by
  induction L with
  | zero => rw [getU_zero, getU_zero]
  | succ m ih =>
    rw [getU_succ, getU_succ, ih (fun j hj => h j (by omega)), h m (Nat.lt_succ_self m)]

/-- `getS` agrees across different pointers if all `L` limbs match. -/
theorem getS_congr_ptr {s1 s2 : State} {p1 p2 L : Nat}
    (h : ∀ j, j < L → rdW s1 (p1 + 8 * j) = rdW s2 (p2 + 8 * j)) :
    getS s1 p1 L = getS s2 p2 L := by
  cases L with
  | zero => unfold getS; rfl
  | succ m =>
    rw [getS_eq_getU_sub_sign s1 p1 (m + 1) (Nat.succ_pos m),
        getS_eq_getU_sub_sign s2 p2 (m + 1) (Nat.succ_pos m),
        getU_congr_ptr h, Nat.add_sub_cancel, h m (Nat.lt_succ_self m)]

-- =====================================================================
-- Section 1: Shared High/Low-Split `comp_round_tri` Config & Layout
-- =====================================================================

/-- Limb-width and precision parameters for the shared division-free High/Low-split
compensated triangular rounding kernel `comp_round_tri`.

Scale conventions (all fractional scales are exact multiples of 64 bits):
- `d_tilde[i]` (`L_u0 := L_Z + L_res` signed limbs): `s * r'_i * 2^(64 * L_res)`
- `U_hi[i, j]` (`L_mu_hi` signed limbs): `U_{ij} * 2^(64 * w_hi)` (for `i < j`)
- `U_lo[i, j]` (`L_mu_lo` signed limbs): `U_{ij} * 2^(64 * w_lo)` (for `i < j`)
- `Z[i, j]`    (`L_Z` signed limbs): compressed upper-triangular integer output
- `e_neg[l]`   (`L_res` limbs, sign-extended to `L_mul_lo` limbs): negated residual
  `u_{il} - Z_{il} * 2^(64 * L_res) ∈ [-2^(64*L_res - 1), 2^(64*L_res - 1) - 1]`. -/
structure CompRoundCfg where
  k       : Nat
  L_Z     : Nat
  L_res   : Nat
  L_mu_hi : Nat
  w_hi    : Nat
  L_mu_lo : Nat
  w_lo    : Nat
  L_acc   : Nat
  deriving DecidableEq, Repr

namespace CompRoundCfg

/-- Limbs of `d_tilde[i]`, `u0`, `corr`, and `u_cur` (`L_Z + L_res`). -/
abbrev L_u0 (c : CompRoundCfg) : Nat := c.L_Z + c.L_res

/-- Common signed multiply width for the `O(k^2/2)` high-precision initial term `u0`. -/
abbrev L_mul_hi (c : CompRoundCfg) : Nat := max c.L_u0 c.L_mu_hi

/-- Common signed multiply width for the `O(k^3/6)` low-precision inner MAC. -/
abbrev L_mul_lo (c : CompRoundCfg) : Nat := max c.L_res c.L_mu_lo

/-- Scratch buffer words required by `compRoundTriCode` (in 8-byte dwords):
- `[0 .. 12]`:  saved callee-saved registers (`ra, s0..s11`, 13 words)
- `[13 .. 20]`: cached scratch sub-buffer pointers (`tmpA..u_cur`, 8 words)
- `e_neg_buf`:  `k * L_mul_lo` words
- `tmpA`:       `L_mul_hi` words
- `tmpB`:       `max L_mul_hi L_mul_lo` words
- `prod_hi`:    `2 * L_mul_hi` words
- `u0`:         `L_u0` words
- `acc`:        `L_acc` words
- `prod_lo`:    `L_acc` words
- `corr`:       `L_u0` words
- `u_cur`:      `L_u0` words -/
def scratchWords (c : CompRoundCfg) : Nat :=
  21 + c.k * c.L_mul_lo + c.L_mul_hi + max c.L_mul_hi c.L_mul_lo +
  2 * c.L_mul_hi + 3 * c.L_u0 + 2 * c.L_acc

/-- Scratch byte offsets (in 8-byte dwords from `scratch_ptr`). -/
def offSave (_c : CompRoundCfg) : Nat := 0
def offPtrs (_c : CompRoundCfg) : Nat := 13
def offENeg (_c : CompRoundCfg) : Nat := 21
def offTmpA (c : CompRoundCfg) : Nat := 21 + c.k * c.L_mul_lo
def offTmpB (c : CompRoundCfg) : Nat := c.offTmpA + c.L_mul_hi
def offProdHi (c : CompRoundCfg) : Nat := c.offTmpB + max c.L_mul_hi c.L_mul_lo
def offU0 (c : CompRoundCfg) : Nat := c.offProdHi + 2 * c.L_mul_hi
def offAcc (c : CompRoundCfg) : Nat := c.offU0 + c.L_u0
def offProdLo (c : CompRoundCfg) : Nat := c.offAcc + c.L_acc
def offCorr (c : CompRoundCfg) : Nat := c.offProdLo + c.L_acc
def offUCur (c : CompRoundCfg) : Nat := c.offCorr + c.L_u0

theorem offUCur_add_eq (c : CompRoundCfg) :
    c.offUCur + c.L_u0 = c.scratchWords := by
  unfold offUCur offCorr offProdLo offAcc offU0 offProdHi offTmpB offTmpA scratchWords
  omega

/-- Validity bounds guaranteeing zero 64-bit address/index overflow and valid word shifts. -/
structure Valid (c : CompRoundCfg) : Prop where
  hk_pos      : 1 ≤ c.k
  hLZ_pos     : 1 ≤ c.L_Z
  hLres_pos   : 1 ≤ c.L_res
  hLhi_pos    : 1 ≤ c.L_mu_hi
  hLlo_pos    : 1 ≤ c.L_mu_lo
  hwhi_le     : c.w_hi ≤ c.L_mu_hi
  hwlo_le     : c.w_lo ≤ c.L_mu_lo
  hwhi_fit    : c.w_hi + c.L_u0 ≤ 2 * c.L_mul_hi
  hwlo_fit    : c.w_lo + c.L_u0 ≤ c.L_acc
  hLacc_ge    : 2 * c.L_mul_lo ≤ c.L_acc
  hk_bound    : c.k ≤ 2 ^ 16
  hL_bound    : c.L_Z + c.L_res + c.L_mu_hi + c.L_mu_lo + c.L_acc < 2 ^ 20

theorem Valid.L_u0_pos {c : CompRoundCfg} (h : c.Valid) : 0 < c.L_u0 := by
  have := h.hLZ_pos; unfold L_u0; omega

theorem Valid.L_mul_hi_pos {c : CompRoundCfg} (h : c.Valid) : 0 < c.L_mul_hi := by
  have := h.hLZ_pos; unfold L_mul_hi L_u0; omega

theorem Valid.L_mul_lo_pos {c : CompRoundCfg} (h : c.Valid) : 0 < c.L_mul_lo := by
  have := h.hLres_pos; unfold L_mul_lo; omega

theorem Valid.L_acc_pos {c : CompRoundCfg} (h : c.Valid) : 0 < c.L_acc := by
  have := h.L_mul_lo_pos; have := h.hLacc_ge; omega

theorem Valid.L_mul_hi_lt {c : CompRoundCfg} (h : c.Valid) : c.L_mul_hi < 2 ^ 20 := by
  have := h.hL_bound; unfold L_mul_hi L_u0; omega

theorem Valid.L_mul_lo_lt {c : CompRoundCfg} (h : c.Valid) : c.L_mul_lo < 2 ^ 20 := by
  have := h.hL_bound; unfold L_mul_lo; omega

theorem Valid.scratchWords_lt {c : CompRoundCfg} (h : c.Valid) :
    c.scratchWords < 2 ^ 40 := by
  unfold scratchWords L_mul_hi L_mul_lo L_u0
  have hk := h.hk_bound
  have hL := h.hL_bound
  have h1 : c.k * max c.L_res c.L_mu_lo ≤ 2 ^ 16 * 2 ^ 20 :=
    Nat.mul_le_mul hk (by omega)
  omega

end CompRoundCfg

/-- Memory pointers for calling `compRoundTriCode`.
`desc_ptr` holds the 13-dword descriptor table:
- `[0]  = k`
- `[1]  = L_Z`
- `[2]  = L_res`
- `[3]  = L_mu_hi`
- `[4]  = w_hi`
- `[5]  = L_mu_lo`
- `[6]  = w_lo`
- `[7]  = L_acc`
- `[8]  = d_ptr`
- `[9]  = u_hi_ptr`
- `[10] = u_lo_ptr`
- `[11] = z_ptr`
- `[12] = scratch_ptr` -/
structure CompRoundMem where
  desc_ptr    : Nat
  d_ptr       : Nat
  u_hi_ptr    : Nat
  u_lo_ptr    : Nat
  z_ptr       : Nat
  scratch_ptr : Nat
  deriving DecidableEq, Repr

namespace CompRoundMem

/-- Descriptor words match `cfg` and `mem` at `desc_ptr[0..12]`. -/
def DescMatches (c : CompRoundCfg) (m : CompRoundMem) (s : State) : Prop :=
  rdW s (m.desc_ptr + 0)  = BitVec.ofNat 64 c.k ∧
  rdW s (m.desc_ptr + 8)  = BitVec.ofNat 64 c.L_Z ∧
  rdW s (m.desc_ptr + 16) = BitVec.ofNat 64 c.L_res ∧
  rdW s (m.desc_ptr + 24) = BitVec.ofNat 64 c.L_mu_hi ∧
  rdW s (m.desc_ptr + 32) = BitVec.ofNat 64 c.w_hi ∧
  rdW s (m.desc_ptr + 40) = BitVec.ofNat 64 c.L_mu_lo ∧
  rdW s (m.desc_ptr + 48) = BitVec.ofNat 64 c.w_lo ∧
  rdW s (m.desc_ptr + 56) = BitVec.ofNat 64 c.L_acc ∧
  rdW s (m.desc_ptr + 64) = BitVec.ofNat 64 m.d_ptr ∧
  rdW s (m.desc_ptr + 72) = BitVec.ofNat 64 m.u_hi_ptr ∧
  rdW s (m.desc_ptr + 80) = BitVec.ofNat 64 m.u_lo_ptr ∧
  rdW s (m.desc_ptr + 88) = BitVec.ofNat 64 m.z_ptr ∧
  rdW s (m.desc_ptr + 96) = BitVec.ofNat 64 m.scratch_ptr

/-- Disjointness predicate for two half-open byte intervals `[a, a + lenA)` and `[b, b + lenB)`. -/
def Disj (a lenA b lenB : Nat) : Prop :=
  a + lenA ≤ b ∨ b + lenB ≤ a

theorem Disj.symm {a lenA b lenB : Nat} (h : Disj a lenA b lenB) : Disj b lenB a lenA := by
  rcases h with h1 | h2
  · exact Or.inr h1
  · exact Or.inl h2

/-- Buffer permissions and non-aliasing invariants for `compRoundTriCode`.
Note: `u_lo_ptr` is allowed to alias `u_hi_ptr` (both are read-only!). -/
structure Ok (regions : MemoryRegions) (image : Image) (c : CompRoundCfg) (m : CompRoundMem) : Prop where
  hdesc    : BufOk regions image m.desc_ptr 13 false
  hd       : BufOk regions image m.d_ptr (c.k * c.L_u0) false
  huhi     : BufOk regions image m.u_hi_ptr (c.k * c.k * c.L_mu_hi) false
  hulo     : BufOk regions image m.u_lo_ptr (c.k * c.k * c.L_mu_lo) false
  hz       : BufOk regions image m.z_ptr (c.k * c.k * c.L_Z) true
  hscr     : BufOk regions image m.scratch_ptr c.scratchWords true
  hdisj_zd : Disj m.z_ptr (8 * (c.k * c.k * c.L_Z)) m.d_ptr (8 * (c.k * c.L_u0))
  hdisj_zhi : Disj m.z_ptr (8 * (c.k * c.k * c.L_Z)) m.u_hi_ptr (8 * (c.k * c.k * c.L_mu_hi))
  hdisj_zlo : Disj m.z_ptr (8 * (c.k * c.k * c.L_Z)) m.u_lo_ptr (8 * (c.k * c.k * c.L_mu_lo))
  hdisj_zdesc : Disj m.z_ptr (8 * (c.k * c.k * c.L_Z)) m.desc_ptr (8 * 13)
  hdisj_zscr : Disj m.z_ptr (8 * (c.k * c.k * c.L_Z)) m.scratch_ptr (8 * c.scratchWords)
  hdisj_scrd : Disj m.scratch_ptr (8 * c.scratchWords) m.d_ptr (8 * (c.k * c.L_u0))
  hdisj_scrhi : Disj m.scratch_ptr (8 * c.scratchWords) m.u_hi_ptr (8 * (c.k * c.k * c.L_mu_hi))
  hdisj_scrlo : Disj m.scratch_ptr (8 * c.scratchWords) m.u_lo_ptr (8 * (c.k * c.k * c.L_mu_lo))
  hdisj_scrdesc : Disj m.scratch_ptr (8 * c.scratchWords) m.desc_ptr (8 * 13)

/-- Byte-address predicate of everything `compRoundTriCode` is allowed to modify:
only `z_ptr` and `scratch_ptr`. -/
def ModRange (c : CompRoundCfg) (m : CompRoundMem) (a : Nat) : Prop :=
  InRange a m.z_ptr (m.z_ptr + 8 * (c.k * c.k * c.L_Z)) ∨
  InRange a m.scratch_ptr (m.scratch_ptr + 8 * c.scratchWords)

/-- Entry pointer helpers for `d_tilde`, `U_hi`, `U_lo`, `Z`, and scratch sub-buffers. -/
abbrev dEntry (c : CompRoundCfg) (m : CompRoundMem) (i : Nat) : Nat :=
  m.d_ptr + 8 * (i * c.L_u0)

abbrev uHiEntry (c : CompRoundCfg) (m : CompRoundMem) (i j : Nat) : Nat :=
  m.u_hi_ptr + 8 * ((i * c.k + j) * c.L_mu_hi)

abbrev uLoEntry (c : CompRoundCfg) (m : CompRoundMem) (i j : Nat) : Nat :=
  m.u_lo_ptr + 8 * ((i * c.k + j) * c.L_mu_lo)

abbrev zEntry (c : CompRoundCfg) (m : CompRoundMem) (i j : Nat) : Nat :=
  m.z_ptr + 8 * ((i * c.k + j) * c.L_Z)

abbrev eNegEntry (c : CompRoundCfg) (m : CompRoundMem) (l : Nat) : Nat :=
  m.scratch_ptr + 8 * (c.offENeg + l * c.L_mul_lo)

abbrev tmpAPtr (c : CompRoundCfg) (m : CompRoundMem) : Nat :=
  m.scratch_ptr + 8 * c.offTmpA

abbrev tmpBPtr (c : CompRoundCfg) (m : CompRoundMem) : Nat :=
  m.scratch_ptr + 8 * c.offTmpB

abbrev prodHiPtr (c : CompRoundCfg) (m : CompRoundMem) : Nat :=
  m.scratch_ptr + 8 * c.offProdHi

abbrev u0Ptr (c : CompRoundCfg) (m : CompRoundMem) : Nat :=
  m.scratch_ptr + 8 * c.offU0

abbrev accPtr (c : CompRoundCfg) (m : CompRoundMem) : Nat :=
  m.scratch_ptr + 8 * c.offAcc

abbrev prodLoPtr (c : CompRoundCfg) (m : CompRoundMem) : Nat :=
  m.scratch_ptr + 8 * c.offProdLo

abbrev corrPtr (c : CompRoundCfg) (m : CompRoundMem) : Nat :=
  m.scratch_ptr + 8 * c.offCorr

abbrev uCurPtr (c : CompRoundCfg) (m : CompRoundMem) : Nat :=
  m.scratch_ptr + 8 * c.offUCur

theorem Ok.dEntry_buf {regions : MemoryRegions} {image : Image} {c : CompRoundCfg}
    {m : CompRoundMem} (hok : m.Ok regions image c) {i : Nat} (hi : i < c.k) :
    BufOk regions image (m.dEntry c i) c.L_u0 false := by
  have hle : i * c.L_u0 + c.L_u0 ≤ c.k * c.L_u0 := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right c.L_u0 hi
  exact hok.hd.sub hle

theorem Ok.uHiEntry_buf {regions : MemoryRegions} {image : Image} {c : CompRoundCfg}
    {m : CompRoundMem} (hok : m.Ok regions image c) {i j : Nat} (hi : i < c.k) (hj : j < c.k) :
    BufOk regions image (m.uHiEntry c i j) c.L_mu_hi false := by
  have hij : i * c.k + j + 1 ≤ c.k * c.k := by
    have h1 : (i + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hi
    rw [Nat.succ_mul] at h1
    omega
  have hle : (i * c.k + j) * c.L_mu_hi + c.L_mu_hi ≤ c.k * c.k * c.L_mu_hi := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right c.L_mu_hi hij
  exact hok.huhi.sub hle

theorem Ok.uLoEntry_buf {regions : MemoryRegions} {image : Image} {c : CompRoundCfg}
    {m : CompRoundMem} (hok : m.Ok regions image c) {i j : Nat} (hi : i < c.k) (hj : j < c.k) :
    BufOk regions image (m.uLoEntry c i j) c.L_mu_lo false := by
  have hij : i * c.k + j + 1 ≤ c.k * c.k := by
    have h1 : (i + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hi
    rw [Nat.succ_mul] at h1
    omega
  have hle : (i * c.k + j) * c.L_mu_lo + c.L_mu_lo ≤ c.k * c.k * c.L_mu_lo := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right c.L_mu_lo hij
  exact hok.hulo.sub hle

theorem Ok.zEntry_buf {regions : MemoryRegions} {image : Image} {c : CompRoundCfg}
    {m : CompRoundMem} (hok : m.Ok regions image c) {i j : Nat} (hi : i < c.k) (hj : j < c.k) :
    BufOk regions image (m.zEntry c i j) c.L_Z true := by
  have hij : i * c.k + j + 1 ≤ c.k * c.k := by
    have h1 : (i + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hi
    rw [Nat.succ_mul] at h1
    omega
  have hle : (i * c.k + j) * c.L_Z + c.L_Z ≤ c.k * c.k * c.L_Z := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right c.L_Z hij
  exact hok.hz.sub hle

theorem Ok.eNegEntry_buf {regions : MemoryRegions} {image : Image} {c : CompRoundCfg}
    {m : CompRoundMem} (hok : m.Ok regions image c) {l : Nat} (hl : l < c.k) :
    BufOk regions image (m.eNegEntry c l) c.L_mul_lo true := by
  have hmul : l * c.L_mul_lo + c.L_mul_lo ≤ c.k * c.L_mul_lo := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right c.L_mul_lo hl
  have hle : c.offENeg + l * c.L_mul_lo + c.L_mul_lo ≤ c.scratchWords := by
    unfold CompRoundCfg.offENeg CompRoundCfg.scratchWords
    omega
  exact hok.hscr.sub hle

theorem Ok.tmpA_buf {regions : MemoryRegions} {image : Image} {c : CompRoundCfg}
    {m : CompRoundMem} (hok : m.Ok regions image c) :
    BufOk regions image (m.tmpAPtr c) c.L_mul_hi true :=
  hok.hscr.sub (by unfold CompRoundCfg.offTmpA CompRoundCfg.scratchWords; omega)

theorem Ok.tmpB_buf {regions : MemoryRegions} {image : Image} {c : CompRoundCfg}
    {m : CompRoundMem} (hok : m.Ok regions image c) :
    BufOk regions image (m.tmpBPtr c) (max c.L_mul_hi c.L_mul_lo) true :=
  hok.hscr.sub (by unfold CompRoundCfg.offTmpB CompRoundCfg.offTmpA CompRoundCfg.scratchWords; omega)

theorem Ok.prodHi_buf {regions : MemoryRegions} {image : Image} {c : CompRoundCfg}
    {m : CompRoundMem} (hok : m.Ok regions image c) :
    BufOk regions image (m.prodHiPtr c) (2 * c.L_mul_hi) true :=
  hok.hscr.sub (by unfold CompRoundCfg.offProdHi CompRoundCfg.offTmpB CompRoundCfg.offTmpA CompRoundCfg.scratchWords; omega)

theorem Ok.u0_buf {regions : MemoryRegions} {image : Image} {c : CompRoundCfg}
    {m : CompRoundMem} (hok : m.Ok regions image c) :
    BufOk regions image (m.u0Ptr c) c.L_u0 true :=
  hok.hscr.sub (by unfold CompRoundCfg.offU0 CompRoundCfg.offProdHi CompRoundCfg.offTmpB CompRoundCfg.offTmpA CompRoundCfg.scratchWords; omega)

theorem Ok.acc_buf {regions : MemoryRegions} {image : Image} {c : CompRoundCfg}
    {m : CompRoundMem} (hok : m.Ok regions image c) :
    BufOk regions image (m.accPtr c) c.L_acc true :=
  hok.hscr.sub (by unfold CompRoundCfg.offAcc CompRoundCfg.offU0 CompRoundCfg.offProdHi CompRoundCfg.offTmpB CompRoundCfg.offTmpA CompRoundCfg.scratchWords; omega)

theorem Ok.prodLo_buf {regions : MemoryRegions} {image : Image} {c : CompRoundCfg}
    {m : CompRoundMem} (hok : m.Ok regions image c) :
    BufOk regions image (m.prodLoPtr c) c.L_acc true :=
  hok.hscr.sub (by unfold CompRoundCfg.offProdLo CompRoundCfg.offAcc CompRoundCfg.offU0 CompRoundCfg.offProdHi CompRoundCfg.offTmpB CompRoundCfg.offTmpA CompRoundCfg.scratchWords; omega)

theorem Ok.corr_buf {regions : MemoryRegions} {image : Image} {c : CompRoundCfg}
    {m : CompRoundMem} (hok : m.Ok regions image c) :
    BufOk regions image (m.corrPtr c) c.L_u0 true :=
  hok.hscr.sub (by unfold CompRoundCfg.offCorr CompRoundCfg.offProdLo CompRoundCfg.offAcc CompRoundCfg.offU0 CompRoundCfg.offProdHi CompRoundCfg.offTmpB CompRoundCfg.offTmpA CompRoundCfg.scratchWords; omega)

theorem Ok.uCur_buf {regions : MemoryRegions} {image : Image} {c : CompRoundCfg}
    {m : CompRoundMem} (hok : m.Ok regions image c) :
    BufOk regions image (m.uCurPtr c) c.L_u0 true :=
  hok.hscr.sub (by unfold CompRoundCfg.offUCur CompRoundCfg.offCorr CompRoundCfg.offProdLo CompRoundCfg.offAcc CompRoundCfg.offU0 CompRoundCfg.offProdHi CompRoundCfg.offTmpB CompRoundCfg.offTmpA CompRoundCfg.scratchWords; omega)

end CompRoundMem

-- =====================================================================
-- Section 2: Full Primal Basis Compression Config & Memory Layout
-- =====================================================================

/-- End-to-end parameterized configuration for Project 1: Primal Basis Compression
(matching `primal-design.md` §4.3). -/
structure PrimalCompressCfg where
  tMax      : Nat  -- ambient rank t (1 ≤ tMax ≤ 1024)
  P_words   : Nat  -- Cholesky fractional words (P = 64 * P_words)
  L_D       : Nat  -- unsigned limbs for Cholesky D[i]
  L_MU      : Nat  -- signed limbs for Cholesky MU[j, i]
  Q_words   : Nat  -- isqrt fractional words (2 * Q_words ≥ P_words)
  L_r       : Nat  -- unsigned limbs for R_int[i] = isqrt(D[i] * 2^(64*(2*Q_words - P_words)))
  L_Z       : Nat  -- signed limbs per compressed entry Z[i, j]
  L_res     : Nat  -- fractional 64-bit words for rounding residual
  L_mu_hi   : Nat  -- storage limbs per entry of U_hi[i, j]
  w_hi      : Nat  -- fractional 64-bit words of U_hi[i, j]
  L_mu_lo   : Nat  -- storage limbs per entry of U_lo[i, j]
  w_lo      : Nat  -- fractional 64-bit words of U_lo[i, j]
  L_acc     : Nat  -- accumulator limbs for comp_round_tri inner loop
  L_z_coeff : Nat  -- signed limbs for integer coords z[i]
  L_B       : Nat  -- signed limbs for original reduced basis entries B_red[row, col]
  L_v       : Nat  -- signed limbs for lifted ambient vector v = B_red[:, 0..k-1] * z
  b_out     : Nat  -- magnitude cap |Z[i, j]| < 2^b_out (H = 2^b_out - 1)
  floor_cap : Nat  -- spread cap exponent S_cap = 2^floor_cap (0 disables flooring)
  deriving DecidableEq, Repr

namespace PrimalCompressCfg

/-- Project `PrimalCompressCfg` onto the shared `CompRoundCfg` for selected prefix rank `k`. -/
def toCompRoundCfg (c : PrimalCompressCfg) (k : Nat) : CompRoundCfg :=
  { k       := k
  , L_Z     := c.L_Z
  , L_res   := c.L_res
  , L_mu_hi := c.L_mu_hi
  , w_hi    := c.w_hi
  , L_mu_lo := c.L_mu_lo
  , w_lo    := c.w_lo
  , L_acc   := c.L_acc }

/-- Maximum integer diagonal target `H = 2^b_out - 1`. -/
def H (c : PrimalCompressCfg) : Nat := 2 ^ c.b_out - 1

/-- Scale shift for `isqrt` radicand: `2 * Q_words - P_words` words. -/
def shiftQWords (c : PrimalCompressCfg) : Nat := 2 * c.Q_words - c.P_words

/-- Scale shift for `MU` truncation to `U_hi`: `P_words - w_hi` words. -/
def shiftMuHiWords (c : PrimalCompressCfg) : Nat := c.P_words - c.w_hi

/-- Scale shift for `U_hi` truncation to `U_lo`: `w_hi - w_lo` words. -/
def shiftMuLoWords (c : PrimalCompressCfg) : Nat := c.w_hi - c.w_lo

/-- Validity constraints for `PrimalCompressCfg`. -/
structure Valid (c : PrimalCompressCfg) : Prop where
  ht_pos       : 1 ≤ c.tMax
  ht_bound     : c.tMax ≤ 1024
  hLD_pos      : 1 ≤ c.L_D
  hLMU_pos     : 1 ≤ c.L_MU
  hLr_pos      : 1 ≤ c.L_r
  hLZ_pos      : 1 ≤ c.L_Z
  hLres_pos    : 1 ≤ c.L_res
  hLz_pos      : 1 ≤ c.L_z_coeff
  hLB_pos      : 1 ≤ c.L_B
  hLv_pos      : 1 ≤ c.L_v
  hQ_ge_P      : c.P_words ≤ 2 * c.Q_words
  hLD_rad      : c.L_D + c.shiftQWords ≤ 2 * c.L_r
  hwhi_le_P    : c.w_hi ≤ c.P_words
  hwlo_le_whi  : c.w_lo ≤ c.w_hi
  hb_out_pos   : 1 ≤ c.b_out
  hb_out_fit   : c.b_out < 64 * c.L_Z
  hcomp_valid  : ∀ k, 1 ≤ k → k ≤ c.tMax → (c.toCompRoundCfg k).Valid
  hLD_bound    : c.L_D < 2 ^ 12
  hLr_bound    : c.L_r < 2 ^ 12
  hL_all_bound : c.L_D + c.L_MU + c.L_r + c.L_Z + c.L_res + c.L_z_coeff + c.L_B + c.L_v < 2 ^ 16

end PrimalCompressCfg

/-- Memory layout for the full Primal Basis Compression pipeline.
All buffers are parameterized by base byte addresses (8-byte aligned) and validated via `BufOk`. -/
structure PrimalMemLayout where
  d_in_ptr    : Nat  -- Input Cholesky D[0..t-1] (`t * L_D` words, read-only)
  mu_in_ptr   : Nat  -- Input Cholesky MU[0..t-1, 0..t-1] (`t * t * L_MU` words, read-only)
  b_in_ptr    : Nat  -- Input reduced basis B_red[0..t-1, 0..t-1] (`t * t * L_B` words, read-only)
  tau_in_ptr  : Nat  -- Input floor threshold T_floor (`L_r` words, 0 disables flooring, read-only)
  h_in_ptr    : Nat  -- Input H = 2^b_out - 1 (`L_Z` words, read-only)
  z_out_ptr   : Nat  -- Output compressed upper-tri Z[0..k-1, 0..k-1] (`t * t * L_Z` words, writable)
  k_out_ptr   : Nat  -- Output selected prefix rank `k` (`1` word, writable)
  z_vec_ptr   : Nat  -- Input/Output short integer coeff vector `z[0..k-1]` (`t * L_z_coeff` words)
  v_vec_ptr   : Nat  -- Input/Output ambient vector `v[0..t-1]` (`t * L_v` words)
  r_buf_ptr   : Nat  -- Scratch R_int / R_fl[0..t-1] (`t * L_r` words)
  m_buf_ptr   : Nat  -- Scratch M_int (`L_r` words)
  d_tilde_ptr : Nat  -- Scratch scaled diagonal d_tilde[0..t-1] (`t * (L_Z + L_res)` words)
  u_hi_ptr    : Nat  -- Scratch U_hi[0..t-1, 0..t-1] (`t * t * L_mu_hi` words)
  u_lo_ptr    : Nat  -- Scratch U_lo[0..t-1, 0..t-1] (`t * t * L_mu_lo` words)
  desc_ptr    : Nat  -- Scratch 13-word descriptor for `compRoundTriCode`
  work_ptr    : Nat  -- Scratch working space for `isqrt`, `div`, `comp_round`, `lift`
  work_words  : Nat  -- Capacity of `work_ptr` in 8-byte words
  deriving DecidableEq, Repr

namespace PrimalMemLayout

/-- Extract the `CompRoundMem` view from `PrimalMemLayout`. -/
def toCompRoundMem (l : PrimalMemLayout) : CompRoundMem :=
  { desc_ptr    := l.desc_ptr
  , d_ptr       := l.d_tilde_ptr
  , u_hi_ptr    := l.u_hi_ptr
  , u_lo_ptr    := l.u_lo_ptr
  , z_ptr       := l.z_out_ptr
  , scratch_ptr := l.work_ptr }

/-- Total scratch words required by the entire Primal compression + lift pipeline
(given `work_words ≥ max (compRoundCfg.scratchWords) (4 * L_r + 2 * (L_Z + L_r + L_res) + 16)`). -/
def totalScratchWords (c : PrimalCompressCfg) (l : PrimalMemLayout) : Nat :=
  c.tMax * c.L_r + c.L_r + c.tMax * (c.L_Z + c.L_res) +
  c.tMax * c.tMax * c.L_mu_hi + c.tMax * c.tMax * c.L_mu_lo +
  13 + l.work_words

end PrimalMemLayout

end Compressor.Primal
