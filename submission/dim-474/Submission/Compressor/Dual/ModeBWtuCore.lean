import Submission.Compressor.Dual.Layout
import Submission.Compressor.Common.BigIntLeaf
import Submission.Compressor.Common.BigIntMul
import Submission.Compressor.Primal.CompRoundHelpers

/-!
# Mode B On-the-Fly Size-Reduced `W * T_hat = U` Core (`Compressor.Dual.ModeBWtuCore`)

Defines the relocatable 278-instruction RV64IM kernel `dualWtuSolveCode`, its configuration
`WtuCfg` / memory descriptor `WtuMem`, exact fixed-point reference recurrence `wtuPairRef`,
unconditional size-reduction / zero-blowup / backward-residual bounds connecting directly to
`Compressor.Dual.modeB_exact_backward_perturbation` and `modeB_single_exp_convolution_bound`,
plus prologue, epilogue, and inner dot-product step proofs.
-/

namespace Compressor.Dual

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal Matrix

-- =====================================================================
-- Section 1: Configuration, Memory Layout & Descriptor
-- =====================================================================

/-- Configuration for Mode B on-the-fly `W * T_hat = U` fixed-point solver (`P_inv = 64 * w_inv`). -/
structure WtuCfg where
  k     : Nat  -- suffix dimension (1 ≤ k ≤ 2^15)
  w_inv : Nat  -- fractional 64-bit words for fixed-point inversion (1 ≤ w_inv < 2^18)
  deriving DecidableEq, Repr

namespace WtuCfg

def L_inv (c : WtuCfg) : Nat := c.w_inv + 1
def L_acc (c : WtuCfg) : Nat := 2 * c.L_inv
def offU1 (_c : WtuCfg) : Nat := 13
def offAcc (_c : WtuCfg) : Nat := 14
def offProd (c : WtuCfg) : Nat := 14 + 2 * c.L_inv
def offSFp (c : WtuCfg) : Nat := 14 + 4 * c.L_inv
def offUShift (c : WtuCfg) : Nat := 14 + 5 * c.L_inv
def scratchWords (c : WtuCfg) : Nat := 14 + 6 * c.L_inv

structure Valid (c : WtuCfg) : Prop where
  hk_pos   : 1 ≤ c.k
  hk_bound : c.k ≤ 2 ^ 15
  hw_pos   : 1 ≤ c.w_inv
  hw_bound : c.w_inv < 2 ^ 18

theorem Valid.L_inv_pos {c : WtuCfg} (h : c.Valid) : 0 < c.L_inv := by
  have := h.hw_pos; unfold L_inv; omega

theorem Valid.kkL_lt {c : WtuCfg} (h : c.Valid) : c.k * c.k * c.L_inv < 2 ^ 50 := by
  have hk := h.hk_bound; have hw := h.hw_bound; unfold L_inv
  have h1 : c.k * c.k ≤ 2 ^ 15 * 2 ^ 15 := Nat.mul_le_mul hk hk
  have h2 : c.k * c.k * (c.w_inv + 1) ≤ (2 ^ 15 * 2 ^ 15) * 2 ^ 18 := Nat.mul_le_mul h1 (by omega)
  omega

end WtuCfg

/-- Memory pointers for `dualWtuSolveCode` (6-dword descriptor at `desc_ptr`:
`[k, w_inv, W_ptr, T_ptr, U_ptr, scratch_ptr]`). -/
structure WtuMem where
  desc_ptr    : Nat
  W_ptr       : Nat
  T_ptr       : Nat
  U_ptr       : Nat
  scratch_ptr : Nat
  deriving DecidableEq, Repr

namespace WtuMem

def wEntry (m : WtuMem) (c : WtuCfg) (i j : Nat) : Nat :=
  m.W_ptr + 8 * ((i * c.k + j) * c.L_inv)

def tEntry (m : WtuMem) (c : WtuCfg) (i j : Nat) : Nat :=
  m.T_ptr + 8 * ((i * c.k + j) * c.L_inv)

def uEntry (m : WtuMem) (i j : Nat) : Nat :=
  m.U_ptr + 2 * colUpperIdx i j

def u1Ptr (m : WtuMem) : Nat := m.scratch_ptr + 8 * 13
def accPtr (m : WtuMem) : Nat := m.scratch_ptr + 8 * 14
def prodPtr (m : WtuMem) (c : WtuCfg) : Nat := m.scratch_ptr + 8 * c.offProd
def sFpPtr (m : WtuMem) (c : WtuCfg) : Nat := m.scratch_ptr + 8 * c.offSFp
def uShiftPtr (m : WtuMem) (c : WtuCfg) : Nat := m.scratch_ptr + 8 * c.offUShift

def DescMatches (c : WtuCfg) (m : WtuMem) (s : State) : Prop :=
  rdW s (m.desc_ptr + 0)  = BitVec.ofNat 64 c.k ∧
  rdW s (m.desc_ptr + 8)  = BitVec.ofNat 64 c.w_inv ∧
  rdW s (m.desc_ptr + 16) = BitVec.ofNat 64 m.W_ptr ∧
  rdW s (m.desc_ptr + 24) = BitVec.ofNat 64 m.T_ptr ∧
  rdW s (m.desc_ptr + 32) = BitVec.ofNat 64 m.U_ptr ∧
  rdW s (m.desc_ptr + 40) = BitVec.ofNat 64 m.scratch_ptr

/-- Predicate characterizing every byte potentially modified by `dualWtuSolveCode`:
`T_ptr`, `U_ptr`, and `scratch_ptr`. -/
def ModRange (m : WtuMem) (c : WtuCfg) (a : Nat) : Prop :=
  InRange a m.T_ptr (m.T_ptr + 8 * (c.k * c.k * c.L_inv)) ∨
  InRange a m.U_ptr (m.U_ptr + 8 * halfWordsFor (colUpperCount c.k)) ∨
  InRange a m.scratch_ptr (m.scratch_ptr + 8 * c.scratchWords)

/-- Full buffer validity and pairwise disjointness for `dualWtuSolveCode`. -/
structure Ok (regions : MemoryRegions) (image : Image) (c : WtuCfg) (m : WtuMem) : Prop where
  hdesc : BufOk regions image m.desc_ptr 6 false
  hW    : BufOk regions image m.W_ptr (c.k * c.k * c.L_inv) false
  hT    : BufOk regions image m.T_ptr (c.k * c.k * c.L_inv) true
  hU    : HalfBufOk regions image m.U_ptr (colUpperCount c.k) true
  hscr  : BufOk regions image m.scratch_ptr c.scratchWords true
  hd_T  : DisjointBuf m.desc_ptr 48 m.T_ptr (8 * (c.k * c.k * c.L_inv))
  hd_U  : DisjointBuf m.desc_ptr 48 m.U_ptr (8 * halfWordsFor (colUpperCount c.k))
  hd_S  : DisjointBuf m.desc_ptr 48 m.scratch_ptr (8 * c.scratchWords)
  hW_T  : DisjointBuf m.W_ptr (8 * (c.k * c.k * c.L_inv)) m.T_ptr (8 * (c.k * c.k * c.L_inv))
  hW_U  : DisjointBuf m.W_ptr (8 * (c.k * c.k * c.L_inv)) m.U_ptr (8 * halfWordsFor (colUpperCount c.k))
  hW_S  : DisjointBuf m.W_ptr (8 * (c.k * c.k * c.L_inv)) m.scratch_ptr (8 * c.scratchWords)
  hT_U  : DisjointBuf m.T_ptr (8 * (c.k * c.k * c.L_inv)) m.U_ptr (8 * halfWordsFor (colUpperCount c.k))
  hT_S  : DisjointBuf m.T_ptr (8 * (c.k * c.k * c.L_inv)) m.scratch_ptr (8 * c.scratchWords)
  hU_S  : DisjointBuf m.U_ptr (8 * halfWordsFor (colUpperCount c.k)) m.scratch_ptr (8 * c.scratchWords)

theorem Ok.wEntry_buf {regions image c m} (h : Ok regions image c m) {i j : Nat}
    (hi : i < c.k) (hj : j < c.k) : BufOk regions image (m.wEntry c i j) c.L_inv false := by
  have h1 := Nat.mul_le_mul_right c.k (show i + 1 ≤ c.k by omega); rw [Nat.succ_mul] at h1
  have h2 := Nat.mul_le_mul_right c.L_inv (show i * c.k + j + 1 ≤ c.k * c.k by omega); rw [Nat.succ_mul] at h2
  exact h.hW.sub h2

theorem Ok.tEntry_buf {regions image c m} (h : Ok regions image c m) {i j : Nat}
    (hi : i < c.k) (hj : j < c.k) : BufOk regions image (m.tEntry c i j) c.L_inv true := by
  have h1 := Nat.mul_le_mul_right c.k (show i + 1 ≤ c.k by omega); rw [Nat.succ_mul] at h1
  have h2 := Nat.mul_le_mul_right c.L_inv (show i * c.k + j + 1 ≤ c.k * c.k by omega); rw [Nat.succ_mul] at h2
  exact h.hT.sub h2

theorem Ok.regSave_buf {regions image c m} (h : Ok regions image c m) :
    BufOk regions image m.scratch_ptr 13 true := by
  have h1 := h.hscr.sub (off := 0) (n := 13) (by unfold WtuCfg.scratchWords; omega)
  simpa only [Nat.mul_zero, Nat.add_zero] using h1

theorem Ok.u1_buf {regions image c m} (h : Ok regions image c m) :
    BufOk regions image m.u1Ptr 1 true :=
  h.hscr.sub (by unfold WtuCfg.scratchWords; omega)

theorem Ok.acc_buf {regions image c m} (h : Ok regions image c m) :
    BufOk regions image m.accPtr (2 * c.L_inv) true :=
  h.hscr.sub (by unfold WtuCfg.scratchWords; omega)

theorem Ok.prod_buf {regions image c m} (h : Ok regions image c m) :
    BufOk regions image (m.prodPtr c) (2 * c.L_inv) true :=
  h.hscr.sub (by unfold WtuCfg.offProd WtuCfg.scratchWords; omega)

theorem Ok.sFp_buf {regions image c m} (h : Ok regions image c m) :
    BufOk regions image (m.sFpPtr c) c.L_inv true :=
  h.hscr.sub (by unfold WtuCfg.offSFp WtuCfg.scratchWords; omega)

theorem Ok.uShift_buf {regions image c m} (h : Ok regions image c m) :
    BufOk regions image (m.uShiftPtr c) c.L_inv true :=
  h.hscr.sub (by unfold WtuCfg.offUShift WtuCfg.scratchWords; omega)

end WtuMem

-- =====================================================================
-- Section 2: Exact Fixed-Point Reference Recurrence & Analytic Bounds
-- =====================================================================

/-- Exact word-aligned fixed-point recurrence for Mode B on-the-fly `W * T_hat = U`:
returns `(T_fp[i, j], U[i, j])` at scale `2^(64 * w_inv)`. -/
def wtuPairRef (w_inv : Nat) (W_fp : Nat → Nat → Int) (i j : Nat) : Int × Int :=
  if i = j then
    ((2 ^ (64 * w_inv) : Nat), 1)
  else if i < j then
    let acc : Int := ∑ l ∈ (Finset.Icc (i + 1) j).attach,
      W_fp i l.1 * (wtuPairRef w_inv W_fp l.1 j).1
    let s_fp : Int := roundShiftWords acc w_inv
    let u_ij : Int := roundShiftWords s_fp w_inv
    (u_ij * (2 ^ (64 * w_inv) : Nat) - s_fp, u_ij)
  else
    (0, 0)
termination_by j - i
decreasing_by
  have hl := Finset.mem_Icc.mp l.2; omega

def wtuTRef (w_inv : Nat) (W_fp : Nat → Nat → Int) (i j : Nat) : Int :=
  (wtuPairRef w_inv W_fp i j).1

def wtuURef (w_inv : Nat) (W_fp : Nat → Nat → Int) (i j : Nat) : Int :=
  (wtuPairRef w_inv W_fp i j).2

theorem wtuPairRef_diag (w_inv : Nat) (W_fp : Nat → Nat → Int) (j : Nat) :
    wtuPairRef w_inv W_fp j j = (((2 ^ (64 * w_inv) : Nat) : Int), 1) := by
  rw [wtuPairRef]; simp only [↓reduceIte]

theorem wtuPairRef_of_gt (w_inv : Nat) (W_fp : Nat → Nat → Int) {i j : Nat} (h : j < i) :
    wtuPairRef w_inv W_fp i j = (0, 0) := by
  rw [wtuPairRef]
  simp only [show i ≠ j by omega, show ¬(i < j) by omega, ↓reduceIte]

theorem wtuPairRef_of_lt (w_inv : Nat) (W_fp : Nat → Nat → Int) {i j : Nat} (hij : i < j) :
    let acc : Int := ∑ l ∈ Finset.Icc (i + 1) j, W_fp i l * wtuTRef w_inv W_fp l j
    let s_fp : Int := roundShiftWords acc w_inv
    let u_ij : Int := roundShiftWords s_fp w_inv
    wtuPairRef w_inv W_fp i j = (u_ij * (2 ^ (64 * w_inv) : Nat) - s_fp, u_ij) := by
  dsimp only
  rw [wtuPairRef]
  simp only [show i ≠ j by omega, hij, ↓reduceIte]
  have hsum : (∑ l ∈ (Finset.Icc (i + 1) j).attach, W_fp i l.1 * (wtuPairRef w_inv W_fp l.1 j).1) =
      ∑ l ∈ Finset.Icc (i + 1) j, W_fp i l * wtuTRef w_inv W_fp l j :=
    Finset.sum_attach (Finset.Icc (i + 1) j) (fun l => W_fp i l * wtuTRef w_inv W_fp l j)
  rw [hsum]

/-- **Unconditional Size-Reduction Bound:** For `i < j` and `0 < w_inv`,
`|wtuTRef w_inv W_fp i j| ≤ 2^(64 * w_inv - 1)`, i.e. `|T_hat[i, j]| ≤ 1/2`! -/
theorem wtuTRef_size_reduced {w_inv : Nat} (hw : 0 < w_inv) (W_fp : Nat → Nat → Int)
    {i j : Nat} (hij : i < j) :
    -(2 ^ (64 * w_inv - 1) : Int) < wtuTRef w_inv W_fp i j ∧
    wtuTRef w_inv W_fp i j ≤ (2 ^ (64 * w_inv - 1) : Int) := by
  unfold wtuTRef
  rw [wtuPairRef_of_lt w_inv W_fp hij]
  dsimp only
  have ⟨hlo, hhi⟩ := roundShiftWords_err
    (roundShiftWords (∑ l ∈ Finset.Icc (i + 1) j, W_fp i l * wtuTRef w_inv W_fp l j) w_inv) w_inv hw
  omega

/-- **Zero-Blowup Accumulator, `s_fp`, and `int16_t` `U` Bounds:**
When `|W_fp i l| ≤ 2^(64 * w_inv - 1)` for `i < l ≤ j` and `j < k ≤ 2^15`:
- `|acc| ≤ ((j - i + 1) * 2^(128 * w_inv - 2))` (fits effortlessly in `2 * L_inv` signed limbs),
- `|s_fp| ≤ ((j - i + 1) * 2^(64 * w_inv - 2)) + 1` (fits effortlessly in `L_inv` signed limbs),
- `|u_ij| ≤ (k + 3) / 4 + 1 < 2^15` (fits LOSSLESSLY in signed `int16_t`!). -/
theorem wtuRef_bounds {w_inv k : Nat} (hw : 0 < w_inv) (hk : k ≤ 2 ^ 15)
    (W_fp : Nat → Nat → Int)
    (hW : ∀ r c, r < c → c < k → -(2 ^ (64 * w_inv - 1) : Int) ≤ W_fp r c ∧ W_fp r c ≤ (2 ^ (64 * w_inv - 1) : Int))
    {i j : Nat} (hij : i < j) (hj : j < k) :
    let acc : Int := ∑ l ∈ Finset.Icc (i + 1) j, W_fp i l * wtuTRef w_inv W_fp l j
    let s_fp : Int := roundShiftWords acc w_inv
    let u_ij : Int := roundShiftWords s_fp w_inv;
    -(2 ^ (64 * (2 * (w_inv + 1)) - 1) : Int) ≤ acc ∧ acc < (2 ^ (64 * (2 * (w_inv + 1)) - 1) : Int) ∧
    -(2 ^ (64 * (w_inv + 1) - 1) : Int) ≤ s_fp ∧ s_fp < (2 ^ (64 * (w_inv + 1) - 1) : Int) ∧
    -(2 ^ 15 : Int) ≤ u_ij ∧ u_ij < (2 ^ 15 : Int) ∧
    (|u_ij| ≤ ((k : Int) + 7) / 4) := by
  dsimp only
  set acc : Int := ∑ l ∈ Finset.Icc (i + 1) j, W_fp i l * wtuTRef w_inv W_fp l j
  set s_fp : Int := roundShiftWords acc w_inv
  set u_ij : Int := roundShiftWords s_fp w_inv
  set H : Int := (2 : Int) ^ (64 * w_inv - 1)
  set P : Int := (2 : Int) ^ (64 * w_inv)
  have hP2H : P = 2 * H := by
    have : 2 ^ (64 * w_inv) = 2 * 2 ^ (64 * w_inv - 1) := by
      have h1 : 64 * w_inv = (64 * w_inv - 1) + 1 := by omega
      conv_lhs => rw [h1, Nat.pow_succ, Nat.mul_comm]
    dsimp [P, H]; exact_mod_cast this
  have hHpos : 0 < H := by dsimp [H]; positivity
  have hPpos : 0 < P := by omega
  have hterm : ∀ l ∈ Finset.Icc (i + 1) j, |W_fp i l * wtuTRef w_inv W_fp l j| ≤
      if l = j then H * P else H * H := fun l hl => by
    obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.mp hl
    have ⟨hw1, hw2⟩ := hW i l (by omega) (by omega)
    have hWabs : |W_fp i l| ≤ H := abs_le.mpr ⟨by exact_mod_cast hw1, by exact_mod_cast hw2⟩
    by_cases hlj : l = j
    · subst hlj; simp only [↓reduceIte]
      have hTd : wtuTRef w_inv W_fp l l = P := by unfold wtuTRef; rw [wtuPairRef_diag]; rfl
      rw [hTd, abs_mul, abs_of_pos hPpos]
      exact mul_le_mul_of_nonneg_right hWabs hPpos.le
    · simp only [hlj, ↓reduceIte]
      have ⟨ht1, ht2⟩ := wtuTRef_size_reduced hw W_fp (show l < j by omega)
      have hTabs : |wtuTRef w_inv W_fp l j| ≤ H := abs_le.mpr ⟨by omega, by omega⟩
      rw [abs_mul]
      exact mul_le_mul hWabs hTabs (abs_nonneg _) hHpos.le
  have hacc_abs : |acc| ≤ ((j - i + 1 : Nat) : Int) * (H * H) := by
    have h1 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    have hj_mem : j ∈ Finset.Icc (i + 1) j := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hsum_rhs : ∑ l ∈ Finset.Icc (i + 1) j, (if l = j then H * P else H * H) =
        H * P + ∑ l ∈ (Finset.Icc (i + 1) j).erase j, (if l = j then H * P else H * H) := by
      rw [← Finset.add_sum_erase _ _ hj_mem]
      congr 1; simp only [↓reduceIte]
    rw [hsum_rhs] at h1
    have hsum_er : ∑ l ∈ (Finset.Icc (i + 1) j).erase j, (if l = j then H * P else H * H) =
        (((Finset.Icc (i + 1) j).erase j).card : Int) * (H * H) := by
      rw [Finset.sum_congr rfl fun l hl => ite_eq_right (Finset.mem_erase.mp hl).1,
          Finset.sum_const, nsmul_eq_mul]
    rw [hsum_er] at h1
    have hcard : ((Finset.Icc (i + 1) j).erase j).card = j - i - 1 := by
      rw [Finset.card_erase_of_mem hj_mem, Nat.card_Icc]; omega
    rw [hcard, hP2H] at h1
    have : 2 * (H * H) + ((j - i - 1 : Nat) : Int) * (H * H) = ((j - i + 1 : Nat) : Int) * (H * H) := by
      have hc : (2 : Int) + ((j - i - 1 : Nat) : Int) = ((j - i + 1 : Nat) : Int) := by omega
      nlinarith
    linarith
  have hji_le : ((j - i + 1 : Nat) : Int) ≤ (k : Int) := by omega
  have hacc_k : |acc| ≤ (k : Int) * (H * H) :=
    hacc_abs.trans (mul_le_mul_of_nonneg_right hji_le (mul_nonneg hHpos.le hHpos.le))
  -- Bounds on s_fp and u_ij from roundShiftWords_err
  have ⟨hs_lo, hs_hi⟩ := roundShiftWords_err acc w_inv hw
  have ⟨hu_lo, hu_hi⟩ := roundShiftWords_err s_fp w_inv hw
  have hs_lo' : -H ≤ acc - s_fp * P := by dsimp [H, P, s_fp]; exact_mod_cast hs_lo
  have hs_hi' : acc - s_fp * P < H := by dsimp [H, P, s_fp]; exact_mod_cast hs_hi
  have hu_lo' : -H ≤ s_fp - u_ij * P := by dsimp [H, P, u_ij]; exact_mod_cast hu_lo
  have hu_hi' : s_fp - u_ij * P < H := by dsimp [H, P, u_ij]; exact_mod_cast hu_hi
  have hs_abs : |s_fp| * P ≤ |acc| + H := by
    have : |s_fp * P| ≤ |acc| + H := by
      have h1 : |acc - s_fp * P| ≤ H := abs_le.mpr ⟨hs_lo', hs_hi'.le⟩
      have h2 := abs_sub_abs_le_abs_sub (s_fp * P) acc
      rw [abs_sub_comm] at h2; linarith
    rwa [abs_mul, abs_of_pos hPpos] at this
  have hu_abs_P : |u_ij| * (P * P) ≤ |acc| + H + H * P := by
    have h1 : |s_fp - u_ij * P| ≤ H := abs_le.mpr ⟨hu_lo', hu_hi'.le⟩
    have h2 := abs_sub_abs_le_abs_sub (u_ij * P) s_fp
    rw [abs_sub_comm] at h2
    have h3 : |u_ij| * P ≤ |s_fp| + H := by
      have : |u_ij * P| ≤ |s_fp| + H := by linarith
      rwa [abs_mul, abs_of_pos hPpos] at this
    have h4 : |u_ij| * (P * P) ≤ |s_fp| * P + H * P := by nlinarith
    linarith
  have hPP : P * P = 4 * (H * H) := by rw [hP2H]; ring
  have hHH_pos : 0 < H * H := mul_pos hHpos hHpos
  have hu_4 : 4 * |u_ij| ≤ (k : Int) + 3 := by
    have hHle : H ≤ H * H := le_mul_of_one_le_right hHpos.le (by omega)
    have h5 : 4 * |u_ij| * (H * H) ≤ ((k : Int) + 3) * (H * H) := by
      have hHP : H * P = 2 * (H * H) := by rw [hP2H]; ring
      rw [hPP] at hu_abs_P; nlinarith
    exact le_of_mul_le_mul_right h5 hHH_pos
  have hu_bnd : |u_ij| ≤ ((k : Int) + 7) / 4 := by omega
  have hu_15 : -(2 ^ 15 : Int) ≤ u_ij ∧ u_ij < (2 ^ 15 : Int) := by
    have := abs_le.mp hu_bnd; omega
  have h2_63 : (2 ^ 63 : Int) ≤ (2 ^ (64 * (w_inv + 1) - 1) : Int) / P := by
    have h1 : (2 ^ 63 : Nat) * 2 ^ (64 * w_inv) = 2 ^ (64 * (w_inv + 1) - 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h1z : (2 ^ 63 : Int) * P = (2 ^ (64 * (w_inv + 1) - 1) : Int) := by
      dsimp [P]; exact_mod_cast h1
    rw [← h1z, Int.mul_ediv_cancel _ hPpos.ne']
  have hP_lim : (2 ^ 63 : Int) * P = (2 ^ (64 * (w_inv + 1) - 1) : Int) := by
    have h1 : (2 ^ 63 : Nat) * 2 ^ (64 * w_inv) = 2 ^ (64 * (w_inv + 1) - 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    dsimp [P]; exact_mod_cast h1
  have hPP_lim : (2 ^ 127 : Int) * (P * P) = (2 ^ (64 * (2 * (w_inv + 1)) - 1) : Int) := by
    have h1 : (2 ^ 127 : Nat) * (2 ^ (64 * w_inv) * 2 ^ (64 * w_inv)) = 2 ^ (64 * (2 * (w_inv + 1)) - 1) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    dsimp [P]; exact_mod_cast h1
  have hacc_lim : |acc| < (2 ^ (64 * (2 * (w_inv + 1)) - 1) : Int) := by
    rw [← hPP_lim, hPP]; nlinarith
  have hs_lim : |s_fp| < (2 ^ (64 * (w_inv + 1) - 1) : Int) := by
    have h1 : |s_fp| * P < (2 ^ 63 : Int) * P * P := by
      have : H ≤ H * H := le_mul_of_one_le_right hHpos.le (by omega)
      rw [mul_assoc, hPP]; nlinarith
    have h2 : |s_fp| < (2 ^ 63 : Int) * P := lt_of_mul_lt_mul_right h1 hPpos.le
    rw [← hP_lim]; exact h2
  have hacc_b := abs_lt.mp hacc_lim
  have hs_b := abs_lt.mp hs_lim
  exact ⟨hacc_b.1.le, hacc_b.2, hs_b.1.le, hs_b.2, hu_15.1, hu_15.2, hu_bnd⟩

/-- **Exact Backward Residual & Convolution Bridge:**
Given true reversed Cholesky factor `M_rev` (unit upper-triangular) approximated by `W_fp / 2^(64*w_inv)`
to entrywise error `ε_μ` (`|M_rev i l - W_fp i l / 2^(64*w_inv)| ≤ ε_μ` for `i < l`), the fixed-point
output matrices `T_hat[i, j] = wtuTRef / 2^(64*w_inv)` and `U[i, j] = wtuURef` satisfy:
- `T_hat` is unit upper-triangular with `|T_hat i j| ≤ 1/2` for `i < j`,
- `U` is unit upper-triangular with `U.det = 1`,
- `R := M_rev * T_hat - castBasis U` is strictly upper-triangular with entrywise bound
  `|R i j| ≤ ((j - i + 1) / 2) * ε_μ + (1 / 2) * (1 / 2^(64 * w_inv))`! -/
theorem wtuRef_residual_bound {k w_inv : Nat} (hw : 0 < w_inv)
    (M_rev : Square k) (hMtri : M_rev.IsUpperTriangular) (hMdiag : ∀ i, M_rev i i = 1)
    (W_fp : Nat → Nat → Int) {ε_μ : ℝ} (hε : 0 ≤ ε_μ)
    (hW_err : ∀ i j : Fin k, i < j →
      |M_rev i j - (W_fp i.val j.val : ℝ) / ((2 : ℝ) ^ (64 * w_inv))| ≤ ε_μ) :
    let scale : ℝ := (2 : ℝ) ^ (64 * w_inv)
    let T_hat : Square k := Matrix.of fun i j => (wtuTRef w_inv W_fp i.val j.val : ℝ) / scale
    let U : IntMat k := Matrix.of fun i j => wtuURef w_inv W_fp i.val j.val
    let R : Square k := M_rev * T_hat - castBasis U
    T_hat.IsUpperTriangular ∧ (∀ i, T_hat i i = 1) ∧
    (∀ i j : Fin k, i < j → |T_hat i j| ≤ 1 / 2) ∧
    U.IsUpperTriangular ∧ (∀ i, U i i = 1) ∧ U.det = 1 ∧
    (∀ i j : Fin k, j ≤ i → R i j = 0) ∧
    (∀ i j : Fin k, i < j →
      |R i j| ≤ (((j.val - i.val + 1 : Nat) : ℝ) / 2) * ε_μ + (1 / 2) / scale) := by
  intro scale T_hat U R
  have hsc_pos : 0 < scale := by dsimp [scale]; positivity
  have hTtri : T_hat.IsUpperTriangular := fun i j hij => by
    dsimp only [T_hat, Matrix.of_apply, wtuTRef]
    rw [wtuPairRef_of_gt w_inv W_fp (show j.val < i.val from hij)]; simp only [Int.cast_zero, zero_div]
  have hTdiag : ∀ i, T_hat i i = 1 := fun i => by
    dsimp only [T_hat, Matrix.of_apply, wtuTRef, scale]
    rw [wtuPairRef_diag]; push_cast; exact div_self hsc_pos.ne'
  have hTsize : ∀ i j : Fin k, i < j → |T_hat i j| ≤ 1 / 2 := fun i j hij => by
    dsimp only [T_hat, Matrix.of_apply]
    have ⟨hlo, hhi⟩ := wtuTRef_size_reduced hw W_fp (show i.val < j.val from hij)
    have hH_eq : ((2 ^ (64 * w_inv - 1) : Nat) : ℝ) = scale / 2 := by
      have h1 : 2 ^ (64 * w_inv) = 2 * 2 ^ (64 * w_inv - 1) := by
        have h2 : 64 * w_inv = (64 * w_inv - 1) + 1 := by omega
        conv_lhs => rw [h2, Nat.pow_succ, Nat.mul_comm]
      have h2 : scale = 2 * ((2 ^ (64 * w_inv - 1) : Nat) : ℝ) := by dsimp [scale]; exact_mod_cast h1
      linarith
    have hlo_r : -(scale / 2) ≤ (wtuTRef w_inv W_fp i.val j.val : ℝ) := by
      have : -((2 ^ (64 * w_inv - 1) : Nat) : ℝ) ≤ (wtuTRef w_inv W_fp i.val j.val : ℝ) := by exact_mod_cast hlo.le
      linarith
    have hhi_r : (wtuTRef w_inv W_fp i.val j.val : ℝ) ≤ scale / 2 := by
      have : (wtuTRef w_inv W_fp i.val j.val : ℝ) ≤ ((2 ^ (64 * w_inv - 1) : Nat) : ℝ) := by exact_mod_cast hhi
      linarith
    rw [abs_div, abs_of_pos hsc_pos, div_le_iff₀ hsc_pos, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hUtri : U.IsUpperTriangular := fun i j hij => by
    dsimp only [U, Matrix.of_apply, wtuURef]
    rw [wtuPairRef_of_gt w_inv W_fp (show j.val < i.val from hij)]
  have hUdiag : ∀ i, U i i = 1 := fun i => by
    dsimp only [U, Matrix.of_apply, wtuURef]; rw [wtuPairRef_diag]
  have hUdet : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hUtri]; simp only [hUdiag, Finset.prod_const_one]
  have hRstrict : ∀ i j : Fin k, j ≤ i → R i j = 0 := fun i j hji => by
    dsimp only [R, Matrix.sub_apply, Matrix.mul_apply, castBasis, Matrix.map_apply]
    rcases eq_or_lt_of_le hji with hEq | hlt
    · subst hEq
      rw [hUdiag, Int.cast_one, Finset.sum_eq_single j]
      · rw [hMdiag, hTdiag, mul_one, sub_self]
      · intro l _ hne
        rcases lt_or_gt_of_ne hne with h1 | h2
        · rw [hMtri h1, zero_mul]
        · rw [hTtri h2, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    · rw [hUtri hlt, Int.cast_zero, sub_zero]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hli : l < i
      · rw [hMtri hli, zero_mul]
      · rw [hTtri (lt_of_lt_of_le hlt (not_lt.mp hli)), mul_zero]
  refine ⟨hTtri, hTdiag, hTsize, hUtri, hUdiag, hUdet, hRstrict, fun i j hij => ?_⟩
  -- Strictly upper entry R i j = T_hat i j - U i j + ∑_{l ∈ (i, j]} M_rev i l * T_hat l j
  have hmul_split : (M_rev * T_hat) i j = T_hat i j +
      ∑ l ∈ Finset.Icc (i.val + 1) j.val,
        if hl : l < k then M_rev i ⟨l, hl⟩ * T_hat ⟨l, hl⟩ j else 0 := by
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hMdiag, one_mul]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun l : Fin k => i < l ∧ l ≤ j)]
    have hzero : ∑ l ∈ (Finset.univ.erase i).filter (fun l : Fin k => ¬(i < l ∧ l ≤ j)),
        M_rev i l * T_hat l j = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      have hne : l ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hl).1).1
      have hnot := (Finset.mem_filter.mp hl).2
      rcases lt_or_gt_of_ne hne with h1 | h2
      · rw [hMtri h1, zero_mul]
      · rw [hTtri (by by_contra hle; exact hnot ⟨h2, not_lt.mp hle⟩), mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun l _ => l.val) ?_ ?_ ?_ ?_
    · intro l hl
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hl).2
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h1, h2⟩
    · intro l1 _ l2 _ h; exact Fin.ext h
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
      have hxk : x < k := by have := j.isLt; omega
      refine ⟨⟨x, hxk⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => by have h1 := congrArg Fin.val h; dsimp at h1; omega, Finset.mem_univ _⟩,
        by show i.val < x; omega, hx2⟩, rfl⟩
    · intro l _; simp only [l.isLt, ↓reduceDIte, Fin.eta]
  set acc : Int := ∑ l ∈ Finset.Icc (i.val + 1) j.val, W_fp i.val l * wtuTRef w_inv W_fp l j.val
  set s_fp : Int := roundShiftWords acc w_inv
  have hTU_eq : T_hat i j - (U i j : ℝ) = -(s_fp : ℝ) / scale := by
    dsimp only [T_hat, U, Matrix.of_apply, wtuTRef, wtuURef]
    rw [wtuPairRef_of_lt w_inv W_fp (show i.val < j.val from hij)]
    dsimp only; push_cast
    change ((roundShiftWords s_fp w_inv : ℝ) * scale - (s_fp : ℝ)) / scale - (roundShiftWords s_fp w_inv : ℝ) = -(s_fp : ℝ) / scale
    field_simp [hsc_pos.ne']; ring
  have hR_eq : R i j = ((acc : ℝ) / (scale * scale) - (s_fp : ℝ) / scale) +
      ∑ l ∈ Finset.Icc (i.val + 1) j.val,
        if hl : l < k then (M_rev i ⟨l, hl⟩ - (W_fp i.val l : ℝ) / scale) * T_hat ⟨l, hl⟩ j else 0 := by
    have hacc_r : (acc : ℝ) / (scale * scale) =
        ∑ l ∈ Finset.Icc (i.val + 1) j.val,
          if hl : l < k then ((W_fp i.val l : ℝ) / scale) * T_hat ⟨l, hl⟩ j else 0 := by
      dsimp only [acc]; push_cast; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlk : l < k := by have := (Finset.mem_Icc.mp hl).2; have := j.isLt; omega
      simp only [hlk, ↓reduceDIte, T_hat, Matrix.of_apply]
      field_simp [hsc_pos.ne']
    dsimp only [R, Matrix.sub_apply, castBasis, Matrix.map_apply]
    set S1 : ℝ := ∑ l ∈ Finset.Icc (i.val + 1) j.val, if hl : l < k then M_rev i ⟨l, hl⟩ * T_hat ⟨l, hl⟩ j else 0
    set S2 : ℝ := ∑ l ∈ Finset.Icc (i.val + 1) j.val, if hl : l < k then ((W_fp i.val l : ℝ) / scale) * T_hat ⟨l, hl⟩ j else 0
    rw [hmul_split, show T_hat i j + S1 - (U i j : ℝ) = (T_hat i j - (U i j : ℝ)) + S1 by ring,
      hTU_eq, hacc_r, show -(s_fp : ℝ) / scale + S1 = (S2 - (s_fp : ℝ) / scale) + (S1 - S2) by ring]
    congr 1; dsimp only [S1, S2]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlk : l < k := by have := (Finset.mem_Icc.mp hl).2; have := j.isLt; omega
    simp only [hlk, ↓reduceDIte]; ring
  have h1 : |(acc : ℝ) / (scale * scale) - (s_fp : ℝ) / scale| ≤ (1 / 2) / scale := by
    have hrr := roundShiftWords_real_err acc w_inv
    have hrew : (acc : ℝ) / (scale * scale) - (s_fp : ℝ) / scale =
        -((s_fp : ℝ) - (acc : ℝ) / scale) / scale := by field_simp [hsc_pos.ne']; ring
    rw [hrew, abs_div, abs_neg, abs_of_pos hsc_pos]
    exact div_le_div_of_nonneg_right hrr hsc_pos.le
  have h2 : |∑ l ∈ Finset.Icc (i.val + 1) j.val,
      if hl : l < k then (M_rev i ⟨l, hl⟩ - (W_fp i.val l : ℝ) / scale) * T_hat ⟨l, hl⟩ j else 0| ≤
      (((j.val - i.val + 1 : Nat) : ℝ) / 2) * ε_μ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hj_mem : j.val ∈ Finset.Icc (i.val + 1) j.val := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hj_mem]
    have hterm_j : |if hl : j.val < k then (M_rev i ⟨j.val, hl⟩ - (W_fp i.val j.val : ℝ) / scale) * T_hat ⟨j.val, hl⟩ j else 0| ≤ ε_μ := by
      simp only [j.isLt, ↓reduceDIte, Fin.eta, hTdiag, mul_one]; exact hW_err i j hij
    have hterm_mid : ∀ l ∈ (Finset.Icc (i.val + 1) j.val).erase j.val,
        |if hl : l < k then (M_rev i ⟨l, hl⟩ - (W_fp i.val l : ℝ) / scale) * T_hat ⟨l, hl⟩ j else 0| ≤ (1 / 2) * ε_μ := fun l hl => by
      have hne := (Finset.mem_erase.mp hl).1
      obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.mp (Finset.mem_erase.mp hl).2
      have hlk : l < k := by have := j.isLt; omega
      simp only [hlk, ↓reduceDIte, abs_mul]
      have hA := hW_err i ⟨l, hlk⟩ (by show i.val < l; omega)
      have hB := hTsize ⟨l, hlk⟩ j (by show l < j.val; omega)
      calc |M_rev i ⟨l, hlk⟩ - (W_fp i.val l : ℝ) / scale| * |T_hat ⟨l, hlk⟩ j|
          ≤ ε_μ * (1 / 2) := mul_le_mul hA hB (abs_nonneg _) hε
        _ = (1 / 2) * ε_μ := mul_comm _ _
    have hsum_mid : ∑ l ∈ (Finset.Icc (i.val + 1) j.val).erase j.val,
        |if hl : l < k then (M_rev i ⟨l, hl⟩ - (W_fp i.val l : ℝ) / scale) * T_hat ⟨l, hl⟩ j else 0| ≤
        ((j.val + 1 - (i.val + 1) - 1 : Nat) : ℝ) * ((1 / 2) * ε_μ) := by
      refine (Finset.sum_le_sum hterm_mid).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hj_mem, Nat.card_Icc]
    have hcard_eq : (1 : ℝ) + ((j.val + 1 - (i.val + 1) - 1 : Nat) : ℝ) * (1 / 2) =
        ((j.val - i.val + 1 : Nat) : ℝ) / 2 := by
      have hnat : 2 + (j.val + 1 - (i.val + 1) - 1) = j.val - i.val + 1 := by omega
      have hcast : (2 : ℝ) + ((j.val + 1 - (i.val + 1) - 1 : Nat) : ℝ) = ((j.val - i.val + 1 : Nat) : ℝ) := by
        exact_mod_cast hnat
      linarith
    have : ε_μ + ((j.val + 1 - (i.val + 1) - 1 : Nat) : ℝ) * ((1 / 2) * ε_μ) =
        (((j.val - i.val + 1 : Nat) : ℝ) / 2) * ε_μ := by
      rw [← mul_assoc, ← hcard_eq]; ring
    linarith
  rw [hR_eq]
  exact (abs_add_le _ _).trans (by linarith)

-- =====================================================================
-- Section 3: Relocatable RV64IM Code Assembly (`dualWtuSolveCode`, 278 instrs)
-- =====================================================================

def wtuOffZero   : Nat := 120
def wtuOffAdd    : Nat := 128
def wtuOffSub    : Nat := 147
def wtuOffMulS   : Nat := 166
def wtuOffRShift : Nat := 257

def wtuPrologueCode : List Instruction :=
  [ .base (.LD   .x5  .x10 (40 : BitVec 12))         -- 0:  x5 = scratch_ptr
  , .base (.SD   .x5  .x1  (0 : BitVec 12))          -- 1:  save ra
  , .base (.SD   .x5  .x8  (8 : BitVec 12))          -- 2:  save s0
  , .base (.SD   .x5  .x9  (16 : BitVec 12))         -- 3:  save s1
  , .base (.SD   .x5  .x18 (24 : BitVec 12))         -- 4:  save s2
  , .base (.SD   .x5  .x19 (32 : BitVec 12))         -- 5:  save s3
  , .base (.SD   .x5  .x20 (40 : BitVec 12))         -- 6:  save s4
  , .base (.SD   .x5  .x21 (48 : BitVec 12))         -- 7:  save s5
  , .base (.SD   .x5  .x22 (56 : BitVec 12))         -- 8:  save s6
  , .base (.SD   .x5  .x23 (64 : BitVec 12))         -- 9:  save s7
  , .base (.SD   .x5  .x24 (72 : BitVec 12))         -- 10: save s8
  , .base (.SD   .x5  .x25 (80 : BitVec 12))         -- 11: save s9
  , .base (.SD   .x5  .x26 (88 : BitVec 12))         -- 12: save s10
  , .base (.SD   .x5  .x27 (96 : BitVec 12))         -- 13: save s11
  , .base (.ADDI .x8  .x5  (0 : BitVec 12))          -- 14: s0 = scratch_ptr
  , .base (.LD   .x20 .x10 (0 : BitVec 12))          -- 15: s4 = k
  , .base (.LD   .x21 .x10 (8 : BitVec 12))          -- 16: s5 = w_inv
  , .base (.ADDI .x22 .x21 (1 : BitVec 12))          -- 17: s6 = L_inv = w_inv + 1
  , .base (.LD   .x9  .x10 (16 : BitVec 12))         -- 18: s1 = W_ptr
  , .base (.LD   .x18 .x10 (24 : BitVec 12))         -- 19: s2 = T_ptr
  , .base (.LD   .x19 .x10 (32 : BitVec 12))         -- 20: s3 = U_ptr
  , .base (.ADDI .x27 .x8  (112 : BitVec 12))        -- 21: s11 = acc_ptr = scratch_ptr + 112
  , .base (.ADDI .x23 .x0  (0 : BitVec 12))          -- 22: s7 = col_base = 0
  , .base (.ADDI .x24 .x0  (0 : BitVec 12))          -- 23: s8 = j = 0
  ]

def wtuColInitCode : List Instruction :=
  [ .base (.BGEU .x24 .x20 (relBranchOff 24 106))    -- 24: if j >= k goto epilogue (106)
  , .base (.MUL  .x5  .x24 .x20)                     -- 25: j * k
  , .base (.ADD  .x5  .x5  .x24)                     -- 26: j * k + j
  , .base (.MUL  .x5  .x5  .x22)                     -- 27: (j * k + j) * L_inv
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))           -- 28: 8 * (j * k + j) * L_inv
  , .base (.ADD  .x10 .x18 .x5)                      -- 29: T[j, j]
  , .base (.ADDI .x11 .x22 (0 : BitVec 12))          -- 30: L_inv
  , .base (.JAL  .x1  (relJalOff 31 wtuOffZero))     -- 31: biZero(T[j, j], L_inv)
  , .base (.SLLI .x5  .x21 (3 : BitVec 6))           -- 32: 8 * w_inv
  , .base (.ADD  .x5  .x10 .x5)                      -- 33: T[j, j] + 8 * w_inv
  , .base (.ADDI .x6  .x0  (1 : BitVec 12))          -- 34: 1
  , .base (.SD   .x5  .x6  (0 : BitVec 12))          -- 35: T[j, j][w_inv] = 1
  , .base (.ADDI .x25 .x24 (0 : BitVec 12))          -- 36: i_rem = j
  ]

def wtuRowInitCode : List Instruction :=
  [ .base (.BEQ  .x25 .x0  (relBranchOff 37 103))    -- 37: if i_rem == 0 goto colEnd (103)
  , .base (.ADDI .x25 .x25 (BitVec.ofInt 12 (-1)))   -- 38: i = i_rem - 1
  , .base (.ADDI .x10 .x27 (0 : BitVec 12))          -- 39: acc_ptr
  , .base (.SLLI .x11 .x22 (1 : BitVec 6))           -- 40: 2 * L_inv
  , .base (.JAL  .x1  (relJalOff 41 wtuOffZero))     -- 41: biZero(acc, 2 * L_inv)
  , .base (.ADDI .x26 .x25 (1 : BitVec 12))          -- 42: l = i + 1
  ]

def wtuDotLoopCode : List Instruction :=
  [ .base (.BLTU .x24 .x26 (relBranchOff 43 66))     -- 43: if j < l goto roundU (66)
  , .base (.SLLI .x5  .x22 (1 : BitVec 6))           -- 44: 2 * L_inv
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))           -- 45: 16 * L_inv
  , .base (.ADD  .x10 .x27 .x5)                      -- 46: prod_ptr = acc_ptr + 16 * L_inv
  , .base (.MUL  .x5  .x25 .x20)                     -- 47: i * k
  , .base (.ADD  .x5  .x5  .x26)                     -- 48: i * k + l
  , .base (.MUL  .x5  .x5  .x22)                     -- 49: (i * k + l) * L_inv
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))           -- 50: 8 * (i * k + l) * L_inv
  , .base (.ADD  .x11 .x9  .x5)                      -- 51: W[i, l]
  , .base (.MUL  .x6  .x26 .x20)                     -- 52: l * k
  , .base (.ADD  .x6  .x6  .x24)                     -- 53: l * k + j
  , .base (.MUL  .x6  .x6  .x22)                     -- 54: (l * k + j) * L_inv
  , .base (.SLLI .x6  .x6  (3 : BitVec 6))           -- 55: 8 * (l * k + j) * L_inv
  , .base (.ADD  .x12 .x18 .x6)                      -- 56: T[l, j]
  , .base (.ADDI .x13 .x22 (0 : BitVec 12))          -- 57: L_inv
  , .base (.JAL  .x1  (relJalOff 58 wtuOffMulS))     -- 58: biMulS(prod, W[i,l], T[l,j], L_inv)
  , .base (.ADDI .x12 .x10 (0 : BitVec 12))          -- 59: pb = prod_ptr (preserved in x10)
  , .base (.ADDI .x10 .x27 (0 : BitVec 12))          -- 60: dst = acc_ptr
  , .base (.ADDI .x11 .x27 (0 : BitVec 12))          -- 61: pa = acc_ptr
  , .base (.SLLI .x13 .x22 (1 : BitVec 6))           -- 62: 2 * L_inv
  , .base (.JAL  .x1  (relJalOff 63 wtuOffAdd))      -- 63: biAdd(acc, acc, prod, 2 * L_inv)
  , .base (.ADDI .x26 .x26 (1 : BitVec 12))          -- 64: l++
  , .base (.JAL  .x0  (relJalOff 65 43))             -- 65: goto 43
  ]

def wtuRoundUCode : List Instruction :=
  [ .base (.SLLI .x5  .x22 (1 : BitVec 6))           -- 66: 2 * L_inv
  , .base (.SLLI .x5  .x5  (1 : BitVec 6))           -- 67: 4 * L_inv
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))           -- 68: 32 * L_inv
  , .base (.ADD  .x10 .x27 .x5)                      -- 69: s_ptr = acc_ptr + 32 * L_inv
  , .base (.ADDI .x11 .x27 (0 : BitVec 12))          -- 70: src = acc_ptr
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))          -- 71: sh = w_inv
  , .base (.ADDI .x13 .x22 (0 : BitVec 12))          -- 72: L_out = L_inv
  , .base (.JAL  .x1  (relJalOff 73 wtuOffRShift))   -- 73: s_fp = roundShiftWords(acc, w_inv)
  , .base (.ADDI .x11 .x10 (0 : BitVec 12))          -- 74: src = s_ptr (preserved in x10)
  , .base (.ADDI .x10 .x8  (104 : BitVec 12))        -- 75: dst = u1_ptr = scratch_ptr + 104
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))          -- 76: sh = w_inv
  , .base (.ADDI .x13 .x0  (1 : BitVec 12))          -- 77: L_out = 1
  , .base (.JAL  .x1  (relJalOff 78 wtuOffRShift))   -- 78: u1 = roundShiftWords(s_fp, w_inv)
  , .base (.LD   .x6  .x10 (0 : BitVec 12))          -- 79: u_word = u1[0]
  , .base (.ADD  .x5  .x23 .x25)                     -- 80: col_base + i = colUpperIdx i j
  , .base (.SLLI .x5  .x5  (1 : BitVec 6))           -- 81: 2 * colUpperIdx i j
  , .base (.ADD  .x5  .x19 .x5)                      -- 82: U_ptr + 2 * colUpperIdx i j
  , .base (.SH   .x5  .x6  (0 : BitVec 12))          -- 83: U[i, j] = truncate16(u_word)
  ]

def wtuSubTCode : List Instruction :=
  [ .base (.SLLI .x5  .x22 (3 : BitVec 6))           -- 84: 8 * L_inv
  , .base (.ADD  .x10 .x11 .x5)                      -- 85: uShift_ptr = s_ptr + 8 * L_inv
  , .base (.ADDI .x11 .x22 (0 : BitVec 12))          -- 86: L_inv
  , .base (.JAL  .x1  (relJalOff 87 wtuOffZero))     -- 87: biZero(uShift, L_inv)
  , .base (.LD   .x6  .x8  (104 : BitVec 12))        -- 88: u_word = u1[0]
  , .base (.SLLI .x5  .x21 (3 : BitVec 6))           -- 89: 8 * w_inv
  , .base (.ADD  .x5  .x10 .x5)                      -- 90: uShift_ptr + 8 * w_inv
  , .base (.SD   .x5  .x6  (0 : BitVec 12))          -- 91: uShift[w_inv] = u_word
  , .base (.ADDI .x11 .x10 (0 : BitVec 12))          -- 92: pa = uShift_ptr
  , .base (.SLLI .x5  .x22 (3 : BitVec 6))           -- 93: 8 * L_inv
  , .base (.SUB  .x12 .x11 .x5)                      -- 94: pb = s_ptr
  , .base (.MUL  .x5  .x25 .x20)                     -- 95: i * k
  , .base (.ADD  .x5  .x5  .x24)                     -- 96: i * k + j
  , .base (.MUL  .x5  .x5  .x22)                     -- 97: (i * k + j) * L_inv
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))           -- 98: 8 * (i * k + j) * L_inv
  , .base (.ADD  .x10 .x18 .x5)                      -- 99: dst = T[i, j]
  , .base (.ADDI .x13 .x22 (0 : BitVec 12))          -- 100: L_inv
  , .base (.JAL  .x1  (relJalOff 101 wtuOffSub))     -- 101: T[i, j] = uShift - s_fp
  , .base (.JAL  .x0  (relJalOff 102 37))            -- 102: goto 37
  ]

def wtuColEndCode : List Instruction :=
  [ .base (.ADD  .x23 .x23 .x24)                     -- 103: col_base += j
  , .base (.ADDI .x24 .x24 (1 : BitVec 12))          -- 104: j++
  , .base (.JAL  .x0  (relJalOff 105 24))            -- 105: goto 24
  ]

def wtuEpilogueCode : List Instruction :=
  [ .base (.LD   .x1  .x8  (0 : BitVec 12))          -- 106: restore ra
  , .base (.LD   .x9  .x8  (16 : BitVec 12))         -- 107: restore s1
  , .base (.LD   .x18 .x8  (24 : BitVec 12))         -- 108: restore s2
  , .base (.LD   .x19 .x8  (32 : BitVec 12))         -- 109: restore s3
  , .base (.LD   .x20 .x8  (40 : BitVec 12))         -- 110: restore s4
  , .base (.LD   .x21 .x8  (48 : BitVec 12))         -- 111: restore s5
  , .base (.LD   .x22 .x8  (56 : BitVec 12))         -- 112: restore s6
  , .base (.LD   .x23 .x8  (64 : BitVec 12))         -- 113: restore s7
  , .base (.LD   .x24 .x8  (72 : BitVec 12))         -- 114: restore s8
  , .base (.LD   .x25 .x8  (80 : BitVec 12))         -- 115: restore s9
  , .base (.LD   .x26 .x8  (88 : BitVec 12))         -- 116: restore s10
  , .base (.LD   .x27 .x8  (96 : BitVec 12))         -- 117: restore s11
  , .base (.LD   .x8  .x8  (8 : BitVec 12))          -- 118: restore s0 LAST
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 119: ret
  ]

def dualWtuMainCode : List Instruction :=
  wtuPrologueCode ++ wtuColInitCode ++ wtuRowInitCode ++ wtuDotLoopCode ++
  wtuRoundUCode ++ wtuSubTCode ++ wtuColEndCode ++ wtuEpilogueCode

/-- Full self-contained relocatable Mode B `W * T_hat = U` solver (278 instructions). -/
def dualWtuSolveCode : List Instruction :=
  dualWtuMainCode ++ biZeroCode ++ biAddCode ++ biSubCode ++ biMulSCode ++ biRoundShiftWordsCode

theorem wtuPrologueCode_len : wtuPrologueCode.length = 24 := rfl
theorem wtuColInitCode_len : wtuColInitCode.length = 13 := rfl
theorem wtuRowInitCode_len : wtuRowInitCode.length = 6 := rfl
theorem wtuDotLoopCode_len : wtuDotLoopCode.length = 23 := rfl
theorem wtuRoundUCode_len : wtuRoundUCode.length = 18 := rfl
theorem wtuSubTCode_len : wtuSubTCode.length = 19 := rfl
theorem wtuColEndCode_len : wtuColEndCode.length = 3 := rfl
theorem wtuEpilogueCode_len : wtuEpilogueCode.length = 14 := rfl

theorem wtuPrologueCode_encodable : wtuPrologueCode.all isEncodable = true := by decide
theorem wtuColInitCode_encodable : wtuColInitCode.all isEncodable = true := by decide
theorem wtuRowInitCode_encodable : wtuRowInitCode.all isEncodable = true := by decide
theorem wtuDotLoopCode_encodable : wtuDotLoopCode.all isEncodable = true := by decide
theorem wtuRoundUCode_encodable : wtuRoundUCode.all isEncodable = true := by decide
theorem wtuSubTCode_encodable : wtuSubTCode.all isEncodable = true := by decide
theorem wtuColEndCode_encodable : wtuColEndCode.all isEncodable = true := by decide
theorem wtuEpilogueCode_encodable : wtuEpilogueCode.all isEncodable = true := by decide

theorem dualWtuMainCode_length : dualWtuMainCode.length = 120 := by
  unfold dualWtuMainCode
  simp only [List.length_append, wtuPrologueCode_len, wtuColInitCode_len, wtuRowInitCode_len,
    wtuDotLoopCode_len, wtuRoundUCode_len, wtuSubTCode_len, wtuColEndCode_len, wtuEpilogueCode_len]

theorem dualWtuSolveCode_length : dualWtuSolveCode.length = 278 := by
  unfold dualWtuSolveCode
  simp only [List.length_append, dualWtuMainCode_length]
  rfl

theorem dualWtuSolveCode_encodable : dualWtuSolveCode.all isEncodable = true := by
  unfold dualWtuSolveCode dualWtuMainCode
  simp only [List.all_append, wtuPrologueCode_encodable, wtuColInitCode_encodable,
    wtuRowInitCode_encodable, wtuDotLoopCode_encodable, wtuRoundUCode_encodable,
    wtuSubTCode_encodable, wtuColEndCode_encodable, wtuEpilogueCode_encodable,
    biZeroCode_encodable, biAddCode_encodable, biSubCode_encodable,
    biMulSCode_encodable, biRoundShiftWordsCode_encodable, Bool.and_self]

-- =====================================================================
-- Section 4: Context, Invariant, Prologue & Epilogue Specs
-- =====================================================================

structure WtuCtx (regions : MemoryRegions) (image : Image) (base : Nat)
    (c : WtuCfg) (m : WtuMem) (s0 : State) : Prop where
  hslice : SliceAt image base dualWtuSolveCode
  hc     : c.Valid
  hm     : m.Ok regions image c
  hdesc  : m.DescMatches c s0
  hbase  : 0x1000 + 4 * (base + dualWtuSolveCode.length) < 2 ^ 64

namespace WtuCtx

private theorem main_sl {regions image base c m s0} (ctx : WtuCtx regions image base c m s0) :
    SliceAt image base dualWtuMainCode :=
  ctx.hslice.left.left.left.left.left

theorem sl_pro {regions image base c m s0} (ctx : WtuCtx regions image base c m s0) :
    SliceAt image (base + 0) wtuPrologueCode :=
  ctx.main_sl.left.left.left.left.left.left.left

theorem sl_colInit {regions image base c m s0} (ctx : WtuCtx regions image base c m s0) :
    SliceAt image (base + 24) wtuColInitCode := by
  have h := ctx.main_sl.left.left.left.left.left.left.right
  rw [wtuPrologueCode_len] at h; exact h

theorem sl_rowInit {regions image base c m s0} (ctx : WtuCtx regions image base c m s0) :
    SliceAt image (base + 37) wtuRowInitCode := by
  have h := ctx.main_sl.left.left.left.left.left.right
  simp only [List.length_append, wtuPrologueCode_len, wtuColInitCode_len] at h; exact h

theorem sl_dot {regions image base c m s0} (ctx : WtuCtx regions image base c m s0) :
    SliceAt image (base + 43) wtuDotLoopCode := by
  have h := ctx.main_sl.left.left.left.left.right
  simp only [List.length_append, wtuPrologueCode_len, wtuColInitCode_len, wtuRowInitCode_len] at h; exact h

theorem sl_roundU {regions image base c m s0} (ctx : WtuCtx regions image base c m s0) :
    SliceAt image (base + 66) wtuRoundUCode := by
  have h := ctx.main_sl.left.left.left.right
  simp only [List.length_append, wtuPrologueCode_len, wtuColInitCode_len, wtuRowInitCode_len,
    wtuDotLoopCode_len] at h; exact h

theorem sl_subT {regions image base c m s0} (ctx : WtuCtx regions image base c m s0) :
    SliceAt image (base + 84) wtuSubTCode := by
  have h := ctx.main_sl.left.left.right
  simp only [List.length_append, wtuPrologueCode_len, wtuColInitCode_len, wtuRowInitCode_len,
    wtuDotLoopCode_len, wtuRoundUCode_len] at h; exact h

theorem sl_colEnd {regions image base c m s0} (ctx : WtuCtx regions image base c m s0) :
    SliceAt image (base + 103) wtuColEndCode := by
  have h := ctx.main_sl.left.right
  simp only [List.length_append, wtuPrologueCode_len, wtuColInitCode_len, wtuRowInitCode_len,
    wtuDotLoopCode_len, wtuRoundUCode_len, wtuSubTCode_len] at h; exact h

theorem sl_epi {regions image base c m s0} (ctx : WtuCtx regions image base c m s0) :
    SliceAt image (base + 106) wtuEpilogueCode := by
  have h := ctx.main_sl.right
  simp only [List.length_append, wtuPrologueCode_len, wtuColInitCode_len, wtuRowInitCode_len,
    wtuDotLoopCode_len, wtuRoundUCode_len, wtuSubTCode_len, wtuColEndCode_len] at h; exact h

theorem sl_zero {regions image base c m s0} (ctx : WtuCtx regions image base c m s0) :
    SliceAt image (base + wtuOffZero) biZeroCode := by
  have h := ctx.hslice.left.left.left.left.right
  rw [dualWtuMainCode_length] at h; exact h

theorem sl_add {regions image base c m s0} (ctx : WtuCtx regions image base c m s0) :
    SliceAt image (base + wtuOffAdd) biAddCode := by
  have h := ctx.hslice.left.left.left.right
  simp only [List.length_append, dualWtuMainCode_length] at h; exact h

theorem sl_sub {regions image base c m s0} (ctx : WtuCtx regions image base c m s0) :
    SliceAt image (base + wtuOffSub) biSubCode := by
  have h := ctx.hslice.left.left.right
  simp only [List.length_append, dualWtuMainCode_length] at h; exact h

theorem sl_mulS {regions image base c m s0} (ctx : WtuCtx regions image base c m s0) :
    SliceAt image (base + wtuOffMulS) biMulSCode := by
  have h := ctx.hslice.left.right
  simp only [List.length_append, dualWtuMainCode_length] at h; exact h

theorem sl_rsh {regions image base c m s0} (ctx : WtuCtx regions image base c m s0) :
    SliceAt image (base + wtuOffRShift) biRoundShiftWordsCode := by
  have h := ctx.hslice.right
  simp only [List.length_append, dualWtuMainCode_length] at h; exact h

end WtuCtx

/-- Persistent invariant across all `dualWtuSolveCode` inner/outer loops. -/
structure WtuInv (c : WtuCfg) (m : WtuMem) (s0 st : State) : Prop where
  hs0   : st.getReg .x8  = BitVec.ofNat 64 m.scratch_ptr
  hs1   : st.getReg .x9  = BitVec.ofNat 64 m.W_ptr
  hs2   : st.getReg .x18 = BitVec.ofNat 64 m.T_ptr
  hs3   : st.getReg .x19 = BitVec.ofNat 64 m.U_ptr
  hs4   : st.getReg .x20 = BitVec.ofNat 64 c.k
  hs5   : st.getReg .x21 = BitVec.ofNat 64 c.w_inv
  hs6   : st.getReg .x22 = BitVec.ofNat 64 c.L_inv
  hs11  : st.getReg .x27 = BitVec.ofNat 64 m.accPtr
  hmod  : MemExcept s0 st (m.ModRange c)
  hsave : rdW st (m.scratch_ptr + 0)  = s0.getReg .x1  ∧
          rdW st (m.scratch_ptr + 8)  = s0.getReg .x8  ∧
          rdW st (m.scratch_ptr + 16) = s0.getReg .x9  ∧
          rdW st (m.scratch_ptr + 24) = s0.getReg .x18 ∧
          rdW st (m.scratch_ptr + 32) = s0.getReg .x19 ∧
          rdW st (m.scratch_ptr + 40) = s0.getReg .x20 ∧
          rdW st (m.scratch_ptr + 48) = s0.getReg .x21 ∧
          rdW st (m.scratch_ptr + 56) = s0.getReg .x22 ∧
          rdW st (m.scratch_ptr + 64) = s0.getReg .x23 ∧
          rdW st (m.scratch_ptr + 72) = s0.getReg .x24 ∧
          rdW st (m.scratch_ptr + 80) = s0.getReg .x25 ∧
          rdW st (m.scratch_ptr + 88) = s0.getReg .x26 ∧
          rdW st (m.scratch_ptr + 96) = s0.getReg .x27

theorem WtuInv.preserve_mem_eq {c m s0 st st'} (inv : WtuInv c m s0 st)
    (hm : st'.mem = st.mem)
    (hr : ∀ r, (r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x27) →
      st'.getReg r = st.getReg r) : WtuInv c m s0 st' :=
  ⟨(hr .x8 (by decide)).trans inv.hs0, (hr .x9 (by decide)).trans inv.hs1,
   (hr .x18 (by decide)).trans inv.hs2, (hr .x19 (by decide)).trans inv.hs3,
   (hr .x20 (by decide)).trans inv.hs4, (hr .x21 (by decide)).trans inv.hs5,
   (hr .x22 (by decide)).trans inv.hs6, (hr .x27 (by decide)).trans inv.hs11,
   inv.hmod.trans (MemExcept.of_mem_eq hm _),
   by have h := inv.hsave; unfold rdW MachineState.getMem at h ⊢; rw [hm]; exact h⟩

theorem WtuInv.preserve_except {c m s0 st st'} (inv : WtuInv c m s0 st)
    (hscr_lt : m.scratch_ptr + 8 * c.scratchWords ≤ 2 ^ 64)
    {P : Nat → Prop} (hm : MemExcept st st' P)
    (hsub : ∀ a, P a → m.ModRange c a)
    (hnosave : ∀ k, k < 13 → ¬P (m.scratch_ptr + 8 * k))
    (hr : ∀ r, (r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x27) →
      st'.getReg r = st.getReg r) : WtuInv c m s0 st' := by
  have hsw : ∀ k, k < 13 → rdW st' (m.scratch_ptr + 8 * k) = rdW st (m.scratch_ptr + 8 * k) := fun k hk =>
    hm.rdW_eq (by unfold WtuCfg.scratchWords at hscr_lt; omega) (hnosave k hk)
  have h := inv.hsave
  exact ⟨(hr .x8 (by decide)).trans inv.hs0, (hr .x9 (by decide)).trans inv.hs1,
    (hr .x18 (by decide)).trans inv.hs2, (hr .x19 (by decide)).trans inv.hs3,
    (hr .x20 (by decide)).trans inv.hs4, (hr .x21 (by decide)).trans inv.hs5,
    (hr .x22 (by decide)).trans inv.hs6, (hr .x27 (by decide)).trans inv.hs11,
    inv.hmod.trans (hm.mono hsub),
    ⟨(hsw 0 (by decide)).trans h.1, (hsw 1 (by decide)).trans h.2.1,
     (hsw 2 (by decide)).trans h.2.2.1, (hsw 3 (by decide)).trans h.2.2.2.1,
     (hsw 4 (by decide)).trans h.2.2.2.2.1, (hsw 5 (by decide)).trans h.2.2.2.2.2.1,
     (hsw 6 (by decide)).trans h.2.2.2.2.2.2.1, (hsw 7 (by decide)).trans h.2.2.2.2.2.2.2.1,
     (hsw 8 (by decide)).trans h.2.2.2.2.2.2.2.2.1, (hsw 9 (by decide)).trans h.2.2.2.2.2.2.2.2.2.1,
     (hsw 10 (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.1, (hsw 11 (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.2.1,
     (hsw 12 (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

theorem WtuInv.w_getS {regions image base c m s0 st}
    (ctx : WtuCtx regions image base c m s0) (inv : WtuInv c m s0 st) {i j : Nat}
    (hi : i < c.k) (hj : j < c.k) : getS st (m.wEntry c i j) c.L_inv = getS s0 (m.wEntry c i j) c.L_inv := by
  have h1 := Nat.mul_le_mul_right c.k (show i + 1 ≤ c.k by omega); rw [Nat.succ_mul] at h1
  have h2 := Nat.mul_le_mul_right c.L_inv (show i * c.k + j + 1 ≤ c.k * c.k by omega); rw [Nat.succ_mul] at h2
  exact inv.hmod.getS_eq (by have := ctx.hm.hW.lt_pow64; unfold WtuMem.wEntry; omega) fun w hw h => by
    unfold WtuMem.wEntry at h
    rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · rcases ctx.hm.hW_T with hd | hd <;> omega
    · rcases ctx.hm.hW_U with hd | hd <;> omega
    · rcases ctx.hm.hW_S with hd | hd <;> omega

private theorem save13_addr {reg : BitVec 64} {base : Nat} (m : Nat)
    (hreg : reg = BitVec.ofNat 64 base) (hm : m < 13) :
    reg + signExtend12 (BitVec.ofNat 12 (8 * m)) = BitVec.ofNat 64 (base + 8 * m) := by
  rw [hreg, sext12_ofNat (by omega), bv64_add]

private theorem desc6_addr {reg : BitVec 64} {base : Nat} (m : Nat)
    (hreg : reg = BitVec.ofNat 64 base) (hm : m < 6) :
    reg + signExtend12 (BitVec.ofNat 12 (8 * m)) = BitVec.ofNat 64 (base + 8 * m) := by
  rw [hreg, sext12_ofNat (by omega), bv64_add]

theorem dualWtu_prologue {regions image base c m s0}
    (ctx : WtuCtx regions image base c m s0)
    (hpc : s0.pc = pcAt base) (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr) :
    ∃ s1 : State, GuardedRunsLe regions image s0 s1 24 24 ∧
      s1.pc = pcAt (base + 24) ∧ WtuInv c m s0 s1 ∧
      s1.getReg .x23 = BitVec.ofNat 64 0 ∧ s1.getReg .x24 = BitVec.ofNat 64 0 := by
  have hsl := ctx.sl_pro; have hdesc := ctx.hm.hdesc; have hsave := ctx.hm.regSave_buf
  have hpc0 : s0.pc = pcAt (base + 0 + 0) := hpc
  obtain ⟨p0, r0, hp0, hm0, hx5_0, hr0⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 hdesc (by decide) (desc6_addr 5 hx10 (by decide)) (by decide)
  rw [ctx.hdesc.2.2.2.2.2] at hx5_0
  obtain ⟨p1, r1, hp1, hw0, hf0, hr1⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp0) hp0 hsave (by decide) (save13_addr 0 hx5_0 (by decide))
  obtain ⟨p2, r2, hp2, hw1, hf1, hr2⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by decide) hp1) hp1 hsave (by decide) (save13_addr 1 ((hr1 .x5).trans hx5_0) (by decide))
  obtain ⟨p3, r3, hp3, hw2, hf2, hr3⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by decide) hp2) hp2 hsave (by decide) (save13_addr 2 ((hr2 .x5).trans ((hr1 .x5).trans hx5_0)) (by decide))
  obtain ⟨p4, r4, hp4, hw3, hf3, hr4⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by decide) hp3) hp3 hsave (by decide) (save13_addr 3 ((hr3 .x5).trans ((hr2 .x5).trans ((hr1 .x5).trans hx5_0))) (by decide))
  obtain ⟨p5, r5, hp5, hw4, hf4, hr5⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hp4) hp4 hsave (by decide) (save13_addr 4 ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans ((hr1 .x5).trans hx5_0)))) (by decide))
  obtain ⟨p6, r6, hp6, hw5, hf5, hr6⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 6) (by decide) hp5) hp5 hsave (by decide) (save13_addr 5 ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans ((hr1 .x5).trans hx5_0))))) (by decide))
  obtain ⟨p7, r7, hp7, hw6, hf6, hr7⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 7) (by decide) hp6) hp6 hsave (by decide) (save13_addr 6 ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans ((hr1 .x5).trans hx5_0)))))) (by decide))
  obtain ⟨p8, r8, hp8, hw7, hf7, hr8⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 8) (by decide) hp7) hp7 hsave (by decide) (save13_addr 7 ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans ((hr1 .x5).trans hx5_0))))))) (by decide))
  obtain ⟨p9, r9, hp9, hw8, hf8, hr9⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 9) (by decide) hp8) hp8 hsave (by decide) (save13_addr 8 ((hr8 .x5).trans ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans ((hr1 .x5).trans hx5_0)))))))) (by decide))
  obtain ⟨p10, r10, hp10, hw9, hf9, hr10⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 10) (by decide) hp9) hp9 hsave (by decide) (save13_addr 9 ((hr9 .x5).trans ((hr8 .x5).trans ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans ((hr1 .x5).trans hx5_0))))))))) (by decide))
  obtain ⟨p11, r11, hp11, hw10, hf10, hr11⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 11) (by decide) hp10) hp10 hsave (by decide) (save13_addr 10 ((hr10 .x5).trans ((hr9 .x5).trans ((hr8 .x5).trans ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans ((hr1 .x5).trans hx5_0)))))))))) (by decide))
  obtain ⟨p12, r12, hp12, hw11, hf11, hr12⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 12) (by decide) hp11) hp11 hsave (by decide) (save13_addr 11 ((hr11 .x5).trans ((hr10 .x5).trans ((hr9 .x5).trans ((hr8 .x5).trans ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans ((hr1 .x5).trans hx5_0))))))))))) (by decide))
  obtain ⟨p13, r13, hp13, hw12, hf12, hr13⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 13) (by decide) hp12) hp12 hsave (by decide) (save13_addr 12 ((hr12 .x5).trans ((hr11 .x5).trans ((hr10 .x5).trans ((hr9 .x5).trans ((hr8 .x5).trans ((hr7 .x5).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans ((hr1 .x5).trans hx5_0)))))))))))) (by decide))
  have hr_p13 : ∀ r, p13.getReg r = p0.getReg r := fun r =>
    (hr13 r).trans ((hr12 r).trans ((hr11 r).trans ((hr10 r).trans ((hr9 r).trans ((hr8 r).trans ((hr7 r).trans
      ((hr6 r).trans ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r))))))))))))
  have hltS := hsave.lt_pow64
  have hmem13 : MemOnlyIn s0 p13 m.scratch_ptr (m.scratch_ptr + 104) := fun a ha hd => by
    rw [hf12 a ha (by omega), hf11 a ha (by omega), hf10 a ha (by omega), hf9 a ha (by omega),
        hf8 a ha (by omega), hf7 a ha (by omega), hf6 a ha (by omega), hf5 a ha (by omega),
        hf4 a ha (by omega), hf3 a ha (by omega), hf2 a ha (by omega), hf1 a ha (by omega),
        hf0 a ha (by omega)]
    unfold rdW MachineState.getMem; rw [hm0]
  have hdesc13 : ∀ idx, idx < 6 → rdW p13 (m.desc_ptr + 8 * idx) = rdW s0 (m.desc_ptr + 8 * idx) := fun idx hidx =>
    hmem13 (m.desc_ptr + 8 * idx) (by have := hdesc.lt_pow64; omega)
      (by have := ctx.hm.hd_S; unfold DisjointBuf WtuCfg.scratchWords at this; rcases this with h | h <;> [left; right] <;> omega)
  have hx10_13 : p13.getReg .x10 = BitVec.ofNat 64 m.desc_ptr := (hr_p13 .x10).trans ((hr0 .x10 (by decide)).trans hx10)
  obtain ⟨q1, rq1, hq1, hmq1, hx8_q1, hrq1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 14) (by decide) hp13) hp13 (by decide)
  obtain ⟨q2, rq2, hq2, hmq2, hx20_q2, hrq2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 15) (by decide) hq1) hq1 hdesc (by decide) (desc6_addr 0 ((hrq1 .x10 (by decide)).trans hx10_13) (by decide)) (by decide)
  obtain ⟨q3, rq3, hq3, hmq3, hx21_q3, hrq3⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 16) (by decide) hq2) hq2 hdesc (by decide) (desc6_addr 1 ((hrq2 .x10 (by decide)).trans ((hrq1 .x10 (by decide)).trans hx10_13)) (by decide)) (by decide)
  obtain ⟨q4, rq4, hq4, hmq4, hx22_q4, hrq4⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 17) (by decide) hq3) hq3 (by decide) (by rw [hx21_q3, show rdW q2 _ = rdW p13 _ by unfold rdW MachineState.getMem; rw [hmq2, hmq1], hdesc13 1 (by decide), ctx.hdesc.2.1]) (by decide)
  obtain ⟨q5, rq5, hq5, hmq5, hx9_q5, hrq5⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 18) (by decide) hq4) hq4 hdesc (by decide) (desc6_addr 2 ((hrq4 .x10 (by decide)).trans ((hrq3 .x10 (by decide)).trans ((hrq2 .x10 (by decide)).trans ((hrq1 .x10 (by decide)).trans hx10_13)))) (by decide)) (by decide)
  obtain ⟨q6, rq6, hq6, hmq6, hx18_q6, hrq6⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 19) (by decide) hq5) hq5 hdesc (by decide) (desc6_addr 3 ((hrq5 .x10 (by decide)).trans ((hrq4 .x10 (by decide)).trans ((hrq3 .x10 (by decide)).trans ((hrq2 .x10 (by decide)).trans ((hrq1 .x10 (by decide)).trans hx10_13))))) (by decide)) (by decide)
  obtain ⟨q7, rq7, hq7, hmq7, hx19_q7, hrq7⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 20) (by decide) hq6) hq6 hdesc (by decide) (desc6_addr 4 ((hrq6 .x10 (by decide)).trans ((hrq5 .x10 (by decide)).trans ((hrq4 .x10 (by decide)).trans ((hrq3 .x10 (by decide)).trans ((hrq2 .x10 (by decide)).trans ((hrq1 .x10 (by decide)).trans hx10_13)))))) (by decide)) (by decide)
  have hx8_q7 : q7.getReg .x8 = BitVec.ofNat 64 m.scratch_ptr :=
    (hrq7 .x8 (by decide)).trans ((hrq6 .x8 (by decide)).trans ((hrq5 .x8 (by decide)).trans ((hrq4 .x8 (by decide)).trans
      ((hrq3 .x8 (by decide)).trans ((hrq2 .x8 (by decide)).trans (hx8_q1.trans ((hr_p13 .x5).trans hx5_0)))))))
  obtain ⟨q8, rq8, hq8, hmq8, hx27_q8, hrq8⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 21) (by decide) hq7) hq7 (by decide) hx8_q7 (by decide)
  obtain ⟨q9, rq9, hq9, hmq9, hx23_q9, hrq9⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 22) (by decide) hq8) hq8 (by decide)
  obtain ⟨q10, rq10, hq10, hmq10, hx24_q10, hrq10⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 23) (by decide) hq9) hq9 (by decide)
  rw [sext12_zero] at hx23_q9 hx24_q10
  have hmq10_13 : q10.mem = p13.mem := hmq10.trans (hmq9.trans (hmq8.trans (hmq7.trans (hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans hmq1))))))))
  have r_p := (((((((((((((r0.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13)
  have r_q := (((((((((rq1.thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6).thenDo rq7).thenDo rq8).thenDo rq9).thenDo rq10)
  have hsave_q10 : rdW q10 (m.scratch_ptr + 0) = s0.getReg .x1 ∧ rdW q10 (m.scratch_ptr + 8) = s0.getReg .x8 ∧
      rdW q10 (m.scratch_ptr + 16) = s0.getReg .x9 ∧ rdW q10 (m.scratch_ptr + 24) = s0.getReg .x18 ∧
      rdW q10 (m.scratch_ptr + 32) = s0.getReg .x19 ∧ rdW q10 (m.scratch_ptr + 40) = s0.getReg .x20 ∧
      rdW q10 (m.scratch_ptr + 48) = s0.getReg .x21 ∧ rdW q10 (m.scratch_ptr + 56) = s0.getReg .x22 ∧
      rdW q10 (m.scratch_ptr + 64) = s0.getReg .x23 ∧ rdW q10 (m.scratch_ptr + 72) = s0.getReg .x24 ∧
      rdW q10 (m.scratch_ptr + 80) = s0.getReg .x25 ∧ rdW q10 (m.scratch_ptr + 88) = s0.getReg .x26 ∧
      rdW q10 (m.scratch_ptr + 96) = s0.getReg .x27 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show rdW q10 _ = rdW p13 _ by unfold rdW MachineState.getMem; rw [hmq10_13], hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), hf1 _ (by omega) (by omega), hw0]; exact hr0 .x1 (by decide)
    · rw [show rdW q10 _ = rdW p13 _ by unfold rdW MachineState.getMem; rw [hmq10_13], hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), hw1]; exact (hr1 .x8).trans (hr0 .x8 (by decide))
    · rw [show rdW q10 _ = rdW p13 _ by unfold rdW MachineState.getMem; rw [hmq10_13], hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hw2]; exact (hr2 .x9).trans ((hr1 .x9).trans (hr0 .x9 (by decide)))
    · rw [show rdW q10 _ = rdW p13 _ by unfold rdW MachineState.getMem; rw [hmq10_13], hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hw3]; exact (hr3 .x18).trans ((hr2 .x18).trans ((hr1 .x18).trans (hr0 .x18 (by decide))))
    · rw [show rdW q10 _ = rdW p13 _ by unfold rdW MachineState.getMem; rw [hmq10_13], hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega), hw4]; exact (hr4 .x19).trans ((hr3 .x19).trans ((hr2 .x19).trans ((hr1 .x19).trans (hr0 .x19 (by decide)))))
    · rw [show rdW q10 _ = rdW p13 _ by unfold rdW MachineState.getMem; rw [hmq10_13], hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hw5]; exact (hr5 .x20).trans ((hr4 .x20).trans ((hr3 .x20).trans ((hr2 .x20).trans ((hr1 .x20).trans (hr0 .x20 (by decide))))))
    · rw [show rdW q10 _ = rdW p13 _ by unfold rdW MachineState.getMem; rw [hmq10_13], hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hw6]; exact (hr6 .x21).trans ((hr5 .x21).trans ((hr4 .x21).trans ((hr3 .x21).trans ((hr2 .x21).trans ((hr1 .x21).trans (hr0 .x21 (by decide)))))))
    · rw [show rdW q10 _ = rdW p13 _ by unfold rdW MachineState.getMem; rw [hmq10_13], hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hw7]; exact (hr7 .x22).trans ((hr6 .x22).trans ((hr5 .x22).trans ((hr4 .x22).trans ((hr3 .x22).trans ((hr2 .x22).trans ((hr1 .x22).trans (hr0 .x22 (by decide))))))))
    · rw [show rdW q10 _ = rdW p13 _ by unfold rdW MachineState.getMem; rw [hmq10_13], hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hw8]; exact (hr8 .x23).trans ((hr7 .x23).trans ((hr6 .x23).trans ((hr5 .x23).trans ((hr4 .x23).trans ((hr3 .x23).trans ((hr2 .x23).trans ((hr1 .x23).trans (hr0 .x23 (by decide)))))))))
    · rw [show rdW q10 _ = rdW p13 _ by unfold rdW MachineState.getMem; rw [hmq10_13], hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hf10 _ (by omega) (by omega), hw9]; exact (hr9 .x24).trans ((hr8 .x24).trans ((hr7 .x24).trans ((hr6 .x24).trans ((hr5 .x24).trans ((hr4 .x24).trans ((hr3 .x24).trans ((hr2 .x24).trans ((hr1 .x24).trans (hr0 .x24 (by decide))))))))))
    · rw [show rdW q10 _ = rdW p13 _ by unfold rdW MachineState.getMem; rw [hmq10_13], hf12 _ (by omega) (by omega), hf11 _ (by omega) (by omega), hw10]; exact (hr10 .x25).trans ((hr9 .x25).trans ((hr8 .x25).trans ((hr7 .x25).trans ((hr6 .x25).trans ((hr5 .x25).trans ((hr4 .x25).trans ((hr3 .x25).trans ((hr2 .x25).trans ((hr1 .x25).trans (hr0 .x25 (by decide)))))))))))
    · rw [show rdW q10 _ = rdW p13 _ by unfold rdW MachineState.getMem; rw [hmq10_13], hf12 _ (by omega) (by omega), hw11]; exact (hr11 .x26).trans ((hr10 .x26).trans ((hr9 .x26).trans ((hr8 .x26).trans ((hr7 .x26).trans ((hr6 .x26).trans ((hr5 .x26).trans ((hr4 .x26).trans ((hr3 .x26).trans ((hr2 .x26).trans ((hr1 .x26).trans (hr0 .x26 (by decide))))))))))))
    · rw [show rdW q10 _ = rdW p13 _ by unfold rdW MachineState.getMem; rw [hmq10_13], hw12]; exact (hr12 .x27).trans ((hr11 .x27).trans ((hr10 .x27).trans ((hr9 .x27).trans ((hr8 .x27).trans ((hr7 .x27).trans ((hr6 .x27).trans ((hr5 .x27).trans ((hr4 .x27).trans ((hr3 .x27).trans ((hr2 .x27).trans ((hr1 .x27).trans (hr0 .x27 (by decide)))))))))))))
  refine ⟨q10, (GuardedRunsLe.of_exact (r_p.thenDo r_q)).mono (by omega) (by omega),
    by rw [hq10], ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsave_q10⟩,
    (hrq10 .x23 (by decide)).trans hx23_q9, hx24_q10⟩
  · exact (hrq10 .x8 (by decide)).trans ((hrq9 .x8 (by decide)).trans ((hrq8 .x8 (by decide)).trans hx8_q7))
  · rw [hrq10 .x9 (by decide), hrq9 .x9 (by decide), hrq8 .x9 (by decide), hrq7 .x9 (by decide), hrq6 .x9 (by decide),
        hx9_q5, show rdW q4 _ = rdW p13 _ by unfold rdW MachineState.getMem; rw [hmq4, hmq3, hmq2, hmq1],
        hdesc13 2 (by decide), ctx.hdesc.2.2.1]
  · rw [hrq10 .x18 (by decide), hrq9 .x18 (by decide), hrq8 .x18 (by decide), hrq7 .x18 (by decide),
        hx18_q6, show rdW q5 _ = rdW p13 _ by unfold rdW MachineState.getMem; rw [hmq5, hmq4, hmq3, hmq2, hmq1],
        hdesc13 3 (by decide), ctx.hdesc.2.2.2.1]
  · rw [hrq10 .x19 (by decide), hrq9 .x19 (by decide), hrq8 .x19 (by decide),
        hx19_q7, show rdW q6 _ = rdW p13 _ by unfold rdW MachineState.getMem; rw [hmq6, hmq5, hmq4, hmq3, hmq2, hmq1],
        hdesc13 4 (by decide), ctx.hdesc.2.2.2.2.1]
  · rw [hrq10 .x20 (by decide), hrq9 .x20 (by decide), hrq8 .x20 (by decide), hrq7 .x20 (by decide), hrq6 .x20 (by decide),
        hrq5 .x20 (by decide), hrq4 .x20 (by decide), hrq3 .x20 (by decide),
        hx20_q2, show rdW q1 _ = rdW p13 _ by unfold rdW MachineState.getMem; rw [hmq1],
        hdesc13 0 (by decide), ctx.hdesc.1]
  · rw [hrq10 .x21 (by decide), hrq9 .x21 (by decide), hrq8 .x21 (by decide), hrq7 .x21 (by decide), hrq6 .x21 (by decide),
        hrq5 .x21 (by decide), hrq4 .x21 (by decide),
        hx21_q3, show rdW q2 _ = rdW p13 _ by unfold rdW MachineState.getMem; rw [hmq2, hmq1],
        hdesc13 1 (by decide), ctx.hdesc.2.1]
  · exact (hrq10 .x22 (by decide)).trans ((hrq9 .x22 (by decide)).trans ((hrq8 .x22 (by decide)).trans
      ((hrq7 .x22 (by decide)).trans ((hrq6 .x22 (by decide)).trans ((hrq5 .x22 (by decide)).trans hx22_q4)))))
  · exact (hrq10 .x27 (by decide)).trans ((hrq9 .x27 (by decide)).trans hx27_q8)
  · exact (MemExcept.of_memOnlyIn hmem13 fun a h1 h2 => Or.inr (Or.inr ⟨h1, by unfold WtuCfg.scratchWords; omega⟩)).trans
      (MemExcept.of_mem_eq hmq10_13 _)

theorem dualWtu_epilogue {regions image base c m s0 st ret}
    (ctx : WtuCtx regions image base c m s0) (inv : WtuInv c m s0 st)
    (hret : 0x1000 + 4 * ret < 2 ^ 64) (hra : s0.getReg .x1 = pcAt ret)
    (hpc : st.pc = pcAt (base + 106)) :
    ∃ sf : State, GuardedRunsLe regions image st sf 14 14 ∧
      sf.pc = pcAt ret ∧ sf.mem = st.mem ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) := by
  have hsl := ctx.sl_epi; have hsave := ctx.hm.regSave_buf.toRead; have hs := inv.hsave
  have hpc0 : st.pc = pcAt (base + 106 + 0) := hpc
  obtain ⟨e1, r1, hp1, hm1, hx1_1, hr1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 hsave (by decide) (save13_addr 0 inv.hs0 (by decide)) (by decide)
  obtain ⟨e2, r2, hp2, hm2, hx9_2, hr2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 hsave (by decide) (save13_addr 2 ((hr1 .x8 (by decide)).trans inv.hs0) (by decide)) (by decide)
  obtain ⟨e3, r3, hp3, hm3, hx18_3, hr3⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 hsave (by decide) (save13_addr 3 ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans inv.hs0)) (by decide)) (by decide)
  obtain ⟨e4, r4, hp4, hm4, hx19_4, hr4⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by decide) hp3) hp3 hsave (by decide) (save13_addr 4 ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans inv.hs0))) (by decide)) (by decide)
  obtain ⟨e5, r5, hp5, hm5, hx20_5, hr5⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by decide) hp4) hp4 hsave (by decide) (save13_addr 5 ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans inv.hs0)))) (by decide)) (by decide)
  obtain ⟨e6, r6, hp6, hm6, hx21_6, hr6⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hp5) hp5 hsave (by decide) (save13_addr 6 ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans inv.hs0))))) (by decide)) (by decide)
  obtain ⟨e7, r7, hp7, hm7, hx22_7, hr7⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 6) (by decide) hp6) hp6 hsave (by decide) (save13_addr 7 ((hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans inv.hs0)))))) (by decide)) (by decide)
  obtain ⟨e8, r8, hp8, hm8, hx23_8, hr8⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 7) (by decide) hp7) hp7 hsave (by decide) (save13_addr 8 ((hr7 .x8 (by decide)).trans ((hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans inv.hs0))))))) (by decide)) (by decide)
  obtain ⟨e9, r9, hp9, hm9, hx24_9, hr9⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 8) (by decide) hp8) hp8 hsave (by decide) (save13_addr 9 ((hr8 .x8 (by decide)).trans ((hr7 .x8 (by decide)).trans ((hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans inv.hs0)))))))) (by decide)) (by decide)
  obtain ⟨e10, r10, hp10, hm10, hx25_10, hr10⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 9) (by decide) hp9) hp9 hsave (by decide) (save13_addr 10 ((hr9 .x8 (by decide)).trans ((hr8 .x8 (by decide)).trans ((hr7 .x8 (by decide)).trans ((hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans inv.hs0))))))))) (by decide)) (by decide)
  obtain ⟨e11, r11, hp11, hm11, hx26_11, hr11⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 10) (by decide) hp10) hp10 hsave (by decide) (save13_addr 11 ((hr10 .x8 (by decide)).trans ((hr9 .x8 (by decide)).trans ((hr8 .x8 (by decide)).trans ((hr7 .x8 (by decide)).trans ((hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans inv.hs0)))))))))) (by decide)) (by decide)
  obtain ⟨e12, r12, hp12, hm12, hx27_12, hr12⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 11) (by decide) hp11) hp11 hsave (by decide) (save13_addr 12 ((hr11 .x8 (by decide)).trans ((hr10 .x8 (by decide)).trans ((hr9 .x8 (by decide)).trans ((hr8 .x8 (by decide)).trans ((hr7 .x8 (by decide)).trans ((hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans inv.hs0))))))))))) (by decide)) (by decide)
  obtain ⟨e13, r13, hp13, hm13, hx8_13, hr13⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 12) (by decide) hp12) hp12 hsave (by decide) (save13_addr 1 ((hr12 .x8 (by decide)).trans ((hr11 .x8 (by decide)).trans ((hr10 .x8 (by decide)).trans ((hr9 .x8 (by decide)).trans ((hr8 .x8 (by decide)).trans ((hr7 .x8 (by decide)).trans ((hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans inv.hs0)))))))))))) (by decide)) (by decide)
  have hx1_13 : e13.getReg .x1 = s0.getReg .x1 :=
    (hr13 .x1 (by decide)).trans ((hr12 .x1 (by decide)).trans ((hr11 .x1 (by decide)).trans ((hr10 .x1 (by decide)).trans
      ((hr9 .x1 (by decide)).trans ((hr8 .x1 (by decide)).trans ((hr7 .x1 (by decide)).trans ((hr6 .x1 (by decide)).trans
        ((hr5 .x1 (by decide)).trans ((hr4 .x1 (by decide)).trans ((hr3 .x1 (by decide)).trans ((hr2 .x1 (by decide)).trans (hx1_1.trans hs.1))))))))))))
  obtain ⟨e14, r14, hp14, hm14, hr14⟩ := step_ret_ex (regions := regions) (fetch_of_slice hsl (k := 13) (by decide) hp13) hp13 (hx1_13.trans hra) hret
  have hrun := ((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14
  refine ⟨e14, (GuardedRunsLe.of_exact hrun).mono (by omega) (by omega), hp14,
    hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))))))), fun r hr => ?_⟩
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hr14 .x1).trans hx1_13
  · rw [hr14 .x8, hx8_13]; unfold rdW MachineState.getMem at hs ⊢; rw [hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hs.2.1
  · rw [hr14 .x9, hr13 .x9 (by decide), hr12 .x9 (by decide), hr11 .x9 (by decide), hr10 .x9 (by decide), hr9 .x9 (by decide), hr8 .x9 (by decide), hr7 .x9 (by decide), hr6 .x9 (by decide), hr5 .x9 (by decide), hr4 .x9 (by decide), hr3 .x9 (by decide), hx9_2]; unfold rdW MachineState.getMem at hs ⊢; rw [hm1]; exact hs.2.2.1
  · rw [hr14 .x18, hr13 .x18 (by decide), hr12 .x18 (by decide), hr11 .x18 (by decide), hr10 .x18 (by decide), hr9 .x18 (by decide), hr8 .x18 (by decide), hr7 .x18 (by decide), hr6 .x18 (by decide), hr5 .x18 (by decide), hr4 .x18 (by decide), hx18_3]; unfold rdW MachineState.getMem at hs ⊢; rw [hm2, hm1]; exact hs.2.2.2.1
  · rw [hr14 .x19, hr13 .x19 (by decide), hr12 .x19 (by decide), hr11 .x19 (by decide), hr10 .x19 (by decide), hr9 .x19 (by decide), hr8 .x19 (by decide), hr7 .x19 (by decide), hr6 .x19 (by decide), hr5 .x19 (by decide), hx19_4]; unfold rdW MachineState.getMem at hs ⊢; rw [hm3, hm2, hm1]; exact hs.2.2.2.2.1
  · rw [hr14 .x20, hr13 .x20 (by decide), hr12 .x20 (by decide), hr11 .x20 (by decide), hr10 .x20 (by decide), hr9 .x20 (by decide), hr8 .x20 (by decide), hr7 .x20 (by decide), hr6 .x20 (by decide), hx20_5]; unfold rdW MachineState.getMem at hs ⊢; rw [hm4, hm3, hm2, hm1]; exact hs.2.2.2.2.2.1
  · rw [hr14 .x21, hr13 .x21 (by decide), hr12 .x21 (by decide), hr11 .x21 (by decide), hr10 .x21 (by decide), hr9 .x21 (by decide), hr8 .x21 (by decide), hr7 .x21 (by decide), hx21_6]; unfold rdW MachineState.getMem at hs ⊢; rw [hm5, hm4, hm3, hm2, hm1]; exact hs.2.2.2.2.2.2.1
  · rw [hr14 .x22, hr13 .x22 (by decide), hr12 .x22 (by decide), hr11 .x22 (by decide), hr10 .x22 (by decide), hr9 .x22 (by decide), hr8 .x22 (by decide), hx22_7]; unfold rdW MachineState.getMem at hs ⊢; rw [hm6, hm5, hm4, hm3, hm2, hm1]; exact hs.2.2.2.2.2.2.2.1
  · rw [hr14 .x23, hr13 .x23 (by decide), hr12 .x23 (by decide), hr11 .x23 (by decide), hr10 .x23 (by decide), hr9 .x23 (by decide), hx23_8]; unfold rdW MachineState.getMem at hs ⊢; rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hs.2.2.2.2.2.2.2.2.1
  · rw [hr14 .x24, hr13 .x24 (by decide), hr12 .x24 (by decide), hr11 .x24 (by decide), hr10 .x24 (by decide), hx24_9]; unfold rdW MachineState.getMem at hs ⊢; rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hs.2.2.2.2.2.2.2.2.2.1
  · rw [hr14 .x25, hr13 .x25 (by decide), hr12 .x25 (by decide), hr11 .x25 (by decide), hx25_10]; unfold rdW MachineState.getMem at hs ⊢; rw [hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hs.2.2.2.2.2.2.2.2.2.2.1
  · rw [hr14 .x26, hr13 .x26 (by decide), hr12 .x26 (by decide), hx26_11]; unfold rdW MachineState.getMem at hs ⊢; rw [hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hs.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hr14 .x27, hr13 .x27 (by decide), hx27_12]; unfold rdW MachineState.getMem at hs ⊢; rw [hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hs.2.2.2.2.2.2.2.2.2.2.2.2

end Compressor.Dual
