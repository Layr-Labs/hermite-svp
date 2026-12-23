import Submission.W4.W4PrepMath
import Submission.W4Math.W4BabaiSoundness
import Submission.W4Math.W4RandBkzBridge

/-!
# Wave-4 Babai Nearest-Plane Subroutine & Vector Reconstruction (`Submission/W4/W4ExecutionBabaiRec.lean`)

Verified RV64IM execution of:
1. `sub_babai_at` (`IDX_W4_BABAI_SUB → return`, for `slot ∈ {0, 1}`):
   Unpacks `m*` seed coordinates from `w4QueryBuf[5..10]`, runs top-down fixed-precision Babai
   nearest-plane rounding using `w4MuTilde`, stores integer coefficients `u_i = babaiU` into
   `w4U1[i]` (`slot = 0`) or `w4U2[i]` (`slot = 1`), and packs the exact `B`-bit cell key
   `packKey5 (babaiCell ...)` into `w4QueryBuf[0..4]`.
2. `blkW4_reconstruct_at` (`IDX_W4_RECONSTRUCT → IDX_W4_DONE_EXIT`):
   If `hit_flag = 0`, exits with `b_0`; if `hit_flag = 1` with valid collision `(seed₁, seed₂)`,
   recomputes `u₁` (`slot = 0`) and `u₂` (`slot = 1`), forms `du = u₁ - u₂ ≠ 0`, reconstructs
   `v = ∑ du_j b_j` in `Kind.activeBasis[0..k-1]` and `‖v‖²` in `Kind.wide[0]`, overwrites
   `Kind.basis[0..k-1]` iff `‖v‖² < ‖b_0‖²`, and delivers `W4OutputReady` with exact
   non-zero lattice membership and Gram-Schmidt norm bound!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace HermiteSVP.W4.BabaiMath

open scoped BigOperators
open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll WordArithmetic StraightExecution ControlLoop64 CellLayout64 CellHeap64
  CellControl64 Digit32 Digit32Cell Digit32MemorySplice SignedMemory LimbMemory
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.DualSvp HermiteSVP.Bkz.Layout
  HermiteSVP.Bkz.W3Layout HermiteSVP.Bkz.Program HermiteSVP.Bkz.Primitives
  HermiteSVP.Bkz.LiveState HermiteSVP.Bkz.W3LiveState HermiteSVP.Bkz.W3Macros
  HermiteSVP.Bkz.W3ControlBlocks HermiteSVP.Bkz.W2GlobalCoroutine HermiteSVP.Bkz.W3Coroutine
  HermiteSVP.Bkz.SlideDualBridge HermiteSVP.Bkz.W3MathBridge
open HermiteSVP.W4.Encode HermiteSVP.W4.Layout HermiteSVP.W4.Transport
  HermiteSVP.W4.Primitives HermiteSVP.W4.Program HermiteSVP.W4.Macros
  HermiteSVP.W4.Leaves HermiteSVP.W4.ExecutionSlideCall HermiteSVP.W4.SlideMath
  HermiteSVP.W4.ExecutionSlide HermiteSVP.W4.ExecutionEscape HermiteSVP.W4.ExecutionPrep
  HermiteSVP.W4.Log2DrawMath HermiteSVP.W4.BabaiSoundness HermiteSVP.W4.RandBkzBridge

/-! ## Section 1: Parameters, `W4OutputReady`, Cycle Caps, & Seed/Key Codec -/

/-- Valid Wave-4 Babai + Reconstruction configuration bounds. -/
structure W4BabaiParams (w4 : W4Config) (esc : W4EscParams) : Prop where
  prep          : W4PrepParams w4 esc
  hbBits_le_mu  : w4.bBits ≤ 32 * w4.wMuDigits
  hwWorkCap_ge  : 36 + w4.wMuDigits ≤ w4.w4WorkCap

/-- Exact precondition at `IDX_W4_DONE_EXIT` to drive `CellOuter64.output_success_at` cleanly! -/
structure W4OutputReady {maxDim S a b p k : Nat} (w4 : W4Config) (esc : W4EscParams)
    (basis : Basis k) (s : State) (w : Fin k → Int) : Prop where
  reg29    : s.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b)
  reg30    : s.getReg .x30 = BitVec.ofNat 64 k
  slotDest : s.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k)
  slotDim  : s.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k
  baseView : ∃ bc : Cell → Int,
    CellHeap64.Realizes s (bkzHeap p k a b) bc ∧
    ∀ c : Fin k, bc (CellStaging64.basis 0 c.val) = w c

/-- Any `W4CoreInv` state immediately satisfies `W4OutputReady` for row `0` of `bMat`. -/
theorem W4CoreInv.toOutputReady {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    {basis : Basis k} {bMat : Hex.Matrix Int k k} {s : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hk1 : 1 ≤ k)
    (core : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words) :
    W4OutputReady (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis s
      (fun c => (bMat.row ⟨0, hk1⟩)[c]) := by
  obtain ⟨sState, hb, _, _, hnv⟩ := core.w3.nativeState
  refine ⟨core.w3.reg29, core.w3.reg30, core.w3.slotDest, core.w3.slotDim,
    fun c => cells (.base c), core.realizes.w3.bkz.toBase, fun c => ?_⟩
  have h1 := hnv.basis ⟨0, hk1⟩ c
  rw [hb] at h1
  exact h1

/-- Cycle cap for one call to `BABAI_SUB` (`IDX_W4_BABAI_SUB → return`). -/
def w4BabaiCap (w4 : W4Config) (maxDim : Nat) : Nat :=
  let w := w4.wMuDigits
  maxDim * (maxDim * (14 * 32 * w + 70 * (34 + w) + 300) + 200 * (34 + w) + 40 * w4.eBits + 55 * w4.bBits + 2000) + 500

/-- Cycle cap for `blkW4_reconstruct_at` (`IDX_W4_RECONSTRUCT → IDX_W4_DONE_EXIT`). -/
def w4ReconstructCap (w4 : W4Config) (maxDim : Nat) : Nat :=
  2 * w4BabaiCap w4 maxDim + maxDim * maxDim * 25000 + maxDim * 2500000 + 5000

/-- Single bit at position `pos` of a 6-word (`384`-bit) seed. -/
def seedBit (seed : Fin 6 → Word) (pos : Nat) : Nat :=
  if h : pos / 64 < 6 then ((seed ⟨pos / 64, h⟩).toNat >>> (pos % 64)) &&& 1 else 0

/-- A 6-word seed is masked to `eBits` iff every word equals itself masked by `seedWordMask eBits w`. -/
def seedMasked (eBits : Nat) (seed : Fin 6 → Word) : Prop :=
  ∀ w : Fin 6, seed w &&& BitVec.ofNat 64 (seedWordMask eBits w.val) = seed w

/-- Start bit offset of coordinate `i` in `seed` (unpacked top-down from `m - 1` down to `0`). -/
def seedStart {m : Nat} (eAlloc : Fin m → Nat) (i : Nat) : Nat :=
  ∑ j : Fin m, if i < j.val then eAlloc j else 0

/-- Start bit offset of coordinate `i` in the 5-word cell key (packed top-down from `m - 1` down to `0`). -/
def packStart {m : Nat} (pAlloc : Fin m → Nat) (i : Nat) : Nat :=
  ∑ j : Fin m, if i < j.val then pAlloc j else 0

/-- Unpacked non-negative integer `zRaw i ∈ [0, 2^(eAlloc i))` extracted from `seed`. -/
def unpackZRaw {m : Nat} (eAlloc : Fin m → Nat) (seed : Fin 6 → Word) (i : Fin m) : Nat :=
  ∑ b ∈ Finset.range (eAlloc i), seedBit seed (seedStart eAlloc i.val + b) * 2 ^ b

/-- Scaled Babai target integer `z_scaled i = zRaw i * 2^(pAlloc i)` matching `W4BabaiSoundness.babaiU`. -/
def unpackZScaled {m : Nat} (pAlloc eAlloc : Fin m → Nat) (seed : Fin 6 → Word) (i : Fin m) : Int :=
  (unpackZRaw eAlloc seed i : Int) * (2 : Int) ^ (pAlloc i)

/-- Bit `pos` of the 5-word packed Babai cell key (`pos ∈ [0, ∑ pAlloc)`). -/
def packKeyBit {m : Nat} (pAlloc cell : Fin m → Nat) (pos : Nat) : Nat :=
  ∑ i : Fin m,
    if packStart pAlloc i.val ≤ pos ∧ pos < packStart pAlloc i.val + pAlloc i then
      ((cell i) >>> (pAlloc i - 1 - (pos - packStart pAlloc i.val))) &&& 1
    else 0

/-- 5-word packed Babai cell key (`w4QueryBuf[0..4]`). -/
def packKey5 {m : Nat} (pAlloc cell : Fin m → Nat) : Fin 5 → Word :=
  fun w => BitVec.ofNat 64 (∑ b ∈ Finset.range 64, packKeyBit pAlloc cell (64 * w.val + b) * 2 ^ b)

/-- 320-bit unsigned integer value of a 5-word key (matches word-4-down-to-word-0 lexicographic order). -/
def key5ToNat (k : Fin 5 → Word) : Nat :=
  ∑ w : Fin 5, (k w).toNat * 2 ^ (64 * w.val)

/-- Real fixed-point Gram-Schmidt matrix `μTilde j i = muInt j i / 2^(32 * wMuDigits)`. -/
noncomputable def muTildeReal {m : Nat} (wMuDigits : Nat) (muInt : Fin m → Fin m → Int) : Fin m → Fin m → ℝ :=
  fun j i => (muInt j i : ℝ) / (2 : ℝ) ^ (32 * wMuDigits)

/-- Exact Babai 5-word cell key as a function of a 6-word seed. -/
noncomputable def babaiSeedKey5 {m : Nat} (wMuDigits : Nat)
    (pAlloc eAlloc : Fin m → Nat) (muInt : Fin m → Fin m → Int) (seed : Fin 6 → Word) : Fin 5 → Word :=
  packKey5 pAlloc (babaiCell pAlloc (muTildeReal wMuDigits muInt) (unpackZScaled pAlloc eAlloc seed))

/-- Exact Babai `Nat` key (`< 2 ^ bBits`) for `W4BirthdayVCVio` & `W4RandBkzBridge`. -/
noncomputable def babaiSeedKeyNat {m : Nat} (wMuDigits : Nat)
    (pAlloc eAlloc : Fin m → Nat) (muInt : Fin m → Fin m → Int) (seed : Fin 6 → Word) : Nat :=
  key5ToNat (babaiSeedKey5 wMuDigits pAlloc eAlloc muInt seed)

/-! ## Section 2: Pure Seed/Key Injectivity, `Digit32` Shift/Length, & Gram-Schmidt Norm Lemmas -/

theorem seedBit_le_one (seed : Fin 6 → Word) (pos : Nat) : seedBit seed pos ≤ 1 := by
  unfold seedBit; split_ifs
  · exact Nat.and_le_right
  · omega

theorem nat_and_one_eq_mod2 (n : Nat) : (n &&& 1) = n % 2 := by
  rw [show (1 : Nat) = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, pow_one]

theorem nat_sum_bits_lt {n : Nat} (f : Nat → Nat) (hf : ∀ b < n, f b ≤ 1) :
    (∑ b ∈ Finset.range n, f b * 2 ^ b) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih (fun b hb => hf b (by omega))
    have h2 := hf n (Nat.lt_succ_self n)
    have h3 : f n * 2 ^ n ≤ 2 ^ n := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h0 | h1'
      · simp [h0]
      · simp [h1']
    omega

theorem nat_sum_bits_testBit {n : Nat} (f : Nat → Nat) (hf : ∀ b < n, f b ≤ 1) (k : Nat) :
    ((∑ b ∈ Finset.range n, f b * 2 ^ b) >>> k) &&& 1 = if k < n then f k else 0 := by
  rw [nat_and_one_eq_mod2, Nat.shiftRight_eq_div_pow]
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hlt : (∑ b ∈ Finset.range n, f b * 2 ^ b) < 2 ^ n := nat_sum_bits_lt (n := n) f (fun b hb => hf b (by omega))
    have hfn := hf n (Nat.lt_succ_self n)
    by_cases hkn : k < n
    · rw [ite_eq_left (by omega : k < n + 1)]
      have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← Nat.pow_add]; congr 1; omega
      have h2 : 2 ∣ 2 ^ (n - k) := dvd_pow_self 2 (by omega)
      have hdiv : (∑ b ∈ Finset.range n, f b * 2 ^ b + f n * 2 ^ n) / 2 ^ k =
          (∑ b ∈ Finset.range n, f b * 2 ^ b) / 2 ^ k + f n * 2 ^ (n - k) := by
        rw [hpow, show f n * (2 ^ k * 2 ^ (n - k)) = (f n * 2 ^ (n - k)) * 2 ^ k by ring,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
      rw [hdiv, Nat.add_mod]
      have hm0 : (f n * 2 ^ (n - k)) % 2 = 0 := by
        rcases h2 with ⟨c, hc⟩
        rw [hc, show f n * (2 * c) = 2 * (f n * c) by ring, Nat.mul_mod_right]
      rw [hm0, Nat.add_zero, Nat.mod_mod]
      have hih := ih (fun b hb => hf b (by omega)) k
      rwa [ite_eq_left hkn] at hih
    · by_cases heq : k = n
      · subst heq
        rw [ite_eq_left (Nat.lt_succ_self k)]
        rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlt, Nat.zero_add]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hfn with h0 | h1'
        · simp [h0]
        · simp [h1']
      · rw [ite_eq_right (by omega : ¬ k < n + 1)]
        have hlt2 : ∑ b ∈ Finset.range n, f b * 2 ^ b + f n * 2 ^ n < 2 ^ k := by
          have h1 : ∑ b ∈ Finset.range n, f b * 2 ^ b + f n * 2 ^ n < 2 ^ (n + 1) := by
            have := nat_sum_bits_lt (n := n + 1) f hf; rwa [Finset.sum_range_succ] at this
          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.div_eq_of_lt hlt2]

theorem nat_eq_sum_bits {n x : Nat} (hx : x < 2 ^ n) :
    x = ∑ b ∈ Finset.range n, ((x >>> b) &&& 1) * 2 ^ b := by
  induction n generalizing x with
  | zero => simp at hx ⊢; omega
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hdiv : x / 2 ^ n ≤ 1 := by
      have hlt2 : x / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by rwa [pow_succ] at hx)
      omega
    have hmod : x % 2 ^ n < 2 ^ n := Nat.mod_lt x (Nat.two_pow_pos n)
    have hih := ih hmod
    have htop : ((x >>> n) &&& 1) = x / 2 ^ n := by
      rw [nat_and_one_eq_mod2, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
    have hlo : ∀ b ∈ Finset.range n, ((x >>> b) &&& 1) * 2 ^ b = (((x % 2 ^ n) >>> b) &&& 1) * 2 ^ b := by
      intro b hb
      have hbn : b < n := Finset.mem_range.mp hb
      congr 1; rw [nat_and_one_eq_mod2, nat_and_one_eq_mod2, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ n = 2 ^ b * 2 ^ (n - b) := by rw [← Nat.pow_add]; congr 1; omega
      have h2 : 2 ∣ 2 ^ (n - b) := dvd_pow_self 2 (by omega)
      have hxsplit : x = x % 2 ^ n + (x / 2 ^ n) * 2 ^ n := (Nat.mod_add_div x (2 ^ n)).symm.trans (by ring)
      conv_lhs => rw [hxsplit, hpow,
        show (x / (2 ^ b * 2 ^ (n - b))) * (2 ^ b * 2 ^ (n - b)) = ((x / (2 ^ b * 2 ^ (n - b))) * 2 ^ (n - b)) * 2 ^ b by ring,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos b)]
      rw [Nat.add_mod]
      have hm0 : ((x / (2 ^ b * 2 ^ (n - b))) * 2 ^ (n - b)) % 2 = 0 := by
        rcases h2 with ⟨c, hc⟩
        rw [hc, show (x / (2 ^ b * (2 * c))) * (2 * c) = 2 * ((x / (2 ^ b * (2 * c))) * c) by ring, Nat.mul_mod_right]
      rw [hm0, Nat.add_zero, Nat.mod_mod, ← hpow]
    rw [Finset.sum_congr rfl hlo, ← hih, htop, Nat.mul_comm (x / 2 ^ n)]
    exact (Nat.mod_add_div x (2 ^ n)).symm

private theorem nat_ext_bits {n x y : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : ∀ b < n, ((x >>> b) &&& 1) = ((y >>> b) &&& 1)) : x = y := by
  rw [nat_eq_sum_bits hx, nat_eq_sum_bits hy]
  exact Finset.sum_congr rfl (fun b hb => by rw [h b (Finset.mem_range.mp hb)])

theorem seedMasked_bit_eq_zero {eBits : Nat} {seed : Fin 6 → Word}
    (hm : seedMasked eBits seed) {pos : Nat} (hge : eBits ≤ pos) (hlt : pos < 384) :
    seedBit seed pos = 0 := by
  have hw : pos / 64 < 6 := by omega
  unfold seedBit; simp only [hw, ↓reduceDIte]
  have hmw := hm ⟨pos / 64, hw⟩
  rw [← hmw, BitVec.toNat_and, BitVec.toNat_ofNat]
  have hmask_lt : seedWordMask eBits (pos / 64) < 2 ^ 64 := by
    unfold seedWordMask; dsimp only; split_ifs with h1 h2
    · decide
    · decide
    · have : eBits - 64 * (pos / 64) < 64 := by omega
      have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show eBits - 64 * (pos / 64) ≤ 64 by omega)
      have h1' := Nat.one_le_pow (eBits - 64 * (pos / 64)) 2 (by decide)
      omega
  rw [Nat.mod_eq_of_lt hmask_lt]
  have hmask_bit : ((seedWordMask eBits (pos / 64)) >>> (pos % 64)) &&& 1 = 0 := by
    rw [nat_and_one_eq_mod2, Nat.shiftRight_eq_div_pow]
    unfold seedWordMask; dsimp only; split_ifs with h1 h2
    · simp
    · omega
    · have hlt_m : 2 ^ (eBits - 64 * (pos / 64)) - 1 < 2 ^ (pos % 64) := by
        have h1' : eBits - 64 * (pos / 64) ≤ pos % 64 := by omega
        have h2' := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h1'
        have h3' := Nat.one_le_pow (eBits - 64 * (pos / 64)) 2 (by decide)
        omega
      rw [Nat.div_eq_of_lt hlt_m]
  rw [Nat.shiftRight_and_distrib, Nat.and_assoc, hmask_bit, Nat.and_zero]

theorem seedMasked_ext {eBits : Nat} {s₁ s₂ : Fin 6 → Word} (he : eBits ≤ 384)
    (hm₁ : seedMasked eBits s₁) (hm₂ : seedMasked eBits s₂)
    (hbits : ∀ pos < eBits, seedBit s₁ pos = seedBit s₂ pos) : s₁ = s₂ := by
  funext w
  apply BitVec.eq_of_toNat_eq
  apply nat_ext_bits (s₁ w).isLt (s₂ w).isLt
  intro b hb
  have hpos : 64 * w.val + b < 384 := by omega
  have hdiv : (64 * w.val + b) / 64 = w.val := by omega
  have hmod : (64 * w.val + b) % 64 = b := by omega
  have hsb : ∀ s : Fin 6 → Word, seedBit s (64 * w.val + b) = ((s w).toNat >>> b) &&& 1 := fun s => by
    unfold seedBit; simp only [hdiv, w.isLt, ↓reduceDIte, hmod]
  rw [← hsb s₁, ← hsb s₂]
  by_cases hlt : 64 * w.val + b < eBits
  · exact hbits _ hlt
  · rw [seedMasked_bit_eq_zero hm₁ (by omega) hpos, seedMasked_bit_eq_zero hm₂ (by omega) hpos]

theorem start_partition {m : Nat} (a : Fin m → Nat) :
    (∀ i : Fin m, seedStart a i.val + a i ≤ ∑ j : Fin m, a j) ∧
    (∀ i j : Fin m, i.val < j.val → seedStart a j.val + a j ≤ seedStart a i.val) ∧
    (∀ pos < ∑ j : Fin m, a j, ∃ i : Fin m, seedStart a i.val ≤ pos ∧ pos < seedStart a i.val + a i) := by
  have hstep : ∀ r (hr : r ≤ m),
      (∑ j : Fin m, if r < j.val then a j else 0) + (if h : r < m then a ⟨r, h⟩ else 0) =
      if r = 0 then ∑ j : Fin m, a j else ∑ j : Fin m, if r - 1 < j.val then a j else 0 := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0; simp only [↓reduceIte]
      by_cases hm0 : 0 < m
      · simp only [hm0, ↓reduceDIte]
        have hsplit : (∑ j : Fin m, a j) = a ⟨0, hm0⟩ + ∑ j : Fin m, if 0 < j.val then a j else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hm0⟩ : Fin m))]
          congr 1; rw [← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, and_true, ne_eq, Fin.ext_iff, Fin.val_mk]; omega
        omega
      · simp only [hm0, ↓reduceDIte, Nat.add_zero]
        apply Finset.sum_congr rfl; intro j _; exfalso; have := j.isLt; omega
    · simp only [hr0, ↓reduceIte]
      by_cases hrm : r < m
      · simp only [hrm, ↓reduceDIte]
        have hsub : ∀ j : Fin m, (if r - 1 < j.val then a j else 0) =
            (if r < j.val then a j else 0) + (if j = ⟨r, hrm⟩ then a j else 0) := fun j => by
          by_cases hj : j.val = r
          · have hjeq : j = ⟨r, hrm⟩ := Fin.ext hj
            subst hjeq; simp [show r - 1 < r by omega]
          · have hne : j ≠ ⟨r, hrm⟩ := fun h => hj (congrArg Fin.val h)
            simp only [hne, ↓reduceIte, Nat.add_zero]
            by_cases h1 : r < j.val
            · rw [ite_eq_left (by omega : r - 1 < j.val), ite_eq_left h1]
            · rw [ite_eq_right (by omega : ¬ r - 1 < j.val), ite_eq_right h1]
        symm
        simp only [hsub, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · simp only [hrm, ↓reduceDIte, Nat.add_zero]
        apply Finset.sum_congr rfl; intro j _
        have := j.isLt
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hmono : ∀ u v : Nat, u ≤ v → v ≤ m →
      (∑ j : Fin m, if v < j.val then a j else 0) ≤ (∑ j : Fin m, if u < j.val then a j else 0) := by
    intro u v huv _
    exact Finset.sum_le_sum (fun j _ => by split_ifs <;> omega)
  have h1 : ∀ i : Fin m, seedStart a i.val + a i ≤ ∑ j : Fin m, a j := by
    intro i
    unfold seedStart
    have hs := hstep i.val (Nat.le_of_lt i.isLt)
    simp only [i.isLt, ↓reduceDIte] at hs
    rw [hs]
    split_ifs with hi0
    · exact le_rfl
    · exact Finset.sum_le_sum (fun j _ => by split_ifs <;> omega)
  have h2 : ∀ i j : Fin m, i.val < j.val → seedStart a j.val + a j ≤ seedStart a i.val := by
    intro i j hij
    unfold seedStart
    have hs := hstep j.val (Nat.le_of_lt j.isLt)
    simp only [j.isLt, ↓reduceDIte, show j.val ≠ 0 by omega, ↓reduceIte] at hs
    rw [hs]
    exact hmono i.val (j.val - 1) (by omega) (by omega)
  have h3 : ∀ pos < ∑ j : Fin m, a j, ∃ i : Fin m, seedStart a i.val ≤ pos ∧ pos < seedStart a i.val + a i := by
    intro pos hpos
    have haux : ∀ k (hk : k < m), pos < ∑ j : Fin m, (if m - 1 - k < j.val then a j else 0) +
        (if h : m - 1 - k < m then a ⟨m - 1 - k, h⟩ else 0) →
        ∃ i : Fin m, seedStart a i.val ≤ pos ∧ pos < seedStart a i.val + a i := by
      intro k
      induction k with
      | zero =>
        intro hk hlt
        have h1' : m - 1 - 0 < m := by omega
        simp only [h1', ↓reduceDIte] at hlt
        have h0 : seedStart a (m - 1) = 0 := by
          unfold seedStart; exact Finset.sum_eq_zero (fun j _ => by rw [ite_eq_right (by omega)])
        refine ⟨⟨m - 1, by omega⟩, by dsimp only; rw [h0]; omega, ?_⟩
        dsimp only; unfold seedStart; simpa only [Nat.sub_zero] using hlt
      | succ k ih =>
        intro hk hlt
        have hcur : m - 1 - (k + 1) < m := by omega
        simp only [hcur, ↓reduceDIte] at hlt
        by_cases hge : seedStart a (m - 1 - (k + 1)) ≤ pos
        · exact ⟨⟨m - 1 - (k + 1), hcur⟩, hge, hlt⟩
        · apply ih (by omega)
          have hprev := hstep (m - 1 - k) (by omega)
          have hprev0 : m - 1 - k ≠ 0 := by omega
          simp only [hprev0, ↓reduceIte] at hprev
          have heq : m - 1 - k - 1 = m - 1 - (k + 1) := by omega
          rw [hprev, heq]; unfold seedStart at hge; omega
    by_cases hm0 : m = 0
    · subst hm0; simp at hpos
    · apply haux (m - 1) (by omega)
      have hz : m - 1 - (m - 1) = 0 := by omega
      rw [hz]
      have hs0 := hstep 0 (Nat.zero_le m)
      simp only [↓reduceIte] at hs0
      rw [hs0]; exact hpos
  exact ⟨h1, h2, h3⟩

theorem unpackZRaw_lt {m : Nat} (eAlloc : Fin m → Nat) (seed : Fin 6 → Word) (i : Fin m) :
    unpackZRaw eAlloc seed i < 2 ^ (eAlloc i) :=
  nat_sum_bits_lt _ (fun _ _ => seedBit_le_one _ _)

theorem unpackZRaw_inj_of_masked {m eBits : Nat} {eAlloc : Fin m → Nat}
    (hsumE : (∑ j : Fin m, eAlloc j) = eBits) (he : eBits ≤ 384)
    {s₁ s₂ : Fin 6 → Word} (hm₁ : seedMasked eBits s₁) (hm₂ : seedMasked eBits s₂)
    (heq : unpackZRaw eAlloc s₁ = unpackZRaw eAlloc s₂) : s₁ = s₂ := by
  apply seedMasked_ext he hm₁ hm₂
  intro pos hpos
  obtain ⟨i, hi1, hi2⟩ := (start_partition eAlloc).2.2 pos (hsumE ▸ hpos)
  have hbi := congrArg (fun f => ((f i) >>> (pos - seedStart eAlloc i.val)) &&& 1) heq
  unfold unpackZRaw at hbi
  rw [nat_sum_bits_testBit _ (fun _ _ => seedBit_le_one _ _),
      nat_sum_bits_testBit _ (fun _ _ => seedBit_le_one _ _),
      ite_eq_left (by omega : pos - seedStart eAlloc i.val < eAlloc i),
      ite_eq_left (by omega : pos - seedStart eAlloc i.val < eAlloc i),
      Nat.add_sub_cancel' hi1] at hbi
  exact hbi

theorem unpackZScaled_inj_of_masked {m eBits : Nat} {pAlloc eAlloc : Fin m → Nat}
    (hsumE : (∑ j : Fin m, eAlloc j) = eBits) (he : eBits ≤ 384)
    {s₁ s₂ : Fin 6 → Word} (hm₁ : seedMasked eBits s₁) (hm₂ : seedMasked eBits s₂)
    (heq : unpackZScaled pAlloc eAlloc s₁ = unpackZScaled pAlloc eAlloc s₂) : s₁ = s₂ := by
  apply unpackZRaw_inj_of_masked hsumE he hm₁ hm₂
  funext i
  have hi := congrFun heq i
  unfold unpackZScaled at hi
  have hpow : (0 : Int) < (2 : Int) ^ (pAlloc i) := by positivity
  have hz : (unpackZRaw eAlloc s₁ i : Int) = (unpackZRaw eAlloc s₂ i : Int) := mul_right_cancel₀ hpow.ne' hi
  exact_mod_cast hz

theorem packKeyBit_at {m : Nat} (pAlloc cell : Fin m → Nat) (i : Fin m) {t : Nat} (ht : t < pAlloc i) :
    packKeyBit pAlloc cell (packStart pAlloc i.val + t) = ((cell i) >>> (pAlloc i - 1 - t)) &&& 1 := by
  unfold packKeyBit
  rw [Finset.sum_eq_single i]
  · simp only [Nat.le_add_right, Nat.add_lt_add_left ht, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  · intro j _ hji
    have hpart := (start_partition pAlloc).2.1
    change ∀ a b : Fin m, a.val < b.val → packStart pAlloc b.val + pAlloc b ≤ packStart pAlloc a.val at hpart
    split_ifs with hc
    · exfalso
      rcases Nat.lt_or_gt_of_ne (fun h => hji (Fin.ext h)) with hlt | hgt
      · have := hpart j i hlt; omega
      · have := hpart i j hgt; omega
    · rfl
  · intro h; exact absurd (Finset.mem_univ i) h

theorem packKeyBit_le_one {m : Nat} (pAlloc cell : Fin m → Nat) (pos : Nat) :
    packKeyBit pAlloc cell pos ≤ 1 := by
  by_cases hex : ∃ i : Fin m, packStart pAlloc i.val ≤ pos ∧ pos < packStart pAlloc i.val + pAlloc i
  · rcases hex with ⟨i, h1, h2⟩
    have heq : pos = packStart pAlloc i.val + (pos - packStart pAlloc i.val) := (Nat.add_sub_cancel' h1).symm
    rw [heq, packKeyBit_at pAlloc cell i (by omega)]
    exact Nat.and_le_right
  · push Not at hex
    unfold packKeyBit
    rw [Finset.sum_eq_zero (fun i _ => by rw [ite_eq_right (fun h => by have := hex i h.1; omega)])]
    exact Nat.zero_le 1

theorem packKeyBit_eq_zero_of_ge {m : Nat} (pAlloc cell : Fin m → Nat) {pos : Nat}
    (hge : ∑ j : Fin m, pAlloc j ≤ pos) : packKeyBit pAlloc cell pos = 0 := by
  unfold packKeyBit
  exact Finset.sum_eq_zero (fun i _ => by
    have h1 := (start_partition pAlloc).1 i
    change packStart pAlloc i.val + pAlloc i ≤ ∑ j : Fin m, pAlloc j at h1
    rw [ite_eq_right (by omega)])

private theorem nat_div_mod_inj {a1 b1 a2 b2 M : Nat} (hM : 0 < M) (ha1 : a1 < M) (ha2 : a2 < M)
    (h : a1 + b1 * M = a2 + b2 * M) : a1 = a2 ∧ b1 = b2 := by
  have ha : a1 = a2 := by
    have hm := congrArg (· % M) h
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hm
    exact hm
  subst ha
  have hb : b1 * M = b2 * M := by omega
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hM hb⟩

theorem key5ToNat_inj {k₁ k₂ : Fin 5 → Word} (h : key5ToNat k₁ = key5ToNat k₂) : k₁ = k₂ := by
  unfold key5ToNat at h
  rw [Fin.sum_univ_five, Fin.sum_univ_five] at h
  set M : Nat := 2 ^ 64
  have hM : 0 < M := Nat.two_pow_pos 64
  have hpow2 : 2 ^ (64 * 2) = M * M := by simp only [M, ← Nat.pow_add]
  have hpow3 : 2 ^ (64 * 3) = M * M * M := by simp only [M, ← Nat.pow_add]
  have hpow4 : 2 ^ (64 * 4) = M * M * M * M := by simp only [M, ← Nat.pow_add]
  have h0' : (k₁ 0).toNat + ((k₁ 1).toNat + ((k₁ 2).toNat + ((k₁ 3).toNat + (k₁ 4).toNat * M) * M) * M) * M =
      (k₂ 0).toNat + ((k₂ 1).toNat + ((k₂ 2).toNat + ((k₂ 3).toNat + (k₂ 4).toNat * M) * M) * M) * M := by
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 by rfl, show (4 : Fin 5).val = 4 by rfl,
      Nat.mul_zero, Nat.pow_zero, Nat.mul_one, show 64 * 1 = 64 by rfl, hpow2, hpow3, hpow4] at h
    calc (k₁ 0).toNat + ((k₁ 1).toNat + ((k₁ 2).toNat + ((k₁ 3).toNat + (k₁ 4).toNat * M) * M) * M) * M
        = (k₁ 0).toNat + (k₁ 1).toNat * M + (k₁ 2).toNat * (M * M) + (k₁ 3).toNat * (M * M * M) + (k₁ 4).toNat * (M * M * M * M) := by ring
      _ = (k₂ 0).toNat + (k₂ 1).toNat * M + (k₂ 2).toNat * (M * M) + (k₂ 3).toNat * (M * M * M) + (k₂ 4).toNat * (M * M * M * M) := h
      _ = (k₂ 0).toNat + ((k₂ 1).toNat + ((k₂ 2).toNat + ((k₂ 3).toNat + (k₂ 4).toNat * M) * M) * M) * M := by ring
  obtain ⟨e0, h1⟩ := nat_div_mod_inj hM (k₁ 0).isLt (k₂ 0).isLt h0'
  obtain ⟨e1, h2⟩ := nat_div_mod_inj hM (k₁ 1).isLt (k₂ 1).isLt h1
  obtain ⟨e2, h3⟩ := nat_div_mod_inj hM (k₁ 2).isLt (k₂ 2).isLt h2
  obtain ⟨e3, e4⟩ := nat_div_mod_inj hM (k₁ 3).isLt (k₂ 3).isLt h3
  funext w
  apply BitVec.eq_of_toNat_eq
  fin_cases w <;> assumption

theorem key5ToNat_packKey5_lt {m bBits : Nat} {pAlloc cell : Fin m → Nat}
    (hsumP : (∑ j : Fin m, pAlloc j) = bBits) (hb : bBits ≤ 320) :
    key5ToNat (packKey5 pAlloc cell) < 2 ^ bBits := by
  have hblk : ∀ w : Nat, (BitVec.ofNat 64 (∑ b ∈ Finset.range 64, packKeyBit pAlloc cell (64 * w + b) * 2 ^ b)).toNat * 2 ^ (64 * w) =
      ∑ b ∈ Finset.range 64, packKeyBit pAlloc cell (64 * w + b) * 2 ^ (64 * w + b) := fun w => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (nat_sum_bits_lt _ (fun _ _ => packKeyBit_le_one _ _ _)), Finset.sum_mul]
    apply Finset.sum_congr rfl; intro b _
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm b]
  have hbit : key5ToNat (packKey5 pAlloc cell) = ∑ pos ∈ Finset.range 320, packKeyBit pAlloc cell pos * 2 ^ pos := by
    unfold key5ToNat packKey5
    rw [Fin.sum_univ_five]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 by rfl, show (4 : Fin 5).val = 4 by rfl,
      hblk]
    rw [show (320 : Nat) = 256 + 64 by rfl, Finset.sum_range_add,
        show (256 : Nat) = 192 + 64 by rfl, Finset.sum_range_add,
        show (192 : Nat) = 128 + 64 by rfl, Finset.sum_range_add,
        show (128 : Nat) = 64 + 64 by rfl, Finset.sum_range_add]
    simp only [Nat.mul_zero, Nat.zero_add, show 64 * 1 = 64 by rfl, show 64 * 2 = 128 by rfl,
      show 64 * 3 = 192 by rfl, show 64 * 4 = 256 by rfl]
  rw [hbit]
  have htrunc : (∑ pos ∈ Finset.range 320, packKeyBit pAlloc cell pos * 2 ^ pos) =
      ∑ pos ∈ Finset.range bBits, packKeyBit pAlloc cell pos * 2 ^ pos := by
    symm; refine Finset.sum_subset (Finset.range_mono hb) (fun pos _ hnot => ?_)
    have hge : bBits ≤ pos := by simp only [Finset.mem_range, not_lt] at hnot; exact hnot
    rw [packKeyBit_eq_zero_of_ge pAlloc cell (hsumP ▸ hge), Nat.zero_mul]
  rw [htrunc]
  exact nat_sum_bits_lt _ (fun _ _ => packKeyBit_le_one _ _ _)

theorem packKey5_inj {m bBits : Nat} {pAlloc c₁ c₂ : Fin m → Nat}
    (hsumP : (∑ j : Fin m, pAlloc j) = bBits) (hb : bBits ≤ 320)
    (hc₁ : ∀ i : Fin m, c₁ i < 2 ^ (pAlloc i)) (hc₂ : ∀ i : Fin m, c₂ i < 2 ^ (pAlloc i))
    (heq : packKey5 pAlloc c₁ = packKey5 pAlloc c₂) : c₁ = c₂ := by
  funext i
  apply nat_ext_bits (hc₁ i) (hc₂ i)
  intro b hbi
  set t := pAlloc i - 1 - b
  have ht : t < pAlloc i := by omega
  have hpos : packStart pAlloc i.val + t < 320 := by
    have h1 := (start_partition pAlloc).1 i
    change packStart pAlloc i.val + pAlloc i ≤ ∑ j : Fin m, pAlloc j at h1
    omega
  set pos := packStart pAlloc i.val + t
  have hw : pos / 64 < 5 := by omega
  have hweq := congrArg (fun f => ((f ⟨pos / 64, hw⟩).toNat >>> (pos % 64)) &&& 1) heq
  unfold packKey5 at hweq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (nat_sum_bits_lt _ (fun _ _ => packKeyBit_le_one _ _ _)),
      Nat.mod_eq_of_lt (nat_sum_bits_lt _ (fun _ _ => packKeyBit_le_one _ _ _)),
      nat_sum_bits_testBit _ (fun _ _ => packKeyBit_le_one _ _ _),
      nat_sum_bits_testBit _ (fun _ _ => packKeyBit_le_one _ _ _),
      ite_eq_left (Nat.mod_lt pos (by decide)),
      ite_eq_left (Nat.mod_lt pos (by decide)),
      show 64 * (pos / 64) + pos % 64 = pos by omega] at hweq
  simp only [pos] at hweq
  rw [packKeyBit_at pAlloc c₁ i ht, packKeyBit_at pAlloc c₂ i ht] at hweq
  simpa only [t, show pAlloc i - 1 - (pAlloc i - 1 - b) = b by omega] using hweq

/-- Canonical limb-length upper bound from absolute integer magnitude:
if `|value| < 2 ^ (32 * L)` and `1 ≤ L`, then `usedLength ≤ L`! -/
theorem digit32Cell_usedLength_le_of_abs_lt {s : State} {ptr : Word} {cap L : Nat}
    (vc : Digit32Cell.Valid s ptr cap) (hL : 1 ≤ L)
    (hlt : |Digit32Cell.value s ptr| < (2 : Int) ^ (32 * L)) :
    Digit32Cell.usedLength s ptr ≤ L := by
  by_contra hgt; push Not at hgt
  set len := Digit32Cell.usedLength s ptr
  have hlen2 : 2 ≤ len := by omega
  have hws_len : (Digit32Cell.words s ptr).length = len := LimbMemory.readWords_length _ _ _
  set lastW := (Digit32Cell.words s ptr)[len - 1]'(by omega)
  have htop_ne : lastW ≠ 0#64 := by
    rcases vc.canonical with h0 | ⟨hne, hlast⟩
    · have := congrArg List.length h0; rw [hws_len, List.length_singleton] at this; omega
    · intro htop0; apply hlast
      rw [List.getLast?_eq_getElem?, hws_len, List.getElem?_eq_getElem (by omega)]
      exact congrArg some htop0
  have htop_pos : 1 ≤ lastW.toNat := by
    by_contra h0; push Not at h0
    apply htop_ne; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have hval_ge : 2 ^ (32 * (len - 1)) ≤ Digit32.value (Digit32Cell.words s ptr) := by
    have hsplit : Digit32Cell.words s ptr = (Digit32Cell.words s ptr).take (len - 1) ++ [lastW] := by
      apply List.ext_getElem
      · rw [List.length_append, List.length_take, List.length_singleton, hws_len]; omega
      · intro j hj1 hj2
        rw [hws_len] at hj1
        by_cases hj : j < len - 1
        · rw [List.getElem_append_left (by rw [List.length_take, hws_len]; omega), List.getElem_take]
        · have hjeq : j = len - 1 := by omega
          subst hjeq
          rw [List.getElem_append_right (by rw [List.length_take, hws_len]; omega)]
          simp [List.length_take, hws_len, show min (len - 1) len = len - 1 by omega, lastW]
    have hval_append : ∀ (xs ys : List Word),
        Digit32.value (xs ++ ys) = Digit32.value xs + Digit32.value ys * 2 ^ (32 * xs.length) := by
      intro xs ys; induction xs with
      | nil => simp [Digit32.value]
      | cons x xs ih =>
        rw [List.cons_append, Digit32.value, Digit32.value, ih, List.length_cons,
          Digit32.base, show 32 * (xs.length + 1) = 32 * xs.length + 32 by omega, Nat.pow_add]
        ring
    have htake_len : ((Digit32Cell.words s ptr).take (len - 1)).length = len - 1 := by
      rw [List.length_take, hws_len]; omega
    rw [hsplit, hval_append, htake_len]
    simp only [Digit32.value, Nat.mul_zero, Nat.add_zero]
    have h1 := Nat.mul_le_mul_right (2 ^ (32 * (len - 1))) htop_pos
    omega
  have habs_eq : |Digit32Cell.value s ptr| = (Digit32.value (Digit32Cell.words s ptr) : Int) := by
    unfold Digit32Cell.value Digit32Cell.signedValue
    split_ifs <;> simp
  have hpow_le : 2 ^ (32 * L) ≤ 2 ^ (32 * (len - 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  have hge_I : (2 : Int) ^ (32 * L) ≤ |Digit32Cell.value s ptr| := by
    rw [habs_eq]; exact_mod_cast le_trans hpow_le hval_ge
  omega

/-- Pure `Digit32.value` append identity. -/
theorem digit32_value_append (xs ys : List Word) :
    Digit32.value (xs ++ ys) = Digit32.value xs + Digit32.value ys * 2 ^ (32 * xs.length) := by
  induction xs with
  | nil => simp [Digit32.value]
  | cons x xs ih =>
    rw [List.cons_append, Digit32.value, Digit32.value, ih, List.length_cons,
      Digit32.base, show 32 * (xs.length + 1) = 32 * xs.length + 32 by omega, Nat.pow_add]
    ring

/-- Upper bound `Digit32.value xs < 2 ^ (32 * xs.length)` for valid digit lists. -/
theorem digit32_value_lt_pow {xs : List Word} (hdig : Digit32.Digits xs) :
    Digit32.value xs < 2 ^ (32 * xs.length) := by
  induction xs with
  | nil => simp [Digit32.value]
  | cons x xs ih =>
    rw [Digit32.value, List.length_cons, show 32 * (xs.length + 1) = 32 * xs.length + 32 by omega, Nat.pow_add]
    have hx : x.toNat < 2 ^ 32 := hdig x List.mem_cons_self
    have hxs := ih (fun w hw => hdig w (List.mem_cons_of_mem _ hw))
    have hbase : Digit32.base = 2 ^ 32 := rfl
    rw [hbase]
    have : 2 ^ 32 * Digit32.value xs ≤ 2 ^ 32 * (2 ^ (32 * xs.length) - 1) := Nat.mul_le_mul_left _ (by omega)
    have h1 := Nat.one_le_pow (32 * xs.length) 2 (by decide)
    have hmul : 2 ^ 32 * (2 ^ (32 * xs.length) - 1) = 2 ^ (32 * xs.length) * 2 ^ 32 - 2 ^ 32 := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm]
    omega

/-- Pure `Digit32` bit extraction: bit `k` of `Digit32.value ws` comes from limb `k / 32` at bit `k % 32`! -/
theorem digit32_value_testBit {ws : List Word} (hdig : Digit32.Digits ws) (k : Nat) :
    ((Digit32.value ws >>> k) &&& 1) =
      if h : k / 32 < ws.length then ((ws[k / 32]'h).toNat >>> (k % 32)) &&& 1 else 0 := by
  by_cases hk : k / 32 < ws.length
  · simp only [hk, ↓reduceDIte]
    have hsplit : ws = ws.take (k / 32) ++ [ws[k / 32]'hk] ++ ws.drop (k / 32 + 1) := by
      rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hk, List.take_append_drop]
    have hlo_len : (ws.take (k / 32)).length = k / 32 := by rw [List.length_take]; omega
    have hlo_lt : Digit32.value (ws.take (k / 32)) < 2 ^ (32 * (k / 32)) := by
      have := @digit32_value_lt_pow (ws.take (k / 32)) (fun w hw => hdig w (List.mem_of_mem_take hw))
      rwa [hlo_len] at this
    conv_lhs => rw [hsplit]
    rw [digit32_value_append, digit32_value_append, hlo_len]
    simp only [Digit32.value, Nat.mul_zero, Nat.add_zero, List.length_append, List.length_singleton, hlo_len]
    rw [nat_and_one_eq_mod2, nat_and_one_eq_mod2, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    set lo := Digit32.value (ws.take (k / 32))
    set mid := (ws[k / 32]'hk).toNat
    set hi := Digit32.value (ws.drop (k / 32 + 1))
    set q := k / 32
    set r := k % 32
    have hk_eq : k = 32 * q + r := by omega
    have hr_lt : r < 32 := by omega
    have h1 : 2 ^ (32 * (q + 1)) = 2 ^ (32 * q) * 2 ^ 32 := by
      rw [show 32 * (q + 1) = 32 * q + 32 by omega, Nat.pow_add]
    have h2 : 2 ^ k = 2 ^ (32 * q) * 2 ^ r := by rw [hk_eq, Nat.pow_add]
    have h3 : 2 ^ 32 = 2 ^ r * 2 ^ (32 - r) := by
      rw [← Nat.pow_add, show r + (32 - r) = 32 by omega]
    have h4 : (lo + mid * 2 ^ (32 * q) + hi * 2 ^ (32 * (q + 1))) / 2 ^ k =
        (mid + hi * 2 ^ 32) / 2 ^ r := by
      rw [h2, ← Nat.div_div_eq_div_mul, h1, ← Nat.mul_assoc]
      have hre : lo + mid * 2 ^ (32 * q) + hi * 2 ^ (32 * q) * 2 ^ 32 =
          lo + (mid + hi * 2 ^ 32) * 2 ^ (32 * q) := by
        rw [Nat.add_assoc, Nat.mul_right_comm hi, ← Nat.add_mul]
      rw [hre, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
    rw [h4, h3, ← Nat.mul_assoc, Nat.mul_right_comm hi (2 ^ r) (2 ^ (32 - r)),
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mod]
    have hdvd : 2 ∣ 2 ^ (32 - r) := dvd_pow_self 2 (by omega)
    rcases hdvd with ⟨c, hc⟩
    have hm0 : (hi * 2 ^ (32 - r)) % 2 = 0 := by
      rw [hc, ← Nat.mul_assoc, Nat.mul_comm hi 2, Nat.mul_assoc, Nat.mul_mod_right]
    rw [hm0, Nat.add_zero, Nat.mod_mod]
  · simp only [hk, ↓reduceDIte]
    rw [nat_and_one_eq_mod2, Nat.shiftRight_eq_div_pow]
    have hlt := lt_of_lt_of_le (digit32_value_lt_pow hdig) (Nat.pow_le_pow_right (by decide) (by omega : 32 * ws.length ≤ k))
    rw [Nat.div_eq_of_lt hlt]

/-- Exact integer floor division by `2 ^ (32 * w)` in terms of `Digit32` limbs. -/
theorem digit32_fdiv_pow32 {s : State} {ptr : Word} {cap w : Nat}
    (vc : Digit32Cell.Valid s ptr cap) (hw : 1 ≤ w) :
    let len := Digit32Cell.usedLength s ptr
    let ws := Digit32Cell.words s ptr
    let X := Digit32Cell.value s ptr
    let hasLoNz : Prop := ∃ d < min w len, s.getMem (atOffset ptr d) ≠ 0#64
    (len ≤ w →
      X.fdiv ((2 : Int) ^ (32 * w)) = if Digit32Cell.sign s ptr ∧ hasLoNz then -1 else 0) ∧
    (w < len →
      let hiVal : Nat := Digit32.value (ws.drop w)
      if Digit32Cell.sign s ptr then
        X.fdiv ((2 : Int) ^ (32 * w)) = if hasLoNz then -(hiVal : Int) - 1 else -(hiVal : Int)
      else X.fdiv ((2 : Int) ^ (32 * w)) = (hiVal : Int)) := by
  intro len ws X hasLoNz
  have hws_len : ws.length = len := LimbMemory.readWords_length _ _ _
  have hWpos : (0 : Int) < (2 : Int) ^ (32 * w) := by positivity
  have hval_lt : Digit32.value ws < 2 ^ (32 * len) := by
    have := digit32_value_lt_pow vc.digits; rwa [hws_len] at this
  have hws_zero_iff : (∀ d < min w len, s.getMem (atOffset ptr d) = 0#64) ↔ Digit32.value (ws.take w) = 0 := by
    have hzero_list : ∀ (xs : List Word), Digit32.Digits xs → (Digit32.value xs = 0 ↔ ∀ x ∈ xs, x = 0#64) := by
      intro xs; induction xs with
      | nil => intro _; simp [Digit32.value]
      | cons x xs ih =>
        intro hd
        have hx := hd x List.mem_cons_self
        have hxs := ih (fun y hy => hd y (List.mem_cons_of_mem _ hy))
        rw [Digit32.value, Digit32.base]
        constructor
        · intro h0 y hy
          have hx0 : x.toNat = 0 := by omega
          have hxs0 : Digit32.value xs = 0 := by omega
          rcases List.mem_cons.mp hy with rfl | hy'
          · apply BitVec.eq_of_toNat_eq; simpa using hx0
          · exact hxs.mp hxs0 y hy'
        · intro hall
          have hx0 : x = 0#64 := hall x List.mem_cons_self
          have hxs0 : Digit32.value xs = 0 := hxs.mpr (fun y hy => hall y (List.mem_cons_of_mem _ hy))
          simp [hx0, hxs0]
    rw [hzero_list (ws.take w) (fun y hy => vc.digits y (List.mem_of_mem_take hy))]
    constructor
    · intro h y hy
      rcases List.mem_iff_getElem.mp hy with ⟨d, hd, rfl⟩
      rw [List.length_take, hws_len] at hd
      rw [List.getElem_take]
      have hget := readWords_getElem_eq s ptr len d (by omega)
      exact (hget.trans (h d (by omega)))
    · intro h d hd
      have hget := readWords_getElem_eq s ptr len d (by omega)
      rw [← hget]
      have hmem : (ws.take w)[d]'(by rw [List.length_take, hws_len]; omega) ∈ ws.take w := List.getElem_mem _
      have heq := h _ hmem
      rwa [List.getElem_take] at heq
  have hfdiv_char : ∀ (a q : Int), q * (2 : Int) ^ (32 * w) ≤ a → a < (q + 1) * (2 : Int) ^ (32 * w) →
      a.fdiv ((2 : Int) ^ (32 * w)) = q := fun a q h1 h2 => by
    have hmul := Int.fdiv_mul_add_fmod a ((2 : Int) ^ (32 * w))
    have hnn := Int.fmod_nonneg_of_pos a hWpos
    have hlt := Int.fmod_lt_of_pos a hWpos
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have : a.fdiv ((2 : Int) ^ (32 * w)) + 1 ≤ q := by omega
      have := mul_le_mul_of_nonneg_right this hWpos.le; linarith
    · have : q + 1 ≤ a.fdiv ((2 : Int) ^ (32 * w)) := by omega
      have := mul_le_mul_of_nonneg_right this hWpos.le; linarith
  constructor
  · intro hle
    have hltW : Digit32.value ws < 2 ^ (32 * w) :=
      lt_of_lt_of_le hval_lt (Nat.pow_le_pow_right (by decide) (by omega))
    have htake : ws.take w = ws := List.take_of_length_le (by rw [hws_len]; omega)
    by_cases hs : Digit32Cell.sign s ptr = true
    · by_cases hnz : hasLoNz
      · rw [ite_eq_left ⟨hs, hnz⟩]
        have hposV : 0 < Digit32.value ws := by
          by_contra h0; push Not at h0
          rcases hnz with ⟨d, hd, hne⟩
          exact hne (hws_zero_iff.mpr (by rw [htake]; omega) d hd)
        have hX : X = -(Digit32.value ws : Int) := by dsimp only [X]; unfold Digit32Cell.value Digit32Cell.signedValue; simp [hs]; rfl
        apply hfdiv_char X (-1)
        · rw [hX]; have : (Digit32.value ws : Int) < (2 : Int) ^ (32 * w) := by exact_mod_cast hltW
          linarith
        · rw [hX]; simp; exact_mod_cast hposV
      · rw [ite_eq_right (fun h => hnz h.2)]
        have hval0 : Digit32.value ws = 0 := by
          rw [← htake]; exact hws_zero_iff.mp (fun d hd => by by_contra hne; exact hnz ⟨d, hd, hne⟩)
        have hX : X = 0 := by
          dsimp only [X]; unfold Digit32Cell.value Digit32Cell.signedValue
          change (if Digit32Cell.sign s ptr then -(Digit32.value ws : Int) else (Digit32.value ws : Int)) = 0
          simp [hs, hval0]
        apply hfdiv_char X 0
        · rw [hX]; simp
        · rw [hX]; simp
    · rw [ite_eq_right (fun h => hs h.1)]
      have hX : X = (Digit32.value ws : Int) := by dsimp only [X]; unfold Digit32Cell.value Digit32Cell.signedValue; simp [hs]; rfl
      apply hfdiv_char X 0
      · rw [hX]; simp
      · rw [hX]; simp; exact_mod_cast hltW
  · intro hgt
    intro hiVal
    have hsplit : ws = ws.take w ++ ws.drop w := (List.take_append_drop w ws).symm
    have hlo_len : (ws.take w).length = w := by rw [List.length_take, hws_len]; omega
    have hlo_lt : Digit32.value (ws.take w) < 2 ^ (32 * w) := by
      have := @digit32_value_lt_pow (ws.take w) (fun y hy => vc.digits y (List.mem_of_mem_take hy))
      rwa [hlo_len] at this
    have hval_eq : Digit32.value ws = Digit32.value (ws.take w) + hiVal * 2 ^ (32 * w) := by
      conv_lhs => rw [hsplit]
      rw [digit32_value_append, hlo_len]
    by_cases hs : Digit32Cell.sign s ptr = true
    · simp only [hs, ↓reduceIte]
      have hX : X = -(Digit32.value ws : Int) := by unfold X Digit32Cell.value Digit32Cell.signedValue; simp [hs]; rfl
      by_cases hnz : hasLoNz
      · rw [ite_eq_left hnz]
        have hlo_pos : 0 < Digit32.value (ws.take w) := by
          by_contra h0; push Not at h0
          rcases hnz with ⟨d, hd, hne⟩
          exact hne (hws_zero_iff.mpr (by omega) d hd)
        apply hfdiv_char X (-(hiVal : Int) - 1)
        · rw [hX, hval_eq]; push_cast
          have : (Digit32.value (ws.take w) : Int) < (2 : Int) ^ (32 * w) := by exact_mod_cast hlo_lt
          linarith
        · rw [hX, hval_eq]; push_cast
          have : (0 : Int) < (Digit32.value (ws.take w) : Int) := by exact_mod_cast hlo_pos
          linarith
      · rw [ite_eq_right hnz]
        have hlo_0 : Digit32.value (ws.take w) = 0 := hws_zero_iff.mp (fun d hd => by
          by_contra hne; exact hnz ⟨d, hd, hne⟩)
        apply hfdiv_char X (-(hiVal : Int))
        · rw [hX, hval_eq, hlo_0]; push_cast; linarith
        · rw [hX, hval_eq, hlo_0]; push_cast; linarith
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      have hX : X = (Digit32.value ws : Int) := by unfold X Digit32Cell.value Digit32Cell.signedValue; simp [hs]; rfl
      apply hfdiv_char X (hiVal : Int)
      · rw [hX, hval_eq]; push_cast; linarith [Int.natCast_nonneg (Digit32.value (ws.take w))]
      · rw [hX, hval_eq]; push_cast
        have : (Digit32.value (ws.take w) : Int) < (2 : Int) ^ (32 * w) := by exact_mod_cast hlo_lt
        linarith

/-- Exact bridge from fixed-point integer Babai arithmetic to `W4BabaiSoundness.{babaiU, babaiCell}`. -/
theorem babai_int_eq_real {m w : Nat} (hw : 1 ≤ w)
    (pAlloc eAlloc : Fin m → Nat) (muInt : Fin m → Fin m → Int) (seed : Fin 6 → Word)
    (i : Fin m) (hpi : pAlloc i ≤ 32 * w) :
    let μT := muTildeReal w muInt
    let zS := unpackZScaled pAlloc eAlloc seed
    let u := babaiU pAlloc μT zS
    let A : Int := (unpackZRaw eAlloc seed i : Int) * (2 : Int) ^ (32 * w) -
      ∑ j : Fin m, if i.val < j.val then u j * muInt j i else 0
    let X : Int := A + (2 : Int) ^ (32 * w - 1)
    let R : Int := X - u i * (2 : Int) ^ (32 * w)
    X.fdiv ((2 : Int) ^ (32 * w)) = u i ∧
    0 ≤ R ∧ R < (2 : Int) ^ (32 * w) ∧
    (∀ t < pAlloc i, ((R.toNat >>> (32 * w - 1 - t)) &&& 1) =
      ((babaiCell pAlloc μT zS i) >>> (pAlloc i - 1 - t)) &&& 1) := by
  intro μT zS u A X R
  have hWposR : (0 : ℝ) < (2 : ℝ) ^ (32 * w) := by positivity
  have hWposI : (0 : Int) < (2 : Int) ^ (32 * w) := by positivity
  have hXreal : (X : ℝ) / (2 : ℝ) ^ (32 * w) = babaiTarget pAlloc μT zS i + 1 / 2 := by
    have hpow2 : (2 : ℝ) ^ (32 * w) = 2 * (2 : ℝ) ^ (32 * w - 1) := by
      rw [← pow_succ', show 32 * w - 1 + 1 = 32 * w by omega]
    have hhalf : (2 : ℝ) ^ (32 * w - 1) / (2 : ℝ) ^ (32 * w) = 1 / 2 := by
      rw [hpow2]; field_simp [show (2 : ℝ) ^ (32 * w - 1) ≠ 0 by positivity]
    have hsum : (∑ j : Fin m, if i.val < j.val then (u j : ℝ) * (muInt j i : ℝ) else 0) / (2 : ℝ) ^ (32 * w) =
        ∑ j : Fin m, if i.val < j.val then (u j : ℝ) * μT j i else 0 := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro j _
      split_ifs
      · unfold μT muTildeReal; ring
      · simp
    have hz : ((unpackZRaw eAlloc seed i : Int) * (2 : Int) ^ (32 * w) : ℝ) / (2 : ℝ) ^ (32 * w) =
        (zS i : ℝ) / (2 : ℝ) ^ (pAlloc i) := by
      unfold zS unpackZScaled; push_cast
      have h1 : (2 : ℝ) ^ (pAlloc i) ≠ 0 := by positivity
      field_simp [hWposR.ne', h1]
    unfold X A babaiTarget
    push_cast
    rw [add_div, sub_div, hhalf, hsum]
    have hz' : ((unpackZRaw eAlloc seed i : ℝ) * (2 : ℝ) ^ (32 * w)) / (2 : ℝ) ^ (32 * w) = (zS i : ℝ) / (2 : ℝ) ^ (pAlloc i) := by
      simpa using hz
    rw [hz']
  have hu_eq : X.fdiv ((2 : Int) ^ (32 * w)) = u i := by
    have hfl : u i = ⌊(X : ℝ) / (2 : ℝ) ^ (32 * w)⌋ := by rw [hXreal]; exact babaiU_eq pAlloc μT zS i
    have h1R : (u i : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ (32 * w) := hfl ▸ Int.floor_le _
    have h2R : (X : ℝ) / (2 : ℝ) ^ (32 * w) < (u i : ℝ) + 1 := hfl ▸ Int.lt_floor_add_one _
    have h1I : u i * (2 : Int) ^ (32 * w) ≤ X := by
      have := (le_div_iff₀ hWposR).mp h1R; exact_mod_cast this
    have h2I : X < (u i + 1) * (2 : Int) ^ (32 * w) := by
      have h2' := (div_lt_iff₀ hWposR).mp h2R
      have h2'' : (X : ℝ) < (((u i + 1) * (2 : Int) ^ (32 * w) : Int) : ℝ) := by push_cast; linarith
      exact_mod_cast h2''
    have hmul := Int.fdiv_mul_add_fmod X ((2 : Int) ^ (32 * w))
    have hnn := Int.fmod_nonneg_of_pos X hWposI
    have hlt := Int.fmod_lt_of_pos X hWposI
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have := mul_le_mul_of_nonneg_right (show X.fdiv ((2 : Int) ^ (32 * w)) + 1 ≤ u i by omega) hWposI.le; linarith
    · have := mul_le_mul_of_nonneg_right (show u i + 1 ≤ X.fdiv ((2 : Int) ^ (32 * w)) by omega) hWposI.le; linarith
  have hR_eq : R = X.fmod ((2 : Int) ^ (32 * w)) := by
    have hmul := Int.fdiv_mul_add_fmod X ((2 : Int) ^ (32 * w))
    rw [hu_eq] at hmul; unfold R; linarith
  have hR_nn : 0 ≤ R := hR_eq ▸ Int.fmod_nonneg_of_pos X hWposI
  have hR_lt : R < (2 : Int) ^ (32 * w) := hR_eq ▸ Int.fmod_lt_of_pos X hWposI
  refine ⟨hu_eq, hR_nn, hR_lt, fun t ht => ?_⟩
  have hR_nat : (R.toNat : ℝ) = (R : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hR_nn
  have hrem_eq : babaiRem pAlloc μT zS i + 1 / 2 = (R.toNat : ℝ) / (2 : ℝ) ^ (32 * w) := by
    unfold babaiRem; rw [hR_nat]; unfold R; push_cast
    rw [sub_div, hXreal, mul_div_cancel_right₀ _ hWposR.ne']; ring
  have hcell_eq : babaiCell pAlloc μT zS i = R.toNat / 2 ^ (32 * w - pAlloc i) := by
    unfold babaiCell; rw [hrem_eq]
    have hpow : (2 : ℝ) ^ (32 * w) = (2 : ℝ) ^ (pAlloc i) * (2 : ℝ) ^ (32 * w - pAlloc i) := by
      rw [← pow_add]; congr 1; omega
    have hsimp : (2 : ℝ) ^ (pAlloc i) * ((R.toNat : ℝ) / (2 : ℝ) ^ (32 * w)) =
        (R.toNat : ℝ) / (2 : ℝ) ^ (32 * w - pAlloc i) := by
      rw [hpow]; field_simp [show (2 : ℝ) ^ (pAlloc i) ≠ 0 by positivity, show (2 : ℝ) ^ (32 * w - pAlloc i) ≠ 0 by positivity]
    rw [hsimp]
    set d := 2 ^ (32 * w - pAlloc i)
    have hd_pos : 0 < d := Nat.two_pow_pos _
    have hq_le : ((R.toNat / d : Nat) : ℝ) ≤ (R.toNat : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hd_pos)]
      exact_mod_cast Nat.div_mul_le_self R.toNat d
    have hq_lt : (R.toNat : ℝ) / (d : ℝ) < ((R.toNat / d : Nat) : ℝ) + 1 := by
      rw [div_lt_iff₀ (by exact_mod_cast hd_pos)]
      have : R.toNat < (R.toNat / d + 1) * d := by
        have h1 := Nat.div_add_mod R.toNat d
        have h2 := Nat.mod_lt R.toNat hd_pos
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
      exact_mod_cast this
    have hfl : ⌊(R.toNat : ℝ) / (d : ℝ)⌋ = ((R.toNat / d : Nat) : Int) :=
      Int.floor_eq_iff.mpr ⟨by exact_mod_cast hq_le, by exact_mod_cast hq_lt⟩
    have hdR : (d : ℝ) = (2 : ℝ) ^ (32 * w - pAlloc i) := by dsimp only [d]; push_cast; rfl
    rw [← hdR, hfl, Int.toNat_natCast]
  rw [hcell_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  congr 2; congr 1; omega

/-- Explicit `(3/2)^1023 < 2^615` bound so `|babaiU i| < 2 ^ (32 * 32)` for ALL `m ≤ 1024, eBits ≤ 384`. -/
theorem babaiU_abs_lt_pow32 {m w eBits : Nat} (hm : m ≤ 1024) (hw : 1 ≤ w) (he : eBits ≤ 384)
    {pAlloc eAlloc : Fin m → Nat} (hsumE : (∑ j : Fin m, eAlloc j) = eBits)
    {muInt : Fin m → Fin m → Int}
    (hmu : ∀ i j : Fin m, i.val < j.val → |muInt j i| ≤ (2 : Int) ^ (32 * w - 1))
    (seed : Fin 6 → Word) (i : Fin m) :
    |babaiU pAlloc (muTildeReal w muInt) (unpackZScaled pAlloc eAlloc seed) i| < (2 : Int) ^ (32 * 32) := by
  have hZ : ∀ j : Fin m, |(unpackZScaled pAlloc eAlloc seed j : ℝ) / (2 : ℝ) ^ (pAlloc j)| ≤ (2 : ℝ) ^ 384 := fun j => by
    unfold unpackZScaled; push_cast
    rw [mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) ^ (pAlloc j) ≠ 0), abs_of_nonneg (Nat.cast_nonneg _)]
    have hej : eAlloc j ≤ 384 := le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (by omega)
    have hlt := lt_of_lt_of_le (unpackZRaw_lt eAlloc seed j) (Nat.pow_le_pow_right (by decide) hej)
    have hleR : ((unpackZRaw eAlloc seed j : Nat) : ℝ) ≤ (((2 ^ 384 : Nat) : ℝ)) := Nat.cast_le.mpr (Nat.le_of_lt hlt)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hleR
  have hμR : ∀ a b : Fin m, a.val < b.val → |muTildeReal w muInt b a| ≤ 1 / 2 := fun a b hab => by
    unfold muTildeReal; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (32 * w))]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (32 * w))]
    have hpow : (1 / 2 : ℝ) * (2 : ℝ) ^ (32 * w) = (2 : ℝ) ^ (32 * w - 1) := by
      rw [show (2 : ℝ) ^ (32 * w) = 2 * (2 : ℝ) ^ (32 * w - 1) by rw [← pow_succ', show 32 * w - 1 + 1 = 32 * w by omega]]; ring
    rw [hpow]; exact_mod_cast hmu a b hab
  have hub := babaiU_abs_le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 384) hZ hμR i
  have h32 : (3 / 2 : ℝ) ^ (m - 1 - i.val) ≤ (2 : ℝ) ^ 615 := by
    have h1 : (3 / 2 : ℝ) ^ (m - 1 - i.val) ≤ (3 / 2 : ℝ) ^ (5 * 205) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (3 / 2 : ℝ) ^ (5 * 205) = ((3 / 2 : ℝ) ^ 5) ^ 205 := pow_mul (3 / 2 : ℝ) 5 205
    have h3 : ((3 / 2 : ℝ) ^ 5) ^ 205 ≤ ((2 : ℝ) ^ 3) ^ 205 :=
      pow_le_pow_left₀ (pow_nonneg (by norm_num) 5) (by norm_num) 205
    have h4 : ((2 : ℝ) ^ 3) ^ 205 = (2 : ℝ) ^ (3 * 205) := (pow_mul (2 : ℝ) 3 205).symm
    have h5 : (2 : ℝ) ^ (3 * 205) = (2 : ℝ) ^ 615 := congrArg ((2 : ℝ) ^ ·) (by decide : 3 * 205 = 615)
    exact le_trans h1 (le_of_eq_of_le h2 (le_trans h3 (le_of_eq (h4.trans h5))))
  have hltR : |(babaiU pAlloc (muTildeReal w muInt) (unpackZScaled pAlloc eAlloc seed) i : ℝ)| < (2 : ℝ) ^ (32 * 32) := by
    have hnn384 : (0 : ℝ) ≤ (2 : ℝ) ^ 384 + 1 / 2 := add_nonneg (pow_nonneg (by norm_num) 384) (by norm_num)
    have hpos615 : (0 : ℝ) < (2 : ℝ) ^ 615 := pow_pos (by norm_num) 615
    have hstep1 : |(babaiU pAlloc (muTildeReal w muInt) (unpackZScaled pAlloc eAlloc seed) i : ℝ)| ≤
        ((2 : ℝ) ^ 384 + 1 / 2) * (2 : ℝ) ^ 615 :=
      le_trans hub (mul_le_mul_of_nonneg_left h32 hnn384)
    have hstep2 : (2 : ℝ) ^ 384 + 1 / 2 < (2 : ℝ) ^ 385 := by
      have h1 : (1 / 2 : ℝ) < (2 : ℝ) ^ 384 := lt_of_lt_of_le (by norm_num) (one_le_pow₀ (by norm_num))
      have h2 : (2 : ℝ) ^ 384 + 1 / 2 < (2 : ℝ) ^ 384 + (2 : ℝ) ^ 384 := add_lt_add_of_le_of_lt le_rfl h1
      have h3 : (2 : ℝ) ^ 384 + (2 : ℝ) ^ 384 = (2 : ℝ) ^ (384 + 1) := (two_mul _).symm.trans (pow_succ' _ _).symm
      have h4 : (2 : ℝ) ^ (384 + 1) = (2 : ℝ) ^ 385 := congrArg ((2 : ℝ) ^ ·) (by decide : 384 + 1 = 385)
      exact lt_of_lt_of_eq h2 (h3.trans h4)
    have hstep3 : ((2 : ℝ) ^ 385) * (2 : ℝ) ^ 615 = (2 : ℝ) ^ 1000 :=
      (pow_add (2 : ℝ) 385 615).symm.trans (congrArg ((2 : ℝ) ^ ·) (by decide : 385 + 615 = 1000))
    have hstep4 : (2 : ℝ) ^ 1000 < (2 : ℝ) ^ (32 * 32) :=
      pow_lt_pow_right₀ (by norm_num) (by decide : 1000 < 32 * 32)
    exact lt_of_le_of_lt hstep1 (lt_trans (lt_of_lt_of_eq (mul_lt_mul_of_pos_right hstep2 hpos615) hstep3) hstep4)
  have hltI : ((|babaiU pAlloc (muTildeReal w muInt) (unpackZScaled pAlloc eAlloc seed) i| : Int) : ℝ) <
      (((2 : Int) ^ (32 * 32) : Int) : ℝ) := by
    simpa only [Int.cast_abs, Int.cast_pow, Int.cast_ofNat] using hltR
  exact Int.cast_lt.mp hltI

/-- Exact lattice membership, non-zeroness, and Gram-Schmidt squared-norm identity for `v = ∑ du_j b_j`! -/
theorem reconstruct_vec_math {k mStar : Nat} {basis : Basis k} {bMat : Hex.Matrix Int k k}
    (hind : bMat.independent) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    (hmemLat : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bMat v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v)
    (du : Fin mStar → Int) (hdu_ne : ∃ i : Fin mStar, du i ≠ 0) :
    let vFun : Fin k → Int := fun c => ∑ j : Fin mStar, du j * (bMat.row ⟨j.val, by omega⟩)[c]
    let vVec : _root_.Vector Int k := _root_.Vector.ofFn vFun
    Hex.Matrix.memLattice (bkzFromBasis basis) vVec ∧
    (∃ c : Fin k, vFun c ≠ 0) ∧
    ((∑ c : Fin k, (vFun c) ^ 2 : Int) : ℝ) =
      ∑ i : Fin mStar,
        (((du i : ℝ) + ∑ j : Fin mStar, if i.val < j.val then
          (du j : ℝ) * ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ : ℚ) : ℝ)
          else 0) ^ 2 * gsoNormR bMat i.val) := by
  intro vFun vVec
  let coeffI : _root_.Vector Int k := _root_.Vector.ofFn (fun i => if hi : i.val < mStar then du ⟨i.val, hi⟩ else 0)
  have hv_eq_vm : vVec = Hex.Matrix.vecMul coeffI bMat := by
    apply _root_.Vector.ext; intro col hcol
    simp only [vVec, _root_.Vector.getElem_ofFn]
    have hdotI : ∀ (x y : _root_.Vector Int k), x.dotProduct y = ∑ j : Fin k, x[j] * y[j] := fun x y => by
      unfold _root_.Vector.dotProduct
      have hfl : ∀ (l : List (Fin k)) (init : Int),
          l.foldl (fun acc i => acc + x[i] * y[i]) init = init + (l.map (fun i => x[i] * y[i])).sum := by
        intro l; induction l with
        | nil => intro init; simp
        | cons a tl ih => intro init; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]
      rw [hfl, zero_add]
      have hfin : (Finset.univ : Finset (Fin k)).val = ↑(List.finRange k) := by ext a; simp [List.count_finRange]
      symm; change ((Finset.univ : Finset (Fin k)).val.map (fun j => x[j] * y[j])).sum = _; rw [hfin]; rfl
    change vFun ⟨col, hcol⟩ = (coeffI * bMat)[(⟨col, hcol⟩ : Fin k)]
    rw [Hex.Matrix.getElem_vecMul, hdotI]
    have hcol_eq : ∀ j : Fin k, (Hex.Matrix.col bMat ⟨col, hcol⟩)[j] * coeffI[j] = coeffI[j.val] * (bMat.row j)[col]'hcol := fun j => by
      rw [mul_comm]; simp [Hex.Matrix.col, Hex.Matrix.row]
    simp_rw [hcol_eq]
    symm
    have hfilt : (∑ j : Fin k, coeffI[j.val] * (bMat.row j)[col]'hcol) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < mStar), coeffI[j.val] * (bMat.row j)[col]'hcol := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      have h0 : coeffI[j.val] = 0 := by simp [coeffI, show ¬ j.val < mStar by omega]
      rw [h0, zero_mul]
    rw [hfilt]; dsimp only [vFun]
    refine Finset.sum_nbij (fun j : Fin k => if h : j.val < mStar then ⟨j.val, h⟩ else ⟨0, hm1⟩) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j1 hj1 j2 hj2 heq
      have h1 := (Finset.mem_filter.mp hj1).2; have h2 := (Finset.mem_filter.mp hj2).2
      simp only [h1, h2, ↓reduceDIte] at heq; exact Fin.ext (congrArg (fun x : Fin mStar => x.val) heq)
    · intro j _
      exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, by simp [j.isLt]⟩
    · intro j hj
      have h1 := (Finset.mem_filter.mp hj).2
      simp only [h1, ↓reduceDIte, coeffI, _root_.Vector.getElem_ofFn]; rfl
  have hlat : Hex.Matrix.memLattice (bkzFromBasis basis) vVec :=
    (hmemLat vVec).mp ⟨coeffI, hv_eq_vm.symm⟩
  -- Row expansion in `ℚ`: `(bMat.row j)[c] = ∑ i : Fin mStar, μ[j,i] * (b*_i)[c]` for `j < mStar`
  have hrow_gs : ∀ (j : Fin mStar) (c : Fin k),
      ((bMat.row ⟨j.val, by omega⟩)[c] : ℚ) =
        ∑ i : Fin mStar, Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ *
          ((Hex.GramSchmidt.Int.basis bMat).row ⟨i.val, by omega⟩)[c] := by
    intro j c
    have hdec := congrArg (fun v : _root_.Vector ℚ k => v[c])
      (Hex.GramSchmidt.Int.basis_decomposition bMat j.val (by omega))
    have hfold : ∀ (r : Nat) (hr : r ≤ j.val),
        (Fin.foldl r (fun acc (u : Fin r) =>
            acc + Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j.val, by omega⟩ ⟨u.val, by omega⟩ •
              (Hex.GramSchmidt.Int.basis bMat).row ⟨u.val, by omega⟩) (0 : _root_.Vector ℚ k))[c] =
          ∑ u : Fin r, Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j.val, by omega⟩ ⟨u.val, by omega⟩ *
            ((Hex.GramSchmidt.Int.basis bMat).row ⟨u.val, by omega⟩)[c] := by
      intro r hr; induction r with
      | zero => simp [Fin.foldl]
      | succ r ih =>
        rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have hadd : ∀ (x y : _root_.Vector ℚ k), (x + y)[c] = x[c] + y[c] := fun x y => by simp
        have hsmul : ∀ (a : ℚ) (x : _root_.Vector ℚ k), (a • x)[c] = a * x[c] := fun a x => by simp
        rw [hadd, hsmul]; exact congrArg (· + _) (ih (by omega))
    have hpref : (Hex.GramSchmidt.prefixCombination (Hex.GramSchmidt.Int.coeffs bMat)
        (Hex.GramSchmidt.Int.basis bMat) j.val (by omega))[c] =
        ∑ i ∈ Finset.univ.filter (fun i : Fin mStar => i.val < j.val),
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ *
            ((Hex.GramSchmidt.Int.basis bMat).row ⟨i.val, by omega⟩)[c] := by
      rw [Hex.GramSchmidt.prefixCombination, hfold j.val le_rfl]
      refine Finset.sum_nbij (fun u : Fin j.val => (⟨u.val, by omega⟩ : Fin mStar))
        (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩)
        (fun a _ b _ h => Fin.ext (by simpa using h))
        (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    have hcast_get : ((bMat.row ⟨j.val, by omega⟩).map (fun x : Int => (x : ℚ)))[c] = ((bMat.row ⟨j.val, by omega⟩)[c] : ℚ) := by
      simp
    have hadd_get : ∀ (x y : _root_.Vector ℚ k), (x + y)[c] = x[c] + y[c] := fun x y => by simp
    rw [hcast_get, hadd_get, hpref] at hdec
    have hsub : (∑ i : Fin mStar, Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ *
          ((Hex.GramSchmidt.Int.basis bMat).row ⟨i.val, by omega⟩)[c]) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin mStar => i.val ≤ j.val),
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ *
            ((Hex.GramSchmidt.Int.basis bMat).row ⟨i.val, by omega⟩)[c] := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
      rw [Hex.GramSchmidt.Int.coeffs_upper bMat j.val i.val (by omega) (by omega) hi, zero_mul]
    have hsplit : Finset.univ.filter (fun i : Fin mStar => i.val ≤ j.val) =
        insert j (Finset.univ.filter (fun i : Fin mStar => i.val < j.val)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    rw [hsub, hsplit, Finset.sum_insert (by simp), Hex.GramSchmidt.Int.coeffs_diag bMat j.val (by omega), one_mul]
    linarith
  -- Compute GS coordinates `alpha i = du i + ∑_{j > i} du j * μ[j, i]`
  let alpha : Fin mStar → ℚ := fun i =>
    (du i : ℚ) + ∑ j : Fin mStar, if i.val < j.val then
      (du j : ℚ) * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ else 0
  have halpha_eq : ∀ i : Fin mStar,
      (∑ j : Fin mStar, (du j : ℚ) * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j.val, by omega⟩ ⟨i.val, by omega⟩) = alpha i := by
    intro i; unfold alpha
    have hsub : (∑ j : Fin mStar, (du j : ℚ) * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j.val, by omega⟩ ⟨i.val, by omega⟩) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin mStar => i.val ≤ j.val),
          (du j : ℚ) * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
      rw [Hex.GramSchmidt.Int.coeffs_upper bMat j.val i.val (by omega) (by omega) hj, mul_zero]
    have hsplit : Finset.univ.filter (fun j : Fin mStar => i.val ≤ j.val) =
        insert i (Finset.univ.filter (fun j : Fin mStar => i.val < j.val)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    rw [hsub, hsplit, Finset.sum_insert (by simp), Hex.GramSchmidt.Int.coeffs_diag bMat i.val (by omega), mul_one, ← Finset.sum_filter]
  have hv_gs : ∀ c : Fin k, (vFun c : ℚ) =
      ∑ i : Fin mStar, alpha i * ((Hex.GramSchmidt.Int.basis bMat).row ⟨i.val, by omega⟩)[c] := by
    intro c; unfold vFun; push_cast
    simp_rw [hrow_gs _ c, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [← halpha_eq i, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _; ring
  -- Expand `∑ c, (vFun c : ℚ)^2 = ∑ i, alpha i ^ 2 * ‖b*_i‖²` by orthogonality!
  have hnorm_Q : ((∑ c : Fin k, (vFun c) ^ 2 : Int) : ℚ) =
      ∑ i : Fin mStar, (alpha i) ^ 2 * ((Hex.GramSchmidt.Int.basis bMat).row ⟨i.val, by omega⟩).normSq := by
    push_cast
    have hdot_sum : ∀ x y : _root_.Vector ℚ k,
        (∑ c : Fin k, x[c] * y[c]) = x.dotProduct y := fun x y => by
      unfold _root_.Vector.dotProduct
      have hfold_list : ∀ (l : List (Fin k)) (init : ℚ),
          l.foldl (fun acc i => acc + x[i] * y[i]) init = init + (l.map (fun i => x[i] * y[i])).sum := by
        intro l; induction l with
        | nil => intro init; simp
        | cons a tl ih => intro init; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]
      rw [hfold_list, zero_add]
      have hfin : (Finset.univ : Finset (Fin k)).val = ↑(List.finRange k) := by
        ext a; simp [List.count_finRange]
      change ((Finset.univ : Finset (Fin k)).val.map (fun c => x[c] * y[c])).sum = _
      rw [hfin]; rfl
    calc (∑ c : Fin k, (vFun c : ℚ) ^ 2)
        = ∑ c : Fin k, (∑ i : Fin mStar, alpha i * ((Hex.GramSchmidt.Int.basis bMat).row ⟨i.val, by omega⟩)[c]) *
            (∑ j : Fin mStar, alpha j * ((Hex.GramSchmidt.Int.basis bMat).row ⟨j.val, by omega⟩)[c]) := by
          apply Finset.sum_congr rfl; intro c _; rw [hv_gs c, sq]
      _ = ∑ c : Fin k, ∑ i : Fin mStar, ∑ j : Fin mStar,
            (alpha i * ((Hex.GramSchmidt.Int.basis bMat).row ⟨i.val, by omega⟩)[c]) *
            (alpha j * ((Hex.GramSchmidt.Int.basis bMat).row ⟨j.val, by omega⟩)[c]) := by
          apply Finset.sum_congr rfl; intro c _
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
      _ = ∑ i : Fin mStar, ∑ j : Fin mStar, alpha i * alpha j *
            (∑ c : Fin k, ((Hex.GramSchmidt.Int.basis bMat).row ⟨i.val, by omega⟩)[c] *
              ((Hex.GramSchmidt.Int.basis bMat).row ⟨j.val, by omega⟩)[c]) := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
      _ = ∑ i : Fin mStar, (alpha i) ^ 2 * ((Hex.GramSchmidt.Int.basis bMat).row ⟨i.val, by omega⟩).normSq := by
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_eq_single i]
          · rw [hdot_sum, ← sq]; rfl
          · intro j _ hji
            rw [hdot_sum, Hex.GramSchmidt.Int.basis_orthogonal bMat i.val j.val (by omega) (by omega) (fun h => hji (Fin.ext h.symm)), mul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
  have hnorm_R : ((∑ c : Fin k, (vFun c) ^ 2 : Int) : ℝ) =
      ∑ i : Fin mStar,
        (((du i : ℝ) + ∑ j : Fin mStar, if i.val < j.val then
          (du j : ℝ) * ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ : ℚ) : ℝ)
          else 0) ^ 2 * gsoNormR bMat i.val) := by
    have hR := congrArg (Rat.cast (K := ℝ)) hnorm_Q
    simp only [Rat.cast_intCast, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow] at hR
    rw [hR]; apply Finset.sum_congr rfl; intro i _
    have hg : gsoNormR bMat i.val = (((Hex.GramSchmidt.Int.basis bMat).row ⟨i.val, by omega⟩).normSq : ℝ) := by
      unfold gsoNormR; simp only [show i.val < k by omega, ↓reduceDIte]
    rw [hg]; congr 2; unfold alpha; push_cast; congr 1
    apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
  -- Non-zeroness: pick the LARGEST `jMax : Fin mStar` with `du jMax ≠ 0`; then `alpha jMax = du jMax ≠ 0`,
  -- and `gsoNormR bMat jMax > 0`, so `∑ c, (vFun c)^2 > 0`, hence `∃ c, vFun c ≠ 0`!
  have hnz : ∃ c : Fin k, vFun c ≠ 0 := by
    let S : Finset (Fin mStar) := Finset.univ.filter (fun j => du j ≠ 0)
    have hSne : S.Nonempty := by rcases hdu_ne with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨jMax, hjMaxS, hjMax⟩ := Finset.exists_max_image S Fin.val hSne
    have hduMax : du jMax ≠ 0 := (Finset.mem_filter.mp hjMaxS).2
    have halphaMax : alpha jMax = (du jMax : ℚ) := by
      unfold alpha
      have h0 : (∑ j : Fin mStar, if jMax.val < j.val then
          (du j : ℚ) * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j.val, by omega⟩ ⟨jMax.val, by omega⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero (fun j _ => ?_)
        split_ifs with hgt
        · have hj0 : du j = 0 := by
            by_contra hne; have := hjMax j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩); omega
          simp [hj0]
        · rfl
      rw [h0, add_zero]
    have hgsPos : (0 : ℚ) < ((Hex.GramSchmidt.Int.basis bMat).row ⟨jMax.val, by omega⟩).normSq := by
      rw [gso_normSq_eq_div_gramDet bMat hind ⟨jMax.val, by omega⟩]
      exact div_pos (by exact_mod_cast gramDet_pos_all bMat hind (jMax.val + 1) (by omega))
        (by exact_mod_cast gramDet_pos_all bMat hind jMax.val (by omega))
    have hterm_pos : (0 : ℚ) < (alpha jMax) ^ 2 * ((Hex.GramSchmidt.Int.basis bMat).row ⟨jMax.val, by omega⟩).normSq := by
      rw [halphaMax]
      have ha2 : (0 : ℚ) < (du jMax : ℚ) ^ 2 := sq_pos_of_ne_zero (by exact_mod_cast hduMax)
      exact mul_pos ha2 hgsPos
    have hsum_pos : (0 : ℚ) < ∑ i : Fin mStar, (alpha i) ^ 2 * ((Hex.GramSchmidt.Int.basis bMat).row ⟨i.val, by omega⟩).normSq := by
      have hle : (alpha jMax) ^ 2 * ((Hex.GramSchmidt.Int.basis bMat).row ⟨jMax.val, by omega⟩).normSq ≤
          ∑ i : Fin mStar, (alpha i) ^ 2 * ((Hex.GramSchmidt.Int.basis bMat).row ⟨i.val, by omega⟩).normSq :=
        Finset.single_le_sum (f := fun i : Fin mStar => (alpha i) ^ 2 * ((Hex.GramSchmidt.Int.basis bMat).row ⟨i.val, by omega⟩).normSq)
          (fun i _ => mul_nonneg (sq_nonneg _) (by
            rw [gso_normSq_eq_div_gramDet bMat hind ⟨i.val, by omega⟩]
            exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (Finset.mem_univ jMax)
      linarith
    rw [← hnorm_Q] at hsum_pos
    by_contra hall; push Not at hall
    have h0 : (∑ c : Fin k, (vFun c) ^ 2 : Int) = 0 := Finset.sum_eq_zero (fun c _ => by simp [hall c])
    rw [h0] at hsum_pos; norm_num at hsum_pos
  exact ⟨hlat, hnz, hnorm_R⟩

end HermiteSVP.W4.BabaiMath
