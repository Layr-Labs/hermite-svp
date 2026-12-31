import Submission.W6.W6ChildSpec
import Submission.W6.W6ExecEuclidB
import Submission.W6.W6EuclidMath

/-!
# Wave-6 Top-Level `fn_euclid128` Execution & Mathematical Postcondition (`W6ExecEuclid`)

Certifies `fn_euclid128` (`LBL_fn_euclid128 = 6069 .. 6233`, 165 instructions):
1. Bridge lemmas (`s128`, `EuclidHeapRel`, `rrzMath_bridge`, `eu_init_constants`).
2. `eu_copy` (`6069..6085`), `eu_find_l` (`6086..6099`), `eu_neg_loop` (`6100..6121`).
3. `eu_outer` (`6122..6217`) carrying `EuclidMathInv` + `EuclidHeapRel` via
   `w6_swap_row_and_nu_at`, `w6_bezout_64_at`, `w6_lincomb_pair_at`, `w6_reduce_row_with_z_at`.
4. `eu_reinit` (`6218`) + `eu_sr_loop` (`6219..6233`) + top-level **`w6_euclid128_at`**,
   restoring `TargetBounds.Boundary stOut`, `Controller64.NativeView`, `CellLovasz64.Constants`,
   `PrefixSizeReduced stOut.b n`, exact lattice & determinant preservation, and strict
   `D'(pos+1) * g_0^2 = D(pos) * ‖π_{pos}(v)‖^2 < D(pos+1)`!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.ExecEuclid

open scoped BigOperators
open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellStaging64
open CellPlan64 CellInitializerSafety64 CellReduction64 LLLBounds LLLGeometry
open HermiteSVP.Bkz HermiteSVP.Bkz.Transport
open HermiteSVP.W6.Layout HermiteSVP.W6.Transport HermiteSVP.W6.Program
open HermiteSVP.W6.ExecBase HermiteSVP.W6.CellSafety HermiteSVP.W6.ExecCell HermiteSVP.W6.ExecLocal

/-! ## Section 1: 128-Bit Signed Helpers, Address Lemmas, & Math-to-Heap Bridges -/

def euBestXAddr (heap idx w : Nat) : Word := w6Addr heap (W6_BESTX_OFF + idx * 16 + w * 8)

def euReadBestX128 (s : State) (heap idx : Nat) : Int :=
  AluFast.s128 (s.getMem (euBestXAddr heap idx 1)) (s.getMem (euBestXAddr heap idx 0))

theorem eu_bestx_ok {idx w : Nat} (hidx : idx < 192) (hw : w < 2) :
    W6_BESTX_OFF + idx * 16 + w * 8 + 8 ≤ W6_EXTRA_BYTES ∧
    (W6_BESTX_OFF + idx * 16 + w * 8) % 8 = 0 := by
  have h1 : W6_BESTX_OFF = 605360 := rfl
  have h2 := w6_extra_bytes_val
  omega

private theorem w6Addr_rw {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {off : Nat} (hoff : off + 8 ≤ W6_EXTRA_BYTES) (halign : off % 8 = 0) :
    NormalizedQuotientSafety.ReadWrite (w6Image cfg) (some (w6ExtRegs cfg p k S a b))
      (w6Addr (w6Heap cfg p k a b) off) :=
  hs.w6_rw hkp hp hoff halign

private theorem w6EuZAddr_0 (heap idx : Nat) :
    w6EuZAddr heap idx 0 = w6Addr heap (W6_EUCLID_OFF + idx * 16) := by
  unfold w6EuZAddr; simp only [Nat.zero_mul, Nat.add_zero]

private theorem w6EuZAddr_1 (heap idx : Nat) :
    w6EuZAddr heap idx 1 = w6Addr heap (W6_EUCLID_OFF + idx * 16 + 8) := by
  unfold w6EuZAddr; simp only [Nat.one_mul]

private theorem eu_z0_ok {idx : Nat} (hidx : idx < 192) :
    W6_EUCLID_OFF + idx * 16 + 8 ≤ W6_EXTRA_BYTES ∧ (W6_EUCLID_OFF + idx * 16) % 8 = 0 := by
  simpa only [Nat.zero_mul, Nat.add_zero] using rrz_eu_z_ok hidx (by decide : 0 < 2)

private theorem eu_z1_ok {idx : Nat} (hidx : idx < 192) :
    W6_EUCLID_OFF + idx * 16 + 8 + 8 ≤ W6_EXTRA_BYTES ∧ (W6_EUCLID_OFF + idx * 16 + 8) % 8 = 0 := by
  simpa only [Nat.one_mul] using rrz_eu_z_ok hidx (by decide : 1 < 2)

private theorem eu_outputLimbs_mono_p {p₁ p₂ a b : Nat} (hp : p₁ ≤ p₂) :
    outputLimbs p₁ a b ≤ outputLimbs p₂ a b := by
  unfold outputLimbs
  apply (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).mpr
  have hbits : riscvDimensionEntryBits p₁ ≤ riscvDimensionEntryBits p₂ := by
    unfold riscvDimensionEntryBits
    have hq : p₁ ⌈/⌉ BASIS_DIMENSION_DIVISOR ≤ p₂ ⌈/⌉ BASIS_DIMENSION_DIVISOR :=
      (ceilDiv_le_iff_le_mul (by decide : 0 < BASIS_DIMENSION_DIVISOR)).mpr
        (hp.trans ((gc_mul_ceilDiv (by decide : 0 < BASIS_DIMENSION_DIVISOR)).le_u_l p₂))
    omega
  exact (by omega : _ ≤ riscvDimensionEntryBits p₂ + OUTPUT_DIMENSION_BITS + ((a ⌈/⌉ b).log2 + 1) + SIGN_BIT_COUNT).trans
    ((gc_mul_ceilDiv (by decide : 0 < WORD_BITS)).le_u_l _)

theorem eu_heap_lt {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim) :
    w6Heap cfg p k a b < 2 ^ 40 :=
  hs.heap_lt_2p40 hkp hp

theorem eu_addr_lt_2p63 {heap off : Nat} (hh : heap < 2 ^ 40) (hoff : off ≤ W6_EXTRA_BYTES) :
    heap + W6_BASE_OFF + off < 2 ^ 63 := by
  have h1 : W6_BASE_OFF = 297132359760 := rfl
  have h2 := w6_extra_bytes_val
  omega

theorem s128_toInt_lo_of_small {hi lo : Word} (hbd : |AluFast.s128 hi lo| < 2 ^ 63) :
    lo.toInt = AluFast.s128 hi lo := by
  unfold AluFast.s128 at hbd ⊢
  have hlo_lt := lo.isLt
  have hbd' := abs_lt.mp hbd
  rw [BitVec.toInt_eq_toNat_cond]
  split_ifs with hlt
  · have hhi0 : hi.toInt = 0 := by omega
    rw [hhi0]; omega
  · have hhi_m1 : hi.toInt = -1 := by omega
    rw [hhi_m1]; omega

theorem s128_of_nonneg_lt {hi lo : Word} {g : Nat} (hg : g < 2 ^ 63)
    (heq : AluFast.s128 hi lo = (g : Int)) :
    hi = 0#64 ∧ lo = BitVec.ofNat 64 g := by
  unfold AluFast.s128 at heq
  have hlo := lo.isLt
  have hhi0 : hi.toInt = 0 := by omega
  have hlo_eq : lo.toNat = g := by omega
  exact ⟨BitVec.eq_of_toInt_eq (by rw [hhi0]; decide),
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlo_eq])⟩

theorem s128_zero_hi_nat {g : Nat} (hg : g < 2 ^ 64) :
    AluFast.s128 0#64 (BitVec.ofNat 64 g) = (g : Int) := by
  unfold AluFast.s128
  rw [show (0#64).toInt = 0 by decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hg]; omega

theorem s128_sign_ge_zero_iff {hi lo : Word} :
    BitVec.slt hi 0#64 = false ↔ 0 ≤ AluFast.s128 hi lo := by
  have h1 : BitVec.slt hi 0#64 = false ↔ ¬ (hi.toInt < 0) := by
    rw [← Bool.not_eq_true, BitVec.slt_iff_toInt_lt, show (0#64).toInt = 0 by decide]
  rw [h1]; unfold AluFast.s128; have := lo.isLt; omega

theorem s128_or_zero_iff {hi lo : Word} :
    (lo ||| hi = 0#64) ↔ AluFast.s128 hi lo = 0 := by
  rw [bv_or_eq_zero_iff]
  constructor
  · rintro ⟨rfl, rfl⟩; unfold AluFast.s128; decide
  · intro h; unfold AluFast.s128 at h; have := lo.isLt
    have hhi0 : hi.toInt = 0 := by omega
    have hlo0 : lo.toNat = 0 := by omega
    exact ⟨BitVec.eq_of_toNat_eq (by rw [hlo0]; decide), BitVec.eq_of_toInt_eq (by rw [hhi0]; decide)⟩

theorem eu_z_addr_sub16 (heap i : Nat) (hi : 1 ≤ i) :
    w6EuZAddr heap i 0 + signExtend12 (BitVec.ofNat 12 4080) = w6EuZAddr heap (i - 1) 0 := by
  have hm16 : signExtend12 (BitVec.ofNat 12 4080) = -(16 : Word) := by decide
  rw [hm16, ← sub_eq_add_neg]; unfold w6EuZAddr w6Addr
  have h1 : heap + W6_BASE_OFF + (W6_EUCLID_OFF + i * 16 + 0 * 8) =
      (heap + W6_BASE_OFF + (W6_EUCLID_OFF + (i - 1) * 16 + 0 * 8)) + 16 := by omega
  rw [h1, BitVec.ofNat_add, show BitVec.ofNat 64 16 = (16 : Word) from rfl, add_sub_cancel_right]

theorem eu_z_addr_sub8 (heap i : Nat) (hi : 1 ≤ i) :
    w6EuZAddr heap i 0 + signExtend12 (BitVec.ofNat 12 4088) = w6EuZAddr heap (i - 1) 1 := by
  have hm8 : signExtend12 (BitVec.ofNat 12 4088) = -(8 : Word) := by decide
  rw [hm8, ← sub_eq_add_neg]; unfold w6EuZAddr w6Addr
  have h1 : heap + W6_BASE_OFF + (W6_EUCLID_OFF + i * 16 + 0 * 8) =
      (heap + W6_BASE_OFF + (W6_EUCLID_OFF + (i - 1) * 16 + 1 * 8)) + 8 := by omega
  rw [h1, BitVec.ofNat_add, show BitVec.ofNat 64 8 = (8 : Word) from rfl, add_sub_cancel_right]

theorem eu_z_addr_add0 (heap i : Nat) :
    w6EuZAddr heap i 0 + signExtend12 (BitVec.ofNat 12 0) = w6EuZAddr heap i 0 := by
  rw [signExtend12_ofNat_small (by decide : 0 < 2048), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

theorem eu_z_addr_add8 (heap i : Nat) :
    w6EuZAddr heap i 0 + signExtend12 (BitVec.ofNat 12 8) = w6EuZAddr heap i 1 := by
  rw [signExtend12_ofNat_small (by decide : 8 < 2048)]; unfold w6EuZAddr w6Addr
  rw [← BitVec.ofNat_add]; congr 1

theorem eu_bestx_addr_add0 (heap idx : Nat) :
    euBestXAddr heap idx 0 + signExtend12 (BitVec.ofNat 12 0) = euBestXAddr heap idx 0 := by
  rw [signExtend12_ofNat_small (by decide : 0 < 2048), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

theorem eu_bestx_addr_add8 (heap idx : Nat) :
    euBestXAddr heap idx 0 + signExtend12 (BitVec.ofNat 12 8) = euBestXAddr heap idx 1 := by
  rw [signExtend12_ofNat_small (by decide : 8 < 2048)]; unfold euBestXAddr w6Addr
  rw [← BitVec.ofNat_add]; congr 1

theorem eu_bestx_addr_add16 (heap idx : Nat) :
    euBestXAddr heap idx 0 + signExtend12 (BitVec.ofNat 12 16) = euBestXAddr heap (idx + 1) 0 := by
  rw [signExtend12_ofNat_small (by decide : 16 < 2048)]; unfold euBestXAddr w6Addr
  rw [← BitVec.ofNat_add]; congr 1; omega

theorem eu_z_addr_add16 (heap idx : Nat) :
    w6EuZAddr heap idx 0 + signExtend12 (BitVec.ofNat 12 16) = w6EuZAddr heap (idx + 1) 0 := by
  rw [signExtend12_ofNat_small (by decide : 16 < 2048)]; unfold w6EuZAddr w6Addr
  rw [← BitVec.ofNat_add]; congr 1; omega

/-- Heap-to-matrix realization invariant maintained across `eu_outer` (`i = l` down to `0`). -/
def EuclidHeapRel {n : Nat} (b0 bCur : Hex.Matrix Int n n) (pos i : Nat) (vals : Heap) : Prop :=
  (∀ r c : Fin n, vals (CellStaging64.basis r.1 c.1) = (bCur.row r)[c]) ∧
  (∀ r j : Fin n, r.1 ≤ pos + i → j.1 < r.1 →
    vals (CellStaging64.nu r.1 j.1) = Submission.W6.EuclidMath.scaledGsCoord b0 (bCur.row r) j) ∧
  (∀ k (hk : k ≤ n), vals (CellReduction64.determinant k) = Submission.W6.EuclidMath.detAt b0 k)

theorem nativeView_to_euclidHeapRel {n : Nat} {st0 : Core.State n n} {vals : Heap}
    (hvalid : st0.Valid) (hind : st0.b.independent)
    (hview : Controller64.NativeView (project vals) st0) (pos l : Nat) :
    EuclidHeapRel st0.b st0.b pos l vals := by
  refine ⟨fun r c => by
      have hb := hview.basis r c
      exact hb,
    fun r j _ hjr => by
      have hc := hview.coefficient r j hjr
      have hnu : ((Nu st0 r j : Int) : Rat) =
          ((D st0 j.succ : Int) : Rat) * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) r j := by
        have h := HexLLLTheory.lllState_ν_eq_coeffs st0 hvalid r.val j.val r.isLt j.isLt hjr
        change ((Nu st0 r j : Int) : Rat) = (st0.d.get j.succ : Rat) * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) r j at h
        simpa only [D, Int.ofNat_eq_natCast, Int.cast_natCast] using h
      have hD : D st0 j.succ = Submission.W6.EuclidMath.detAt st0.b (j.1 + 1) := by
        rw [Submission.W6.EuclidMath.detAt_eq st0.b (j.1 + 1) (by omega)]
        unfold D; exact_mod_cast hvalid.d_eq (j.1 + 1) (by omega)
      have hsc := Submission.W6.EuclidMath.scaledGsCoord_cast hind (st0.b.row r) (Submission.W6.EuclidMath.memLattice_row st0.b r) j
      have hcr : Submission.W6.EuclidMath.gsCoord st0.b (Submission.W6.EuclidMath.castVec (st0.b.row r)) j =
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) r j :=
        Submission.W6.EuclidMath.gsCoord_castRow hind r j
      have hR : ((vals (CellStaging64.nu r.1 j.1) : Int) : Rat) =
          (Submission.W6.EuclidMath.scaledGsCoord st0.b (st0.b.row r) j : Rat) := by
        have hv : vals (CellStaging64.nu r.1 j.1) = Nu st0 r j := hc
        rw [hv, hnu, hD, hsc, hcr]
      exact_mod_cast hR,
    fun k hk => by
      have hd := hview.determinant ⟨k, by omega⟩
      have hD : D st0 ⟨k, by omega⟩ = Submission.W6.EuclidMath.detAt st0.b k := by
        rw [Submission.W6.EuclidMath.detAt_eq st0.b k hk]
        unfold D; exact_mod_cast hvalid.d_eq k (by omega)
      exact hd.trans hD⟩

theorem scaledGsCoord_lincomb {n : Nat} {b0 : Hex.Matrix Int n n} (hind : b0.independent)
    {u1 u2 : _root_.Vector Int n} (hu1 : Hex.Matrix.memLattice b0 u1) (hu2 : Hex.Matrix.memLattice b0 u2)
    (a1 a2 : Int) (j : Fin n) :
    let w : _root_.Vector Int n := _root_.Vector.ofFn fun col => a1 * u1[col] + a2 * u2[col]
    Hex.Matrix.memLattice b0 w ∧
    Submission.W6.EuclidMath.scaledGsCoord b0 w j =
      a1 * Submission.W6.EuclidMath.scaledGsCoord b0 u1 j + a2 * Submission.W6.EuclidMath.scaledGsCoord b0 u2 j := by
  intro w
  obtain ⟨c1, hc1⟩ := hu1; obtain ⟨c2, hc2⟩ := hu2
  have hw_mem : Hex.Matrix.memLattice b0 w := by
    refine ⟨_root_.Vector.ofFn fun i => a1 * c1[i] + a2 * c2[i], ?_⟩
    apply _root_.Vector.ext; intro col hcol
    change ((_root_.Vector.ofFn (n := n) fun i => a1 * c1[i] + a2 * c2[i]) * b0)[(⟨col, hcol⟩ : Fin n)] = w[col]
    have h1 := congrArg (fun x : _root_.Vector Int n => x[col]) hc1
    have h2 := congrArg (fun x : _root_.Vector Int n => x[col]) hc2
    change (c1 * b0)[(⟨col, hcol⟩ : Fin n)] = u1[(⟨col, hcol⟩ : Fin n)] at h1
    change (c2 * b0)[(⟨col, hcol⟩ : Fin n)] = u2[(⟨col, hcol⟩ : Fin n)] at h2
    rw [Hex.Matrix.getElem_vecMul, HexMatrixTheory.dotProduct_eq] at h1 h2 ⊢
    unfold dotProduct at h1 h2 ⊢
    simp only [HexMatrixTheory.vectorEquiv_apply] at h1 h2 ⊢
    simp only [w, _root_.Vector.getElem_ofFn]; rw [← h1, ← h2]
    have hsum : ∑ i : Fin n, (b0.col ⟨col, hcol⟩)[i] * (a1 * c1[i] + a2 * c2[i]) =
        a1 * (∑ i : Fin n, (b0.col ⟨col, hcol⟩)[i] * c1[i]) +
        a2 * (∑ i : Fin n, (b0.col ⟨col, hcol⟩)[i] * c2[i]) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    convert hsum using 1
    refine Finset.sum_congr rfl fun i _ => by change _ * (_root_.Vector.ofFn _)[i.1] = _; rw [_root_.Vector.getElem_ofFn]
  refine ⟨hw_mem, ?_⟩
  have hcast : Submission.W6.EuclidMath.castVec w =
      (a1 : Rat) • Submission.W6.EuclidMath.castVec u1 + (a2 : Rat) • Submission.W6.EuclidMath.castVec u2 := by
    apply _root_.Vector.ext; intro col hcol
    simp only [Submission.W6.EuclidMath.castVec, w, _root_.Vector.getElem_map, _root_.Vector.getElem_ofFn,
      _root_.Vector.getElem_add, _root_.Vector.getElem_smul]; push_cast; rfl
  have hR : (Submission.W6.EuclidMath.scaledGsCoord b0 w j : Rat) =
      ((a1 * Submission.W6.EuclidMath.scaledGsCoord b0 u1 j + a2 * Submission.W6.EuclidMath.scaledGsCoord b0 u2 j : Int) : Rat) := by
    rw [Submission.W6.EuclidMath.scaledGsCoord_cast hind w hw_mem j, hcast,
      Submission.W6.EuclidMath.gsCoord_add, Submission.W6.EuclidMath.gsCoord_smul, Submission.W6.EuclidMath.gsCoord_smul]
    push_cast
    rw [Submission.W6.EuclidMath.scaledGsCoord_cast hind u1 ⟨c1, hc1⟩ j,
      Submission.W6.EuclidMath.scaledGsCoord_cast hind u2 ⟨c2, hc2⟩ j]
    ring
  exact_mod_cast hR

theorem scaledGsCoord_vecSubMul {n : Nat} {b0 : Hex.Matrix Int n n} (hind : b0.independent)
    {u : _root_.Vector Int n} (hu : Hex.Matrix.memLattice b0 u) (j r : Fin n) (q : Int) :
    Submission.W6.EuclidMath.scaledGsCoord b0 (Submission.W6.EuclidMath.vecSubMul u q (b0.row j)) r =
      Submission.W6.EuclidMath.scaledGsCoord b0 u r - q * Submission.W6.EuclidMath.scaledGsCoord b0 (b0.row j) r := by
  have h := (scaledGsCoord_lincomb hind hu (Submission.W6.EuclidMath.memLattice_row b0 j) 1 (-q) r).2
  have hw : (_root_.Vector.ofFn fun col => 1 * u[col] + (-q) * (b0.row j)[col]) =
      Submission.W6.EuclidMath.vecSubMul u q (b0.row j) := by
    apply _root_.Vector.ext; intro col hcol
    simp only [Submission.W6.EuclidMath.vecSubMul, _root_.Vector.getElem_ofFn]; ring
  rw [hw] at h; linarith only [h]

/-- Exact bridge from `W6EuclidMath` (`RrzMathSafe` / `rrzMathLoop`) to `W6ExecEuclidB` (`RrzLoopSafe` / `rrzLoopState`)! -/
theorem rrzMath_bridge {n pos g_val cnt : Nat} {b0 : Hex.Matrix Int n n}
    (hind : b0.independent) (hcnt : cnt ≤ n)
    (h : Heap) (u : _root_.Vector Int n) (hmem : Hex.Matrix.memLattice b0 u) (z : Nat → Int)
    (hB : ∀ j (hj : j < cnt) (c : Fin n), h (CellStaging64.basis j c.1) = (b0.row ⟨j, by omega⟩)[c])
    (hN : ∀ j (hj : j < cnt) (r : Nat) (hr : r < j),
      h (CellStaging64.nu j r) = Submission.W6.EuclidMath.scaledGsCoord b0 (b0.row ⟨j, by omega⟩) ⟨r, by omega⟩)
    (hD : ∀ j (hj : j < cnt), h (CellReduction64.determinant (j + 1)) = Submission.W6.EuclidMath.detAt b0 (j + 1))
    (hAB : ∀ c : Fin n, h (CellStaging64.activeBasis c.1) = u[c])
    (hAN : ∀ r (hr : r < cnt), h (CellStaging64.activeNu r) = Submission.W6.EuclidMath.scaledGsCoord b0 u ⟨r, by omega⟩)
    (hSafe : Submission.W6.EuclidMath.RrzMathSafe b0 pos g_val cnt u z) :
    let resH := rrzLoopState n pos g_val cnt (h, z)
    let resM := Submission.W6.EuclidMath.rrzMathLoop b0 pos g_val cnt (u, z)
    RrzLoopSafe n pos g_val cnt h z ∧
    (∀ c : Fin n, resH.1 (CellStaging64.activeBasis c.1) = resM.1[c]) ∧
    (∀ r (hr : r < cnt), resH.1 (CellStaging64.activeNu r) = Submission.W6.EuclidMath.scaledGsCoord b0 resM.1 ⟨r, by omega⟩) ∧
    resH.2 = resM.2 := by
  induction cnt generalizing h u z with
  | zero => exact ⟨trivial, hAB, fun _ hr => absurd hr (Nat.not_lt_zero _), rfl⟩
  | succ j ih =>
    have hj : j < n := by omega
    simp only [Submission.W6.EuclidMath.RrzMathSafe, hj, ↓reduceDIte] at hSafe
    simp only [Submission.W6.EuclidMath.rrzMathLoop, hj, ↓reduceDIte, rrzLoopState, RrzLoopSafe]
    have hD_j : h (CellReduction64.determinant (j + 1)) = Submission.W6.EuclidMath.detAt b0 (j + 1) := hD j (by omega)
    have hAN_j : h (CellStaging64.activeNu j) = Submission.W6.EuclidMath.scaledGsCoord b0 u ⟨j, hj⟩ := hAN j (by omega)
    have hq_eq : rrzQuot h j = Submission.W6.EuclidMath.nearestQuot (Submission.W6.EuclidMath.scaledGsCoord b0 u ⟨j, hj⟩) (Submission.W6.EuclidMath.detAt b0 (j + 1)) := by
      unfold rrzQuot Submission.W6.EuclidMath.nearestQuot; rw [hD_j, hAN_j]
    set q := Submission.W6.EuclidMath.nearestQuot (Submission.W6.EuclidMath.scaledGsCoord b0 u ⟨j, hj⟩) (Submission.W6.EuclidMath.detAt b0 (j + 1))
    set u' := if q = 0 then u else Submission.W6.EuclidMath.vecSubMul u q (b0.row ⟨j, hj⟩)
    set z' : Nat → Int := if q ≠ 0 ∧ g_val ≠ 0 ∧ pos ≤ j then Function.update z (j - pos) (z (j - pos) + (g_val : Int) * q) else z
    have hu'_mem : Hex.Matrix.memLattice b0 u' := by
      dsimp only [u']; split_ifs
      · exact hmem
      · exact Submission.W6.EuclidMath.memLattice_vecSubMul hmem ⟨j, hj⟩ q
    have hstep_B : ∀ j' (hj' : j' < j) (c : Fin n), (rrzStepHeap h j n) (CellStaging64.basis j' c.1) = (b0.row ⟨j', by omega⟩)[c] := fun j' hj' c => by
      unfold rrzStepHeap; split_ifs
      · exact hB j' (by omega) c
      · simp only [CellHeap64.assign, CellStaging64.activeNu, CellStaging64.basis, Cell.mk.injEq, reduceCtorEq, false_and, ↓reduceIte,
          rrzUpdNuFrom, rrzUpdBasisFrom]; exact hB j' (by omega) c
    have hstep_N : ∀ j' (hj' : j' < j) (r : Nat) (hr : r < j'),
        (rrzStepHeap h j n) (CellStaging64.nu j' r) = Submission.W6.EuclidMath.scaledGsCoord b0 (b0.row ⟨j', by omega⟩) ⟨r, by omega⟩ := fun j' hj' r hr => by
      unfold rrzStepHeap; split_ifs
      · exact hN j' (by omega) r hr
      · simp only [CellHeap64.assign, CellStaging64.activeNu, CellStaging64.nu, Cell.mk.injEq, reduceCtorEq, false_and, ↓reduceIte,
          rrzUpdNuFrom, rrzUpdBasisFrom]; exact hN j' (by omega) r hr
    have hstep_D : ∀ j' (hj' : j' < j), (rrzStepHeap h j n) (CellReduction64.determinant (j' + 1)) = Submission.W6.EuclidMath.detAt b0 (j' + 1) := fun j' hj' => by
      unfold rrzStepHeap; split_ifs
      · exact hD j' (by omega)
      · simp only [CellHeap64.assign, CellStaging64.activeNu, CellReduction64.determinant, Cell.mk.injEq, reduceCtorEq, false_and, ↓reduceIte,
          rrzUpdNuFrom, rrzUpdBasisFrom]; exact hD j' (by omega)
    have hstep_AB : ∀ c : Fin n, (rrzStepHeap h j n) (CellStaging64.activeBasis c.1) = u'[c] := fun c => by
      unfold rrzStepHeap; rw [hq_eq]; dsimp only [u']; split_ifs with hq0
      · exact hAB c
      · simp only [CellHeap64.assign, CellStaging64.activeNu, CellStaging64.activeBasis, Cell.mk.injEq, reduceCtorEq, false_and, ↓reduceIte,
          rrzUpdNuFrom, rrzUpdBasisFrom, Nat.zero_le, c.isLt, and_self]
        change h (CellStaging64.activeBasis c.1) - q * h (CellStaging64.basis j c.1) = (Submission.W6.EuclidMath.vecSubMul u q (b0.row ⟨j, hj⟩))[c.1]
        rw [hAB c, hB j (by omega) c]
        simp only [Submission.W6.EuclidMath.vecSubMul, _root_.Vector.getElem_ofFn]
    have hstep_AN : ∀ r (hr : r < j), (rrzStepHeap h j n) (CellStaging64.activeNu r) =
        Submission.W6.EuclidMath.scaledGsCoord b0 u' ⟨r, by omega⟩ := by
      intro r hr
      unfold rrzStepHeap; rw [hq_eq]; dsimp only [u']; split_ifs with hq0
      · exact hAN r (by omega)
      · simp only [CellHeap64.assign, CellStaging64.activeNu, CellStaging64.nu, Cell.mk.injEq, true_and,
          show r ≠ j by omega, rrzUpdNuFrom, rrzUpdBasisFrom, Nat.zero_le, hr, and_self, ↓reduceIte]
        change h (CellStaging64.activeNu r) - q * h (CellStaging64.nu j r) = _
        rw [hAN r (by omega), hN j (by omega) r hr, scaledGsCoord_vecSubMul hind hmem ⟨j, hj⟩ ⟨r, by omega⟩ q]
    have hstep_AN_j : (rrzStepHeap h j n) (CellStaging64.activeNu j) =
        Submission.W6.EuclidMath.scaledGsCoord b0 u' ⟨j, hj⟩ := by
      unfold rrzStepHeap; rw [hq_eq]; dsimp only [u']; split_ifs with hq0
      · exact hAN_j
      · simp only [CellHeap64.assign, CellStaging64.activeNu, CellReduction64.determinant, Cell.mk.injEq,
          rrzUpdNuFrom, rrzUpdBasisFrom, lt_irrefl, and_false, ↓reduceIte]
        change h (CellStaging64.activeNu j) - q * h (CellReduction64.determinant (j + 1)) = _
        rw [hAN_j, hD_j, scaledGsCoord_vecSubMul hind hmem ⟨j, hj⟩ ⟨j, hj⟩ q]
        have hdiag : Submission.W6.EuclidMath.scaledGsCoord b0 (b0.row ⟨j, hj⟩) ⟨j, hj⟩ = Submission.W6.EuclidMath.detAt b0 (j + 1) := by
          have hR : (Submission.W6.EuclidMath.scaledGsCoord b0 (b0.row ⟨j, hj⟩) ⟨j, hj⟩ : Rat) = (Submission.W6.EuclidMath.detAt b0 (j + 1) : Rat) := by
            rw [Submission.W6.EuclidMath.scaledGsCoord_cast hind _ (Submission.W6.EuclidMath.memLattice_row b0 _) ⟨j, hj⟩]
            change (Submission.W6.EuclidMath.detAt b0 (j + 1) : Rat) * Submission.W6.EuclidMath.gsCoord b0 (Submission.W6.EuclidMath.castRow b0 ⟨j, hj⟩) ⟨j, hj⟩ = _
            rw [Submission.W6.EuclidMath.gsCoord_castRow hind ⟨j, hj⟩ ⟨j, hj⟩]
            unfold Submission.W6.EuclidMath.gsMu
            rw [Hex.GramSchmidt.Int.coeffs_diag b0 j hj, mul_one]
          exact_mod_cast hR
        rw [hdiag]
    have hrec := ih (by omega) (rrzStepHeap h j n) u' hu'_mem z' hstep_B hstep_N hstep_D hstep_AB hstep_AN hSafe.2.2.2.2.2
    -- Note `rrzLoopState` for `cnt = j` never modifies `activeNu j`!
    have hAN_j_pres : ∀ (m : Nat) (h1 : Heap) (z1 : Nat → Int), m ≤ j →
        (rrzLoopState n pos g_val m (h1, z1)).1 (CellStaging64.activeNu j) = h1 (CellStaging64.activeNu j) := by
      intro m; induction m with
      | zero => intro _ _ _; rfl
      | succ m' ihm =>
        intro h1 z1 hm; simp only [rrzLoopState]
        rw [ihm _ _ (by omega)]; unfold rrzStepHeap; split_ifs
        · rfl
        · simp only [CellHeap64.assign, CellStaging64.activeNu, Cell.mk.injEq, true_and,
            show j ≠ m' by omega, rrzUpdNuFrom, rrzUpdBasisFrom, Nat.zero_le,
            show ¬ (j < m') by omega, and_false, ↓reduceIte]
    -- And `rrzMathLoop` for `cnt = j` preserves `gsCoord` at `j` (hence `scaledGsCoord` at `j`)!
    have hAN_j_math : ∀ (m : Nat) (u1 : _root_.Vector Int n) (z1 : Nat → Int), m ≤ j →
        Hex.Matrix.memLattice b0 u1 →
        Submission.W6.EuclidMath.scaledGsCoord b0 (Submission.W6.EuclidMath.rrzMathLoop b0 pos g_val m (u1, z1)).1 ⟨j, hj⟩ =
        Submission.W6.EuclidMath.scaledGsCoord b0 u1 ⟨j, hj⟩ := by
      intro m; induction m with
      | zero => intro _ _ _ _; rfl
      | succ m' ihm =>
        intro u1 z1 hm hu1; simp only [Submission.W6.EuclidMath.rrzMathLoop, show m' < n by omega, ↓reduceDIte]
        have hnu1 : ((Submission.W6.EuclidMath.detAt b0 (m' + 1) : Rat) *
            Submission.W6.EuclidMath.gsCoord b0 (Submission.W6.EuclidMath.castVec u1) ⟨m', by omega⟩).num =
            Submission.W6.EuclidMath.scaledGsCoord b0 u1 ⟨m', by omega⟩ := rfl
        rw [hnu1]
        set q1 := Submission.W6.EuclidMath.nearestQuot (Submission.W6.EuclidMath.scaledGsCoord b0 u1 ⟨m', by omega⟩) (Submission.W6.EuclidMath.detAt b0 (m' + 1))
        by_cases hq1 : q1 = 0
        · simp only [hq1, ↓reduceIte]; exact ihm u1 _ (by omega) hu1
        · simp only [hq1, ↓reduceIte]
          rw [ihm _ _ (by omega) (Submission.W6.EuclidMath.memLattice_vecSubMul hu1 ⟨m', by omega⟩ q1),
            scaledGsCoord_vecSubMul hind hu1 ⟨m', by omega⟩ ⟨j, hj⟩ q1]
          have hup : Submission.W6.EuclidMath.scaledGsCoord b0 (b0.row ⟨m', by omega⟩) ⟨j, hj⟩ = 0 := by
            have hR : (Submission.W6.EuclidMath.scaledGsCoord b0 (b0.row ⟨m', by omega⟩) ⟨j, hj⟩ : Rat) = 0 := by
              rw [Submission.W6.EuclidMath.scaledGsCoord_cast hind _ (Submission.W6.EuclidMath.memLattice_row b0 _) ⟨j, hj⟩]
              change (Submission.W6.EuclidMath.detAt b0 (j + 1) : Rat) * Submission.W6.EuclidMath.gsCoord b0 (Submission.W6.EuclidMath.castRow b0 ⟨m', by omega⟩) ⟨j, hj⟩ = 0
              rw [Submission.W6.EuclidMath.gsCoord_castRow hind ⟨m', by omega⟩ ⟨j, hj⟩]
              unfold Submission.W6.EuclidMath.gsMu
              rw [Hex.GramSchmidt.Int.coeffs_upper b0 m' j (by omega) hj (by omega), mul_zero]
            exact_mod_cast hR
          rw [hup, mul_zero, sub_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hq_eq, hD_j, hAN_j]
      refine ⟨hSafe.1, hSafe.2.1, hSafe.2.2.1, hSafe.2.2.2.1, fun hne => ?_, hrec.1⟩
      have hq := hSafe.2.2.2.2.1 hne
      refine ⟨hq.1, fun c hc => ?_, fun r hr => ?_, hq.2.2.2⟩
      · rw [hAB ⟨c, hc⟩, hB j (by omega) ⟨c, hc⟩]; exact hq.2.1 ⟨c, hc⟩
      · rw [hAN r (by omega), hN j (by omega) r hr]; exact hq.2.2.1 r hr
    · rw [hq_eq]; exact hrec.2.1
    · intro r hr
      rw [hq_eq]
      by_cases hrj : r < j
      · exact hrec.2.2.1 r hrj
      · have heq : r = j := by omega
        subst r
        rw [hAN_j_pres j (rrzStepHeap h j n) z' le_rfl, hstep_AN_j]
        exact (hAN_j_math j u' z' le_rfl hu'_mem).symm
    · rw [hq_eq]; exact hrec.2.2.2

/-! ## Section 2: Pure-ALU Slices & Setup Loops (`eu_copy`, `eu_find_l`, `eu_neg_loop`) -/

/-! ### Fast O(1) code-lookup table for `blkEuclid128[1422..1586]` (`6069..6233`) -/

private def euTopBlk0 : Nat → Instr
  | 0 => .SD .x28 .x1 (BitVec.ofNat 12 176)
  | 1 => .LD .x2 .x28 (BitVec.ofNat 12 184)
  | 2 => .LUI .x3 (BitVec.ofNat 20 148)
  | 3 => .ADDI .x3 .x3 (BitVec.ofNat 12 3248)
  | 4 => .ADD .x3 .x28 .x3
  | 5 => .LUI .x4 (BitVec.ofNat 20 151)
  | 6 => .ADDI .x4 .x4 (BitVec.ofNat 12 3256)
  | 7 => .ADD .x4 .x28 .x4
  | 8 => .SLLI .x5 .x2 (BitVec.ofNat 6 4)
  | 9 => .ADD .x5 .x3 .x5
  | 10 => .LD .x6 .x3 (BitVec.ofNat 12 0)
  | 11 => .LD .x7 .x3 (BitVec.ofNat 12 8)
  | 12 => .SD .x4 .x6 (BitVec.ofNat 12 0)
  | 13 => .SD .x4 .x7 (BitVec.ofNat 12 8)
  | 14 => .ADDI .x3 .x3 (BitVec.ofNat 12 16)
  | 15 => .ADDI .x4 .x4 (BitVec.ofNat 12 16)
  | _ => .ADDI .x0 .x0 0#12

private def euTopBlk1 : Nat → Instr
  | 0 => .BLT .x3 .x5 (BitVec.ofNat 13 8168)
  | 1 => .LD .x2 .x28 (BitVec.ofNat 12 184)
  | 2 => .ADDI .x2 .x2 (BitVec.ofNat 12 4095)
  | 3 => .BGE .x0 .x2 (BitVec.ofNat 13 520)
  | 4 => .SLLI .x3 .x2 (BitVec.ofNat 6 4)
  | 5 => .LUI .x4 (BitVec.ofNat 20 151)
  | 6 => .ADDI .x4 .x4 (BitVec.ofNat 12 3256)
  | 7 => .ADD .x4 .x28 .x4
  | 8 => .ADD .x4 .x4 .x3
  | 9 => .LD .x6 .x4 (BitVec.ofNat 12 0)
  | 10 => .LD .x7 .x4 (BitVec.ofNat 12 8)
  | 11 => .OR .x5 .x6 .x7
  | 12 => .BNE .x5 .x0 (BitVec.ofNat 13 12)
  | 13 => .ADDI .x2 .x2 (BitVec.ofNat 12 4095)
  | 14 => .JAL .x0 (BitVec.ofNat 21 2097108)
  | 15 => .LUI .x31 (BitVec.ofNat 20 152)
  | _ => .ADDI .x0 .x0 0#12

private def euTopBlk2 : Nat → Instr
  | 0 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | 1 => .ADD .x31 .x28 .x31
  | 2 => .SD .x31 .x2 (BitVec.ofNat 12 40)
  | 3 => .BGE .x7 .x0 (BitVec.ofNat 13 72)
  | 4 => .ADDI .x3 .x0 (BitVec.ofNat 12 0)
  | 5 => .BLT .x2 .x3 (BitVec.ofNat 13 64)
  | 6 => .SLLI .x5 .x3 (BitVec.ofNat 6 4)
  | 7 => .LUI .x4 (BitVec.ofNat 20 151)
  | 8 => .ADDI .x4 .x4 (BitVec.ofNat 12 3256)
  | 9 => .ADD .x4 .x28 .x4
  | 10 => .ADD .x4 .x4 .x5
  | 11 => .LD .x6 .x4 (BitVec.ofNat 12 0)
  | 12 => .LD .x7 .x4 (BitVec.ofNat 12 8)
  | 13 => .SLTU .x8 .x0 .x6
  | 14 => .SUB .x6 .x0 .x6
  | 15 => .SUB .x7 .x0 .x7
  | _ => .ADDI .x0 .x0 0#12

private def euTopBlk3 : Nat → Instr
  | 0 => .SUB .x7 .x7 .x8
  | 1 => .SD .x4 .x6 (BitVec.ofNat 12 0)
  | 2 => .SD .x4 .x7 (BitVec.ofNat 12 8)
  | 3 => .ADDI .x3 .x3 (BitVec.ofNat 12 1)
  | 4 => .JAL .x0 (BitVec.ofNat 21 2097092)
  | 5 => .LUI .x2 (BitVec.ofNat 20 152)
  | 6 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 7 => .ADD .x2 .x28 .x2
  | 8 => .LD .x2 .x2 (BitVec.ofNat 12 40)
  | 9 => .BGE .x0 .x2 (BitVec.ofNat 13 368)
  | 10 => .SLLI .x3 .x2 (BitVec.ofNat 6 4)
  | 11 => .LUI .x4 (BitVec.ofNat 20 151)
  | 12 => .ADDI .x4 .x4 (BitVec.ofNat 12 3256)
  | 13 => .ADD .x4 .x28 .x4
  | 14 => .ADD .x4 .x4 .x3
  | 15 => .LD .x11 .x4 (BitVec.ofNat 12 0)
  | _ => .ADDI .x0 .x0 0#12

private def euTopBlk4 : Nat → Instr
  | 0 => .LD .x10 .x4 (BitVec.ofNat 12 4080)
  | 1 => .LD .x12 .x4 (BitVec.ofNat 12 4088)
  | 2 => .OR .x5 .x10 .x12
  | 3 => .BNE .x5 .x0 (BitVec.ofNat 13 44)
  | 4 => .SD .x4 .x11 (BitVec.ofNat 12 4080)
  | 5 => .SD .x4 .x0 (BitVec.ofNat 12 4088)
  | 6 => .SD .x4 .x0 (BitVec.ofNat 12 0)
  | 7 => .SD .x4 .x0 (BitVec.ofNat 12 8)
  | 8 => .LD .x6 .x28 (BitVec.ofNat 12 64)
  | 9 => .ADD .x11 .x6 .x2
  | 10 => .ADDI .x10 .x11 (BitVec.ofNat 12 4095)
  | 11 => .ADDI .x12 .x10 (BitVec.ofNat 12 0)
  | 12 => .JAL .x1 (BitVec.ofNat 21 2091376)
  | 13 => .JAL .x0 (BitVec.ofNat 21 248)
  | 14 => .JAL .x1 (BitVec.ofNat 21 2091244)
  | 15 => .LUI .x31 (BitVec.ofNat 20 152)
  | _ => .ADDI .x0 .x0 0#12

private def euTopBlk5 : Nat → Instr
  | 0 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | 1 => .ADD .x31 .x28 .x31
  | 2 => .SD .x31 .x10 (BitVec.ofNat 12 32)
  | 3 => .LUI .x31 (BitVec.ofNat 20 152)
  | 4 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | 5 => .ADD .x31 .x28 .x31
  | 6 => .SD .x31 .x11 (BitVec.ofNat 12 0)
  | 7 => .LUI .x31 (BitVec.ofNat 20 152)
  | 8 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | 9 => .ADD .x31 .x28 .x31
  | 10 => .SD .x31 .x12 (BitVec.ofNat 12 8)
  | 11 => .LUI .x31 (BitVec.ofNat 20 152)
  | 12 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | 13 => .ADD .x31 .x28 .x31
  | 14 => .SD .x31 .x13 (BitVec.ofNat 12 16)
  | 15 => .LUI .x31 (BitVec.ofNat 20 152)
  | _ => .ADDI .x0 .x0 0#12

private def euTopBlk6 : Nat → Instr
  | 0 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | 1 => .ADD .x31 .x28 .x31
  | 2 => .SD .x31 .x14 (BitVec.ofNat 12 24)
  | 3 => .LUI .x2 (BitVec.ofNat 20 152)
  | 4 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 5 => .ADD .x2 .x28 .x2
  | 6 => .LD .x2 .x2 (BitVec.ofNat 12 40)
  | 7 => .SLLI .x3 .x2 (BitVec.ofNat 6 4)
  | 8 => .LUI .x4 (BitVec.ofNat 20 151)
  | 9 => .ADDI .x4 .x4 (BitVec.ofNat 12 3256)
  | 10 => .ADD .x4 .x28 .x4
  | 11 => .ADD .x4 .x4 .x3
  | 12 => .SD .x4 .x10 (BitVec.ofNat 12 4080)
  | 13 => .SD .x4 .x0 (BitVec.ofNat 12 4088)
  | 14 => .SD .x4 .x0 (BitVec.ofNat 12 0)
  | 15 => .SD .x4 .x0 (BitVec.ofNat 12 8)
  | _ => .ADDI .x0 .x0 0#12

private def euTopBlk7 : Nat → Instr
  | 0 => .LD .x6 .x28 (BitVec.ofNat 12 64)
  | 1 => .ADD .x11 .x6 .x2
  | 2 => .ADDI .x10 .x11 (BitVec.ofNat 12 4095)
  | 3 => .ADDI .x12 .x10 (BitVec.ofNat 12 0)
  | 4 => .JAL .x1 (BitVec.ofNat 21 2092012)
  | 5 => .LUI .x2 (BitVec.ofNat 20 152)
  | 6 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 7 => .ADD .x2 .x28 .x2
  | 8 => .LD .x2 .x2 (BitVec.ofNat 12 40)
  | 9 => .LD .x6 .x28 (BitVec.ofNat 12 64)
  | 10 => .ADD .x10 .x6 .x2
  | 11 => .ADDI .x11 .x10 (BitVec.ofNat 12 4095)
  | 12 => .ADDI .x12 .x0 (BitVec.ofNat 12 0)
  | 13 => .JAL .x1 (BitVec.ofNat 21 2094080)
  | 14 => .LUI .x2 (BitVec.ofNat 20 152)
  | 15 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | _ => .ADDI .x0 .x0 0#12

private def euTopBlk8 : Nat → Instr
  | 0 => .ADD .x2 .x28 .x2
  | 1 => .LD .x2 .x2 (BitVec.ofNat 12 40)
  | 2 => .LD .x6 .x28 (BitVec.ofNat 12 64)
  | 3 => .ADD .x10 .x6 .x2
  | 4 => .ADDI .x10 .x10 (BitVec.ofNat 12 4095)
  | 5 => .ADDI .x11 .x10 (BitVec.ofNat 12 0)
  | 6 => .LUI .x12 (BitVec.ofNat 20 152)
  | 7 => .ADDI .x12 .x12 (BitVec.ofNat 12 2232)
  | 8 => .ADD .x12 .x28 .x12
  | 9 => .LD .x12 .x12 (BitVec.ofNat 12 32)
  | 10 => .JAL .x1 (BitVec.ofNat 21 2094028)
  | 11 => .LUI .x2 (BitVec.ofNat 20 152)
  | 12 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 13 => .ADD .x2 .x28 .x2
  | 14 => .LD .x2 .x2 (BitVec.ofNat 12 40)
  | 15 => .ADDI .x2 .x2 (BitVec.ofNat 12 4095)
  | _ => .ADDI .x0 .x0 0#12

private def euTopBlk9 : Nat → Instr
  | 0 => .LUI .x31 (BitVec.ofNat 20 152)
  | 1 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | 2 => .ADD .x31 .x28 .x31
  | 3 => .SD .x31 .x2 (BitVec.ofNat 12 40)
  | 4 => .JAL .x0 (BitVec.ofNat 21 2096772)
  | 5 => .JAL .x1 (BitVec.ofNat 21 2086844)
  | 6 => .LD .x2 .x28 (BitVec.ofNat 12 64)
  | 7 => .LD .x3 .x28 (BitVec.ofNat 12 48)
  | 8 => .SD .x28 .x2 (BitVec.ofNat 12 120)
  | 9 => .SD .x28 .x3 (BitVec.ofNat 12 128)
  | 10 => .LD .x10 .x28 (BitVec.ofNat 12 120)
  | 11 => .LD .x11 .x28 (BitVec.ofNat 12 128)
  | 12 => .BGE .x10 .x11 (BitVec.ofNat 13 28)
  | 13 => .BEQ .x10 .x0 (BitVec.ofNat 13 8)
  | 14 => .JAL .x1 (BitVec.ofNat 21 2086824)
  | 15 => .LD .x2 .x28 (BitVec.ofNat 12 120)
  | _ => .ADDI .x0 .x0 0#12

private def euTopBlk10 : Nat → Instr
  | 0 => .ADDI .x2 .x2 (BitVec.ofNat 12 1)
  | 1 => .SD .x28 .x2 (BitVec.ofNat 12 120)
  | 2 => .JAL .x0 (BitVec.ofNat 21 2097120)
  | 3 => .LD .x1 .x28 (BitVec.ofNat 12 176)
  | 4 => .JALR .x0 .x1 (BitVec.ofNat 12 0)
  | _ => .ADDI .x0 .x0 0#12

private def euTopInstr (k : Nat) : Instr :=
  match k / 16 with
  | 0 => euTopBlk0 (k % 16)
  | 1 => euTopBlk1 (k % 16)
  | 2 => euTopBlk2 (k % 16)
  | 3 => euTopBlk3 (k % 16)
  | 4 => euTopBlk4 (k % 16)
  | 5 => euTopBlk5 (k % 16)
  | 6 => euTopBlk6 (k % 16)
  | 7 => euTopBlk7 (k % 16)
  | 8 => euTopBlk8 (k % 16)
  | 9 => euTopBlk9 (k % 16)
  | 10 => euTopBlk10 (k % 16)
  | _ => .ADDI .x0 .x0 0#12

private theorem blkEuclid128_len : blkEuclid128.length = 1587 := rfl

private theorem blkEuclidTop_eq :
    blkEuclid128.drop 1422 = List.ofFn (fun i : Fin 165 => euTopInstr i.1) := rfl

private theorem eu_code_at (cfg : W6Config) (idx k : Nat) (hidx : idx = 6069 + k)
    (hk : k < 165) (op : Instr) (hop : euTopInstr k = op) :
    ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base op) := by
  have hk2 : 1422 + k < blkEuclid128.length := by rw [blkEuclid128_len]; omega
  refine w6_code_euclid128_at cfg idx (1422 + k) (by omega) hk2 op ?_
  have hdrop := congrArg (fun l => l[k]?) blkEuclidTop_eq
  rw [List.getElem?_drop, List.getElem?_eq_getElem hk2,
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hk), List.getElem_ofFn] at hdrop
  exact (Option.some.inj hdrop).trans hop

private theorem eu_code_slice (cfg : W6Config) (k len : Nat) (hlen : k + len ≤ 165)
    (ops : List Instr) (hops : List.ofFn (fun i : Fin len => euTopInstr (k + i.1)) = ops) :
    ∀ j (hj : j < ops.length),
      ((w6Image cfg).code[(6069 + k) + j]?).bind decodeInstruction = some (.base ops[j]) := by
  intro j hj
  subst hops
  have hj' : j < len := by simpa only [List.length_ofFn] using hj
  simpa only [List.getElem_ofFn] using
    eu_code_at cfg ((6069 + k) + j) (k + j) (by omega) (by omega) (euTopInstr (k + j)) rfl

private def eu_copy_setup : List Instr :=
  [.LUI .x3 (BitVec.ofNat 20 148), .ADDI .x3 .x3 (BitVec.ofNat 12 3248), .ADD .x3 .x28 .x3,
   .LUI .x4 (BitVec.ofNat 20 151), .ADDI .x4 .x4 (BitVec.ofNat 12 3256), .ADD .x4 .x28 .x4,
   .SLLI .x5 .x2 (BitVec.ofNat 6 4), .ADD .x5 .x3 .x5]
private theorem eu_copy_setup_eq : List.ofFn (fun i : Fin 8 => euTopInstr (2 + i.1)) = eu_copy_setup := rfl

private def eu_z_ptr_x3 : List Instr :=
  [.SLLI .x3 .x2 (BitVec.ofNat 6 4), .LUI .x4 (BitVec.ofNat 20 151), .ADDI .x4 .x4 (BitVec.ofNat 12 3256),
   .ADD .x4 .x28 .x4, .ADD .x4 .x4 .x3]
private theorem eu_z_ptr_find_eq : List.ofFn (fun i : Fin 5 => euTopInstr (20 + i.1)) = eu_z_ptr_x3 := rfl
private theorem eu_z_ptr_outer_eq : List.ofFn (fun i : Fin 5 => euTopInstr (58 + i.1)) = eu_z_ptr_x3 := rfl
private theorem eu_z_ptr_bez_eq : List.ofFn (fun i : Fin 5 => euTopInstr (103 + i.1)) = eu_z_ptr_x3 := rfl

private def eu_z_ptr_neg : List Instr :=
  [.SLLI .x5 .x3 (BitVec.ofNat 6 4), .LUI .x4 (BitVec.ofNat 20 151), .ADDI .x4 .x4 (BitVec.ofNat 12 3256),
   .ADD .x4 .x28 .x4, .ADD .x4 .x4 .x5]
private theorem eu_z_ptr_neg_eq : List.ofFn (fun i : Fin 5 => euTopInstr (38 + i.1)) = eu_z_ptr_neg := rfl

private def eu_neg_alu : List Instr :=
  [.SLTU .x8 .x0 .x6, .SUB .x6 .x0 .x6, .SUB .x7 .x0 .x7, .SUB .x7 .x7 .x8]
private theorem eu_neg_alu_eq : List.ofFn (fun i : Fin 4 => euTopInstr (45 + i.1)) = eu_neg_alu := rfl

private theorem eu_bestx_const :
    (((BitVec.ofNat 20 148).zeroExtend 32 <<< 12).signExtend 64) + signExtend12 (BitVec.ofNat 12 3248) =
    BitVec.ofNat 64 W6_BESTX_OFF := by decide

private theorem eu_euclid_const :
    (((BitVec.ofNat 20 151).zeroExtend 32 <<< 12).signExtend 64) + signExtend12 (BitVec.ofNat 12 3256) =
    BitVec.ofNat 64 W6_EUCLID_OFF := by decide

private theorem eu_z_ptr_bv (heap idx : Nat) (hidx : idx < 192) :
    BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EUCLID_OFF + (BitVec.ofNat 64 idx <<< 4) =
    w6EuZAddr heap idx 0 := by
  rw [show (BitVec.ofNat 64 idx <<< 4) = BitVec.ofNat 64 (idx * 16) by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]]
  unfold w6EuZAddr w6Addr; rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega

private theorem eu_bestx_end_bv (heap s_eff : Nat) (hs : s_eff < 192) :
    BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_BESTX_OFF + (BitVec.ofNat 64 s_eff <<< 4) =
    euBestXAddr heap s_eff 0 := by
  rw [show (BitVec.ofNat 64 s_eff <<< 4) = BitVec.ofNat 64 (s_eff * 16) by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]]
  unfold euBestXAddr w6Addr; rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega

/-- `eu_copy` loop (`6079 → 6086`): copies `bestX[idx..s_eff-1] → euZ[idx..s_eff-1]` (128-bit signed words). -/
private theorem eu_copy_loop_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (s_eff idx : Nat) (hs_lt : s_eff ≤ 175) (hidx : idx < s_eff)
    (s : State) (vals : Heap) (hpc : s.pc = pcAt 6079)
    (hx3 : s.getReg .x3 = euBestXAddr (w6Heap cfg p k a b) idx 0)
    (hx4 : s.getReg .x4 = w6EuZAddr (w6Heap cfg p k a b) idx 0)
    (hx5 : s.getReg .x5 = euBestXAddr (w6Heap cfg p k a b) s_eff 0)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) vals) :
    let heap := w6Heap cfg p k a b
    ∃ t st cy,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt 6086 ∧
      Realizes t heap vals ∧
      ControlFrame s t heap ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r) ∧
      (∀ q, idx ≤ q → q < s_eff → readEuZ128 t heap q = euReadBestX128 s heap q) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES →
        (off < W6_EUCLID_OFF + idx * 16 ∨ W6_EUCLID_OFF + s_eff * 16 ≤ off) →
        t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
      st ≤ 7 * (s_eff - idx) ∧ cy ≤ 7 * (s_eff - idx) := by
  intro heap
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := hf.2.2.2.1
  have hhh : heap < 2 ^ 40 := eu_heap_lt hs hkp hp
  generalize hrem : s_eff - idx = rem
  induction rem generalizing idx s with
  | zero => omega
  | succ rem' ih =>
    have hbx0 := eu_bestx_ok (by omega : idx < 192) (by decide : 0 < 2)
    have hbx1 := eu_bestx_ok (by omega : idx < 192) (by decide : 1 < 2)
    have hz0 := rrz_eu_z_ok (by omega : idx < 192) (by decide : 0 < 2)
    have hz1 := rrz_eu_z_ok (by omega : idx < 192) (by decide : 1 < 2)
    let lo := s.getMem (euBestXAddr heap idx 0)
    let hi := s.getMem (euBestXAddr heap idx 1)
    have c0 := w6_step_ld (regions := regs) (by decide) .x6 .x3 _
      (eu_code_at cfg 6079 10 rfl (by decide) _ rfl) s hpc
      (by rw [hx3]; exact eu_bestx_addr_add0 heap idx) (w6Addr_rw hs hkp hp hbx0.1 hbx0.2) rfl
    let u1 := (s.setReg .x6 lo).setPC (pcAt 6080)
    have c1 := w6_step_ld (regions := regs) (by decide) .x7 .x3 _
      (eu_code_at cfg 6080 11 rfl (by decide) _ rfl) u1 rfl
      (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx3, heap]; exact eu_bestx_addr_add8 heap idx)
      (w6Addr_rw hs hkp hp hbx1.1 hbx1.2) (by simp only [u1, getMem_setPC, getMem_setReg]; rfl)
    let u2 := (u1.setReg .x7 hi).setPC (pcAt 6081)
    have c2 := w6_step_sd (regions := regs) (by decide) .x4 .x6 _
      (eu_code_at cfg 6081 12 rfl (by decide) _ rfl) u2 rfl
      (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx4, heap]; exact eu_z_addr_add0 heap idx)
      (w6Addr_rw hs hkp hp hz0.1 hz0.2)
      (val := lo) (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let u3 := (u2.setMem (w6EuZAddr heap idx 0) lo).setPC (pcAt 6082)
    have c3 := w6_step_sd (regions := regs) (by decide) .x4 .x7 _
      (eu_code_at cfg 6082 13 rfl (by decide) _ rfl) u3 rfl
      (by simp only [u3, u2, u1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx4, heap]; exact eu_z_addr_add8 heap idx)
      (w6Addr_rw hs hkp hp hz1.1 hz1.2)
      (val := hi) (by simp only [u3, u2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let u4 := (u3.setMem (w6EuZAddr heap idx 1) hi).setPC (pcAt 6083)
    have c4 := w6_step_addi (regions := regs) (by decide) .x3 .x3 _
      (eu_code_at cfg 6083 14 rfl (by decide) _ rfl) u4 rfl
      (val := euBestXAddr heap (idx + 1) 0)
      (by simp only [u4, u3, u2, u1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx3, heap]; exact eu_bestx_addr_add16 heap idx)
    let u5 := (u4.setReg .x3 (euBestXAddr heap (idx + 1) 0)).setPC (pcAt 6084)
    have c5 := w6_step_addi (regions := regs) (by decide) .x4 .x4 _
      (eu_code_at cfg 6084 15 rfl (by decide) _ rfl) u5 rfl
      (val := w6EuZAddr heap (idx + 1) 0)
      (by simp only [u5, u4, u3, u2, u1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx4, heap]; exact eu_z_addr_add16 heap idx)
    let u6 := (u5.setReg .x4 (w6EuZAddr heap (idx + 1) 0)).setPC (pcAt 6085)
    have hu6_real : Realizes u6 heap vals :=
      realizes_of_memory (realizes_of_setMem_w6Addr (s := u3) (v := hi) hsp hz1.1
        (realizes_of_memory (realizes_of_setMem_w6Addr (s := u2) (v := lo) hsp hz0.1
          (realizes_of_memory hreal (by simp only [u2, u1, mem_setPC, mem_setReg_eq]))) (by simp only [u3, mem_setPC, w6EuZAddr, Nat.zero_mul, Nat.add_zero])))
        (by simp only [u6, u5, u4, mem_setPC, mem_setReg_eq, w6EuZAddr, Nat.one_mul])
    have hu6_ctrl : ControlFrame s u6 heap := fun slot hsl => by
      simp only [u6, u5, u4, u3, u2, u1, getMem_setPC, getMem_setReg, w6EuZAddr, Nat.zero_mul, Nat.add_zero, Nat.one_mul]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp hz1.1 hsl), getMem_setPC,
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp hz0.1 hsl), getMem_setPC, getMem_setReg, getMem_setPC, getMem_setReg]
    have hu6_out : ∀ off, off + 8 ≤ W6_EXTRA_BYTES →
        off ≠ W6_EUCLID_OFF + idx * 16 + 0 * 8 → off ≠ W6_EUCLID_OFF + idx * 16 + 1 * 8 →
        u6.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff h0 h1 => by
      simp only [u6, u5, u4, u3, u2, u1, getMem_setPC, getMem_setReg, w6EuZAddr, Nat.zero_mul, Nat.add_zero, Nat.one_mul]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff hz1.1 (by omega)), getMem_setPC,
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff hz0.1 (by omega)), getMem_setPC, getMem_setReg, getMem_setPC, getMem_setReg]
    have hslt : BitVec.slt (euBestXAddr heap (idx + 1) 0) (euBestXAddr heap s_eff 0) = decide (idx + 1 < s_eff) := by
      unfold euBestXAddr w6Addr
      rw [rrz_slt_small (eu_addr_lt_2p63 hhh (by have h1 : W6_BESTX_OFF = 605360 := rfl; have h2 := w6_extra_bytes_val; omega))
        (eu_addr_lt_2p63 hhh (by have h1 : W6_BESTX_OFF = 605360 := rfl; have h2 := w6_extra_bytes_val; omega))]
      exact decide_eq_decide.mpr (by omega)
    have hstep_z : readEuZ128 u6 heap idx = euReadBestX128 s heap idx := by
      unfold readEuZ128 euReadBestX128
      have hne01 : w6EuZAddr heap idx 0 ≠ w6EuZAddr heap idx 1 := w6Addr_ne_of_ne hsp hz0.1 hz1.1 (by omega)
      simp only [u6, u5, u4, u3, getMem_setPC, getMem_setReg, MachineState.getMem_setMem_eq]
      rw [getMem_setMem_ne _ _ _ _ hne01, getMem_setPC, MachineState.getMem_setMem_eq]
    have c05 := ((((c0.trans c1).trans c2).trans c3).trans c4).trans c5
    cases rem' with
    | zero =>
      have cBr := w6_step_blt_ge (regions := regs) (by decide) .x3 .x5 _
        (eu_code_at cfg 6085 16 rfl (by decide) _ rfl) u6 rfl
        (by simp only [u6, u5, u4, u3, u2, u1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx5, heap]
            rw [hslt]; exact decide_eq_false (by omega))
      refine ⟨u6.setPC (pcAt 6086), 7, 7, c05.trans cBr, rfl,
        realizes_of_memory hu6_real (by simp only [mem_setPC]),
        fun slot hsl => by rw [getMem_setPC]; exact hu6_ctrl slot hsl,
        fun r hr => by rcases hr with rfl|rfl|rfl <;> simp only [u6, u5, u4, u3, u2, u1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        fun q hq1 hq2 => by
          have hqi : q = idx := by omega
          subst hqi; unfold readEuZ128; simp only [getMem_setPC]; exact hstep_z,
        fun off hoff hout => by rw [getMem_setPC]; exact hu6_out off hoff (by omega) (by omega),
        by omega, by omega⟩
    | succ rem'' =>
      have cBr := w6_step_blt_lt (regions := regs) (target := 6079) (by decide) .x3 .x5 _
        (eu_code_at cfg 6085 16 rfl (by decide) _ rfl) u6 rfl
        (by simp only [u6, u5, u4, u3, u2, u1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx5, heap]
            rw [hslt]; exact decide_eq_true (by omega)) (by decide)
      let uNext := u6.setPC (pcAt 6079)
      obtain ⟨t, stR, cyR, cRest, ht_pc, ht_real, ht_ctrl, ht_reg, ht_z, ht_out, hstR, hcyR⟩ :=
        ih (idx + 1) (by omega) uNext rfl
          (by simp only [uNext, u6, u5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, heap])
          (by simp only [uNext, u6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, heap])
          (by simp only [uNext, u6, u5, u4, u3, u2, u1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx5, heap])
          (by simp only [uNext, u6, u5, u4, u3, u2, u1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap])
          (by simp only [uNext, u6, u5, u4, u3, u2, u1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29, heap])
          (realizes_of_memory hu6_real (by simp only [uNext, mem_setPC])) (by omega)
      refine ⟨t, _, _, (c05.trans cBr).trans cRest, ht_pc, ht_real,
        fun slot hsl => (ht_ctrl slot hsl).trans (by rw [show uNext.getMem _ = u6.getMem _ from getMem_setPC _ _ _]; exact hu6_ctrl slot hsl),
        fun r hr => (ht_reg r hr).trans (by rcases hr with rfl|rfl|rfl <;> simp only [uNext, u6, u5, u4, u3, u2, u1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]),
        fun q hq1 hq2 => by
          by_cases hqi : q = idx
          · subst q
            have h0 := ht_out (W6_EUCLID_OFF + idx * 16) hz0.1 (Or.inl (by omega))
            have h1 := ht_out (W6_EUCLID_OFF + idx * 16 + 8) hz1.1 (Or.inl (by omega))
            unfold readEuZ128 w6EuZAddr; simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul]
            rw [h1, h0]; simp only [uNext, getMem_setPC]; exact hstep_z
          · rw [ht_z q (by omega) hq2]
            unfold euReadBestX128 euBestXAddr
            have hb0 := eu_bestx_ok (by omega : q < 192) (by decide : 0 < 2)
            have hb1 := eu_bestx_ok (by omega : q < 192) (by decide : 1 < 2)
            have hne_bx : ∀ w < 2, ∀ w2 < 2, W6_BESTX_OFF + q * 16 + w * 8 ≠ W6_EUCLID_OFF + idx * 16 + w2 * 8 := fun _ _ _ _ => by
              have h1 : W6_BESTX_OFF = 605360 := rfl; have h2 : W6_EUCLID_OFF = 617656 := rfl; omega
            simp only [uNext, getMem_setPC, Nat.zero_mul, Nat.add_zero, Nat.one_mul]
            rw [hu6_out _ hb1.1 (by have h1 : W6_BESTX_OFF = 605360 := rfl; have h2 : W6_EUCLID_OFF = 617656 := rfl; omega)
                (by have h1 : W6_BESTX_OFF = 605360 := rfl; have h2 : W6_EUCLID_OFF = 617656 := rfl; omega),
              hu6_out _ hb0.1 (by have h1 : W6_BESTX_OFF = 605360 := rfl; have h2 : W6_EUCLID_OFF = 617656 := rfl; omega)
                (by have h1 : W6_BESTX_OFF = 605360 := rfl; have h2 : W6_EUCLID_OFF = 617656 := rfl; omega)],
        fun off hoff hout => (ht_out off hoff (by omega)).trans (by simp only [uNext, getMem_setPC]; exact hu6_out off hoff (by omega) (by omega)),
        by omega, by omega⟩

/-- `eu_find_l` (`6088 → 6100`): scans downward from `idx` to the highest nonzero index `l` (`1 ≤ l ≤ idx < 192`). -/
private theorem eu_find_l_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (l idx : Nat) (hl1 : 1 ≤ l) (hli : l ≤ idx) (hidx : idx < 192)
    (s : State) (hpc : s.pc = pcAt 6088)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 idx)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hl_nz : readEuZ128 s (w6Heap cfg p k a b) l ≠ 0)
    (hhi_z : ∀ r, l < r → r ≤ idx → readEuZ128 s (w6Heap cfg p k a b) r = 0) :
    let heap := w6Heap cfg p k a b
    ∃ t st cy,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt 6100 ∧
      t.mem = s.mem ∧
      t.getReg .x2 = BitVec.ofNat 64 l ∧
      t.getReg .x7 = s.getMem (w6EuZAddr heap l 1) ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r) ∧
      st ≤ 12 * (idx - l + 1) ∧ cy ≤ 12 * (idx - l + 1) := by
  intro heap
  let regs := some (w6ExtRegs cfg p k S a b)
  generalize hrem : idx - l = rem
  induction rem generalizing idx s with
  | zero =>
    have heq : idx = l := by omega
    subst idx
    have cBge := w6_step_bge_lt (regions := regs) (by decide) .x0 .x2 _
      (eu_code_at cfg 6088 19 rfl (by decide) _ rfl) s hpc
      (by rw [getReg_x0, hx2, show (0#64) = BitVec.ofNat 64 0 from rfl, rrz_slt_small (by decide) (by omega)]; exact decide_eq_true (by omega))
    have cPtr := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6089)
      eu_z_ptr_x3 (by decide) (eu_code_slice cfg 20 5 (by decide) _ eu_z_ptr_find_eq) (by decide) (s.setPC (pcAt 6089)) rfl
    obtain ⟨u1, hu1_def⟩ : ∃ u1 : State, u1 = (AluFast.execAluList (s.setPC (pcAt 6089)) eu_z_ptr_x3).setPC (pcAt 6094) := ⟨_, rfl⟩
    change Cps _ _ _ ((AluFast.execAluList _ eu_z_ptr_x3).setPC (pcAt 6094)) _ _ at cPtr; rw [← hu1_def] at cPtr
    have hu1_mem : u1.mem = s.mem := by rw [hu1_def, mem_setPC, AluFast.mem_execAluList, mem_setPC]
    have hu1_4 : u1.getReg .x4 = w6EuZAddr heap l 0 := by
      rw [hu1_def]; simp only [eu_z_ptr_x3, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 4).toNat = 4 from rfl, eu_euclid_const, hx28, hx2, heap]
      exact eu_z_ptr_bv heap l hidx
    have hz0 := rrz_eu_z_ok hidx (by decide : 0 < 2)
    have hz1 := rrz_eu_z_ok hidx (by decide : 1 < 2)
    let lo := s.getMem (w6EuZAddr heap l 0)
    let hi := s.getMem (w6EuZAddr heap l 1)
    have cL0 := w6_step_ld (regions := regs) (by decide) .x6 .x4 _
      (eu_code_at cfg 6094 25 rfl (by decide) _ rfl) u1 (by rw [hu1_def, pc_setPC])
      (by rw [hu1_4]; exact eu_z_addr_add0 heap l) (w6Addr_rw hs hkp hp hz0.1 hz0.2) (rrz_getMem_of_mem_eq hu1_mem _)
    let u2 := (u1.setReg .x6 lo).setPC (pcAt 6095)
    have cL1 := w6_step_ld (regions := regs) (by decide) .x7 .x4 _
      (eu_code_at cfg 6095 26 rfl (by decide) _ rfl) u2 rfl
      (by simp only [u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_4]; exact eu_z_addr_add8 heap l)
      (w6Addr_rw hs hkp hp hz1.1 hz1.2) (by simp only [u2, getMem_setPC, getMem_setReg]; exact rrz_getMem_of_mem_eq hu1_mem _)
    let u3 := (u2.setReg .x7 hi).setPC (pcAt 6096)
    have cOr := w6_step_or (regions := regs) (by decide) .x5 .x6 .x7
      (eu_code_at cfg 6096 27 rfl (by decide) _ rfl) u3 rfl (val := lo ||| hi)
      (by simp only [u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let u4 := (u3.setReg .x5 (lo ||| hi)).setPC (pcAt 6097)
    have cBne := w6_step_bne_ne (regions := regs) (target := 6100) (by decide) .x5 .x0 _
      (eu_code_at cfg 6097 28 rfl (by decide) _ rfl) u4 rfl
      (by simp only [u4, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_x0]; exact mt s128_or_zero_iff.mp hl_nz) (by decide)
    have hcy : AluFast.aluCycles eu_z_ptr_x3 = 5 := by decide
    have hlen : eu_z_ptr_x3.length = 5 := rfl
    refine ⟨u4.setPC (pcAt 6100), _, _, ((((cBge.trans cPtr).trans cL0).trans cL1).trans cOr).trans cBne, rfl,
      by simp only [u4, u3, u2, mem_setPC, mem_setReg_eq, hu1_mem],
      by simp only [u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
         rw [hu1_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x2 (by decide), getReg_setPC]; exact hx2,
      by simp only [u4, u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rfl,
      fun r hr => by
        rcases hr with rfl|rfl|rfl <;>
          (simp only [u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte];
           rw [hu1_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ _ (by decide), getReg_setPC]),
      by omega, by omega⟩
  | succ rem' ih =>
    have hgt : l < idx := by omega
    have cBge := w6_step_bge_lt (regions := regs) (by decide) .x0 .x2 _
      (eu_code_at cfg 6088 19 rfl (by decide) _ rfl) s hpc
      (by rw [getReg_x0, hx2, show (0#64) = BitVec.ofNat 64 0 from rfl, rrz_slt_small (by decide) (by omega)]; exact decide_eq_true (by omega))
    have cPtr := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6089)
      eu_z_ptr_x3 (by decide) (eu_code_slice cfg 20 5 (by decide) _ eu_z_ptr_find_eq) (by decide) (s.setPC (pcAt 6089)) rfl
    obtain ⟨u1, hu1_def⟩ : ∃ u1 : State, u1 = (AluFast.execAluList (s.setPC (pcAt 6089)) eu_z_ptr_x3).setPC (pcAt 6094) := ⟨_, rfl⟩
    change Cps _ _ _ ((AluFast.execAluList _ eu_z_ptr_x3).setPC (pcAt 6094)) _ _ at cPtr; rw [← hu1_def] at cPtr
    have hu1_mem : u1.mem = s.mem := by rw [hu1_def, mem_setPC, AluFast.mem_execAluList, mem_setPC]
    have hu1_4 : u1.getReg .x4 = w6EuZAddr heap idx 0 := by
      rw [hu1_def]; simp only [eu_z_ptr_x3, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 4).toNat = 4 from rfl, eu_euclid_const, hx28, hx2, heap]
      exact eu_z_ptr_bv heap idx hidx
    have hz0 := rrz_eu_z_ok hidx (by decide : 0 < 2)
    have hz1 := rrz_eu_z_ok hidx (by decide : 1 < 2)
    let lo := s.getMem (w6EuZAddr heap idx 0)
    let hi := s.getMem (w6EuZAddr heap idx 1)
    have cL0 := w6_step_ld (regions := regs) (by decide) .x6 .x4 _
      (eu_code_at cfg 6094 25 rfl (by decide) _ rfl) u1 (by rw [hu1_def, pc_setPC])
      (by rw [hu1_4]; exact eu_z_addr_add0 heap idx) (w6Addr_rw hs hkp hp hz0.1 hz0.2) (rrz_getMem_of_mem_eq hu1_mem _)
    let u2 := (u1.setReg .x6 lo).setPC (pcAt 6095)
    have cL1 := w6_step_ld (regions := regs) (by decide) .x7 .x4 _
      (eu_code_at cfg 6095 26 rfl (by decide) _ rfl) u2 rfl
      (by simp only [u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_4]; exact eu_z_addr_add8 heap idx)
      (w6Addr_rw hs hkp hp hz1.1 hz1.2) (by simp only [u2, getMem_setPC, getMem_setReg]; exact rrz_getMem_of_mem_eq hu1_mem _)
    let u3 := (u2.setReg .x7 hi).setPC (pcAt 6096)
    have cOr := w6_step_or (regions := regs) (by decide) .x5 .x6 .x7
      (eu_code_at cfg 6096 27 rfl (by decide) _ rfl) u3 rfl (val := lo ||| hi)
      (by simp only [u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let u4 := (u3.setReg .x5 (lo ||| hi)).setPC (pcAt 6097)
    have cBne := w6_step_bne_eq (regions := regs) (by decide) .x5 .x0 _
      (eu_code_at cfg 6097 28 rfl (by decide) _ rfl) u4 rfl
      (by simp only [u4, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_x0]; exact s128_or_zero_iff.mpr (hhi_z idx hgt le_rfl))
    have hu4_2 : (u4.setPC (pcAt 6098)).getReg .x2 = BitVec.ofNat 64 idx := by
      simp only [u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
      rw [hu1_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x2 (by decide), getReg_setPC]; exact hx2
    have cDec := w6_step_addi (regions := regs) (by decide) .x2 .x2 _
      (eu_code_at cfg 6098 29 rfl (by decide) _ rfl) (u4.setPC (pcAt 6098)) rfl
      (val := BitVec.ofNat 64 (idx - 1)) (by rw [hu4_2]; exact rrz_sub1_nat (by omega) (by omega))
    let u5 := ((u4.setPC (pcAt 6098)).setReg .x2 (BitVec.ofNat 64 (idx - 1))).setPC (pcAt 6099)
    have cJ := w6_step_jal_x0 (regions := regs) (target := 6088) (by decide) (BitVec.ofNat 21 2097108)
      (eu_code_at cfg 6099 30 rfl (by decide) _ rfl) u5 rfl (by decide)
    let uNext := u5.setPC (pcAt 6088)
    have huN_mem : uNext.mem = s.mem := by simp only [uNext, u5, u4, u3, u2, mem_setPC, mem_setReg_eq, hu1_mem]
    have huN_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → uNext.getReg r = s.getReg r := fun r hr => by
      rcases hr with rfl|rfl|rfl <;>
        (simp only [uNext, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte];
         rw [hu1_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ _ (by decide), getReg_setPC])
    obtain ⟨t, stR, cyR, cRest, ht_pc, ht_mem, ht_2, ht_7, ht_reg, hstR, hcyR⟩ :=
      ih (idx - 1) (by omega) (by omega) uNext rfl
        (by simp only [uNext, u5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
        ((huN_keep .x28 (Or.inl rfl)).trans hx28)
        (by unfold readEuZ128; rw [rrz_getMem_of_mem_eq huN_mem, rrz_getMem_of_mem_eq huN_mem]; exact hl_nz)
        (fun r hr1 hr2 => by unfold readEuZ128; rw [rrz_getMem_of_mem_eq huN_mem, rrz_getMem_of_mem_eq huN_mem]; exact hhi_z r hr1 (by omega)) (by omega)
    have hcy : AluFast.aluCycles eu_z_ptr_x3 = 5 := by decide
    have hlen : eu_z_ptr_x3.length = 5 := rfl
    refine ⟨t, _, _, (((((((cBge.trans cPtr).trans cL0).trans cL1).trans cOr).trans cBne).trans cDec).trans cJ).trans cRest,
      ht_pc, ht_mem.trans huN_mem, ht_2, ht_7.trans (rrz_getMem_of_mem_eq huN_mem _),
      fun r hr => (ht_reg r hr).trans (huN_keep r hr), by omega, by omega⟩

/-- `eu_neg_loop` (`6106 → 6122`): negates `euZ[r..l]` in place (exact 128-bit two's-complement). -/
private theorem eu_neg_loop_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (l r : Nat) (hl : l < 192) (hr : r ≤ l + 1)
    (s : State) (vals : Heap) (hpc : s.pc = pcAt 6106)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 l)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 r)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hbd : ∀ q, r ≤ q → q ≤ l → |readEuZ128 s (w6Heap cfg p k a b) q| < 2 ^ 127) :
    let heap := w6Heap cfg p k a b
    ∃ t st cy,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt 6122 ∧
      Realizes t heap vals ∧
      ControlFrame s t heap ∧
      (∀ reg, reg = .x28 ∨ reg = .x29 ∨ reg = .x30 → t.getReg reg = s.getReg reg) ∧
      (∀ q < 192, readEuZ128 t heap q = if r ≤ q ∧ q ≤ l then -readEuZ128 s heap q else readEuZ128 s heap q) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES →
        (off < W6_EUCLID_OFF + r * 16 ∨ W6_EUCLID_OFF + (l + 1) * 16 ≤ off) →
        t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
      st ≤ 16 * (l + 1 - r) + 1 ∧ cy ≤ 16 * (l + 1 - r) + 1 := by
  intro heap
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := hf.2.2.2.1
  generalize hrem : l + 1 - r = rem
  induction rem generalizing r s with
  | zero =>
    have cBr := w6_step_blt_lt (regions := regs) (target := 6122) (by decide) .x2 .x3 _
      (eu_code_at cfg 6106 37 rfl (by decide) _ rfl) s hpc
      (by rw [hx2, hx3, rrz_slt_small (by omega) (by omega)]; exact decide_eq_true (by omega)) (by decide)
    refine ⟨s.setPC (pcAt 6122), 1, 1, cBr, rfl, realizes_of_memory hreal (by simp only [mem_setPC]),
      fun _ _ => by simp only [getMem_setPC], fun _ _ => by simp only [getReg_setPC],
      fun q _ => by rw [ite_eq_right_iff.mpr (fun h => by omega)]; unfold readEuZ128; simp only [getMem_setPC],
      fun _ _ _ => by simp only [getMem_setPC], le_rfl, le_rfl⟩
  | succ rem' ih =>
    have hrl : r ≤ l := by omega
    have hr160 : r < 192 := by omega
    have cBr := w6_step_blt_ge (regions := regs) (by decide) .x2 .x3 _
      (eu_code_at cfg 6106 37 rfl (by decide) _ rfl) s hpc
      (by rw [hx2, hx3, rrz_slt_small (by omega) (by omega)]; exact decide_eq_false (by omega))
    have cPtr := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6107)
      eu_z_ptr_neg (by decide) (eu_code_slice cfg 38 5 (by decide) _ eu_z_ptr_neg_eq) (by decide) (s.setPC (pcAt 6107)) rfl
    obtain ⟨u1, hu1_def⟩ : ∃ u1 : State, u1 = (AluFast.execAluList (s.setPC (pcAt 6107)) eu_z_ptr_neg).setPC (pcAt 6112) := ⟨_, rfl⟩
    change Cps _ _ _ ((AluFast.execAluList _ eu_z_ptr_neg).setPC (pcAt 6112)) _ _ at cPtr; rw [← hu1_def] at cPtr
    have hu1_mem : u1.mem = s.mem := by rw [hu1_def, mem_setPC, AluFast.mem_execAluList, mem_setPC]
    have hu1_4 : u1.getReg .x4 = w6EuZAddr heap r 0 := by
      rw [hu1_def]; simp only [eu_z_ptr_neg, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 4).toNat = 4 from rfl, eu_euclid_const, hx28, hx3, heap]
      exact eu_z_ptr_bv heap r hr160
    have hz0 := rrz_eu_z_ok hr160 (by decide : 0 < 2)
    have hz1 := rrz_eu_z_ok hr160 (by decide : 1 < 2)
    let lo := s.getMem (w6EuZAddr heap r 0)
    let hi := s.getMem (w6EuZAddr heap r 1)
    have cL0 := w6_step_ld (regions := regs) (by decide) .x6 .x4 _
      (eu_code_at cfg 6112 43 rfl (by decide) _ rfl) u1 (by rw [hu1_def, pc_setPC])
      (by rw [hu1_4]; exact eu_z_addr_add0 heap r) (w6Addr_rw hs hkp hp hz0.1 hz0.2) (rrz_getMem_of_mem_eq hu1_mem _)
    let u2 := (u1.setReg .x6 lo).setPC (pcAt 6113)
    have cL1 := w6_step_ld (regions := regs) (by decide) .x7 .x4 _
      (eu_code_at cfg 6113 44 rfl (by decide) _ rfl) u2 rfl
      (by simp only [u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_4]; exact eu_z_addr_add8 heap r)
      (w6Addr_rw hs hkp hp hz1.1 hz1.2) (by simp only [u2, getMem_setPC, getMem_setReg]; exact rrz_getMem_of_mem_eq hu1_mem _)
    let u3 := (u2.setReg .x7 hi).setPC (pcAt 6114)
    have cNeg := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6114)
      eu_neg_alu (by decide) (eu_code_slice cfg 45 4 (by decide) _ eu_neg_alu_eq) (by decide) u3 rfl
    obtain ⟨u4, hu4_def⟩ : ∃ u4 : State, u4 = (AluFast.execAluList u3 eu_neg_alu).setPC (pcAt 6118) := ⟨_, rfl⟩
    change Cps _ _ _ ((AluFast.execAluList u3 eu_neg_alu).setPC (pcAt 6118)) _ _ at cNeg; rw [← hu4_def] at cNeg
    have hu4_mem : u4.mem = s.mem := by rw [hu4_def, mem_setPC, AluFast.mem_execAluList]; simp only [u3, u2, mem_setPC, mem_setReg_eq, hu1_mem]
    let cBit : Word := if BitVec.ult 0#64 lo then 1#64 else 0#64
    let lo' := 0#64 - lo
    let hi' := (0#64 - hi) - cBit
    have hu4_6 : u4.getReg .x6 = lo' := by
      rw [hu4_def]; simp only [eu_neg_alu, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        getReg_x0, reduceCtorEq, ↓reduceIte, u3, u2, getReg_setReg_ite]; rfl
    have hu4_7 : u4.getReg .x7 = hi' := by
      rw [hu4_def]; simp only [eu_neg_alu, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        getReg_x0, reduceCtorEq, ↓reduceIte, u3, u2, getReg_setReg_ite]; rfl
    have hu4_4 : u4.getReg .x4 = w6EuZAddr heap r 0 := by
      rw [hu4_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x4 (by decide)]
      simp only [u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_4]
    have cS0 := w6_step_sd (regions := regs) (by decide) .x4 .x6 _
      (eu_code_at cfg 6118 49 rfl (by decide) _ rfl) u4 (by rw [hu4_def, pc_setPC])
      (by rw [hu4_4]; exact eu_z_addr_add0 heap r) (w6Addr_rw hs hkp hp hz0.1 hz0.2) hu4_6
    let u5 := (u4.setMem (w6EuZAddr heap r 0) lo').setPC (pcAt 6119)
    have cS1 := w6_step_sd (regions := regs) (by decide) .x4 .x7 _
      (eu_code_at cfg 6119 50 rfl (by decide) _ rfl) u5 rfl
      (by simp only [u5, getReg_setPC, getReg_setMem, hu4_4]; exact eu_z_addr_add8 heap r)
      (w6Addr_rw hs hkp hp hz1.1 hz1.2) (val := hi') (by simp only [u5, getReg_setPC, getReg_setMem, hu4_7])
    let u6 := (u5.setMem (w6EuZAddr heap r 1) hi').setPC (pcAt 6120)
    have hu6_3 : u6.getReg .x3 = BitVec.ofNat 64 r := by
      simp only [u6, u5, getReg_setPC, getReg_setMem]
      rw [hu4_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x3 (by decide)]
      simp only [u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
      rw [hu1_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x3 (by decide), getReg_setPC]; exact hx3
    have cInc := w6_step_addi (regions := regs) (by decide) .x3 .x3 _
      (eu_code_at cfg 6120 51 rfl (by decide) _ rfl) u6 rfl
      (val := BitVec.ofNat 64 (r + 1)) (by rw [hu6_3]; exact rrz_add1_bv (by omega))
    let u7 := (u6.setReg .x3 (BitVec.ofNat 64 (r + 1))).setPC (pcAt 6121)
    have cJ := w6_step_jal_x0 (regions := regs) (target := 6106) (by decide) (BitVec.ofNat 21 2097092)
      (eu_code_at cfg 6121 52 rfl (by decide) _ rfl) u7 rfl (by decide)
    let uNext := u7.setPC (pcAt 6106)
    have huN_keep : ∀ reg, reg = .x2 ∨ reg = .x28 ∨ reg = .x29 ∨ reg = .x30 → uNext.getReg reg = s.getReg reg := fun reg hreg => by
      rcases hreg with rfl|rfl|rfl|rfl <;>
        (simp only [uNext, u7, u6, u5, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte];
         rw [hu4_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ _ (by decide)];
         simp only [u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte];
         rw [hu1_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ _ (by decide), getReg_setPC])
    have huN_out : ∀ off, off + 8 ≤ W6_EXTRA_BYTES →
        off ≠ W6_EUCLID_OFF + r * 16 + 0 * 8 → off ≠ W6_EUCLID_OFF + r * 16 + 1 * 8 →
        uNext.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff h0 h1 => by
      simp only [uNext, u7, u6, u5, getMem_setPC, getMem_setReg, w6EuZAddr, Nat.zero_mul, Nat.add_zero, Nat.one_mul]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff hz1.1 (by omega)), getMem_setPC,
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff hz0.1 (by omega)), rrz_getMem_of_mem_eq hu4_mem]
    have huN_z_r : readEuZ128 uNext heap r = -readEuZ128 s heap r := by
      have hne01 : w6EuZAddr heap r 0 ≠ w6EuZAddr heap r 1 := w6Addr_ne_of_ne hsp hz0.1 hz1.1 (by omega)
      unfold readEuZ128
      simp only [uNext, u7, u6, u5, getMem_setPC, getMem_setReg, MachineState.getMem_setMem_eq]
      rw [getMem_setMem_ne _ _ _ _ hne01, getMem_setPC, MachineState.getMem_setMem_eq]
      exact s128_neg_exact (hbd r le_rfl hrl)
    have huN_real : Realizes uNext heap vals :=
      realizes_of_memory (realizes_of_setMem_w6Addr (s := u5) (v := hi') hsp hz1.1
        (realizes_of_memory (realizes_of_setMem_w6Addr (s := u4) (v := lo') hsp hz0.1
          (realizes_of_memory hreal hu4_mem)) (by simp only [u5, mem_setPC, w6EuZAddr, Nat.zero_mul, Nat.add_zero])))
        (by simp only [uNext, u7, u6, mem_setPC, mem_setReg_eq, w6EuZAddr, Nat.one_mul])
    obtain ⟨t, stR, cyR, cRest, ht_pc, ht_real, ht_ctrl, ht_reg, ht_z, ht_out, hstR, hcyR⟩ :=
      ih (r + 1) (by omega) uNext rfl
        ((huN_keep .x2 (Or.inl rfl)).trans hx2)
        (by simp only [uNext, u7, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
        ((huN_keep .x28 (Or.inr (Or.inl rfl))).trans hx28)
        ((huN_keep .x29 (Or.inr (Or.inr (Or.inl rfl)))).trans hx29)
        huN_real
        (fun q hq1 hq2 => by
          unfold readEuZ128 w6EuZAddr
          rw [huN_out _ (rrz_eu_z_ok (by omega) (by decide)).1 (by omega) (by omega),
            huN_out _ (rrz_eu_z_ok (by omega) (by decide)).1 (by omega) (by omega)]
          exact hbd q (by omega) hq2) (by omega)
    have hcy1 : AluFast.aluCycles eu_z_ptr_neg = 5 := by decide
    have hcy2 : AluFast.aluCycles eu_neg_alu = 4 := by decide
    have hlen1 : eu_z_ptr_neg.length = 5 ∧ eu_neg_alu.length = 4 := ⟨rfl, rfl⟩
    refine ⟨t, _, _, (((((((((cBr.trans cPtr).trans cL0).trans cL1).trans cNeg).trans cS0).trans cS1).trans cInc).trans cJ).trans cRest),
      ht_pc, ht_real,
      fun slot hsl => (ht_ctrl slot hsl).trans (by
        simp only [uNext, u7, u6, u5, getMem_setPC, getMem_setReg, w6EuZAddr, Nat.zero_mul, Nat.add_zero, Nat.one_mul]
        rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp hz1.1 hsl), getMem_setPC,
          getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp hz0.1 hsl), rrz_getMem_of_mem_eq hu4_mem]),
      fun reg hreg => (ht_reg reg hreg).trans (huN_keep reg (Or.inr hreg)),
      fun q hq => by
        rw [ht_z q hq]
        by_cases hqr : q = r
        · subst hqr; rw [ite_eq_right_iff.mpr (fun h => by omega), ite_eq_left_iff.mpr (fun h => absurd ⟨le_rfl, hrl⟩ h)]; exact huN_z_r
        · have hzq : readEuZ128 uNext heap q = readEuZ128 s heap q := by
            unfold readEuZ128 w6EuZAddr
            rw [huN_out _ (rrz_eu_z_ok hq (by decide)).1 (by omega) (by omega),
              huN_out _ (rrz_eu_z_ok hq (by decide)).1 (by omega) (by omega)]
          rw [hzq]; split_ifs <;> first | rfl | omega,
      fun off hoff hout => (ht_out off hoff (by omega)).trans (huN_out off hoff (by omega) (by omega)),
      by omega, by omega⟩

/-! ## Section 3: Main Backward Euclid-Reduction Loop (`eu_outer`, `6122..6217`) -/

private def eu_row_args : List Instr :=
  [.ADD .x11 .x6 .x2, .ADDI .x10 .x11 (BitVec.ofNat 12 4095), .ADDI .x12 .x10 (BitVec.ofNat 12 0)]
private theorem eu_row_args_swap_eq : List.ofFn (fun i : Fin 3 => euTopInstr (73 + i.1)) = eu_row_args := rfl
private theorem eu_row_args_lc_eq : List.ofFn (fun i : Fin 3 => euTopInstr (113 + i.1)) = eu_row_args := rfl

private def eu_rrz1_args : List Instr :=
  [.ADD .x10 .x6 .x2, .ADDI .x11 .x10 (BitVec.ofNat 12 4095), .ADDI .x12 .x0 (BitVec.ofNat 12 0)]
private theorem eu_rrz1_args_eq : List.ofFn (fun i : Fin 3 => euTopInstr (122 + i.1)) = eu_rrz1_args := rfl

private def eu_rrz2_args : List Instr :=
  [.ADD .x10 .x6 .x2, .ADDI .x10 .x10 (BitVec.ofNat 12 4095), .ADDI .x11 .x10 (BitVec.ofNat 12 0)]
private theorem eu_rrz2_args_eq : List.ofFn (fun i : Fin 3 => euTopInstr (131 + i.1)) = eu_rrz2_args := rfl

/-- `eu_outer` (`6122 → 6218`): backward loop `i` down to `0` maintaining `EuclidMathInv` + `EuclidHeapRel`! -/
private theorem eu_rrzMathSafe_g0 {n pos : Nat} {b0 : Hex.Matrix Int n n}
    (m : Nat) (u1 : _root_.Vector Int n) (z1 z2 : Nat → Int)
    (hsm : Submission.W6.EuclidMath.RrzMathSafe b0 pos 0 m u1 z1) :
    Submission.W6.EuclidMath.RrzMathSafe b0 pos 0 m u1 z2 := by
  induction m generalizing u1 z1 z2 with
  | zero => trivial
  | succ m' ihm =>
    simp only [Submission.W6.EuclidMath.RrzMathSafe] at hsm ⊢
    by_cases hm' : m' < n
    · simp only [hm', ↓reduceDIte] at hsm ⊢
      refine ⟨hsm.1, hsm.2.1, hsm.2.2.1, hsm.2.2.2.1, fun hne =>
        ⟨fun h0 => absurd rfl h0, (hsm.2.2.2.2.1 hne).2.1, (hsm.2.2.2.2.1 hne).2.2.1, (hsm.2.2.2.2.1 hne).2.2.2⟩,
        ihm _ _ _ hsm.2.2.2.2.2⟩
    · simp only [hm', ↓reduceDIte]

private theorem eu_rrzMathLoop_g0 {n pos : Nat} {b0 : Hex.Matrix Int n n}
    (m : Nat) (u1 : _root_.Vector Int n) (z1 : Nat → Int) :
    (Submission.W6.EuclidMath.rrzMathLoop b0 pos 0 m (u1, z1)).2 = z1 := by
  induction m generalizing u1 z1 with
  | zero => rfl
  | succ m' ihm => simp only [Submission.W6.EuclidMath.rrzMathLoop]; split_ifs <;> simp [ihm]

private theorem eu_rrzLoopSafe_congr {n pos s_eff g' r1 : Nat} {m : Nat} {h1 : Heap} {z1 z2 : Nat → Int}
    (hr1 : r1 ≤ pos + s_eff) (hm : m ≤ r1) (hz : ∀ idx < s_eff, z1 idx = z2 idx)
    (hsm : RrzLoopSafe n pos g' m h1 z1) :
    RrzLoopSafe n pos g' m h1 z2 := by
  induction m generalizing h1 z1 z2 with
  | zero => trivial
  | succ m' ihm =>
    simp only [RrzLoopSafe] at hsm ⊢
    refine ⟨hsm.1, hsm.2.1, hsm.2.2.1, hsm.2.2.2.1, fun hne => ?_, ?_⟩
    · have hq := hsm.2.2.2.2.1 hne
      refine ⟨fun hg hle => ?_, hq.2.1, hq.2.2.1, hq.2.2.2⟩
      rw [← hz (m' - pos) (by omega)]; exact hq.1 hg hle
    · apply ihm (by omega) _ hsm.2.2.2.2.2
      intro idx hidx; split_ifs
      · by_cases hi : idx = m' - pos
        · rw [hi, Function.update_self, Function.update_self, hz (m' - pos) (by omega)]
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact hz idx hidx
      · exact hz idx hidx

private theorem eu_rrzLoopState_congr {n pos s_eff g' r1 : Nat} {m : Nat} {h1 : Heap} {z1 z2 : Nat → Int}
    (hr1 : r1 ≤ pos + s_eff) (hm : m ≤ r1) (hz : ∀ idx < s_eff, z1 idx = z2 idx) :
    (rrzLoopState n pos g' m (h1, z1)).1 = (rrzLoopState n pos g' m (h1, z2)).1 ∧
    (∀ idx < s_eff, (rrzLoopState n pos g' m (h1, z1)).2 idx = (rrzLoopState n pos g' m (h1, z2)).2 idx) := by
  induction m generalizing h1 z1 z2 with
  | zero => exact ⟨rfl, hz⟩
  | succ m' ihm =>
    simp only [rrzLoopState]
    apply ihm (by omega)
    intro idx hidx; split_ifs
    · by_cases hi : idx = m' - pos
      · rw [hi, Function.update_self, Function.update_self, hz (m' - pos) (by omega)]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact hz idx hidx
    · exact hz idx hidx

private theorem eu_outer_branchA_at {maxDim S a b p k n pos s_eff l : Nat} {cfg : W6Config}
    {b0 : Hex.Matrix Int n n} {vRat : _root_.Vector Rat n} {R_sq : Rat}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hind0 : b0.independent)
    (hgram0 : TargetBounds.GramGrowth n (Submission.W6.EuclidMath.detAt b0))
    (hs155 : s_eff ≤ 175) (hstop : pos + s_eff ≤ n) (hl : l < s_eff)
    (hdec : Submission.W6.EuclidMath.gsProjNormSq b0 pos vRat < Submission.W6.EuclidMath.gsNormSq b0 ⟨pos, by omega⟩)
    (i' g : Nat) (bCur : Hex.Matrix Int n n) (z : Nat → Int)
    (inv : Submission.W6.EuclidMath.EuclidMathInv b0 pos s_eff l vRat R_sq (i' + 1) bCur g z)
    (s u6 : State) (vals : Heap)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hrel : EuclidHeapRel b0 bCur pos (i' + 1) vals)
    (hconst : CellLovasz64.Constants vals)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hctrlPos : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_POS) = BitVec.ofNat 64 pos)
    (hI : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_I) = BitVec.ofNat 64 (i' + 1))
    (hzMem : ∀ idx < s_eff, readEuZ128 s (w6Heap cfg p k a b) idx = z idx)
    (hu6_pc : u6.pc = pcAt 6136) (hu6_mem : u6.mem = s.mem)
    (hu6_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → u6.getReg r = s.getReg r)
    (hu6_2 : u6.getReg .x2 = BitVec.ofNat 64 (i' + 1))
    (hu6_4 : u6.getReg .x4 = w6EuZAddr (w6Heap cfg p k a b) (i' + 1) 0)
    (hu6_11 : u6.getReg .x11 = BitVec.ofNat 64 g)
    (hu6_5_eq : u6.getReg .x5 = 0#64) (hzi0 : z i' = 0) :
    let heap := w6Heap cfg p k a b
    ∃ uN stB cyB valsN gN bN zN,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) u6 uN stB cyB ∧
      uN.pc = pcAt 6208 ∧
      Realizes uN heap valsN ∧
      Submission.W6.EuclidMath.EuclidMathInv b0 pos s_eff l vRat R_sq i' bN gN zN ∧
      EuclidHeapRel b0 bN pos i' valsN ∧
      CellLovasz64.Constants valsN ∧
      ControlFrame s uN heap ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → uN.getReg r = s.getReg r) ∧
      uN.getMem (w6EuScrAddr heap ES_I) = BitVec.ofNat 64 (i' + 1) ∧
      (∀ idx < s_eff, readEuZ128 uN heap idx = zN idx) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off < W6_EUCLID_OFF → uN.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
      stB ≤ 215000000000000 ∧ cyB ≤ 215000000000000 := by
  intro heap
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := hf.2.2.2.1
  have hi_le : i' + 1 ≤ l := inv.hi_le
  have hi160 : i' + 1 < 192 := by omega
  have hi160' : i' < 192 := by omega
  have hr1_eq : pos + (i' + 1) - 1 = pos + i' := by omega
  have hpos_ctrl_ok : CTRL_CUR_POS * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (CTRL_CUR_POS * 8) % 8 = 0 := by
    have := w6_extra_bytes_val; unfold CTRL_CUR_POS; omega
  have hza_ok0 := rrz_eu_z_ok hi160' (by decide : 0 < 2)
  have hza_ok1 := rrz_eu_z_ok hi160' (by decide : 1 < 2)
  have hzb_ok0 := rrz_eu_z_ok hi160 (by decide : 0 < 2)
  have hzb_ok1 := rrz_eu_z_ok hi160 (by decide : 1 < 2)
  have cBne := w6_step_bne_eq (regions := regs) (by decide) .x5 .x0 _
    (eu_code_at cfg 6136 67 rfl (by decide) _ rfl) u6 hu6_pc
    (by rw [getReg_x0]; exact hu6_5_eq)
  have hu6_4' : (u6.setPC (pcAt 6137)).getReg .x4 = w6EuZAddr heap (i' + 1) 0 := by
    rw [getReg_setPC]; exact hu6_4
  have hu6_11' : (u6.setPC (pcAt 6137)).getReg .x11 = BitVec.ofNat 64 g := by
    rw [getReg_setPC]; exact hu6_11
  have cS0 := w6_step_sd (regions := regs) (by decide) .x4 .x11 _
    (eu_code_at cfg 6137 68 rfl (by decide) _ rfl) (u6.setPC (pcAt 6137)) rfl
    (by rw [hu6_4']; exact eu_z_addr_sub16 heap (i' + 1) (by omega)) (w6Addr_rw hs hkp hp hza_ok0.1 hza_ok0.2) hu6_11'
  let a1 := ((u6.setPC (pcAt 6137)).setMem (w6EuZAddr heap i' 0) (BitVec.ofNat 64 g)).setPC (pcAt 6138)
  have cS1 := w6_step_sd (regions := regs) (by decide) .x4 .x0 _
    (eu_code_at cfg 6138 69 rfl (by decide) _ rfl) a1 rfl
    (by simp only [a1, getReg_setPC, getReg_setMem, hu6_4']; exact eu_z_addr_sub8 heap (i' + 1) (by omega))
    (w6Addr_rw hs hkp hp hza_ok1.1 hza_ok1.2) (getReg_x0 _)
  let a2 := (a1.setMem (w6EuZAddr heap i' 1) 0#64).setPC (pcAt 6139)
  have cS2 := w6_step_sd (regions := regs) (by decide) .x4 .x0 _
    (eu_code_at cfg 6139 70 rfl (by decide) _ rfl) a2 rfl
    (by simp only [a2, a1, getReg_setPC, getReg_setMem, hu6_4']; exact eu_z_addr_add0 heap (i' + 1))
    (w6Addr_rw hs hkp hp hzb_ok0.1 hzb_ok0.2) (getReg_x0 _)
  let a3 := (a2.setMem (w6EuZAddr heap (i' + 1) 0) 0#64).setPC (pcAt 6140)
  have cS3 := w6_step_sd (regions := regs) (by decide) .x4 .x0 _
    (eu_code_at cfg 6140 71 rfl (by decide) _ rfl) a3 rfl
    (by simp only [a3, a2, a1, getReg_setPC, getReg_setMem, hu6_4']; exact eu_z_addr_add8 heap (i' + 1))
    (w6Addr_rw hs hkp hp hzb_ok1.1 hzb_ok1.2) (getReg_x0 _)
  let a4 := (a3.setMem (w6EuZAddr heap (i' + 1) 1) 0#64).setPC (pcAt 6141)
  have ha4_out : ∀ off, off + 8 ≤ W6_EXTRA_BYTES →
      (off < W6_EUCLID_OFF + i' * 16 ∨ W6_EUCLID_OFF + (i' + 2) * 16 ≤ off) →
      a4.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff hout => by
    simp only [a4, a3, a2, a1, getMem_setPC, w6EuZAddr, Nat.zero_mul, Nat.add_zero, Nat.one_mul]
    rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (eu_z1_ok hi160).1 (by omega)), getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (eu_z0_ok hi160).1 (by omega)), getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (eu_z1_ok hi160').1 (by omega)), getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (eu_z0_ok hi160').1 (by omega)), getMem_setPC, rrz_getMem_of_mem_eq hu6_mem]
  have ha4_real : Realizes a4 heap vals :=
    realizes_of_memory (realizes_of_setMem_w6Addr (s := a3) (v := 0#64) hsp (eu_z1_ok hi160).1
      (realizes_of_memory (realizes_of_setMem_w6Addr (s := a2) (v := 0#64) hsp (eu_z0_ok hi160).1
        (realizes_of_memory (realizes_of_setMem_w6Addr (s := a1) (v := 0#64) hsp (eu_z1_ok hi160').1
          (realizes_of_memory (realizes_of_setMem_w6Addr (s := u6.setPC (pcAt 6137)) (v := BitVec.ofNat 64 g) hsp (eu_z0_ok hi160').1
            (realizes_of_memory hreal (by rw [mem_setPC, hu6_mem]))) (by simp only [a1, mem_setPC, w6EuZAddr, Nat.zero_mul, Nat.add_zero])))
          (by simp only [a2, mem_setPC, w6EuZAddr, Nat.one_mul]))) (by simp only [a3, mem_setPC, w6EuZAddr, Nat.zero_mul, Nat.add_zero])))
      (by simp only [a4, mem_setPC, w6EuZAddr, Nat.one_mul])
  have cLdP := w6_step_ld (regions := regs) (by decide) .x6 .x28 _
    (eu_code_at cfg 6141 72 rfl (by decide) _ rfl) a4 rfl
    (by simp only [a4, a3, a2, a1, getReg_setPC, getReg_setMem, hu6_keep .x28 (Or.inl rfl), hx28, signExtend12_ofNat_small (by decide : 64 < 2048)]
        unfold w6Addr CTRL_CUR_POS; rw [← BitVec.ofNat_add])
    (w6Addr_rw hs hkp hp hpos_ctrl_ok.1 hpos_ctrl_ok.2)
    ((ha4_out (CTRL_CUR_POS * 8) hpos_ctrl_ok.1 (Or.inl (by have : W6_EUCLID_OFF = 617656 := rfl; unfold CTRL_CUR_POS; omega))).trans hctrlPos)
  let a5 := (a4.setReg .x6 (BitVec.ofNat 64 pos)).setPC (pcAt 6142)
  have cArgs := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6142)
    eu_row_args (by decide) (eu_code_slice cfg 73 3 (by decide) _ eu_row_args_swap_eq) (by decide) a5 rfl
  obtain ⟨a6, ha6_def⟩ : ∃ a6 : State, a6 = (AluFast.execAluList a5 eu_row_args).setPC (pcAt 6145) := ⟨_, rfl⟩
  change Cps _ _ _ ((AluFast.execAluList a5 eu_row_args).setPC (pcAt 6145)) _ _ at cArgs; rw [← ha6_def] at cArgs
  have ha6_mem : a6.mem = a4.mem := by rw [ha6_def, mem_setPC, AluFast.mem_execAluList]; simp only [a5, mem_setPC, mem_setReg_eq]
  have ha5_2 : a5.getReg .x2 = BitVec.ofNat 64 (i' + 1) := by
    simp only [a5, a4, a3, a2, a1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu6_2]
  have ha6_11 : a6.getReg .x11 = BitVec.ofNat 64 (pos + (i' + 1)) := by
    rw [ha6_def]; simp only [eu_row_args, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, a5, getReg_setReg_ite, ha5_2, ← BitVec.ofNat_add]
  have ha6_10 : a6.getReg .x10 = BitVec.ofNat 64 (pos + i') := by
    rw [ha6_def]; simp only [eu_row_args, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, a5, getReg_setReg_ite, ha5_2, ← BitVec.ofNat_add]
    exact rrz_sub1_nat (by omega) (by omega)
  have ha6_12 : a6.getReg .x12 = BitVec.ofNat 64 (pos + i') := by
    rw [ha6_def]; simp only [eu_row_args, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, a5, getReg_setReg_ite, ha5_2, ← BitVec.ofNat_add,
      signExtend12_ofNat_small (by decide : 0 < 2048), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact rrz_sub1_nat (by omega) (by omega)
  have ha6_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → a6.getReg r = s.getReg r := fun r hr => by
    rcases hr with rfl|rfl|rfl <;>
      (rw [ha6_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ _ (by decide)];
       simp only [a5, a4, a3, a2, a1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu6_keep _ (by simp))
  have cJal := w6_step_jal_x1 (regions := regs) (target := LBL_fn_swap_row_and_nu) (by decide) (BitVec.ofNat 21 2091376)
    (eu_code_at cfg 6145 76 rfl (by decide) _ rfl) a6 (by rw [ha6_def, pc_setPC]) (by decide)
  let a7 := (a6.setReg .x1 (pcAt 6146)).setPC (pcAt LBL_fn_swap_row_and_nu)
  obtain ⟨a8, stSw, cySw, valsSw, cSw, ha8_pc, ha8_real, hvalsSw, ha8_ctrl, ha8_reg, ha8_w6, hstSw, hcySw⟩ :=
    w6_swap_row_and_nu_at hs hkp hp a7 vals (pos + i') (pos + (i' + 1)) n (pos + i') (pcAt 6146) rfl
      (by simp only [a7, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (pcAt_even 6146)
      (by simp only [a7, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, ha6_10])
      (by simp only [a7, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, ha6_11])
      (by simp only [a7, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, ha6_12])
      (by omega) (by omega) (by omega) hn (by omega)
      (by simp only [a7, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (ha6_keep .x28 (Or.inl rfl)).trans hx28)
      (by simp only [a7, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (ha6_keep .x29 (Or.inr (Or.inl rfl))).trans hx29)
      (realizes_of_memory ha4_real (by simp only [a7, mem_setPC, mem_setReg_eq, ha6_mem]))
      (by simp only [a7, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq ha6_mem]
          exact (ha4_out (CTRL_N * 8) (by decide) (Or.inl (by have : W6_EUCLID_OFF = 617656 := rfl; unfold CTRL_N; omega))).trans hctrlN)
  have cJmp := w6_step_jal_x0 (regions := regs) (target := 6208) (by decide) (BitVec.ofNat 21 248)
    (eu_code_at cfg 6146 77 rfl (by decide) _ rfl) a8 ha8_pc (by decide)
  -- Apply `euclid_step_swap`!
  let bNext := Submission.W6.EuclidMath.lincomb2 bCur (pos + i') (by omega) 0 1 1 0
  let zNext := Function.update (Function.update z i' (g : Int)) (i' + 1) 0
  have invNext := Submission.W6.EuclidMath.euclid_step_swap hind0 hgram0 hstop hl (by omega : 1 ≤ i' + 1) hdec inv (by simpa using hzi0)
  have invNext' : Submission.W6.EuclidMath.EuclidMathInv b0 pos s_eff l vRat R_sq i' bNext g zNext := by
    simpa only [hr1_eq, Nat.add_sub_cancel] using invNext
  have hrelNext : EuclidHeapRel b0 bNext pos i' valsSw := by
    have hsb_nu : ∀ a b, swapBasisFrom vals (pos + i') (pos + (i' + 1)) 0 n (CellStaging64.nu a b) = vals (CellStaging64.nu a b) := fun _ _ => rfl
    refine ⟨fun r c => ?_, fun r j hr hjr => ?_, fun k hk => ?_⟩
    · rw [hvalsSw _ (by intro h; cases congrArg Cell.kind h)]
      change swapNuFrom (swapBasisFrom vals (pos + i') (pos + (i' + 1)) 0 n) (pos + i') (pos + (i' + 1)) 0 (pos + i') ⟨.basis, 1024 * r.1 + c.1⟩ = _
      unfold swapNuFrom swapBasisFrom; dsimp only
      rw [show (1024 * r.1 + c.1) / 1024 = r.1 by omega, show (1024 * r.1 + c.1) % 1024 = c.1 by omega]
      by_cases h1 : r.1 = pos + i'
      · simp only [h1, Nat.zero_le, c.isLt, and_self, ↓reduceIte]
        rw [hrel.1 ⟨pos + (i' + 1), by omega⟩ c]
        rw [show bNext.row r = bNext.row ⟨pos + i', by omega⟩ from congrArg bNext.row (Fin.ext h1)]
        rw [Submission.W6.EuclidMath.lincomb2_row_r1]; simp [Nat.add_assoc]
      · by_cases h2 : r.1 = pos + (i' + 1)
        · rw [if_neg (fun h => h1 h.1), if_pos ⟨h2, Nat.zero_le _, c.isLt⟩]
          rw [hrel.1 ⟨pos + i', by omega⟩ c]
          rw [show bNext.row r = bNext.row ⟨pos + i' + 1, by omega⟩ from congrArg bNext.row (Fin.ext (by omega))]
          rw [Submission.W6.EuclidMath.lincomb2_row_r2]; simp
        · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h2 h.1)]
          change vals (CellStaging64.basis r.1 c.1) = _
          rw [hrel.1 r c, Submission.W6.EuclidMath.lincomb2_row_other bCur (pos + i') (by omega) 0 1 1 0 r h1 (by omega)]
    · rw [hvalsSw _ (by intro h; cases congrArg Cell.kind h)]
      change swapNuFrom (swapBasisFrom vals (pos + i') (pos + (i' + 1)) 0 n) (pos + i') (pos + (i' + 1)) 0 (pos + i') ⟨.nu, 1024 * r.1 + j.1⟩ = _
      unfold swapNuFrom; dsimp only
      rw [show (1024 * r.1 + j.1) / 1024 = r.1 by omega, show (1024 * r.1 + j.1) % 1024 = j.1 by omega]
      by_cases h1 : r.1 = pos + i'
      · rw [if_pos ⟨h1, Nat.zero_le _, by omega⟩, hsb_nu]
        rw [hrel.2.1 ⟨pos + (i' + 1), by omega⟩ j (by dsimp; omega) (by dsimp; omega)]
        rw [show bNext.row r = bNext.row ⟨pos + i', by omega⟩ from congrArg bNext.row (Fin.ext h1)]
        have hrb : bNext.row ⟨pos + i', by omega⟩ = bCur.row ⟨pos + (i' + 1), by omega⟩ := by
          apply _root_.Vector.ext; intro col hcol
          change (bNext.row ⟨pos + i', by omega⟩)[(⟨col, hcol⟩ : Fin n)] = _
          rw [Submission.W6.EuclidMath.lincomb2_row_r1]; simp [show pos + i' + 1 = pos + (i' + 1) by omega]
        rw [hrb]
      · rw [if_neg (fun h => h1 h.1), if_neg (fun h => by omega)]
        change swapBasisFrom vals (pos + i') (pos + (i' + 1)) 0 n (CellStaging64.nu r.1 j.1) = _
        rw [hsb_nu, hrel.2.1 r j (by omega) hjr, Submission.W6.EuclidMath.lincomb2_row_other bCur (pos + i') (by omega) 0 1 1 0 r h1 (by omega)]
    · rw [hvalsSw _ (by intro h; cases congrArg Cell.kind h)]; exact hrel.2.2 k hk
  have hconstNext : CellLovasz64.Constants valsSw :=
    ⟨(hvalsSw _ (by intro h; cases congrArg Cell.kind h)).trans hconst.1,
     (hvalsSw _ (by intro h; cases congrArg Cell.kind h)).trans hconst.2⟩
  have hcy_a : AluFast.aluCycles eu_row_args = 3 ∧ eu_row_args.length = 3 := ⟨by decide, rfl⟩
  refine ⟨a8.setPC (pcAt 6208), _, _, valsSw, g, bNext, zNext,
    ((((((((cBne.trans cS0).trans cS1).trans cS2).trans cS3).trans cLdP).trans cArgs).trans cJal).trans cSw).trans cJmp,
    rfl, realizes_of_memory ha8_real (by simp only [mem_setPC]), invNext', hrelNext, hconstNext,
    fun slot hsl => by
      rw [getMem_setPC, ha8_ctrl slot hsl]
      simp only [a7, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq ha6_mem]
      simp only [a4, a3, a2, a1, getMem_setPC, w6EuZAddr, Nat.zero_mul, Nat.add_zero, Nat.one_mul]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (eu_z1_ok hi160).1 hsl), getMem_setPC,
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (eu_z0_ok hi160).1 hsl), getMem_setPC,
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (eu_z1_ok hi160').1 hsl), getMem_setPC,
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (eu_z0_ok hi160').1 hsl), getMem_setPC, rrz_getMem_of_mem_eq hu6_mem],
    fun r hr => by
      rw [getReg_setPC, ha8_reg r hr]
      rcases hr with rfl|rfl|rfl <;>
        (simp only [a7, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact ha6_keep _ (by simp)),
    by rw [getMem_setPC]; unfold w6EuScrAddr
       rw [ha8_w6 _ (rrz_eu_scr_ok (by decide)) (Or.inl (by unfold ES_I; omega))]
       simp only [a7, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq ha6_mem]
       exact (ha4_out (W6_EU_SCR + ES_I) (rrz_eu_scr_ok (by decide)) (Or.inr (by have : W6_EU_SCR = W6_EUCLID_OFF + 192 * 16 := rfl; omega))).trans hI,
    fun idx hidx => by
      have hlt_scr : ∀ w < 2, W6_EUCLID_OFF + idx * 16 + w * 8 < W6_EU_SCR + 48 := fun w hw => by
        have : W6_EU_SCR = W6_EUCLID_OFF + 192 * 16 := rfl; omega
      unfold readEuZ128 w6EuZAddr
      rw [getMem_setPC, getMem_setPC,
        ha8_w6 _ (rrz_eu_z_ok (by omega) (by decide)).1 (Or.inl (hlt_scr 1 (by decide))),
        ha8_w6 _ (rrz_eu_z_ok (by omega) (by decide)).1 (Or.inl (hlt_scr 0 (by decide)))]
      simp only [a7, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq ha6_mem]
      by_cases h1 : idx = i' + 1
      · subst h1; simp only [zNext, Function.update_self]
        have hne : w6Addr (w6Heap cfg p k a b) (W6_EUCLID_OFF + (i' + 1) * 16) ≠ w6Addr (w6Heap cfg p k a b) (W6_EUCLID_OFF + (i' + 1) * 16 + 8) :=
          w6Addr_ne_of_ne hsp (eu_z0_ok hi160).1 (eu_z1_ok hi160).1 (by omega)
        simp only [a4, a3, getMem_setPC, w6EuZAddr, Nat.zero_mul, Nat.add_zero, Nat.one_mul, heap, MachineState.getMem_setMem_eq]
        rw [getMem_setMem_ne _ _ _ _ hne, getMem_setPC, MachineState.getMem_setMem_eq]; unfold AluFast.s128; decide
      · by_cases h2 : idx = i'
        · subst h2; simp only [zNext, Function.update_of_ne h1, Function.update_self]
          simp only [a4, a3, a2, a1, getMem_setPC, w6EuZAddr, Nat.zero_mul, Nat.add_zero, Nat.one_mul, heap]
          rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (eu_z1_ok hi160').1 (eu_z1_ok hi160).1 (by omega)), getMem_setPC,
            getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (eu_z1_ok hi160').1 (eu_z0_ok hi160).1 (by omega)), getMem_setPC,
            MachineState.getMem_setMem_eq,
            getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (eu_z0_ok hi160').1 (eu_z1_ok hi160).1 (by omega)), getMem_setPC,
            getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (eu_z0_ok hi160').1 (eu_z0_ok hi160).1 (by omega)), getMem_setPC,
            getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (eu_z0_ok hi160').1 (eu_z1_ok hi160').1 (by omega)), getMem_setPC,
            MachineState.getMem_setMem_eq]
          exact s128_zero_hi_nat (by have := inv.hg_lt; omega)
        · simp only [zNext, Function.update_of_ne h1, Function.update_of_ne h2]
          rw [ha4_out _ (rrz_eu_z_ok (by omega) (by decide)).1 (by omega),
            ha4_out _ (rrz_eu_z_ok (by omega) (by decide)).1 (by omega)]
          exact hzMem idx hidx,
    fun off hoff hlt => by
      rw [getMem_setPC, ha8_w6 off hoff (Or.inl (by have : W6_EU_SCR = W6_EUCLID_OFF + 192 * 16 := rfl; omega))]
      simp only [a7, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq ha6_mem]
      exact ha4_out off hoff (Or.inl (by omega)),
    by omega, by omega⟩

private theorem eu_outer_branchB1_at {maxDim S a b p k n pos s_eff l : Nat} {cfg : W6Config}
    {b0 : Hex.Matrix Int n n} {vRat : _root_.Vector Rat n} {R_sq : Rat}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hind0 : b0.independent) (hred0 : PrefixSizeReduced b0 (pos + s_eff))
    (hgram0 : TargetBounds.GramGrowth n (Submission.W6.EuclidMath.detAt b0))
    (hrows0 : ∀ r : Fin n, r.1 ≤ pos + l → rowNorm b0 r ≤ 261 * TargetBounds.A)
    (hs155 : s_eff ≤ 175) (hstop : pos + s_eff ≤ n) (hl : l < s_eff)
    (hratio : ∀ r (hr : r < s_eff), R_sq ≤ 2 ^ 24 * Submission.W6.EuclidMath.gsNormSq b0 ⟨pos + r, by omega⟩)
    (hshort : Submission.W6.EuclidMath.gsProjNormSq b0 pos vRat ≤ 2 * R_sq)
    (hdec : Submission.W6.EuclidMath.gsProjNormSq b0 pos vRat < Submission.W6.EuclidMath.gsNormSq b0 ⟨pos, by omega⟩)
    (i' g : Nat) (bCur : Hex.Matrix Int n n) (z : Nat → Int)
    (inv : Submission.W6.EuclidMath.EuclidMathInv b0 pos s_eff l vRat R_sq (i' + 1) bCur g z)
    (s u6 : State) (vals : Heap)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hrel : EuclidHeapRel b0 bCur pos (i' + 1) vals)
    (hconst : CellLovasz64.Constants vals)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hctrlPos : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_POS) = BitVec.ofNat 64 pos)
    (hI : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_I) = BitVec.ofNat 64 (i' + 1))
    (hzMem : ∀ idx < s_eff, readEuZ128 s (w6Heap cfg p k a b) idx = z idx)
    (hu6_pc : u6.pc = pcAt 6136) (hu6_mem : u6.mem = s.mem)
    (hu6_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → u6.getReg r = s.getReg r)
    (hu6_10 : u6.getReg .x10 = s.getMem (w6EuZAddr (w6Heap cfg p k a b) i' 0))
    (hu6_11 : u6.getReg .x11 = BitVec.ofNat 64 g)
    (hu6_5_ne : u6.getReg .x5 ≠ 0#64) (hzi0 : z i' ≠ 0) :
    let heap := w6Heap cfg p k a b
    let r1 := pos + i'
    let r2 := pos + (i' + 1)
    ∃ (b16s : State) (stB1 cyB1 : Nat) (valsLC : Heap) (g' β d : Nat) (α c : Int),
      let b1 := Submission.W6.EuclidMath.lincomb2 bCur r1 (by have := inv.hi_le; omega) α β c d
      let z0' := Function.update (Function.update z i' (g' : Int)) (i' + 1) 0
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) u6 b16s stB1 cyB1 ∧
      b16s.pc = pcAt 6186 ∧
      Realizes b16s heap valsLC ∧
      (∀ r col : Fin n, valsLC (CellStaging64.basis r.1 col.1) = (b1.row r)[col]) ∧
      (∀ r j : Fin n, r.1 ≤ r2 → j.1 < r1 → j.1 < r.1 →
        valsLC (CellStaging64.nu r.1 j.1) = Submission.W6.EuclidMath.scaledGsCoord b0 (b1.row r) j) ∧
      (∀ k (hk : k ≤ n), valsLC (CellReduction64.determinant k) = Submission.W6.EuclidMath.detAt b0 k) ∧
      CellLovasz64.Constants valsLC ∧
      ControlFrame s b16s heap ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → b16s.getReg r = s.getReg r) ∧
      (∀ idx < s_eff, readEuZ128 b16s heap idx = z0' idx) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off < W6_EUCLID_OFF → b16s.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
      b16s.getMem (w6EuScrAddr heap ES_I) = BitVec.ofNat 64 (i' + 1) ∧
      b16s.getMem (w6EuScrAddr heap ES_G) = BitVec.ofNat 64 g' ∧
      g' ≤ g ∧ α * (d : Int) - (β : Int) * c = 1 ∧
      Submission.W6.EuclidMath.RrzMathSafe b0 pos 0 r1 (b1.row ⟨r2, by have := inv.hi_le; omega⟩) z0' ∧
      (∀ col : Fin n, |((Submission.W6.EuclidMath.rrzMatLoop b0 r2 r1 b1).row ⟨r2, by have := inv.hi_le; omega⟩)[col]| < (2 : Int) ^ (32 * 19)) ∧
      (∀ j : Fin n, j.1 < r1 → |Submission.W6.EuclidMath.scaledGsCoord b0 ((Submission.W6.EuclidMath.rrzMatLoop b0 r2 r1 b1).row ⟨r2, by have := inv.hi_le; omega⟩) j| < (2 : Int) ^ (32 * 35137)) ∧
      Submission.W6.EuclidMath.RrzMathSafe b0 pos g' r1 ((Submission.W6.EuclidMath.rrzMatLoop b0 r2 r1 b1).row ⟨r1, by have := inv.hi_le; omega⟩) z0' ∧
      (∀ col : Fin n, |((Submission.W6.EuclidMath.rrzMatLoop b0 r1 r1 (Submission.W6.EuclidMath.rrzMatLoop b0 r2 r1 b1)).row ⟨r1, by have := inv.hi_le; omega⟩)[col]| < (2 : Int) ^ (32 * 19)) ∧
      (∀ j : Fin n, j.1 < r1 → |Submission.W6.EuclidMath.scaledGsCoord b0 ((Submission.W6.EuclidMath.rrzMatLoop b0 r1 r1 (Submission.W6.EuclidMath.rrzMatLoop b0 r2 r1 b1)).row ⟨r1, by have := inv.hi_le; omega⟩) j| < (2 : Int) ^ (32 * 35137)) ∧
      Submission.W6.EuclidMath.EuclidMathInv b0 pos s_eff l vRat R_sq i'
        (Submission.W6.EuclidMath.rrzMatLoop b0 r1 r1 (Submission.W6.EuclidMath.rrzMatLoop b0 r2 r1 b1)) g'
        (Submission.W6.EuclidMath.rrzMathLoop b0 pos g' r1 ((Submission.W6.EuclidMath.rrzMatLoop b0 r2 r1 b1).row ⟨r1, by have := inv.hi_le; omega⟩, z0')).2 ∧
      stB1 ≤ 100000000000 ∧ cyB1 ≤ 100000000000 := by
  intro heap r1 r2
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := hf.2.2.2.1
  have hi_le : i' + 1 ≤ l := inv.hi_le
  have hi160 : i' + 1 < 192 := by omega
  have hi160' : i' < 192 := by omega
  have hr1_eq : pos + (i' + 1) - 1 = pos + i' := by omega
  have hpos_ctrl_ok : CTRL_CUR_POS * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (CTRL_CUR_POS * 8) % 8 = 0 := by
    have := w6_extra_bytes_val; unfold CTRL_CUR_POS; omega
  let aw := s.getMem (w6EuZAddr heap i' 0)
  let ah := s.getMem (w6EuZAddr heap i' 1)
  have hza_ok0 := rrz_eu_z_ok hi160' (by decide : 0 < 2)
  have hza_ok1 := rrz_eu_z_ok hi160' (by decide : 1 < 2)
  have hzb_ok0 := rrz_eu_z_ok hi160 (by decide : 0 < 2)
  have hzb_ok1 := rrz_eu_z_ok hi160 (by decide : 1 < 2)
  have hcy_ptr : AluFast.aluCycles eu_z_ptr_x3 = 5 := by decide
  have hlen_ptr : eu_z_ptr_x3.length = 5 := rfl
  have cBne := w6_step_bne_ne (regions := regs) (target := 6147) (by decide) .x5 .x0 _
    (eu_code_at cfg 6136 67 rfl (by decide) _ rfl) u6 hu6_pc
    (by rw [getReg_x0]; exact hu6_5_ne) (by decide)
  have cJBez := w6_step_jal_x1 (regions := regs) (target := LBL_fn_bezout_64) (by decide) (BitVec.ofNat 21 2091244)
    (eu_code_at cfg 6147 78 rfl (by decide) _ rfl) (u6.setPC (pcAt 6147)) rfl (by decide)
  let b0s := ((u6.setPC (pcAt 6147)).setReg .x1 (pcAt 6148)).setPC (pcAt LBL_fn_bezout_64)
  have hzbds := inv.z_bounds hind0 hred0 hs155 hstop hl hratio hshort
  have ha_lt : |z i'| < 12288 := by simpa using hzbds.1 (by omega)
  have haw_toInt : aw.toInt = z i' :=
    (s128_toInt_lo_of_small (hi := ah) (lo := aw) (by change |readEuZ128 s heap i'| < 2 ^ 63; rw [hzMem i' (by omega)]; omega)).trans (hzMem i' (by omega))
  obtain ⟨b1s, stBz, cyBz, g', β, d, α, c, cBz, hb1_pc, hb1_mem, _, hg'1, hg'le, hga, hgβ, hβ1, hβle, hd, hdet1, hα_le, hc_le,
      hb1_10, hb1_11, hb1_12, hb1_13, hb1_14, hb1_reg, hstBz, hcyBz⟩ :=
    w6_bezout_64_at (cfg := cfg) (regs := regs) b0s aw g (pcAt 6148) rfl
      (by simp only [b0s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (pcAt_even 6148)
      (by simp only [b0s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu6_10, aw, heap])
      (by rw [haw_toInt]; exact hzi0) (by rw [haw_toInt]; omega)
      (by simp only [b0s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu6_11])
      inv.hg_pos (by have := inv.hg_lt; omega)
  have hb1_mem_s : b1s.mem = s.mem := hb1_mem.trans (by simp only [b0s, mem_setPC, mem_setReg_eq, hu6_mem])
  have hb1_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → b1s.getReg r = s.getReg r := fun r hr =>
    (hb1_reg r hr).trans (by rcases hr with rfl|rfl|rfl <;> (simp only [b0s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu6_keep _ (by simp)))
  let αw := b1s.getReg .x11; let cw := b1s.getReg .x13
  let baseScr : Word := BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR
  -- 6148..6167: store ES_G, ES_ALPHA, ES_BETA, ES_C, ES_D
  have cSG := w6_eu_sd_es hs hkp hp 6148 ES_G .x10 (by decide) (by decide) (by decide) (by decide)
    (eu_code_at cfg 6148 79 rfl (by decide) _ rfl) (eu_code_at cfg 6149 80 rfl (by decide) _ rfl)
    (eu_code_at cfg 6150 81 rfl (by decide) _ rfl) (eu_code_at cfg 6151 82 rfl (by decide) _ rfl)
    b1s hb1_pc ((hb1_keep .x28 (Or.inl rfl)).trans hx28) (BitVec.ofNat 64 g') hb1_10
  let b2s := ((b1s.setReg .x31 baseScr).setMem (w6EuScrAddr heap ES_G) (BitVec.ofNat 64 g')).setPC (pcAt 6152)
  have cSA := w6_eu_sd_es hs hkp hp 6152 ES_ALPHA .x11 (by decide) (by decide) (by decide) (by decide)
    (eu_code_at cfg 6152 83 rfl (by decide) _ rfl) (eu_code_at cfg 6153 84 rfl (by decide) _ rfl)
    (eu_code_at cfg 6154 85 rfl (by decide) _ rfl) (eu_code_at cfg 6155 86 rfl (by decide) _ rfl)
    b2s rfl (by simp only [b2s, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hb1_keep .x28 (Or.inl rfl)).trans hx28)
    αw (by simp only [b2s, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rfl)
  let b3s := ((b2s.setReg .x31 baseScr).setMem (w6EuScrAddr heap ES_ALPHA) αw).setPC (pcAt 6156)
  have cSB := w6_eu_sd_es hs hkp hp 6156 ES_BETA .x12 (by decide) (by decide) (by decide) (by decide)
    (eu_code_at cfg 6156 87 rfl (by decide) _ rfl) (eu_code_at cfg 6157 88 rfl (by decide) _ rfl)
    (eu_code_at cfg 6158 89 rfl (by decide) _ rfl) (eu_code_at cfg 6159 90 rfl (by decide) _ rfl)
    b3s rfl (by simp only [b3s, b2s, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hb1_keep .x28 (Or.inl rfl)).trans hx28)
    (BitVec.ofNat 64 β) (by simp only [b3s, b2s, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hb1_12])
  let b4s := ((b3s.setReg .x31 baseScr).setMem (w6EuScrAddr heap ES_BETA) (BitVec.ofNat 64 β)).setPC (pcAt 6160)
  have cSC := w6_eu_sd_es hs hkp hp 6160 ES_C .x13 (by decide) (by decide) (by decide) (by decide)
    (eu_code_at cfg 6160 91 rfl (by decide) _ rfl) (eu_code_at cfg 6161 92 rfl (by decide) _ rfl)
    (eu_code_at cfg 6162 93 rfl (by decide) _ rfl) (eu_code_at cfg 6163 94 rfl (by decide) _ rfl)
    b4s rfl (by simp only [b4s, b3s, b2s, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hb1_keep .x28 (Or.inl rfl)).trans hx28)
    cw (by simp only [b4s, b3s, b2s, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rfl)
  let b5s := ((b4s.setReg .x31 baseScr).setMem (w6EuScrAddr heap ES_C) cw).setPC (pcAt 6164)
  have cSD := w6_eu_sd_es hs hkp hp 6164 ES_D .x14 (by decide) (by decide) (by decide) (by decide)
    (eu_code_at cfg 6164 95 rfl (by decide) _ rfl) (eu_code_at cfg 6165 96 rfl (by decide) _ rfl)
    (eu_code_at cfg 6166 97 rfl (by decide) _ rfl) (eu_code_at cfg 6167 98 rfl (by decide) _ rfl)
    b5s rfl (by simp only [b5s, b4s, b3s, b2s, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hb1_keep .x28 (Or.inl rfl)).trans hx28)
    (BitVec.ofNat 64 d) (by simp only [b5s, b4s, b3s, b2s, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hb1_14])
  let b6s := ((b5s.setReg .x31 baseScr).setMem (w6EuScrAddr heap ES_D) (BitVec.ofNat 64 d)).setPC (pcAt 6168)
  have hb6_out : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → (off < W6_EU_SCR ∨ W6_EU_SCR + 40 ≤ off) →
      b6s.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff hout => by
    simp only [b6s, b5s, b4s, b3s, b2s, getMem_setPC, w6EuScrAddr]
    rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (rrz_eu_scr_ok (by decide)) (by unfold ES_D; omega)), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (rrz_eu_scr_ok (by decide)) (by unfold ES_C; omega)), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (rrz_eu_scr_ok (by decide)) (by unfold ES_BETA; omega)), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (rrz_eu_scr_ok (by decide)) (by unfold ES_ALPHA; omega)), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (rrz_eu_scr_ok (by decide)) (by unfold ES_G; omega)), getMem_setReg, rrz_getMem_of_mem_eq hb1_mem_s]
  have hb6_es : b6s.getMem (w6EuScrAddr heap ES_G) = BitVec.ofNat 64 g' ∧
      b6s.getMem (w6EuScrAddr heap ES_ALPHA) = αw ∧
      b6s.getMem (w6EuScrAddr heap ES_BETA) = BitVec.ofNat 64 β ∧
      b6s.getMem (w6EuScrAddr heap ES_C) = cw ∧
      b6s.getMem (w6EuScrAddr heap ES_D) = BitVec.ofNat 64 d := by
    refine ⟨?_, ?_, ?_, ?_, by simp only [b6s, getMem_setPC]; exact MachineState.getMem_setMem_eq⟩
    · simp only [b6s, b5s, b4s, b3s, b2s, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (rrz_eu_scr_ok (by decide)) (rrz_eu_scr_ok (by decide)) (by unfold ES_G ES_D; omega)), getMem_setReg, getMem_setPC,
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (rrz_eu_scr_ok (by decide)) (rrz_eu_scr_ok (by decide)) (by unfold ES_G ES_C; omega)), getMem_setReg, getMem_setPC,
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (rrz_eu_scr_ok (by decide)) (rrz_eu_scr_ok (by decide)) (by unfold ES_G ES_BETA; omega)), getMem_setReg, getMem_setPC,
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (rrz_eu_scr_ok (by decide)) (rrz_eu_scr_ok (by decide)) (by unfold ES_G ES_ALPHA; omega)), getMem_setReg, getMem_setPC,
        MachineState.getMem_setMem_eq]
    · simp only [b6s, b5s, b4s, b3s, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (rrz_eu_scr_ok (by decide)) (rrz_eu_scr_ok (by decide)) (by unfold ES_ALPHA ES_D; omega)), getMem_setReg, getMem_setPC,
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (rrz_eu_scr_ok (by decide)) (rrz_eu_scr_ok (by decide)) (by unfold ES_ALPHA ES_C; omega)), getMem_setReg, getMem_setPC,
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (rrz_eu_scr_ok (by decide)) (rrz_eu_scr_ok (by decide)) (by unfold ES_ALPHA ES_BETA; omega)), getMem_setReg, getMem_setPC,
        MachineState.getMem_setMem_eq]
    · simp only [b6s, b5s, b4s, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (rrz_eu_scr_ok (by decide)) (rrz_eu_scr_ok (by decide)) (by unfold ES_BETA ES_D; omega)), getMem_setReg, getMem_setPC,
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (rrz_eu_scr_ok (by decide)) (rrz_eu_scr_ok (by decide)) (by unfold ES_BETA ES_C; omega)), getMem_setReg, getMem_setPC,
        MachineState.getMem_setMem_eq]
    · simp only [b6s, b5s, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (rrz_eu_scr_ok (by decide)) (rrz_eu_scr_ok (by decide)) (by unfold ES_C ES_D; omega)), getMem_setReg, getMem_setPC,
        MachineState.getMem_setMem_eq]
  -- 6168..6180: reload ES_I, compute ptr z[i'+1], store z[i']:=(g',0), z[i'+1]:=(0,0)
  have cI2 := w6_eu_ld_es hs hkp hp 6168 ES_I .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (eu_code_at cfg 6168 99 rfl (by decide) _ rfl) (eu_code_at cfg 6169 100 rfl (by decide) _ rfl)
    (eu_code_at cfg 6170 101 rfl (by decide) _ rfl) (eu_code_at cfg 6171 102 rfl (by decide) _ rfl)
    b6s rfl (by simp only [b6s, b5s, b4s, b3s, b2s, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hb1_keep .x28 (Or.inl rfl)).trans hx28)
    (BitVec.ofNat 64 (i' + 1)) ((hb6_out (W6_EU_SCR + ES_I) (rrz_eu_scr_ok (by decide)) (Or.inr (by unfold ES_I; omega))).trans hI)
  let b7s := (b6s.setReg .x2 (BitVec.ofNat 64 (i' + 1))).setPC (pcAt 6172)
  have cPtr2 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6172)
    eu_z_ptr_x3 (by decide) (eu_code_slice cfg 103 5 (by decide) _ eu_z_ptr_bez_eq) (by decide) b7s rfl
  obtain ⟨b8s, hb8_def⟩ : ∃ b8s : State, b8s = (AluFast.execAluList b7s eu_z_ptr_x3).setPC (pcAt 6177) := ⟨_, rfl⟩
  change Cps _ _ _ ((AluFast.execAluList b7s eu_z_ptr_x3).setPC (pcAt 6177)) _ _ at cPtr2; rw [← hb8_def] at cPtr2
  have hb8_mem : b8s.mem = b6s.mem := by rw [hb8_def, mem_setPC, AluFast.mem_execAluList]; simp only [b7s, mem_setPC, mem_setReg_eq]
  have hb8_4 : b8s.getReg .x4 = w6EuZAddr heap (i' + 1) 0 := by
    rw [hb8_def]; simp only [eu_z_ptr_x3, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 4).toNat = 4 from rfl, eu_euclid_const, b7s, b6s, b5s, b4s, b3s, b2s,
      getReg_setMem, getReg_setReg_ite, (hb1_keep .x28 (Or.inl rfl)).trans hx28, heap]
    exact eu_z_ptr_bv heap (i' + 1) hi160
  have hb8_10 : b8s.getReg .x10 = BitVec.ofNat 64 g' := by
    rw [hb8_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x10 (by decide)]
    simp only [b7s, b6s, b5s, b4s, b3s, b2s, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hb1_10]
  have hb8_2 : b8s.getReg .x2 = BitVec.ofNat 64 (i' + 1) := by
    rw [hb8_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x2 (by decide)]
    simp only [b7s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  have hb8_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → b8s.getReg r = s.getReg r := fun r hr => by
    rcases hr with rfl|rfl|rfl <;>
      (rw [hb8_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ _ (by decide)];
       simp only [b7s, b6s, b5s, b4s, b3s, b2s, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hb1_keep _ (by simp))
  have cZ0 := w6_step_sd (regions := regs) (by decide) .x4 .x10 _
    (eu_code_at cfg 6177 108 rfl (by decide) _ rfl) b8s (by rw [hb8_def, pc_setPC])
    (by rw [hb8_4]; exact eu_z_addr_sub16 heap (i' + 1) (by omega)) (w6Addr_rw hs hkp hp hza_ok0.1 hza_ok0.2) hb8_10
  let b9s := (b8s.setMem (w6EuZAddr heap i' 0) (BitVec.ofNat 64 g')).setPC (pcAt 6178)
  have cZ1 := w6_step_sd (regions := regs) (by decide) .x4 .x0 _
    (eu_code_at cfg 6178 109 rfl (by decide) _ rfl) b9s rfl
    (by simp only [b9s, getReg_setPC, getReg_setMem, hb8_4]; exact eu_z_addr_sub8 heap (i' + 1) (by omega))
    (w6Addr_rw hs hkp hp hza_ok1.1 hza_ok1.2) (getReg_x0 _)
  let b10s := (b9s.setMem (w6EuZAddr heap i' 1) 0#64).setPC (pcAt 6179)
  have cZ2 := w6_step_sd (regions := regs) (by decide) .x4 .x0 _
    (eu_code_at cfg 6179 110 rfl (by decide) _ rfl) b10s rfl
    (by simp only [b10s, b9s, getReg_setPC, getReg_setMem, hb8_4]; exact eu_z_addr_add0 heap (i' + 1))
    (w6Addr_rw hs hkp hp hzb_ok0.1 hzb_ok0.2) (getReg_x0 _)
  let b11s := (b10s.setMem (w6EuZAddr heap (i' + 1) 0) 0#64).setPC (pcAt 6180)
  have cZ3 := w6_step_sd (regions := regs) (by decide) .x4 .x0 _
    (eu_code_at cfg 6180 111 rfl (by decide) _ rfl) b11s rfl
    (by simp only [b11s, b10s, b9s, getReg_setPC, getReg_setMem, hb8_4]; exact eu_z_addr_add8 heap (i' + 1))
    (w6Addr_rw hs hkp hp hzb_ok1.1 hzb_ok1.2) (getReg_x0 _)
  let b12s := (b11s.setMem (w6EuZAddr heap (i' + 1) 1) 0#64).setPC (pcAt 6181)
  have hb12_mem6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES →
      (off < W6_EUCLID_OFF + i' * 16 ∨ W6_EUCLID_OFF + (i' + 2) * 16 ≤ off) →
      b12s.getMem (w6Addr heap off) = b6s.getMem (w6Addr heap off) := fun off hoff hout => by
    simp only [b12s, b11s, b10s, b9s, getMem_setPC, w6EuZAddr, Nat.zero_mul, Nat.add_zero, Nat.one_mul]
    rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (eu_z1_ok hi160).1 (by omega)), getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (eu_z0_ok hi160).1 (by omega)), getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (eu_z1_ok hi160').1 (by omega)), getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (eu_z0_ok hi160').1 (by omega)), rrz_getMem_of_mem_eq hb8_mem]
  have hb6_real : Realizes b6s heap vals :=
    realizes_of_memory (rrz_realizes_of_setMem_euScr (s := b5s.setReg .x31 baseScr) (v := BitVec.ofNat 64 d) ES_D hsp (by decide) (realizes_of_memory
      (rrz_realizes_of_setMem_euScr (s := b4s.setReg .x31 baseScr) (v := cw) ES_C hsp (by decide) (realizes_of_memory
        (rrz_realizes_of_setMem_euScr (s := b3s.setReg .x31 baseScr) (v := BitVec.ofNat 64 β) ES_BETA hsp (by decide) (realizes_of_memory
          (rrz_realizes_of_setMem_euScr (s := b2s.setReg .x31 baseScr) (v := αw) ES_ALPHA hsp (by decide) (realizes_of_memory
            (rrz_realizes_of_setMem_euScr (s := b1s.setReg .x31 baseScr) (v := BitVec.ofNat 64 g') ES_G hsp (by decide)
              (realizes_of_memory hreal (by rw [mem_setReg_eq, hb1_mem_s]))) (by simp only [b2s, mem_setPC, mem_setReg_eq])))
          (by simp only [b3s, mem_setPC, mem_setReg_eq])))
        (by simp only [b4s, mem_setPC, mem_setReg_eq])))
      (by simp only [b5s, mem_setPC, mem_setReg_eq]))) (by simp only [b6s, mem_setPC])
  have hb12_real : Realizes b12s heap vals :=
    realizes_of_memory (realizes_of_setMem_w6Addr (s := b11s) (v := 0#64) hsp (eu_z1_ok hi160).1
      (realizes_of_memory (realizes_of_setMem_w6Addr (s := b10s) (v := 0#64) hsp (eu_z0_ok hi160).1
        (realizes_of_memory (realizes_of_setMem_w6Addr (s := b9s) (v := 0#64) hsp (eu_z1_ok hi160').1
          (realizes_of_memory (realizes_of_setMem_w6Addr (s := b8s) (v := BitVec.ofNat 64 g') hsp (eu_z0_ok hi160').1
            (realizes_of_memory hb6_real hb8_mem)) (by simp only [b9s, mem_setPC, w6EuZAddr, Nat.zero_mul, Nat.add_zero])))
          (by simp only [b10s, mem_setPC, w6EuZAddr, Nat.one_mul]))) (by simp only [b11s, mem_setPC, w6EuZAddr, Nat.zero_mul, Nat.add_zero])))
      (by simp only [b12s, mem_setPC, w6EuZAddr, Nat.one_mul])
  have hb12_ctrl : ControlFrame s b12s heap := fun slot hsl => by
    simp only [b12s, b11s, b10s, b9s, getMem_setPC, w6EuZAddr, Nat.zero_mul, Nat.add_zero, Nat.one_mul]
    rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (eu_z1_ok hi160).1 hsl), getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (eu_z0_ok hi160).1 hsl), getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (eu_z1_ok hi160').1 hsl), getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (eu_z0_ok hi160').1 hsl), rrz_getMem_of_mem_eq hb8_mem]
    simp only [b6s, b5s, b4s, b3s, b2s, getMem_setPC, w6EuScrAddr]
    rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (rrz_eu_scr_ok (by decide)) hsl), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (rrz_eu_scr_ok (by decide)) hsl), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (rrz_eu_scr_ok (by decide)) hsl), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (rrz_eu_scr_ok (by decide)) hsl), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (rrz_eu_scr_ok (by decide)) hsl), getMem_setReg, rrz_getMem_of_mem_eq hb1_mem_s]
  -- Invoke `euclid_step_bezout` for ALL math preconditions & postconditions!
  have hStepMath := Submission.W6.EuclidMath.euclid_step_bezout hn hind0 hred0 hgram0 hrows0 hs155 hstop hl
    (by omega : 1 ≤ i' + 1) hratio hshort hdec inv hg'1 hg'le hβ1 hβle hd
    (by simpa [haw_toInt] using hga) hgβ hdet1 (by simpa [haw_toInt] using hα_le) (by simpa [haw_toInt] using hc_le)
  obtain ⟨hfitB, hfitN, hsafe2, hfinB2, hfinN2, hsafe3, hfinB3, hfinN3, invNext⟩ := hStepMath
  let r1 := pos + i'; let r2 := pos + (i' + 1)
  let b1 := Submission.W6.EuclidMath.lincomb2 bCur r1 (by omega) α β c d
  let z0' := Function.update (Function.update z i' (g' : Int)) (i' + 1) 0
  have hβ_toInt : (BitVec.ofNat 64 β).toInt = (β : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := inv.hg_lt; omega),
      ite_eq_left_iff.mpr (fun h => absurd (by have := inv.hg_lt; omega) h)]
  have hd_toInt : (BitVec.ofNat 64 d).toInt = (d : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := inv.hg_lt; omega),
      ite_eq_left_iff.mpr (fun h => absurd (by have := inv.hg_lt; omega) h)]
  have hscr_ge : ∀ es, W6_EUCLID_OFF + (i' + 2) * 16 ≤ W6_EU_SCR + es := fun _ => by
    have : W6_EU_SCR = W6_EUCLID_OFF + 192 * 16 := rfl; omega
  -- 6181..6185: `w6_lincomb_pair_at`
  have cLdP := w6_step_ld (regions := regs) (by decide) .x6 .x28 _
    (eu_code_at cfg 6181 112 rfl (by decide) _ rfl) b12s rfl
    (by simp only [b12s, b11s, b10s, b9s, getReg_setPC, getReg_setMem, hb8_keep .x28 (Or.inl rfl), hx28, signExtend12_ofNat_small (by decide : 64 < 2048)]
        unfold w6Addr CTRL_CUR_POS; rw [← BitVec.ofNat_add])
    (w6Addr_rw hs hkp hp hpos_ctrl_ok.1 hpos_ctrl_ok.2)
    ((hb12_mem6 _ hpos_ctrl_ok.1 (Or.inl (by have : W6_EUCLID_OFF = 617656 := rfl; unfold CTRL_CUR_POS; omega))).trans
      ((hb6_out _ hpos_ctrl_ok.1 (Or.inl (by have := w6_eu_scr_val; unfold CTRL_CUR_POS; omega))).trans hctrlPos))
  let b13s := (b12s.setReg .x6 (BitVec.ofNat 64 pos)).setPC (pcAt 6182)
  have cArgsLC := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6182)
    eu_row_args (by decide) (eu_code_slice cfg 113 3 (by decide) _ eu_row_args_lc_eq) (by decide) b13s rfl
  obtain ⟨b14s, hb14_def⟩ : ∃ b14s : State, b14s = (AluFast.execAluList b13s eu_row_args).setPC (pcAt 6185) := ⟨_, rfl⟩
  change Cps _ _ _ ((AluFast.execAluList b13s eu_row_args).setPC (pcAt 6185)) _ _ at cArgsLC; rw [← hb14_def] at cArgsLC
  have hb14_mem : b14s.mem = b12s.mem := by rw [hb14_def, mem_setPC, AluFast.mem_execAluList]; simp only [b13s, mem_setPC, mem_setReg_eq]
  have hb13_2 : b13s.getReg .x2 = BitVec.ofNat 64 (i' + 1) := by
    simp only [b13s, b12s, b11s, b10s, b9s, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hb8_2]
  have hb14_11 : b14s.getReg .x11 = BitVec.ofNat 64 r2 := by
    rw [hb14_def]; simp only [eu_row_args, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, b13s, getReg_setReg_ite, hb13_2, ← BitVec.ofNat_add]; rfl
  have hb14_10 : b14s.getReg .x10 = BitVec.ofNat 64 r1 := by
    rw [hb14_def]; simp only [eu_row_args, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, b13s, getReg_setReg_ite, hb13_2, ← BitVec.ofNat_add]
    exact rrz_sub1_nat (by omega) (by omega)
  have hb14_12 : b14s.getReg .x12 = BitVec.ofNat 64 r1 := by
    rw [hb14_def]; simp only [eu_row_args, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, b13s, getReg_setReg_ite, hb13_2, ← BitVec.ofNat_add,
      signExtend12_ofNat_small (by decide : 0 < 2048), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact rrz_sub1_nat (by omega) (by omega)
  have hb14_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → b14s.getReg r = s.getReg r := fun r hr => by
    rcases hr with rfl|rfl|rfl <;>
      (rw [hb14_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ _ (by decide)];
       simp only [b13s, b12s, b11s, b10s, b9s, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hb8_keep _ (by simp))
  have cJLC := w6_step_jal_x1 (regions := regs) (target := LBL_fn_lincomb_pair) (by decide) (BitVec.ofNat 21 2092012)
    (eu_code_at cfg 6185 116 rfl (by decide) _ rfl) b14s (by rw [hb14_def, pc_setPC]) (by decide)
  let b15s := (b14s.setReg .x1 (pcAt 6186)).setPC (pcAt LBL_fn_lincomb_pair)
  obtain ⟨b16s, stLC, cyLC, valsLC, cLC, hb16_pc, hb16_real, hvalsLC, hb16_ctrl, hb16_reg, hb16_w6, hstLC, hcyLC⟩ :=
    w6_lincomb_pair_at hs hkp hp b15s vals r1 r2 n r1 αw (BitVec.ofNat 64 β) cw (BitVec.ofNat 64 d) (pcAt 6186) rfl
      (by simp only [b15s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (pcAt_even 6186)
      (by simp only [b15s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hb14_10])
      (by simp only [b15s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hb14_11])
      (by simp only [b15s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hb14_12])
      (by omega) (by omega) (by omega) hn (by omega)
      (by rw [hb1_11]; rw [haw_toInt] at hα_le
          have h1 : |α| < (12288 : Int) := lt_of_le_of_lt hα_le ha_lt
          exact lt_trans h1 (by decide))
      (by rw [hβ_toInt, abs_of_nonneg (Int.natCast_nonneg β)]; have := inv.hg_lt; omega)
      (by rw [hb1_13]; rw [haw_toInt] at hc_le
          have h1 : |c| < (12289 : Int) := by linarith only [hc_le, ha_lt]
          exact lt_trans h1 (by decide))
      (by rw [hd_toInt, abs_of_nonneg (Int.natCast_nonneg d)]; have := inv.hg_lt; omega)
      (fun col hcol => by rw [hb1_11, hβ_toInt, hrel.1 ⟨r1, by omega⟩ ⟨col, hcol⟩, hrel.1 ⟨r2, by omega⟩ ⟨col, hcol⟩]; simpa only [hr1_eq] using (hfitB ⟨col, hcol⟩).1)
      (fun col hcol => by rw [hb1_13, hd_toInt, hrel.1 ⟨r1, by omega⟩ ⟨col, hcol⟩, hrel.1 ⟨r2, by omega⟩ ⟨col, hcol⟩]; simpa only [hr1_eq] using (hfitB ⟨col, hcol⟩).2)
      (fun j hj => by rw [hb1_11, hβ_toInt, hrel.2.1 ⟨r1, by omega⟩ ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega), hrel.2.1 ⟨r2, by omega⟩ ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega)]; simpa only [hr1_eq] using (hfitN ⟨j, by omega⟩ (by dsimp; omega)).1)
      (fun j hj => by rw [hb1_13, hd_toInt, hrel.2.1 ⟨r1, by omega⟩ ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega), hrel.2.1 ⟨r2, by omega⟩ ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega)]; simpa only [hr1_eq] using (hfitN ⟨j, by omega⟩ (by dsimp; omega)).2)
      (by simp only [b15s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hb14_keep .x28 (Or.inl rfl)).trans hx28)
      (by simp only [b15s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hb14_keep .x29 (Or.inr (Or.inl rfl))).trans hx29)
      (realizes_of_memory hb12_real (by simp only [b15s, mem_setPC, mem_setReg_eq, hb14_mem]))
      (by simp only [b15s, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq hb14_mem]
          exact (hb12_mem6 _ (by decide) (Or.inl (by have : W6_EUCLID_OFF = 617656 := rfl; unfold W6_CTRL_OFF CTRL_N; omega))).trans
            ((hb6_out _ (by decide) (Or.inl (by have := w6_eu_scr_val; unfold W6_CTRL_OFF CTRL_N; omega))).trans hctrlN))
      (by simp only [b15s, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq hb14_mem]; exact (hb12_mem6 _ (rrz_eu_scr_ok (by decide)) (Or.inr (hscr_ge ES_ALPHA))).trans hb6_es.2.1)
      (by simp only [b15s, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq hb14_mem]; exact (hb12_mem6 _ (rrz_eu_scr_ok (by decide)) (Or.inr (hscr_ge ES_BETA))).trans hb6_es.2.2.1)
      (by simp only [b15s, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq hb14_mem]; exact (hb12_mem6 _ (rrz_eu_scr_ok (by decide)) (Or.inr (hscr_ge ES_C))).trans hb6_es.2.2.2.1)
      (by simp only [b15s, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq hb14_mem]; exact (hb12_mem6 _ (rrz_eu_scr_ok (by decide)) (Or.inr (hscr_ge ES_D))).trans hb6_es.2.2.2.2)
  have hb16_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → b16s.getReg r = s.getReg r := fun r hr =>
    (hb16_reg r hr).trans (by rcases hr with rfl|rfl|rfl <;> (simp only [b15s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hb14_keep _ (by simp)))
  -- Prove `b1` heap relation directly
  have hr2_eq : (⟨r1 + 1, by omega⟩ : Fin n) = ⟨r2, by omega⟩ := Fin.ext (by dsimp [r1, r2]; omega)
  have hlc_B : ∀ r col : Fin n, valsLC (CellStaging64.basis r.1 col.1) = (b1.row r)[col] := fun r col => by
    rw [hvalsLC _ (by simp [CellStaging64.basis])]
    change lincombNuFrom (lincombBasisFrom vals r1 r2 0 n αw.toInt (BitVec.ofNat 64 β).toInt cw.toInt (BitVec.ofNat 64 d).toInt)
      r1 r2 0 r1 αw.toInt (BitVec.ofNat 64 β).toInt cw.toInt (BitVec.ofNat 64 d).toInt ⟨.basis, 1024 * r.1 + col.1⟩ = _
    unfold lincombNuFrom lincombBasisFrom; dsimp only
    rw [hb1_11, hβ_toInt, hb1_13, hd_toInt,
      show (1024 * r.1 + col.1) / 1024 = r.1 by omega, show (1024 * r.1 + col.1) % 1024 = col.1 by omega]
    by_cases h1 : r.1 = r1
    · rw [if_pos ⟨h1, Nat.zero_le _, col.isLt⟩, hrel.1 ⟨r1, by omega⟩ col, hrel.1 ⟨r2, by omega⟩ col]
      rw [show b1.row r = b1.row ⟨r1, by omega⟩ from congrArg b1.row (Fin.ext h1)]
      dsimp only [b1]; rw [Submission.W6.EuclidMath.lincomb2_row_r1, hr2_eq]
    · by_cases h2 : r.1 = r2
      · rw [if_neg (fun h => h1 h.1), if_pos ⟨h2, Nat.zero_le _, col.isLt⟩,
          hrel.1 ⟨r1, by omega⟩ col, hrel.1 ⟨r2, by omega⟩ col]
        rw [show b1.row r = b1.row ⟨r1 + 1, by omega⟩ from congrArg b1.row (Fin.ext (by dsimp [r1, r2] at h2 ⊢; omega))]
        dsimp only [b1]; rw [Submission.W6.EuclidMath.lincomb2_row_r2, hr2_eq]
      · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h2 h.1)]
        change vals (CellStaging64.basis r.1 col.1) = _
        dsimp only [b1]; rw [hrel.1 r col, Submission.W6.EuclidMath.lincomb2_row_other bCur r1 (by omega) α β c d r h1 (by omega)]
  have hlc_N : ∀ r j : Fin n, r.1 ≤ r2 → j.1 < r1 → j.1 < r.1 →
      valsLC (CellStaging64.nu r.1 j.1) = Submission.W6.EuclidMath.scaledGsCoord b0 (b1.row r) j := fun r j hr hj1 hjr => by
    have hlcb_nu : ∀ a b, lincombBasisFrom vals r1 r2 0 n α (β : Int) c (d : Int) (CellStaging64.nu a b) =
        vals (CellStaging64.nu a b) := fun _ _ => rfl
    rw [hvalsLC _ (by simp [CellStaging64.nu])]
    change lincombNuFrom (lincombBasisFrom vals r1 r2 0 n αw.toInt (BitVec.ofNat 64 β).toInt cw.toInt (BitVec.ofNat 64 d).toInt)
      r1 r2 0 r1 αw.toInt (BitVec.ofNat 64 β).toInt cw.toInt (BitVec.ofNat 64 d).toInt ⟨.nu, 1024 * r.1 + j.1⟩ = _
    unfold lincombNuFrom; dsimp only
    rw [hb1_11, hβ_toInt, hb1_13, hd_toInt,
      show (1024 * r.1 + j.1) / 1024 = r.1 by omega, show (1024 * r.1 + j.1) % 1024 = j.1 by omega]
    by_cases h1 : r.1 = r1
    · rw [if_pos ⟨h1, Nat.zero_le _, hj1⟩, hlcb_nu, hlcb_nu,
        hrel.2.1 ⟨r1, by omega⟩ j (by dsimp; omega) (by dsimp; omega),
        hrel.2.1 ⟨r2, by omega⟩ j (by dsimp; omega) (by dsimp; omega)]
      rw [show b1.row r = b1.row ⟨r1, by omega⟩ from congrArg b1.row (Fin.ext h1)]
      have hsc := (scaledGsCoord_lincomb hind0 ((inv.mem _).mp (Submission.W6.EuclidMath.memLattice_row bCur ⟨r1, by omega⟩))
        ((inv.mem _).mp (Submission.W6.EuclidMath.memLattice_row bCur ⟨r2, by omega⟩)) α β j).2
      have hrow_eq : b1.row ⟨r1, by omega⟩ = _root_.Vector.ofFn fun col => α * (bCur.row ⟨r1, by omega⟩)[col] + (β : Int) * (bCur.row ⟨r2, by omega⟩)[col] := by
        apply _root_.Vector.ext; intro col hcol
        rw [_root_.Vector.getElem_ofFn]
        change (b1.row ⟨r1, by omega⟩)[(⟨col, hcol⟩ : Fin n)] = _
        dsimp only [b1]; rw [Submission.W6.EuclidMath.lincomb2_row_r1, hr2_eq]
      rw [hrow_eq, hsc]
    · by_cases h2 : r.1 = r2
      · rw [if_neg (fun h => h1 h.1), if_pos ⟨h2, Nat.zero_le _, hj1⟩, hlcb_nu, hlcb_nu,
          hrel.2.1 ⟨r1, by omega⟩ j (by dsimp; omega) (by dsimp; omega),
          hrel.2.1 ⟨r2, by omega⟩ j (by dsimp; omega) (by dsimp; omega)]
        rw [show b1.row r = b1.row ⟨r1 + 1, by omega⟩ from congrArg b1.row (Fin.ext (by dsimp [r1, r2] at h2 ⊢; omega))]
        have hsc := (scaledGsCoord_lincomb hind0 ((inv.mem _).mp (Submission.W6.EuclidMath.memLattice_row bCur ⟨r1, by omega⟩))
          ((inv.mem _).mp (Submission.W6.EuclidMath.memLattice_row bCur ⟨r2, by omega⟩)) c d j).2
        have hrow_eq : b1.row ⟨r1 + 1, by omega⟩ = _root_.Vector.ofFn fun col => c * (bCur.row ⟨r1, by omega⟩)[col] + (d : Int) * (bCur.row ⟨r2, by omega⟩)[col] := by
          apply _root_.Vector.ext; intro col hcol
          rw [_root_.Vector.getElem_ofFn]
          change (b1.row ⟨r1 + 1, by omega⟩)[(⟨col, hcol⟩ : Fin n)] = _
          dsimp only [b1]; rw [Submission.W6.EuclidMath.lincomb2_row_r2, hr2_eq]
        rw [hrow_eq, hsc]
      · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h2 h.1)]
        change lincombBasisFrom vals r1 r2 0 n α (β : Int) c (d : Int) (CellStaging64.nu r.1 j.1) = _
        dsimp only [b1]; rw [hlcb_nu, hrel.2.1 r j (by omega) hjr, Submission.W6.EuclidMath.lincomb2_row_other bCur r1 (by omega) α β c d r h1 (by omega)]
  have hlc_D : ∀ k (hk : k ≤ n), valsLC (CellReduction64.determinant k) = Submission.W6.EuclidMath.detAt b0 k := fun k hk => by
    rw [hvalsLC _ (by simp [CellReduction64.determinant])]; exact hrel.2.2 k hk
  have hlc_const : CellLovasz64.Constants valsLC :=
    ⟨(hvalsLC _ (by decide)).trans hconst.1, (hvalsLC _ (by decide)).trans hconst.2⟩
  have hb16_z : ∀ idx < s_eff, readEuZ128 b16s heap idx = z0' idx := fun idx hidx => by
    have hlt_scr : ∀ w < 2, W6_EUCLID_OFF + idx * 16 + w * 8 < W6_EU_SCR + 48 := fun _ _ => by
      have : W6_EU_SCR = W6_EUCLID_OFF + 192 * 16 := rfl; omega
    unfold readEuZ128 w6EuZAddr
    rw [hb16_w6 _ (rrz_eu_z_ok (by omega) (by decide)).1 (Or.inl (hlt_scr 1 (by decide))),
      hb16_w6 _ (rrz_eu_z_ok (by omega) (by decide)).1 (Or.inl (hlt_scr 0 (by decide)))]
    simp only [b15s, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq hb14_mem]
    by_cases h1 : idx = i' + 1
    · subst h1; simp only [z0', Function.update_self]
      have hne : w6Addr (w6Heap cfg p k a b) (W6_EUCLID_OFF + (i' + 1) * 16) ≠ w6Addr (w6Heap cfg p k a b) (W6_EUCLID_OFF + (i' + 1) * 16 + 8) :=
        w6Addr_ne_of_ne hsp (eu_z0_ok hi160).1 (eu_z1_ok hi160).1 (by omega)
      simp only [b12s, b11s, getMem_setPC, w6EuZAddr, Nat.zero_mul, Nat.add_zero, Nat.one_mul, heap, MachineState.getMem_setMem_eq]
      rw [getMem_setMem_ne _ _ _ _ hne, getMem_setPC, MachineState.getMem_setMem_eq]; unfold AluFast.s128; decide
    · by_cases h2 : idx = i'
      · subst h2; simp only [z0', Function.update_of_ne h1, Function.update_self]
        simp only [b12s, b11s, b10s, b9s, getMem_setPC, w6EuZAddr, Nat.zero_mul, Nat.add_zero, Nat.one_mul, heap]
        rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (eu_z1_ok hi160').1 (eu_z1_ok hi160).1 (by omega)), getMem_setPC,
          getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (eu_z1_ok hi160').1 (eu_z0_ok hi160).1 (by omega)), getMem_setPC, MachineState.getMem_setMem_eq,
          getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (eu_z0_ok hi160').1 (eu_z1_ok hi160).1 (by omega)), getMem_setPC,
          getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (eu_z0_ok hi160').1 (eu_z0_ok hi160).1 (by omega)), getMem_setPC,
          getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (eu_z0_ok hi160').1 (eu_z1_ok hi160').1 (by omega)), getMem_setPC, MachineState.getMem_setMem_eq]
        exact s128_zero_hi_nat (by have := inv.hg_lt; omega)
      · simp only [z0', Function.update_of_ne h1, Function.update_of_ne h2]
        rw [hb12_mem6 _ (rrz_eu_z_ok (by omega) (by decide)).1 (by omega),
          hb12_mem6 _ (rrz_eu_z_ok (by omega) (by decide)).1 (by omega),
          hb6_out _ (rrz_eu_z_ok (by omega) (by decide)).1 (Or.inl (by have : W6_EU_SCR = W6_EUCLID_OFF + 192 * 16 := rfl; omega)),
          hb6_out _ (rrz_eu_z_ok (by omega) (by decide)).1 (Or.inl (by have : W6_EU_SCR = W6_EUCLID_OFF + 192 * 16 := rfl; omega))]
        exact hzMem idx hidx
  have hb16_out : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off < W6_EUCLID_OFF →
      b16s.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff hlt => by
    rw [hb16_w6 off hoff (Or.inl (by have : W6_EU_SCR = W6_EUCLID_OFF + 192 * 16 := rfl; omega))]
    simp only [b15s, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq hb14_mem]
    exact (hb12_mem6 off hoff (Or.inl (by omega))).trans (hb6_out off hoff (Or.inl (by have : W6_EU_SCR = W6_EUCLID_OFF + 192 * 16 := rfl; omega)))
  
  have hb16_I : b16s.getMem (w6EuScrAddr heap ES_I) = BitVec.ofNat 64 (i' + 1) := by
    unfold w6EuScrAddr; rw [hb16_w6 _ (rrz_eu_scr_ok (by decide)) (Or.inl (by unfold ES_I; omega))]
    simp only [b15s, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq hb14_mem]
    exact (hb12_mem6 _ (rrz_eu_scr_ok (by decide)) (Or.inr (hscr_ge ES_I))).trans
      ((hb6_out _ (rrz_eu_scr_ok (by decide)) (Or.inr (by unfold ES_I; omega))).trans hI)
  have hb16_G : b16s.getMem (w6EuScrAddr heap ES_G) = BitVec.ofNat 64 g' := by
    unfold w6EuScrAddr; rw [hb16_w6 _ (rrz_eu_scr_ok (by decide)) (Or.inl (by unfold ES_G; omega))]
    simp only [b15s, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq hb14_mem]
    exact (hb12_mem6 _ (rrz_eu_scr_ok (by decide)) (Or.inr (hscr_ge ES_G))).trans hb6_es.1
  have hcy_lc : AluFast.aluCycles eu_row_args = 3 ∧ eu_row_args.length = 3 := ⟨by decide, rfl⟩
  have hCpsB1 := (((((((cBne.trans cJBez).trans cBz).trans cSG).trans cSA).trans cSB).trans cSC).trans cSD)
  have hCpsB2 := (((((((((hCpsB1.trans cI2).trans cPtr2).trans cZ0).trans cZ1).trans cZ2).trans cZ3).trans cLdP).trans cArgsLC).trans cJLC).trans cLC
  refine ⟨b16s, _, _, valsLC, g', β, d, α, c, hCpsB2, hb16_pc, hb16_real, hlc_B, hlc_N, hlc_D, hlc_const,
    fun slot hsl => by
      rw [hb16_ctrl slot hsl]
      simp only [b15s, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq hb14_mem]
      exact hb12_ctrl slot hsl,
    hb16_keep, hb16_z, hb16_out, hb16_I, hb16_G, hg'le, hdet1,
    by simpa only [hr1_eq, Nat.add_sub_cancel] using hsafe2,
    fun col => by simpa only [hr1_eq, Nat.add_sub_cancel] using hfinB2 col,
    fun j hj => by simpa only [hr1_eq, Nat.add_sub_cancel] using hfinN2 j hj,
    by simpa only [hr1_eq, Nat.add_sub_cancel] using hsafe3,
    fun col => by simpa only [hr1_eq, Nat.add_sub_cancel] using hfinB3 col,
    fun j hj => by simpa only [hr1_eq, Nat.add_sub_cancel] using hfinN3 j hj,
    by simpa only [hr1_eq, Nat.add_sub_cancel] using invNext,
    by have := inv.hg_lt; omega, by have := inv.hg_lt; omega⟩

private theorem eu_outer_branchB2_at {maxDim S a b p k n pos s_eff l : Nat} {cfg : W6Config}
    {b0 : Hex.Matrix Int n n} {vRat : _root_.Vector Rat n} {R_sq : Rat}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hind0 : b0.independent)
    (hs155 : s_eff ≤ 175) (hstop : pos + s_eff ≤ n) (hl : l < s_eff)
    (i' g g' β d : Nat) (α c : Int) (bCur : Hex.Matrix Int n n) (z : Nat → Int)
    (inv : Submission.W6.EuclidMath.EuclidMathInv b0 pos s_eff l vRat R_sq (i' + 1) bCur g z)
    (hg'le : g' ≤ g) (hdet1 : α * (d : Int) - (β : Int) * c = 1)
    (s b16s : State) (valsLC : Heap)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hctrlPos : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_POS) = BitVec.ofNat 64 pos)
    (hb16_pc : b16s.pc = pcAt 6186)
    (hb16_real : Realizes b16s (w6Heap cfg p k a b) valsLC)
    (hlc_B : ∀ r col : Fin n, valsLC (CellStaging64.basis r.1 col.1) = ((Submission.W6.EuclidMath.lincomb2 bCur (pos + i') (by have := inv.hi_le; omega) α β c d).row r)[col])
    (hlc_N : ∀ r j : Fin n, r.1 ≤ pos + (i' + 1) → j.1 < pos + i' → j.1 < r.1 →
      valsLC (CellStaging64.nu r.1 j.1) = Submission.W6.EuclidMath.scaledGsCoord b0 ((Submission.W6.EuclidMath.lincomb2 bCur (pos + i') (by have := inv.hi_le; omega) α β c d).row r) j)
    (hlc_D : ∀ k (hk : k ≤ n), valsLC (CellReduction64.determinant k) = Submission.W6.EuclidMath.detAt b0 k)
    (hlc_const : CellLovasz64.Constants valsLC)
    (hb16_ctrl_s : ControlFrame s b16s (w6Heap cfg p k a b))
    (hb16_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → b16s.getReg r = s.getReg r)
    (hb16_z : ∀ idx < s_eff, readEuZ128 b16s (w6Heap cfg p k a b) idx = Function.update (Function.update z i' (g' : Int)) (i' + 1) 0 idx)
    (hb16_out : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off < W6_EUCLID_OFF → b16s.getMem (w6Addr (w6Heap cfg p k a b) off) = s.getMem (w6Addr (w6Heap cfg p k a b) off))
    (hb16_I : b16s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_I) = BitVec.ofNat 64 (i' + 1))
    (hb16_G : b16s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_G) = BitVec.ofNat 64 g')
    (hsafe2 : Submission.W6.EuclidMath.RrzMathSafe b0 pos 0 (pos + i') ((Submission.W6.EuclidMath.lincomb2 bCur (pos + i') (by have := inv.hi_le; omega) α β c d).row ⟨pos + (i' + 1), by have := inv.hi_le; omega⟩) (Function.update (Function.update z i' (g' : Int)) (i' + 1) 0))
    (hfinB2 : ∀ col : Fin n, |((Submission.W6.EuclidMath.rrzMatLoop b0 (pos + (i' + 1)) (pos + i') (Submission.W6.EuclidMath.lincomb2 bCur (pos + i') (by have := inv.hi_le; omega) α β c d)).row ⟨pos + (i' + 1), by have := inv.hi_le; omega⟩)[col]| < (2 : Int) ^ (32 * 19))
    (hfinN2 : ∀ j : Fin n, j.1 < pos + i' → |Submission.W6.EuclidMath.scaledGsCoord b0 ((Submission.W6.EuclidMath.rrzMatLoop b0 (pos + (i' + 1)) (pos + i') (Submission.W6.EuclidMath.lincomb2 bCur (pos + i') (by have := inv.hi_le; omega) α β c d)).row ⟨pos + (i' + 1), by have := inv.hi_le; omega⟩) j| < (2 : Int) ^ (32 * 35137))
    (hsafe3 : Submission.W6.EuclidMath.RrzMathSafe b0 pos g' (pos + i') ((Submission.W6.EuclidMath.rrzMatLoop b0 (pos + (i' + 1)) (pos + i') (Submission.W6.EuclidMath.lincomb2 bCur (pos + i') (by have := inv.hi_le; omega) α β c d)).row ⟨pos + i', by have := inv.hi_le; omega⟩) (Function.update (Function.update z i' (g' : Int)) (i' + 1) 0))
    (hfinB3 : ∀ col : Fin n, |((Submission.W6.EuclidMath.rrzMatLoop b0 (pos + i') (pos + i') (Submission.W6.EuclidMath.rrzMatLoop b0 (pos + (i' + 1)) (pos + i') (Submission.W6.EuclidMath.lincomb2 bCur (pos + i') (by have := inv.hi_le; omega) α β c d))).row ⟨pos + i', by have := inv.hi_le; omega⟩)[col]| < (2 : Int) ^ (32 * 19))
    (hfinN3 : ∀ j : Fin n, j.1 < pos + i' → |Submission.W6.EuclidMath.scaledGsCoord b0 ((Submission.W6.EuclidMath.rrzMatLoop b0 (pos + i') (pos + i') (Submission.W6.EuclidMath.rrzMatLoop b0 (pos + (i' + 1)) (pos + i') (Submission.W6.EuclidMath.lincomb2 bCur (pos + i') (by have := inv.hi_le; omega) α β c d))).row ⟨pos + i', by have := inv.hi_le; omega⟩) j| < (2 : Int) ^ (32 * 35137)) :
    let heap := w6Heap cfg p k a b
    let r1 := pos + i'
    let r2 := pos + (i' + 1)
    let b1 := Submission.W6.EuclidMath.lincomb2 bCur r1 (by have := inv.hi_le; omega) α β c d
    let b2 := Submission.W6.EuclidMath.rrzMatLoop b0 r2 r1 b1
    let b3 := Submission.W6.EuclidMath.rrzMatLoop b0 r1 r1 b2
    let z0' := Function.update (Function.update z i' (g' : Int)) (i' + 1) 0
    let zNext := (Submission.W6.EuclidMath.rrzMathLoop b0 pos g' r1 (b2.row ⟨r1, by have := inv.hi_le; omega⟩, z0')).2
    ∃ b27s stB2 cyB2 valsR2,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) b16s b27s stB2 cyB2 ∧
      b27s.pc = pcAt 6208 ∧
      Realizes b27s heap valsR2 ∧
      EuclidHeapRel b0 b3 pos i' valsR2 ∧
      CellLovasz64.Constants valsR2 ∧
      ControlFrame s b27s heap ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → b27s.getReg r = s.getReg r) ∧
      b27s.getMem (w6EuScrAddr heap ES_I) = BitVec.ofNat 64 (i' + 1) ∧
      (∀ idx < s_eff, readEuZ128 b27s heap idx = zNext idx) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off < W6_EUCLID_OFF → b27s.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
      stB2 ≤ 214000000000000 ∧ cyB2 ≤ 214000000000000 := by
  intro heap r1 r2 b1 b2 b3 z0' zNext
  let regs := some (w6ExtRegs cfg p k S a b)
  have hi_le : i' + 1 ≤ l := inv.hi_le
  have hr1_eq : pos + (i' + 1) - 1 = pos + i' := by omega
  have hpos_ctrl_ok : CTRL_CUR_POS * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (CTRL_CUR_POS * 8) % 8 = 0 := by
    have := w6_extra_bytes_val; unfold CTRL_CUR_POS; omega
  have cI3 := w6_eu_ld_es hs hkp hp 6186 ES_I .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (eu_code_at cfg 6186 117 rfl (by decide) _ rfl) (eu_code_at cfg 6187 118 rfl (by decide) _ rfl)
    (eu_code_at cfg 6188 119 rfl (by decide) _ rfl) (eu_code_at cfg 6189 120 rfl (by decide) _ rfl)
    b16s hb16_pc ((hb16_keep .x28 (Or.inl rfl)).trans hx28) (BitVec.ofNat 64 (i' + 1)) hb16_I
  let b17s := (b16s.setReg .x2 (BitVec.ofNat 64 (i' + 1))).setPC (pcAt 6190)
  have cLdP2 := w6_step_ld (regions := regs) (by decide) .x6 .x28 _
    (eu_code_at cfg 6190 121 rfl (by decide) _ rfl) b17s rfl
    (by simp only [b17s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hb16_keep .x28 (Or.inl rfl)).trans hx28,
          signExtend12_ofNat_small (by decide : 64 < 2048)]; unfold w6Addr CTRL_CUR_POS; rw [← BitVec.ofNat_add])
    (w6Addr_rw hs hkp hp hpos_ctrl_ok.1 hpos_ctrl_ok.2)
    (by simp only [b17s, getMem_setPC, getMem_setReg]; exact (hb16_out _ hpos_ctrl_ok.1 (by have : W6_EUCLID_OFF = 617656 := rfl; unfold CTRL_CUR_POS; omega)).trans hctrlPos)
  let b18s := (b17s.setReg .x6 (BitVec.ofNat 64 pos)).setPC (pcAt 6191)
  have cArgsR1 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6191)
    eu_rrz1_args (by decide) (eu_code_slice cfg 122 3 (by decide) _ eu_rrz1_args_eq) (by decide) b18s rfl
  obtain ⟨b19s, hb19_def⟩ : ∃ b19s : State, b19s = (AluFast.execAluList b18s eu_rrz1_args).setPC (pcAt 6194) := ⟨_, rfl⟩
  change Cps _ _ _ ((AluFast.execAluList b18s eu_rrz1_args).setPC (pcAt 6194)) _ _ at cArgsR1; rw [← hb19_def] at cArgsR1
  have hb19_mem : b19s.mem = b16s.mem := by rw [hb19_def, mem_setPC, AluFast.mem_execAluList]; simp only [b18s, b17s, mem_setPC, mem_setReg_eq]
  have hb19_10 : b19s.getReg .x10 = BitVec.ofNat 64 r2 := by
    rw [hb19_def]; simp only [eu_rrz1_args, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, b18s, b17s, getReg_setReg_ite, ← BitVec.ofNat_add]; rfl
  have hb19_11 : b19s.getReg .x11 = BitVec.ofNat 64 r1 := by
    rw [hb19_def]; simp only [eu_rrz1_args, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, b18s, b17s, getReg_setReg_ite, ← BitVec.ofNat_add]
    exact rrz_sub1_nat (by omega) (by omega)
  have hb19_12 : b19s.getReg .x12 = BitVec.ofNat 64 0 := by
    rw [hb19_def]; simp only [eu_rrz1_args, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      getReg_x0, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (by decide : 0 < 2048), BitVec.zero_add]
  have hb19_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → b19s.getReg r = s.getReg r := fun r hr => by
    rcases hr with rfl|rfl|rfl <;>
      (rw [hb19_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ _ (by decide)];
       simp only [b18s, b17s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hb16_keep _ (by simp))
  have cJR1 := w6_step_jal_x1 (regions := regs) (target := LBL_fn_reduce_row_with_z) (by decide) (BitVec.ofNat 21 2094080)
    (eu_code_at cfg 6194 125 rfl (by decide) _ rfl) b19s (by rw [hb19_def, pc_setPC]) (by decide)
  let b20s := (b19s.setReg .x1 (pcAt 6195)).setPC (pcAt LBL_fn_reduce_row_with_z)
  have hb1_pref : ∀ r : Fin n, r.1 < r1 → b1.row r = b0.row r := fun r hr =>
    (Submission.W6.EuclidMath.lincomb2_row_other bCur r1 (by omega) α β c d r (by omega) (by omega)).trans (inv.pref_row r (by omega))
  have hb1_r2_mem : Hex.Matrix.memLattice b0 (b1.row ⟨r2, by omega⟩) := by
    have h := (scaledGsCoord_lincomb hind0 ((inv.mem _).mp (Submission.W6.EuclidMath.memLattice_row bCur ⟨r1, by omega⟩))
      ((inv.mem _).mp (Submission.W6.EuclidMath.memLattice_row bCur ⟨r2, by omega⟩)) c d ⟨0, by omega⟩).1
    have hrow_eq : b1.row ⟨r2, by omega⟩ = _root_.Vector.ofFn fun col => c * (bCur.row ⟨r1, by omega⟩)[col] + (d : Int) * (bCur.row ⟨r2, by omega⟩)[col] := by
      apply _root_.Vector.ext; intro col hcol
      have hr2_f : (⟨r2, by omega⟩ : Fin n) = ⟨r1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hr2_f]; change (b1.row ⟨r1 + 1, by omega⟩)[(⟨col, hcol⟩ : Fin n)] = _
      dsimp only [b1]; rw [Submission.W6.EuclidMath.lincomb2_row_r2, _root_.Vector.getElem_ofFn]
    rwa [hrow_eq]
  have hbr2 := rrzMath_bridge (n := n) (pos := pos) (g_val := 0) (cnt := r1) hind0 (by omega)
    (rrzStagedHeap valsLC r2 n r1) (b1.row ⟨r2, by omega⟩) hb1_r2_mem (readEuZ128 b20s heap)
    (fun j hj col => by change valsLC (CellStaging64.basis j col.1) = _; rw [hlc_B ⟨j, by omega⟩ col, hb1_pref ⟨j, by omega⟩ hj])
    (fun j hj r hr => by change valsLC (CellStaging64.nu j r) = _; rw [hlc_N ⟨j, by omega⟩ ⟨r, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega), hb1_pref ⟨j, by omega⟩ hj])
    (fun j hj => by change valsLC (CellReduction64.determinant (j + 1)) = _; exact hlc_D (j + 1) (by omega))
    (fun col => by change (if col.1 < n then valsLC (CellStaging64.basis r2 col.1) else _) = _; rw [if_pos col.isLt]; exact hlc_B ⟨r2, by omega⟩ col)
    (fun r hr => by change (if r < r1 then valsLC (CellStaging64.nu r2 r) else _) = _; rw [if_pos hr]; exact hlc_N ⟨r2, by omega⟩ ⟨r, by omega⟩ le_rfl (by dsimp; omega) (by dsimp; omega))
    (eu_rrzMathSafe_g0 r1 (b1.row ⟨r2, by omega⟩) z0' (readEuZ128 b20s heap) hsafe2)
  have hb2_props := Submission.W6.EuclidMath.rrzMatLoop_props (pos := pos) (g_val := 0)
    (Submission.W6.EuclidMath.lincomb2_unimodular r1 (by omega) (Or.inl hdet1) inv.ind).1 (by omega : r2 < n) (by omega : r1 ≤ r2) hb1_pref (readEuZ128 b20s heap)
  obtain ⟨b21s, stR1, cyR1, valsR1, cR1, hb21_pc, hb21_real, hR1_B, hR1_N, hR1_D, hR1_C, hb21_ctrl, hb21_reg, hb21_z, hb21_w6, hstR1, hcyR1⟩ :=
    w6_reduce_row_with_z_at hs hkp hp r2 r1 0 n pos (by omega) (by omega) hn (by omega) (by decide) b20s valsLC (pcAt 6195) (pcAt_even 6195) rfl
      (by simp only [b20s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      (by simp only [b20s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hb19_10])
      (by simp only [b20s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hb19_11])
      (by simp only [b20s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hb19_12])
      (by simp only [b20s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hb19_keep .x28 (Or.inl rfl)).trans hx28)
      (by simp only [b20s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hb19_keep .x29 (Or.inr (Or.inl rfl))).trans hx29)
      (realizes_of_memory hb16_real (by simp only [b20s, mem_setPC, mem_setReg_eq, hb19_mem]))
      (by simp only [b20s, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq hb19_mem]; exact (hb16_out (CTRL_N * 8) (by decide) (by have : W6_EUCLID_OFF = 617656 := rfl; unfold CTRL_N; omega)).trans hctrlN)
      (by simp only [b20s, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq hb19_mem]; exact (hb16_out (CTRL_CUR_POS * 8) hpos_ctrl_ok.1 (by have : W6_EUCLID_OFF = 617656 := rfl; unfold CTRL_CUR_POS; omega)).trans hctrlPos)
      hbr2.1
      (fun col hcol => by rw [hbr2.2.1 ⟨col, hcol⟩, ← hb2_props.2.2.2.2]; exact hfinB2 ⟨col, hcol⟩)
      (fun r hr => by rw [hbr2.2.2.1 r hr, ← hb2_props.2.2.2.2]; exact hfinN2 ⟨r, by omega⟩ (by dsimp; omega))
  have hb21_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → b21s.getReg r = s.getReg r := fun r hr =>
    (hb21_reg r hr).trans (by rcases hr with rfl|rfl|rfl <;> (simp only [b20s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hb19_keep _ (by simp)))
  -- Note `g_val = 0` leaves `z` completely unchanged!

  have hb21_z0' : ∀ idx < s_eff, readEuZ128 b21s heap idx = z0' idx := fun idx hidx => by
    rw [hb21_z idx (by omega), hbr2.2.2.2, eu_rrzMathLoop_g0]
    unfold readEuZ128; simp only [b20s, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq hb19_mem]; exact hb16_z idx hidx
  have hb21_out : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off < W6_EUCLID_OFF →
      b21s.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff hlt => by
    have hne_es : ∀ es, off ≠ W6_EU_SCR + es := fun _ => by have : W6_EU_SCR = W6_EUCLID_OFF + 192 * 16 := rfl; omega
    rw [hb21_w6 off hoff (hne_es ES_RA1) (hne_es ES_ROW) (hne_es ES_KLIM) (hne_es ES_GVAL) (hne_es ES_J) (hne_es ES_K2) (Or.inl hlt)]
    simp only [b20s, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq hb19_mem]; exact hb16_out off hoff hlt
  have hb21_I : b21s.getMem (w6EuScrAddr heap ES_I) = BitVec.ofNat 64 (i' + 1) := by
    unfold w6EuScrAddr
    rw [hb21_w6 _ (rrz_eu_scr_ok (by decide)) (by unfold ES_I ES_RA1; omega) (by unfold ES_I ES_ROW; omega)
      (by unfold ES_I ES_KLIM; omega) (by unfold ES_I ES_GVAL; omega) (by unfold ES_I ES_J; omega) (by unfold ES_I ES_K2; omega)
      (Or.inr (by have : W6_EU_SCR = W6_EUCLID_OFF + 192 * 16 := rfl; omega))]
    simp only [b20s, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq hb19_mem]; exact hb16_I
  have hb21_G : b21s.getMem (w6EuScrAddr heap ES_G) = BitVec.ofNat 64 g' := by
    unfold w6EuScrAddr
    rw [hb21_w6 _ (rrz_eu_scr_ok (by decide)) (by unfold ES_G ES_RA1; omega) (by unfold ES_G ES_ROW; omega)
      (by unfold ES_G ES_KLIM; omega) (by unfold ES_G ES_GVAL; omega) (by unfold ES_G ES_J; omega) (by unfold ES_G ES_K2; omega)
      (Or.inr (by have : W6_EU_SCR = W6_EUCLID_OFF + 192 * 16 := rfl; omega))]
    simp only [b20s, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq hb19_mem]; exact hb16_G
  -- 6195..6207: Call 2 `w6_reduce_row_with_z_at(row = r1, k_lim = r1, g_val = g')`!
  have cI4 := w6_eu_ld_es hs hkp hp 6195 ES_I .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (eu_code_at cfg 6195 126 rfl (by decide) _ rfl) (eu_code_at cfg 6196 127 rfl (by decide) _ rfl)
    (eu_code_at cfg 6197 128 rfl (by decide) _ rfl) (eu_code_at cfg 6198 129 rfl (by decide) _ rfl)
    b21s hb21_pc ((hb21_keep .x28 (Or.inl rfl)).trans hx28) (BitVec.ofNat 64 (i' + 1)) hb21_I
  let b22s := (b21s.setReg .x2 (BitVec.ofNat 64 (i' + 1))).setPC (pcAt 6199)
  have cLdP3 := w6_step_ld (regions := regs) (by decide) .x6 .x28 _
    (eu_code_at cfg 6199 130 rfl (by decide) _ rfl) b22s rfl
    (by simp only [b22s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hb21_keep .x28 (Or.inl rfl)).trans hx28,
          signExtend12_ofNat_small (by decide : 64 < 2048)]; unfold w6Addr CTRL_CUR_POS; rw [← BitVec.ofNat_add])
    (w6Addr_rw hs hkp hp hpos_ctrl_ok.1 hpos_ctrl_ok.2)
    (by simp only [b22s, getMem_setPC, getMem_setReg]; exact (hb21_out _ hpos_ctrl_ok.1 (by have : W6_EUCLID_OFF = 617656 := rfl; unfold CTRL_CUR_POS; omega)).trans hctrlPos)
  let b23s := (b22s.setReg .x6 (BitVec.ofNat 64 pos)).setPC (pcAt 6200)
  have cArgsR2 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6200)
    eu_rrz2_args (by decide) (eu_code_slice cfg 131 3 (by decide) _ eu_rrz2_args_eq) (by decide) b23s rfl
  obtain ⟨b24s, hb24_def⟩ : ∃ b24s : State, b24s = (AluFast.execAluList b23s eu_rrz2_args).setPC (pcAt 6203) := ⟨_, rfl⟩
  change Cps _ _ _ ((AluFast.execAluList b23s eu_rrz2_args).setPC (pcAt 6203)) _ _ at cArgsR2; rw [← hb24_def] at cArgsR2
  have hb24_mem : b24s.mem = b21s.mem := by rw [hb24_def, mem_setPC, AluFast.mem_execAluList]; simp only [b23s, b22s, mem_setPC, mem_setReg_eq]
  have hb24_10 : b24s.getReg .x10 = BitVec.ofNat 64 r1 := by
    rw [hb24_def]; simp only [eu_rrz2_args, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, b23s, b22s, getReg_setReg_ite, ← BitVec.ofNat_add]
    exact rrz_sub1_nat (by omega) (by omega)
  have hb24_11 : b24s.getReg .x11 = BitVec.ofNat 64 r1 := by
    rw [hb24_def]; simp only [eu_rrz2_args, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, b23s, b22s, getReg_setReg_ite, ← BitVec.ofNat_add,
      signExtend12_ofNat_small (by decide : 0 < 2048), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact rrz_sub1_nat (by omega) (by omega)
  have hb24_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → b24s.getReg r = s.getReg r := fun r hr => by
    rcases hr with rfl|rfl|rfl <;>
      (rw [hb24_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ _ (by decide)];
       simp only [b23s, b22s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hb21_keep _ (by simp))
  have cLdG := w6_eu_ld_es hs hkp hp 6203 ES_G .x12 (by decide) (by decide) (by decide) (by decide) (by decide)
    (eu_code_at cfg 6203 134 rfl (by decide) _ rfl) (eu_code_at cfg 6204 135 rfl (by decide) _ rfl)
    (eu_code_at cfg 6205 136 rfl (by decide) _ rfl) (eu_code_at cfg 6206 137 rfl (by decide) _ rfl)
    b24s (by rw [hb24_def, pc_setPC]) ((hb24_keep .x28 (Or.inl rfl)).trans hx28) (BitVec.ofNat 64 g')
    ((rrz_getMem_of_mem_eq hb24_mem _).trans hb21_G)
  let b25s := (b24s.setReg .x12 (BitVec.ofNat 64 g')).setPC (pcAt 6207)
  have cJR2 := w6_step_jal_x1 (regions := regs) (target := LBL_fn_reduce_row_with_z) (by decide) (BitVec.ofNat 21 2094028)
    (eu_code_at cfg 6207 138 rfl (by decide) _ rfl) b25s rfl (by decide)
  let b26s := (b25s.setReg .x1 (pcAt 6208)).setPC (pcAt LBL_fn_reduce_row_with_z)
  have hb2_r1_eq : b2.row ⟨r1, by omega⟩ = b1.row ⟨r1, by omega⟩ := hb2_props.2.2.2.1 ⟨r1, by omega⟩ (by dsimp; omega)
  have hb2_pref : ∀ r : Fin n, r.1 < r1 → b2.row r = b0.row r := fun r hr =>
    (hb2_props.2.2.2.1 r (by omega)).trans (hb1_pref r hr)
  have hb2_r1_mem : Hex.Matrix.memLattice b0 (b2.row ⟨r1, by omega⟩) := by
    rw [hb2_r1_eq]
    have h := (scaledGsCoord_lincomb hind0 ((inv.mem _).mp (Submission.W6.EuclidMath.memLattice_row bCur ⟨r1, by omega⟩))
      ((inv.mem _).mp (Submission.W6.EuclidMath.memLattice_row bCur ⟨r2, by omega⟩)) α β ⟨0, by omega⟩).1
    have hrow_eq : b1.row ⟨r1, by omega⟩ = _root_.Vector.ofFn fun col => α * (bCur.row ⟨r1, by omega⟩)[col] + (β : Int) * (bCur.row ⟨r2, by omega⟩)[col] := by
      apply _root_.Vector.ext; intro col hcol
      change (b1.row ⟨r1, by omega⟩)[(⟨col, hcol⟩ : Fin n)] = _
      rw [Submission.W6.EuclidMath.lincomb2_row_r1, _root_.Vector.getElem_ofFn]; rfl
    rwa [hrow_eq]
  have hb26_z0' : ∀ idx < s_eff, readEuZ128 b26s heap idx = z0' idx := fun idx hidx => by
    unfold readEuZ128; simp only [b26s, b25s, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq hb24_mem]; exact hb21_z0' idx hidx
  have hbr3 := rrzMath_bridge (n := n) (pos := pos) (g_val := g') (cnt := r1) hind0 (by omega)
    (rrzStagedHeap valsR1 r1 n r1) (b2.row ⟨r1, by omega⟩) hb2_r1_mem z0'
    (fun j hj col => by
      change valsR1 (CellStaging64.basis j col.1) = _
      rw [hR1_B j col.1 (by omega) (by omega), if_neg (by omega), hlc_B ⟨j, by omega⟩ col, hb1_pref ⟨j, by omega⟩ hj])
    (fun j hj r hr => by
      change valsR1 (CellStaging64.nu j r) = _
      rw [hR1_N j r (by omega) (by omega), if_neg (by omega), hlc_N ⟨j, by omega⟩ ⟨r, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega), hb1_pref ⟨j, by omega⟩ hj])
    (fun j hj => by change valsR1 (CellReduction64.determinant (j + 1)) = _; rw [hR1_D (j + 1)]; exact hlc_D (j + 1) (by omega))
    (fun col => by
      change (if col.1 < n then valsR1 (CellStaging64.basis r1 col.1) else _) = _
      rw [if_pos col.isLt, hR1_B r1 col.1 (by omega) (by omega), if_neg (by omega), hlc_B ⟨r1, by omega⟩ col, hb2_r1_eq])
    (fun r hr => by
      change (if r < r1 then valsR1 (CellStaging64.nu r1 r) else _) = _
      rw [if_pos hr, hR1_N r1 r (by omega) (by omega), if_neg (by omega), hlc_N ⟨r1, by omega⟩ ⟨r, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega), hb2_r1_eq])
    hsafe3
  have hbr3_safe : RrzLoopSafe n pos g' r1 (rrzStagedHeap valsR1 r1 n r1) (readEuZ128 b26s heap) :=
    eu_rrzLoopSafe_congr (r1 := r1) (by omega) le_rfl (fun idx hidx => (hb26_z0' idx hidx).symm) hbr3.1
  have hst3_congr := eu_rrzLoopState_congr (n := n) (pos := pos) (s_eff := s_eff) (g' := g') (r1 := r1) (by omega) le_rfl (h1 := rrzStagedHeap valsR1 r1 n r1) hb26_z0'
  have hb3_props := Submission.W6.EuclidMath.rrzMatLoop_props (pos := pos) (g_val := g') hb2_props.1 (by omega : r1 < n) le_rfl hb2_pref z0'
  obtain ⟨b27s, stR2, cyR2, valsR2, cR2, hb27_pc, hb27_real, hR2_B, hR2_N, hR2_D, hR2_C, hb27_ctrl, hb27_reg, hb27_z, hb27_w6, hstR2, hcyR2⟩ :=
    w6_reduce_row_with_z_at hs hkp hp r1 r1 g' n pos (by omega) le_rfl hn (by omega) (by have := inv.hg_lt; omega) b26s valsR1 (pcAt 6208) (pcAt_even 6208) rfl
      (by simp only [b26s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      (by simp only [b26s, b25s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hb24_10])
      (by simp only [b26s, b25s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hb24_11])
      (by simp only [b26s, b25s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      (by simp only [b26s, b25s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hb24_keep .x28 (Or.inl rfl)).trans hx28)
      (by simp only [b26s, b25s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hb24_keep .x29 (Or.inr (Or.inl rfl))).trans hx29)
      (realizes_of_memory hb21_real (by simp only [b26s, b25s, mem_setPC, mem_setReg_eq, hb24_mem]))
      (by simp only [b26s, b25s, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq hb24_mem]; exact (hb21_out (CTRL_N * 8) (by decide) (by have : W6_EUCLID_OFF = 617656 := rfl; unfold CTRL_N; omega)).trans hctrlN)
      (by simp only [b26s, b25s, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq hb24_mem]; exact (hb21_out (CTRL_CUR_POS * 8) hpos_ctrl_ok.1 (by have : W6_EUCLID_OFF = 617656 := rfl; unfold CTRL_CUR_POS; omega)).trans hctrlPos)
      hbr3_safe
      (fun col hcol => by rw [hst3_congr.1, hbr3.2.1 ⟨col, hcol⟩, ← hb3_props.2.2.2.2]; exact hfinB3 ⟨col, hcol⟩)
      (fun r hr => by rw [hst3_congr.1, hbr3.2.2.1 r hr, ← hb3_props.2.2.2.2]; exact hfinN3 ⟨r, by omega⟩ (by dsimp; omega))
  have hrelNext : EuclidHeapRel b0 b3 pos i' valsR2 := by
    refine ⟨fun r c => ?_, fun r j hr hjr => ?_, fun k hk => ?_⟩
    · rw [hR2_B r.1 c.1 (by omega) (by omega)]
      by_cases h1 : r.1 = r1
      · rw [if_pos ⟨h1, c.isLt⟩, hst3_congr.1, hbr3.2.1 c, ← hb3_props.2.2.2.2]
        have hr_eq : r = ⟨r1, by omega⟩ := Fin.ext h1; rw [hr_eq]
      · rw [if_neg (fun h => h1 h.1), hR1_B r.1 c.1 (by omega) (by omega), hb3_props.2.2.2.1 r h1]
        by_cases h2 : r.1 = r2
        · rw [if_pos ⟨h2, c.isLt⟩, hbr2.2.1 c, ← hb2_props.2.2.2.2]
          have hr_eq : r = ⟨r2, by omega⟩ := Fin.ext h2; rw [hr_eq]
        · rw [if_neg (fun h => h2 h.1), hb2_props.2.2.2.1 r h2]; exact hlc_B r c
    · rw [hR2_N r.1 j.1 (by omega) (by omega)]
      by_cases h1 : r.1 = r1
      · rw [if_pos ⟨h1, by omega⟩, hst3_congr.1, hbr3.2.2.1 j.1 (by omega), ← hb3_props.2.2.2.2]
        rw [show b3.row r = b3.row ⟨r1, by omega⟩ from congrArg b3.row (Fin.ext h1)]
      · rw [if_neg (fun h => h1 h.1), hR1_N r.1 j.1 (by omega) (by omega),
          if_neg (by omega), hb3_props.2.2.2.1 r h1, hb2_props.2.2.2.1 r (by omega)]
        exact hlc_N r j (by omega) (by omega) hjr
    · rw [hR2_D k, hR1_D k]; exact hlc_D k hk
  have hconstNext : CellLovasz64.Constants valsR2 :=
    ⟨(hR2_C 3).trans ((hR1_C 3).trans hlc_const.1), (hR2_C 2).trans ((hR1_C 2).trans hlc_const.2)⟩
  have hcy_all : AluFast.aluCycles eu_rrz1_args = 3 ∧
      AluFast.aluCycles eu_rrz2_args = 3 ∧ eu_rrz1_args.length = 3 ∧ eu_rrz2_args.length = 3 :=
    ⟨by decide, by decide, rfl, rfl⟩
  have hCpsB2 := (((((cI3.trans cLdP2).trans cArgsR1).trans cJR1).trans cR1)).trans
    (((((cI4.trans cLdP3).trans cArgsR2).trans cLdG).trans cJR2).trans cR2)
  refine ⟨b27s, _, _, valsR2, hCpsB2, hb27_pc, hb27_real, hrelNext, hconstNext,
    fun slot hsl => by
      rw [hb27_ctrl slot hsl]
      simp only [b26s, b25s, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq hb24_mem]
      rw [hb21_ctrl slot hsl]
      simp only [b20s, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq hb19_mem]
      exact hb16_ctrl_s slot hsl,
    fun r hr => (hb27_reg r hr).trans (by
      rcases hr with rfl|rfl|rfl <;> (simp only [b26s, b25s, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hb24_keep _ (by simp))),
    by unfold w6EuScrAddr
       rw [hb27_w6 _ (rrz_eu_scr_ok (by decide)) (by unfold ES_I ES_RA1; omega) (by unfold ES_I ES_ROW; omega)
         (by unfold ES_I ES_KLIM; omega) (by unfold ES_I ES_GVAL; omega) (by unfold ES_I ES_J; omega) (by unfold ES_I ES_K2; omega)
         (Or.inr (by have : W6_EU_SCR = W6_EUCLID_OFF + 192 * 16 := rfl; omega))]
       simp only [b26s, b25s, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq hb24_mem]; exact hb21_I,
    fun idx hidx => by rw [hb27_z idx (by omega), hst3_congr.2 idx hidx, hbr3.2.2.2],
    fun off hoff hlt => by
      have hne_es : ∀ es, off ≠ W6_EU_SCR + es := fun _ => by have : W6_EU_SCR = W6_EUCLID_OFF + 192 * 16 := rfl; omega
      rw [hb27_w6 off hoff (hne_es ES_RA1) (hne_es ES_ROW) (hne_es ES_KLIM) (hne_es ES_GVAL) (hne_es ES_J) (hne_es ES_K2) (Or.inl hlt)]
      simp only [b26s, b25s, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq hb24_mem]; exact hb21_out off hoff hlt,
    by omega, by omega⟩

private theorem eu_outer_at {maxDim S a b p k n pos s_eff l : Nat} {cfg : W6Config}
    {b0 : Hex.Matrix Int n n} {vRat : _root_.Vector Rat n} {R_sq : Rat}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hind0 : b0.independent) (hred0 : PrefixSizeReduced b0 (pos + s_eff))
    (hgram0 : TargetBounds.GramGrowth n (Submission.W6.EuclidMath.detAt b0))
    (hrows0 : ∀ r : Fin n, r.1 ≤ pos + l → rowNorm b0 r ≤ 261 * TargetBounds.A)
    (hs155 : s_eff ≤ 175) (hstop : pos + s_eff ≤ n) (hl : l < s_eff)
    (hratio : ∀ r (hr : r < s_eff), R_sq ≤ 2 ^ 24 * Submission.W6.EuclidMath.gsNormSq b0 ⟨pos + r, by omega⟩)
    (hshort : Submission.W6.EuclidMath.gsProjNormSq b0 pos vRat ≤ 2 * R_sq)
    (hdec : Submission.W6.EuclidMath.gsProjNormSq b0 pos vRat < Submission.W6.EuclidMath.gsNormSq b0 ⟨pos, by omega⟩)
    (i g : Nat) (bCur : Hex.Matrix Int n n) (z : Nat → Int)
    (inv : Submission.W6.EuclidMath.EuclidMathInv b0 pos s_eff l vRat R_sq i bCur g z)
    (s : State) (vals : Heap) (hpc : s.pc = pcAt 6122)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hrel : EuclidHeapRel b0 bCur pos i vals)
    (hconst : CellLovasz64.Constants vals)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hctrlPos : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_POS) = BitVec.ofNat 64 pos)
    (hI : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_I) = BitVec.ofNat 64 i)
    (hzMem : ∀ idx < s_eff, readEuZ128 s (w6Heap cfg p k a b) idx = z idx) :
    let heap := w6Heap cfg p k a b
    ∃ t st cy vals' gFinal bFinal zFinal,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt 6218 ∧
      Realizes t heap vals' ∧
      Submission.W6.EuclidMath.EuclidMathInv b0 pos s_eff l vRat R_sq 0 bFinal gFinal zFinal ∧
      EuclidHeapRel b0 bFinal pos 0 vals' ∧
      CellLovasz64.Constants vals' ∧
      ControlFrame s t heap ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off < W6_EUCLID_OFF → t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
      st ≤ 220000000000000 * i + 10 ∧ cy ≤ 220000000000000 * i + 10 := by
  intro heap
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := hf.2.2.2.1
  induction i generalizing g bCur z s vals with
  | zero =>
    have cI := w6_eu_ld_es hs hkp hp 6122 ES_I .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (eu_code_at cfg 6122 53 rfl (by decide) _ rfl) (eu_code_at cfg 6123 54 rfl (by decide) _ rfl)
      (eu_code_at cfg 6124 55 rfl (by decide) _ rfl) (eu_code_at cfg 6125 56 rfl (by decide) _ rfl)
      s hpc hx28 (BitVec.ofNat 64 0) hI
    let u1 := (s.setReg .x2 (BitVec.ofNat 64 0)).setPC (pcAt 6126)
    have cBr := w6_step_bge_ge (regions := regs) (target := 6218) (by decide) .x0 .x2 _
      (eu_code_at cfg 6126 57 rfl (by decide) _ rfl) u1 rfl
      (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_x0]; decide) (by decide)
    refine ⟨u1.setPC (pcAt 6218), 5, 5, vals, g, bCur, z, cI.trans cBr, rfl,
      realizes_of_memory hreal (by simp only [u1, mem_setPC, mem_setReg_eq]), inv, hrel, hconst,
      fun _ _ => by simp only [u1, getMem_setPC, getMem_setReg],
      fun r hr => by rcases hr with rfl|rfl|rfl <;> simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
      fun _ _ _ => by simp only [u1, getMem_setPC, getMem_setReg], by omega, by omega⟩
  | succ i' ih =>
    have hi_le : i' + 1 ≤ l := inv.hi_le
    have hi160 : i' + 1 < 192 := by omega
    have hi160' : i' < 192 := by omega
    have hr1_eq : pos + (i' + 1) - 1 = pos + i' := by omega
    have hr2_lt : pos + (i' + 1) < n := by omega
    have hpos_ctrl_ok : CTRL_CUR_POS * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (CTRL_CUR_POS * 8) % 8 = 0 := by
      have := w6_extra_bytes_val; unfold CTRL_CUR_POS; omega
    -- 6122..6136: load ES_I, check > 0, compute ptr z[i'+1], load z[i'+1].lo, z[i'].lo, z[i'].hi, OR
    have cI := w6_eu_ld_es hs hkp hp 6122 ES_I .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (eu_code_at cfg 6122 53 rfl (by decide) _ rfl) (eu_code_at cfg 6123 54 rfl (by decide) _ rfl)
      (eu_code_at cfg 6124 55 rfl (by decide) _ rfl) (eu_code_at cfg 6125 56 rfl (by decide) _ rfl)
      s hpc hx28 (BitVec.ofNat 64 (i' + 1)) hI
    let u1 := (s.setReg .x2 (BitVec.ofNat 64 (i' + 1))).setPC (pcAt 6126)
    have cBge := w6_step_bge_lt (regions := regs) (by decide) .x0 .x2 _
      (eu_code_at cfg 6126 57 rfl (by decide) _ rfl) u1 rfl
      (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_x0]
          rw [show (0#64) = BitVec.ofNat 64 0 from rfl, rrz_slt_small (by decide) (by omega)]; exact decide_eq_true (by omega))
    have cPtr := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6127)
      eu_z_ptr_x3 (by decide) (eu_code_slice cfg 58 5 (by decide) _ eu_z_ptr_outer_eq) (by decide) (u1.setPC (pcAt 6127)) rfl
    obtain ⟨u2, hu2_def⟩ : ∃ u2 : State, u2 = (AluFast.execAluList (u1.setPC (pcAt 6127)) eu_z_ptr_x3).setPC (pcAt 6132) := ⟨_, rfl⟩
    change Cps _ _ _ ((AluFast.execAluList _ eu_z_ptr_x3).setPC (pcAt 6132)) _ _ at cPtr; rw [← hu2_def] at cPtr
    have hu2_mem : u2.mem = s.mem := by rw [hu2_def, mem_setPC, AluFast.mem_execAluList]; simp only [u1, mem_setPC, mem_setReg_eq]
    have hu2_4 : u2.getReg .x4 = w6EuZAddr heap (i' + 1) 0 := by
      rw [hu2_def]; simp only [eu_z_ptr_x3, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 4).toNat = 4 from rfl, eu_euclid_const, u1, getReg_setReg_ite, hx28, heap]
      exact eu_z_ptr_bv heap (i' + 1) hi160
    have hu2_2 : u2.getReg .x2 = BitVec.ofNat 64 (i' + 1) := by
      rw [hu2_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x2 (by decide)]
      simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    have hu2_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → u2.getReg r = s.getReg r := fun r hr => by
      rcases hr with rfl|rfl|rfl <;>
        (rw [hu2_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ _ (by decide)];
         simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    have hz_i_lo : s.getMem (w6EuZAddr heap (i' + 1) 0) = BitVec.ofNat 64 g :=
      (s128_of_nonneg_lt (by have := inv.hg_lt; omega) ((hzMem (i' + 1) (by omega)).trans inv.hz_i)).2
    let aw := s.getMem (w6EuZAddr heap i' 0)
    let ah := s.getMem (w6EuZAddr heap i' 1)
    have hza_ok0 := rrz_eu_z_ok hi160' (by decide : 0 < 2)
    have hza_ok1 := rrz_eu_z_ok hi160' (by decide : 1 < 2)
    have hzb_ok0 := rrz_eu_z_ok hi160 (by decide : 0 < 2)
    have hzb_ok1 := rrz_eu_z_ok hi160 (by decide : 1 < 2)
    have cL11 := w6_step_ld (regions := regs) (by decide) .x11 .x4 _
      (eu_code_at cfg 6132 63 rfl (by decide) _ rfl) u2 (by rw [hu2_def, pc_setPC])
      (by rw [hu2_4]; exact eu_z_addr_add0 heap (i' + 1)) (w6Addr_rw hs hkp hp hzb_ok0.1 hzb_ok0.2)
      ((rrz_getMem_of_mem_eq hu2_mem _).trans hz_i_lo)
    let u3 := (u2.setReg .x11 (BitVec.ofNat 64 g)).setPC (pcAt 6133)
    have cL10 := w6_step_ld (regions := regs) (by decide) .x10 .x4 _
      (eu_code_at cfg 6133 64 rfl (by decide) _ rfl) u3 rfl
      (by simp only [u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_4]; exact eu_z_addr_sub16 heap (i' + 1) (by omega))
      (w6Addr_rw hs hkp hp hza_ok0.1 hza_ok0.2) (by simp only [u3, getMem_setPC, getMem_setReg]; exact rrz_getMem_of_mem_eq hu2_mem _)
    let u4 := (u3.setReg .x10 aw).setPC (pcAt 6134)
    have cL12 := w6_step_ld (regions := regs) (by decide) .x12 .x4 _
      (eu_code_at cfg 6134 65 rfl (by decide) _ rfl) u4 rfl
      (by simp only [u4, u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_4]; exact eu_z_addr_sub8 heap (i' + 1) (by omega))
      (w6Addr_rw hs hkp hp hza_ok1.1 hza_ok1.2) (by simp only [u4, u3, getMem_setPC, getMem_setReg]; exact rrz_getMem_of_mem_eq hu2_mem _)
    let u5 := (u4.setReg .x12 ah).setPC (pcAt 6135)
    have cOr := w6_step_or (regions := regs) (by decide) .x5 .x10 .x12
      (eu_code_at cfg 6135 66 rfl (by decide) _ rfl) u5 rfl (val := aw ||| ah)
      (by simp only [u5, u4, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let u6 := (u5.setReg .x5 (aw ||| ah)).setPC (pcAt 6136)
    have hu6_mem : u6.mem = s.mem := by simp only [u6, u5, u4, u3, mem_setPC, mem_setReg_eq, hu2_mem]
    have hu6_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → u6.getReg r = s.getReg r := fun r hr => by
      rcases hr with rfl|rfl|rfl <;>
        (simp only [u6, u5, u4, u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu2_keep _ (by simp))
    have hpre_c := (((((cI.trans cBge).trans cPtr).trans cL11).trans cL10).trans cL12).trans cOr
    have hcy_ptr : AluFast.aluCycles eu_z_ptr_x3 = 5 := by decide
    have hlen_ptr : eu_z_ptr_x3.length = 5 := rfl
    have hor_iff : (aw ||| ah = 0#64) ↔ z i' = 0 := by
      rw [s128_or_zero_iff]; exact Iff.of_eq (congrArg (· = 0) (hzMem i' (by omega)))
    -- Split on `z i' = 0` (Branch A: swap) vs `z i' ≠ 0` (Branch B: Bezout + lincomb + 2x rrz)!
    have hStepBody : ∃ uN stB cyB valsN gN bN zN,
        Cps (w6Image cfg) regs u6 uN stB cyB ∧
        uN.pc = pcAt 6208 ∧
        Realizes uN heap valsN ∧
        Submission.W6.EuclidMath.EuclidMathInv b0 pos s_eff l vRat R_sq i' bN gN zN ∧
        EuclidHeapRel b0 bN pos i' valsN ∧
        CellLovasz64.Constants valsN ∧
        ControlFrame s uN heap ∧
        (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → uN.getReg r = s.getReg r) ∧
        uN.getMem (w6EuScrAddr heap ES_I) = BitVec.ofNat 64 (i' + 1) ∧
        (∀ idx < s_eff, readEuZ128 uN heap idx = zN idx) ∧
        (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off < W6_EUCLID_OFF → uN.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
        stB ≤ 215000000000000 ∧ cyB ≤ 215000000000000 := by
      by_cases hzi0 : z i' = 0
      · exact eu_outer_branchA_at hs hkp hp hn hind0 hgram0 hs155 hstop hl hdec i' g bCur z inv s u6 vals
          hx28 hx29 hreal hrel hconst hctrlN hctrlPos hI hzMem rfl hu6_mem hu6_keep
          (by simp only [u6, u5, u4, u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_2])
          (by simp only [u6, u5, u4, u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_4, heap])
          (by simp only [u6, u5, u4, u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
          (by simp only [u6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hor_iff.mpr hzi0) hzi0
      · obtain ⟨b16s, stB1, cyB1, valsLC, g', β, d, α, c, cB1, hb16_pc, hb16_real, hlc_B, hlc_N, hlc_D, hlc_const,
            hb16_ctrl_s, hb16_keep, hb16_z, hb16_out, hb16_I, hb16_G, hg'le, hdet1, hsafe2, hfinB2, hfinN2,
            hsafe3, hfinB3, hfinN3, invNext, hstB1, hcyB1⟩ :=
          eu_outer_branchB1_at hs hkp hp hn hind0 hred0 hgram0 hrows0 hs155 hstop hl hratio hshort hdec i' g bCur z inv s u6 vals
            hx28 hx29 hreal hrel hconst hctrlN hctrlPos hI hzMem rfl hu6_mem hu6_keep
            (by simp only [u6, u5, u4, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, aw, heap])
            (by simp only [u6, u5, u4, u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
            (by simp only [u6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact mt hor_iff.mp hzi0) hzi0
        obtain ⟨b27s, stB2, cyB2, valsR2, cB2, hb27_pc, hb27_real, hrelNext, hconstNext, hb27_ctrl, hb27_reg,
            hb27_I, hb27_z, hb27_out, hstB2, hcyB2⟩ :=
          eu_outer_branchB2_at hs hkp hp hn hind0 hs155 hstop hl i' g g' β d α c bCur z inv hg'le hdet1 s b16s valsLC
            hx28 hx29 hctrlN hctrlPos hb16_pc hb16_real hlc_B hlc_N hlc_D hlc_const hb16_ctrl_s hb16_keep
            hb16_z hb16_out hb16_I hb16_G hsafe2 hfinB2 hfinN2 hsafe3 hfinB3 hfinN3
        exact ⟨b27s, _, _, valsR2, g', _, _, cB1.trans cB2, hb27_pc, hb27_real, invNext, hrelNext, hconstNext,
          hb27_ctrl, hb27_reg, hb27_I, hb27_z, hb27_out, by omega, by omega⟩
    -- 6208..6217 (`eu_outer_next`): decrement `ES_I := i'`, jump back to `6122`, apply `ih`!
    obtain ⟨uN, stB, cyB, valsN, gN, bN, zN, cBody, huN_pc, huN_real, invN, hrelN, hconstN, huN_ctrl, huN_reg, huN_I, huN_z, huN_out, hstB, hcyB⟩ := hStepBody
    have cI5 := w6_eu_ld_es hs hkp hp 6208 ES_I .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (eu_code_at cfg 6208 139 rfl (by decide) _ rfl) (eu_code_at cfg 6209 140 rfl (by decide) _ rfl)
      (eu_code_at cfg 6210 141 rfl (by decide) _ rfl) (eu_code_at cfg 6211 142 rfl (by decide) _ rfl)
      uN huN_pc ((huN_reg .x28 (Or.inl rfl)).trans hx28) (BitVec.ofNat 64 (i' + 1)) huN_I
    let uN1 := (uN.setReg .x2 (BitVec.ofNat 64 (i' + 1))).setPC (pcAt 6212)
    have cDec := w6_step_addi (regions := regs) (by decide) .x2 .x2 _
      (eu_code_at cfg 6212 143 rfl (by decide) _ rfl) uN1 rfl
      (val := BitVec.ofNat 64 i') (by simp only [uN1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (rrz_sub1_nat (by omega) (by omega)).trans (by congr 1))
    let uN2 := (uN1.setReg .x2 (BitVec.ofNat 64 i')).setPC (pcAt 6213)
    have cSdI := w6_eu_sd_es hs hkp hp 6213 ES_I .x2 (by decide) (by decide) (by decide) (by decide)
      (eu_code_at cfg 6213 144 rfl (by decide) _ rfl) (eu_code_at cfg 6214 145 rfl (by decide) _ rfl)
      (eu_code_at cfg 6215 146 rfl (by decide) _ rfl) (eu_code_at cfg 6216 147 rfl (by decide) _ rfl)
      uN2 rfl (by simp only [uN2, uN1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (huN_reg .x28 (Or.inl rfl)).trans hx28)
      (BitVec.ofNat 64 i') (by simp only [uN2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let baseScr : Word := BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR
    let uN3 := ((uN2.setReg .x31 baseScr).setMem (w6EuScrAddr heap ES_I) (BitVec.ofNat 64 i')).setPC (pcAt 6217)
    have cJmp := w6_step_jal_x0 (regions := regs) (target := 6122) (by decide) (BitVec.ofNat 21 2096772)
      (eu_code_at cfg 6217 148 rfl (by decide) _ rfl) uN3 rfl (by decide)
    let uNext := uN3.setPC (pcAt 6122)
    have huNext_out : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off < W6_EUCLID_OFF →
        uNext.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff hlt => by
      simp only [uNext, uN3, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (rrz_eu_scr_ok (by decide)) (by have : W6_EU_SCR = W6_EUCLID_OFF + 192 * 16 := rfl; omega)), getMem_setReg]
      simp only [uN2, uN1, getMem_setPC, getMem_setReg]; exact huN_out off hoff hlt
    have huNext_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → uNext.getReg r = s.getReg r := fun r hr => by
      rcases hr with rfl|rfl|rfl <;> (simp only [uNext, uN3, uN2, uN1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact huN_reg _ (by simp))
    obtain ⟨t, stR, cyR, vals', gFinal, bFinal, zFinal, cRest, ht_pc, ht_real, invF, hrelF, hconstF, ht_ctrl, ht_reg, ht_out, hstR, hcyR⟩ :=
      ih gN bN zN invN uNext valsN rfl
        ((huNext_keep .x28 (Or.inl rfl)).trans hx28) ((huNext_keep .x29 (Or.inr (Or.inl rfl))).trans hx29)
        (realizes_of_memory (rrz_realizes_of_setMem_euScr (s := uN2.setReg .x31 baseScr) (v := BitVec.ofNat 64 i') ES_I hsp (by decide)
          (realizes_of_memory huN_real (by simp only [uN2, uN1, mem_setPC, mem_setReg_eq]))) (by simp only [uNext, uN3, mem_setPC, heap]))
        hrelN hconstN
        ((huNext_out (CTRL_N * 8) (by decide) (by have : W6_EUCLID_OFF = 617656 := rfl; unfold CTRL_N; omega)).trans hctrlN)
        ((huNext_out (CTRL_CUR_POS * 8) hpos_ctrl_ok.1 (by have : W6_EUCLID_OFF = 617656 := rfl; unfold CTRL_CUR_POS; omega)).trans hctrlPos)
        (by simp only [uNext, uN3, getMem_setPC, w6EuScrAddr]; exact MachineState.getMem_setMem_eq)
        (fun idx hidx => by
          have hne_z : ∀ w < 2, W6_EUCLID_OFF + idx * 16 + w * 8 ≠ W6_EU_SCR + ES_I := fun _ _ => by
            have : W6_EU_SCR = W6_EUCLID_OFF + 192 * 16 := rfl; omega
          unfold readEuZ128 w6EuZAddr; simp only [uNext, uN3, getMem_setPC, w6EuScrAddr]
          rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (rrz_eu_z_ok (by omega) (by decide)).1 (rrz_eu_scr_ok (by decide)) (hne_z 1 (by decide))),
            getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (rrz_eu_z_ok (by omega) (by decide)).1 (rrz_eu_scr_ok (by decide)) (hne_z 0 (by decide))),
            getMem_setReg, getMem_setReg]
          simp only [uN2, uN1, getMem_setPC, getMem_setReg]; exact huN_z idx hidx)
    refine ⟨t, _, _, vals', gFinal, bFinal, zFinal, (((((hpre_c.trans cBody).trans cI5).trans cDec).trans cSdI).trans cJmp).trans cRest,
      ht_pc, ht_real, invF, hrelF, hconstF,
      fun slot hsl => (ht_ctrl slot hsl).trans (by
        simp only [uNext, uN3, getMem_setPC, w6EuScrAddr]
        rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (rrz_eu_scr_ok (by decide)) hsl), getMem_setReg]
        simp only [uN2, uN1, getMem_setPC, getMem_setReg]; exact huN_ctrl slot hsl),
      fun r hr => (ht_reg r hr).trans (huNext_keep r hr),
      fun off hoff hlt => (ht_out off hoff hlt).trans (huNext_out off hoff hlt),
      by omega, by omega⟩

/-! ## Section 4: Final Size-Reduction Loop (`eu_sr_loop`, `6223..6233`) & Top-Level `w6_euclid128_at` -/

/-- `Hex.Internal.LLLState.sizeReduce` leaves every row `≠ row` untouched and keeps every row `< bound`
inside the integer span of `st.b[0..bound)`! -/
private theorem eu_sizeReduce_row_and_span {n : Nat} (st : Core.State n n) (row : Nat) :
    (∀ r : Fin n, r.1 ≠ row → (st.sizeReduce row).b.row r = st.b.row r) ∧
    (∀ bound (hb : bound ≤ n) (r : Fin n), r.1 < bound →
      ∃ c : Fin bound → Int, ∀ col : Fin n,
        ((st.sizeReduce row).b.row r)[col] = ∑ j : Fin bound, c j * (st.b.row ⟨j.1, by omega⟩)[col]) := by
  have hcol : ∀ (s0 : Core.State n n) (j k : Fin n) (hjk : j.1 < k.1),
      (∀ r : Fin n, r.1 ≠ k.1 → (s0.sizeReduceColumn j k hjk).b.row r = s0.b.row r) ∧
      (∀ bound (hb : bound ≤ n) (r : Fin n), r.1 < bound →
        ∃ c : Fin bound → Int, ∀ col : Fin n,
          ((s0.sizeReduceColumn j k hjk).b.row r)[col] = ∑ u : Fin bound, c u * (s0.b.row ⟨u.1, by omega⟩)[col]) := by
    intro s0 j k hjk
    unfold Hex.Internal.LLLState.sizeReduceColumn
    by_cases hred : 2 * Int.natAbs ((s0.ν.getRow k).get j) > s0.d.get ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    · simp only [hred, ↓reduceDIte]
      dsimp only [Hex.GramSchmidt.Int.sizeReduce]
      set q := Hex.Internal.LLLState.nearestQuotient ((s0.ν.getRow k).get j) (s0.d.get ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      refine ⟨fun r hr => Hex.Matrix.row_rowAdd_of_ne s0.b j (-q) (fun h => hr (congrArg Fin.val h)),
        fun bound hb r hr => ?_⟩
      by_cases hrk : r = k
      · subst hrk
        refine ⟨fun u => (if u.1 = r.1 then 1 else 0) + (if u.1 = j.1 then -q else 0), fun col => ?_⟩
        change (Hex.Matrix.rowAdd s0.b j r (-q))[r][col] = _
        rw [Hex.Matrix.getElem_rowAdd, if_pos rfl]
        have hsum : ∑ u : Fin bound, ((if u.1 = r.1 then (1 : Int) else 0) + (if u.1 = j.1 then -q else 0)) * (s0.b.row ⟨u.1, by omega⟩)[col] =
            (∑ u : Fin bound, (if u.1 = r.1 then (1 : Int) else 0) * (s0.b.row ⟨u.1, by omega⟩)[col]) +
            (∑ u : Fin bound, (if u.1 = j.1 then -q else 0) * (s0.b.row ⟨u.1, by omega⟩)[col]) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
        have h1 : ∑ u : Fin bound, (if u.1 = r.1 then (1 : Int) else 0) * (s0.b.row ⟨u.1, by omega⟩)[col] = (s0.b.row r)[col] := by
          rw [Finset.sum_eq_single ⟨r.1, hr⟩]
          · simp
          · intro u _ hne; have hne' : u.1 ≠ r.1 := fun h => hne (Fin.ext h); simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : ∑ u : Fin bound, (if u.1 = j.1 then -q else 0) * (s0.b.row ⟨u.1, by omega⟩)[col] = (-q) * (s0.b.row j)[col] := by
          rw [Finset.sum_eq_single ⟨j.1, by omega⟩]
          · simp
          · intro u _ hne; have hne' : u.1 ≠ j.1 := fun h => hne (Fin.ext h); simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum, h1, h2]; rfl
      · refine ⟨fun u => if u.1 = r.1 then 1 else 0, fun col => ?_⟩
        rw [Hex.Matrix.row_rowAdd_of_ne s0.b j (-q) hrk, Finset.sum_eq_single ⟨r.1, hr⟩]
        · simp
        · intro u _ hne; have hne' : u.1 ≠ r.1 := fun h => hne (Fin.ext h); simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hred, ↓reduceDIte]
      refine ⟨fun _ _ => trivial, fun bound hb r hr => ⟨fun u => if u.1 = r.1 then 1 else 0, fun col => by
        rw [Finset.sum_eq_single ⟨r.1, hr⟩]
        · simp
        · intro u _ hne; have hne' : u.1 ≠ r.1 := fun h => hne (Fin.ext h); simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h⟩⟩
  have htrans : ∀ {b0 b1 b2 : Hex.Matrix Int n n} {bound : Nat} (hb : bound ≤ n),
      (∀ r : Fin n, r.1 < bound → ∃ c : Fin bound → Int, ∀ col : Fin n,
        (b1.row r)[col] = ∑ j : Fin bound, c j * (b0.row ⟨j.1, by omega⟩)[col]) →
      (∀ r : Fin n, r.1 < bound → ∃ c : Fin bound → Int, ∀ col : Fin n,
        (b2.row r)[col] = ∑ j : Fin bound, c j * (b1.row ⟨j.1, by omega⟩)[col]) →
      (∀ r : Fin n, r.1 < bound → ∃ c : Fin bound → Int, ∀ col : Fin n,
        (b2.row r)[col] = ∑ j : Fin bound, c j * (b0.row ⟨j.1, by omega⟩)[col]) := by
    intro b0 b1 b2 bound hb h1 h2 r hr
    obtain ⟨c2, hc2⟩ := h2 r hr
    choose c1 hc1 using fun u : Fin bound => h1 ⟨u.1, by omega⟩ u.isLt
    refine ⟨fun j => ∑ u : Fin bound, c2 u * c1 u j, fun col => ?_⟩
    rw [hc2 col]
    calc ∑ u : Fin bound, c2 u * (b1.row ⟨u.1, by omega⟩)[col]
        = ∑ u : Fin bound, ∑ j : Fin bound, (c2 u * c1 u j) * (b0.row ⟨j.1, by omega⟩)[col] :=
          Finset.sum_congr rfl fun u _ => by rw [hc1 u col, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin bound, (∑ u : Fin bound, c2 u * c1 u j) * (b0.row ⟨j.1, by omega⟩)[col] := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  unfold Hex.Internal.LLLState.sizeReduce
  split_ifs with hk
  · have hfold : ∀ (m : Nat) (hm : m ≤ row) (s0 : Core.State n n),
        let s1 := Fin.foldr m (fun (j : Fin m) state =>
          Hex.Internal.LLLState.sizeReduceColumn state ⟨j.1, by omega⟩ ⟨row, hk⟩ (by dsimp; omega)) s0
        (∀ r : Fin n, r.1 ≠ row → s1.b.row r = s0.b.row r) ∧
        (∀ bound (hb : bound ≤ n) (r : Fin n), r.1 < bound →
          ∃ c : Fin bound → Int, ∀ col : Fin n,
            (s1.b.row r)[col] = ∑ j : Fin bound, c j * (s0.b.row ⟨j.1, by omega⟩)[col]) := by
      intro m
      induction m with
      | zero =>
        intro _ s0
        exact ⟨fun _ _ => rfl, fun bound hb r hr => ⟨fun u => if u.1 = r.1 then 1 else 0, fun col => by
          rw [Finset.sum_eq_single ⟨r.1, hr⟩]
          · simp
          · intro u _ hne; have hne' : u.1 ≠ r.1 := fun h => hne (Fin.ext h); simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h⟩⟩
      | succ m' ih =>
        intro hm s0
        have hstep := hcol s0 ⟨m', by omega⟩ ⟨row, hk⟩ (by dsimp; omega)
        have hih := ih (by omega) (Hex.Internal.LLLState.sizeReduceColumn s0 ⟨m', by omega⟩ ⟨row, hk⟩ (by dsimp; omega))
        have hrw : Fin.foldr (m' + 1) (fun (j : Fin (m' + 1)) state =>
            Hex.Internal.LLLState.sizeReduceColumn state ⟨j.1, by omega⟩ ⟨row, hk⟩ (by dsimp; omega)) s0 =
          Fin.foldr m' (fun (j : Fin m') state =>
            Hex.Internal.LLLState.sizeReduceColumn state ⟨j.1, by omega⟩ ⟨row, hk⟩ (by dsimp; omega))
            (Hex.Internal.LLLState.sizeReduceColumn s0 ⟨m', by omega⟩ ⟨row, hk⟩ (by dsimp; omega)) :=
          Fin.foldr_succ_last _ _
        rw [hrw]
        exact ⟨fun r hr => (hih.1 r hr).trans (hstep.1 r hr),
          fun bound hb => htrans hb (hstep.2 bound hb) (hih.2 bound hb)⟩
    exact hfold row le_rfl st
  · exact ⟨fun _ _ => rfl, fun bound hb r hr => ⟨fun u => if u.1 = r.1 then 1 else 0, fun col => by
      rw [Finset.sum_eq_single ⟨r.1, hr⟩]
      · simp
      · intro u _ hne; have hne' : u.1 ≠ r.1 := fun h => hne (Fin.ext h); simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h⟩⟩

/-- `eu_sr_loop` (`6223 → 6232`): size-reduces rows `row .. n-1` (skipping `0`) via `w6_call_reduce_test_at`,
restoring `PrefixSizeReduced stOut.b n` while preserving `Boundary`, `NativeView`, `Constants`, `D`, `memLattice`, `gramDet`,
rows `< row`, and every prefix span `b[0..bound)`! -/
private theorem eu_sr_loop_at {maxDim S a b p k n : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim) (hn : n ≤ 1024)
    (row : Nat) (hrow : row ≤ n) (st : Core.State n n) (vals : Heap) (s : State)
    (hpc : s.pc = pcAt 6223)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hslot2 : s.getMem (slotAddress (w6Heap cfg p k a b) 2) = BitVec.ofNat 64 n)
    (htmp0 : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_TMP0) = BitVec.ofNat 64 row)
    (htmp1 : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_TMP1) = BitVec.ofNat 64 n)
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hview : Controller64.NativeView (project vals) st)
    (hbdry : TargetBounds.Boundary st)
    (hconst : CellLovasz64.Constants vals)
    (hpre : PrefixSizeReduced st.b row) :
    let heap := w6Heap cfg p k a b
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t stp cy ∧
      t.pc = pcAt 6232 ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t heap valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b n ∧
      (∀ j : Fin (n + 1), D stOut j = D st j) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st.b v) ∧
      (∀ r : Fin n, r.1 < row → stOut.b.row r = st.b.row r) ∧
      (∀ bound (hb : bound ≤ n) (r : Fin n), r.1 < bound →
        ∃ c : Fin bound → Int, ∀ col : Fin n,
          (stOut.b.row r)[col] = ∑ j : Fin bound, c j * (st.b.row ⟨j.1, by omega⟩)[col]) ∧
      (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot)) ∧
      W6ExtraPreservedExcept heap s t [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0] ∧
      stp ≤ (CapacityBudget.phaseCap + 60) * (n - row) + 3 ∧
      cy ≤ (CapacityBudget.phaseCap + 60) * (n - row) + 3 := by
  intro heap
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := hf.2.2.2.1
  have ht0_ok : CTRL_TMP0 * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (CTRL_TMP0 * 8) % 8 = 0 := by have := w6_extra_bytes_val; unfold CTRL_TMP0; omega
  have ht1_ok : CTRL_TMP1 * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (CTRL_TMP1 * 8) % 8 = 0 := by have := w6_extra_bytes_val; unfold CTRL_TMP1; omega
  generalize hrem : n - row = rem
  induction rem generalizing row st vals s with
  | zero =>
    have cL0 := w6_step_ld (regions := regs) (by decide) .x10 .x28 _
      (eu_code_at cfg 6223 154 rfl (by decide) _ rfl) s hpc
      (by rw [hx28, signExtend12_ofNat_small (by decide : 120 < 2048)]; unfold w6Addr CTRL_TMP0; rw [← BitVec.ofNat_add])
      (w6Addr_rw hs hkp hp ht0_ok.1 ht0_ok.2) htmp0
    let u1 := (s.setReg .x10 (BitVec.ofNat 64 row)).setPC (pcAt 6224)
    have cL1 := w6_step_ld (regions := regs) (by decide) .x11 .x28 _
      (eu_code_at cfg 6224 155 rfl (by decide) _ rfl) u1 rfl
      (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, signExtend12_ofNat_small (by decide : 128 < 2048)]
          unfold w6Addr CTRL_TMP1; rw [← BitVec.ofNat_add])
      (w6Addr_rw hs hkp hp ht1_ok.1 ht1_ok.2) (by simp only [u1, getMem_setPC, getMem_setReg]; exact htmp1)
    let u2 := (u1.setReg .x11 (BitVec.ofNat 64 n)).setPC (pcAt 6225)
    have cBr := w6_step_bge_ge (regions := regs) (target := 6232) (by decide) .x10 .x11 _
      (eu_code_at cfg 6225 156 rfl (by decide) _ rfl) u2 rfl
      (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [rrz_slt_small (by omega) (by omega)]; exact decide_eq_false (by omega)) (by decide)
    have hrown : row = n := by omega
    refine ⟨u2.setPC (pcAt 6232), 3, 3, vals, st, (cL0.trans cL1).trans cBr, rfl,
      by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap],
      by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29, heap],
      by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
      realizes_of_memory hreal (by simp only [u2, u1, mem_setPC, mem_setReg_eq]), hview, hbdry, hconst,
      by rwa [hrown] at hpre, fun _ => rfl, rfl, fun _ => Iff.rfl, fun _ _ => rfl,
      fun bound hb r hr => ⟨fun u => if u.1 = r.1 then 1 else 0, fun col => by
        rw [Finset.sum_eq_single ⟨r.1, hr⟩]
        · simp
        · intro u _ hne; have hne' : u.1 ≠ r.1 := fun h => hne (Fin.ext h); simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h⟩,
      fun _ _ => by simp only [u2, u1, getMem_setPC, getMem_setReg],
      fun _ _ _ _ => by simp only [u2, u1, getMem_setPC, getMem_setReg], by omega, by omega⟩
  | succ rem' ih =>
    have hrow_lt : row < n := by omega
    have cL0 := w6_step_ld (regions := regs) (by decide) .x10 .x28 _
      (eu_code_at cfg 6223 154 rfl (by decide) _ rfl) s hpc
      (by rw [hx28, signExtend12_ofNat_small (by decide : 120 < 2048)]; unfold w6Addr CTRL_TMP0; rw [← BitVec.ofNat_add])
      (w6Addr_rw hs hkp hp ht0_ok.1 ht0_ok.2) htmp0
    let u1 := (s.setReg .x10 (BitVec.ofNat 64 row)).setPC (pcAt 6224)
    have cL1 := w6_step_ld (regions := regs) (by decide) .x11 .x28 _
      (eu_code_at cfg 6224 155 rfl (by decide) _ rfl) u1 rfl
      (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, signExtend12_ofNat_small (by decide : 128 < 2048)]
          unfold w6Addr CTRL_TMP1; rw [← BitVec.ofNat_add])
      (w6Addr_rw hs hkp hp ht1_ok.1 ht1_ok.2) (by simp only [u1, getMem_setPC, getMem_setReg]; exact htmp1)
    let u2 := (u1.setReg .x11 (BitVec.ofNat 64 n)).setPC (pcAt 6225)
    have cBge := w6_step_bge_lt (regions := regs) (by decide) .x10 .x11 _
      (eu_code_at cfg 6225 156 rfl (by decide) _ rfl) u2 rfl
      (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [rrz_slt_small (by omega) (by omega)]; exact decide_eq_true hrow_lt)
    -- Reach `6228` with `(uMid, valsMid, stMid)` having `PrefixSizeReduced stMid.b (row + 1)`!
    have hMid : ∃ uMid stM cyM valsMid stMid,
        Cps (w6Image cfg) regs (u2.setPC (pcAt 6226)) uMid stM cyM ∧
        uMid.pc = pcAt 6228 ∧
        uMid.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
        uMid.getReg .x29 = BitVec.ofNat 64 heap ∧
        uMid.getReg .x30 = s.getReg .x30 ∧
        Realizes uMid heap valsMid ∧
        Controller64.NativeView (project valsMid) stMid ∧
        TargetBounds.Boundary stMid ∧
        CellLovasz64.Constants valsMid ∧
        PrefixSizeReduced stMid.b (row + 1) ∧
        (∀ j : Fin (n + 1), D stMid j = D st j) ∧
        Hex.GramSchmidt.Int.gramDet stMid.b n le_rfl = Hex.GramSchmidt.Int.gramDet st.b n le_rfl ∧
        (∀ v, Hex.Matrix.memLattice stMid.b v ↔ Hex.Matrix.memLattice st.b v) ∧
        (∀ r : Fin n, r.1 ≠ row → stMid.b.row r = st.b.row r) ∧
        (∀ bound (hb : bound ≤ n) (r : Fin n), r.1 < bound →
          ∃ c : Fin bound → Int, ∀ col : Fin n,
            (stMid.b.row r)[col] = ∑ j : Fin bound, c j * (st.b.row ⟨j.1, by omega⟩)[col]) ∧
        (∀ slot ∈ ([0, 1, 2] : List Nat), uMid.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot)) ∧
        W6ExtraPreservedExcept heap s uMid [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES] ∧
        stM ≤ CapacityBudget.phaseCap + 52 ∧ cyM ≤ CapacityBudget.phaseCap + 52 := by
      by_cases hr0 : row = 0
      · subst hr0
        have cBeq := w6_step_beq_eq (regions := regs) (target := 6228) (by decide) .x10 .x0 _
          (eu_code_at cfg 6226 157 rfl (by decide) _ rfl) (u2.setPC (pcAt 6226)) rfl
          (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_x0]) (by decide)
        refine ⟨(u2.setPC (pcAt 6226)).setPC (pcAt 6228), 1, 1, vals, st, cBeq, rfl,
          by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap],
          by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29, heap],
          by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
          realizes_of_memory hreal (by simp only [u2, u1, mem_setPC, mem_setReg_eq]), hview, hbdry, hconst,
          fun i j hi _ hji => by omega, fun _ => rfl, rfl, fun _ => Iff.rfl, fun _ _ => rfl,
          fun bound hb r hr => ⟨fun u => if u.1 = r.1 then 1 else 0, fun col => by
            rw [Finset.sum_eq_single ⟨r.1, hr⟩]
            · simp
            · intro u _ hne; have hne' : u.1 ≠ r.1 := fun h => hne (Fin.ext h); simp [hne']
            · intro h; exact absurd (Finset.mem_univ _) h⟩,
          fun _ _ => by simp only [u2, u1, getMem_setPC, getMem_setReg],
          fun _ _ _ _ => by simp only [u2, u1, getMem_setPC, getMem_setReg], by omega, by omega⟩
      · have hrow_pos : 0 < row := by omega
        have hbv_ne : BitVec.ofNat 64 row ≠ 0#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega)] at this; omega
        have cBeq := w6_step_beq_ne (regions := regs) (by decide) .x10 .x0 _
          (eu_code_at cfg 6226 157 rfl (by decide) _ rfl) (u2.setPC (pcAt 6226)) rfl
          (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_x0]; exact hbv_ne)
        have cJal := w6_step_jal_x1 (regions := regs) (target := LBL_fn_call_reduce_test) (by decide) (BitVec.ofNat 21 2086824)
          (eu_code_at cfg 6227 158 rfl (by decide) _ rfl) ((u2.setPC (pcAt 6226)).setPC (pcAt 6227)) rfl (by decide)
        let uCall := (((u2.setPC (pcAt 6226)).setPC (pcAt 6227)).setReg .x1 (pcAt 6228)).setPC (pcAt LBL_fn_call_reduce_test)
        let rFin : Fin n := ⟨row, hrow_lt⟩
        have hps := w6_phase_safe_realized vals st rFin hn hview hbdry hpre s heap hreal
        have hpv := CellReductionRow64.phase_native vals st rFin hn hview
        have hpb := hbdry.phase hn rFin
        have hpc3 := CellPersistent64.phase_constants vals n row hconst
        have hct : CellSafety64.Digits (CellReductionRow64.phase vals n row CellLovasz64.constantThree) 1 := by
          rw [hpc3.1]; norm_num [CellSafety64.Digits, TargetOperandBounds.Fits]
        have hcf : CellSafety64.Digits (CellReductionRow64.phase vals n row CellLovasz64.constantFifty) 1 := by
          rw [hpc3.2]; norm_num [CellSafety64.Digits, TargetOperandBounds.Fits]
        have hls := CellLovaszSafety64.native_safe (CellReductionRow64.phase vals n row)
          (st.sizeReduce row) rFin hrow_pos hn hpv hpb hct hcf
        obtain ⟨u4, rS, rC, cRed, hu4_pc, hu4_28, hu4_29, hu4_30, hu4_real, _, hu4_slots, hu4_ext, hrSB, hrCB⟩ :=
          w6_call_reduce_test_at hs hkp hp n row vals uCall (pcAt 6228) rfl
            (by simp only [uCall, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (pcAt_even 6228)
            (by simp only [uCall, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
            (by simp only [uCall, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28])
            (by simp only [uCall, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29])
            hn hrow_pos hrow_lt (by simp only [uCall, u2, u1, getMem_setPC, getMem_setReg]; exact hslot2)
            (realizes_of_memory hreal (by simp only [uCall, u2, u1, mem_setPC, mem_setReg_eq])) hps hls
        refine ⟨u4, _, _, _, st.sizeReduce row, (cBeq.trans cJal).trans cRed, hu4_pc, hu4_28, hu4_29,
          hu4_30.trans (by simp only [uCall, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]),
          hu4_real, CellLovasz64.native_view _ row _ hpv, hpb, CellPersistent64.lovasz_constants _ row hpc3,
          eu_sizeReduce_prefix st hbdry rFin hpre,
          fun j => by simp only [D, Hex.Internal.LLLState.sizeReduce_d],
          (hpb.valid.d_eq n (by omega)).symm.trans (by rw [Hex.Internal.LLLState.sizeReduce_d]; exact hbdry.valid.d_eq n (by omega)),
          fun v => Hex.Internal.LLLState.sizeReduce_memLattice_iff st row v,
          (eu_sizeReduce_row_and_span st row).1, (eu_sizeReduce_row_and_span st row).2,
          fun sl hsl => (hu4_slots sl hsl).trans (by simp only [uCall, u2, u1, getMem_setPC, getMem_setReg, heap]),
          fun off hoff hmod hne => (hu4_ext off hoff hmod hne).trans (by simp only [uCall, u2, u1, getMem_setPC, getMem_setReg, heap]),
          by omega, by omega⟩
    obtain ⟨uMid, stM, cyM, valsMid, stMid, cMid, huM_pc, huM_28, huM_29, huM_30, huM_real, huM_view, huM_bdry, huM_const,
      huM_pre, huM_D, huM_det, huM_mem, huM_row, huM_span, huM_slots, huM_ext, hstM, hcyM⟩ := hMid
    have hne_t0 : ∀ c ∈ ([CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES] : List Nat), CTRL_TMP0 * 8 ≠ c * 8 := by
      intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl <;> decide
    have hne_t1 : ∀ c ∈ ([CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES] : List Nat), CTRL_TMP1 * 8 ≠ c * 8 := by
      intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl <;> decide
    -- 6228..6231: `CTRL_TMP0 := row + 1`, jump to `6223`
    have cLdT := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
      (eu_code_at cfg 6228 159 rfl (by decide) _ rfl) uMid huM_pc
      (by rw [huM_28, signExtend12_ofNat_small (by decide : 120 < 2048)]; unfold w6Addr CTRL_TMP0; rw [← BitVec.ofNat_add])
      (w6Addr_rw hs hkp hp ht0_ok.1 ht0_ok.2) ((huM_ext _ ht0_ok.1 ht0_ok.2 hne_t0).trans htmp0)
    let u5 := (uMid.setReg .x2 (BitVec.ofNat 64 row)).setPC (pcAt 6229)
    have cInc := w6_step_addi (regions := regs) (by decide) .x2 .x2 _
      (eu_code_at cfg 6229 160 rfl (by decide) _ rfl) u5 rfl
      (val := BitVec.ofNat 64 (row + 1)) (by simp only [u5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact rrz_add1_bv (by omega))
    let u6 := (u5.setReg .x2 (BitVec.ofNat 64 (row + 1))).setPC (pcAt 6230)
    have cSdT := w6_step_sd (regions := regs) (by decide) .x28 .x2 _
      (eu_code_at cfg 6230 161 rfl (by decide) _ rfl) u6 rfl
      (by simp only [u6, u5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huM_28, signExtend12_ofNat_small (by decide : 120 < 2048)]
          unfold w6Addr CTRL_TMP0; rw [← BitVec.ofNat_add])
      (w6Addr_rw hs hkp hp ht0_ok.1 ht0_ok.2) (val := BitVec.ofNat 64 (row + 1))
      (by simp only [u6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let u7 := (u6.setMem (w6CtrlAddr heap CTRL_TMP0) (BitVec.ofNat 64 (row + 1))).setPC (pcAt 6231)
    have cJ := w6_step_jal_x0 (regions := regs) (target := 6223) (by decide) (BitVec.ofNat 21 2097120)
      (eu_code_at cfg 6231 162 rfl (by decide) _ rfl) u7 rfl (by decide)
    let uNext := u7.setPC (pcAt 6223)
    obtain ⟨t, stR, cyR, valsOut, stOut, cRest, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
      ht_pre, ht_D, ht_det, ht_mem, ht_row, ht_span, ht_slots, ht_ext, hstR, hcyR⟩ :=
      ih (row + 1) (by omega) stMid valsMid uNext rfl
        (by simp only [uNext, u7, u6, u5, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huM_28, heap])
        (by simp only [uNext, u7, u6, u5, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huM_29, heap])
        (by simp only [uNext, u7, getMem_setPC, w6CtrlAddr, W6_CTRL_OFF, Nat.zero_add, heap]
            rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp ht0_ok.1 (by decide : 2 < 64))]
            simp only [u6, u5, getMem_setPC, getMem_setReg]; exact (huM_slots 2 (by decide)).trans hslot2)
        (by simp only [uNext, u7, getMem_setPC]; exact MachineState.getMem_setMem_eq)
        (by simp only [uNext, u7, getMem_setPC, w6CtrlAddr, W6_CTRL_OFF, Nat.zero_add, heap]
            rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp ht1_ok.1 ht0_ok.1 (by unfold CTRL_TMP1 CTRL_TMP0; omega))]
            simp only [u6, u5, getMem_setPC, getMem_setReg]; exact (huM_ext _ ht1_ok.1 ht1_ok.2 hne_t1).trans htmp1)
        (realizes_of_memory (realizes_of_setMem_w6Addr (s := u6) (v := BitVec.ofNat 64 (row + 1)) hsp ht0_ok.1
          (realizes_of_memory huM_real (by simp only [u6, u5, mem_setPC, mem_setReg_eq]))) (by simp only [uNext, u7, mem_setPC, w6CtrlAddr, W6_CTRL_OFF, Nat.zero_add, heap]))
        huM_view huM_bdry huM_const huM_pre (by omega)
    refine ⟨t, _, _, valsOut, stOut, (((((((cL0.trans cL1).trans cBge).trans cMid).trans cLdT).trans cInc).trans cSdT).trans cJ).trans cRest,
      ht_pc, ht_28, ht_29,
      ht_30.trans (by simp only [uNext, u7, u6, u5, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huM_30]),
      ht_real, ht_view, ht_bdry, ht_const, ht_pre,
      fun j => (ht_D j).trans (huM_D j), ht_det.trans huM_det, fun v => (ht_mem v).trans (huM_mem v),
      fun r hr => (ht_row r (by omega)).trans (huM_row r (by omega)),
      fun bound hb r hr => by
        obtain ⟨c2, hc2⟩ := ht_span bound hb r hr
        choose c1 hc1 using fun u : Fin bound => huM_span bound hb ⟨u.1, by omega⟩ u.isLt
        refine ⟨fun j => ∑ u : Fin bound, c2 u * c1 u j, fun col => ?_⟩
        rw [hc2 col]
        calc ∑ u : Fin bound, c2 u * (stMid.b.row ⟨u.1, by omega⟩)[col]
            = ∑ u : Fin bound, ∑ j : Fin bound, (c2 u * c1 u j) * (st.b.row ⟨j.1, by omega⟩)[col] :=
              Finset.sum_congr rfl fun u _ => by rw [hc1 u col, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j : Fin bound, (∑ u : Fin bound, c2 u * c1 u j) * (st.b.row ⟨j.1, by omega⟩)[col] := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm,
      fun sl hsl => (ht_slots sl hsl).trans (by
        simp only [uNext, u7, getMem_setPC, w6CtrlAddr, W6_CTRL_OFF, Nat.zero_add, heap]
        have hsl64 : sl < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> decide
        rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp ht0_ok.1 hsl64)]
        simp only [u6, u5, getMem_setPC, getMem_setReg]; exact huM_slots sl hsl),
      fun off hoff hmod hne => (ht_ext off hoff hmod hne).trans (by
        simp only [uNext, u7, getMem_setPC, w6CtrlAddr, W6_CTRL_OFF, Nat.zero_add, heap]
        rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff ht0_ok.1 (hne CTRL_TMP0 (by simp)))]
        simp only [u6, u5, getMem_setPC, getMem_setReg]
        exact huM_ext off hoff hmod (fun c hc => hne c (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl <;> simp))),
      by rw [Nat.mul_succ]; omega, by rw [Nat.mul_succ]; omega⟩

private theorem eu_compose_span {n pos l bound : Nat} {b0 bFinal bOut : Hex.Matrix Int n n}
    (hpl : pos + l < bound) (hb2 : bound ≤ n)
    (hblk : ∀ r : Fin n, r.1 ≤ pos + l →
      ∃ c : Fin (pos + l + 1) → Int, ∀ col : Fin n,
        (bFinal.row r)[col] = ∑ j : Fin (pos + l + 1), c j * (b0.row ⟨j.1, by omega⟩)[col])
    (hsuf : ∀ r : Fin n, pos + l < r.1 → bFinal.row r = b0.row r)
    (hspan : ∀ r : Fin n, r.1 < bound →
      ∃ c : Fin bound → Int, ∀ col : Fin n,
        (bOut.row r)[col] = ∑ j : Fin bound, c j * (bFinal.row ⟨j.1, by omega⟩)[col])
    (r : Fin n) (hr2 : r.1 < bound) :
    ∃ c : Fin bound → Int, ∀ col : Fin n,
      (bOut.row r)[col] = ∑ j : Fin bound, c j * (b0.row ⟨j.1, by omega⟩)[col] := by
  have hbF_span : ∀ u : Fin n, u.1 < bound →
      ∃ c : Fin bound → Int, ∀ col : Fin n,
        (bFinal.row u)[col] = ∑ j : Fin bound, c j * (b0.row ⟨j.1, by omega⟩)[col] := fun u hu => by
    by_cases hul : u.1 ≤ pos + l
    · obtain ⟨c0, hc0⟩ := hblk u hul
      refine ⟨fun j => if hj : j.1 < pos + l + 1 then c0 ⟨j.1, hj⟩ else 0, fun col => ?_⟩
      rw [hc0 col]
      have hsub : Finset.univ.filter (fun j : Fin bound => j.1 < pos + l + 1) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩)
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
          (fun a _ b' _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
          (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun j _ => by simp only [j.isLt, ↓reduceDIte])
      · intro j _ hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [hj, ↓reduceDIte, zero_mul]
    · refine ⟨fun j => if j.1 = u.1 then 1 else 0, fun col => ?_⟩
      rw [hsuf u (by omega), Finset.sum_eq_single ⟨u.1, hu⟩]
      · simp
      · intro j _ hne; have hne' : j.1 ≠ u.1 := fun h => hne (Fin.ext h); simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨c2, hc2⟩ := hspan r hr2
  choose c1 hc1 using fun u : Fin bound => hbF_span ⟨u.1, by omega⟩ u.isLt
  refine ⟨fun j => ∑ u : Fin bound, c2 u * c1 u j, fun col => ?_⟩
  rw [hc2 col]
  calc ∑ u : Fin bound, c2 u * (bFinal.row ⟨u.1, by omega⟩)[col]
      = ∑ u : Fin bound, ∑ j : Fin bound, (c2 u * c1 u j) * (b0.row ⟨j.1, by omega⟩)[col] :=
        Finset.sum_congr rfl fun u _ => by rw [hc1 u col, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : Fin bound, (∑ u : Fin bound, c2 u * c1 u j) * (b0.row ⟨j.1, by omega⟩)[col] := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm

/-- **Top-level `fn_euclid128` (`LBL_fn_euclid128 = 6069 → retPC`)**:
Given a shortest-vector combination `bestX[0..s_eff-1]` with `‖π_{pos}(v)‖^2 < b^*_{pos}^2` and `≤ 2 R^2`,
executes exact zero-overflow step-reduced unimodular insertion + `fn_call_init` + global size-reduction,
restoring `TargetBounds.Boundary stOut`, `Controller64.NativeView`, `CellLovasz64.Constants`, `PrefixSizeReduced stOut.b n`,
exact `memLattice` & `gramDet`, unchanged `D k` outside `(pos, pos + s_eff)`, and strict decrease
`D'(pos + 1) * g_0^2 = D(pos) * ‖π_{pos}(v)‖^2 < D(pos + 1)`! -/
theorem w6_euclid128_at {maxDim S a b p k n pos s_eff : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hs1 : 1 ≤ s_eff) (hs155 : s_eff ≤ 175) (hstop : pos + s_eff ≤ n)
    (st0 : Core.State n n) (vals : Heap) (s : State) (retPC : Word) (R_sq : Rat)
    (hpc : s.pc = pcAt LBL_fn_euclid128)
    (hx1 : s.getReg .x1 = retPC) (hret_even : retPC &&& ~~~1#64 = retPC)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hslot2 : s.getMem (slotAddress (w6Heap cfg p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hctrlPos : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_POS) = BitVec.ofNat 64 pos)
    (hctrlSeff : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_S_EFF) = BitVec.ofNat 64 s_eff)
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hview : Controller64.NativeView (project vals) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals)
    (hred0 : PrefixSizeReduced st0.b (pos + s_eff))
    (hratio : ∀ r (hr : r < s_eff), R_sq ≤ 2 ^ 24 * Submission.W6.EuclidMath.gsNormSq st0.b ⟨pos + r, by omega⟩)
    (hbx_nz : ∃ r < s_eff, euReadBestX128 s (w6Heap cfg p k a b) r ≠ 0)
    (hbx_bd : ∀ r < s_eff, |euReadBestX128 s (w6Heap cfg p k a b) r| < 2 ^ 126)
    (hshort : projectedNormSq st0.b pos (pos + s_eff) (fun u => euReadBestX128 s (w6Heap cfg p k a b) u.1) ≤ 2 * R_sq)
    (hdec : projectedNormSq st0.b pos (pos + s_eff) (fun u => euReadBestX128 s (w6Heap cfg p k a b) u.1) <
      Submission.W6.EuclidMath.gsNormSq st0.b ⟨pos, by omega⟩) :
    let heap := w6Heap cfg p k a b
    let pNorm := projectedNormSq st0.b pos (pos + s_eff) (fun u => euReadBestX128 s heap u.1)
    ∃ t stp cy valsOut stOut g0,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t stp cy ∧
      t.pc = retPC ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t heap valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b n ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ r : Fin n, r.1 < pos → stOut.b.row r = st0.b.row r) ∧
      (∀ bound (hb1 : pos + s_eff ≤ bound) (hb2 : bound ≤ n) (r : Fin n), r.1 < bound →
        ∃ c : Fin bound → Int, ∀ col : Fin n,
          (stOut.b.row r)[col] = ∑ j : Fin bound, c j * (st0.b.row ⟨j.1, by omega⟩)[col]) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_eff ≤ j.1) → D stOut j = D st0 j) ∧
      1 ≤ g0 ∧
      ((D stOut ⟨pos + 1, by omega⟩ : Int) : Rat) * (g0 : Rat) ^ 2 = ((D st0 ⟨pos, by omega⟩ : Int) : Rat) * pNorm ∧
      D stOut ⟨pos + 1, by omega⟩ < D st0 ⟨pos + 1, by omega⟩ ∧
      (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot)) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off % 8 = 0 → off < W6_EUCLID_OFF →
        (∀ c ∈ ([CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0, CTRL_TMP1, CTRL_RA_SAVE] : List Nat), off ≠ c * 8) →
        t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
      stp ≤ 50000000000000000000000 ∧ cy ≤ 50000000000000000000000 := by
  intro heap pNorm
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := hf.2.2.2.1
  have hra_ok : CTRL_RA_SAVE * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (CTRL_RA_SAVE * 8) % 8 = 0 := by have := w6_extra_bytes_val; unfold CTRL_RA_SAVE; omega
  have hse_ok : CTRL_S_EFF * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (CTRL_S_EFF * 8) % 8 = 0 := by have := w6_extra_bytes_val; unfold CTRL_S_EFF; omega
  have hpos_ok : CTRL_CUR_POS * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (CTRL_CUR_POS * 8) % 8 = 0 := by have := w6_extra_bytes_val; unfold CTRL_CUR_POS; omega
  have hcn_ok : CTRL_N * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (CTRL_N * 8) % 8 = 0 := by have := w6_extra_bytes_val; unfold CTRL_N; omega
  have ht0_ok : CTRL_TMP0 * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (CTRL_TMP0 * 8) % 8 = 0 := by have := w6_extra_bytes_val; unfold CTRL_TMP0; omega
  have ht1_ok : CTRL_TMP1 * 8 + 8 ≤ W6_EXTRA_BYTES ∧ (CTRL_TMP1 * 8) % 8 = 0 := by have := w6_extra_bytes_val; unfold CTRL_TMP1; omega
  -- Find highest nonzero index `l < s_eff` of `bestX`, and prove `1 ≤ l` via `euclid_init_inv` on `± bestX`!
  let bx : Nat → Int := fun r => euReadBestX128 s heap r
  have hS_ne : (Finset.univ.filter (fun u : Fin s_eff => bx u.1 ≠ 0)).Nonempty := by
    obtain ⟨r, hr, hnz⟩ := hbx_nz; exact ⟨⟨r, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩⟩
  let lFin : Fin s_eff := (Finset.univ.filter (fun u : Fin s_eff => bx u.1 ≠ 0)).max' hS_ne
  let l : Nat := lFin.1
  have hl : l < s_eff := lFin.isLt
  have hl_nz : bx l ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hS_ne)).2
  have hl_hi : ∀ r, l < r → r < s_eff → bx r = 0 := fun r hgt hr => by
    by_contra hnz
    have hmem : (⟨r, hr⟩ : Fin s_eff) ∈ Finset.univ.filter (fun u : Fin s_eff => bx u.1 ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
    have hle := Finset.le_max' _ _ hmem
    exact Nat.not_lt_of_ge hle hgt
  let sgn : Int := if 0 < bx l then 1 else -1
  let z0 : Nat → Int := fun r => if r < s_eff then sgn * bx r else 0
  have hz0_l_pos : 0 < z0 l := by
    dsimp only [z0, sgn]; rw [ite_eq_left_iff.mpr (fun h => absurd hl h)]; split_ifs <;> omega
  have hz0_hi : ∀ r, l < r → r < s_eff → z0 r = 0 := fun r h1 h2 => by
    dsimp only [z0]; rw [ite_eq_left_iff.mpr (fun h => absurd h2 h), hl_hi r h1 h2, mul_zero]
  have hpNorm_z0 : projectedNormSq st0.b pos (pos + s_eff) (fun u => z0 u.1) = pNorm := by
    dsimp only [pNorm]; unfold projectedNormSq
    simp only [show pos < pos + s_eff ∧ pos + s_eff ≤ n by omega]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hsum : (∑ u : Fin (pos + s_eff - pos), (z0 u.1 : Rat) * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + u.1, by omega⟩ ⟨pos + j.1, by omega⟩) =
        (sgn : Rat) * (∑ u : Fin (pos + s_eff - pos), (bx u.1 : Rat) * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + u.1, by omega⟩ ⟨pos + j.1, by omega⟩) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by
        dsimp only [z0]; rw [ite_eq_left_iff.mpr (fun h => absurd (by omega : u.1 < s_eff) h)]; push_cast; ring
    rw [hsum, mul_pow]
    have hsgn2 : (sgn : Rat) ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    rw [hsgn2, one_mul]
  have hgram0 : TargetBounds.GramGrowth n (Submission.W6.EuclidMath.detAt st0.b) := by
    have hd_eq : Submission.W6.EuclidMath.detAt st0.b = dAt st0 := by
      funext j; unfold Submission.W6.EuclidMath.detAt dAt
      split_ifs with h1 h2
      · unfold D; exact_mod_cast (hbdry.valid.d_eq j h2).symm
      · omega
      · omega
      · rfl
    rw [hd_eq]; exact hbdry.gram
  have hinit := Submission.W6.EuclidMath.euclid_init_inv hn hbdry.independent hred0 hgram0 hs1 hs155 hstop hl
    hz0_l_pos hz0_hi hratio (by rwa [hpNorm_z0]) (by rwa [hpNorm_z0])
  obtain ⟨hl1, hzl_lt, hvRat_proj, inv0⟩ := hinit
  let vRat : _root_.Vector Rat n := _root_.Vector.ofFn fun c =>
    ∑ u : Fin s_eff, (z0 u.1 : Rat) * (Submission.W6.EuclidMath.castRow st0.b ⟨pos + u.1, by omega⟩)[c]
  have hvRat_p : Submission.W6.EuclidMath.gsProjNormSq st0.b pos vRat = pNorm := hvRat_proj.trans hpNorm_z0
  -- Step 1 (`6069..6085`): save `retPC`, load `s_eff`, copy `bestX → euZ`!
  have cSaveRa := w6_step_sd (regions := regs) (by decide) .x28 .x1 _
    (eu_code_at cfg 6069 0 rfl (by decide) _ rfl) s hpc
    (by rw [hx28, signExtend12_ofNat_small (by decide : 176 < 2048)]; unfold w6Addr CTRL_RA_SAVE; rw [← BitVec.ofNat_add])
    (w6Addr_rw hs hkp hp hra_ok.1 hra_ok.2) hx1
  let s1 := (s.setMem (w6CtrlAddr heap CTRL_RA_SAVE) retPC).setPC (pcAt 6070)
  have cLdSe := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
    (eu_code_at cfg 6070 1 rfl (by decide) _ rfl) s1 rfl
    (by simp only [s1, getReg_setPC, getReg_setMem, hx28, signExtend12_ofNat_small (by decide : 184 < 2048)]
        unfold w6Addr CTRL_S_EFF; rw [← BitVec.ofNat_add])
    (w6Addr_rw hs hkp hp hse_ok.1 hse_ok.2) (val := BitVec.ofNat 64 s_eff)
    (by simp only [s1, getMem_setPC, w6CtrlAddr, W6_CTRL_OFF, Nat.zero_add, heap]
        rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hse_ok.1 hra_ok.1 (by unfold CTRL_S_EFF CTRL_RA_SAVE; omega))]; exact hctrlSeff)
  let s2 := (s1.setReg .x2 (BitVec.ofNat 64 s_eff)).setPC (pcAt 6071)
  have cSetup := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6071)
    eu_copy_setup (by decide) (eu_code_slice cfg 2 8 (by decide) _ eu_copy_setup_eq) (by decide) s2 rfl
  obtain ⟨s3, hs3_def⟩ : ∃ s3 : State, s3 = (AluFast.execAluList s2 eu_copy_setup).setPC (pcAt 6079) := ⟨_, rfl⟩
  change Cps _ _ _ ((AluFast.execAluList s2 eu_copy_setup).setPC (pcAt 6079)) _ _ at cSetup; rw [← hs3_def] at cSetup
  have hs3_mem : s3.mem = s1.mem := by rw [hs3_def, mem_setPC, AluFast.mem_execAluList]; simp only [s2, mem_setPC, mem_setReg_eq]
  have hs3_3 : s3.getReg .x3 = euBestXAddr heap 0 0 := by
    rw [hs3_def]; simp only [eu_copy_setup, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, eu_bestx_const, s2, s1, getReg_setMem, getReg_setReg_ite, hx28, heap]
    unfold euBestXAddr w6Addr; rw [← BitVec.ofNat_add]; simp only [Nat.zero_mul, Nat.add_zero]
  have hs3_4 : s3.getReg .x4 = w6EuZAddr heap 0 0 := by
    rw [hs3_def]; simp only [eu_copy_setup, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, eu_euclid_const, s2, s1, getReg_setMem, getReg_setReg_ite, hx28, heap]
    unfold w6EuZAddr w6Addr; rw [← BitVec.ofNat_add]; simp only [Nat.zero_mul, Nat.add_zero]
  have hs3_5 : s3.getReg .x5 = euBestXAddr heap s_eff 0 := by
    rw [hs3_def]; simp only [eu_copy_setup, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 4).toNat = 4 from rfl, eu_bestx_const, s2, s1, getReg_setMem, getReg_setReg_ite, hx28, heap]
    exact eu_bestx_end_bv heap s_eff (by omega)
  have hs3_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → s3.getReg r = s.getReg r := fun r hr => by
    rcases hr with rfl|rfl|rfl <;>
      (rw [hs3_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ _ (by decide)];
       simp only [s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
  have hs3_real : Realizes s3 heap vals :=
    realizes_of_memory (realizes_of_setMem_w6Addr (s := s) (v := retPC) hsp hra_ok.1 hreal) (hs3_mem.trans (by simp only [s1, mem_setPC, w6CtrlAddr, W6_CTRL_OFF, Nat.zero_add, heap]))
  obtain ⟨s4, stCp, cyCp, cCp, hs4_pc, hs4_real, hs4_ctrl, hs4_reg, hs4_z, hs4_out, hstCp, hcyCp⟩ :=
    eu_copy_loop_at hs hkp hp s_eff 0 hs155 (by omega) s3 vals (by rw [hs3_def, pc_setPC])
      hs3_3 hs3_4 hs3_5 ((hs3_keep .x28 (Or.inl rfl)).trans hx28) ((hs3_keep .x29 (Or.inr (Or.inl rfl))).trans hx29) hs3_real
  have hs4_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → s4.getReg r = s.getReg r := fun r hr => (hs4_reg r hr).trans (hs3_keep r hr)
  have hs4_bx : ∀ q < s_eff, readEuZ128 s4 heap q = bx q := fun q hq => by
    rw [hs4_z q (Nat.zero_le q) hq]; unfold bx euReadBestX128 euBestXAddr
    rw [rrz_getMem_of_mem_eq hs3_mem, rrz_getMem_of_mem_eq hs3_mem]
    simp only [s1, getMem_setPC, w6CtrlAddr, W6_CTRL_OFF, Nat.zero_add, heap]
    have hne : ∀ w < 2, W6_BESTX_OFF + q * 16 + w * 8 ≠ CTRL_RA_SAVE * 8 := fun _ _ => by
      have : W6_BESTX_OFF = 605360 := rfl; unfold CTRL_RA_SAVE; omega
    rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (eu_bestx_ok (by omega) (by decide)).1 hra_ok.1 (hne 1 (by decide))),
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (eu_bestx_ok (by omega) (by decide)).1 hra_ok.1 (hne 0 (by decide)))]
  have hs4_out_s : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off < W6_EUCLID_OFF → off ≠ CTRL_RA_SAVE * 8 →
      s4.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff hlt hne => by
    rw [hs4_out off hoff (Or.inl (by omega)), rrz_getMem_of_mem_eq hs3_mem]
    simp only [s1, getMem_setPC, w6CtrlAddr, W6_CTRL_OFF, Nat.zero_add, heap]; rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff hra_ok.1 hne)]
  have hs4_ra : s4.getMem (w6CtrlAddr heap CTRL_RA_SAVE) = retPC := by
    simp only [w6CtrlAddr, W6_CTRL_OFF, Nat.zero_add, heap]
    rw [hs4_out (CTRL_RA_SAVE * 8) hra_ok.1 (Or.inl (by have : W6_EUCLID_OFF = 617656 := rfl; unfold CTRL_RA_SAVE; omega)),
      rrz_getMem_of_mem_eq hs3_mem]
    simp only [s1, getMem_setPC, w6CtrlAddr, W6_CTRL_OFF, Nat.zero_add, heap]; exact MachineState.getMem_setMem_eq
  -- Step 2 (`6086..6103`): load `s_eff - 1`, `eu_find_l`, store `ES_I := l`!
  have cLdSe2 := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
    (eu_code_at cfg 6086 17 rfl (by decide) _ rfl) s4 hs4_pc
    (by rw [(hs4_keep .x28 (Or.inl rfl)).trans hx28, signExtend12_ofNat_small (by decide : 184 < 2048)]
        unfold w6Addr CTRL_S_EFF; rw [← BitVec.ofNat_add])
    (w6Addr_rw hs hkp hp hse_ok.1 hse_ok.2)
    ((hs4_out_s (CTRL_S_EFF * 8) hse_ok.1 (by have : W6_EUCLID_OFF = 617656 := rfl; unfold CTRL_S_EFF; omega) (by unfold CTRL_S_EFF CTRL_RA_SAVE; omega)).trans hctrlSeff)
  let s5 := (s4.setReg .x2 (BitVec.ofNat 64 s_eff)).setPC (pcAt 6087)
  have cSubSe := w6_step_addi (regions := regs) (by decide) .x2 .x2 _
    (eu_code_at cfg 6087 18 rfl (by decide) _ rfl) s5 rfl
    (val := BitVec.ofNat 64 (s_eff - 1)) (by simp only [s5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact rrz_sub1_nat hs1 (by omega))
  let s6 := (s5.setReg .x2 (BitVec.ofNat 64 (s_eff - 1))).setPC (pcAt 6088)
  have hs6_mem : s6.mem = s4.mem := by simp only [s6, s5, mem_setPC, mem_setReg_eq]
  obtain ⟨s7, stFl, cyFl, cFl, hs7_pc, hs7_mem, hs7_2, hs7_7, hs7_reg, hstFl, hcyFl⟩ :=
    eu_find_l_at hs hkp hp l (s_eff - 1) hl1 (by omega) (by omega) s6 rfl
      (by simp only [s6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      (by simp only [s6, s5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hs4_keep .x28 (Or.inl rfl)).trans hx28)
      (by have heq : readEuZ128 s6 (w6Heap cfg p k a b) l = readEuZ128 s4 heap l := by unfold readEuZ128; rw [rrz_getMem_of_mem_eq hs6_mem, rrz_getMem_of_mem_eq hs6_mem]
          rw [heq, hs4_bx l hl]; exact hl_nz)
      (fun r hr1 hr2 => by
        have heq : readEuZ128 s6 (w6Heap cfg p k a b) r = readEuZ128 s4 heap r := by
          unfold readEuZ128; rw [rrz_getMem_of_mem_eq hs6_mem, rrz_getMem_of_mem_eq hs6_mem]
        rw [heq, hs4_bx r (by omega)]; exact hl_hi r hr1 (by omega))
  have hs7_mem4 : s7.mem = s4.mem := hs7_mem.trans hs6_mem
  have hs7_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → s7.getReg r = s.getReg r := fun r hr =>
    (hs7_reg r hr).trans (by rcases hr with rfl|rfl|rfl <;> (simp only [s6, s5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hs4_keep _ (by simp)))
  have cSdI0 := w6_eu_sd_es hs hkp hp 6100 ES_I .x2 (by decide) (by decide) (by decide) (by decide)
    (eu_code_at cfg 6100 31 rfl (by decide) _ rfl) (eu_code_at cfg 6101 32 rfl (by decide) _ rfl)
    (eu_code_at cfg 6102 33 rfl (by decide) _ rfl) (eu_code_at cfg 6103 34 rfl (by decide) _ rfl)
    s7 hs7_pc ((hs7_keep .x28 (Or.inl rfl)).trans hx28) (BitVec.ofNat 64 l) hs7_2
  let baseScr : Word := BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR
  let s8 := ((s7.setReg .x31 baseScr).setMem (w6EuScrAddr heap ES_I) (BitVec.ofNat 64 l)).setPC (pcAt 6104)
  have hs8_real : Realizes s8 heap vals :=
    realizes_of_memory (rrz_realizes_of_setMem_euScr (s := s7.setReg .x31 baseScr) (v := BitVec.ofNat 64 l) ES_I hsp (by decide)
      (realizes_of_memory hs4_real (by rw [mem_setReg_eq, hs7_mem4]))) (by simp only [s8, mem_setPC])
  have hs8_7 : s8.getReg .x7 = s4.getMem (w6EuZAddr heap l 1) := by
    simp only [s8, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hs7_7, rrz_getMem_of_mem_eq hs6_mem, heap]
  have hs8_z : ∀ q < s_eff, readEuZ128 s8 heap q = bx q := fun q hq => by
    unfold readEuZ128 w6EuZAddr; simp only [s8, getMem_setPC, w6EuScrAddr]
    have hne : ∀ w < 2, W6_EUCLID_OFF + q * 16 + w * 8 ≠ W6_EU_SCR + ES_I := fun _ _ => by
      have : W6_EU_SCR = W6_EUCLID_OFF + 192 * 16 := rfl; omega
    rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (rrz_eu_z_ok (by omega) (by decide)).1 (rrz_eu_scr_ok (by decide)) (hne 1 (by decide))),
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (rrz_eu_z_ok (by omega) (by decide)).1 (rrz_eu_scr_ok (by decide)) (hne 0 (by decide))),
      getMem_setReg, getMem_setReg, rrz_getMem_of_mem_eq hs7_mem4, rrz_getMem_of_mem_eq hs7_mem4]
    exact hs4_bx q hq
  -- Step 3 (`6104..6122`): conditional sign flip so `readEuZ128 s9 heap q = z0 q` for all `q < s_eff`!
  have hReachOuter : ∃ s9 stSg cySg,
      Cps (w6Image cfg) regs s8 s9 stSg cySg ∧
      s9.pc = pcAt 6122 ∧
      Realizes s9 heap vals ∧
      ControlFrame s4 s9 heap ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → s9.getReg r = s.getReg r) ∧
      s9.getMem (w6EuScrAddr heap ES_I) = BitVec.ofNat 64 l ∧
      (∀ q < s_eff, readEuZ128 s9 heap q = z0 q) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off < W6_EUCLID_OFF → s9.getMem (w6Addr heap off) = s4.getMem (w6Addr heap off)) ∧
      stSg ≤ 3000 ∧ cySg ≤ 3000 := by
    by_cases hpos_l : 0 < bx l
    · have hslt_f : BitVec.slt (s8.getReg .x7) 0#64 = false := by
        rw [hs8_7, s128_sign_ge_zero_iff (lo := s4.getMem (w6EuZAddr heap l 0))]
        change 0 ≤ readEuZ128 s4 heap l; rw [hs4_bx l hl]; omega
      have cBr := w6_step_bge_ge (regions := regs) (target := 6122) (by decide) .x7 .x0 _
        (eu_code_at cfg 6104 35 rfl (by decide) _ rfl) s8 rfl (by rw [getReg_x0]; exact hslt_f) (by decide)
      refine ⟨s8.setPC (pcAt 6122), 1, 1, cBr, rfl, realizes_of_memory hs8_real (by simp only [mem_setPC]),
        fun slot hsl => by
          simp only [s8, getMem_setPC, w6EuScrAddr]
          rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (rrz_eu_scr_ok (by decide)) hsl), getMem_setReg, rrz_getMem_of_mem_eq hs7_mem4],
        fun r hr => by rcases hr with rfl|rfl|rfl <;> (simp only [s8, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hs7_keep _ (by simp)),
        by simp only [s8, getMem_setPC]; exact MachineState.getMem_setMem_eq,
        fun q hq => by
          have : readEuZ128 (s8.setPC (pcAt 6122)) heap q = bx q := by unfold readEuZ128; simp only [getMem_setPC]; exact hs8_z q hq
          rw [this]; dsimp only [z0, sgn]; simp only [hq, hpos_l, ↓reduceIte, one_mul],
        fun off hoff hlt => by
          simp only [s8, getMem_setPC, w6EuScrAddr]
          rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (rrz_eu_scr_ok (by decide)) (by have : W6_EU_SCR = W6_EUCLID_OFF + 192 * 16 := rfl; omega)),
            getMem_setReg, rrz_getMem_of_mem_eq hs7_mem4],
        by omega, by omega⟩
    · have hneg_l : bx l < 0 := by omega
      have hslt_t : BitVec.slt (s8.getReg .x7) 0#64 = true := by
        rw [hs8_7]; by_contra hf'; rw [Bool.not_eq_true] at hf'
        have := (s128_sign_ge_zero_iff (lo := s4.getMem (w6EuZAddr heap l 0))).mp hf'
        change 0 ≤ readEuZ128 s4 heap l at this; rw [hs4_bx l hl] at this; omega
      have cBr := w6_step_bge_lt (regions := regs) (by decide) .x7 .x0 _
        (eu_code_at cfg 6104 35 rfl (by decide) _ rfl) s8 rfl (by rw [getReg_x0]; exact hslt_t)
      have cZ3 := w6_step_addi (regions := regs) (by decide) .x3 .x0 _
        (eu_code_at cfg 6105 36 rfl (by decide) _ rfl) (s8.setPC (pcAt 6105)) rfl (val := BitVec.ofNat 64 0)
        (by rw [getReg_setPC, getReg_x0, signExtend12_ofNat_small (by decide : 0 < 2048), BitVec.zero_add])
      let s8b := ((s8.setPC (pcAt 6105)).setReg .x3 (BitVec.ofNat 64 0)).setPC (pcAt 6106)
      obtain ⟨s9, stNg, cyNg, cNg, hs9_pc, hs9_real, hs9_ctrl, hs9_reg, hs9_z, hs9_out, hstNg, hcyNg⟩ :=
        eu_neg_loop_at hs hkp hp l 0 (by omega) (Nat.zero_le _) s8b vals rfl
          (by simp only [s8b, s8, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hs7_2])
          (by simp only [s8b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
          (by simp only [s8b, s8, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hs7_keep .x28 (Or.inl rfl)).trans hx28)
          (by simp only [s8b, s8, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hs7_keep .x29 (Or.inr (Or.inl rfl))).trans hx29)
          (realizes_of_memory hs8_real (by simp only [s8b, mem_setPC, mem_setReg_eq]))
          (fun q _ hql => by
            have : readEuZ128 s8b heap q = bx q := by unfold readEuZ128; simp only [s8b, getMem_setPC, getMem_setReg]; exact hs8_z q (by omega)
            rw [this]; exact lt_trans (hbx_bd q (by omega)) (by decide))
      refine ⟨s9, _, _, (cBr.trans cZ3).trans cNg, hs9_pc, hs9_real,
        fun slot hsl => (hs9_ctrl slot hsl).trans (by
          simp only [s8b, s8, getMem_setPC, getMem_setReg, w6EuScrAddr]
          rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (rrz_eu_scr_ok (by decide)) hsl), getMem_setReg, rrz_getMem_of_mem_eq hs7_mem4]),
        fun r hr => (hs9_reg r hr).trans (by rcases hr with rfl|rfl|rfl <;> (simp only [s8b, s8, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hs7_keep _ (by simp))),
        by unfold w6EuScrAddr
           rw [hs9_out _ (rrz_eu_scr_ok (by decide)) (Or.inr (by have : W6_EU_SCR = W6_EUCLID_OFF + 192 * 16 := rfl; omega))]
           simp only [s8b, s8, getMem_setPC, getMem_setReg]; exact MachineState.getMem_setMem_eq,
        fun q hq => by
          rw [hs9_z q (by omega)]
          have : readEuZ128 s8b heap q = bx q := by unfold readEuZ128; simp only [s8b, getMem_setPC, getMem_setReg]; exact hs8_z q hq
          rw [this]; dsimp only [z0, sgn]; simp only [hq, hpos_l, ↓reduceIte, Nat.zero_le, true_and]
          split_ifs with hql
          · ring
          · rw [hl_hi q (by omega) hq]; ring,
        fun off hoff hlt => (hs9_out off hoff (Or.inl (by omega))).trans (by
          simp only [s8b, s8, getMem_setPC, getMem_setReg, w6EuScrAddr]
          rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (rrz_eu_scr_ok (by decide)) (by have : W6_EU_SCR = W6_EUCLID_OFF + 192 * 16 := rfl; omega)),
            getMem_setReg, rrz_getMem_of_mem_eq hs7_mem4]),
        by omega, by omega⟩
  obtain ⟨s9, stSg, cySg, cSg, hs9_pc, hs9_real, hs9_ctrl, hs9_reg, hs9_I, hs9_z, hs9_out, hstSg, hcySg⟩ := hReachOuter
  -- Step 4 (`6122..6218`): `eu_outer_at`!
  obtain ⟨s10, stO, cyOut, vals10, gFinal, bFinal, zFinal, cOut, hs10_pc, hs10_real, invF, hrelF, hconstF, hs10_ctrl, hs10_reg, hs10_out, hstOut, hcyOut⟩ :=
    eu_outer_at hs hkp hp hn hbdry.independent hred0 hgram0 inv0.rows hs155 hstop hl hratio
      (by rw [hvRat_p]; exact hshort) (by rw [hvRat_p]; exact hdec) l (z0 l).toNat st0.b z0 inv0 s9 vals hs9_pc
      ((hs9_reg .x28 (Or.inl rfl)).trans hx28) ((hs9_reg .x29 (Or.inr (Or.inl rfl))).trans hx29)
      hs9_real (nativeView_to_euclidHeapRel hbdry.valid hbdry.independent hview pos l) hconst
      ((hs9_out (CTRL_N * 8) hcn_ok.1 (by have : W6_EUCLID_OFF = 617656 := rfl; unfold CTRL_N; omega)).trans
        ((hs4_out_s (CTRL_N * 8) hcn_ok.1 (by have : W6_EUCLID_OFF = 617656 := rfl; unfold CTRL_N; omega) (by unfold CTRL_N CTRL_RA_SAVE; omega)).trans hctrlN))
      ((hs9_out (CTRL_CUR_POS * 8) hpos_ok.1 (by have : W6_EUCLID_OFF = 617656 := rfl; unfold CTRL_CUR_POS; omega)).trans
        ((hs4_out_s (CTRL_CUR_POS * 8) hpos_ok.1 (by have : W6_EUCLID_OFF = 617656 := rfl; unfold CTRL_CUR_POS; omega) (by unfold CTRL_CUR_POS CTRL_RA_SAVE; omega)).trans hctrlPos))
      hs9_I hs9_z
  have hs10_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → s10.getReg r = s.getReg r := fun r hr => (hs10_reg r hr).trans (hs9_reg r hr)
  have hs10_slot : ∀ sl, sl < 64 → s10.getMem (slotAddress heap sl) = s.getMem (slotAddress heap sl) := fun sl hsl => by
    rw [hs10_ctrl sl hsl, hs9_ctrl sl hsl, hs4_ctrl sl hsl, rrz_getMem_of_mem_eq hs3_mem]
    simp only [s1, getMem_setPC, w6CtrlAddr, W6_CTRL_OFF, Nat.zero_add, heap]; rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp hra_ok.1 hsl)]
  have hs10_out_s : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off < W6_EUCLID_OFF → off ≠ CTRL_RA_SAVE * 8 →
      s10.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff hlt hne =>
    (hs10_out off hoff hlt).trans ((hs9_out off hoff hlt).trans (hs4_out_s off hoff hlt hne))
  have hs10_ra : s10.getMem (w6CtrlAddr heap CTRL_RA_SAVE) = retPC := by
    simp only [w6CtrlAddr, W6_CTRL_OFF, Nat.zero_add, heap]
    rw [hs10_out (CTRL_RA_SAVE * 8) hra_ok.1 (by have : W6_EUCLID_OFF = 617656 := rfl; unfold CTRL_RA_SAVE; omega),
      hs9_out (CTRL_RA_SAVE * 8) hra_ok.1 (by have : W6_EUCLID_OFF = 617656 := rfl; unfold CTRL_RA_SAVE; omega)]
    exact hs4_ra
  -- Step 5 (`6218`): `fn_call_init`!
  obtain ⟨hbdry_init, hdet_final⟩ := invF.final_boundary hbdry.rows
  have hstored : Initializer64.StoresBasis (project vals10) bFinal := fun r c => by
    simpa only [project, Initializer64.Cell.toLayout, CellStaging64.basis] using hrelF.1 r c
  have hinit_safe := w6_initializer_safe_of_boundary vals10 bFinal hn hbdry_init hstored
  have cJInit := w6_step_jal_x1 (regions := regs) (target := LBL_fn_call_init) (by decide) (BitVec.ofNat 21 2086844)
    (eu_code_at cfg 6218 149 rfl (by decide) _ rfl) s10 hs10_pc (by decide)
  let s10b := (s10.setReg .x1 (pcAt 6219)).setPC (pcAt LBL_fn_call_init)
  obtain ⟨s11, stIn, cyIn, cInit, hs11_pc, hs11_28, hs11_29, hs11_30, hs11_real, hs11_slots, hs11_ext, hstIn, hcyIn⟩ :=
    w6_call_init_at hs hkp hp n vals10 s10b (pcAt 6219) rfl
      (by simp only [s10b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (pcAt_even 6219)
      (by simp only [s10b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hs10_keep .x28 (Or.inl rfl)).trans hx28)
      (by simp only [s10b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hs10_keep .x29 (Or.inr (Or.inl rfl))).trans hx29)
      hn (by simp only [s10b, getMem_setPC, getMem_setReg]; exact (hs10_slot 2 (by decide)).trans hslot2)
      (realizes_of_memory hs10_real (by simp only [s10b, mem_setPC, mem_setReg_eq])) hinit_safe
  have hs11_30s : s11.getReg .x30 = s.getReg .x30 :=
    hs11_30.trans (by simp only [s10b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hs10_keep .x30 (Or.inr (Or.inr rfl)))
  -- Step 6 (`6219..6233`): setup `CTRL_TMP0 := pos`, `CTRL_TMP1 := n`, run `eu_sr_loop_at`, reload `retPC`, return!
  have hne_init : ∀ c, c ≠ CTRL_MODE → c ≠ CTRL_RET_PC → ∀ x ∈ ([CTRL_MODE, CTRL_RET_PC] : List Nat), c * 8 ≠ x * 8 := by
    intro c h1 h2 x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl|rfl <;> omega
  have hs11_pos : s11.getMem (w6CtrlAddr heap CTRL_CUR_POS) = BitVec.ofNat 64 pos := by
    simp only [w6CtrlAddr, W6_CTRL_OFF, Nat.zero_add, heap]; rw [hs11_ext _ hpos_ok.1 hpos_ok.2 (hne_init CTRL_CUR_POS (by decide) (by decide))]
    simp only [s10b, getMem_setPC, getMem_setReg]
    exact (hs10_out_s _ hpos_ok.1 (by have : W6_EUCLID_OFF = 617656 := rfl; unfold CTRL_CUR_POS; omega) (by unfold CTRL_CUR_POS CTRL_RA_SAVE; omega)).trans hctrlPos
  have hs11_n : s11.getMem (w6CtrlAddr heap CTRL_N) = BitVec.ofNat 64 n := by
    simp only [w6CtrlAddr, W6_CTRL_OFF, Nat.zero_add, heap]; rw [hs11_ext _ hcn_ok.1 hcn_ok.2 (hne_init CTRL_N (by decide) (by decide))]
    simp only [s10b, getMem_setPC, getMem_setReg]
    exact (hs10_out_s _ hcn_ok.1 (by have : W6_EUCLID_OFF = 617656 := rfl; unfold CTRL_N; omega) (by unfold CTRL_N CTRL_RA_SAVE; omega)).trans hctrlN
  have cLP := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
    (eu_code_at cfg 6219 150 rfl (by decide) _ rfl) s11 hs11_pc
    (by rw [hs11_28, signExtend12_ofNat_small (by decide : 64 < 2048)]; unfold w6Addr CTRL_CUR_POS; rw [← BitVec.ofNat_add])
    (w6Addr_rw hs hkp hp hpos_ok.1 hpos_ok.2) hs11_pos
  let s12 := (s11.setReg .x2 (BitVec.ofNat 64 pos)).setPC (pcAt 6220)
  have cLN := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
    (eu_code_at cfg 6220 151 rfl (by decide) _ rfl) s12 rfl
    (by simp only [s12, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hs11_28, signExtend12_ofNat_small (by decide : 48 < 2048)]
        unfold w6Addr CTRL_N; rw [← BitVec.ofNat_add])
    (w6Addr_rw hs hkp hp hcn_ok.1 hcn_ok.2) (by simp only [s12, getMem_setPC, getMem_setReg]; exact hs11_n)
  let s13 := (s12.setReg .x3 (BitVec.ofNat 64 n)).setPC (pcAt 6221)
  have cST0 := w6_step_sd (regions := regs) (by decide) .x28 .x2 _
    (eu_code_at cfg 6221 152 rfl (by decide) _ rfl) s13 rfl
    (by simp only [s13, s12, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hs11_28, signExtend12_ofNat_small (by decide : 120 < 2048)]
        unfold w6Addr CTRL_TMP0; rw [← BitVec.ofNat_add])
    (w6Addr_rw hs hkp hp ht0_ok.1 ht0_ok.2) (val := BitVec.ofNat 64 pos) (by simp only [s13, s12, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
  let s14 := (s13.setMem (w6CtrlAddr heap CTRL_TMP0) (BitVec.ofNat 64 pos)).setPC (pcAt 6222)
  have cST1 := w6_step_sd (regions := regs) (by decide) .x28 .x3 _
    (eu_code_at cfg 6222 153 rfl (by decide) _ rfl) s14 rfl
    (by simp only [s14, s13, s12, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hs11_28, signExtend12_ofNat_small (by decide : 128 < 2048)]
        unfold w6Addr CTRL_TMP1; rw [← BitVec.ofNat_add])
    (w6Addr_rw hs hkp hp ht1_ok.1 ht1_ok.2) (val := BitVec.ofNat 64 n) (by simp only [s14, s13, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
  let s15 := (s14.setMem (w6CtrlAddr heap CTRL_TMP1) (BitVec.ofNat 64 n)).setPC (pcAt 6223)
  let valsInit := executeCalls ((Initializer64.plan n).map liftCall) vals10
  obtain ⟨s16, stSr, cySr, valsOut, stOut, cSr, hs16_pc, hs16_28, hs16_29, hs16_30, hs16_real, hs16_view, hs16_bdry, hs16_const,
    hs16_pre, hs16_D, hs16_det, hs16_mem, hs16_row, hs16_span, hs16_slots, hs16_ext, hstSr, hcySr⟩ :=
    eu_sr_loop_at hs hkp hp hn pos (by omega) (Core.initial bFinal) valsInit s15 rfl
      (by simp only [s15, s14, s13, s12, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hs11_28, heap])
      (by simp only [s15, s14, s13, s12, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hs11_29, heap])
      (by simp only [s15, s14, getMem_setPC, w6CtrlAddr, W6_CTRL_OFF, Nat.zero_add, heap]
          rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp ht1_ok.1 (by decide : 2 < 64)), getMem_setPC,
            getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp ht0_ok.1 (by decide : 2 < 64))]
          simp only [s13, s12, getMem_setPC, getMem_setReg]; exact (hs11_slots 2 (by decide)).trans (by simp only [s10b, getMem_setPC, getMem_setReg]; exact (hs10_slot 2 (by decide)).trans hslot2))
      (by simp only [s15, s14, getMem_setPC, w6CtrlAddr, W6_CTRL_OFF, Nat.zero_add, heap]
          rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp ht0_ok.1 ht1_ok.1 (by unfold CTRL_TMP0 CTRL_TMP1; omega)), getMem_setPC, MachineState.getMem_setMem_eq])
      (by simp only [s15, getMem_setPC, heap]; exact MachineState.getMem_setMem_eq)
      (realizes_of_memory (realizes_of_setMem_w6Addr (s := s14) (v := BitVec.ofNat 64 n) hsp ht1_ok.1
        (realizes_of_memory (realizes_of_setMem_w6Addr (s := s13) (v := BitVec.ofNat 64 pos) hsp ht0_ok.1
          (realizes_of_memory hs11_real (by simp only [s13, s12, mem_setPC, mem_setReg_eq]))) (by simp only [s14, mem_setPC, w6CtrlAddr, W6_CTRL_OFF, Nat.zero_add, heap])))
        (by simp only [s15, mem_setPC, w6CtrlAddr, W6_CTRL_OFF, Nat.zero_add, heap]))
      (CellPlan64.initializer_native vals10 hn bFinal hstored) hbdry_init (eu_init_constants vals10 hconstF)
      (eu_prefixSizeReduced_of_pref_row hbdry.independent invF.ind (by omega : pos ≤ pos + s_eff) hred0 (fun r hr => invF.pref_row r (by omega)))
  have hs16_ra : s16.getMem (w6CtrlAddr heap CTRL_RA_SAVE) = retPC := by
    simp only [w6CtrlAddr, W6_CTRL_OFF, Nat.zero_add, heap]
    rw [hs16_ext _ hra_ok.1 hra_ok.2 (fun c hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl <;> decide)]
    simp only [s15, s14, getMem_setPC, w6CtrlAddr, W6_CTRL_OFF, Nat.zero_add, heap]
    rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hra_ok.1 ht1_ok.1 (by unfold CTRL_RA_SAVE CTRL_TMP1; omega)), getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hra_ok.1 ht0_ok.1 (by unfold CTRL_RA_SAVE CTRL_TMP0; omega))]
    simp only [s13, s12, getMem_setPC, getMem_setReg]
    rw [hs11_ext _ hra_ok.1 hra_ok.2 (hne_init CTRL_RA_SAVE (by decide) (by decide))]
    simp only [s10b, getMem_setPC, getMem_setReg]; exact hs10_ra
  have cLdRa := w6_step_ld (regions := regs) (by decide) .x1 .x28 _
    (eu_code_at cfg 6232 163 rfl (by decide) _ rfl) s16 hs16_pc
    (by rw [hs16_28, signExtend12_ofNat_small (by decide : 176 < 2048)]; unfold w6Addr CTRL_RA_SAVE; rw [← BitVec.ofNat_add])
    (w6Addr_rw hs hkp hp hra_ok.1 hra_ok.2) hs16_ra
  let s17 := (s16.setReg .x1 retPC).setPC (pcAt 6233)
  have cRet := w6_step_jalr_x0 (regions := regs) (by decide) .x1
    (eu_code_at cfg 6233 164 rfl (by decide) _ rfl) s17 rfl
    (by simp only [s17, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) hret_even
  -- Final math consequences on `D stOut`!
  have hD_out_eq : ∀ j : Fin (n + 1), D stOut j = (Hex.GramSchmidt.Int.gramDet bFinal j.1 (Nat.lt_succ_iff.mp j.isLt) : Int) := fun j =>
    (hs16_D j).trans (by unfold D; exact_mod_cast (Core.initial_valid bFinal).d_eq j.1 j.isLt)
  have hD_0_eq : ∀ j : Fin (n + 1), D st0 j = (Hex.GramSchmidt.Int.gramDet st0.b j.1 (Nat.lt_succ_iff.mp j.isLt) : Int) := fun j => by
    unfold D; exact_mod_cast hbdry.valid.d_eq j.1 j.isLt
  have hD_pos1_id : ((D stOut ⟨pos + 1, by omega⟩ : Int) : Rat) * (gFinal : Rat) ^ 2 =
      ((D st0 ⟨pos, by omega⟩ : Int) : Rat) * pNorm := by
    rw [hD_out_eq, hD_0_eq, ← hvRat_p]; push_cast; exact hdet_final
  have hD_strict : D stOut ⟨pos + 1, by omega⟩ < D st0 ⟨pos + 1, by omega⟩ := by
    have hD0_pos : (0 : Rat) < ((D st0 ⟨pos, by omega⟩ : Int) : Rat) := by
      exact_mod_cast (hbdry.determinant ⟨pos, by omega⟩).1
    have hD0_p1 : ((D st0 ⟨pos + 1, by omega⟩ : Int) : Rat) =
        ((D st0 ⟨pos, by omega⟩ : Int) : Rat) * Submission.W6.EuclidMath.gsNormSq st0.b ⟨pos, by omega⟩ := by
      rw [hD_0_eq, hD_0_eq]; push_cast
      rw [Submission.W6.EuclidMath.gsNormSq_eq_det_div hbdry.independent ⟨pos, by omega⟩]
      have hdpos : (0 : Rat) < (Hex.GramSchmidt.Int.gramDet st0.b pos (by omega) : Rat) := by
        have := hD0_pos; rw [hD_0_eq] at this; exact_mod_cast this
      field_simp [ne_of_gt hdpos]
    have hg1 : (1 : Rat) ≤ (gFinal : Rat) ^ 2 := by
      have : (1 : Rat) ≤ (gFinal : Rat) := by exact_mod_cast invF.hg_pos
      nlinarith only [this]
    have hDout_nn : (0 : Rat) ≤ ((D stOut ⟨pos + 1, by omega⟩ : Int) : Rat) := by
      exact_mod_cast (hs16_bdry.determinant ⟨pos + 1, by omega⟩).1.le
    have hltR : ((D stOut ⟨pos + 1, by omega⟩ : Int) : Rat) < ((D st0 ⟨pos + 1, by omega⟩ : Int) : Rat) := by
      calc ((D stOut ⟨pos + 1, by omega⟩ : Int) : Rat)
          ≤ ((D stOut ⟨pos + 1, by omega⟩ : Int) : Rat) * (gFinal : Rat) ^ 2 := by nlinarith only [hg1, hDout_nn]
        _ = ((D st0 ⟨pos, by omega⟩ : Int) : Rat) * pNorm := hD_pos1_id
        _ < ((D st0 ⟨pos, by omega⟩ : Int) : Rat) * Submission.W6.EuclidMath.gsNormSq st0.b ⟨pos, by omega⟩ :=
            mul_lt_mul_of_pos_left hdec hD0_pos
        _ = ((D st0 ⟨pos + 1, by omega⟩ : Int) : Rat) := hD0_p1.symm
    exact_mod_cast hltR
  have hcy_s : AluFast.aluCycles eu_copy_setup = 8 ∧ eu_copy_setup.length = 8 := ⟨by decide, rfl⟩
  have hinit_bd : CapacityBudget.initCap ≤ 30000000000000000000000 := by decide
  have hph_bd : CapacityBudget.phaseCap ≤ 10000000000000000000 := by decide
  have hsr_st_bd : stSr ≤ (10000000000000000000 + 60) * 1024 + 3 :=
    hstSr.trans (Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right hph_bd 60) (by omega)) 3)
  have hsr_cy_bd : cySr ≤ (10000000000000000000 + 60) * 1024 + 3 :=
    hcySr.trans (Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right hph_bd 60) (by omega)) 3)
  refine ⟨s17.setPC retPC, _, _, valsOut, stOut, gFinal,
    (((((((((((((cSaveRa.trans cLdSe).trans cSetup).trans cCp).trans cLdSe2).trans cSubSe).trans cFl).trans cSdI0).trans cSg).trans cOut).trans
      (cJInit.trans cInit)).trans ((((cLP.trans cLN).trans cST0).trans cST1).trans cSr)).trans cLdRa).trans cRet),
    rfl,
    by simp only [s17, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hs16_28, heap],
    by simp only [s17, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hs16_29, heap],
    by simp only [s17, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hs16_30, s15, s14, s13, s12, getReg_setMem, hs11_30s],
    realizes_of_memory hs16_real (by simp only [s17, mem_setPC, mem_setReg_eq]),
    hs16_view, hs16_bdry, hs16_const, hs16_pre,
    hs16_det.trans (invF.suf_det n le_rfl (by omega)),
    fun v => (hs16_mem v).trans (invF.mem v),
    fun r hr => (hs16_row r hr).trans (invF.pref_row r (by omega)),
    fun bound hb1 hb2 r hr2 =>
      eu_compose_span (by omega) hb2 invF.blk_span invF.suf_row (hs16_span bound hb2) r hr2,
    fun j hj => by
      rw [hD_out_eq j, hD_0_eq j]
      rcases hj with hle | hge
      · exact_mod_cast invF.pref_det j.1 (Nat.lt_succ_iff.mp j.isLt) (by omega)
      · exact_mod_cast invF.suf_det j.1 (Nat.lt_succ_iff.mp j.isLt) (by omega),
    by exact_mod_cast invF.hg_pos, hD_pos1_id, hD_strict,
    fun sl hsl => by
      simp only [s17, getMem_setPC, getMem_setReg, heap]; rw [hs16_slots sl hsl]
      simp only [s15, s14, getMem_setPC, w6CtrlAddr, W6_CTRL_OFF, Nat.zero_add, heap]
      have hsl64 : sl < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> decide
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp ht1_ok.1 hsl64), getMem_setPC,
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp ht0_ok.1 hsl64)]
      simp only [s13, s12, getMem_setPC, getMem_setReg]
      rw [hs11_slots sl hsl]; simp only [s10b, getMem_setPC, getMem_setReg]; exact hs10_slot sl hsl64,
    fun off hoff hmod hlt hne => by
      simp only [s17, getMem_setPC, getMem_setReg, heap]
      rw [hs16_ext off hoff hmod (fun c hc => hne c (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl <;> simp))]
      simp only [s15, s14, getMem_setPC, w6CtrlAddr, W6_CTRL_OFF, Nat.zero_add, heap]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff ht1_ok.1 (hne CTRL_TMP1 (by simp))), getMem_setPC,
        getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff ht0_ok.1 (hne CTRL_TMP0 (by simp)))]
      simp only [s13, s12, getMem_setPC, getMem_setReg]
      rw [hs11_ext off hoff hmod (fun c hc => hne c (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl <;> simp))]
      simp only [s10b, getMem_setPC, getMem_setReg]
      exact hs10_out_s off hoff hlt (hne CTRL_RA_SAVE (by simp)),
    by omega, by omega⟩

#print axioms w6_euclid128_at

end HermiteSVP.W6.ExecEuclid
