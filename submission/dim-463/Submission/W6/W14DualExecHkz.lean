import Submission.W6.W14DualExecSvpB

/-!
# Wave-14 Sequential `Dual-HKZ[pos, pos + m)` Execution Certificate (`W14DualExecHkz`)

Certifies `w14DualHkzCode (w14EntryBase cfg1)` (`35` instructions at
`w14EntryBase cfg1 + w14OffDualHkz`):
1. **Section 0:** Fetch/index helpers for `w14DualHkzCode`, `w14_lovasz_to_caBSq_ratio`
   (`LLLBounds.Lovasz` + `PrefixSizeReduced` → `caBSq st pos t ≤ (100/74) * caBSq st pos (t+1)`),
   and `w14_dual_svp_to_hce_dual_lo` (universal dual-SVP → exact `W14DpHkzHyp.hce_dual_lo`
   at `epsDualQ24 = 4096`).
2. **Section 1 (`w14_hkz_sr_loop_at`):** Post-loop size-reduction loop (`23..32 → 33`,
   `i = pos + 2 .. pos + m - 1`) restoring `PrefixSizeReduced stOut.b (pos + m)` while
   preserving ALL `D`, `caBSq`, `gramDet`, `memLattice`, universal `BlockSubspaceSpan`,
   and every universal dual-SVP inequality (`2 ≤ r' ≤ m`).
3. **Section 2 (`w14_dual_hkz_at`):** Master end-to-end execution theorem (`0..34 → retPC`)
   proving the no-compounding GS ceiling (`≤ 2^{990} ≤ 2^{1000}` via `w14_block_last_gs_le_max_entry`
   + `w14_dual_svp_prev_gs_le`!) and floor (`≥ 2^{-245}` via `w14_block_first_gs_ge_min_entry`
   + `99/100`-LLL!) across `r = m` down to `2`, outputting both `hlov_lo` (`LN_LOVASZ_Q24`)
   and `hce_dual_lo` (`lnGbCENat180 k + 4096`) ready for `W14DpHkzHyp` in `W14DualExecDP`!

Strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`.
-/

set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 12000000

namespace HermiteSVP.W14.DualExecHkz

open scoped BigOperators RealInnerProductSpace Matrix
open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 CellStaging64
open ControlLoop64 (Cps)
open CellPlan64 CellInitializerSafety64 CellReduction64 LLLBounds
open HermiteSVP.Bkz HermiteSVP.Bkz.Transport HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyConstrs HermiteSVP.W8.Poly180
open HermiteSVP.W6.Layout HermiteSVP.W6.Transport HermiteSVP.W6.Program
open HermiteSVP.W6.ExecBase HermiteSVP.W6.ExecPrep HermiteSVP.W6.CellSafety HermiteSVP.W6.ExecCell
open HermiteSVP.W6.ExecLocal HermiteSVP.W6.ExecLocalSpan HermiteSVP.W6.BlockMath
open Compressor.Primal hiding action Space Square
open Compressor.Common Compressor.Dual
open HermiteSVP.W14.DualLayout HermiteSVP.W14.DualProgram
open HermiteSVP.W14.DualExecLeaves HermiteSVP.W14.DualExecRows HermiteSVP.W14.DualExecNested
open HermiteSVP.W14.DualExecMath HermiteSVP.W14.DualExecSvpA HermiteSVP.W14.DualExecSvpB
open HermiteSVP.W6.CoroutineA HermiteSVP.W6.CoroutineB

/-! ## Section 0: Fetch Helpers, Control-Word Helpers, Lovász Ratio, and `hce_dual_lo` -/

/-- `γ̄_CE(s) ≤ exp (lnGbCENat180 s / D24)` (exponentiated form of `lnGbCENat180_spec`). -/
theorem _root_.HermiteSVP.Bkz.gammaBarRatCE180_le_exp_lnGbCENat180 {s : Nat} (h2 : 2 ≤ s) (h180 : s ≤ 180) :
    ((gammaBarRatCE180 s : Rat) : ℝ) ≤ Real.exp ((lnGbCENat180 s : ℝ) / (D24 : ℝ)) := by
  have hpos := gammaBarRatCE180_pos_real (by omega) h180
  have hlog : Real.log ((gammaBarRatCE180 s : Rat) : ℝ) ≤ (lnGbCENat180 s : ℝ) / (D24 : ℝ) := by
    unfold D24; exact lnGbCENat180_spec h2 h180
  calc ((gammaBarRatCE180 s : Rat) : ℝ) = Real.exp (Real.log ((gammaBarRatCE180 s : Rat) : ℝ)) :=
        (Real.exp_log hpos).symm
    _ ≤ _ := Real.exp_le_exp.mpr hlog

/-- Exact short-vector existence in Hermite form: with `b_sq i = D (i+1) / D i` the telescoping product is
`D s / D 0`, so `exists_short_enum_vector_ce180` gives a nonzero integer vector of projected norm
`≤ γ̄_CE(s) (D s / D 0)^{1/s}`. -/
theorem _root_.HermiteSVP.W6.BlockMath.w6_hermite_short_exists {s : Nat} {D : Nat → ℝ} {μ : Nat → Nat → ℝ}
    (hs1 : 2 ≤ s) (hs180 : s ≤ 180)
    (hD : ∀ q ≤ s, 0 < D q) (hμ_diag : ∀ i < s, μ i i = 1) :
    ∃ v : Nat → ℤ, (∃ r < s, v r ≠ 0) ∧
      ∑ i ∈ Finset.Ico 0 s, (D (i + 1) / D i) *
        ((v i : ℝ) + ∑ l ∈ Finset.Ico (i + 1) s, μ l i * (v l : ℝ)) ^ 2 ≤
      ((gammaBarRatCE180 s : Rat) : ℝ) * (D s / D 0) ^ ((1 : ℝ) / (s : ℝ)) := by
  have hprod_tel : ∀ r ≤ s, ∏ i ∈ Finset.range r, (D (i + 1) / D i) = D r / D 0 := fun r hr => by
    induction r with
    | zero => simp [div_self (hD 0 (Nat.zero_le _)).ne']
    | succ r' ih =>
      rw [Finset.prod_range_succ, ih (by omega)]
      field_simp [(hD r' (by omega)).ne', (hD 0 (Nat.zero_le _)).ne']
  exact exists_short_enum_vector_ce180 (b_sq := fun i => D (i + 1) / D i) (μ := μ)
    (R2 := ((gammaBarRatCE180 s : Rat) : ℝ) * (D s / D 0) ^ ((1 : ℝ) / (s : ℝ))) (by omega) hs180
    (fun i hi => div_pos (hD (i + 1) (by omega)) (hD i (by omega))) hμ_diag
    (by rw [hprod_tel s le_rfl])

/-- `BitVec.ofNat 64 a` is read back as the integer `a` when `a < 2 ^ 63`. -/
theorem bv64_toInt_small {a : Nat} (h : a < 2 ^ 63) : (BitVec.ofNat 64 a).toInt = (a : Int) := by
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega)]
  rw [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]

/-- 64-bit subtraction of naturals (no wrap-around when `b ≤ a`). -/
theorem bv64_add_neg1 {x : Nat} (h1 : 1 ≤ x) (h2 : x < 2 ^ 64) :
    BitVec.ofNat 64 x + signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 (x - 1) :=
  bv64_sub_one h1 h2

theorem bv64_sub {a b : Nat} (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem hkz_wordAddress_lt {heap : Nat} {cell : Cell} {idx : Nat}
    (hpl : cell.placed) (hidx : idx < cell.kind.capacity + 2)
    (hsp : heap + CellLayout64.scratchBytes ≤ 2 ^ 64) :
    (cell.wordAddress heap idx).toNat < heap + CellLayout64.scratchBytes := by
  rw [cell.word_nat heap hpl hsp idx hidx]
  have hb := cell.bounds hpl
  unfold Cell.finish Kind.stride at hb
  omega

private theorem hkz_ctrl_buf {maxDim S a b p k : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (off : Nat) (hoff : off + 8 ≤ W6_EXTRA_BYTES) (hal : off % 8 = 0) (w : Bool) :
    BufOk (w6ExtRegs cfg1 p k S a b) (w6Image cfg1) (w6Heap cfg1 p k a b + W6_BASE_OFF + off) 1 w := by
  have hregs_eq := w6ExtRegs_zero cfg1 hw.hoff0 p k S a b
  have hheap_eq : w6Heap cfg1 p k a b = riscvDimensionOutputBase p k + outputBytes p k a b := by
    unfold w6Heap; rw [hw.hoff0, Nat.add_zero]
  rw [hregs_eq, hheap_eq]
  have heq : riscvDimensionOutputBase p k + outputBytes p k a b + W6_BASE_OFF + off =
      (riscvDimensionOutputBase p k + outputBytes p k a b) + (W6_BASE_OFF + off) := by omega
  rw [heq]
  exact w14_scratch_bufOk (hw.w14_scratch_le hkp hp)
    (by have : W6_BASE_OFF % 8 = 0 := (by decide); omega)
    (by unfold w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF CA_BASE_OFF W6_BASE_OFF; omega)
    (by rw [← hheap_eq]; exact hw.w14_space_lt hkp hp)

theorem hkz_p0_idx_eq (entryBase idx : Nat) (h : idx < 15) :
    (w14DualHkzCode entryBase)[idx]'(by rw [w14DualHkzCode_length]; omega) =
      (w14DualHkzCode 0)[idx]'(by rw [w14DualHkzCode_length]; omega) := by
  unfold w14DualHkzCode
  simp only [List.append_assoc]
  rw [List.getElem_append_left (by change idx < 15; omega),
      List.getElem_append_left (by change idx < 15; omega)]

theorem hkz_15_eq (entryBase : Nat) :
    (w14DualHkzCode entryBase)[15]'(by rw [w14DualHkzCode_length]; decide) =
      w14JalAbs .x1 (entryBase + 3396) LBL_fn_local_lll := by
  unfold w14DualHkzCode
  simp only [List.append_assoc]
  rw [List.getElem_append_right (by change 15 ≤ 15; omega)]
  rfl

theorem hkz_p1_idx_eq (entryBase idx : Nat) (h1 : 16 ≤ idx) (h2 : idx < 28) :
    (w14DualHkzCode entryBase)[idx]'(by rw [w14DualHkzCode_length]; omega) =
      (w14DualHkzCode 0)[idx]'(by rw [w14DualHkzCode_length]; omega) := by
  unfold w14DualHkzCode
  simp only [List.append_assoc]
  conv_lhs => rw [List.getElem_append_right (by change 15 ≤ idx; omega),
    List.getElem_append_right (by change 1 ≤ idx - 15; omega),
    List.getElem_append_left (by change idx - 15 - 1 < 12; omega)]
  conv_rhs => rw [List.getElem_append_right (by change 15 ≤ idx; omega),
    List.getElem_append_right (by change 1 ≤ idx - 15; omega),
    List.getElem_append_left (by change idx - 15 - 1 < 12; omega)]
  simp only [List.length_singleton]

theorem hkz_28_eq (entryBase : Nat) :
    (w14DualHkzCode entryBase)[28]'(by rw [w14DualHkzCode_length]; decide) =
      w14JalAbs .x1 (entryBase + 3409) LBL_fn_call_reduce_test := by
  unfold w14DualHkzCode
  rfl

theorem hkz_p2_idx_eq (entryBase idx : Nat) (h1 : 29 ≤ idx) (h2 : idx < 35) :
    (w14DualHkzCode entryBase)[idx]'(by rw [w14DualHkzCode_length]; omega) =
      (w14DualHkzCode 0)[idx]'(by rw [w14DualHkzCode_length]; omega) := by
  unfold w14DualHkzCode
  simp only [List.append_assoc]
  conv_lhs => rw [List.getElem_append_right (by change 15 ≤ idx; omega),
    List.getElem_append_right (by change 1 ≤ idx - 15; omega),
    List.getElem_append_right (by change 12 ≤ idx - 15 - 1; omega),
    List.getElem_append_right (by change 1 ≤ idx - 15 - 1 - 12; omega)]
  conv_rhs => rw [List.getElem_append_right (by change 15 ≤ idx; omega),
    List.getElem_append_right (by change 1 ≤ idx - 15; omega),
    List.getElem_append_right (by change 12 ≤ idx - 15 - 1; omega),
    List.getElem_append_right (by change 1 ≤ idx - 15 - 1 - 12; omega)]
  simp only [List.length_singleton]

private theorem hkz_pcAt_br (base : Nat) {s d : Nat} (hb : base < 2 ^ 40) (hs : s < 64) (hd : d < 64) :
    pcAt (base + s) + signExtend13 (Compressor.Common.relBranchOff s d) = pcAt (base + d) :=
  pcAt_add_signExtend13_rel (by omega) (by omega)

private theorem hkz_pcAt_jal (base : Nat) {s d : Nat} (hb : base < 2 ^ 40) (hs : s < 64) (hd : d < 64) :
    pcAt (base + s) + signExtend21 (Compressor.Common.relJalOff s d) = pcAt (base + d) :=
  pcAt_add_signExtend21_rel (by omega) (by omega)

private theorem hkz_jal_to_svp (entryBase : Nat) (hb : entryBase < 2 ^ 40) :
    pcAt (entryBase + w14OffDualHkz + 8) + signExtend21 (Compressor.Common.relJalOff 3389 3033) =
      pcAt (entryBase + w14OffDualSvp) := by
  have h1 : entryBase + w14OffDualHkz + 8 = entryBase + 3389 := by unfold w14OffDualHkz; omega
  have h2 : entryBase + w14OffDualSvp = entryBase + 3033 := by unfold w14OffDualSvp; omega
  rw [h1, h2]
  exact pcAt_add_signExtend21_rel (by omega) (by omega)

private theorem hkz_pc_align (k : Nat) (hk : 4 * k < 2 ^ 64) :
    (pcAt k).toNat % 4 = 0 := by
  unfold pcAt; rw [BitVec.toNat_ofNat]; omega

/-- Helper: `(BitVec.ofNat 64 a) &&& ~~~1#64 = BitVec.ofNat 64 a` whenever `a % 4 = 0 ∧ a < 2^64`. -/
private theorem bv64_even_of_mod4 {w : Word} (h : w.toNat % 4 = 0) :
    w &&& ~~~1#64 = w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have hlt := w.isLt
  have hnot1 : (~~~(1#64)).toNat = 2 ^ 64 - 2 := by decide
  rw [hnot1]
  have hbit : ∀ i < 64, (w.toNat &&& (2 ^ 64 - 2)).testBit i = w.toNat.testBit i := by
    intro i hi
    rw [Nat.testBit_and]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero, show (2 ^ 64 - 2) % 2 = 0 by decide, Bool.and_false]
      have : w.toNat % 2 = 0 := by omega
      simp [this]
    | succ i' =>
      have htb : (2 ^ 64 - 2).testBit (i' + 1) = true := by
        rw [Nat.testBit_succ, show (2 ^ 64 - 2) / 2 = 2 ^ 63 - 1 by decide, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      rw [htb, Bool.and_true]
  exact Nat.eq_of_testBit_eq fun i => by
    by_cases hi : i < 64
    · exact hbit i hi
    · rw [Nat.testBit_and, Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))), Bool.false_and]

private theorem hkz_pc_even (k : Nat) (hk : 4 * k < 2 ^ 64) :
    pcAt k &&& ~~~1#64 = pcAt k :=
  bv64_even_of_mod4 (hkz_pc_align k hk)

/-- **99/100 Lovász + Size Reduction → `caBSq st pos t ≤ (100/74) * caBSq st pos (t + 1)`:** -/
theorem w14_lovasz_to_caBSq_ratio {n pos t : Nat} {st : Core.State n n}
    (hbdry : TargetBounds.Boundary st) (ht : pos + t + 1 < n)
    (hred : PrefixSizeReduced st.b (pos + t + 2))
    (hlov : LLLBounds.Lovasz st ⟨pos + t + 1, ht⟩ (by dsimp; omega)) :
    caBSq st pos t ≤ (100 / 74 : ℝ) * caBSq st pos (t + 1) := by
  have hD0_pos : (0 : ℝ) < (D st ⟨pos + t, by omega⟩ : ℝ) := by
    unfold D; exact_mod_cast (hbdry.determinant ⟨pos + t, by omega⟩).1
  have hD1_pos : (0 : ℝ) < (D st ⟨pos + t + 1, by omega⟩ : ℝ) := by
    unfold D; exact_mod_cast (hbdry.determinant ⟨pos + t + 1, by omega⟩).1
  have hD2_pos : (0 : ℝ) < (D st ⟨pos + t + 2, by omega⟩ : ℝ) := by
    unfold D; exact_mod_cast (hbdry.determinant ⟨pos + t + 2, by omega⟩).1
  -- `2 * |Nu st ⟨pos+t+1⟩ ⟨pos+t⟩| ≤ D st ⟨pos+t+1⟩`:
  have hsr := hred (pos + t + 1) (pos + t) (by omega) ht (by omega)
  have hcent := LLLBounds.centered_integer st hbdry.valid (fun j => (hbdry.determinant j).1)
    ⟨pos + t + 1, ht⟩ ⟨pos + t, by omega⟩ (by dsimp; omega) hsr
  have hnu_sq : 4 * ((Nu st ⟨pos + t + 1, ht⟩ ⟨pos + t, by omega⟩ : Int) : ℝ) ^ 2 ≤
      ((D st ⟨pos + t + 1, by omega⟩ : Int) : ℝ) ^ 2 := by
    have h1 : (2 * |Nu st ⟨pos + t + 1, ht⟩ ⟨pos + t, by omega⟩|) ^ 2 ≤
        (D st ⟨pos + t + 1, by omega⟩) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcent 2
    have h2 : 4 * (Nu st ⟨pos + t + 1, ht⟩ ⟨pos + t, by omega⟩) ^ 2 ≤
        (D st ⟨pos + t + 1, by omega⟩) ^ 2 := by
      have := sq_abs (Nu st ⟨pos + t + 1, ht⟩ ⟨pos + t, by omega⟩)
      nlinarith
    exact_mod_cast h2
  have hlovR : 99 * ((D st ⟨pos + t + 1, by omega⟩ : Int) : ℝ) ^ 2 ≤
      100 * (((D st ⟨pos + t + 2, by omega⟩ : Int) : ℝ) * ((D st ⟨pos + t, by omega⟩ : Int) : ℝ) +
        ((Nu st ⟨pos + t + 1, ht⟩ ⟨pos + t, by omega⟩ : Int) : ℝ) ^ 2) := by
    have hlov' : 99 * (D st ⟨pos + t + 1, by omega⟩) ^ 2 ≤
        100 * (D st ⟨pos + t + 2, by omega⟩ * D st ⟨pos + t, by omega⟩ +
          (Nu st ⟨pos + t + 1, ht⟩ ⟨pos + t, by omega⟩) ^ 2) := by
      simpa only [LLLBounds.Lovasz, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE,
        Hex.GramSchmidt.prevRow, Nat.add_sub_cancel] using hlov
    exact_mod_cast hlov'
  have h74 : 74 * ((D st ⟨pos + t + 1, by omega⟩ : Int) : ℝ) ^ 2 ≤
      100 * (((D st ⟨pos + t + 2, by omega⟩ : Int) : ℝ) * ((D st ⟨pos + t, by omega⟩ : Int) : ℝ)) := by
    linarith
  unfold caBSq
  rw [dif_pos (by omega), dif_pos (by omega)]
  have hdiv : ((D st ⟨pos + t + 1, by omega⟩ : Int) : ℝ) / ((D st ⟨pos + t, by omega⟩ : Int) : ℝ) ≤
      (100 / 74 : ℝ) * (((D st ⟨pos + t + 2, by omega⟩ : Int) : ℝ) / ((D st ⟨pos + t + 1, by omega⟩ : Int) : ℝ)) := by
    rw [div_le_iff₀ hD0_pos, mul_comm ((100 / 74 : ℝ) * _), ← mul_assoc]
    have h1 : (74 : ℝ) * (((D st ⟨pos + t + 1, by omega⟩ : Int) : ℝ) * ((D st ⟨pos + t + 1, by omega⟩ : Int) : ℝ)) ≤
        100 * (((D st ⟨pos + t + 2, by omega⟩ : Int) : ℝ) * ((D st ⟨pos + t, by omega⟩ : Int) : ℝ)) := by linarith
    have h2 : ((D st ⟨pos + t + 1, by omega⟩ : Int) : ℝ) ≤
        ((D st ⟨pos + t, by omega⟩ : Int) : ℝ) * ((100 / 74 : ℝ) *
          (((D st ⟨pos + t + 2, by omega⟩ : Int) : ℝ) / ((D st ⟨pos + t + 1, by omega⟩ : Int) : ℝ))) := by
      have hrhs : ((D st ⟨pos + t, by omega⟩ : Int) : ℝ) * ((100 / 74 : ℝ) *
          (((D st ⟨pos + t + 2, by omega⟩ : Int) : ℝ) / ((D st ⟨pos + t + 1, by omega⟩ : Int) : ℝ))) =
          (100 * (((D st ⟨pos + t + 2, by omega⟩ : Int) : ℝ) * ((D st ⟨pos + t, by omega⟩ : Int) : ℝ))) /
          (74 * ((D st ⟨pos + t + 1, by omega⟩ : Int) : ℝ)) := by field_simp [hD1_pos.ne']
      rw [hrhs, le_div_iff₀ (by positivity)]
      linarith
    linarith
  simpa only [Nat.add_assoc] using hdiv

/-- **Universal Full-Block Dual-SVP → Exact `W14DpHkzHyp.hce_dual_lo` (`epsDualQ24 = 4096`):** -/
theorem w14_dual_svp_to_hce_dual_lo {n pos j k : Nat} {st : Core.State n n}
    (hbdry : TargetBounds.Boundary st) (hj2 : 2 ≤ j) (hposj : pos + j ≤ n)
    (hk2 : 2 ≤ k) (hkj : k ≤ j) (hk180 : k ≤ 180)
    (hfull : ∀ y : Fin j → ℤ, (∃ u : Fin j, y u ≠ 0) →
      (caBSq st pos (j - 1))⁻¹ ≤
        ((1 + (2 : ℝ) ^ (-30 : Int)) / (1 - (2 : ℝ) ^ (-30 : Int))) ^ 2 * (1 + (1 : ℝ) / 16384) *
          ‖action ((hostBlockR st pos j hposj)⁻¹)ᵀ (intCoords y)‖ ^ 2) :
    (∑ u ∈ Finset.Ico (j - k) (j - 1), Real.log (caBSq st pos u)) -
      ((k - 1 : Nat) : ℝ) * Real.log (caBSq st pos (j - 1)) ≤
        ((k : Int) * ((lnGbCENat180 k : Int) + 4096) : ℝ) / (D24 : ℝ) := by
  let η : ℝ := (2 : ℝ) ^ (-30 : Int)
  let C : ℝ := ((1 + η) / (1 - η)) ^ 2 * (1 + (1 : ℝ) / 16384)
  have hη0 : 0 ≤ η := by dsimp only [η]; positivity
  have hη20 : η ≤ (2 : ℝ) ^ (-20 : Int) := by dsimp only [η]; norm_num
  have hC_pos : 0 < C := by dsimp only [C, η]; norm_num
  have hC_le : C ≤ Real.exp ((HermiteSVP.W14.L2Helpers.EPS_DUAL_W14_Q24 : ℝ) / (D24 : ℝ)) :=
    w14_dual_eps_budget hη0 hη20
  have hlogC : Real.log C ≤ (4096 : ℝ) / (D24 : ℝ) := by
    have h := Real.log_le_log hC_pos hC_le
    rw [Real.log_exp] at h
    simpa [HermiteSVP.W14.L2Helpers.EPS_DUAL_W14_Q24] using h
  have hce := w14_dual_svp_to_ce180 hbdry hposj hk2 hkj hk180 hC_pos.le hfull
  have hb_pos : ∀ u < j, 0 < caBSq st pos u := fun u hu => by
    rw [← (hostBlockR_diag_sq hbdry hposj ⟨u, hu⟩).2]; exact pow_pos (hostBlockR_diag_sq hbdry hposj _).1 2
  have hgb_pos : 0 < ((gammaBarRatCE180 k : Rat) : ℝ) := gammaBarRatCE180_pos_real (by omega) hk180
  have hprod_pos : 0 < ∏ u ∈ Finset.Ico (j - k) j, (caBSq st pos u)⁻¹ :=
    Finset.prod_pos fun u hu => inv_pos.mpr (hb_pos u (Finset.mem_Ico.mp hu).2)
  have hlog1 := Real.log_le_log (inv_pos.mpr (hb_pos (j - 1) (by omega))) hce
  rw [Real.log_inv,
      Real.log_mul (mul_pos hC_pos hgb_pos).ne' (Real.rpow_pos_of_pos hprod_pos _).ne',
      Real.log_mul hC_pos.ne' hgb_pos.ne',
      Real.log_rpow hprod_pos,
      Real.log_prod (fun u hu => (inv_pos.mpr (hb_pos u (Finset.mem_Ico.mp hu).2)).ne')] at hlog1
  have hsum_inv : ∑ u ∈ Finset.Ico (j - k) j, Real.log (caBSq st pos u)⁻¹ =
      -(∑ u ∈ Finset.Ico (j - k) (j - 1), Real.log (caBSq st pos u)) - Real.log (caBSq st pos (j - 1)) := by
    have hsp : Finset.Ico (j - k) j = insert (j - 1) (Finset.Ico (j - k) (j - 1)) := by
      ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp), Real.log_inv]
    simp_rw [Real.log_inv, Finset.sum_neg_distrib]
    ring
  rw [hsum_inv] at hlog1
  have hgb_log : Real.log ((gammaBarRatCE180 k : Rat) : ℝ) ≤ (lnGbCENat180 k : ℝ) / (D24 : ℝ) := by
    unfold D24; exact lnGbCENat180_spec hk2 hk180
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul := mul_le_mul_of_nonneg_left hlog1 hk_pos.le
  have hkm1 : ((k - 1 : Nat) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hD24_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; positivity
  have hleft : (k : ℝ) * (-Real.log (caBSq st pos (j - 1))) = -(k : ℝ) * Real.log (caBSq st pos (j - 1)) := by ring
  have hright : (k : ℝ) * (Real.log C + Real.log ((gammaBarRatCE180 k : Rat) : ℝ) +
      (1 : ℝ) / (k : ℝ) * (-(∑ u ∈ Finset.Ico (j - k) (j - 1), Real.log (caBSq st pos u)) - Real.log (caBSq st pos (j - 1)))) =
      (k : ℝ) * (Real.log C + Real.log ((gammaBarRatCE180 k : Rat) : ℝ)) -
      (∑ u ∈ Finset.Ico (j - k) (j - 1), Real.log (caBSq st pos u)) - Real.log (caBSq st pos (j - 1)) := by
    field_simp [hk_pos.ne']; ring
  rw [hleft, hright] at hmul
  have hrhs_bd : (k : ℝ) * (Real.log C + Real.log ((gammaBarRatCE180 k : Rat) : ℝ)) ≤
      ((k : Int) * ((lnGbCENat180 k : Int) + 4096) : ℝ) / (D24 : ℝ) := by
    have hsum_le : Real.log C + Real.log ((gammaBarRatCE180 k : Rat) : ℝ) ≤
        (((lnGbCENat180 k : Int) + 4096 : Int) : ℝ) / (D24 : ℝ) := by
      push_cast; rw [add_div]; linarith
    have h1 := mul_le_mul_of_nonneg_left hsum_le hk_pos.le
    calc (k : ℝ) * (Real.log C + Real.log ((gammaBarRatCE180 k : Rat) : ℝ))
        ≤ (k : ℝ) * ((((lnGbCENat180 k : Int) + 4096 : Int) : ℝ) / (D24 : ℝ)) := h1
      _ = ((k : Int) * ((lnGbCENat180 k : Int) + 4096) : ℝ) / (D24 : ℝ) := by push_cast; ring
  rw [hkm1]
  refine le_trans ?_ hrhs_bd
  linarith

/-! ## Section 1: Post-Loop `sr_loop` (`23..32 → 33`) -/

/-- Certifies `w14DualHkzCode` `sr_loop` (`23..32 → 33`), running `i = pos + 2 .. pos + m - 1`
via `w14_sizeReduce_step_preserved`, restoring `PrefixSizeReduced stOut.b (pos + m)` while
preserving ALL `D`, `caBSq`, `gramDet`, `memLattice`, universal `BlockSubspaceSpan`,
and EVERY universal dual-SVP inequality (`2 ≤ r' ≤ m`)! -/
theorem w14_hkz_sr_loop_at {maxDim S a b p k n pos m : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hm2 : 2 ≤ m) (hposm : pos + m ≤ n)
    (hslHkz : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualHkz) (w14DualHkzCode (w14EntryBase cfg1))) :
    ∀ (rem i : Nat), pos + 2 ≤ i → i ≤ pos + m → pos + m - i = rem →
      ∀ (vals : Heap) (st : Core.State n n) (u : State) (retPC : Word),
        u.pc = pcAt (w14EntryBase cfg1 + w14OffDualHkz + 23) →
        u.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF) →
        u.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b) →
        u.getReg .x30 = BitVec.ofNat 64 n →
        u.getMem (slotAddress (w6Heap cfg1 p k a b) 2) = BitVec.ofNat 64 n →
        rdW u (w6Heap cfg1 p k a b + W6_BASE_OFF + 312) = retPC →
        rdW u (w6Heap cfg1 p k a b + W6_BASE_OFF + 320) = BitVec.ofNat 64 pos →
        rdW u (w6Heap cfg1 p k a b + W6_BASE_OFF + 264) = BitVec.ofNat 64 m →
        rdW u (w6Heap cfg1 p k a b + W6_BASE_OFF + 344) = BitVec.ofNat 64 i →
        Realizes u (w6Heap cfg1 p k a b) vals →
        Controller64.NativeView (project vals) st →
        TargetBounds.Boundary st →
        CellLovasz64.Constants vals →
        PrefixSizeReduced st.b i →
        ∃ sf steps cycles valsOut stOut,
          Cps (w6Image cfg1) (some (w6ExtRegs cfg1 p k S a b)) u sf steps cycles ∧
          sf.pc = pcAt (w14EntryBase cfg1 + w14OffDualHkz + 33) ∧
          sf.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF) ∧
          sf.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b) ∧
          sf.getReg .x30 = BitVec.ofNat 64 n ∧
          sf.getMem (slotAddress (w6Heap cfg1 p k a b) 2) = BitVec.ofNat 64 n ∧
          rdW sf (w6Heap cfg1 p k a b + W6_BASE_OFF + 312) = retPC ∧
          Realizes sf (w6Heap cfg1 p k a b) valsOut ∧
          Controller64.NativeView (project valsOut) stOut ∧
          TargetBounds.Boundary stOut ∧
          CellLovasz64.Constants valsOut ∧
          PrefixSizeReduced stOut.b (pos + m) ∧
          (∀ j : Fin (n + 1), D stOut j = D st j) ∧
          Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st.b n le_rfl ∧
          (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st.b v) ∧
          (∀ r' (hr2 : 2 ≤ r') (hrm : r' ≤ m), BlockSubspaceSpan st.b stOut.b pos r' (by omega)) ∧
          (∀ bound (hb1 : pos + m ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st.b stOut.b pos (bound - pos) (by omega)) ∧
          (∀ slot ∈ ([0, 1, 2] : List Nat), sf.getMem (slotAddress (w6Heap cfg1 p k a b) slot) = u.getMem (slotAddress (w6Heap cfg1 p k a b) slot)) ∧
          W6ExtraPreservedExcept (w6Heap cfg1 p k a b) u sf [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_DP_SR_I] ∧
          steps ≤ rem * (CapacityBudget.phaseCap + 70) + 6 ∧
          cycles ≤ rem * (CapacityBudget.phaseCap + 70) + 6 := by
  let heap1 := w6Heap cfg1 p k a b
  let regs1 := w6ExtRegs cfg1 p k S a b
  let base := w14EntryBase cfg1 + w14OffDualHkz
  have hbase : base = w14EntryBase cfg1 + w14OffDualHkz := rfl
  have hb40 : base < 2 ^ 40 := by
    have := hw.hs1.entry_lt_2p20; unfold base w14EntryBase w14OffDualHkz at *; omega
  have hsp_lt := hw.w14_space_lt hkp hp
  have hbeta180 : cfg1.beta ≤ 180 := hw.hs1.cfg_valid.2.2.2.2.2.2.1
  have hlogd_val : W6_LOGD_OFF = 1280 := rfl
  have hce_val : W6_CE_OFF = 9480 := rfl
  have hb_val : W6_B_OFF = 10928 := rfl
  have hcore_ext : ∀ off, (off < W6_LOGD_OFF ∨ (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) → off + 8 ≤ W6_EXTRA_BYTES :=
    fun off hcore => by have := w6_extra_bytes_val; omega
  have hlt64_ctrl : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → heap1 + W6_BASE_OFF + off < 2 ^ 64 := fun off hoff => by
    unfold w6Heap w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF CA_BASE_OFF W6_BASE_OFF at hsp_lt
    unfold heap1 w6Heap W6_BASE_OFF
    rw [hw.hoff0, Nat.add_zero]; omega
  have hf1 : ∀ idx (h1 : 16 ≤ idx) (h2 : idx < 28) (u : State), u.pc = pcAt (base + idx) →
      fetch (w6Image cfg1) u = some ((w14DualHkzCode 0)[idx]'(by rw [w14DualHkzCode_length]; omega)) :=
    fun idx h1 h2 u hpu => by
      have h := fetch_of_slice hslHkz (k := idx) (by rw [w14DualHkzCode_length]; omega) hpu
      rwa [hkz_p1_idx_eq (w14EntryBase cfg1) idx h1 h2] at h
  have hf2 : ∀ idx (h1 : 29 ≤ idx) (h2 : idx < 35) (u : State), u.pc = pcAt (base + idx) →
      fetch (w6Image cfg1) u = some ((w14DualHkzCode 0)[idx]'(by rw [w14DualHkzCode_length]; omega)) :=
    fun idx h1 h2 u hpu => by
      have h := fetch_of_slice hslHkz (k := idx) (by rw [w14DualHkzCode_length]; omega) hpu
      rwa [hkz_p2_idx_eq (w14EntryBase cfg1) idx h1 h2] at h
  intro rem
  induction rem with
  | zero =>
    intro i hi2 hile hrem vals st u retPC hpc hx28 hx29 hx30 hslot2 hret hposA hctrlM hsrI hreal hview hbdry hconst hred
    have him : i = pos + m := by omega
    subst him
    obtain ⟨u1, r1, hp1, hm1, hx10_1, hr1⟩ := step_ld_buf_ex (regions := regs1) (hf1 23 (by decide) (by decide) u (by rw [hpc]; try (congr 1 <;> omega))) hpc
      (hkz_ctrl_buf hw hkp hp 344 (by decide) (by decide) false) (i := 0) (by decide)
      (by rw [hx28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
    obtain ⟨u2, r2, hp2, hm2', hx5_2, hr2⟩ := step_ld_buf_ex (regions := regs1) (hf1 24 (by decide) (by decide) u1 (by rw [hp1]; try (congr 1 <;> omega)))
      hp1 (hkz_ctrl_buf hw hkp hp 320 (by decide) (by decide) false) (i := 0) (by decide)
      (by rw [hr1 .x28 (by decide), hx28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
    obtain ⟨u3, r3, hp3, hm3, hx6_3, hr3⟩ := step_ld_buf_ex (regions := regs1) (hf1 25 (by decide) (by decide) u2 (by rw [hp2]; try (congr 1 <;> omega)))
      hp2 (hkz_ctrl_buf hw hkp hp 264 (by decide) (by decide) false) (i := 0) (by decide)
      (by rw [hr2 .x28 (by decide), hr1 .x28 (by decide), hx28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
    obtain ⟨u4, r4, hp4, hm4, hx5_4, hr4⟩ := step_add_ex (regions := regs1) (hf1 26 (by decide) (by decide) u3 (by rw [hp3]; try (congr 1 <;> omega)))
      hp3 (by decide)
    have hmu4 : u4.mem = u.mem := hm4.trans (hm3.trans (hm2'.trans hm1))
    have hx10_u4 : u4.getReg .x10 = BitVec.ofNat 64 (pos + m) := by
      rw [hr4 .x10 (by decide), hr3 .x10 (by decide), hr2 .x10 (by decide), hx10_1, Nat.mul_zero, Nat.add_zero, hsrI]
    have hx5_u4 : u4.getReg .x5 = BitVec.ofNat 64 (pos + m) := by
      rw [hx5_4, hr3 .x5 (by decide), hx5_2, hx6_3, Nat.mul_zero, Nat.add_zero,
          show rdW u1 _ = rdW u _ by unfold rdW MachineState.getMem; rw [hm1],
          show rdW u2 _ = rdW u _ by unfold rdW MachineState.getMem; rw [hm2', hm1],
          hposA, hctrlM, bv64_add]
    obtain ⟨sf, r5, hpf, hmf, hrf⟩ := step_bge_taken_ex (regions := regs1) (hf1 27 (by decide) (by decide) u4 (by rw [hp4]; try (congr 1 <;> omega)))
      hp4 (by rw [hx10_u4, hx5_u4]) (hkz_pcAt_br base (s := 27) (d := 33) hb40 (by decide) (by decide))
    have hmeq : sf.mem = u.mem := hmf.trans hmu4
    exact ⟨sf, 5, 5, vals, st, guardedRuns_to_cps ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5), hpf,
      (hrf .x28).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28 (by decide)).trans hx28)))),
      (hrf .x29).trans ((hr4 .x29 (by decide)).trans ((hr3 .x29 (by decide)).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans hx29)))),
      (hrf .x30).trans ((hr4 .x30 (by decide)).trans ((hr3 .x30 (by decide)).trans ((hr2 .x30 (by decide)).trans ((hr1 .x30 (by decide)).trans hx30)))),
      by unfold MachineState.getMem; rw [hmeq]; exact hslot2,
      by unfold rdW MachineState.getMem; rw [hmeq]; exact hret,
      realizes_of_memory hreal hmeq, hview, hbdry, hconst, hred,
      fun _ => rfl, rfl, fun _ => Iff.rfl,
      fun r' _ _ => BlockSubspaceSpan.refl st.b pos r' (by omega),
      fun bound hb1 hb2 => BlockSubspaceSpan.refl st.b pos (bound - pos) (by omega),
      fun _ _ => by unfold MachineState.getMem; rw [hmeq],
      fun _ _ _ _ => by unfold MachineState.getMem; rw [hmeq], by omega, by omega⟩
  | succ rem' ih =>
    intro i hi2 hile hrem vals st u retPC hpc hx28 hx29 hx30 hslot2 hret hposA hctrlM hsrI hreal hview hbdry hconst hred
    have hilt : i < pos + m := by omega
    obtain ⟨u1, r1, hp1, hm1, hx10_1, hr1⟩ := step_ld_buf_ex (regions := regs1) (hf1 23 (by decide) (by decide) u (by rw [hpc]; try (congr 1 <;> omega))) hpc
      (hkz_ctrl_buf hw hkp hp 344 (by decide) (by decide) false) (i := 0) (by decide)
      (by rw [hx28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
    obtain ⟨u2, r2, hp2, hm2', hx5_2, hr2⟩ := step_ld_buf_ex (regions := regs1) (hf1 24 (by decide) (by decide) u1 (by rw [hp1]; try (congr 1 <;> omega)))
      hp1 (hkz_ctrl_buf hw hkp hp 320 (by decide) (by decide) false) (i := 0) (by decide)
      (by rw [hr1 .x28 (by decide), hx28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
    obtain ⟨u3, r3, hp3, hm3, hx6_3, hr3⟩ := step_ld_buf_ex (regions := regs1) (hf1 25 (by decide) (by decide) u2 (by rw [hp2]; try (congr 1 <;> omega)))
      hp2 (hkz_ctrl_buf hw hkp hp 264 (by decide) (by decide) false) (i := 0) (by decide)
      (by rw [hr2 .x28 (by decide), hr1 .x28 (by decide), hx28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
    obtain ⟨u4, r4, hp4, hm4, hx5_4, hr4⟩ := step_add_ex (regions := regs1) (hf1 26 (by decide) (by decide) u3 (by rw [hp3]; try (congr 1 <;> omega)))
      hp3 (by decide)
    have hmu4 : u4.mem = u.mem := hm4.trans (hm3.trans (hm2'.trans hm1))
    have hx10_u4 : u4.getReg .x10 = BitVec.ofNat 64 i := by
      rw [hr4 .x10 (by decide), hr3 .x10 (by decide), hr2 .x10 (by decide), hx10_1, Nat.mul_zero, Nat.add_zero, hsrI]
    have hx5_u4 : u4.getReg .x5 = BitVec.ofNat 64 (pos + m) := by
      rw [hx5_4, hr3 .x5 (by decide), hx5_2, hx6_3, Nat.mul_zero, Nat.add_zero,
          show rdW u1 _ = rdW u _ by unfold rdW MachineState.getMem; rw [hm1],
          show rdW u2 _ = rdW u _ by unfold rdW MachineState.getMem; rw [hm2', hm1],
          hposA, hctrlM, bv64_add]
    have hlt_s : (u4.getReg .x10).toInt < (u4.getReg .x5).toInt := by
      rw [hx10_u4, hx5_u4, bv64_toInt_small (by omega), bv64_toInt_small (by omega)]; omega
    obtain ⟨u5, r5, hp5, hm5, hr5⟩ := step_bge_nt_ex (regions := regs1) (hf1 27 (by decide) (by decide) u4 (by rw [hp4]; try (congr 1 <;> omega)))
      hp4 hlt_s
    have hf28 : fetch (w6Image cfg1) u5 = some (w14JalAbs .x1 (w14EntryBase cfg1 + 3409) LBL_fn_call_reduce_test) := by
      have h := fetch_of_slice hslHkz (k := 28) (by rw [w14DualHkzCode_length]; decide) (by rw [hp5]; try (congr 1 <;> omega))
      rwa [hkz_28_eq (w14EntryBase cfg1)] at h
    have hu5_pc : u5.pc = pcAt (w14EntryBase cfg1 + 3409) := by
      rw [hp5]; congr 1 <;> (unfold base w14OffDualHkz; omega)
    obtain ⟨u6, r6, hp6, hm6, hx1_6, hr6⟩ := step_jal_ex (regions := regs1) hf28 hu5_pc
      (w14JalAbs_target (w14EntryBase cfg1 + 3409) LBL_fn_call_reduce_test (by have := hw.hs1.entry_lt_2p20; omega) (by unfold LBL_fn_call_reduce_test; decide)) (by decide)
    have hmu6 : u6.mem = u.mem := hm6.trans (hm5.trans hmu4)
    have hret_pc : pcAt (w14EntryBase cfg1 + 3409 + 1) = pcAt (base + 29) := by
      congr 1 <;> (unfold base w14OffDualHkz; omega)
    obtain ⟨u7, stS, cyS, vals1, cRed, hp7, hx28_7, hx29_7, hx30_7, hreal7, hview7, hbdry7, hconst7, hred7,
            hD7, _, hgd7, hlat7, hspan7, hslots7, hext7, hstSB, hcySB⟩ :=
      w14_sizeReduce_step_preserved hw.hs1 hkp hp hn (by omega) (by omega) hp6
        (by rw [hx1_6, hret_pc])
        (hkz_pc_even (base + 29) (by omega))
        ((hr6 .x10 (by decide)).trans ((hr5 .x10).trans hx10_u4))
        ((hr6 .x28 (by decide)).trans ((hr5 .x28).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28 (by decide)).trans hx28))))))
        ((hr6 .x29 (by decide)).trans ((hr5 .x29).trans ((hr4 .x29 (by decide)).trans ((hr3 .x29 (by decide)).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans hx29))))))
        (by unfold MachineState.getMem; rw [hmu6]; exact hslot2)
        (realizes_of_memory hreal hmu6) hview hbdry hconst hred
    have hu7_ctrl : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off % 8 = 0 →
        off ≠ 0 → off ≠ 8 → off ≠ 16 →
        rdW u7 (heap1 + W6_BASE_OFF + off) = rdW u (heap1 + W6_BASE_OFF + off) := fun off hoff hal h0 h8 h16 => by
      have h1 := hext7 off hoff hal (by
        intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> first | (unfold CTRL_MODE; omega) | (unfold CTRL_RET_PC; omega) | (unfold CTRL_LOVASZ_RES; omega))
      have haddr : w6Addr heap1 off = BitVec.ofNat 64 (heap1 + W6_BASE_OFF + off) := by unfold w6Addr; rfl
      rw [haddr] at h1; unfold rdW; rw [h1]; unfold MachineState.getMem; rw [hmu6]
    obtain ⟨v1, rv1, hpv1, hmv1, hx10_v1, hrv1⟩ := step_ld_buf_ex (regions := regs1) (hf2 29 (by decide) (by decide) u7 (by rw [hp7]; try (congr 1 <;> omega))) hp7
      (hkz_ctrl_buf hw hkp hp 344 (by decide) (by decide) false) (i := 0) (by decide)
      (by rw [hx28_7, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
    obtain ⟨v2, rv2, hpv2, hmv2, hx10_v2, hrv2⟩ := step_addi_ex (regions := regs1) (hf2 30 (by decide) (by decide) v1 (by rw [hpv1]; try (congr 1 <;> omega)))
      hpv1 (by decide)
    obtain ⟨v3, rv3, hpv3, hwv3, hfv3, hrv3⟩ := step_sd_buf_ex (regions := regs1) (hf2 31 (by decide) (by decide) v2 (by rw [hpv2]; try (congr 1 <;> omega)))
      hpv2 (hkz_ctrl_buf hw hkp hp 344 (by decide) (by decide) true) (i := 0) (by decide)
      (by rw [hrv2 .x28 (by decide), hrv1 .x28 (by decide), hx28_7, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
    obtain ⟨v4, rv4, hpv4, hmv4, hrv4⟩ := step_j_ex (regions := regs1) (hf2 32 (by decide) (by decide) v3 (by rw [hpv3]; try (congr 1 <;> omega)))
      hpv3 (hkz_pcAt_jal base (s := 32) (d := 23) hb40 (by decide) (by decide))
    have hmv4_u7 : ∀ a, a < 2 ^ 64 → a ≠ heap1 + W6_BASE_OFF + 344 → rdW v4 a = rdW u7 a := fun a ha hne => by
      rw [show rdW v4 a = rdW v3 a by unfold rdW MachineState.getMem; rw [hmv4]]
      rw [hfv3 a ha (by simpa only [Nat.mul_zero, Nat.add_zero] using hne)]
      unfold rdW MachineState.getMem; rw [hmv2, hmv1]
    have hreal_v4 : Realizes v4 heap1 vals1 := by
      intro cell hpl; have hhold := hreal7 cell hpl
      have hfr : CellHeap64.Frame u7 v4 heap1 cell := fun idx hidx => by
        have hlt : (cell.wordAddress heap1 idx).toNat < heap1 + CellLayout64.scratchBytes := hkz_wordAddress_lt hpl hidx (hw.hs1.layout_facts hkp hp).2.2.2.2
        have h1 := hmv4_u7 _ (cell.wordAddress heap1 idx).isLt (by unfold W6_BASE_OFF; omega)
        unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
      exact ⟨CellHeap64.Frame.valid hfr hhold.1, (CellHeap64.Frame.value hfr hhold.1).trans hhold.2⟩
    have hv4_srI : rdW v4 (heap1 + W6_BASE_OFF + 344) = BitVec.ofNat 64 (i + 1) := by
      rw [show rdW v4 _ = rdW v3 _ by unfold rdW MachineState.getMem; rw [hmv4]]
      rw [show heap1 + W6_BASE_OFF + 344 = heap1 + W6_BASE_OFF + 344 + 8 * 0 by omega, hwv3, hx10_v2, hx10_v1]
      rw [Nat.mul_zero, Nat.add_zero, hu7_ctrl 344 (by decide) (by decide) (by decide) (by decide) (by decide), hsrI,
          (show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 by decide), bv64_add]
    have hspan_r' : ∀ r' (hr2 : 2 ≤ r') (hrm : r' ≤ m), BlockSubspaceSpan st.b (st.sizeReduce i).b pos r' (by omega) := fun r' hr2 hrm => by
      by_cases hir : i < pos + r'
      · simpa only [Nat.add_sub_cancel_left] using hspan7 pos (pos + r') (by omega) hir (by omega)
      · have hsub := hspan7 (pos + r') n (by omega) (by omega) le_rfl
        refine ⟨fun r hr => hsub.1 r (by omega), fun r _ hr2' => ⟨fun j => if j.val = r.val then 1 else 0, fun col => ?_⟩⟩
        rw [Finset.sum_eq_single ⟨r.val, hr2'⟩]
        · simp only [↓reduceIte, one_mul, hsub.1 r (by omega)]
        · intro j _ hj; have hjr : j.val ≠ r.val := fun h => hj (Fin.ext h)
          simp [hjr]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hspan_b : ∀ bound (hb1 : pos + m ≤ bound) (hb2 : bound ≤ n),
        BlockSubspaceSpan st.b (st.sizeReduce i).b pos (bound - pos) (by omega) := fun bound hb1 hb2 =>
      hspan7 pos bound (by omega) (by omega) hb2
    have hx30_7' : u7.getReg .x30 = BitVec.ofNat 64 n :=
      hx30_7.trans ((hr6 .x30 (by decide)).trans ((hr5 .x30).trans ((hr4 .x30 (by decide)).trans ((hr3 .x30 (by decide)).trans ((hr2 .x30 (by decide)).trans ((hr1 .x30 (by decide)).trans hx30))))))
    obtain ⟨sf, stRest, cyRest, valsOut, stOut, cRest, hpf, hx28_f, hx29_f, hx30_f, hslot2_f, hret_f,
            hreal_f, hview_f, hbdry_f, hconst_f, hred_f, hD_f, hgd_f, hlat_f, hspanR_f, hspanB_f, hslots_f, hext_f, hstR, hcyR⟩ :=
      ih (i + 1) (by omega) (by omega) (by omega) vals1 (st.sizeReduce i) v4 retPC hpv4
        ((hrv4 .x28).trans ((hrv3 .x28).trans ((hrv2 .x28 (by decide)).trans ((hrv1 .x28 (by decide)).trans hx28_7))))
        ((hrv4 .x29).trans ((hrv3 .x29).trans ((hrv2 .x29 (by decide)).trans ((hrv1 .x29 (by decide)).trans hx29_7))))
        ((hrv4 .x30).trans ((hrv3 .x30).trans ((hrv2 .x30 (by decide)).trans ((hrv1 .x30 (by decide)).trans hx30_7'))))
        (by
          have hne : (slotAddress heap1 2).toNat ≠ heap1 + W6_BASE_OFF + 344 := by
            have h1 := w6CtrlAddr_ne_slot (heap := heap1) (idx := CTRL_DP_SR_I) (slot := 2) (by decide) (by decide) (hw.hs1.layout_facts hkp hp).2.2.2.1
            intro heq; apply h1; apply BitVec.eq_of_toNat_eq; rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_DP_SR_I
            rw [bv64_toNat_eq (hlt64_ctrl 344 (by decide))]; exact heq.symm
          have h1 := hmv4_u7 _ (slotAddress heap1 2).isLt hne; unfold rdW at h1; rw [BitVec.ofNat_toNat] at h1
          exact h1.trans ((hslots7 2 (by simp)).trans (by unfold MachineState.getMem; rw [hmu6]; exact hslot2)))
        (by rw [hmv4_u7 _ (hlt64_ctrl 312 (by decide)) (by omega), hu7_ctrl 312 (by decide) (by decide) (by decide) (by decide) (by decide), hret])
        (by rw [hmv4_u7 _ (hlt64_ctrl 320 (by decide)) (by omega), hu7_ctrl 320 (by decide) (by decide) (by decide) (by decide) (by decide), hposA])
        (by rw [hmv4_u7 _ (hlt64_ctrl 264 (by decide)) (by omega), hu7_ctrl 264 (by decide) (by decide) (by decide) (by decide) (by decide), hctrlM])
        hv4_srI hreal_v4 hview7 hbdry7 hconst7 hred7
    have cStep := ((guardedRuns_to_cps (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6)).trans cRed).trans
      (guardedRuns_to_cps (((rv1.thenDo rv2).thenDo rv3).thenDo rv4))
    have hmulc : (rem' + 1) * (CapacityBudget.phaseCap + 70) = rem' * (CapacityBudget.phaseCap + 70) + (CapacityBudget.phaseCap + 70) := Nat.succ_mul _ _
    refine ⟨sf, 6 + stS + 4 + stRest, 6 + cyS + 4 + cyRest, valsOut, stOut, cStep.trans cRest,
      hpf, hx28_f, hx29_f, hx30_f, hslot2_f, hret_f, hreal_f, hview_f, hbdry_f, hconst_f, hred_f,
      fun j => (hD_f j).trans (hD7 j), hgd_f.trans hgd7, fun v => (hlat_f v).trans (hlat7 v),
      fun r' hr2 hrm => (hspan_r' r' hr2 hrm).trans (hspanR_f r' hr2 hrm),
      fun bound hb1 hb2 => (hspan_b bound hb1 hb2).trans (hspanB_f bound hb1 hb2),
      fun sl hsl => (hslots_f sl hsl).trans (by
        have hsl64 : sl < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; omega
        have hne : (slotAddress heap1 sl).toNat ≠ heap1 + W6_BASE_OFF + 344 := by
          have h1 := w6CtrlAddr_ne_slot (heap := heap1) (idx := CTRL_DP_SR_I) (slot := sl) (by decide) hsl64 (hw.hs1.layout_facts hkp hp).2.2.2.1
          intro heq; apply h1; apply BitVec.eq_of_toNat_eq; rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_DP_SR_I
          rw [bv64_toNat_eq (hlt64_ctrl 344 (by decide))]; exact heq.symm
        have h1 := hmv4_u7 _ (slotAddress heap1 sl).isLt hne; unfold rdW at h1; rw [BitVec.ofNat_toNat] at h1
        exact h1.trans ((hslots7 sl hsl).trans (by unfold MachineState.getMem; rw [hmu6]))),
      fun off hoff hal hnc => by
        rw [hext_f off hoff hal hnc]
        have hne344 : off ≠ 344 := by have := hnc CTRL_DP_SR_I (by simp); unfold CTRL_DP_SR_I at this; omega
        have h1 := hmv4_u7 _ (hlt64_ctrl off hoff) (by omega)
        have h2 := hu7_ctrl off hoff hal
          (by have := hnc CTRL_MODE (by simp); unfold CTRL_MODE at this; omega)
          (by have := hnc CTRL_RET_PC (by simp); unfold CTRL_RET_PC at this; omega)
          (by have := hnc CTRL_LOVASZ_RES (by simp); unfold CTRL_LOVASZ_RES at this; omega)
        have h3 := h1.trans h2; unfold rdW at h3; exact h3,
      by omega, by omega⟩

/-! ## Section 2: Master `w14_dual_hkz_at` (`0..34 → retPC`) -/

/-- Sublist transfer for the (16-element) `W6ExtraPreservedExcept` exclusion list (clean-context `tauto`
replacement): the `sr_loop` exclusion list `[MODE, RET_PC, LOVASZ_RES, DP_SR_I]`. -/
theorem w14HF_excl_sr {off : Nat}
    (hnc : ∀ c ∈ ([CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0, CTRL_TMP1, CTRL_TMP2, CTRL_RA_SAVE,
      CTRL_DP_M, CTRL_DP_R, CTRL_DP_SSTART, CTRL_DP_SVP_RA, CTRL_DP_HKZ_RA, CTRL_DP_A, CTRL_DP_Q,
      CTRL_DP_KP, CTRL_DP_SR_I] : List Nat), off ≠ c * 8) :
    ∀ c ∈ ([CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_DP_SR_I] : List Nat), off ≠ c * 8 := by
  intro c hc
  refine hnc c ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
  rcases hc with rfl | rfl | rfl | rfl <;> simp

/-- Sublist transfer: the loop exclusion list (13 entries) inside the 16-entry master list. -/
theorem w14HF_excl_loop {off : Nat}
    (hnc : ∀ c ∈ ([CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0, CTRL_TMP1, CTRL_TMP2, CTRL_RA_SAVE,
      CTRL_DP_M, CTRL_DP_R, CTRL_DP_SSTART, CTRL_DP_SVP_RA, CTRL_DP_HKZ_RA, CTRL_DP_A, CTRL_DP_Q,
      CTRL_DP_KP, CTRL_DP_SR_I] : List Nat), off ≠ c * 8) :
    ∀ c ∈ ([CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0, CTRL_TMP1, CTRL_TMP2, CTRL_RA_SAVE,
      CTRL_DP_R, CTRL_DP_SSTART, CTRL_DP_SVP_RA, CTRL_DP_Q, CTRL_DP_KP, CTRL_DP_SR_I] : List Nat), off ≠ c * 8 := by
  intro c hc
  refine hnc c ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

def w14DualHkzBudget (cBound : Nat → Nat) (beta : Nat) : Nat :=
  47 * (w14DualSvpBudget cBound beta + localLLLBudget + 30) +
  47 * (CapacityBudget.phaseCap + 70) + 40

/-- Main downward induction (`r = m` down to `1` at `pc = base + 4`) of `w14_dual_hkz_at`, extracted as a
standalone declaration (same statement as the former internal `hloop`): its proof is elaborated in parallel
with the prologue/epilogue of `w14_dual_hkz_at`, and the long proof term no longer sits inside that
theorem's local proof state (which slowed every later tactic step). -/
theorem w14HF_loop {maxDim S a b p k n pos m s_ref bMax : Nat} {cfg1 : W6Config}
    {cBound : Nat → Nat} {st_ref st0 : Core.State n n} {retPC : Word}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hm2 : 2 ≤ m) (hm47 : m ≤ 47) (hmMax : m ≤ bMax) (hbMax : bMax ≤ cfg1.beta)
    (hm_sref : m ≤ s_ref) (hpos_sref : pos + s_ref ≤ n)
    (hcMono : ∀ a b, a ≤ b → b ≤ 47 → cBound a ≤ cBound b)
    (hChild : ∀ k', 2 ≤ k' → k' ≤ m → W6ChildSpec cfg1 maxDim (w14TightS maxDim cfg1 a b) a b p k k' 0 bMax cBound)
    (hslTramp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTramp) w14TrampCode)
    (hslNest : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEntryLoop) (w14NestedHandlerCode (w14EntryBase cfg1)))
    (hslUnpkR : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffUnpackRows) w14UnpackBlockRowsCode)
    (hslPackR : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffPackRows) w14PackBlockRowsCode)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (hslHkz : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualHkz) (w14DualHkzCode (w14EntryBase cfg1)))
    (hslLib : W14LibSlices (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib))
    (hslEucl : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEuclid) Compressor.Adapters.dualEuclidCode)
    (hbdry : TargetBounds.Boundary st0)
    (hceil0 : ∀ j < n, caBSq st0 0 j ≤ (2 : ℝ) ^ (1000 : Nat))
    (hbdry_ref : TargetBounds.Boundary st_ref)
    (hspan_ref : BlockSubspaceSpan st_ref.b st0.b pos s_ref hpos_sref)
    (hfloor_ref : ∀ t < s_ref, ((2 : ℝ) ^ (223 : Nat))⁻¹ ≤ caBSq st_ref pos t) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    let base := w14EntryBase cfg1 + w14OffDualHkz
    let η : ℝ := (2 : ℝ) ^ (-30 : Int)
    let C : ℝ := ((1 + η) / (1 - η)) ^ 2 * (1 + (1 : ℝ) / 16384)
    ∀ (r : Nat), 1 ≤ r → r ≤ m →
      ∀ (vals : Heap) (st : Core.State n n) (u : State),
        u.pc = pcAt (base + 4) →
        u.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) →
        u.getReg .x29 = BitVec.ofNat 64 heap1 →
        (r = 1 → u.getReg .x30 = BitVec.ofNat 64 n) →
        u.getMem (slotAddress heap1 2) = BitVec.ofNat 64 n →
        u.getMem (w6CtrlAddr heap1 CTRL_N) = BitVec.ofNat 64 n →
        rdW u (heap1 + W6_BASE_OFF + 312) = retPC →
        rdW u (heap1 + W6_BASE_OFF + 320) = BitVec.ofNat 64 pos →
        rdW u (heap1 + W6_BASE_OFF + 264) = BitVec.ofNat 64 m →
        rdW u (heap1 + W6_BASE_OFF + 272) = BitVec.ofNat 64 r →
        Realizes u heap1 vals →
        Controller64.NativeView (project vals) st →
        TargetBounds.Boundary st →
        CellLovasz64.Constants vals →
        W6CEValid u heap1 cfg1.beta →
        PrefixSizeReduced st.b (pos + max 2 r) →
        (∀ t, t + 1 < r → caBSq st pos t ≤ (100 / 74 : ℝ) * caBSq st pos (t + 1)) →
        (∀ j : Fin (n + 1), (j.val ≤ pos ∨ pos + m ≤ j.val) → D st j = D st0 j) →
        Hex.GramSchmidt.Int.gramDet st.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl →
        (∀ v, Hex.Matrix.memLattice st.b v ↔ Hex.Matrix.memLattice st0.b v) →
        (∀ bound (hb1 : pos + m ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0.b st.b pos (bound - pos) (by omega)) →
        (∀ r' (hrr : r < r') (hrm : r' ≤ m), ∀ y : Fin r' → ℤ, (∃ w : Fin r', y w ≠ 0) →
          (caBSq st pos (r' - 1))⁻¹ ≤ C * ‖action ((hostBlockR st pos r' (by omega))⁻¹)ᵀ (intCoords y)‖ ^ 2) →
        ∃ sf stL cyL valsOut stOut,
          Cps (w6Image cfg1) (some regs1) u sf stL cyL ∧
          sf.pc = pcAt (base + 20) ∧
          sf.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
          sf.getReg .x29 = BitVec.ofNat 64 heap1 ∧
          sf.getReg .x30 = BitVec.ofNat 64 n ∧
          sf.getMem (slotAddress heap1 2) = BitVec.ofNat 64 n ∧
          rdW sf (heap1 + W6_BASE_OFF + 312) = retPC ∧
          rdW sf (heap1 + W6_BASE_OFF + 320) = BitVec.ofNat 64 pos ∧
          rdW sf (heap1 + W6_BASE_OFF + 264) = BitVec.ofNat 64 m ∧
          Realizes sf heap1 valsOut ∧
          Controller64.NativeView (project valsOut) stOut ∧
          TargetBounds.Boundary stOut ∧
          CellLovasz64.Constants valsOut ∧
          PrefixSizeReduced stOut.b (pos + 2) ∧
          (∀ j : Fin (n + 1), (j.val ≤ pos ∨ pos + m ≤ j.val) → D stOut j = D st0 j) ∧
          Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
          (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
          (∀ bound (hb1 : pos + m ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0.b stOut.b pos (bound - pos) (by omega)) ∧
          (∀ r' (hr2 : 2 ≤ r') (hrm : r' ≤ m), ∀ y : Fin r' → ℤ, (∃ w : Fin r', y w ≠ 0) →
            (caBSq stOut pos (r' - 1))⁻¹ ≤ C * ‖action ((hostBlockR stOut pos r' (by omega))⁻¹)ᵀ (intCoords y)‖ ^ 2) ∧
          (∀ slot ∈ ([0, 1, 2] : List Nat), sf.getMem (slotAddress heap1 slot) = u.getMem (slotAddress heap1 slot)) ∧
          W14ExtraPreservedCore heap1 u sf
            [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0, CTRL_TMP1, CTRL_TMP2, CTRL_RA_SAVE,
             CTRL_DP_R, CTRL_DP_SSTART, CTRL_DP_SVP_RA, CTRL_DP_Q, CTRL_DP_KP, CTRL_DP_SR_I] ∧
          stL ≤ (r - 1) * (w14DualSvpBudget cBound cfg1.beta + localLLLBudget + 30) + 5 ∧
          cyL ≤ (r - 1) * (w14DualSvpBudget cBound cfg1.beta + localLLLBudget + 30) + 5 := by
  intro heap1 regs1 base η C
  have hposm : pos + m ≤ n := by omega
  have hbase : base = w14EntryBase cfg1 + w14OffDualHkz := rfl
  have hC0 : 0 ≤ C := by dsimp only [C, η]; norm_num
  have hC101 : C ≤ 101 / 100 := by dsimp only [C, η]; norm_num
  have hb40 : base < 2 ^ 40 := by
    have := hw.hs1.entry_lt_2p20; unfold base w14EntryBase w14OffDualHkz at *; omega
  have hsp_lt := hw.w14_space_lt hkp hp
  have hbeta180 : cfg1.beta ≤ 180 := hw.hs1.cfg_valid.2.2.2.2.2.2.1
  have hlogd_val : W6_LOGD_OFF = 1280 := rfl
  have hce_val : W6_CE_OFF = 9480 := rfl
  have hb_val : W6_B_OFF = 10928 := rfl
  have hcore_ext : ∀ off, (off < W6_LOGD_OFF ∨ (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) → off + 8 ≤ W6_EXTRA_BYTES :=
    fun off hcore => by have := w6_extra_bytes_val; omega
  have hlt64_ctrl : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → heap1 + W6_BASE_OFF + off < 2 ^ 64 := fun off hoff => by
    unfold w6Heap w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF CA_BASE_OFF W6_BASE_OFF at hsp_lt
    unfold heap1 w6Heap W6_BASE_OFF
    rw [hw.hoff0, Nat.add_zero]; omega
  have hf0 : ∀ idx (h : idx < 15) (u : State), u.pc = pcAt (base + idx) →
      fetch (w6Image cfg1) u = some ((w14DualHkzCode 0)[idx]'(by rw [w14DualHkzCode_length]; omega)) :=
    fun idx h u hpu => by
      have h' := fetch_of_slice hslHkz (k := idx) (by rw [w14DualHkzCode_length]; omega) hpu
      rwa [hkz_p0_idx_eq (w14EntryBase cfg1) idx h] at h'
  have hf1 : ∀ idx (h1 : 16 ≤ idx) (h2 : idx < 28) (u : State), u.pc = pcAt (base + idx) →
      fetch (w6Image cfg1) u = some ((w14DualHkzCode 0)[idx]'(by rw [w14DualHkzCode_length]; omega)) :=
    fun idx h1 h2 u hpu => by
      have h' := fetch_of_slice hslHkz (k := idx) (by rw [w14DualHkzCode_length]; omega) hpu
      rwa [hkz_p1_idx_eq (w14EntryBase cfg1) idx h1 h2] at h'
  have hf2 : ∀ idx (h1 : 29 ≤ idx) (h2 : idx < 35) (u : State), u.pc = pcAt (base + idx) →
      fetch (w6Image cfg1) u = some ((w14DualHkzCode 0)[idx]'(by rw [w14DualHkzCode_length]; omega)) :=
    fun idx h1 h2 u hpu => by
      have h' := fetch_of_slice hslHkz (k := idx) (by rw [w14DualHkzCode_length]; omega) hpu
      rwa [hkz_p2_idx_eq (w14EntryBase cfg1) idx h1 h2] at h'
  intro r
  induction r with
  | zero => intro h; omega
  | succ r' ih =>
    intro hr1 hrm vals st u hpcu hx28u hx29u hx30u hslot2u hctrlNu hretu hposAu hctrlMu hctrlRu
      hrealu hviewu hbdryu hconstu hceu hredu hlllu hDu hgdu hlatu hspanu hdualu
    obtain ⟨u1, r1, hp1, hm1, hx6_1, hr1'⟩ := step_ld_buf_ex (regions := regs1) (hf0 4 (by decide) u (by rw [hpcu]; try (congr 1 <;> omega))) hpcu
      (hkz_ctrl_buf hw hkp hp 272 (by decide) (by decide) false) (i := 0) (by decide)
      (by rw [hx28u, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
    obtain ⟨u2, r2, hp2, hm2', hx5_2, hr2'⟩ := step_li12_ex (regions := regs1) (hf0 5 (by decide) u1 (by rw [hp1]; try (congr 1 <;> omega)))
      hp1 (by decide)
    have hx6_u2 : u2.getReg .x6 = BitVec.ofNat 64 (r' + 1) := by
      rw [hr2' .x6 (by decide), hx6_1, Nat.mul_zero, Nat.add_zero, hctrlRu]
    have hx5_u2 : u2.getReg .x5 = BitVec.ofNat 64 2 := by rw [hx5_2, (show signExtend12 (2 : BitVec 12) = BitVec.ofNat 64 2 by decide)]
    have hmu2 : u2.mem = u.mem := hm2'.trans hm1
    cases r' with
    | zero =>
      -- `r = 1 < 2` → branch taken to `base + 20`!
      have hlt_s : (u2.getReg .x6).toInt < (u2.getReg .x5).toInt := by
        rw [hx6_u2, hx5_u2, bv64_toInt_small (by decide), bv64_toInt_small (by decide)]; decide
      obtain ⟨sf, r3, hpf, hmf, hrf⟩ := step_blt_taken_ex (regions := regs1) (hf0 6 (by decide) u2 (by rw [hp2]; try (congr 1 <;> omega)))
        hp2 hlt_s (hkz_pcAt_br base (s := 6) (d := 20) hb40 (by decide) (by decide))
      have hmeq : sf.mem = u.mem := hmf.trans hmu2
      exact ⟨sf, 3, 3, vals, st, guardedRuns_to_cps ((r1.thenDo r2).thenDo r3), hpf,
        (hrf .x28).trans ((hr2' .x28 (by decide)).trans ((hr1' .x28 (by decide)).trans hx28u)),
        (hrf .x29).trans ((hr2' .x29 (by decide)).trans ((hr1' .x29 (by decide)).trans hx29u)),
        (hrf .x30).trans ((hr2' .x30 (by decide)).trans ((hr1' .x30 (by decide)).trans (hx30u rfl))),
        by unfold MachineState.getMem; rw [hmeq]; exact hslot2u,
        by unfold rdW MachineState.getMem; rw [hmeq]; exact hretu,
        by unfold rdW MachineState.getMem; rw [hmeq]; exact hposAu,
        by unfold rdW MachineState.getMem; rw [hmeq]; exact hctrlMu,
        realizes_of_memory hrealu hmeq, hviewu, hbdryu, hconstu,
        by simpa only [show max 2 1 = 2 by decide] using hredu,
        hDu, hgdu, hlatu, hspanu,
        fun r'' hr2 hrm'' => hdualu r'' (by omega) hrm'',
        fun _ _ => by unfold MachineState.getMem; rw [hmeq],
        fun _ _ _ _ => by unfold MachineState.getMem; rw [hmeq], by omega, by omega⟩
    | succ r'' =>
      -- `r = r'' + 2 ≥ 2`: run `fn_dual_svp_modeB(pos, r)` + (if `r ≥ 3`) `fn_local_lll(pos, pos + r - 1)`!
      let rCur := r'' + 2
      have hrCur_ge2 : 2 ≤ rCur := by omega
      have hrCur_le : rCur ≤ m := by omega
      have hge_s : (u2.getReg .x5).toInt ≤ (u2.getReg .x6).toInt := by
        rw [hx6_u2, hx5_u2, bv64_toInt_small, bv64_toInt_small]
        all_goals omega
      obtain ⟨u3, r3, hp3, hm3, hr3⟩ := step_blt_nt_ex (regions := regs1) (hf0 6 (by decide) u2 (by rw [hp2]; try (congr 1 <;> omega)))
        hp2 hge_s
      obtain ⟨u4, r4, hp4, hwu4, hfu4, hr4⟩ := step_sd_buf_ex (regions := regs1) (hf0 7 (by decide) u3 (by rw [hp3]; try (congr 1 <;> omega)))
        hp3 (hkz_ctrl_buf hw hkp hp 328 (by decide) (by decide) true) (i := 0) (by decide)
        (by rw [hr3 .x28, hr2' .x28 (by decide), hr1' .x28 (by decide), hx28u, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
      obtain ⟨u5, r5, hp5, hm5, hx1_5, hr5⟩ := step_jal_ex (regions := regs1) (hf0 8 (by decide) u4 (by rw [hp4]; try (congr 1 <;> omega)))
        hp4 (hkz_jal_to_svp (w14EntryBase cfg1) (by have := hw.hs1.entry_lt_2p20; omega)) (by decide)
      have hmu5 : ∀ a, a < 2 ^ 64 → a ≠ heap1 + W6_BASE_OFF + 328 → rdW u5 a = rdW u a := fun a ha hne => by
        rw [show rdW u5 a = rdW u4 a by unfold rdW MachineState.getMem; rw [hm5],
            hfu4 a ha (by simpa only [Nat.mul_zero, Nat.add_zero] using hne)]
        unfold rdW MachineState.getMem; rw [hm3, hmu2]
      have hu5_real : Realizes u5 heap1 vals := by
        intro cell hpl; have hhold := hrealu cell hpl
        have hfr : CellHeap64.Frame u u5 heap1 cell := fun idx hidx => by
          have hlt : (cell.wordAddress heap1 idx).toNat < heap1 + CellLayout64.scratchBytes := hkz_wordAddress_lt hpl hidx (hw.hs1.layout_facts hkp hp).2.2.2.2
          have h1 := hmu5 _ (cell.wordAddress heap1 idx).isLt (by unfold W6_BASE_OFF; omega)
          unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
        exact ⟨CellHeap64.Frame.valid hfr hhold.1, (CellHeap64.Frame.value hfr hhold.1).trans hhold.2⟩
      have hu5_slot : ∀ sl < 64, u5.getMem (slotAddress heap1 sl) = u.getMem (slotAddress heap1 sl) := fun sl hsl => by
        have hne : (slotAddress heap1 sl).toNat ≠ heap1 + W6_BASE_OFF + 328 := by
          have h := w6CtrlAddr_ne_slot (heap := heap1) (idx := CTRL_DP_Q) (slot := sl) (by decide) hsl (hw.hs1.layout_facts hkp hp).2.2.2.1
          intro heq; apply h; apply BitVec.eq_of_toNat_eq; rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_DP_Q
          rw [bv64_toNat_eq (hlt64_ctrl 328 (by decide))]; exact heq.symm
        have h1 := hmu5 _ (slotAddress heap1 sl).isLt hne; unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
      -- Derive NO-COMPOUNDING ceiling `≤ 2^{1000}` (from `st0` on `[pos, pos+m)`) and floor `≥ 2^{-245}` (from `st_ref` on `[pos, pos+s_ref)`)!
      have hspan_0_st : BlockSubspaceSpan st0.b st.b pos m hposm := by
        simpa only [Nat.add_sub_cancel_left] using hspanu (pos + m) le_rfl hposm
      have hspan_st_0 : BlockSubspaceSpan st.b st0.b pos m hposm :=
        w14_blockSubspaceSpan_symm_of_D hbdry hbdryu hposm hspan_0_st (hDu ⟨pos + m, by omega⟩ (Or.inr le_rfl))
      have hspan_ref_st : BlockSubspaceSpan st_ref.b st.b pos s_ref hpos_sref :=
        hspan_ref.trans (by simpa only [Nat.add_sub_cancel_left] using hspanu (pos + s_ref) (by omega) hpos_sref)
      have hceil_u : ∀ j < n, caBSq st 0 j ≤ (2 : ℝ) ^ (1020 : Nat) := by
        intro j hjn
        by_cases hin : pos ≤ j ∧ j < pos + m
        · -- Inside `[pos, pos + m)`: `b^*_{pos+m-1}^2 ≤ 2^{1000}` + downward ratio `100/74` from `hlllu` + `w14_dual_svp_prev_gs_le`!
          have hlast_le : caBSq st pos (m - 1) ≤ (2 : ℝ) ^ (1000 : Nat) := by
            have h1 := w14_block_last_gs_le_max_entry hbdryu hbdry (by omega : 1 ≤ m) hposm
              hspan_0_st.1
              (fun row hrow => by
                by_cases hrp : row.val < pos
                · refine ⟨fun idx => if idx.val = row.val then 1 else 0, fun col => ?_⟩
                  rw [hspan_0_st.1 row hrp, Finset.sum_eq_single ⟨row.val, hrow⟩]
                  · simp
                  · intro idx _ hne; have hne' : idx.val ≠ row.val := fun h => hne (Fin.ext h)
                    simp [hne']
                  · intro h; exact absurd (Finset.mem_univ _) h
                · exact hspan_0_st.2 row (by omega) hrow)
              (fun row hrow => by
                by_cases hrp : row.val < pos
                · refine ⟨fun idx => if idx.val = row.val then 1 else 0, fun col => ?_⟩
                  rw [hspan_st_0.1 row hrp, Finset.sum_eq_single ⟨row.val, hrow⟩]
                  · simp
                  · intro idx _ hne; have hne' : idx.val ≠ row.val := fun h => hne (Fin.ext h)
                    simp [hne']
                  · intro h; exact absurd (Finset.mem_univ _) h
                · exact hspan_st_0.2 row (by omega) hrow)
              (by positivity : (0 : ℝ) < (2 : ℝ) ^ (1000 : Nat))
              (fun t ht => by
                have := hceil0 (pos + t) (by omega)
                simpa only [caBSq, Nat.zero_add] using this)
            simpa only [caBSq, Nat.zero_add, show pos + (m - 1) = pos + m - 1 by omega] using h1
          have hstep_all : ∀ t, t + 1 < m → caBSq st pos t ≤ (100 / 74 : ℝ) * caBSq st pos (t + 1) := fun t ht => by
            by_cases htr : t + 1 < rCur
            · exact hlllu t htr
            · have hgt : rCur < t + 2 := by omega
              have hle : t + 2 ≤ m := by omega
              have := w14_dual_svp_prev_gs_le hbdryu (by omega : 2 ≤ t + 2) (by omega : pos + (t + 2) ≤ n) hC0 hC101 (hdualu (t + 2) hgt hle)
              rwa [show t + 2 - 1 = t + 1 by omega] at this
          have hdown : ∀ d, d ≤ m - 1 → caBSq st pos (m - 1 - d) ≤ ((100 / 74 : ℝ) ^ d) * (2 : ℝ) ^ (1000 : Nat) := by
            intro d; induction d with
            | zero => intro _; simpa using hlast_le
            | succ d' ihd =>
              intro hd
              have h1 := hstep_all (m - 1 - (d' + 1)) (by omega)
              rw [show m - 1 - (d' + 1) + 1 = m - 1 - d' by omega] at h1
              have h2 := ihd (by omega)
              have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 100 / 74))
              rwa [← mul_assoc, ← pow_succ'] at h3
          have hpow46 : ((100 / 74 : ℝ) ^ (46 : Nat)) ≤ (2 : ℝ) ^ (20 : Nat) := by norm_num
          have hpow_le : ((100 / 74 : ℝ) ^ (m - 1 - (j - pos))) ≤ (2 : ℝ) ^ (20 : Nat) :=
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 100 / 74) (by omega)).trans hpow46
          have hj_eq : caBSq st 0 j = caBSq st pos (j - pos) := by
            unfold caBSq
            have ha : pos + (j - pos) = j := by omega
            have h1 : j + 1 ≤ n := hjn
            simp only [Nat.zero_add, ha, h1, dite_true]
          rw [hj_eq, show j - pos = m - 1 - (m - 1 - (j - pos)) by omega]
          calc caBSq st pos (m - 1 - (m - 1 - (j - pos)))
              ≤ ((100 / 74 : ℝ) ^ (m - 1 - (j - pos))) * (2 : ℝ) ^ (1000 : Nat) := hdown (m - 1 - (j - pos)) (by omega)
            _ ≤ (2 : ℝ) ^ (20 : Nat) * (2 : ℝ) ^ (1000 : Nat) := mul_le_mul_of_nonneg_right hpow_le (by positivity)
            _ = (2 : ℝ) ^ (1020 : Nat) := by rw [← pow_add]
        · -- Outside `[pos, pos + m)`: `D` matches `st0` at `j` and `j + 1`!
          have hca_eq : caBSq st 0 j = caBSq st0 0 j := by
            unfold caBSq
            have h0 : j ≤ pos ∨ pos + m ≤ j := by omega
            have h1 : j + 1 ≤ pos ∨ pos + m ≤ j + 1 := by omega
            have hj1 : j + 1 ≤ n := hjn
            simp only [Nat.zero_add, hj1, dite_true, hDu ⟨j, by omega⟩ h0, hDu ⟨j + 1, by omega⟩ h1]
          rw [hca_eq]
          exact (hceil0 j hjn).trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide))
      have hfloor_u : ∀ t < rCur, ((2 : ℝ) ^ (245 : Nat))⁻¹ ≤ caBSq st pos t := by
        have hfirst : ((2 : ℝ) ^ (223 : Nat))⁻¹ ≤ caBSq st pos 0 := by
          have h1 := w14_block_first_gs_ge_min_entry hbdryu hbdry_ref (by omega : 1 ≤ s_ref) hpos_sref
            hspan_ref_st.1
            (fun row hrow => by
              by_cases hrp : row.val < pos
              · refine ⟨fun idx => if idx.val = row.val then 1 else 0, fun col => ?_⟩
                rw [hspan_ref_st.1 row hrp, Finset.sum_eq_single ⟨row.val, hrow⟩]
                · simp
                · intro idx _ hne; have hne' : idx.val ≠ row.val := fun h => hne (Fin.ext h)
                  simp [hne']
                · intro h; exact absurd (Finset.mem_univ _) h
              · exact hspan_ref_st.2 row (by omega) hrow)
            hfloor_ref
          simpa only [caBSq, Nat.zero_add, Nat.add_zero] using h1
        have hup : ∀ t < rCur, ((74 / 100 : ℝ) ^ t) * ((2 : ℝ) ^ (223 : Nat))⁻¹ ≤ caBSq st pos t := by
          intro t; induction t with
          | zero => intro _; simpa using hfirst
          | succ t' iht =>
            intro ht
            have h1 := hlllu t' ht
            have h2 := iht (by omega)
            have h3 : (74 / 100 : ℝ) * caBSq st pos t' ≤ caBSq st pos (t' + 1) := by linarith
            have h4 := (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 74 / 100)).trans h3
            rwa [← mul_assoc, ← pow_succ'] at h4
        intro t ht
        have hpow46 : ((2 : ℝ) ^ (22 : Nat))⁻¹ ≤ (74 / 100 : ℝ) ^ (46 : Nat) := by norm_num
        have hpow_ge : ((2 : ℝ) ^ (22 : Nat))⁻¹ ≤ (74 / 100 : ℝ) ^ t :=
          hpow46.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : t ≤ 46))
        calc ((2 : ℝ) ^ (245 : Nat))⁻¹
            = ((2 : ℝ) ^ (22 : Nat))⁻¹ * ((2 : ℝ) ^ (223 : Nat))⁻¹ := by
              rw [← mul_inv, ← pow_add]
          _ ≤ ((74 / 100 : ℝ) ^ t) * ((2 : ℝ) ^ (223 : Nat))⁻¹ :=
              mul_le_mul_of_nonneg_right hpow_ge (by positivity)
          _ ≤ caBSq st pos t := hup t ht
      -- Execute `w14_dual_svp_modeB_at(pos, rCur)` (`8 → 9`)!
      have hu5_ce : W6CEValid u5 heap1 cfg1.beta := fun r hr1 hr2 => by
        unfold w6CEAddr w6Addr
        have hoff : W6_CE_OFF + r * 8 + 8 ≤ W6_EXTRA_BYTES := by
          have := w6_extra_bytes_val; omega
        have h1 := hmu5 _ (hlt64_ctrl _ hoff) (by omega)
        unfold rdW at h1
        exact h1.trans (hceu r hr1 hr2)
      obtain ⟨u6, stSvp, cySvp, vals1, st1, cSvp, hp6, hx28_6, hx29_6, hx30_6, hreal1, hview1, hbdry1, hconst1, hred1,
              hD1, hgd1, hlat1, hspan1, hfull1, hslots1, hext1, hstSvp, hcySvp⟩ :=
        w14_dual_svp_modeB_at hw hkp hp hn hrCur_ge2 (by omega) (by omega) hbMax (by omega) hcMono
          (fun k' hk2 hk' => hChild k' hk2 (by omega))
          hslTramp hslNest hslUnpkR hslPackR hslSvp hslLib hslEucl hp5 hx1_5
          (hkz_pc_align (base + 8 + 1) (by omega))
          ((hr5 .x28 (by decide)).trans ((hr4 .x28).trans ((hr3 .x28).trans ((hr2' .x28 (by decide)).trans ((hr1' .x28 (by decide)).trans hx28u)))))
          ((hr5 .x29 (by decide)).trans ((hr4 .x29).trans ((hr3 .x29).trans ((hr2' .x29 (by decide)).trans ((hr1' .x29 (by decide)).trans hx29u)))))
          ((hu5_slot 2 (by decide)).trans hslot2u)
          (by have h := hmu5 _ (hlt64_ctrl 48 (by decide)) (by omega); unfold rdW at h; rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_N; exact h.trans hctrlNu)
          (by have h := hmu5 _ (hlt64_ctrl 320 (by decide)) (by omega); unfold rdW at h; rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_DP_A; exact h.trans hposAu)
          (by rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_DP_Q; change rdW u5 (heap1 + W6_BASE_OFF + 328) = _; rw [show rdW u5 _ = rdW u4 _ by unfold rdW MachineState.getMem; rw [hm5], show heap1 + W6_BASE_OFF + 328 = heap1 + W6_BASE_OFF + 328 + 8 * 0 by omega, hwu4, hr3 .x6, hx6_u2])
          hu5_real hviewu hbdryu hconstu hu5_ce
          (by simpa only [show max 2 (r'' + 1 + 1) = r'' + 2 by omega] using hredu)
          hceil_u hfloor_u hlllu
      have hdual1 : ∀ r0 (hrc0 : rCur ≤ r0) (hrm0' : r0 ≤ m), ∀ y : Fin r0 → ℤ, (∃ w : Fin r0, y w ≠ 0) →
          (caBSq st1 pos (r0 - 1))⁻¹ ≤ C * ‖action ((hostBlockR st1 pos r0 (by omega))⁻¹)ᵀ (intCoords y)‖ ^ 2 := by
        intro r0 hr0 hrm0
        by_cases heq : r0 = rCur
        · subst heq; exact hfull1
        · exact w14_dual_svp_preserved_by_prefix_span hbdryu hbdry1 (by omega) (by omega)
            (by simpa only [Nat.add_sub_cancel_left] using hspan1 (pos + r0) (by omega) (by omega))
            (hD1 ⟨pos + r0 - 1, by omega⟩ (Or.inr (by dsimp; omega)))
            (hD1 ⟨pos + r0, by omega⟩ (Or.inr (by dsimp; omega)))
            hC0 (hdualu r0 (by omega) hrm0)
      have hu6_ctrl : ∀ off, (off < W6_LOGD_OFF ∨ (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) → off % 8 = 0 →
          off ≠ 0 → off ≠ 8 → off ≠ 16 → off ≠ 296 → off ≠ 304 → off ≠ 328 → off ≠ 336 → off ≠ 344 →
          rdW u6 (heap1 + W6_BASE_OFF + off) = rdW u (heap1 + W6_BASE_OFF + off) := fun off hcore hal h0 h8 h16 h296 h304 h328 h336 h344 => by
        have h1 := hext1 off hcore hal (by
          intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
            simp only [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_DP_SSTART, CTRL_DP_SVP_RA, CTRL_DP_KP, CTRL_DP_SR_I] <;> omega)
        have haddr : w6Addr heap1 off = BitVec.ofNat 64 (heap1 + W6_BASE_OFF + off) := by unfold w6Addr; rfl
        rw [haddr] at h1; unfold rdW; rw [h1]
        exact hmu5 _ (hlt64_ctrl off (hcore_ext off hcore)) (by omega)
      -- Dispatch `9..15 → 16` (`rCur < 3` skips `fn_local_lll`; `3 ≤ rCur` runs `fn_local_lll(pos, pos + rCur - 1)`)!
      obtain ⟨u7, r9, hp7, hm7, hx6_7, hr7⟩ := step_ld_buf_ex (regions := regs1) (hf0 9 (by decide) u6 (by rw [hp6]; try (congr 1 <;> omega)))
        hp6 (hkz_ctrl_buf hw hkp hp 272 (by decide) (by decide) false) (i := 0) (by decide)
        (by rw [hx28_6, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
      obtain ⟨u8, r10, hp8, hm8, hx5_8, hr8⟩ := step_li12_ex (regions := regs1) (hf0 10 (by decide) u7 (by rw [hp7]; try (congr 1 <;> omega)))
        hp7 (by decide)
      have hmu8 : u8.mem = u6.mem := hm8.trans hm7
      have hx6_u8 : u8.getReg .x6 = BitVec.ofNat 64 rCur := by
        rw [hr8 .x6 (by decide), hx6_7, Nat.mul_zero, Nat.add_zero,
            hu6_ctrl 272 (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hctrlRu]
      have hx5_u8 : u8.getReg .x5 = BitVec.ofNat 64 3 := by rw [hx5_8, (show signExtend12 (3 : BitVec 12) = BitVec.ofNat 64 3 by decide)]
      have hmid : ∃ u16 stM cyM vals2 st2,
          Cps (w6Image cfg1) (some regs1) u8 u16 stM cyM ∧
          u16.pc = pcAt (base + 16) ∧
          u16.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
          u16.getReg .x29 = BitVec.ofNat 64 heap1 ∧
          u16.getReg .x30 = BitVec.ofNat 64 n ∧
          Realizes u16 heap1 vals2 ∧
          Controller64.NativeView (project vals2) st2 ∧
          TargetBounds.Boundary st2 ∧
          CellLovasz64.Constants vals2 ∧
          PrefixSizeReduced st2.b (pos + max 2 (r'' + 1)) ∧
          (∀ t, t + 1 < r'' + 1 → caBSq st2 pos t ≤ (100 / 74 : ℝ) * caBSq st2 pos (t + 1)) ∧
          (∀ j : Fin (n + 1), (j.val ≤ pos ∨ pos + m ≤ j.val) → D st2 j = D st0 j) ∧
          Hex.GramSchmidt.Int.gramDet st2.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
          (∀ v, Hex.Matrix.memLattice st2.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
          (∀ bound (hb1 : pos + m ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0.b st2.b pos (bound - pos) (by omega)) ∧
          (∀ r0 (hrc0 : r'' + 1 < r0) (hrm0' : r0 ≤ m), ∀ y : Fin r0 → ℤ, (∃ w : Fin r0, y w ≠ 0) →
            (caBSq st2 pos (r0 - 1))⁻¹ ≤ C * ‖action ((hostBlockR st2 pos r0 (by omega))⁻¹)ᵀ (intCoords y)‖ ^ 2) ∧
          (∀ slot ∈ ([0, 1, 2] : List Nat), u16.getMem (slotAddress heap1 slot) = u6.getMem (slotAddress heap1 slot)) ∧
          W6ExtraPreservedExcept heap1 u6 u16 [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0, CTRL_TMP1, CTRL_TMP2, CTRL_RA_SAVE] ∧
          stM ≤ localLLLBudget + 6 ∧ cyM ≤ localLLLBudget + 6 := by
        by_cases hr3' : rCur < 3
        · have hr0 : r'' = 0 := by omega
          have hlt_s : (u8.getReg .x6).toInt < (u8.getReg .x5).toInt := by
            rw [hx6_u8, hx5_u8, bv64_toInt_small, bv64_toInt_small]
            all_goals omega
          obtain ⟨u16, r11, hp16, hm16, hr16⟩ := step_blt_taken_ex (regions := regs1) (hf0 11 (by decide) u8 (by rw [hp8]; try (congr 1 <;> omega)))
            hp8 hlt_s (hkz_pcAt_br base (s := 11) (d := 16) hb40 (by decide) (by decide))
          have hmeq : u16.mem = u6.mem := hm16.trans hmu8
          exact ⟨u16, 1, 1, vals1, st1, guardedRuns_to_cps r11, hp16,
            (hr16 .x28).trans ((hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans hx28_6)),
            (hr16 .x29).trans ((hr8 .x29 (by decide)).trans ((hr7 .x29 (by decide)).trans hx29_6)),
            (hr16 .x30).trans ((hr8 .x30 (by decide)).trans ((hr7 .x30 (by decide)).trans hx30_6)),
            realizes_of_memory hreal1 hmeq, hview1, hbdry1, hconst1,
            by simpa only [show max 2 (r'' + 1) = rCur by omega] using hred1,
            fun t ht => by omega,
            fun j hj => (hD1 j (by rcases hj with h | h; exact Or.inl h; exact Or.inr (by omega))).trans (hDu j hj),
            hgd1.trans hgdu, fun v => (hlat1 v).trans (hlatu v),
            fun bound hb1 hb2 => (hspanu bound hb1 hb2).trans (hspan1 bound (by omega) hb2),
            fun r0 hr0 hrm0 => hdual1 r0 (by omega) hrm0,
            fun _ _ => by unfold MachineState.getMem; rw [hmeq],
            fun _ _ _ _ => by unfold MachineState.getMem; rw [hmeq], by omega, by omega⟩
        · have hge_s : (u8.getReg .x5).toInt ≤ (u8.getReg .x6).toInt := by
            rw [hx6_u8, hx5_u8, bv64_toInt_small, bv64_toInt_small]
            all_goals omega
          obtain ⟨u9, r11, hp9, hm9, hr9⟩ := step_blt_nt_ex (regions := regs1) (hf0 11 (by decide) u8 (by rw [hp8]; try (congr 1 <;> omega)))
            hp8 hge_s
          obtain ⟨u10, r12, hp10, hm10, hx10_10, hr10⟩ := step_ld_buf_ex (regions := regs1) (hf0 12 (by decide) u9 (by rw [hp9]; try (congr 1 <;> omega)))
            hp9 (hkz_ctrl_buf hw hkp hp 320 (by decide) (by decide) false) (i := 0) (by decide)
            (by rw [hr9 .x28, hr8 .x28 (by decide), hr7 .x28 (by decide), hx28_6, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
          obtain ⟨u11, r13, hp11, hm11, hx11_11, hr11⟩ := step_add_ex (regions := regs1) (hf0 13 (by decide) u10 (by rw [hp10]; try (congr 1 <;> omega)))
            hp10 (by decide)
          obtain ⟨u12, r14, hp12, hm12, hx11_12, hr12⟩ := step_addi_ex (regions := regs1) (hf0 14 (by decide) u11 (by rw [hp11]; try (congr 1 <;> omega)))
            hp11 (by decide)
          have hf15 : fetch (w6Image cfg1) u12 = some (w14JalAbs .x1 (w14EntryBase cfg1 + 3396) LBL_fn_local_lll) := by
            have h := fetch_of_slice hslHkz (k := 15) (by rw [w14DualHkzCode_length]; decide) (by rw [hp12]; try (congr 1 <;> omega))
            rwa [hkz_15_eq (w14EntryBase cfg1)] at h
          have hu12_pc : u12.pc = pcAt (w14EntryBase cfg1 + 3396) := by
            rw [hp12]; congr 1 <;> (unfold base w14OffDualHkz; omega)
          obtain ⟨u13, r15, hp13, hm13, hx1_13, hr13⟩ := step_jal_ex (regions := regs1) hf15 hu12_pc
            (w14JalAbs_target (w14EntryBase cfg1 + 3396) LBL_fn_local_lll (by have := hw.hs1.entry_lt_2p20; omega) (by unfold LBL_fn_local_lll; decide)) (by decide)
          have hmu13 : u13.mem = u6.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans hmu8))))
          have hret16 : pcAt (w14EntryBase cfg1 + 3396 + 1) = pcAt (base + 16) := by
            congr 1 <;> (unfold base w14OffDualHkz; omega)
          have hx10_u13 : u13.getReg .x10 = BitVec.ofNat 64 pos := by
            rw [hr13 .x10 (by decide), hr12 .x10 (by decide), hr11 .x10 (by decide), hx10_10, Nat.mul_zero, Nat.add_zero,
                show rdW u9 _ = rdW u6 _ by unfold rdW MachineState.getMem; rw [hm9, hmu8],
                hu6_ctrl 320 (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hposAu]
          have hx11_u13 : u13.getReg .x11 = BitVec.ofNat 64 (pos + (r'' + 1)) := by
            rw [hr13 .x11 (by decide), hx11_12, hx11_11, hx10_10, hr10 .x6 (by decide), hr9 .x6, hx6_u8,
                Nat.mul_zero, Nat.add_zero,
                show rdW u9 _ = rdW u6 _ by unfold rdW MachineState.getMem; rw [hm9, hmu8],
                hu6_ctrl 320 (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hposAu,
                bv64_add, bv64_add_neg1]
            all_goals first | omega | (congr 1 <;> omega)
          obtain ⟨u16, stLll, cyLll, vals2, st2, cLll, hp16, hx28_16, hx29_16, hx30_16, hreal2, hview2, hbdry2, hconst2, hred2,
                  hlov2, _, hD2, hgd2, hlat2, hspan2, hslots2, hext2, hstLll, hcyLll⟩ :=
            w6_local_lll_span_at hw.hs1 hkp hp n pos (pos + (r'' + 1)) vals1 st1 u13 (pcAt (base + 16)) hp13
              (by rw [hx1_13, hret16]) (hkz_pc_even (base + 16) (by omega))
              hx10_u13 hx11_u13
              ((hr13 .x28 (by decide)).trans ((hr12 .x28 (by decide)).trans ((hr11 .x28 (by decide)).trans ((hr10 .x28 (by decide)).trans ((hr9 .x28).trans ((hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans hx28_6)))))))
              ((hr13 .x29 (by decide)).trans ((hr12 .x29 (by decide)).trans ((hr11 .x29 (by decide)).trans ((hr10 .x29 (by decide)).trans ((hr9 .x29).trans ((hr8 .x29 (by decide)).trans ((hr7 .x29 (by decide)).trans hx29_6)))))))
              (by omega) (by omega) hn
              (by unfold MachineState.getMem; rw [hmu13]; exact (hslots1 2 (by simp)).trans ((hu5_slot 2 (by decide)).trans hslot2u))
              (realizes_of_memory hreal1 hmu13) hview1 hbdry1 hconst1
              (fun i j hin hi hji => hred1 i j (by omega) (by omega) hji)
          refine ⟨u16, 5 + stLll, 5 + cyLll, vals2, st2,
            (guardedRuns_to_cps ((((r11.thenDo r12).thenDo r13).thenDo r14).thenDo r15)).trans cLll,
            hp16, hx28_16, hx29_16,
            hx30_16.trans ((hr13 .x30 (by decide)).trans ((hr12 .x30 (by decide)).trans ((hr11 .x30 (by decide)).trans ((hr10 .x30 (by decide)).trans ((hr9 .x30).trans ((hr8 .x30 (by decide)).trans ((hr7 .x30 (by decide)).trans hx30_6))))))),
            hreal2, hview2, hbdry2, hconst2,
            by simpa only [show max 2 (r'' + 1) = r'' + 1 by omega] using hred2,
            fun t ht => w14_lovasz_to_caBSq_ratio hbdry2 (by omega)
              (fun i j hin hi hji => hred2 i j (by omega) (by omega) hji)
              (hlov2 (pos + t + 1) (by omega) (by omega) (by omega)),
            fun j hj => (hD2 j (by rcases hj with h | h; exact Or.inl h; exact Or.inr (by omega))).trans
              ((hD1 j (by rcases hj with h | h; exact Or.inl h; exact Or.inr (by omega))).trans (hDu j hj)),
            hgd2.trans (hgd1.trans hgdu), fun v => (hlat2 v).trans ((hlat1 v).trans (hlatu v)),
            fun bound hb1 hb2 => ((hspanu bound hb1 hb2).trans (hspan1 bound (by omega) hb2)).trans (hspan2 bound (by omega) hb2),
            fun r0 hr0 hrm0 => w14_dual_svp_preserved_by_prefix_span hbdry1 hbdry2 (by omega) (by omega)
              (by simpa only [Nat.add_sub_cancel_left] using hspan2 (pos + r0) (by omega) (by omega))
              (hD2 ⟨pos + r0 - 1, by omega⟩ (Or.inr (by dsimp; omega)))
              (hD2 ⟨pos + r0, by omega⟩ (Or.inr (by dsimp; omega)))
              hC0 (hdual1 r0 (by omega) hrm0),
            fun sl hsl => (hslots2 sl hsl).trans (by unfold MachineState.getMem; rw [hmu13]),
            fun off hoff hal hnc => (hext2 off hoff hal hnc).trans (by unfold MachineState.getMem; rw [hmu13]),
            by omega, by omega⟩
      obtain ⟨u16, stM, cyM, vals2, st2, cMid, hp16, hx28_16, hx29_16, hx30_16, hreal2, hview2, hbdry2, hconst2, hred2,
              hlll2, hD2, hgd2, hlat2, hspan2, hdual2, hslots2, hext2, hstM, hcyM⟩ := hmid
      -- `r_dec` (`16..19 → 4`): decrement `CTRL_DP_R` from `r'' + 2` to `r'' + 1` and jump to `base + 4`!
      have hu16_ctrl : ∀ off, (off < W6_LOGD_OFF ∨ (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) → off % 8 = 0 →
          off ≠ 0 → off ≠ 8 → off ≠ 16 → off ≠ 120 → off ≠ 128 → off ≠ 136 → off ≠ 176 →
          off ≠ 296 → off ≠ 304 → off ≠ 328 → off ≠ 336 → off ≠ 344 →
          rdW u16 (heap1 + W6_BASE_OFF + off) = rdW u (heap1 + W6_BASE_OFF + off) :=
        fun off hcore hal h0 h8 h16 h120 h128 h136 h176 h296 h304 h328 h336 h344 => by
          have h1 := hext2 off (hcore_ext off hcore) hal (by
            intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
              simp only [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0, CTRL_TMP1, CTRL_TMP2, CTRL_RA_SAVE] <;> omega)
          have haddr : w6Addr heap1 off = BitVec.ofNat 64 (heap1 + W6_BASE_OFF + off) := by unfold w6Addr; rfl
          rw [haddr] at h1; unfold rdW; rw [h1]
          exact hu6_ctrl off hcore hal h0 h8 h16 h296 h304 h328 h336 h344
      obtain ⟨v1, rv1, hpv1, hmv1, hx6_v1, hrv1⟩ := step_ld_buf_ex (regions := regs1) (hf1 16 (by decide) (by decide) u16 (by rw [hp16]; try (congr 1 <;> omega))) hp16
        (hkz_ctrl_buf hw hkp hp 272 (by decide) (by decide) false) (i := 0) (by decide)
        (by rw [hx28_16, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
      obtain ⟨v2, rv2, hpv2, hmv2, hx6_v2, hrv2⟩ := step_addi_ex (regions := regs1) (hf1 17 (by decide) (by decide) v1 (by rw [hpv1]; try (congr 1 <;> omega)))
        hpv1 (by decide)
      obtain ⟨v3, rv3, hpv3, hwv3, hfv3, hrv3⟩ := step_sd_buf_ex (regions := regs1) (hf1 18 (by decide) (by decide) v2 (by rw [hpv2]; try (congr 1 <;> omega)))
        hpv2 (hkz_ctrl_buf hw hkp hp 272 (by decide) (by decide) true) (i := 0) (by decide)
        (by rw [hrv2 .x28 (by decide), hrv1 .x28 (by decide), hx28_16, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
      obtain ⟨v4, rv4, hpv4, hmv4, hrv4⟩ := step_j_ex (regions := regs1) (hf1 19 (by decide) (by decide) v3 (by rw [hpv3]; try (congr 1 <;> omega)))
        hpv3 (hkz_pcAt_jal base (s := 19) (d := 4) hb40 (by decide) (by decide))
      have hmv4_u16 : ∀ a, a < 2 ^ 64 → a ≠ heap1 + W6_BASE_OFF + 272 → rdW v4 a = rdW u16 a := fun a ha hne => by
        rw [show rdW v4 a = rdW v3 a by unfold rdW MachineState.getMem; rw [hmv4],
            hfv3 a ha (by simpa only [Nat.mul_zero, Nat.add_zero] using hne)]
        unfold rdW MachineState.getMem; rw [hmv2, hmv1]
      have hreal_v4 : Realizes v4 heap1 vals2 := by
        intro cell hpl; have hhold := hreal2 cell hpl
        have hfr : CellHeap64.Frame u16 v4 heap1 cell := fun idx hidx => by
          have hlt : (cell.wordAddress heap1 idx).toNat < heap1 + CellLayout64.scratchBytes := hkz_wordAddress_lt hpl hidx (hw.hs1.layout_facts hkp hp).2.2.2.2
          have h1 := hmv4_u16 _ (cell.wordAddress heap1 idx).isLt (by unfold W6_BASE_OFF; omega)
          unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
        exact ⟨CellHeap64.Frame.valid hfr hhold.1, (CellHeap64.Frame.value hfr hhold.1).trans hhold.2⟩
      have hv4_R : rdW v4 (heap1 + W6_BASE_OFF + 272) = BitVec.ofNat 64 (r'' + 1) := by
        rw [show rdW v4 _ = rdW v3 _ by unfold rdW MachineState.getMem; rw [hmv4],
            show heap1 + W6_BASE_OFF + 272 = heap1 + W6_BASE_OFF + 272 + 8 * 0 by omega, hwv3, hx6_v2, hx6_v1,
            Nat.mul_zero, Nat.add_zero,
            hu16_ctrl 272 (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hctrlRu, bv64_add_neg1]
        all_goals first | rfl | omega
      have hv4_slot : ∀ sl ∈ ([0, 1, 2] : List Nat), v4.getMem (slotAddress heap1 sl) = u.getMem (slotAddress heap1 sl) := fun sl hsl => by
        have hsl64 : sl < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; omega
        have hne : (slotAddress heap1 sl).toNat ≠ heap1 + W6_BASE_OFF + 272 := by
          have h := w6CtrlAddr_ne_slot (heap := heap1) (idx := CTRL_DP_R) (slot := sl) (by decide) hsl64 (hw.hs1.layout_facts hkp hp).2.2.2.1
          intro heq; apply h; apply BitVec.eq_of_toNat_eq; rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_DP_R
          rw [bv64_toNat_eq (hlt64_ctrl 272 (by decide))]; exact heq.symm
        have h1 := hmv4_u16 _ (slotAddress heap1 sl).isLt hne; unfold rdW at h1; rw [BitVec.ofNat_toNat] at h1
        exact h1.trans ((hslots2 sl hsl).trans ((hslots1 sl hsl).trans (hu5_slot sl hsl64)))
      have hv4_ce : W6CEValid v4 heap1 cfg1.beta := fun r hr1 hr2 => by
        unfold w6CEAddr w6Addr
        have hcore : W6_CE_OFF + r * 8 < W6_LOGD_OFF ∨ (W6_CE_OFF ≤ W6_CE_OFF + r * 8 ∧ W6_CE_OFF + r * 8 < W6_B_OFF) :=
          Or.inr ⟨by omega, by omega⟩
        have h1 := hmv4_u16 _ (hlt64_ctrl _ (hcore_ext _ hcore)) (by omega)
        have h2 := hu16_ctrl (W6_CE_OFF + r * 8) hcore (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        unfold rdW at h1 h2
        exact (h1.trans h2).trans (hceu r hr1 hr2)
      obtain ⟨sf, stRest, cyRest, valsOut, stOut, cRest, hpf, hx28_f, hx29_f, hx30_f, hslot2_f, hret_f, hposA_f, hctrlM_f,
              hreal_f, hview_f, hbdry_f, hconst_f, hred_f, hD_f, hgd_f, hlat_f, hspan_f, hdual_f, hslots_f, hext_f, hstR, hcyR⟩ :=
        ih (by omega) (by omega) vals2 st2 v4 hpv4
          ((hrv4 .x28).trans ((hrv3 .x28).trans ((hrv2 .x28 (by decide)).trans ((hrv1 .x28 (by decide)).trans hx28_16))))
          ((hrv4 .x29).trans ((hrv3 .x29).trans ((hrv2 .x29 (by decide)).trans ((hrv1 .x29 (by decide)).trans hx29_16))))
          (fun _ => (hrv4 .x30).trans ((hrv3 .x30).trans ((hrv2 .x30 (by decide)).trans ((hrv1 .x30 (by decide)).trans hx30_16))))
          ((hv4_slot 2 (by simp)).trans hslot2u)
          (by rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_N; change rdW v4 (heap1 + W6_BASE_OFF + 48) = _; rw [hmv4_u16 _ (hlt64_ctrl 48 (by decide)) (by omega), hu16_ctrl 48 (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hctrlNu)
          (by rw [hmv4_u16 _ (hlt64_ctrl 312 (by decide)) (by omega), hu16_ctrl 312 (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hretu])
          (by rw [hmv4_u16 _ (hlt64_ctrl 320 (by decide)) (by omega), hu16_ctrl 320 (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hposAu])
          (by rw [hmv4_u16 _ (hlt64_ctrl 264 (by decide)) (by omega), hu16_ctrl 264 (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hctrlMu])
          hv4_R hreal_v4 hview2 hbdry2 hconst2 hv4_ce hred2 hlll2 hD2 hgd2 hlat2 hspan2 hdual2
      have cPre := guardedRuns_to_cps ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5)
      have cMidPre := guardedRuns_to_cps (r9.thenDo r10)
      have cDec := guardedRuns_to_cps (((rv1.thenDo rv2).thenDo rv3).thenDo rv4)
      have cTot := (((cPre.trans cSvp).trans cMidPre).trans cMid).trans (cDec.trans cRest)
      have hmulc : (r'' + 1 + 1 - 1) * (w14DualSvpBudget cBound cfg1.beta + localLLLBudget + 30) = (r'' + 1 - 1) * (w14DualSvpBudget cBound cfg1.beta + localLLLBudget + 30) + (w14DualSvpBudget cBound cfg1.beta + localLLLBudget + 30) := by
        rw [show r'' + 1 + 1 - 1 = (r'' + 1 - 1) + 1 by omega]; exact Nat.succ_mul _ _
      refine ⟨sf, 5 + stSvp + 2 + stM + (4 + stRest), 5 + cySvp + 2 + cyM + (4 + cyRest), valsOut, stOut, cTot,
        hpf, hx28_f, hx29_f, hx30_f, hslot2_f, hret_f, hposA_f, hctrlM_f,
        hreal_f, hview_f, hbdry_f, hconst_f, hred_f, hD_f, hgd_f, hlat_f, hspan_f, hdual_f,
        fun sl hsl => (hslots_f sl hsl).trans (hv4_slot sl hsl),
        fun off hcore hal hnc => by
          rw [hext_f off hcore hal hnc]
          have hne272 : off ≠ 272 := by have := hnc CTRL_DP_R (by simp); unfold CTRL_DP_R at this; omega
          have h1 := hmv4_u16 _ (hlt64_ctrl off (hcore_ext off hcore)) (by omega)
          have h2 := hu16_ctrl off hcore hal
            (by have := hnc CTRL_MODE (by simp); unfold CTRL_MODE at this; omega)
            (by have := hnc CTRL_RET_PC (by simp); unfold CTRL_RET_PC at this; omega)
            (by have := hnc CTRL_LOVASZ_RES (by simp); unfold CTRL_LOVASZ_RES at this; omega)
            (by have := hnc CTRL_TMP0 (by simp); unfold CTRL_TMP0 at this; omega)
            (by have := hnc CTRL_TMP1 (by simp); unfold CTRL_TMP1 at this; omega)
            (by have := hnc CTRL_TMP2 (by simp); unfold CTRL_TMP2 at this; omega)
            (by have := hnc CTRL_RA_SAVE (by simp); unfold CTRL_RA_SAVE at this; omega)
            (by have := hnc CTRL_DP_SSTART (by simp); unfold CTRL_DP_SSTART at this; omega)
            (by have := hnc CTRL_DP_SVP_RA (by simp); unfold CTRL_DP_SVP_RA at this; omega)
            (by have := hnc CTRL_DP_Q (by simp); unfold CTRL_DP_Q at this; omega)
            (by have := hnc CTRL_DP_KP (by simp); unfold CTRL_DP_KP at this; omega)
            (by have := hnc CTRL_DP_SR_I (by simp); unfold CTRL_DP_SR_I at this; omega)
          have h3 := h1.trans h2; unfold rdW at h3; exact h3,
        by omega, by omega⟩

/-- **Master End-to-End Execution Theorem for `fn_dual_hkz(x10 = pos, x11 = m)` (`0..34 → retPC`):**
Loops `r = m` down to `2`, running `fn_dual_svp_modeB(pos, r)` + (for `r ≥ 3`)
`fn_local_lll(pos, pos + r - 1)`, then runs post-loop `sr_loop` (`pos + 2 .. pos + m - 1`).
Maintains the no-compounding GS ceiling (`≤ 2^{990} ≤ 2^{1000}`) and floor (`≥ 2^{-245}`)
against a fixed block reference basis `st_ref` (`caBSq st_ref 0 j ≤ 2^{971}` and
`2^{-223} ≤ caBSq st_ref pos t`), delivering BOTH `hlov_lo` (`LN_LOVASZ_Q24`) and
`hce_dual_lo` (`lnGbCENat180 k + 4096`) ready for `W14DpHkzHyp`! -/
theorem w14_dual_hkz_at {maxDim S a b p k n pos m s_ref bMax : Nat} {cfg1 : W6Config}
    {cBound : Nat → Nat} {st_ref st0 : Core.State n n} {vals0 : Heap} {s0 : State} {retPC : Word}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hm2 : 2 ≤ m) (hm47 : m ≤ 47) (hmMax : m ≤ bMax) (hbMax : bMax ≤ cfg1.beta)
    (hm_sref : m ≤ s_ref) (hpos_sref : pos + s_ref ≤ n)
    (hcMono : ∀ a b, a ≤ b → b ≤ 47 → cBound a ≤ cBound b)
    (hChild : ∀ k', 2 ≤ k' → k' ≤ m → W6ChildSpec cfg1 maxDim (w14TightS maxDim cfg1 a b) a b p k k' 0 bMax cBound)
    (hslTramp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffTramp) w14TrampCode)
    (hslNest : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEntryLoop) (w14NestedHandlerCode (w14EntryBase cfg1)))
    (hslUnpkR : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffUnpackRows) w14UnpackBlockRowsCode)
    (hslPackR : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffPackRows) w14PackBlockRowsCode)
    (hslSvp : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualSvp) (w14DualSvpModeBCode (w14EntryBase cfg1)))
    (hslHkz : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffDualHkz) (w14DualHkzCode (w14EntryBase cfg1)))
    (hslLib : W14LibSlices (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib))
    (hslEucl : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEuclid) Compressor.Adapters.dualEuclidCode)
    (hpc : s0.pc = pcAt (w14EntryBase cfg1 + w14OffDualHkz))
    (hra : s0.getReg .x1 = retPC) (halign : retPC.toNat % 4 = 0)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 pos)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 m)
    (hx28 : s0.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29 : s0.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hslot2 : s0.getMem (slotAddress (w6Heap cfg1 p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : s0.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hreal : Realizes s0 (w6Heap cfg1 p k a b) vals0)
    (hview : Controller64.NativeView (project vals0) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals0)
    (hce : W6CEValid s0 (w6Heap cfg1 p k a b) cfg1.beta)
    (hred0 : PrefixSizeReduced st0.b (pos + m))
    (hlll0 : ∀ t, t + 1 < m → caBSq st0 pos t ≤ (100 / 74 : ℝ) * caBSq st0 pos (t + 1))
    (hceil0 : ∀ j < n, caBSq st0 0 j ≤ (2 : ℝ) ^ (1000 : Nat))
    (hbdry_ref : TargetBounds.Boundary st_ref)
    (hspan_ref : BlockSubspaceSpan st_ref.b st0.b pos s_ref hpos_sref)
    (hfloor_ref : ∀ t < s_ref, ((2 : ℝ) ^ (223 : Nat))⁻¹ ≤ caBSq st_ref pos t) :
    let heap1 := w6Heap cfg1 p k a b
    let regs1 := w6ExtRegs cfg1 p k S a b
    ∃ sf steps cycles valsOut stOut,
      Cps (w6Image cfg1) (some regs1) s0 sf steps cycles ∧
      sf.pc = retPC ∧
      sf.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      sf.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      sf.getReg .x30 = BitVec.ofNat 64 n ∧
      Realizes sf heap1 valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + m) ∧
      (∀ j : Fin (n + 1), (j.val ≤ pos ∨ pos + m ≤ j.val) → D stOut j = D st0 j) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ bound (hb1 : pos + m ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0.b stOut.b pos (bound - pos) (by omega)) ∧
      (∀ i < m - 1, Real.log (caBSq stOut pos i) - Real.log (caBSq stOut pos (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) ∧
      (∀ j, 2 ≤ j → j ≤ m → ∀ k', 2 ≤ k' → k' ≤ j →
        (∑ u ∈ Finset.Ico (j - k') (j - 1), Real.log (caBSq stOut pos u)) -
          ((k' - 1 : Nat) : ℝ) * Real.log (caBSq stOut pos (j - 1)) ≤
            ((k' : Int) * ((lnGbCENat180 k' : Int) + 4096) : ℝ) / (D24 : ℝ)) ∧
      (∀ slot ∈ ([0, 1, 2] : List Nat), sf.getMem (slotAddress heap1 slot) = s0.getMem (slotAddress heap1 slot)) ∧
      W14ExtraPreservedCore heap1 s0 sf
        [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0, CTRL_TMP1, CTRL_TMP2, CTRL_RA_SAVE,
         CTRL_DP_M, CTRL_DP_R, CTRL_DP_SSTART, CTRL_DP_SVP_RA, CTRL_DP_HKZ_RA, CTRL_DP_A, CTRL_DP_Q,
         CTRL_DP_KP, CTRL_DP_SR_I] ∧
      steps ≤ w14DualHkzBudget cBound cfg1.beta ∧
      cycles ≤ w14DualHkzBudget cBound cfg1.beta := by
  intro heap1 regs1
  have hposm : pos + m ≤ n := by omega
  let base := w14EntryBase cfg1 + w14OffDualHkz
  have hbase : base = w14EntryBase cfg1 + w14OffDualHkz := rfl
  let η : ℝ := (2 : ℝ) ^ (-30 : Int)
  let C : ℝ := ((1 + η) / (1 - η)) ^ 2 * (1 + (1 : ℝ) / 16384)
  have hC0 : 0 ≤ C := by dsimp only [C, η]; norm_num
  have hC101 : C ≤ 101 / 100 := by dsimp only [C, η]; norm_num
  have hb40 : base < 2 ^ 40 := by
    have := hw.hs1.entry_lt_2p20; unfold base w14EntryBase w14OffDualHkz at *; omega
  have hsp_lt := hw.w14_space_lt hkp hp
  have hbeta180 : cfg1.beta ≤ 180 := hw.hs1.cfg_valid.2.2.2.2.2.2.1
  have hlogd_val : W6_LOGD_OFF = 1280 := rfl
  have hce_val : W6_CE_OFF = 9480 := rfl
  have hb_val : W6_B_OFF = 10928 := rfl
  have hcore_ext : ∀ off, (off < W6_LOGD_OFF ∨ (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) → off + 8 ≤ W6_EXTRA_BYTES :=
    fun off hcore => by have := w6_extra_bytes_val; omega
  have hlt64_ctrl : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → heap1 + W6_BASE_OFF + off < 2 ^ 64 := fun off hoff => by
    unfold w6Heap w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF CA_BASE_OFF W6_BASE_OFF at hsp_lt
    unfold heap1 w6Heap W6_BASE_OFF
    rw [hw.hoff0, Nat.add_zero]; omega
  have hf0 : ∀ idx (h : idx < 15) (u : State), u.pc = pcAt (base + idx) →
      fetch (w6Image cfg1) u = some ((w14DualHkzCode 0)[idx]'(by rw [w14DualHkzCode_length]; omega)) :=
    fun idx h u hpu => by
      have h' := fetch_of_slice hslHkz (k := idx) (by rw [w14DualHkzCode_length]; omega) hpu
      rwa [hkz_p0_idx_eq (w14EntryBase cfg1) idx h] at h'
  have hf1 : ∀ idx (h1 : 16 ≤ idx) (h2 : idx < 28) (u : State), u.pc = pcAt (base + idx) →
      fetch (w6Image cfg1) u = some ((w14DualHkzCode 0)[idx]'(by rw [w14DualHkzCode_length]; omega)) :=
    fun idx h1 h2 u hpu => by
      have h' := fetch_of_slice hslHkz (k := idx) (by rw [w14DualHkzCode_length]; omega) hpu
      rwa [hkz_p1_idx_eq (w14EntryBase cfg1) idx h1 h2] at h'
  have hf2 : ∀ idx (h1 : 29 ≤ idx) (h2 : idx < 35) (u : State), u.pc = pcAt (base + idx) →
      fetch (w6Image cfg1) u = some ((w14DualHkzCode 0)[idx]'(by rw [w14DualHkzCode_length]; omega)) :=
    fun idx h1 h2 u hpu => by
      have h' := fetch_of_slice hslHkz (k := idx) (by rw [w14DualHkzCode_length]; omega) hpu
      rwa [hkz_p2_idx_eq (w14EntryBase cfg1) idx h1 h2] at h'
  -- Prologue (`0..3 → 4`): store `HKZ_RA = retPC`, `A = pos`, `M = m`, `R = m`!
  obtain ⟨p1, rp1, hpp1, hwp1, hfp1, hrp1⟩ := step_sd_buf_ex (regions := regs1) (hf0 0 (by decide) s0 (by rw [hpc]; try (congr 1 <;> omega))) hpc
    (hkz_ctrl_buf hw hkp hp 312 (by decide) (by decide) true) (i := 0) (by decide)
    (by rw [hx28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨p2, rp2, hpp2, hwp2, hfp2, hrp2⟩ := step_sd_buf_ex (regions := regs1) (hf0 1 (by decide) p1 (by rw [hpp1]; try (congr 1 <;> omega)))
    hpp1 (hkz_ctrl_buf hw hkp hp 320 (by decide) (by decide) true) (i := 0) (by decide)
    (by rw [hrp1 .x28, hx28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨p3, rp3, hpp3, hwp3, hfp3, hrp3⟩ := step_sd_buf_ex (regions := regs1) (hf0 2 (by decide) p2 (by rw [hpp2]; try (congr 1 <;> omega)))
    hpp2 (hkz_ctrl_buf hw hkp hp 264 (by decide) (by decide) true) (i := 0) (by decide)
    (by rw [hrp2 .x28, hrp1 .x28, hx28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨p4, rp4, hpp4, hwp4, hfp4, hrp4⟩ := step_sd_buf_ex (regions := regs1) (hf0 3 (by decide) p3 (by rw [hpp3]; try (congr 1 <;> omega)))
    hpp3 (hkz_ctrl_buf hw hkp hp 272 (by decide) (by decide) true) (i := 0) (by decide)
    (by rw [hrp3 .x28, hrp2 .x28, hrp1 .x28, hx28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
  have hmp4 : ∀ a, a < 2 ^ 64 →
      a ≠ heap1 + W6_BASE_OFF + 312 → a ≠ heap1 + W6_BASE_OFF + 320 →
      a ≠ heap1 + W6_BASE_OFF + 264 → a ≠ heap1 + W6_BASE_OFF + 272 →
      rdW p4 a = rdW s0 a := fun a ha h1 h2 h3 h4 => by
    rw [hfp4 a ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h4),
        hfp3 a ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h3),
        hfp2 a ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h2),
        hfp1 a ha (by simpa only [Nat.mul_zero, Nat.add_zero] using h1)]
  have hp4_real : Realizes p4 heap1 vals0 := by
    intro cell hpl; have hhold := hreal cell hpl
    have hfr : CellHeap64.Frame s0 p4 heap1 cell := fun idx hidx => by
      have hlt : (cell.wordAddress heap1 idx).toNat < heap1 + CellLayout64.scratchBytes := hkz_wordAddress_lt hpl hidx (hw.hs1.layout_facts hkp hp).2.2.2.2
      have h1 := hmp4 _ (cell.wordAddress heap1 idx).isLt
        (by unfold W6_BASE_OFF; omega) (by unfold W6_BASE_OFF; omega)
        (by unfold W6_BASE_OFF; omega) (by unfold W6_BASE_OFF; omega)
      unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
    exact ⟨CellHeap64.Frame.valid hfr hhold.1, (CellHeap64.Frame.value hfr hhold.1).trans hhold.2⟩
  have hp4_slot : ∀ sl < 64, p4.getMem (slotAddress heap1 sl) = s0.getMem (slotAddress heap1 sl) := fun sl hsl => by
    have h1 := hmp4 (slotAddress heap1 sl).toNat (slotAddress heap1 sl).isLt
      (by have h := w6CtrlAddr_ne_slot (heap := heap1) (idx := CTRL_DP_HKZ_RA) (slot := sl) (by decide) hsl (hw.hs1.layout_facts hkp hp).2.2.2.1
          intro heq; apply h; apply BitVec.eq_of_toNat_eq; rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_DP_HKZ_RA; rw [bv64_toNat_eq (hlt64_ctrl 312 (by decide))]; exact heq.symm)
      (by have h := w6CtrlAddr_ne_slot (heap := heap1) (idx := CTRL_DP_A) (slot := sl) (by decide) hsl (hw.hs1.layout_facts hkp hp).2.2.2.1
          intro heq; apply h; apply BitVec.eq_of_toNat_eq; rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_DP_A; rw [bv64_toNat_eq (hlt64_ctrl 320 (by decide))]; exact heq.symm)
      (by have h := w6CtrlAddr_ne_slot (heap := heap1) (idx := CTRL_DP_M) (slot := sl) (by decide) hsl (hw.hs1.layout_facts hkp hp).2.2.2.1
          intro heq; apply h; apply BitVec.eq_of_toNat_eq; rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_DP_M; rw [bv64_toNat_eq (hlt64_ctrl 264 (by decide))]; exact heq.symm)
      (by have h := w6CtrlAddr_ne_slot (heap := heap1) (idx := CTRL_DP_R) (slot := sl) (by decide) hsl (hw.hs1.layout_facts hkp hp).2.2.2.1
          intro heq; apply h; apply BitVec.eq_of_toNat_eq; rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_DP_R; rw [bv64_toNat_eq (hlt64_ctrl 272 (by decide))]; exact heq.symm)
    unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
  -- Main downward induction `r = m` down to `1` at `pc = base + 4` (proved in `w14HF_loop`):
  have hloop : ∀ (r : Nat), 1 ≤ r → r ≤ m →
      ∀ (vals : Heap) (st : Core.State n n) (u : State),
        u.pc = pcAt (base + 4) →
        u.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) →
        u.getReg .x29 = BitVec.ofNat 64 heap1 →
        (r = 1 → u.getReg .x30 = BitVec.ofNat 64 n) →
        u.getMem (slotAddress heap1 2) = BitVec.ofNat 64 n →
        u.getMem (w6CtrlAddr heap1 CTRL_N) = BitVec.ofNat 64 n →
        rdW u (heap1 + W6_BASE_OFF + 312) = retPC →
        rdW u (heap1 + W6_BASE_OFF + 320) = BitVec.ofNat 64 pos →
        rdW u (heap1 + W6_BASE_OFF + 264) = BitVec.ofNat 64 m →
        rdW u (heap1 + W6_BASE_OFF + 272) = BitVec.ofNat 64 r →
        Realizes u heap1 vals →
        Controller64.NativeView (project vals) st →
        TargetBounds.Boundary st →
        CellLovasz64.Constants vals →
        W6CEValid u heap1 cfg1.beta →
        PrefixSizeReduced st.b (pos + max 2 r) →
        (∀ t, t + 1 < r → caBSq st pos t ≤ (100 / 74 : ℝ) * caBSq st pos (t + 1)) →
        (∀ j : Fin (n + 1), (j.val ≤ pos ∨ pos + m ≤ j.val) → D st j = D st0 j) →
        Hex.GramSchmidt.Int.gramDet st.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl →
        (∀ v, Hex.Matrix.memLattice st.b v ↔ Hex.Matrix.memLattice st0.b v) →
        (∀ bound (hb1 : pos + m ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0.b st.b pos (bound - pos) (by omega)) →
        (∀ r' (hrr : r < r') (hrm : r' ≤ m), ∀ y : Fin r' → ℤ, (∃ w : Fin r', y w ≠ 0) →
          (caBSq st pos (r' - 1))⁻¹ ≤ C * ‖action ((hostBlockR st pos r' (by omega))⁻¹)ᵀ (intCoords y)‖ ^ 2) →
        ∃ sf stL cyL valsOut stOut,
          Cps (w6Image cfg1) (some regs1) u sf stL cyL ∧
          sf.pc = pcAt (base + 20) ∧
          sf.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
          sf.getReg .x29 = BitVec.ofNat 64 heap1 ∧
          sf.getReg .x30 = BitVec.ofNat 64 n ∧
          sf.getMem (slotAddress heap1 2) = BitVec.ofNat 64 n ∧
          rdW sf (heap1 + W6_BASE_OFF + 312) = retPC ∧
          rdW sf (heap1 + W6_BASE_OFF + 320) = BitVec.ofNat 64 pos ∧
          rdW sf (heap1 + W6_BASE_OFF + 264) = BitVec.ofNat 64 m ∧
          Realizes sf heap1 valsOut ∧
          Controller64.NativeView (project valsOut) stOut ∧
          TargetBounds.Boundary stOut ∧
          CellLovasz64.Constants valsOut ∧
          PrefixSizeReduced stOut.b (pos + 2) ∧
          (∀ j : Fin (n + 1), (j.val ≤ pos ∨ pos + m ≤ j.val) → D stOut j = D st0 j) ∧
          Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
          (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
          (∀ bound (hb1 : pos + m ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0.b stOut.b pos (bound - pos) (by omega)) ∧
          (∀ r' (hr2 : 2 ≤ r') (hrm : r' ≤ m), ∀ y : Fin r' → ℤ, (∃ w : Fin r', y w ≠ 0) →
            (caBSq stOut pos (r' - 1))⁻¹ ≤ C * ‖action ((hostBlockR stOut pos r' (by omega))⁻¹)ᵀ (intCoords y)‖ ^ 2) ∧
          (∀ slot ∈ ([0, 1, 2] : List Nat), sf.getMem (slotAddress heap1 slot) = u.getMem (slotAddress heap1 slot)) ∧
          W14ExtraPreservedCore heap1 u sf
            [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0, CTRL_TMP1, CTRL_TMP2, CTRL_RA_SAVE,
             CTRL_DP_R, CTRL_DP_SSTART, CTRL_DP_SVP_RA, CTRL_DP_Q, CTRL_DP_KP, CTRL_DP_SR_I] ∧
          stL ≤ (r - 1) * (w14DualSvpBudget cBound cfg1.beta + localLLLBudget + 30) + 5 ∧
          cyL ≤ (r - 1) * (w14DualSvpBudget cBound cfg1.beta + localLLLBudget + 30) + 5 :=
    w14HF_loop hw hkp hp hn hm2 hm47 hmMax hbMax hm_sref hpos_sref hcMono hChild hslTramp hslNest hslUnpkR hslPackR hslSvp hslHkz hslLib hslEucl hbdry hceil0 hbdry_ref hspan_ref hfloor_ref
  -- Invoke main loop starting at `p4` (`r = m`):
  have hp4_ce : W6CEValid p4 heap1 cfg1.beta := fun r hr1 hr2 => by
    unfold w6CEAddr w6Addr
    have hoff : W6_CE_OFF + r * 8 + 8 ≤ W6_EXTRA_BYTES := by
      have := w6_extra_bytes_val; omega
    have h1 := hmp4 _ (hlt64_ctrl _ hoff) (by omega) (by omega) (by omega) (by omega)
    unfold rdW at h1
    exact h1.trans (hce r hr1 hr2)
  obtain ⟨u20, stLoop, cyLoop, valsL, stL, cLoop, hp20, hx28_20, hx29_20, hx30_20, hslot2_20, hret_20, hposA_20, hctrlM_20,
          hrealL, hviewL, hbdryL, hconstL, hredL, hDL, hgdL, hlatL, hspanL, hdualL, hslotsL, hextL, hstLoop, hcyLoop⟩ :=
    hloop m (by omega) le_rfl vals0 st0 p4 hpp4
      ((hrp4 .x28).trans ((hrp3 .x28).trans ((hrp2 .x28).trans ((hrp1 .x28).trans hx28))))
      ((hrp4 .x29).trans ((hrp3 .x29).trans ((hrp2 .x29).trans ((hrp1 .x29).trans hx29))))
      (fun h => by omega)
      ((hp4_slot 2 (by decide)).trans hslot2)
      (by rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_N; change rdW p4 (heap1 + W6_BASE_OFF + 48) = _; rw [hmp4 _ (hlt64_ctrl 48 (by decide)) (by omega) (by omega) (by omega) (by omega)]; exact hctrlN)
      (by rw [hfp4 _ (hlt64_ctrl 312 (by decide)) (by omega), hfp3 _ (hlt64_ctrl 312 (by decide)) (by omega), hfp2 _ (hlt64_ctrl 312 (by decide)) (by omega), show heap1 + W6_BASE_OFF + 312 = heap1 + W6_BASE_OFF + 312 + 8 * 0 by omega, hwp1, hra])
      (by rw [hfp4 _ (hlt64_ctrl 320 (by decide)) (by omega), hfp3 _ (hlt64_ctrl 320 (by decide)) (by omega), show heap1 + W6_BASE_OFF + 320 = heap1 + W6_BASE_OFF + 320 + 8 * 0 by omega, hwp2, hrp1 .x10, hx10])
      (by rw [hfp4 _ (hlt64_ctrl 264 (by decide)) (by omega), show heap1 + W6_BASE_OFF + 264 = heap1 + W6_BASE_OFF + 264 + 8 * 0 by omega, hwp3, hrp2 .x11, hrp1 .x11, hx11])
      (by rw [show heap1 + W6_BASE_OFF + 272 = heap1 + W6_BASE_OFF + 272 + 8 * 0 by omega, hwp4, hrp3 .x11, hrp2 .x11, hrp1 .x11, hx11])
      hp4_real hview hbdry hconst hp4_ce (by simpa only [show max 2 m = m by omega] using hred0) hlll0
      (fun _ _ => rfl) rfl (fun _ => Iff.rfl)
      (fun bound hb1 hb2 => BlockSubspaceSpan.refl st0.b pos (bound - pos) (by omega))
      (fun r' h1 h2 => by omega)
  -- Post-loop `sr_init` (`20..22 → 23`) + `sr_loop` (`23..32 → 33`) + epilogue (`33..34 → retPC`):
  obtain ⟨q1, rq1, hpq1, hmq1, hx5_q1, hrq1⟩ := step_ld_buf_ex (regions := regs1) (hf1 20 (by decide) (by decide) u20 (by rw [hp20]; try (congr 1 <;> omega))) hp20
    (hkz_ctrl_buf hw hkp hp 320 (by decide) (by decide) false) (i := 0) (by decide)
    (by rw [hx28_20, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨q2, rq2, hpq2, hmq2, hx5_q2, hrq2⟩ := step_addi_ex (regions := regs1) (hf1 21 (by decide) (by decide) q1 (by rw [hpq1]; try (congr 1 <;> omega)))
    hpq1 (by decide)
  obtain ⟨q3, rq3, hpq3, hwq3, hfq3, hrq3⟩ := step_sd_buf_ex (regions := regs1) (hf1 22 (by decide) (by decide) q2 (by rw [hpq2]; try (congr 1 <;> omega)))
    hpq2 (hkz_ctrl_buf hw hkp hp 344 (by decide) (by decide) true) (i := 0) (by decide)
    (by rw [hrq2 .x28 (by decide), hrq1 .x28 (by decide), hx28_20, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide))
  have hmq3_u20 : ∀ a, a < 2 ^ 64 → a ≠ heap1 + W6_BASE_OFF + 344 → rdW q3 a = rdW u20 a := fun a ha hne => by
    rw [hfq3 a ha (by simpa only [Nat.mul_zero, Nat.add_zero] using hne)]
    unfold rdW MachineState.getMem; rw [hmq2, hmq1]
  have hreal_q3 : Realizes q3 heap1 valsL := by
    intro cell hpl; have hhold := hrealL cell hpl
    have hfr : CellHeap64.Frame u20 q3 heap1 cell := fun idx hidx => by
      have hlt : (cell.wordAddress heap1 idx).toNat < heap1 + CellLayout64.scratchBytes := hkz_wordAddress_lt hpl hidx (hw.hs1.layout_facts hkp hp).2.2.2.2
      have h1 := hmq3_u20 _ (cell.wordAddress heap1 idx).isLt (by unfold W6_BASE_OFF; omega)
      unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
    exact ⟨CellHeap64.Frame.valid hfr hhold.1, (CellHeap64.Frame.value hfr hhold.1).trans hhold.2⟩
  have hq3_slot : ∀ sl < 64, q3.getMem (slotAddress heap1 sl) = u20.getMem (slotAddress heap1 sl) := fun sl hsl => by
    have hne : (slotAddress heap1 sl).toNat ≠ heap1 + W6_BASE_OFF + 344 := by
      have h := w6CtrlAddr_ne_slot (heap := heap1) (idx := CTRL_DP_SR_I) (slot := sl) (by decide) hsl (hw.hs1.layout_facts hkp hp).2.2.2.1
      intro heq; apply h; apply BitVec.eq_of_toNat_eq; rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_DP_SR_I
      rw [bv64_toNat_eq (hlt64_ctrl 344 (by decide))]; exact heq.symm
    have h1 := hmq3_u20 _ (slotAddress heap1 sl).isLt hne; unfold rdW at h1; simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h1
  obtain ⟨u33, stSr, cySr, valsOut, stOut, cSr, hp33, hx28_33, hx29_33, hx30_33, _, hret_33,
          hrealOut, hviewOut, hbdryOut, hconstOut, hredOut, hD_sr, hgd_sr, hlat_sr, hspanR_sr, hspanB_sr, hslots_sr, hext_sr, hstSr, hcySr⟩ :=
    w14_hkz_sr_loop_at hw hkp hp hn hm2 hposm hslHkz (m - 2) (pos + 2) le_rfl (by omega) (by omega)
      valsL stL q3 retPC hpq3
      ((hrq3 .x28).trans ((hrq2 .x28 (by decide)).trans ((hrq1 .x28 (by decide)).trans hx28_20)))
      ((hrq3 .x29).trans ((hrq2 .x29 (by decide)).trans ((hrq1 .x29 (by decide)).trans hx29_20)))
      ((hrq3 .x30).trans ((hrq2 .x30 (by decide)).trans ((hrq1 .x30 (by decide)).trans hx30_20)))
      ((hq3_slot 2 (by decide)).trans hslot2_20)
      (by rw [hmq3_u20 _ (hlt64_ctrl 312 (by decide)) (by omega), hret_20])
      (by rw [hmq3_u20 _ (hlt64_ctrl 320 (by decide)) (by omega), hposA_20])
      (by rw [hmq3_u20 _ (hlt64_ctrl 264 (by decide)) (by omega), hctrlM_20])
      (by rw [show heap1 + W6_BASE_OFF + 344 = heap1 + W6_BASE_OFF + 344 + 8 * 0 by omega, hwq3, hx5_q2, hx5_q1, Nat.mul_zero, Nat.add_zero, hposA_20, (show signExtend12 (2 : BitVec 12) = BitVec.ofNat 64 2 by decide), bv64_add])
      hreal_q3 hviewL hbdryL hconstL hredL
  -- Epilogue (`33..34 → retPC`):
  obtain ⟨e1, re1, hpe1, hme1, hx1_e1, hre1⟩ := step_ld_buf_ex (regions := regs1) (hf2 33 (by decide) (by decide) u33 (by rw [hp33]; try (congr 1 <;> omega))) hp33
    (hkz_ctrl_buf hw hkp hp 312 (by decide) (by decide) false) (i := 0) (by decide)
    (by rw [hx28_33, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨sf, re2, hpf, hmf, hrf⟩ := step_jalr_x0_ex (regions := regs1) (hf2 34 (by decide) (by decide) e1 (by rw [hpe1]; try (congr 1 <;> omega)))
    hpe1
    (by rw [hx1_e1, Nat.mul_zero, Nat.add_zero, hret_33]; (try simp only [sext12_zero, BitVec.add_zero]); try exact bv64_even_of_mod4 halign)
  have hm_ef : sf.mem = u33.mem := hmf.trans hme1
  -- Transfer ALL universal dual-SVP inequalities (`2 ≤ r' ≤ m`) across `sr_loop`, then derive `hlov_lo` & `hce_dual_lo`!
  have hdualOut : ∀ r' (hr2 : 2 ≤ r') (hrm : r' ≤ m), ∀ y : Fin r' → ℤ, (∃ w : Fin r', y w ≠ 0) →
      (caBSq stOut pos (r' - 1))⁻¹ ≤ C * ‖action ((hostBlockR stOut pos r' (by omega))⁻¹)ᵀ (intCoords y)‖ ^ 2 :=
    fun r' hr2 hrm => w14_dual_svp_preserved_by_prefix_span hbdryL hbdryOut (by omega) (by omega)
      (hspanR_sr r' hr2 hrm) (hD_sr ⟨pos + r' - 1, by omega⟩) (hD_sr ⟨pos + r', by omega⟩) hC0 (hdualL r' hr2 hrm)
  have hlovOut : ∀ i < m - 1, Real.log (caBSq stOut pos i) - Real.log (caBSq stOut pos (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ) := by
    intro i hi
    have h := w14_dual_svp_to_lovasz hbdryOut (by omega : 2 ≤ i + 2) (by omega : pos + (i + 2) ≤ n)
      (fun r j hrn hr hjr => hredOut r j (by omega) (by omega) hjr)
      (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ (-30 : Int)) (by norm_num : (2 : ℝ) ^ (-30 : Int) ≤ (2 : ℝ) ^ (-20 : Int))
      (hdualOut (i + 2) (by omega) (by omega))
    simpa only [show i + 2 - 2 = i by omega, show i + 2 - 1 = i + 1 by omega] using h
  have hceOut : ∀ j, 2 ≤ j → j ≤ m → ∀ k', 2 ≤ k' → k' ≤ j →
      (∑ u ∈ Finset.Ico (j - k') (j - 1), Real.log (caBSq stOut pos u)) -
        ((k' - 1 : Nat) : ℝ) * Real.log (caBSq stOut pos (j - 1)) ≤
          ((k' : Int) * ((lnGbCENat180 k' : Int) + 4096) : ℝ) / (D24 : ℝ) :=
    fun j hj2 hjm k' hk2 hkj => w14_dual_svp_to_hce_dual_lo hbdryOut hj2 (by omega) hk2 hkj (by omega) (hdualOut j hj2 hjm)
  have cAll := (((guardedRuns_to_cps (((rp1.thenDo rp2).thenDo rp3).thenDo rp4)).trans cLoop).trans
    (guardedRuns_to_cps ((rq1.thenDo rq2).thenDo rq3))).trans (cSr.trans (guardedRuns_to_cps (re1.thenDo re2)))
  refine ⟨sf, 4 + stLoop + 3 + (stSr + 2), 4 + cyLoop + 3 + (cySr + 2), valsOut, stOut, cAll,
    (by rw [hpf]; (try simp only [sext12_zero, BitVec.add_zero]); try exact bv64_even_of_mod4 halign),
    (hrf .x28).trans ((hre1 .x28 (by decide)).trans hx28_33),
    (hrf .x29).trans ((hre1 .x29 (by decide)).trans hx29_33),
    (hrf .x30).trans ((hre1 .x30 (by decide)).trans hx30_33),
    realizes_of_memory hrealOut hm_ef, hviewOut, hbdryOut, hconstOut, hredOut,
    fun j hj => (hD_sr j).trans (hDL j hj),
    hgd_sr.trans hgdL,
    fun v => (hlat_sr v).trans (hlatL v),
    fun bound hb1 hb2 => (hspanL bound hb1 hb2).trans (hspanB_sr bound hb1 hb2),
    hlovOut, hceOut,
    fun sl hsl => by
      have hsl64 : sl < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; omega
      rw [show sf.getMem (slotAddress heap1 sl) = u33.getMem (slotAddress heap1 sl) by unfold MachineState.getMem; rw [hm_ef]]
      exact (hslots_sr sl hsl).trans ((hq3_slot sl hsl64).trans ((hslotsL sl hsl).trans (hp4_slot sl hsl64))),
    fun off hcore hal hnc => by
      have hoff := hcore_ext off hcore
      rw [show sf.getMem (w6Addr heap1 off) = u33.getMem (w6Addr heap1 off) by unfold MachineState.getMem; rw [hm_ef]]
      rw [hext_sr off hoff hal (w14HF_excl_sr hnc)]
      have hne344 : off ≠ 344 := by have := hnc CTRL_DP_SR_I (by simp); unfold CTRL_DP_SR_I at this; omega
      have h1 := hmq3_u20 _ (hlt64_ctrl off hoff) (by omega); unfold rdW at h1
      rw [show w6Addr heap1 off = BitVec.ofNat 64 (heap1 + W6_BASE_OFF + off) by rfl, h1]
      rw [show BitVec.ofNat 64 (heap1 + W6_BASE_OFF + off) = w6Addr heap1 off by rfl]
      rw [hextL off hcore hal (w14HF_excl_loop hnc)]
      have h2 := hmp4 _ (hlt64_ctrl off hoff)
        (by have := hnc CTRL_DP_HKZ_RA (by simp); unfold CTRL_DP_HKZ_RA at this; omega)
        (by have := hnc CTRL_DP_A (by simp); unfold CTRL_DP_A at this; omega)
        (by have := hnc CTRL_DP_M (by simp); unfold CTRL_DP_M at this; omega)
        (by have := hnc CTRL_DP_R (by simp); unfold CTRL_DP_R at this; omega)
      unfold rdW at h2; exact h2,
    by
      have hm1 : (m - 1) * (w14DualSvpBudget cBound cfg1.beta + localLLLBudget + 30) ≤
          47 * (w14DualSvpBudget cBound cfg1.beta + localLLLBudget + 30) := Nat.mul_le_mul_right _ (by omega)
      have hm2' : (m - 2) * (CapacityBudget.phaseCap + 70) ≤ 47 * (CapacityBudget.phaseCap + 70) := Nat.mul_le_mul_right _ (by omega)
      unfold w14DualHkzBudget; omega,
    by
      have hm1 : (m - 1) * (w14DualSvpBudget cBound cfg1.beta + localLLLBudget + 30) ≤
          47 * (w14DualSvpBudget cBound cfg1.beta + localLLLBudget + 30) := Nat.mul_le_mul_right _ (by omega)
      have hm2' : (m - 2) * (CapacityBudget.phaseCap + 70) ≤ 47 * (CapacityBudget.phaseCap + 70) := Nat.mul_le_mul_right _ (by omega)
      unfold w14DualHkzBudget; omega⟩

#print axioms w14_lovasz_to_caBSq_ratio
#print axioms w14_dual_svp_to_hce_dual_lo
#print axioms w14_hkz_sr_loop_at
#print axioms w14_dual_hkz_at

end HermiteSVP.W14.DualExecHkz
